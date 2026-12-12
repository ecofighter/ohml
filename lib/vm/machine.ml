open! Base

type kont = {
  ret_slot : Instr.slot;
  ret_frame : Value.t array;
  ret_code : Instr.code;
}

(* The frontier a dispatch has reached: the mode of its last crossing, and for
   a quantum one, which (D-Init) opened it. *)
type frontier = Classical | Quantum of int

let is_current frontier f =
  match frontier with Quantum f' -> f = f' | Classical -> false

let rec is_ground = function
  | Value.VInt _ | Value.VBool _ -> true
  | Value.VArray vs -> Array.for_all vs ~f:is_ground
  | Value.VTuple vs -> List.for_all vs ~f:is_ground
  | _ -> false

let symbol (frame : Value.t array) (s : Instr.slot) : string =
  match frame.(s) with
  | Value.VSym x -> x
  | _ -> Value.wrong "a binder's slot holds no fresh name"

(* Code values translated on opening, for {!stats}. *)
let translations = ref 0

let execute ~backend (program : Instr.program) : Value.t =
  (* Every operand an instruction evaluates is read here, so this is where a
     binder of a build in progress is caught at an evaluation position. Its
     slot is read directly only where it may be: by the build that uses it and
     by a closure that captures it for a quote. *)
  let eval_atom (frame : Value.t array) : Instr.atom -> Value.t = function
    | Instr.Aint n -> Value.VInt n
    | Instr.Abool b -> Value.VBool b
    | Instr.Aslot s -> (
        match frame.(s) with
        | Value.VSym x -> Value.wrong "(w1) variable %s at depth 0" x
        | v -> v)
  in
  (* [Prim_eval] reports an operator applied to the wrong kind of operand as a
     type mismatch, which no rule covers; division by zero stays err. *)
  let prim_to_value f =
    match f () with
    | Syntax.Prim_eval.PInt n -> Value.VInt n
    | Syntax.Prim_eval.PBool b -> Value.VBool b
    | exception Errors.Runtime_error (Errors.Type_mismatch _) ->
        Value.wrong "(w3) operator applied to operands of the wrong kind"
  in
  let eval_simple (frame : Value.t array) (s : Instr.simple) : Value.t =
    match s with
    | Instr.Satom a -> eval_atom frame a
    | Instr.Sbinop (op, la, ra) -> (
        match (eval_atom frame la, eval_atom frame ra) with
        | Value.VInt a, Value.VInt b ->
            prim_to_value (fun () ->
                Syntax.Prim_eval.apply_binop op (Syntax.Prim_eval.PInt a)
                  (Syntax.Prim_eval.PInt b))
        | Value.VBool a, Value.VBool b ->
            prim_to_value (fun () ->
                Syntax.Prim_eval.apply_binop op (Syntax.Prim_eval.PBool a)
                  (Syntax.Prim_eval.PBool b))
        | _ -> Value.wrong "(w3) operator applied to operands of the wrong kind"
        )
    | Instr.Sunop (op, aa) -> (
        match eval_atom frame aa with
        | Value.VInt a ->
            prim_to_value (fun () ->
                Syntax.Prim_eval.apply_unop op (Syntax.Prim_eval.PInt a))
        | Value.VBool a ->
            prim_to_value (fun () ->
                Syntax.Prim_eval.apply_unop op (Syntax.Prim_eval.PBool a))
        | _ ->
            Value.wrong "(w3) operator applied to an operand of the wrong kind")
    | Instr.Sclosure (block, src) ->
        let captured = Array.map src ~f:(fun s -> frame.(s)) in
        Value.VClosure { block; captured }
    | Instr.Sarray_new (sz, iv) -> (
        match eval_atom frame sz with
        | Value.VInt n when n >= 0 ->
            Value.VArray (Array.create ~len:n (eval_atom frame iv))
        | Value.VInt n ->
            raise (Errors.Runtime_error (Errors.Array_size_negative n))
        | _ -> Value.wrong "(w3) array_new of a size that is not an integer")
    | Instr.Sarray_get (aa, ia) -> (
        match (eval_atom frame aa, eval_atom frame ia) with
        | Value.VArray a, Value.VInt i when i >= 0 && i < Array.length a ->
            Array.get a i
        | Value.VArray a, Value.VInt i ->
            raise
              (Errors.Runtime_error
                 (Errors.Array_index_out_of_bounds
                    { index = i; length = Array.length a }))
        | _ -> Value.wrong "(w3) array operation on operands of the wrong kind")
    | Instr.Sarray_set (aa, ia, va) -> (
        match (eval_atom frame aa, eval_atom frame ia) with
        | Value.VArray a, Value.VInt i when i >= 0 && i < Array.length a ->
            let a' = Array.copy a in
            Array.set a' i (eval_atom frame va);
            Value.VArray a'
        | Value.VArray a, Value.VInt i ->
            raise
              (Errors.Runtime_error
                 (Errors.Array_index_out_of_bounds
                    { index = i; length = Array.length a }))
        | _ -> Value.wrong "(w3) array operation on operands of the wrong kind")
    | Instr.Sarray_length aa -> (
        match eval_atom frame aa with
        | Value.VArray a -> Value.VInt (Array.length a)
        | _ -> Value.wrong "(w3) array_length of a value that is not an array")
    | Instr.Sarray_lit elems ->
        Value.VArray (Array.map elems ~f:(fun a -> eval_atom frame a))
    | Instr.Sarray_split (aa, ia) -> (
        match (eval_atom frame aa, eval_atom frame ia) with
        | Value.VArray a, Value.VInt i ->
            let len = Array.length a in
            if i < 0 || i > len then
              raise
                (Errors.Runtime_error
                   (Errors.Array_index_out_of_bounds
                      { index = i; length = len + 1 }));
            Value.VTuple
              [
                Value.VArray (Array.sub a ~pos:0 ~len:i);
                Value.VArray (Array.sub a ~pos:i ~len:(len - i));
              ]
        | _ -> Value.wrong "(w3) array operation on operands of the wrong kind")
    | Instr.Sarray_merge (a1, a2) -> (
        match (eval_atom frame a1, eval_atom frame a2) with
        | Value.VArray x, Value.VArray y -> Value.VArray (Array.concat [ x; y ])
        | _ -> Value.wrong "(w3) array_merge of values that are not arrays")
    | Instr.Stuple elems ->
        Value.VTuple (Array.to_list (Array.map elems ~f:(eval_atom frame)))
    | Instr.Stuple_proj (ta, i) -> (
        match eval_atom frame ta with
        | Value.VTuple vs when i >= 0 && i < List.length vs -> List.nth_exn vs i
        | _ ->
            Value.wrong "(w3) projection %d of a value that is not such a tuple"
              i)
    | Instr.Sfresh stem -> Value.VSym (Staging.fresh_symbol stem)
    | Instr.Squote (cls, template) ->
        Value.VCode { cls; code = Staging.assemble ~frame template }
    (* (E-Init): the right-hand side must be an array of booleans. *)
    | Instr.Sinit { cls; rhs; var; var_slot; continuation } -> (
        let bits =
          match eval_atom frame rhs with
          | Value.VArray vs ->
              Array.map vs ~f:(function Value.VBool b -> Some b | _ -> None)
              |> Array.to_list |> Option.all
              |> Option.map ~f:Array.of_list
          | _ -> None
        in
        match bits with
        | None -> Value.wrong "(w3) init of a value that is not a bool array"
        | Some init ->
            let var' = symbol frame var_slot in
            let code = Staging.assemble ~frame ~var:(var, var') continuation in
            Value.VInit { cls; var = var'; init; code })
    | Instr.Smkgen (trans_var, dir, a) ->
        Value.VGen { trans_var; dir; value = eval_atom frame a }
    | Instr.Sgen_value a -> (
        match eval_atom frame a with
        | Value.VGen { value; _ } -> value
        | _ -> Value.wrong "(w3) instantiation of a value that is not Λα.v")
  in
  let enter (fn : Value.t) (arg : Value.t) : Value.t array * Instr.code =
    let blk, captured =
      match fn with
      | Value.VClosure { block; captured } -> (block, captured)
      | Value.VRecClosure { block; captured } -> (block, captured)
      | _ -> Value.wrong "(w3) application of a value that is not a function"
    in
    let frame = Array.create ~len:blk.Instr.n_slots (Value.VInt 0) in
    frame.(0) <- arg;
    Array.iteri captured ~f:(fun i v -> frame.(i + 1) <- v);
    (frame, blk.Instr.body)
  in
  (* A code value is compiled the first time it is opened and the block kept
     in it, so it lives as long as the code value. Slots: the parameters (a
     crossing's variable), then the literals, as [Compile.translate] lays
     them out. *)
  let open_code (code : Value.code) (params : (string * Value.t) list) :
      Value.t array * Instr.code =
    let blk =
      match code.translation with
      | Some blk -> blk
      | None ->
          let blk =
            Compile.translate ~params:(List.map params ~f:fst)
              ~lits:(Map.keys code.lits) code.tm
          in
          code.translation <- Some blk;
          Int.incr translations;
          blk
    in
    let frame = Array.create ~len:blk.Instr.n_slots (Value.VInt 0) in
    List.iteri params ~f:(fun i (_, v) -> frame.(i) <- v);
    let offset = List.length params in
    List.iteri (Map.data code.lits) ~f:(fun i v -> frame.(offset + i) <- v);
    (frame, blk.Instr.body)
  in
  let rec step (code : Instr.code) (frame : Value.t array) (konts : kont list) :
      Value.t =
    match code with
    | Instr.Let_simple (s, simple, k) ->
        frame.(s) <- eval_simple frame simple;
        step k frame konts
    | Instr.If (a, then_c, else_c) -> (
        match eval_atom frame a with
        | Value.VBool true -> step then_c frame konts
        | Value.VBool false -> step else_c frame konts
        | _ -> Value.wrong "(w3) condition is not a boolean")
    | Instr.Let_app (s, fn, arg, k) ->
        let callee_frame, callee_code =
          enter (eval_atom frame fn) (eval_atom frame arg)
        in
        step callee_code callee_frame
          ({ ret_slot = s; ret_frame = frame; ret_code = k } :: konts)
    | Instr.Tail_app (fn, arg) ->
        let callee_frame, callee_code =
          enter (eval_atom frame fn) (eval_atom frame arg)
        in
        step callee_code callee_frame konts
    | Instr.Let_rec_closure (s, block, src, k) ->
        (* [src] may include [s] itself, so the closure must be in its slot
           before its captures are read. *)
        let clo = Value.VRecClosure { block; captured = [||] } in
        frame.(s) <- clo;
        let captured = Array.map src ~f:(fun src_slot -> frame.(src_slot)) in
        (match clo with
        | Value.VRecClosure r -> r.captured <- captured
        | _ -> ());
        step k frame konts
    | Instr.Ret a -> (
        let v = eval_atom frame a in
        match konts with
        | [] -> v
        | { ret_slot; ret_frame; ret_code } :: rest ->
            ret_frame.(ret_slot) <- v;
            step ret_code ret_frame rest)
    (* (E-InsE), second half: run the quote's code once. *)
    | Instr.Open (s, code_atom, k) -> (
        match eval_atom frame code_atom with
        | Value.VCode { code; _ } ->
            let callee_frame, callee_code = open_code code [] in
            step callee_code callee_frame
              ({ ret_slot = s; ret_frame = frame; ret_code = k } :: konts)
        | _ -> Value.wrong "(w3) @[] of a value that is not Λα.▶α c")
    | Instr.Dispatch (s, code_atom, k) ->
        (* (E-Disp): open layers from the outside until a ground value is
           left. Each layer runs to completion on an empty kont stack, since
           the loop must inspect its result before deciding whether to open
           again. Code opened at a classical frontier is translated and run
           here; at a quantum frontier, [Segment] evaluates it. *)
        let run_open code params =
          let callee_frame, callee_code = open_code code params in
          step callee_code callee_frame []
        in
        let rec exec (frontier : frontier) (v : Value.t) : Value.t =
          match v with
          (* (D-Ground) *)
          | _ when is_ground v -> v
          (* (D-Quote). At a quantum frontier no well-typed program gets here:
             the opened code would have to end in the measurement of a
             register it cannot capture. *)
          | Value.VGen { value = Value.VCode { code; _ }; _ } -> (
              match frontier with
              | Classical -> exec frontier (run_open code [])
              | Quantum f -> exec frontier (Segment.run ~frontier:f code []))
          (* (D-Init): a register of a new frontier, with no gates, for the
             continuation. *)
          | Value.VInit { var; init; code; _ } ->
              let f = Segment.new_frontier () in
              let reg =
                Value.VQubits
                  {
                    frontier = f;
                    nqubits = Array.length init;
                    init;
                    gates = [];
                  }
              in
              exec (Quantum f) (Segment.run ~frontier:f code [ (var, reg) ])
          (* (D-Meas): the one exchange with the device. *)
          | Value.VMeas
              {
                var;
                reg = Value.VQubits { frontier = rf; nqubits; init; gates };
                code;
                _;
              }
            when is_current frontier rf ->
              let bits =
                Jit.Residual.measure backend { nqubits; init; gates }
              in
              let bits =
                Value.VArray (Array.map bits ~f:(fun b -> Value.VBool b))
              in
              exec Classical (run_open code [ (var, bits) ])
          (* An invariant check: [Segment] makes a [VMeas] only on a register
             of its own frontier and returns it straight here, and a [VMeas]
             is never a literal, so no other dispatch can receive one. *)
          | Value.VMeas _ ->
              Value.wrong "(w4) meas of a register of another frontier"
          (* (w5) *)
          | _ -> Value.wrong "(w5) dispatch of a value no rule of ⤋ applies to"
        in
        let result = exec Classical (eval_atom frame code_atom) in
        frame.(s) <- result;
        step k frame konts
  in
  let frame = Array.create ~len:program.Instr.entry.n_slots (Value.VInt 0) in
  step program.Instr.entry.body frame []

let run ?(backend = Jit.Backend.Internal) (term : Syntax.Core.term) : Value.t =
  execute ~backend (Compile.compile term)

type stats = { live_blocks : int; translations : int }

(* The count is taken while the program and the result are still held: what is
   left is the program's own blocks, the blocks the result holds, and anything
   the run accumulated. *)
let run_with_stats ?(backend = Jit.Backend.Internal) (term : Syntax.Core.term) :
    Value.t * stats =
  translations := 0;
  let (_program, v), live_blocks =
    Instr.count_live_blocks (fun () ->
        let program = Compile.compile term in
        (program, execute ~backend program))
  in
  (v, { live_blocks; translations = !translations })
