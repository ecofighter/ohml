open! Base
module Core = Syntax.Core

module Code = struct
  type t = Value.code = {
    tm : Core.term;
    lits : Value.t Map.M(String).t;
    mutable translation : Instr.block option;
  }
end

let wrong = Value.wrong

let rec pattern_vars (p : Core.pattern) : string list =
  match p with
  | PatVar x -> [ x ]
  | PatWildcard -> []
  | PatTuple ps -> List.concat_map ps ~f:pattern_vars

let rec strip_ascription : Core.term -> Core.term = function
  | Ascribe { expr; _ } -> strip_ascription expr
  | t -> t

(* '~' and '%' are not identifier characters, so names made here never meet a
   program's own; the 'v' keeps them apart from the reference evaluator's
   [x~n]. One counter for both kinds keeps every name made in a run distinct. *)
let counter = ref 0

let fresh_symbol stem =
  Int.incr counter;
  let stem =
    match String.lsplit2 stem ~on:'~' with Some (s, _) -> s | None -> stem
  in
  Printf.sprintf "%s~v%d" stem !counter

let fresh_literal () =
  Int.incr counter;
  Printf.sprintf "%%%d" !counter

(* {1 Literals}

   A captured value that lands at depth 1 or more has a closed code-like type:
   integers, booleans, arrays and tuples of them, and closed code. Those other
   than integers and booleans go to the literal table, so they need no term of
   their own; what may never be there is checked when they go in. *)

let closed (c : Code.t) =
  Set.for_all (Core.free_term_vars c.tm) ~f:(Map.mem c.lits)

(* Code may sit under a generator's tuples and arrays: Λα.(▶α c1, ▶α c2) is
   closed code-like. Only code reached through no generator is open. *)
let rec check_literal ~(under_gen : bool) (v : Value.t) : unit =
  match v with
  | VInt _ | VBool _ -> ()
  | VArray vs -> Array.iter vs ~f:(check_literal ~under_gen)
  | VTuple vs -> List.iter vs ~f:(check_literal ~under_gen)
  | VGen { value; _ } -> check_literal ~under_gen:true value
  | VCode { code; _ } when under_gen ->
      if not (closed code) then wrong "a literal holds open code"
  | VCode _ -> wrong "a literal holds code under no generator"
  | VSym x -> wrong "a literal holds the symbolic variable %s" x
  | VQubits _ -> wrong "(w6) build met a register"
  | VClosure _ | VRecClosure _ | VLam _ -> wrong "a literal holds a function"
  | VInit _ | VMeas _ -> wrong "a literal holds a crossing"

(* {1 Build}

   One walk implements the build judgement for both of the VM's evaluators.
   They differ only in where a build gets its binders' fresh names and its
   depth-1 escapes' values: compiled code ([assemble]) makes them, in this
   walk's order, before the walk; the quantum segment evaluator ([build]) makes
   them while the walk runs. *)

type build = {
  binder : string -> string;  (** the fresh name of the next binder entered *)
  escape : Value.env -> Core.term -> Value.t;
      (** the value of the next depth-1 escape, given its body and the
          environment at the escape *)
  mutable lits : Value.t Map.M(String).t;
  lifted : (string, string) Hashtbl.t;
      (** captured variable -> its literal, so that a value used twice is one
          literal *)
}

let lift (b : build) (x : string) (v : Value.t) (ty : Ty.t option) : Core.term =
  match v with
  | VInt n -> Int n
  | VBool c -> Bool c
  | _ ->
      let name =
        match Hashtbl.find b.lifted x with
        | Some name -> name
        | None ->
            check_literal ~under_gen:false v;
            let name = fresh_literal () in
            b.lits <- Map.set b.lits ~key:name ~data:v;
            Hashtbl.set b.lifted ~key:x ~data:name;
            name
      in
      Var { name; ty }

(* A variable bound in the code being built stands for its fresh name, as a
   [VSym]: it is what an escape under the binder sees. *)
let enter_var (b : build) (env : Value.env) (x : string) : string * Value.env =
  let x' = b.binder x in
  (x', Map.set env ~key:x ~data:(Value.VSym x'))

let rec enter (b : build) env (p : Core.pattern) : Core.pattern * Value.env =
  match p with
  | PatWildcard -> (p, env)
  | PatVar x ->
      let x', env = enter_var b env x in
      (PatVar x', env)
  | PatTuple ps ->
      let env, rev =
        List.fold ps ~init:(env, []) ~f:(fun (env, acc) p ->
            let p, env = enter b env p in
            (env, p :: acc))
      in
      (PatTuple (List.rev rev), env)

(* A capture clause lists variables bound outside: as substitution does, one
   standing for a value is dropped and one standing for a binder follows its
   name. *)
let manifest (env : Value.env) (capturing : string list option) :
    string list option =
  Option.map capturing
    ~f:
      (List.filter_map ~f:(fun y ->
           match Map.find env y with
           | Some (VSym y') -> Some y'
           | Some _ -> None
           | None -> Some y))

(* (B-Esc1): the escape's code goes in by reference; it is not walked again,
   since the names it holds free are binders of this build, which it cannot
   rebind. *)
let splice (b : build) env (body : Core.term) : Core.term =
  match b.escape env body with
  | VCode { code; _ } ->
      b.lits <- Map.merge_skewed b.lits code.lits ~combine:(fun ~key:_ v _ -> v);
      code.tm
  | _ -> wrong "(w3) an escape's value is not code"

(* OCaml does not promise an order for [List.map]; escapes are met left to
   right. *)
let map_lr l ~f = List.rev (List.fold l ~init:[] ~f:(fun acc a -> f a :: acc))

(* The walk visits subterms in build order, which for compiled code is exactly
   the order of [Compile]'s template walk, so that binders and escapes meet
   their names and values. *)
let rec go (b : build) (env : Value.env) (depth : int) (t : Core.term) :
    Core.term =
  let r = go b env depth in
  match t with
  (* (B-Lit) *)
  | Int _ | Bool _ -> t
  (* (B-Var) *)
  | Var { name; ty } -> (
      match Map.find env name with
      | Some (VSym x) -> Var { name = x; ty }
      | Some v -> lift b name v ty
      | None -> wrong "%s is free in code being built and not captured" name)
  (* (B-Abs) *)
  | Abs { param; param_ty; body; ty } ->
      let param, env = enter b env param in
      Abs { param; param_ty; body = go b env depth body; ty }
  (* (B-Cong) *)
  | App { func; arg; ty } ->
      let func = r func in
      let arg = r arg in
      App { func; arg; ty }
  | Let { pat; var_ty; value; body; ty } ->
      let value = r value in
      let pat, env = enter b env pat in
      Let { pat; var_ty; value; body = go b env depth body; ty }
  | LetRec { var; var_ty; value; body; ty } -> (
      let var, env1 = enter_var b env var in
      match strip_ascription value with
      | Abs { param; param_ty; body = fbody; ty = fty } ->
          let param, env2 = enter b env1 param in
          let fbody = go b env2 depth fbody in
          let body = go b env1 depth body in
          LetRec
            {
              var;
              var_ty;
              value = Abs { param; param_ty; body = fbody; ty = fty };
              body;
              ty;
            }
      | _ -> wrong "let rec %s whose right-hand side is not a λ" var)
  | If { cond; then_branch; else_branch; ty } ->
      let cond = r cond in
      let then_branch = r then_branch in
      let else_branch = r else_branch in
      If { cond; then_branch; else_branch; ty }
  | BinOp { op; left; right; ty } ->
      let left = r left in
      let right = r right in
      BinOp { op; left; right; ty }
  | UnOp { op; arg; ty } -> UnOp { op; arg = r arg; ty }
  | Tuple { elements; ty } -> Tuple { elements = map_lr elements ~f:r; ty }
  | ArrayLit { elements; ty } ->
      ArrayLit { elements = map_lr elements ~f:r; ty }
  | TupleProj { tuple; index; ty } -> TupleProj { tuple = r tuple; index; ty }
  (* The array operations take their operands in source order: [array_get i a]
     builds [i] first. *)
  | ArrayNew { size; init; ty } ->
      let size = r size in
      let init = r init in
      ArrayNew { size; init; ty }
  | ArrayGet { arr; idx; ty } ->
      let idx = r idx in
      let arr = r arr in
      ArrayGet { arr; idx; ty }
  | ArraySet { arr; idx; value; ty } ->
      let idx = r idx in
      let value = r value in
      let arr = r arr in
      ArraySet { arr; idx; value; ty }
  | ArrayLength { arr; ty } -> ArrayLength { arr = r arr; ty }
  | ArraySplit { arr; idx; ty } ->
      let idx = r idx in
      let arr = r arr in
      ArraySplit { arr; idx; ty }
  | ArrayMerge { arr1; arr2; ty } ->
      let arr1 = r arr1 in
      let arr2 = r arr2 in
      ArrayMerge { arr1; arr2; ty }
  | Gate1 { gate; target; state; ty } ->
      let target = r target in
      let state = r state in
      Gate1 { gate; target; state; ty }
  | Gate2 { gate; control; target; state; ty } ->
      let control = r control in
      let target = r target in
      let state = r state in
      Gate2 { gate; control; target; state; ty }
  | Gate3 { gate; control1; control2; target; state; ty } ->
      let control1 = r control1 in
      let control2 = r control2 in
      let target = r target in
      let state = r state in
      Gate3 { gate; control1; control2; target; state; ty }
  | Ascribe { expr; ascribed_ty; ty } ->
      Ascribe { expr = r expr; ascribed_ty; ty }
  | TransGen { trans_var; direction; body; ty } ->
      TransGen { trans_var; direction; body = r body; ty }
  | TransInst { expr; trans_seq; ty } ->
      TransInst { expr = r expr; trans_seq; ty }
  | Dispatch { code; ty } -> Dispatch { code = r code; ty }
  (* (B-Quote) *)
  | Quote { trans_var; capturing; body; ty } ->
      Quote
        {
          trans_var;
          capturing = manifest env capturing;
          body = go b env (depth + 1) body;
          ty;
        }
  (* (B-Esc1) *)
  | Unquote { code; _ } when depth = 1 -> splice b env code
  (* (B-EscS) *)
  | Unquote { trans_var; code; ty } ->
      Unquote { trans_var; code = go b env (depth - 1) code; ty }
  (* (B-Cross) *)
  | LetInit { trans_var; var; var_ty; init_state; capturing; body; ty } ->
      let init_state = r init_state in
      let capturing = manifest env capturing in
      let var, env = enter_var b env var in
      LetInit
        {
          trans_var;
          var;
          var_ty;
          init_state;
          capturing;
          body = go b env (depth + 1) body;
          ty;
        }
  | LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty } ->
      let quantum_val = r quantum_val in
      let capturing = manifest env capturing in
      let var, env = enter_var b env var in
      LetMeas
        {
          trans_var;
          var;
          var_ty;
          quantum_val;
          capturing;
          body = go b env (depth + 1) body;
          ty;
        }

let new_build ~binder ~escape =
  {
    binder;
    escape;
    lits = Map.empty (module String);
    lifted = Hashtbl.create (module String);
  }

let code_of (b : build) tm : Code.t = { tm; lits = b.lits; translation = None }

let build ~escape (env : Value.env) (body : Core.term) : Code.t =
  let b = new_build ~binder:fresh_symbol ~escape in
  code_of b (go b env 1 body)

(* The names and escape values were made by the compiled code before, in the
   walk's order; they are taken in turn. *)
let assemble ~(frame : Value.t array) ?var (tpl : Instr.template) : Code.t =
  let value : Instr.atom -> Value.t = function
    | Aint n -> VInt n
    | Abool c -> VBool c
    | Aslot s -> frame.(s)
  in
  let symbol s =
    match frame.(s) with
    | Value.VSym x -> x
    | _ -> wrong "a binder's slot holds no fresh name"
  in
  let names = Array.map tpl.binders ~f:symbol in
  let holes = Array.map tpl.holes ~f:value in
  let next_name = ref 0 and next_hole = ref 0 in
  let take what arr next =
    if !next >= Array.length arr then
      wrong "a template has more %s than were made" what;
    let v = arr.(!next) in
    Int.incr next;
    v
  in
  let b =
    new_build
      ~binder:(fun _ -> take "binders" names next_name)
      ~escape:(fun _ _ -> take "escapes" holes next_hole)
  in
  let env =
    Array.fold tpl.captured
      ~init:(Map.empty (module String))
      ~f:(fun env (x, s) -> Map.set env ~key:x ~data:frame.(s))
  in
  let env =
    match var with
    | Some (x, x') -> Map.set env ~key:x ~data:(Value.VSym x')
    | None -> env
  in
  let tm = go b env 1 tpl.body in
  if !next_name <> Array.length names || !next_hole <> Array.length holes then
    wrong "a template's names or escape values were not all used";
  code_of b tm
