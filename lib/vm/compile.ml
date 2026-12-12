open! Base

type ctx = { mutable env : int Map.M(String).t; mutable n_slots : int }

let fresh_ctx () = { env = Map.empty (module String); n_slots = 0 }

let fresh_slot ctx =
  let s = ctx.n_slots in
  ctx.n_slots <- s + 1;
  s

let bind ctx name =
  let s = fresh_slot ctx in
  ctx.env <- Map.set ctx.env ~key:name ~data:s;
  s

(* Names are resolved lexically: a binder's entry is dropped when its scope
   ends, so sibling and nested scopes may reuse a name. [k] is the code after
   the scope and is called from inside [run]'s extent (CPS), so it must see
   the outer table; [inner] is put back afterwards for whatever [run] still
   compiles. Any construct that compiles [k] before a later sibling (see [If]
   in [comp]) must itself reset the table before that sibling, because [k] may
   have bound names. *)
let scoped ctx run k =
  let outer = ctx.env in
  let code =
    run (fun a ->
        let inner = ctx.env in
        ctx.env <- outer;
        let c = k a in
        ctx.env <- inner;
        c)
  in
  ctx.env <- outer;
  code

let scoped_tail ctx run =
  let outer = ctx.env in
  let code = run () in
  ctx.env <- outer;
  code

(* [scoped] for code that yields no atom. *)
let scoped_unit ctx (run : (unit -> Instr.code) -> Instr.code)
    (k : unit -> Instr.code) : Instr.code =
  scoped ctx (fun k' -> run (fun () -> k' (Instr.Aint 0))) (fun _ -> k ())

(* A name the compiler cannot resolve is free at an evaluation position: in a
   program, unbound; in code being opened, a binder of a build still in
   progress (the code was open). *)
let lookup ctx name =
  match Map.find ctx.env name with
  | Some s -> s
  | None -> Value.wrong "(w1) %s is free at an evaluation position" name

let unsupported what = Value.wrong "not compilable: %s" what

(* The free variables of a quote or crossing, read from the frame when it is
   built: values, or fresh names of an enclosing build's binders. They are
   determined by the term, capture clauses included, not by the clauses alone. *)
let captured_slots ctx (t : Syntax.Core.term) : (string * Instr.slot) array =
  Array.of_list
    (List.map
       (Set.to_list (Syntax.Core.free_term_vars t))
       ~f:(fun x -> (x, lookup ctx x)))

(* What one build of a template needs, collected in build order while the
   template is walked. *)
type layout = {
  mutable binders : Instr.slot list;  (** reversed *)
  mutable holes : Instr.atom list;  (** reversed *)
}

let new_layout () = { binders = []; holes = [] }

let template_of (lay : layout) body captured : Instr.template =
  {
    body;
    binders = Array.of_list (List.rev lay.binders);
    holes = Array.of_list (List.rev lay.holes);
    captured;
  }

(* [comp ctx t k]: compile [t] in operand position; [k] receives the atom
   holding [t]'s value and returns the continuation code. Never tail. *)
let rec comp ctx (t : Syntax.Core.term) (k : Instr.atom -> Instr.code) :
    Instr.code =
  match t with
  | Syntax.Core.Int n -> k (Instr.Aint n)
  | Syntax.Core.Bool b' -> k (Instr.Abool b')
  | Syntax.Core.Var { name; _ } -> k (Instr.Aslot (lookup ctx name))
  | Syntax.Core.BinOp { op; left; right; _ } ->
      comp ctx left (fun la ->
          comp ctx right (fun ra ->
              let s = fresh_slot ctx in
              Instr.Let_simple (s, Instr.Sbinop (op, la, ra), k (Instr.Aslot s))))
  | Syntax.Core.UnOp { op; arg; _ } ->
      comp ctx arg (fun aa ->
          let s = fresh_slot ctx in
          Instr.Let_simple (s, Instr.Sunop (op, aa), k (Instr.Aslot s)))
  | Syntax.Core.Let { pat; value; body; _ } ->
      scoped ctx (fun k -> comp_let ctx pat value (fun () -> comp ctx body k)) k
  | Syntax.Core.If { cond; then_branch; else_branch; _ } ->
      comp ctx cond (fun c ->
          let s = fresh_slot ctx in
          let branch_env = ctx.env in
          let after = k (Instr.Aslot s) in
          (* [k] is compiled before the branches and may bind names (a
             [let x = if ...]); the branches must not see them. *)
          ctx.env <- branch_env;
          let join a = Instr.Let_simple (s, Instr.Satom a, after) in
          let then_code = comp ctx then_branch join in
          ctx.env <- branch_env;
          let else_code = comp ctx else_branch join in
          ctx.env <- branch_env;
          Instr.If (c, then_code, else_code))
  | Syntax.Core.Ascribe { expr; _ } -> comp ctx expr k
  | Syntax.Core.Abs { param; body; _ } ->
      let captured =
        (* Free vars of the whole Abs exclude the param. The set's order is
           the capture layout shared with [compile_lambda]. *)
        Set.to_list (Syntax.Core.free_term_vars t)
      in
      let block = compile_lambda param body captured in
      let src = Array.of_list (List.map captured ~f:(fun n -> lookup ctx n)) in
      let s = fresh_slot ctx in
      Instr.Let_simple (s, Instr.Sclosure (block, src), k (Instr.Aslot s))
  | Syntax.Core.App { func; arg; _ } ->
      comp ctx func (fun f ->
          comp ctx arg (fun a ->
              let s = fresh_slot ctx in
              Instr.Let_app (s, f, a, k (Instr.Aslot s))))
  | Syntax.Core.LetRec { var; value; body; _ } ->
      scoped ctx
        (fun k -> comp_letrec ctx var value (fun () -> comp ctx body k))
        k
  | Syntax.Core.ArrayNew { size; init; _ } ->
      comp ctx size (fun sz ->
          comp ctx init (fun iv ->
              let s = fresh_slot ctx in
              Instr.Let_simple (s, Instr.Sarray_new (sz, iv), k (Instr.Aslot s))))
  | Syntax.Core.ArrayGet { arr; idx; _ } ->
      comp ctx idx (fun ia ->
          comp ctx arr (fun aa ->
              let s = fresh_slot ctx in
              Instr.Let_simple (s, Instr.Sarray_get (aa, ia), k (Instr.Aslot s))))
  | Syntax.Core.ArraySet { arr; idx; value; _ } ->
      comp ctx idx (fun ia ->
          comp ctx value (fun va ->
              comp ctx arr (fun aa ->
                  let s = fresh_slot ctx in
                  Instr.Let_simple
                    (s, Instr.Sarray_set (aa, ia, va), k (Instr.Aslot s)))))
  | Syntax.Core.ArrayLength { arr; _ } ->
      comp ctx arr (fun aa ->
          let s = fresh_slot ctx in
          Instr.Let_simple (s, Instr.Sarray_length aa, k (Instr.Aslot s)))
  | Syntax.Core.ArrayLit { elements; _ } ->
      let rec go acc = function
        | [] ->
            let s = fresh_slot ctx in
            Instr.Let_simple
              ( s,
                Instr.Sarray_lit (Array.of_list (List.rev acc)),
                k (Instr.Aslot s) )
        | e :: es -> comp ctx e (fun ea -> go (ea :: acc) es)
      in
      go [] elements
  | Syntax.Core.ArraySplit { arr; idx; _ } ->
      comp ctx idx (fun ia ->
          comp ctx arr (fun aa ->
              let s = fresh_slot ctx in
              Instr.Let_simple
                (s, Instr.Sarray_split (aa, ia), k (Instr.Aslot s))))
  | Syntax.Core.ArrayMerge { arr1; arr2; _ } ->
      comp ctx arr1 (fun a1 ->
          comp ctx arr2 (fun a2 ->
              let s = fresh_slot ctx in
              Instr.Let_simple
                (s, Instr.Sarray_merge (a1, a2), k (Instr.Aslot s))))
  | Syntax.Core.Tuple { elements; _ } ->
      let rec go acc = function
        | [] ->
            let s = fresh_slot ctx in
            Instr.Let_simple
              (s, Instr.Stuple (Array.of_list (List.rev acc)), k (Instr.Aslot s))
        | e :: es -> comp ctx e (fun ea -> go (ea :: acc) es)
      in
      go [] elements
  | Syntax.Core.TupleProj { tuple; index; _ } ->
      comp ctx tuple (fun ta ->
          let s = fresh_slot ctx in
          Instr.Let_simple (s, Instr.Stuple_proj (ta, index), k (Instr.Aslot s)))
  (* Theorem W+: a gate is evaluated at a quantum frontier only, by
     [Segment]; compiled code runs at classical ones. *)
  | Syntax.Core.Gate1 _ | Syntax.Core.Gate2 _ | Syntax.Core.Gate3 _ ->
      raise (Value.Wrong "a gate at a classical frontier")
  (* A crossing is [gen γ { let p1 = e1 in … let-init[γ] x = M1 in M2 }]:
     ANF's lets and then (E-Init), all evaluated when the [gen] is reached. Its
     value is the crossing itself, not a generator. A [let-meas] is evaluated
     at a quantum frontier, by [Segment]. *)
  | Syntax.Core.TransGen { trans_var; body; _ }
    when Typing.Predicates.is_crossing_body trans_var body ->
      comp_crossing ctx trans_var body k
  (* (E-Gen): the body is evaluated here, once, in the current frame, and the
     generator value wraps its value. Instantiation never runs the body again,
     so the body needs no block of its own. *)
  | Syntax.Core.TransGen { trans_var; direction; body; _ } ->
      comp ctx body (fun a ->
          let s = fresh_slot ctx in
          Instr.Let_simple
            (s, Instr.Smkgen (trans_var, direction, a), k (Instr.Aslot s)))
  (* (E-Quote): build the body now. The escapes at depth 1 are compiled as
     ordinary code of this frame and run here, in build order, before the
     template is assembled; build has no effect, so running them all first
     and then assembling is the same as interleaving. *)
  | Syntax.Core.Quote { trans_var; body; _ } ->
      let captured = captured_slots ctx t in
      let lay = new_layout () in
      walk ctx lay 1 body (fun () ->
          let s = fresh_slot ctx in
          Instr.Let_simple
            ( s,
              Instr.Squote (trans_var, template_of lay body captured),
              k (Instr.Aslot s) ))
  | Syntax.Core.LetInit { trans_var; _ } | Syntax.Core.LetMeas { trans_var; _ }
    ->
      raise (Value.Wrong ("a crossing at " ^ trans_var ^ " outside its gen"))
  (* (w2) *)
  | Syntax.Core.Unquote _ -> raise (Value.Wrong "(w2) an escape at depth 0")
  | Syntax.Core.TransInst { expr; trans_seq; _ } ->
      comp ctx expr (fun gen_a -> comp_inst ctx gen_a trans_seq k)
  | Syntax.Core.Dispatch { code; _ } ->
      comp ctx code (fun code_a ->
          let s = fresh_slot ctx in
          Instr.Dispatch (s, code_a, k (Instr.Aslot s)))

(* (E-Init): the right-hand side is evaluated when the crossing is reached,
   and the continuation, which binds [var], is built at depth 1. *)
and comp_crossing ctx cls (body : Syntax.Core.term)
    (k : Instr.atom -> Instr.code) : Instr.code =
  match body with
  | Syntax.Core.Let { pat; value; body; _ } ->
      scoped ctx
        (fun k ->
          comp_let ctx pat value (fun () -> comp_crossing ctx cls body k))
        k
  | Syntax.Core.LetInit { var; init_state = rhs; body = cont; _ } ->
      comp ctx rhs (fun rhs_a ->
          let captured = captured_slots ctx body in
          let lay = new_layout () in
          let var_slot = ref 0 in
          scoped_unit ctx
            (fun k' ->
              let vs = bind ctx var in
              var_slot := vs;
              Instr.Let_simple (vs, Instr.Sfresh var, walk ctx lay 1 cont k'))
            (fun () ->
              let crossing =
                {
                  Instr.cls;
                  rhs = rhs_a;
                  var;
                  var_slot = !var_slot;
                  continuation = template_of lay cont captured;
                }
              in
              let s = fresh_slot ctx in
              Instr.Let_simple (s, Instr.Sinit crossing, k (Instr.Aslot s))))
  | Syntax.Core.LetMeas _ ->
      raise (Value.Wrong ("(E-Meas) at " ^ cls ^ ", a classical frontier"))
  | _ -> raise (Value.Wrong ("a crossing at " ^ cls ^ " without its init/meas"))

(* [walk ctx lay depth t k]: the build of [t] at [depth] >= 1, compiled. It
   emits only what a build needs to run: a fresh name for each binder (bound in
   [ctx] to its slot over the binder's scope, since an escape under the binder
   refers to it in its own quotes) and the code of each escape at depth 1,
   whose value goes into the hole ((B-Esc1)). The term itself is assembled at
   run time ([Staging.assemble]), visiting subterms in the same order. *)
and walk ctx (lay : layout) (depth : int) (t : Syntax.Core.term)
    (k : unit -> Instr.code) : Instr.code =
  let w = walk ctx lay depth in
  let rec seq ts k =
    match ts with [] -> k () | t :: ts -> w t (fun () -> seq ts k)
  in
  match t with
  (* (B-Var), (B-Lit) *)
  | Syntax.Core.Int _ | Syntax.Core.Bool _ | Syntax.Core.Var _ -> k ()
  (* (B-Abs) *)
  | Syntax.Core.Abs { param; body; _ } ->
      under_binders ctx lay param (fun k' -> w body k') k
  (* (B-Cong) *)
  | Syntax.Core.App { func; arg; _ } -> seq [ func; arg ] k
  | Syntax.Core.Let { pat; value; body; _ } ->
      w value (fun () -> under_binders ctx lay pat (fun k' -> w body k') k)
  | Syntax.Core.LetRec { var; value; body; _ } -> (
      match Staging.strip_ascription value with
      | Syntax.Core.Abs { param; body = fbody; _ } ->
          under_binders ctx lay (Syntax.Core.PatVar var)
            (fun k' ->
              under_binders ctx lay param
                (fun k'' -> w fbody k'')
                (fun () -> w body k'))
            k
      | _ -> unsupported "let-rec value must be a lambda")
  | Syntax.Core.If { cond; then_branch; else_branch; _ } ->
      seq [ cond; then_branch; else_branch ] k
  | Syntax.Core.BinOp { left; right; _ } -> seq [ left; right ] k
  | Syntax.Core.UnOp { arg = a; _ }
  | Syntax.Core.TupleProj { tuple = a; _ }
  | Syntax.Core.ArrayLength { arr = a; _ }
  | Syntax.Core.Ascribe { expr = a; _ }
  | Syntax.Core.TransGen { body = a; _ }
  | Syntax.Core.TransInst { expr = a; _ }
  | Syntax.Core.Dispatch { code = a; _ } ->
      w a k
  | Syntax.Core.Tuple { elements; _ } | Syntax.Core.ArrayLit { elements; _ } ->
      seq elements k
  | Syntax.Core.ArrayNew { size; init; _ } -> seq [ size; init ] k
  | Syntax.Core.ArrayGet { arr; idx; _ }
  | Syntax.Core.ArraySplit { arr; idx; _ } ->
      seq [ idx; arr ] k
  | Syntax.Core.ArraySet { arr; idx; value; _ } -> seq [ idx; value; arr ] k
  | Syntax.Core.ArrayMerge { arr1; arr2; _ } -> seq [ arr1; arr2 ] k
  | Syntax.Core.Gate1 { target; state; _ } -> seq [ target; state ] k
  | Syntax.Core.Gate2 { control; target; state; _ } ->
      seq [ control; target; state ] k
  | Syntax.Core.Gate3 { control1; control2; target; state; _ } ->
      seq [ control1; control2; target; state ] k
  (* (B-Quote) *)
  | Syntax.Core.Quote { body; _ } -> walk ctx lay (depth + 1) body k
  (* (B-Esc1) *)
  | Syntax.Core.Unquote { code; _ } when depth = 1 ->
      comp ctx code (fun a ->
          lay.holes <- a :: lay.holes;
          k ())
  (* (B-EscS) *)
  | Syntax.Core.Unquote { code; _ } -> walk ctx lay (depth - 1) code k
  (* (B-Cross) *)
  | Syntax.Core.LetInit { var; init_state = rhs; body; _ }
  | Syntax.Core.LetMeas { var; quantum_val = rhs; body; _ } ->
      w rhs (fun () ->
          under_binders ctx lay (Syntax.Core.PatVar var)
            (fun k' -> walk ctx lay (depth + 1) body k')
            k)

(* The binders of [pat], in [Staging.pattern_vars] order, each in a slot
   holding its fresh name, in scope over [inner] only. *)
and under_binders ctx (lay : layout) (pat : Syntax.Core.pattern)
    (inner : (unit -> Instr.code) -> Instr.code) (k : unit -> Instr.code) :
    Instr.code =
  scoped_unit ctx
    (fun k' ->
      let rec go = function
        | [] -> inner k'
        | x :: xs ->
            let s = bind ctx x in
            lay.binders <- s :: lay.binders;
            Instr.Let_simple (s, Instr.Sfresh x, go xs)
      in
      go (Staging.pattern_vars pat))
    k

(* [comp_tail ctx t]: compile [t] in tail position (produces the block
   result), so applications become [Tail_app]. *)
and comp_tail ctx (t : Syntax.Core.term) : Instr.code =
  match t with
  | Syntax.Core.Int _ | Syntax.Core.Bool _ -> comp ctx t (fun a -> Instr.Ret a)
  | Syntax.Core.Var _ | Syntax.Core.BinOp _ | Syntax.Core.UnOp _ ->
      comp ctx t (fun a -> Instr.Ret a)
  | Syntax.Core.Let { pat; value; body; _ } ->
      scoped_tail ctx (fun () ->
          comp_let ctx pat value (fun () -> comp_tail ctx body))
  | Syntax.Core.If { cond; then_branch; else_branch; _ } ->
      comp ctx cond (fun c ->
          let branch_env = ctx.env in
          let then_code = comp_tail ctx then_branch in
          ctx.env <- branch_env;
          let else_code = comp_tail ctx else_branch in
          ctx.env <- branch_env;
          Instr.If (c, then_code, else_code))
  | Syntax.Core.Ascribe { expr; _ } -> comp_tail ctx expr
  | Syntax.Core.Abs _ -> comp ctx t (fun a -> Instr.Ret a)
  | Syntax.Core.App { func; arg; _ } ->
      comp ctx func (fun f -> comp ctx arg (fun a -> Instr.Tail_app (f, a)))
  | Syntax.Core.LetRec { var; value; body; _ } ->
      scoped_tail ctx (fun () ->
          comp_letrec ctx var value (fun () -> comp_tail ctx body))
  | Syntax.Core.ArrayNew _ | Syntax.Core.ArrayGet _ | Syntax.Core.ArraySet _
  | Syntax.Core.ArrayLength _ | Syntax.Core.ArrayLit _
  | Syntax.Core.ArraySplit _ | Syntax.Core.ArrayMerge _ | Syntax.Core.Tuple _
  | Syntax.Core.TupleProj _ ->
      comp ctx t (fun a -> Instr.Ret a)
  | Syntax.Core.Gate1 _ | Syntax.Core.Gate2 _ | Syntax.Core.Gate3 _
  | Syntax.Core.TransGen _ | Syntax.Core.Quote _ | Syntax.Core.LetInit _
  | Syntax.Core.LetMeas _ ->
      comp ctx t (fun a -> Instr.Ret a)
  | Syntax.Core.Unquote _ -> comp ctx t (fun a -> Instr.Ret a)
  | Syntax.Core.TransInst { expr; trans_seq; _ } ->
      comp ctx expr (fun gen_a ->
          comp_inst ctx gen_a trans_seq (fun a -> Instr.Ret a))
  | Syntax.Core.Dispatch { code; _ } ->
      comp ctx code (fun code_a ->
          let s = fresh_slot ctx in
          Instr.Dispatch (s, code_a, Instr.Ret (Instr.Aslot s)))

(* Instantiation acts on the generator's value and never re-runs its body.
   [@[β]] is (E-InsR): the value itself, since nothing reads a classifier.
   [@[]] is (E-InsE): open the value, a quote's code, and run it once; a value
   that is itself a generator stays one (no further peeling, unlike
   dispatch). *)
and comp_inst ctx (gen_a : Instr.atom) (trans_seq : Ty.Transition.t list)
    (k : Instr.atom -> Instr.code) : Instr.code =
  let v = fresh_slot ctx in
  match trans_seq with
  | [ _ ] -> Instr.Let_simple (v, Instr.Sgen_value gen_a, k (Instr.Aslot v))
  | [] ->
      let s = fresh_slot ctx in
      Instr.Let_simple
        ( v,
          Instr.Sgen_value gen_a,
          Instr.Open (s, Instr.Aslot v, k (Instr.Aslot s)) )
  | _ -> unsupported "instantiation with more than one classifier"

and comp_let ctx (pat : Syntax.Core.pattern) (value : Syntax.Core.term)
    (kcont : unit -> Instr.code) : Instr.code =
  comp ctx value (fun a -> bind_pattern ctx pat a kcont)

and bind_pattern ctx (pat : Syntax.Core.pattern) (a : Instr.atom)
    (kcont : unit -> Instr.code) : Instr.code =
  match pat with
  | Syntax.Core.PatWildcard -> kcont ()
  | Syntax.Core.PatVar x ->
      let s = bind ctx x in
      Instr.Let_simple (s, Instr.Satom a, kcont ())
  | Syntax.Core.PatTuple pats ->
      let rec go i = function
        | [] -> kcont ()
        | p :: ps ->
            let s = fresh_slot ctx in
            Instr.Let_simple
              ( s,
                Instr.Stuple_proj (a, i),
                bind_pattern ctx p (Instr.Aslot s) (fun () -> go (i + 1) ps) )
      in
      go 0 pats

and comp_letrec ctx (var : string) (value : Syntax.Core.term)
    (kcont : unit -> Instr.code) : Instr.code =
  match value with
  | Syntax.Core.Abs { param; body; _ } ->
      (* Bind [var] before building the block: [captured] includes [var], and
         the knot is tied at runtime by [Let_rec_closure]. *)
      let s_self = bind ctx var in
      let captured = Set.to_list (Syntax.Core.free_term_vars value) in
      let block = compile_lambda param body captured in
      let src = Array.of_list (List.map captured ~f:(fun n -> lookup ctx n)) in
      Instr.Let_rec_closure (s_self, block, src, kcont ())
  | _ ->
      (* Key Constraint 1: let-rec values are syntactic lambdas. *)
      unsupported "let-rec value must be a lambda"

and compile_lambda (param : Syntax.Core.pattern) (body : Syntax.Core.term)
    (captured_names : string list) : Instr.block =
  (* New block context: slot 0 = param; slots 1..k = captured (in order). *)
  let ctx' = fresh_ctx () in
  let _param_slot =
    match param with
    | Syntax.Core.PatVar x -> bind ctx' x
    | Syntax.Core.PatWildcard -> fresh_slot ctx'
    | Syntax.Core.PatTuple _ ->
        (* Destructured from slot 0 at the start of the body, after the
           captures have taken slots 1..k. *)
        let s = fresh_slot ctx' in
        s
  in
  List.iter captured_names ~f:(fun name -> ignore (bind ctx' name));
  let body_code =
    match param with
    | Syntax.Core.PatTuple pats ->
        bind_pattern ctx' (Syntax.Core.PatTuple pats) (Instr.Aslot 0) (fun () ->
            comp_tail ctx' body)
    | _ -> comp_tail ctx' body
  in
  Instr.make_block ~n_slots:ctx'.n_slots body_code

let compile (term : Syntax.Core.term) : Instr.program =
  let ctx = fresh_ctx () in
  let body = comp_tail ctx term in
  { Instr.entry = Instr.make_block ~n_slots:ctx.n_slots body }

(* Slots: [params], then the literals, in the order given; the layout the
   machine's [open_code] builds. A name free in [tm] that is neither is a
   symbolic variable at an evaluation position: the code was still open. *)
let translate ~(params : string list) ~(lits : string list)
    (tm : Syntax.Core.term) : Instr.block =
  let ctx = fresh_ctx () in
  List.iter params ~f:(fun x -> ignore (bind ctx x));
  List.iter lits ~f:(fun x -> ignore (bind ctx x));
  Instr.make_block ~n_slots:ctx.n_slots (comp_tail ctx tm)
