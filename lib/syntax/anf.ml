(* Design and invariants: docs/design/anf.md. *)

open! Base

let rec is_atom (t : Core.term) : bool =
  match t with
  | Core.Var _ | Core.Int _ | Core.Bool _ -> true
  | Core.Tuple { elements = []; _ } -> true
  | Core.Abs _ -> true (* lambdas are values in CBV; no need to hoist *)
  | Core.Ascribe { expr; _ } -> is_atom expr (* erased at runtime *)
  | _ -> false

let is_barrier (t : Core.term) : bool =
  match t with
  | Core.Quote _ | Core.TransGen _ | Core.LetInit _ | Core.LetMeas _
  | Core.Unquote _ ->
      true
  | _ -> false

let effect_free = Region_shapes.effect_free

let is_pure_classical_region_value =
  Region_shapes.is_pure_classical_region_value

(* Annotates the binders [norm_name] introduces. *)

let ty_of (t : Core.term) : Ty.t option =
  match t with
  | Core.Int _ -> Some Ty.TInt
  | Core.Bool _ -> Some Ty.TBool
  | Core.Var { ty; _ }
  | Core.Abs { ty; _ }
  | Core.App { ty; _ }
  | Core.Let { ty; _ }
  | Core.LetRec { ty; _ }
  | Core.BinOp { ty; _ }
  | Core.UnOp { ty; _ }
  | Core.If { ty; _ }
  | Core.ArrayNew { ty; _ }
  | Core.ArrayGet { ty; _ }
  | Core.ArraySet { ty; _ }
  | Core.ArrayLength { ty; _ }
  | Core.ArrayLit { ty; _ }
  | Core.LetInit { ty; _ }
  | Core.LetMeas { ty; _ }
  | Core.Quote { ty; _ }
  | Core.Unquote { ty; _ }
  | Core.Gate1 { ty; _ }
  | Core.Gate2 { ty; _ }
  | Core.Gate3 { ty; _ }
  | Core.Tuple { ty; _ }
  | Core.TupleProj { ty; _ }
  | Core.ArraySplit { ty; _ }
  | Core.ArrayMerge { ty; _ }
  | Core.Ascribe { ty; _ }
  | Core.TransGen { ty; _ }
  | Core.TransInst { ty; _ }
  | Core.Dispatch { ty; _ } ->
      ty

let all_names (t : Core.term) : Set.M(String).t =
  let acc = ref (Set.empty (module String)) in
  let add n = acc := Set.add !acc n in
  let add_list = List.iter ~f:add in
  let rec pat = function
    | Core.PatVar v -> add v
    | Core.PatWildcard -> ()
    | Core.PatTuple ps -> List.iter ps ~f:pat
  in
  let rec go (t : Core.term) =
    match t with
    | Core.Var { name; _ } -> add name
    | Core.Int _ | Core.Bool _ -> ()
    | Core.Abs { param; body; _ } ->
        pat param;
        go body
    | Core.App { func; arg; _ } ->
        go func;
        go arg
    | Core.Let { pat = p; value; body; _ } ->
        pat p;
        go value;
        go body
    | Core.LetRec { var; value; body; _ } ->
        add var;
        go value;
        go body
    | Core.BinOp { left; right; _ } ->
        go left;
        go right
    | Core.UnOp { arg; _ } -> go arg
    | Core.If { cond; then_branch; else_branch; _ } ->
        go cond;
        go then_branch;
        go else_branch
    | Core.Tuple { elements; _ } | Core.ArrayLit { elements; _ } ->
        List.iter elements ~f:go
    | Core.TupleProj { tuple; _ } -> go tuple
    | Core.ArrayNew { size; init; _ } ->
        go size;
        go init
    | Core.ArrayGet { arr; idx; _ } | Core.ArraySplit { arr; idx; _ } ->
        go arr;
        go idx
    | Core.ArraySet { arr; idx; value; _ } ->
        go arr;
        go idx;
        go value
    | Core.ArrayLength { arr; _ } -> go arr
    | Core.ArrayMerge { arr1; arr2; _ } ->
        go arr1;
        go arr2
    | Core.LetInit { trans_var; var; init_state; capturing; body; _ } ->
        add trans_var;
        add var;
        add_list (Option.value capturing ~default:[]);
        go init_state;
        go body
    | Core.LetMeas { trans_var; var; quantum_val; capturing; body; _ } ->
        add trans_var;
        add var;
        add_list (Option.value capturing ~default:[]);
        go quantum_val;
        go body
    | Core.Quote { trans_var; capturing; body; _ } ->
        add trans_var;
        add_list (Option.value capturing ~default:[]);
        go body
    | Core.Unquote { trans_var; code; _ } ->
        add trans_var;
        go code
    | Core.Gate1 { target; state; _ } ->
        go target;
        go state
    | Core.Gate2 { control; target; state; _ } ->
        go control;
        go target;
        go state
    | Core.Gate3 { control1; control2; target; state; _ } ->
        go control1;
        go control2;
        go target;
        go state
    | Core.Ascribe { expr; _ } -> go expr
    | Core.TransGen { trans_var; body; _ } ->
        add trans_var;
        go body
    | Core.TransInst { expr; _ } -> go expr
    | Core.Dispatch { code; _ } -> go code
  in
  go t;
  !acc

let make_fresh (avoid0 : Set.M(String).t) : unit -> string =
  let avoid = ref avoid0 in
  (* [next] is a monotone search cursor: on a collision [try_k] skips that index
     (so some [a_k] may be passed over and never used), while [avoid] is what
     actually prevents reuse of any name already allocated or present in the
     term. The two together keep allocated binders pairwise distinct and disjoint
     from existing names (the Barendregt invariant). *)
  let next = ref 0 in
  fun () ->
    let rec try_k k =
      let cand = Printf.sprintf "a_%d" k in
      if Set.mem !avoid cand then try_k (k + 1) else (cand, k)
    in
    let cand, k = try_k !next in
    next := k + 1;
    avoid := Set.add !avoid cand;
    cand

(* Look THROUGH the transparent wrappers ([Ascribe], [TransInst], [TransGen])
   so a wrapper-hidden direct lambda head is still recognised. [spine_head]
   returns the innermost non-App / non-wrapper head; [collect_args] returns the
   applied arguments in order. Used by the (C1) β reduction guard. *)
let rec spine_head (t : Core.term) : Core.term =
  match t with
  | Core.App { func; _ } -> spine_head func
  | Core.Ascribe { expr; _ }
  | Core.TransInst { expr; _ }
  | Core.TransGen { body = expr; _ } ->
      spine_head expr
  | _ -> t

let rec collect_args (t : Core.term) : Core.term list =
  match t with
  | Core.App { func; arg; _ } -> collect_args func @ [ arg ]
  | Core.Ascribe { expr; _ }
  | Core.TransInst { expr; _ }
  | Core.TransGen { body = expr; _ } ->
      collect_args expr
  | _ -> []

(* Resolve a region value to the underlying lambda by following region-let
   aliases ([let h = f]), literal-tuple projections ([let g = pr.0] where
   [pr = (Abs, …)]), and nested lets ([let g = (let f = Abs in f)]): the
   non-[Abs] head shapes through which an applied region lambda would otherwise
   leak its region-bound names. Returns [None] for a head that is genuinely
   runtime-selected (an [if _ then _ else _] builder, or any unrecognised
   shape); that case is not inlined and is left for eval to resolve at
   runtime.

   [lenv] holds the region-let bindings seen so far on the spine ([x ↦ value]),
   threaded down [norm_region]'s region [let] arm. *)
let rec resolve_region_lambda (lenv : Core.term Map.M(String).t) (t : Core.term)
    : Core.term option =
  match t with
  | Core.Abs _ -> Some t
  | Core.Var { name; _ } ->
      Map.find lenv name |> Option.bind ~f:(resolve_region_lambda lenv)
  | Core.TupleProj { tuple; index; _ } -> (
      match resolve_region_tuple lenv tuple with
      | Some elts ->
          List.nth elts index |> Option.bind ~f:(resolve_region_lambda lenv)
      | None -> None)
  | Core.Let { pat = Core.PatVar p; value; body; _ } ->
      (* nested let: bind then resolve the body's head *)
      resolve_region_lambda (Map.set lenv ~key:p ~data:value) body
  | Core.Ascribe { expr; _ } | Core.TransInst { expr; _ } ->
      resolve_region_lambda lenv expr
  | _ -> None

and resolve_region_tuple (lenv : Core.term Map.M(String).t) (t : Core.term) :
    Core.term list option =
  match t with
  | Core.Tuple { elements; _ } -> Some elements
  | Core.Var { name; _ } ->
      Map.find lenv name |> Option.bind ~f:(resolve_region_tuple lenv)
  | Core.Ascribe { expr; _ } | Core.TransInst { expr; _ } ->
      resolve_region_tuple lenv expr
  | _ -> None

(* A region [let x = value in body] rebinds the threaded register to [x] when
   [value] produces the next register state: a gate over the current register, or
   an application consuming it ([f q]). Mirrors how eval threads the register as
   it accumulates the quantum residual, so (A) copy-prop catches aliases of
   intermediate register states,
   not only the original LetInit register. Aliases ([let x = qstate_var]) are
   handled by (A) itself, so they need not rebind here. *)
let rec threads_register (qstate_var : string) (t : Core.term) : bool =
  match t with
  | Core.Var { name; _ } -> String.equal name qstate_var
  | Core.Gate1 { state; _ } | Core.Gate2 { state; _ } | Core.Gate3 { state; _ }
    ->
      threads_register qstate_var state
  | Core.App { arg = Core.Var { name; _ }; _ } -> String.equal name qstate_var
  | Core.Ascribe { expr; _ } -> threads_register qstate_var expr
  | _ -> false

(** [freshen_term ~fresh t] returns a capture-avoiding copy of [t] with every
    binder renamed to a globally fresh name (minted via the injected [fresh]).
    Needed by the C1' abstract-value-head β: unlike C1's literal-[Abs] head
    (which has no surviving [let] binding), C1' inlines a region-let-bound
    lambda whose original [let x = Abs] binding STAYS in place, so a naive copy
    would duplicate the lambda's internal binders (a Barendregt violation: the
    evaluator's naive subst assumes globally-unique names). Freshening the
    inlined copy restores uniqueness and is α-equivalent, hence eval-neutral. *)
let freshen_term ~(fresh : unit -> string) (t : Core.term) : Core.term =
  let rec freshen (env : string Map.M(String).t) (t : Core.term) : Core.term =
    let rn name = Option.value (Map.find env name) ~default:name in
    let rec freshen_pat (env : string Map.M(String).t) (p : Core.pattern) :
        string Map.M(String).t * Core.pattern =
      match p with
      | Core.PatVar v ->
          let v' = fresh () in
          (Map.set env ~key:v ~data:v', Core.PatVar v')
      | Core.PatWildcard -> (env, Core.PatWildcard)
      | Core.PatTuple ps ->
          let env', ps_rev =
            List.fold ps ~init:(env, []) ~f:(fun (e, acc) sub ->
                let e', sub' = freshen_pat e sub in
                (e', sub' :: acc))
          in
          (env', Core.PatTuple (List.rev ps_rev))
    in
    let cap opt = Option.map opt ~f:(List.map ~f:(fun c -> rn c)) in
    match t with
    | Core.Var { name; ty } -> Core.Var { name = rn name; ty }
    | Core.Int _ | Core.Bool _ -> t
    | Core.Abs { param; param_ty; body; ty } ->
        let env', param' = freshen_pat env param in
        Core.Abs { param = param'; param_ty; body = freshen env' body; ty }
    | Core.App { func; arg; ty } ->
        Core.App { func = freshen env func; arg = freshen env arg; ty }
    | Core.Let { pat; var_ty; value; body; ty } ->
        let value' = freshen env value in
        let env', pat' = freshen_pat env pat in
        Core.Let
          { pat = pat'; var_ty; value = value'; body = freshen env' body; ty }
    | Core.LetRec { var; var_ty; value; body; ty } ->
        let var' = fresh () in
        let env' = Map.set env ~key:var ~data:var' in
        Core.LetRec
          {
            var = var';
            var_ty;
            value = freshen env' value;
            body = freshen env' body;
            ty;
          }
    | Core.BinOp { op; left; right; ty } ->
        Core.BinOp
          { op; left = freshen env left; right = freshen env right; ty }
    | Core.UnOp { op; arg; ty } -> Core.UnOp { op; arg = freshen env arg; ty }
    | Core.If { cond; then_branch; else_branch; ty } ->
        Core.If
          {
            cond = freshen env cond;
            then_branch = freshen env then_branch;
            else_branch = freshen env else_branch;
            ty;
          }
    | Core.Tuple { elements; ty } ->
        Core.Tuple { elements = List.map elements ~f:(freshen env); ty }
    | Core.TupleProj { tuple; index; ty } ->
        Core.TupleProj { tuple = freshen env tuple; index; ty }
    | Core.ArrayLit { elements; ty } ->
        Core.ArrayLit { elements = List.map elements ~f:(freshen env); ty }
    | Core.ArrayNew { size; init; ty } ->
        Core.ArrayNew { size = freshen env size; init = freshen env init; ty }
    | Core.ArrayGet { arr; idx; ty } ->
        Core.ArrayGet { arr = freshen env arr; idx = freshen env idx; ty }
    | Core.ArraySet { arr; idx; value; ty } ->
        Core.ArraySet
          {
            arr = freshen env arr;
            idx = freshen env idx;
            value = freshen env value;
            ty;
          }
    | Core.ArrayLength { arr; ty } ->
        Core.ArrayLength { arr = freshen env arr; ty }
    | Core.ArraySplit { arr; idx; ty } ->
        Core.ArraySplit { arr = freshen env arr; idx = freshen env idx; ty }
    | Core.ArrayMerge { arr1; arr2; ty } ->
        Core.ArrayMerge { arr1 = freshen env arr1; arr2 = freshen env arr2; ty }
    | Core.LetInit { trans_var; var; var_ty; init_state; capturing; body; ty }
      ->
        let init_state' = freshen env init_state in
        let var' = fresh () in
        let env' = Map.set env ~key:var ~data:var' in
        Core.LetInit
          {
            trans_var;
            var = var';
            var_ty;
            init_state = init_state';
            capturing = cap capturing;
            body = freshen env' body;
            ty;
          }
    | Core.LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty }
      ->
        let quantum_val' = freshen env quantum_val in
        let var' = fresh () in
        let env' = Map.set env ~key:var ~data:var' in
        Core.LetMeas
          {
            trans_var;
            var = var';
            var_ty;
            quantum_val = quantum_val';
            capturing = cap capturing;
            body = freshen env' body;
            ty;
          }
    | Core.Quote { trans_var; capturing; body; ty } ->
        Core.Quote
          { trans_var; capturing = cap capturing; body = freshen env body; ty }
    | Core.Unquote { trans_var; code; ty } ->
        Core.Unquote { trans_var; code = freshen env code; ty }
    | Core.Gate1 { gate; target; state; ty } ->
        Core.Gate1
          { gate; target = freshen env target; state = freshen env state; ty }
    | Core.Gate2 { gate; control; target; state; ty } ->
        Core.Gate2
          {
            gate;
            control = freshen env control;
            target = freshen env target;
            state = freshen env state;
            ty;
          }
    | Core.Gate3 { gate; control1; control2; target; state; ty } ->
        Core.Gate3
          {
            gate;
            control1 = freshen env control1;
            control2 = freshen env control2;
            target = freshen env target;
            state = freshen env state;
            ty;
          }
    | Core.Ascribe { expr; ascribed_ty; ty } ->
        Core.Ascribe { expr = freshen env expr; ascribed_ty; ty }
    | Core.TransGen { trans_var; direction; body; ty } ->
        Core.TransGen { trans_var; direction; body = freshen env body; ty }
    | Core.TransInst { expr; trans_seq; ty } ->
        Core.TransInst { expr = freshen env expr; trans_seq; ty }
    | Core.Dispatch { code; ty } ->
        Core.Dispatch { code = freshen env code; ty }
  in
  freshen (Map.empty (module String)) t

(* The norm family, parameterised by an INJECTED [fresh] allocator threaded
   explicitly through every call. Lifted to top level so [region_normalize] can
   re-run [norm_region] on a region sub-term sharing the program-wide [fresh],
   so minted [a_k] cannot collide with names the first {!normalize} already
   allocated. *)

(** [norm ~fresh t k] normalises [t] in continuation-passing style: [k] receives
    the ANF-shaped result. Strict primitives (application, binops, array/tuple
    operations) name their non-atomic operands via [norm_name] in
    [Semantics.Eval]'s evaluation order, so hoisting never reorders effects;
    binders ([Let]/[LetRec]/[Abs]) recurse into value and body/tail positions,
    flattening let-of-let. [LetInit] descends into [norm_region] for its region
    body; the stage barriers ([Quote], [TransGen], [Unquote], gates outside a
    region) are left opaque. *)
let rec norm ~(fresh : unit -> string) (t : Core.term)
    (k : Core.term -> Core.term) : Core.term =
  match t with
  | Core.Var _ | Core.Int _ | Core.Bool _ -> k t
  | Core.Tuple { elements = []; _ } -> k t
  | Core.Let { pat; var_ty; value; body; ty } ->
      norm ~fresh value (fun v ->
          Core.Let { pat; var_ty; value = v; body = norm ~fresh body k; ty })
  | Core.LetRec { var; var_ty; value; body; ty } ->
      Core.LetRec
        {
          var;
          var_ty;
          value = norm_term ~fresh value;
          body = norm ~fresh body k;
          ty;
        }
  | Core.Abs { param; param_ty; body; ty } ->
      k (Core.Abs { param; param_ty; body = norm_term ~fresh body; ty })
  | Core.App { func; arg; ty } ->
      norm_name ~fresh func (fun f ->
          norm_name ~fresh arg (fun a -> k (Core.App { func = f; arg = a; ty })))
  | Core.BinOp { op; left; right; ty } ->
      norm_name ~fresh left (fun l ->
          norm_name ~fresh right (fun r ->
              k (Core.BinOp { op; left = l; right = r; ty })))
  | Core.UnOp { op; arg; ty } ->
      norm_name ~fresh arg (fun a -> k (Core.UnOp { op; arg = a; ty }))
  | Core.If { cond; then_branch; else_branch; ty } ->
      norm_name ~fresh cond (fun c ->
          k
            (Core.If
               {
                 cond = c;
                 then_branch = norm_term ~fresh then_branch;
                 else_branch = norm_term ~fresh else_branch;
                 ty;
               }))
  | Core.ArrayNew { size; init; ty } ->
      norm_name ~fresh size (fun s ->
          norm_name ~fresh init (fun i ->
              k (Core.ArrayNew { size = s; init = i; ty })))
  | Core.ArrayGet { arr; idx; ty } ->
      norm_name ~fresh idx (fun i ->
          norm_name ~fresh arr (fun a ->
              k (Core.ArrayGet { arr = a; idx = i; ty })))
  | Core.ArraySet { arr; idx; value; ty } ->
      norm_name ~fresh idx (fun i ->
          norm_name ~fresh value (fun v ->
              norm_name ~fresh arr (fun a ->
                  k (Core.ArraySet { arr = a; idx = i; value = v; ty }))))
  | Core.ArrayLength { arr; ty } ->
      norm_name ~fresh arr (fun a -> k (Core.ArrayLength { arr = a; ty }))
  | Core.ArraySplit { arr; idx; ty } ->
      norm_name ~fresh idx (fun i ->
          norm_name ~fresh arr (fun a ->
              k (Core.ArraySplit { arr = a; idx = i; ty })))
  | Core.ArrayMerge { arr1; arr2; ty } ->
      norm_name ~fresh arr1 (fun a1 ->
          norm_name ~fresh arr2 (fun a2 ->
              k (Core.ArrayMerge { arr1 = a1; arr2 = a2; ty })))
  | Core.ArrayLit { elements; ty } ->
      norm_names ~fresh elements (fun es ->
          k (Core.ArrayLit { elements = es; ty }))
  | Core.Tuple { elements; ty } ->
      norm_names ~fresh elements (fun es ->
          k (Core.Tuple { elements = es; ty }))
  | Core.TupleProj { tuple; index; ty } ->
      norm_name ~fresh tuple (fun tp ->
          k (Core.TupleProj { tuple = tp; index; ty }))
  | Core.Ascribe { expr; ascribed_ty; ty } ->
      norm ~fresh expr (fun e -> k (Core.Ascribe { expr = e; ascribed_ty; ty }))
  | Core.TransInst { expr; trans_seq; ty } ->
      norm ~fresh expr (fun e -> k (Core.TransInst { expr = e; trans_seq; ty }))
  | Core.Dispatch { code; ty } ->
      norm ~fresh code (fun c -> k (Core.Dispatch { code = c; ty }))
  (* The measured register expression ends a quantum region, so it is left
     opaque; the body is the post-measurement classical continuation. *)
  | Core.LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty } ->
      k
        (Core.LetMeas
           {
             trans_var;
             var;
             var_ty;
             quantum_val;
             capturing;
             body = norm_term ~fresh body;
             ty;
           })
  (* [init_state] hoists land above the LetInit, in classical scope; the body is
     a quantum region, so it goes through [norm_region]. *)
  | Core.LetInit { trans_var; var; var_ty; init_state; capturing; body; ty } ->
      norm ~fresh init_state (fun s ->
          k
            (Core.LetInit
               {
                 trans_var;
                 var;
                 var_ty;
                 init_state = s;
                 capturing;
                 body = norm_region ~fresh ~qstate_var:var body;
                 ty;
               }))
  (* Stage boundaries: a Quote body is at the stage the quote enters and an
     Unquote body at the stage it returns to, so hoisting out of either would
     move work to another stage; a TransGen body is under its classifier's
     binder, which the hoisted terms may mention. Regions under quotes are
     reached by [region_normalize] instead. *)
  | Core.Quote _ | Core.TransGen _ | Core.Unquote _ -> k t
  (* gates only occur in regions, which [norm_region] handles *)
  | Core.Gate1 _ | Core.Gate2 _ | Core.Gate3 _ -> k t

(** [norm_region ~fresh ?lenv ~qstate_var t] walks the quantum-region spine in
    [eval]'s evaluation order, threading the register name [qstate_var] and the
    region-let alias environment [lenv]. A quantum stage has no [if], [let rec]
    or operators (the typing rule rejects them), so the spine holds only lets,
    gates, applications and the code forms; the shapes it does not dispatch on
    stay opaque. It DOES normalise the post-measurement classical continuation
    and the region [let] values that {!is_pure_classical_region_value} accepts,
    which [eval] evaluates call-by-value like any other value. *)
and norm_region ~(fresh : unit -> string) ?(lenv = Map.empty (module String))
    ~(qstate_var : string) (t : Core.term) : Core.term =
  match t with
  (* (A) qstate-alias copy-prop. Eval-neutral: the alias names an immutable
       register value. *)
  | Core.Let { pat = Core.PatVar v; value = Core.Var { name; _ }; body; _ }
    when String.equal name qstate_var ->
      norm_region ~fresh ~lenv ~qstate_var
        (Subst.subst v (Core.Var { name = qstate_var; ty = None }) body)
  (* (B) let-of-let flatten: vacuous scope-widening under Barendregt. *)
  | Core.Let
      { pat; value = Core.Let { pat = ip; value = e1; body = e2; _ }; body; _ }
    ->
      norm_region ~fresh ~lenv ~qstate_var
        (Core.Let
           {
             pat = ip;
             var_ty = None;
             value = e1;
             body = Core.Let { pat; var_ty = None; value = e2; body; ty = None };
             ty = None;
           })
  | Core.Let { pat; value; body; _ }
    when (not (List.is_empty (collect_args value)))
         (* require >= 1 arg: a bare [let f = Abs] is a value, NOT a redex —
              matching it here would make region_renormalize_fix loop forever. *)
         && (match spine_head value with Core.Abs _ -> true | _ -> false)
         && List.for_all (collect_args value) ~f:(fun a ->
             is_atom a || effect_free a) ->
      (* (C1) direct-Abs-head β: guarded so a non-atom/
           non-effect_free arg (e.g. a discarded gate) is NEVER erased. *)
      let reduced =
        List.fold (collect_args value) ~init:(spine_head value)
          ~f:(fun acc arg ->
            match acc with
            | Core.Abs { param; body = lb; _ } ->
                Subst.subst_pattern param arg lb
            | _ -> failwith "anf C1: over-application of direct lambda")
      in
      norm_region ~fresh ~lenv ~qstate_var
        (Core.Let { pat; var_ty = None; value = reduced; body; ty = None })
  | Core.Let { pat; value; body; _ }
    when (not (List.is_empty (collect_args value)))
         (* (C1') abstract-value head β: the spine head
              is NOT a literal [Abs] (else C1 above fires), but resolves through
              region-let aliases / literal-tuple projections / nested lets in
              [lenv] to an underlying [Abs]. β-reduce against that resolved
              lambda, reusing the C1 fold; an [if]-headed (runtime-selected)
              value resolves to [None] and is left opaque for eval to resolve at
              runtime. Guarded, exactly
              like C1, so a discarded Div/Mod arg is never erased. *)
         && (match spine_head value with Core.Abs _ -> false | _ -> true)
         && (match resolve_region_lambda lenv (spine_head value) with
           | Some (Core.Abs _) -> true
           | _ -> false)
         && List.for_all (collect_args value) ~f:(fun a ->
             is_atom a || effect_free a) ->
      let resolved =
        match resolve_region_lambda lenv (spine_head value) with
        | Some abs ->
            (* The resolved lambda's original [let x = Abs] binding STAYS in
                 place (unlike C1's literal-Abs head), so inline a CAPTURE-
                 AVOIDING copy: freshen its binders to keep names globally unique
                 (Barendregt), else a lambda with an internal binder duplicates
                 it. α-equivalent, hence eval-neutral. *)
            freshen_term ~fresh abs
        | None ->
            failwith "anf C1': resolver disagrees with guard (unreachable)"
      in
      let reduced =
        List.fold (collect_args value) ~init:resolved ~f:(fun acc arg ->
            match acc with
            | Core.Abs { param; body = lb; _ } ->
                Subst.subst_pattern param arg lb
            | _ -> failwith "anf C1': over-application of resolved lambda")
      in
      norm_region ~fresh ~lenv ~qstate_var
        (Core.Let { pat; var_ty = None; value = reduced; body; ty = None })
  | Core.Let { pat; value; body; _ }
    when (not (List.is_empty (collect_args value)))
         (* an application with a NON-[Abs] spine head carrying at least one
              NON-atomic argument: hoist the argument(s) into their own region
              lets so every operand is an atom. The non-[Abs]-head restriction is
              load-bearing: C1/C1' above own all Abs-headed redexes — including
              the ones they deliberately leave UNREDUCED (a discarded effectful
              arg, e.g. [(fn z -> 5) (1/0)]); atomizing those would force the
              discarded effect and change semantics. A non-[Abs] head (e.g. a
              [@[]]-collapsed circuit applied to a nested splice) is exactly the
              splice-miscompile shape this rewrite targets. Guarded on a non-atom
              arg so all-atom applications fall through unchanged (no rewrite, no
              loop). *)
         && (match spine_head value with Core.Abs _ -> false | _ -> true)
         && List.exists (collect_args value) ~f:(fun a -> not (is_atom a)) ->
      atomize_region_app ~fresh ~lenv ~qstate_var pat value body
  | Core.Let { pat; var_ty; value; body; ty } ->
      let value' =
        (* structural shapes stay opaque; only tuple and array values are
             normalised. *)
        if is_pure_classical_region_value value then norm_term ~fresh value
        else value
      in
      (* Re-thread the register for the body: when [value] produces the next
           register state (a gate over the current register, or an application
           consuming it), the binder [x] becomes the live register so (A)
           copy-prop catches aliases of THIS intermediate state, mirroring
           eval's register threading. *)
      let body_qstate =
        match pat with
        | Core.PatVar v when threads_register qstate_var value -> v
        | _ -> qstate_var
      in
      (* Record [x ↦ value] so a later applied head [x …] / [x.i …] resolves
           through (C1') above. Only [PatVar] bindings are aliasable heads;
           tuple/wildcard binders contribute nothing to head resolution. *)
      let body_lenv =
        match pat with
        | Core.PatVar p -> Map.set lenv ~key:p ~data:value'
        | _ -> lenv
      in
      Core.Let
        {
          pat;
          var_ty;
          value = value';
          body = norm_region ~fresh ~lenv:body_lenv ~qstate_var:body_qstate body;
          ty;
        }
  | Core.LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty }
    when (not (List.is_empty (collect_args quantum_val)))
         (* (C2) meas/result-position applied-splice atomization: the
              measured register expression is an application whose spine head is
              NOT a literal [Abs] (C1/C1' own the Abs-headed redexes) carrying at
              least one NON-atomic argument — the nested-applied-splice shape
              [(c2 @[]) ((c1 @[]) q)]. Hoist each non-atom operand into its own
              region let so the outer splice's operand becomes a bare register,
              the let-bound shape region resolution handles. Mirrors the
              Let-operand atomization via the shared [hoist_app_args]; same
              non-[Abs]-head + non-atom-arg guard so all-atom / Abs-headed
              measured expressions fall through unchanged (no rewrite, no loop). *)
         && (match spine_head quantum_val with
           | Core.Abs _ -> false
           | _ -> true)
         && List.exists (collect_args quantum_val) ~f:(fun a -> not (is_atom a))
    ->
      let bindings, rebuilt = hoist_app_args ~fresh quantum_val in
      let meas =
        Core.LetMeas
          {
            trans_var;
            var;
            var_ty;
            quantum_val = rebuilt;
            capturing;
            body = norm_term ~fresh body;
            ty;
          }
      in
      (* The hoisted operands are region register-producing applications; wrap
           them as preceding region lets and re-enter [norm_region] so they are
           themselves normalised (a hoisted operand may again be an applied
           splice — the splice-chain case). *)
      norm_region ~fresh ~lenv ~qstate_var (wrap_hoisted bindings meas)
  | Core.LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty } ->
      (* quantum_val is the measured register expression (region terminus):
           opaque. The body is the post-measurement classical continuation. *)
      Core.LetMeas
        {
          trans_var;
          var;
          var_ty;
          quantum_val;
          capturing;
          body = norm_term ~fresh body;
          ty;
        }
  | Core.Ascribe { expr; ascribed_ty; ty } ->
      Core.Ascribe
        { expr = norm_region ~fresh ~lenv ~qstate_var expr; ascribed_ty; ty }
  | Core.TransGen { trans_var; direction; body; ty } ->
      Core.TransGen
        {
          trans_var;
          direction;
          body = norm_region ~fresh ~lenv ~qstate_var body;
          ty;
        }
  | Core.TransInst { expr; trans_seq; ty } ->
      Core.TransInst
        { expr = norm_region ~fresh ~lenv ~qstate_var expr; trans_seq; ty }
  (* gates / applications / vars / unquote / quote: structural shapes, left as
       written. *)
  | _ -> t

(** [hoist_app_args ~fresh value] rewrites the application spine [value]'s
    non-atomic [arg] slots to fresh region-let binders minted by the ANF [fresh]
    (which avoids every name in the term, so a hoisted binder can never shadow a
    user binder and the output does not depend on session state), returning
    [(bindings, rebuilt)] where [bindings] holds [(name, hoisted_arg)] pairs
    reversed (innermost-last) for later outermost-first wrapping via
    {!wrap_hoisted}. Reused by [atomize_region_app] (Let-operand position) and
    the [LetMeas]/[Let]-result splice atomization (meas position): a nested
    applied splice [(c2 @[]) ((c1 @[]) q)] becomes
    [let a = (c1 @[]) q in (c2 @[]) a] — the let-bound bare-register shape eval
    resolves directly. Fresh binders keep Barendregt uniqueness.

    The rewrite is STRUCTURE-PRESERVING: it walks the [App] spine in place and
    replaces only the non-atomic [arg] slots, leaving the head and every
    intervening wrapper (notably the [@[]] [TransInst] that collapses a [Code]
    value to a function) untouched. [spine_head]/[collect_args] are NOT used to
    rebuild the application, because they strip those wrappers — rebuilding from
    them would silently drop the [@[]] instantiation and miscompile. *)
and hoist_app_args ~(fresh : unit -> string) value =
  let bindings = ref [] in
  let hoist_arg a =
    if is_atom a then a
    else
      let n = fresh () in
      bindings := (n, a) :: !bindings;
      Core.Var { name = n; ty = None }
  in
  (* walk the application spine, rewriting only [arg] slots; recurse through
       the wrappers [collect_args] would have crossed so a non-atom arg below a
       [TransInst]/[Ascribe] is still reached, but keep the wrapper in place. *)
  let rec rewrite_app t =
    match t with
    | Core.App { func; arg; ty } ->
        Core.App { func = rewrite_app func; arg = hoist_arg arg; ty }
    | Core.TransInst { expr; trans_seq; ty } ->
        Core.TransInst { expr = rewrite_app expr; trans_seq; ty }
    | Core.Ascribe { expr; ascribed_ty; ty } ->
        Core.Ascribe { expr = rewrite_app expr; ascribed_ty; ty }
    | Core.TransGen { trans_var; direction; body; ty } ->
        (* [collect_args]/[spine_head] cross [TransGen]; keep the wrapper in
             place but recurse so a non-atom arg below it is still reached.
             Without this arm, a [TransGen]-wrapped spine would leave the arg
             un-atomised, re-fire the [norm_region] guard, and loop forever:
             the guard's and the rewrite's wrapper sets must stay in sync. *)
        Core.TransGen { trans_var; direction; body = rewrite_app body; ty }
    | _ -> t
  in
  let rebuilt = rewrite_app value in
  (!bindings, rebuilt)

(** [wrap_hoisted bindings inner] wraps [inner] in the [bindings] hoisted by
    {!hoist_app_args} as nested region lets, outermost-first so [a1] binds
    before [a2] … (the fold over the reversed [bindings] restores source order).
*)
and wrap_hoisted bindings inner =
  List.fold bindings ~init:inner ~f:(fun acc (n, a) ->
      Core.Let
        { pat = Core.PatVar n; var_ty = None; value = a; body = acc; ty = None })

and atomize_region_app ~(fresh : unit -> string) ~lenv ~qstate_var pat value
    body =
  let bindings, rebuilt = hoist_app_args ~fresh value in
  let inner =
    Core.Let { pat; var_ty = None; value = rebuilt; body; ty = None }
  in
  norm_region ~fresh ~lenv ~qstate_var (wrap_hoisted bindings inner)

and norm_term ~(fresh : unit -> string) (t : Core.term) : Core.term =
  norm ~fresh t (fun x -> x)

(** Barriers pass through unnamed, matching [check_anf], which accepts an atom
    or a barrier in every strict operand position. *)
and norm_name ~(fresh : unit -> string) (t : Core.term)
    (k : Core.term -> Core.term) : Core.term =
  norm ~fresh t (fun n ->
      if is_atom n || is_barrier n then k n
      else
        let a = fresh () in
        let aty = ty_of n in
        let av = Core.Var { name = a; ty = aty } in
        let body = k av in
        Core.Let
          {
            pat = Core.PatVar a;
            var_ty = aty;
            value = n;
            body;
            ty = ty_of body;
          })

and norm_names ~(fresh : unit -> string) (ts : Core.term list)
    (k : Core.term list -> Core.term) : Core.term =
  match ts with
  | [] -> k []
  | t :: rest ->
      norm_name ~fresh t (fun a ->
          norm_names ~fresh rest (fun acc -> k (a :: acc)))

let region_renormalize ~(fresh : unit -> string) ~(qstate_var : string)
    (t : Core.term) : Core.term =
  norm_region ~fresh ~qstate_var t

(* A single pass is insufficient: one reduction can expose another (layered
   regeneration). The [limit] guard turns a non-confluence bug into a loud
   failure instead of a hang. *)
let region_renormalize_fix ~(fresh : unit -> string) ~(qstate_var : string)
    (t : Core.term) : Core.term =
  let rec go t n =
    if n <= 0 then
      failwith "region_renormalize_fix: no fixpoint (non-idempotence?)"
    else
      let t' = region_renormalize ~fresh ~qstate_var t in
      if Core.alpha_equal t t' then t' else go t' (n - 1)
  in
  go t 1000

(* [norm] is opaque to quote bodies, where most quantum regions live (the
   output of region/run desugaring), so this sub-pass walks the WHOLE term,
   descends THROUGH quotes, and applies [region_renormalize_fix] at every
   quantum-region boundary. Boundaries are identified purely by STRUCTURE, so
   no transition-direction classification is needed:
   - a [LetInit] node (its body is a region; qstate = the LetInit [var]);
   - an [Abs { param_ty = Ty.TQubits }] (a fragment body; qstate = the param).
   An in-region [let rec] is only descended into here (to reach nested
   regions); [norm_region] leaves it opaque. *)
let region_normalize (term : Core.term) : Core.term =
  let fresh = make_fresh (all_names term) in
  let rec go (t : Core.term) : Core.term =
    match t with
    | Core.LetInit { trans_var; var; var_ty; init_state; capturing; body; ty }
      ->
        Core.LetInit
          {
            trans_var;
            var;
            var_ty;
            init_state = go init_state;
            capturing;
            body = region_renormalize_fix ~fresh ~qstate_var:var (go body);
            ty;
          }
    | Core.Abs { param = Core.PatVar p; param_ty = Ty.TQubits; body; ty } ->
        Core.Abs
          {
            param = Core.PatVar p;
            param_ty = Ty.TQubits;
            body = region_renormalize_fix ~fresh ~qstate_var:p (go body);
            ty;
          }
    | Core.Var _ | Core.Int _ | Core.Bool _ -> t
    | Core.Abs { param; param_ty; body; ty } ->
        Core.Abs { param; param_ty; body = go body; ty }
    | Core.App { func; arg; ty } ->
        Core.App { func = go func; arg = go arg; ty }
    | Core.Let { pat; var_ty; value; body; ty } ->
        Core.Let { pat; var_ty; value = go value; body = go body; ty }
    | Core.LetRec { var; var_ty; value; body; ty } ->
        Core.LetRec { var; var_ty; value = go value; body = go body; ty }
    | Core.BinOp { op; left; right; ty } ->
        Core.BinOp { op; left = go left; right = go right; ty }
    | Core.UnOp { op; arg; ty } -> Core.UnOp { op; arg = go arg; ty }
    | Core.If { cond; then_branch; else_branch; ty } ->
        Core.If
          {
            cond = go cond;
            then_branch = go then_branch;
            else_branch = go else_branch;
            ty;
          }
    | Core.Tuple { elements; ty } ->
        Core.Tuple { elements = List.map elements ~f:go; ty }
    | Core.ArrayLit { elements; ty } ->
        Core.ArrayLit { elements = List.map elements ~f:go; ty }
    | Core.TupleProj { tuple; index; ty } ->
        Core.TupleProj { tuple = go tuple; index; ty }
    | Core.ArrayNew { size; init; ty } ->
        Core.ArrayNew { size = go size; init = go init; ty }
    | Core.ArrayGet { arr; idx; ty } ->
        Core.ArrayGet { arr = go arr; idx = go idx; ty }
    | Core.ArraySet { arr; idx; value; ty } ->
        Core.ArraySet { arr = go arr; idx = go idx; value = go value; ty }
    | Core.ArrayLength { arr; ty } -> Core.ArrayLength { arr = go arr; ty }
    | Core.ArraySplit { arr; idx; ty } ->
        Core.ArraySplit { arr = go arr; idx = go idx; ty }
    | Core.ArrayMerge { arr1; arr2; ty } ->
        Core.ArrayMerge { arr1 = go arr1; arr2 = go arr2; ty }
    | Core.LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty }
      ->
        Core.LetMeas
          {
            trans_var;
            var;
            var_ty;
            quantum_val = go quantum_val;
            capturing;
            body = go body;
            ty;
          }
    | Core.Quote { trans_var; capturing; body; ty } ->
        Core.Quote { trans_var; capturing; body = go body; ty }
    | Core.Unquote { trans_var; code; ty } ->
        Core.Unquote { trans_var; code = go code; ty }
    | Core.Gate1 _ | Core.Gate2 _ | Core.Gate3 _ -> t
    | Core.Ascribe { expr; ascribed_ty; ty } ->
        Core.Ascribe { expr = go expr; ascribed_ty; ty }
    | Core.TransGen { trans_var; direction; body; ty } ->
        Core.TransGen { trans_var; direction; body = go body; ty }
    | Core.TransInst { expr; trans_seq; ty } ->
        Core.TransInst { expr = go expr; trans_seq; ty }
    | Core.Dispatch { code; ty } -> Core.Dispatch { code = go code; ty }
  in
  go term

let normalize (term : Core.term) : Core.term =
  let fresh = make_fresh (all_names term) in
  region_normalize (norm_term ~fresh term)

(* A single [region_renormalize] pass that changes a region body (up to alpha)
   means a region reduction was still applicable after [normalize]. *)

let check_region_anf (term : Core.term) : (unit, string) Result.t =
  let fresh = make_fresh (all_names term) in
  let exception Bad of string in
  (* Structural scan for an applied-region-lambda the [norm_region] head
     resolver SHOULD have inlined but did not. Threads the
     same region-let [lenv] [norm_region] does; at an applied region [let x =
     (head arg…)] whose non-[Abs] spine head [resolve_region_lambda]s to an
     underlying [Abs], C1' was obligated to β-reduce it. A survivor here leaks
     its region binders, so reject loudly — turning a silent head-resolution
     regression into a clean [Bad] decline.

     A head that resolves to [None] (a lambda selected at run time: a quantum
     stage has no [if], so this is code chosen at a classical stage and opened
     with [@[]]) is NOT rejected here: it is left for eval to resolve.
     Rejecting the [None] case would wrongly fault that supported shape
     (pinned by the [rnf_idempotence] property test). *)
  let scan_region (b : Core.term) =
    let rec scan (lenv : Core.term Map.M(String).t) (t : Core.term) : unit =
      match t with
      | Core.Let { pat; value; body; _ } ->
          (if not (List.is_empty (collect_args value)) then
             match spine_head value with
             | Core.Abs _ ->
                 () (* literal-Abs head is C1's redex; reduced already if any *)
             | head -> (
                 match resolve_region_lambda lenv head with
                 | Some (Core.Abs _) ->
                     raise
                       (Bad
                          "applied region lambda not eliminated by C1' head \
                           resolution")
                 | _ -> ()));
          let lenv' =
            match pat with
            | Core.PatVar p -> Map.set lenv ~key:p ~data:value
            | _ -> lenv
          in
          scan lenv' body
      | Core.If { then_branch; else_branch; _ } ->
          scan lenv then_branch;
          scan lenv else_branch
      | Core.Ascribe { expr; _ } | Core.TransInst { expr; _ } -> scan lenv expr
      | Core.TransGen { body; _ } -> scan lenv body
      (* LetMeas terminates the region; its body is the classical continuation
         (no region lambdas) — stop scanning. Gates/Vars/etc. are leaves. *)
      | _ -> ()
    in
    scan (Map.empty (module String)) b
  in
  let check_region ~qstate_var (b : Core.term) =
    let b' = region_renormalize ~fresh ~qstate_var b in
    if not (Core.alpha_equal b b') then
      raise (Bad "region body is not a norm_region fixpoint");
    scan_region b
  in
  let rec walk (t : Core.term) : unit =
    match t with
    | Core.LetInit { var; init_state; body; _ } ->
        walk init_state;
        check_region ~qstate_var:var body
    | Core.Abs { param = Core.PatVar p; param_ty = Ty.TQubits; body; _ } ->
        check_region ~qstate_var:p body;
        walk body
    | Core.Let { value; body; _ } | Core.LetRec { value; body; _ } ->
        walk value;
        walk body
    | Core.Abs { body; _ } -> walk body
    | Core.App { func; arg; _ } ->
        walk func;
        walk arg
    | Core.BinOp { left; right; _ } ->
        walk left;
        walk right
    | Core.UnOp { arg; _ } -> walk arg
    | Core.If { cond; then_branch; else_branch; _ } ->
        walk cond;
        walk then_branch;
        walk else_branch
    | Core.Tuple { elements; _ } | Core.ArrayLit { elements; _ } ->
        List.iter elements ~f:walk
    | Core.TupleProj { tuple; _ } -> walk tuple
    | Core.ArrayNew { size; init; _ } ->
        walk size;
        walk init
    | Core.ArrayGet { arr; idx; _ } | Core.ArraySplit { arr; idx; _ } ->
        walk arr;
        walk idx
    | Core.ArraySet { arr; idx; value; _ } ->
        walk arr;
        walk idx;
        walk value
    | Core.ArrayLength { arr; _ } -> walk arr
    | Core.ArrayMerge { arr1; arr2; _ } ->
        walk arr1;
        walk arr2
    | Core.Ascribe { expr; _ } | Core.TransInst { expr; _ } -> walk expr
    | Core.TransGen { body; _ } -> walk body
    | Core.Dispatch { code; _ } -> walk code
    | Core.LetMeas { body; _ } -> walk body
    | Core.Quote { body; _ } -> walk body
    | Core.Unquote { code; _ } -> walk code
    | Core.Var _ | Core.Int _ | Core.Bool _ | Core.Gate1 _ | Core.Gate2 _
    | Core.Gate3 _ ->
        ()
  in
  try
    walk term;
    Ok ()
  with Bad msg -> Error msg

let check_anf (term : Core.term) : (unit, string) Result.t =
  let exception Bad of string in
  let ok_operand (t : Core.term) = is_atom t || is_barrier t in
  let operand label sub =
    if not (ok_operand sub) then
      raise (Bad (Printf.sprintf "non-atomic operand in %s" label))
  in
  let rec check (t : Core.term) : unit =
    match t with
    | Core.Var _ | Core.Int _ | Core.Bool _ -> ()
    | Core.Let { value; body; _ } | Core.LetRec { value; body; _ } ->
        check value;
        check body
    | Core.Abs { body; _ } -> check body
    | Core.App { func; arg; _ } ->
        operand "App.func" func;
        operand "App.arg" arg
    | Core.BinOp { left; right; _ } ->
        operand "BinOp.left" left;
        operand "BinOp.right" right
    | Core.UnOp { arg; _ } -> operand "UnOp.arg" arg
    | Core.If { cond; then_branch; else_branch; _ } ->
        operand "If.cond" cond;
        check then_branch;
        check else_branch
    | Core.ArrayNew { size; init; _ } ->
        operand "ArrayNew.size" size;
        operand "ArrayNew.init" init
    | Core.ArrayGet { arr; idx; _ } ->
        operand "ArrayGet.idx" idx;
        operand "ArrayGet.arr" arr
    | Core.ArraySet { arr; idx; value; _ } ->
        operand "ArraySet.idx" idx;
        operand "ArraySet.value" value;
        operand "ArraySet.arr" arr
    | Core.ArrayLength { arr; _ } -> operand "ArrayLength.arr" arr
    | Core.ArraySplit { arr; idx; _ } ->
        operand "ArraySplit.idx" idx;
        operand "ArraySplit.arr" arr
    | Core.ArrayMerge { arr1; arr2; _ } ->
        operand "ArrayMerge.arr1" arr1;
        operand "ArrayMerge.arr2" arr2
    | Core.ArrayLit { elements; _ } | Core.Tuple { elements; _ } ->
        List.iter elements ~f:(fun e -> operand "ArrayLit/Tuple element" e)
    | Core.TupleProj { tuple; _ } -> operand "TupleProj.tuple" tuple
    | Core.Ascribe { expr; _ } | Core.TransInst { expr; _ } -> check expr
    | Core.Dispatch { code; _ } -> check code
    | Core.LetMeas { body; _ } -> check body
    | Core.LetInit { init_state; body; _ } ->
        check init_state;
        check_region body
    (* quote/gen/unquote bodies are opaque: [norm] does not enter them (they
       are at, or bind, another stage). *)
    | Core.Quote _ | Core.TransGen _ | Core.Unquote _ | Core.Gate1 _
    | Core.Gate2 _ | Core.Gate3 _ ->
        ()
  (* Region shape check — mirrors [norm_region]. Verifies only the positions
     [norm_region] normalises (the post-meas continuation and pure-classical
     region let values); structural positions are exempt, exactly as the pass
     leaves them. *)
  and check_region (t : Core.term) : unit =
    match t with
    | Core.Let { value; body; _ } ->
        (* Mirrors [norm_region]'s [Let] guard. *)
        if is_pure_classical_region_value value then check value;
        check_region body
    | Core.LetMeas { body; _ } -> check body
    | Core.Ascribe { expr; _ } | Core.TransInst { expr; _ } -> check_region expr
    | Core.TransGen { body; _ } -> check_region body
    | _ -> ()
  in
  try
    check term;
    Ok ()
  with Bad msg -> Error msg
