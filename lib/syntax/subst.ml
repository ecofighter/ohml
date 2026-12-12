open Base

let rec pattern_binds (var : string) (pat : Core.pattern) : bool =
  match pat with
  | Core.PatVar name -> String.equal name var
  | Core.PatTuple pats -> List.exists pats ~f:(pattern_binds var)
  | Core.PatWildcard -> false

let rec subst (var : string) (replacement : Core.term) (term : Core.term) :
    Core.term =
  match term with
  | Core.Var { name; ty } ->
      if String.equal name var then replacement else Core.Var { name; ty }
  | Core.Int _ | Core.Bool _ -> term
  | Core.Abs { param; param_ty; body; ty } ->
      if pattern_binds var param then term
      else Core.Abs { param; param_ty; body = subst var replacement body; ty }
  | Core.App { func; arg; ty } ->
      Core.App
        {
          func = subst var replacement func;
          arg = subst var replacement arg;
          ty;
        }
  | Core.Let { pat; var_ty; value; body; ty } ->
      let value' = subst var replacement value in
      if pattern_binds var pat then
        Core.Let { pat; var_ty; value = value'; body; ty }
      else
        Core.Let
          { pat; var_ty; value = value'; body = subst var replacement body; ty }
  | Core.LetRec { var = rec_var; var_ty; value; body; ty } ->
      if String.equal rec_var var then term
      else
        Core.LetRec
          {
            var = rec_var;
            var_ty;
            value = subst var replacement value;
            body = subst var replacement body;
            ty;
          }
  | Core.BinOp { op; left; right; ty } ->
      Core.BinOp
        {
          op;
          left = subst var replacement left;
          right = subst var replacement right;
          ty;
        }
  | Core.UnOp { op; arg; ty } ->
      Core.UnOp { op; arg = subst var replacement arg; ty }
  | Core.If { cond; then_branch; else_branch; ty } ->
      Core.If
        {
          cond = subst var replacement cond;
          then_branch = subst var replacement then_branch;
          else_branch = subst var replacement else_branch;
          ty;
        }
  | Core.Tuple { elements; ty } ->
      Core.Tuple { elements = List.map elements ~f:(subst var replacement); ty }
  | Core.TupleProj { tuple; index; ty } ->
      Core.TupleProj { tuple = subst var replacement tuple; index; ty }
  | Core.ArrayLit { elements; ty } ->
      Core.ArrayLit
        { elements = List.map elements ~f:(subst var replacement); ty }
  | Core.ArrayNew { size; init; ty } ->
      Core.ArrayNew
        {
          size = subst var replacement size;
          init = subst var replacement init;
          ty;
        }
  | Core.ArrayGet { arr; idx; ty } ->
      Core.ArrayGet
        { arr = subst var replacement arr; idx = subst var replacement idx; ty }
  | Core.ArraySet { arr; idx; value; ty } ->
      Core.ArraySet
        {
          arr = subst var replacement arr;
          idx = subst var replacement idx;
          value = subst var replacement value;
          ty;
        }
  | Core.ArrayLength { arr; ty } ->
      Core.ArrayLength { arr = subst var replacement arr; ty }
  | Core.ArraySplit { arr; idx; ty } ->
      Core.ArraySplit
        { arr = subst var replacement arr; idx = subst var replacement idx; ty }
  | Core.ArrayMerge { arr1; arr2; ty } ->
      Core.ArrayMerge
        {
          arr1 = subst var replacement arr1;
          arr2 = subst var replacement arr2;
          ty;
        }
  | Core.LetInit
      { trans_var; var = init_var; var_ty; init_state; capturing; body; ty } ->
      let init_state' = subst var replacement init_state in
      let capturing = subst_capturing_list var replacement capturing in
      if String.equal init_var var then
        Core.LetInit
          {
            trans_var;
            var = init_var;
            var_ty;
            init_state = init_state';
            capturing;
            body;
            ty;
          }
      else
        Core.LetInit
          {
            trans_var;
            var = init_var;
            var_ty;
            init_state = init_state';
            capturing;
            body = subst var replacement body;
            ty;
          }
  | Core.LetMeas
      { trans_var; var = meas_var; var_ty; quantum_val; capturing; body; ty } ->
      let quantum_val' = subst var replacement quantum_val in
      let capturing = subst_capturing_list var replacement capturing in
      if String.equal meas_var var then
        Core.LetMeas
          {
            trans_var;
            var = meas_var;
            var_ty;
            quantum_val = quantum_val';
            capturing;
            body;
            ty;
          }
      else
        Core.LetMeas
          {
            trans_var;
            var = meas_var;
            var_ty;
            quantum_val = quantum_val';
            capturing;
            body = subst var replacement body;
            ty;
          }
  | Core.Quote { trans_var; capturing; body; ty } ->
      Core.Quote
        {
          trans_var;
          capturing = subst_capturing_list var replacement capturing;
          body = subst var replacement body;
          ty;
        }
  | Core.Unquote { trans_var; code; ty } ->
      Core.Unquote { trans_var; code = subst var replacement code; ty }
  | Core.Gate1 { gate; target; state = qstate; ty } ->
      Core.Gate1
        {
          gate;
          target = subst var replacement target;
          state = subst var replacement qstate;
          ty;
        }
  | Core.Gate2 { gate; control; target; state = qstate; ty } ->
      Core.Gate2
        {
          gate;
          control = subst var replacement control;
          target = subst var replacement target;
          state = subst var replacement qstate;
          ty;
        }
  | Core.Gate3 { gate; control1; control2; target; state = qstate; ty } ->
      Core.Gate3
        {
          gate;
          control1 = subst var replacement control1;
          control2 = subst var replacement control2;
          target = subst var replacement target;
          state = subst var replacement qstate;
          ty;
        }
  | Core.Ascribe { expr; ascribed_ty; ty } ->
      Core.Ascribe { expr = subst var replacement expr; ascribed_ty; ty }
  | Core.TransGen { trans_var; direction; body; ty } ->
      Core.TransGen
        { trans_var; direction; body = subst var replacement body; ty }
  | Core.TransInst { expr; trans_seq; ty } ->
      Core.TransInst { expr = subst var replacement expr; trans_seq; ty }
  | Core.Dispatch { code; ty } ->
      Core.Dispatch { code = subst var replacement code; ty }

(** A capturing list records the variables that cross the stage boundary, and
    after substitution those are exactly the replacement's free variables:
    dropping them would hide a crossing, and keeping [var] would leave a name
    with no binder, which the VM (unlike eval) looks up. *)
and subst_capturing_list (var : string) (replacement : Core.term)
    (capturing : string list option) : string list option =
  match capturing with
  | None -> None
  | Some lst ->
      if not (List.mem lst var ~equal:String.equal) then capturing
      else
        let replacement_fvs = Set.to_list (Core.free_term_vars replacement) in
        Some
          (List.concat_map lst ~f:(fun c ->
               if String.equal c var then replacement_fvs else [ c ])
          |> List.stable_dedup ~compare:String.compare)

(* A [PatTuple] against a non-literal-tuple argument fails loudly rather than
   silently dropping the bindings (docs/guidance/design-principles.md §5). *)
let rec subst_pattern (pat : Core.pattern) (arg : Core.term) (body : Core.term)
    : Core.term =
  match pat with
  | Core.PatVar name -> subst name arg body
  | Core.PatWildcard -> body
  | Core.PatTuple sub_pats -> (
      match arg with
      | Core.Tuple { elements; _ }
        when List.length elements = List.length sub_pats ->
          List.fold2_exn sub_pats elements ~init:body
            ~f:(fun acc sub_pat field -> subst_pattern sub_pat field acc)
      | _ ->
          failwith
            "anf subst_pattern: tuple-pattern lambda parameter requires a \
             literal tuple argument for quantum β-reduction")
