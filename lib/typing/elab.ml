open! Base
open Context

(* The recursion knot for the Elab_* group modules, which take it as [~elab]
   because they cannot depend on this module. Returns the elaborated term, its
   type, and the output stage (Let/LetRec thread the body's output stage; every
   other construct returns its input stage). *)
let rec elaborate_and_check ctx term =
  match term with
  | Syntax.Core.Var _ | Syntax.Core.Int _ | Syntax.Core.Bool _
  | Syntax.Core.Abs _ | Syntax.Core.App _ | Syntax.Core.Let _
  | Syntax.Core.LetRec _ | Syntax.Core.BinOp _ | Syntax.Core.UnOp _
  | Syntax.Core.If _ | Syntax.Core.ArrayNew _ | Syntax.Core.ArrayGet _
  | Syntax.Core.ArraySet _ | Syntax.Core.ArrayLength _ | Syntax.Core.ArrayLit _
  | Syntax.Core.Tuple _ | Syntax.Core.TupleProj _ | Syntax.Core.ArraySplit _
  | Syntax.Core.ArrayMerge _ | Syntax.Core.Ascribe _ ->
      Elab_core.elaborate_group ~elab:elaborate_and_check ctx term
  | Syntax.Core.LetInit _ | Syntax.Core.LetMeas _ | Syntax.Core.Gate1 _
  | Syntax.Core.Gate2 _ | Syntax.Core.Gate3 _ ->
      Elab_quantum.elaborate_group ~elab:elaborate_and_check ctx term
  | Syntax.Core.Quote _ | Syntax.Core.Unquote _ | Syntax.Core.TransGen _
  | Syntax.Core.TransInst _ | Syntax.Core.Dispatch _ ->
      Elab_staging.elaborate_group ~elab:elaborate_and_check ctx term

let elaborate_full env term =
  let all_constraints = ref (Map.empty (module String)) in
  let ctx =
    {
      env;
      current_stage = Ty.Stage.empty;
      trans_vars = empty_trans_vars;
      delta = empty_delta;
    }
  in
  let rec collect_constraints (term : Syntax.Core.term) : unit =
    match term with
    | Syntax.Core.TransGen { trans_var; direction; body; _ } ->
        let world =
          match direction with
          | Ty.Transition.DirQ -> Ty.World.Quantum
          | Ty.Transition.DirC -> Ty.World.Classical
        in
        all_constraints := Map.set !all_constraints ~key:trans_var ~data:world;
        collect_constraints body
    | Syntax.Core.Int _ | Syntax.Core.Bool _ | Syntax.Core.Var _ -> ()
    | Syntax.Core.Abs { body; _ } -> collect_constraints body
    | Syntax.Core.App { func; arg; _ } ->
        collect_constraints func;
        collect_constraints arg
    | Syntax.Core.Let { value; body; _ } ->
        collect_constraints value;
        collect_constraints body
    | Syntax.Core.LetRec { value; body; _ } ->
        collect_constraints value;
        collect_constraints body
    | Syntax.Core.BinOp { left; right; _ } ->
        collect_constraints left;
        collect_constraints right
    | Syntax.Core.UnOp { arg; _ } -> collect_constraints arg
    | Syntax.Core.If { cond; then_branch; else_branch; _ } ->
        collect_constraints cond;
        collect_constraints then_branch;
        collect_constraints else_branch
    | Syntax.Core.Tuple { elements; _ } ->
        List.iter elements ~f:collect_constraints
    | Syntax.Core.TupleProj { tuple; _ } -> collect_constraints tuple
    | Syntax.Core.ArrayLit { elements; _ } ->
        List.iter elements ~f:collect_constraints
    | Syntax.Core.ArrayNew { size; init; _ } ->
        collect_constraints size;
        collect_constraints init
    | Syntax.Core.ArrayGet { arr; idx; _ } ->
        collect_constraints arr;
        collect_constraints idx
    | Syntax.Core.ArraySet { arr; idx; value; _ } ->
        collect_constraints arr;
        collect_constraints idx;
        collect_constraints value
    | Syntax.Core.ArrayLength { arr; _ } -> collect_constraints arr
    | Syntax.Core.ArraySplit { arr; idx; _ } ->
        collect_constraints arr;
        collect_constraints idx
    | Syntax.Core.ArrayMerge { arr1; arr2; _ } ->
        collect_constraints arr1;
        collect_constraints arr2
    | Syntax.Core.LetInit { init_state; body; _ } ->
        collect_constraints init_state;
        collect_constraints body
    | Syntax.Core.LetMeas { quantum_val; body; _ } ->
        collect_constraints quantum_val;
        collect_constraints body
    | Syntax.Core.Quote { body; _ } -> collect_constraints body
    | Syntax.Core.Unquote { code; _ } -> collect_constraints code
    | Syntax.Core.Gate1 { target; state; _ } ->
        collect_constraints target;
        collect_constraints state
    | Syntax.Core.Gate2 { control; target; state; _ } ->
        collect_constraints control;
        collect_constraints target;
        collect_constraints state
    | Syntax.Core.Gate3 { control1; control2; target; state; _ } ->
        collect_constraints control1;
        collect_constraints control2;
        collect_constraints target;
        collect_constraints state
    | Syntax.Core.Ascribe { expr; _ } -> collect_constraints expr
    | Syntax.Core.TransInst { expr; _ } -> collect_constraints expr
    | Syntax.Core.Dispatch { code; _ } -> collect_constraints code
  in
  let elaborated_term, ty, _ = elaborate_and_check ctx term in
  (* Canonical alpha-representative: all binders made globally unique so the
     name-based downstream passes (ANF, eval) cannot confuse two bindings. Type
     errors above are reported on user names; the engine consumes the renamed
     term. *)
  let uniquified = Syntax.Rename.uniquify elaborated_term in
  let anf = Syntax.Anf.normalize uniquified in
  collect_constraints anf;
  (uniquified, anf, ty, !all_constraints)

let elaborate env term =
  let _uniq, anf, ty, constraints = elaborate_full env term in
  (anf, ty, constraints)

let elaborate_stages env term =
  let uniq, anf, _ty, constraints = elaborate_full env term in
  (uniq, anf, constraints)
