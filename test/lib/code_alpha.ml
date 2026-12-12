(** The α-equivalence of {!Ohml.Syntax.Code_alpha}, which the evaluator's value
    comparison shares, plus a check only the generated-program tests need. *)

open! Base
module Core = Ohml.Syntax.Core
include Ohml.Syntax.Code_alpha

(** No variable binder repeats a name bound above it on the same path from the
    root: two binders of one name may only be siblings. Classifier binders are
    not counted, since no engine needs to rename them. *)
let binder_paths_unique (t : Core.term) : bool =
  let rec go above (t : Core.term) =
    let sub = go above in
    let under names body =
      List.for_all names ~f:(fun x -> not (Set.mem above x))
      && go (List.fold names ~init:above ~f:Set.add) body
    in
    match t with
    | Int _ | Bool _ | Var _ -> true
    | Abs { param; body; _ } -> under (Core.pattern_var_list param) body
    | Let { pat; value; body; _ } ->
        sub value && under (Core.pattern_var_list pat) body
    | LetRec { var; value; body; _ } ->
        under [ var ] value && under [ var ] body
    | LetInit { var; init_state = e; body; _ }
    | LetMeas { var; quantum_val = e; body; _ } ->
        sub e && under [ var ] body
    | App { func = a; arg = b; _ }
    | BinOp { left = a; right = b; _ }
    | ArrayNew { size = a; init = b; _ }
    | ArrayGet { arr = a; idx = b; _ }
    | ArraySplit { arr = a; idx = b; _ }
    | ArrayMerge { arr1 = a; arr2 = b; _ }
    | Gate1 { target = a; state = b; _ } ->
        sub a && sub b
    | If { cond = a; then_branch = b; else_branch = c; _ }
    | ArraySet { arr = a; idx = b; value = c; _ }
    | Gate2 { control = a; target = b; state = c; _ } ->
        sub a && sub b && sub c
    | Gate3 { control1 = a; control2 = b; target = c; state = d; _ } ->
        sub a && sub b && sub c && sub d
    | Tuple { elements; _ } | ArrayLit { elements; _ } ->
        List.for_all elements ~f:sub
    | UnOp { arg = e; _ }
    | TupleProj { tuple = e; _ }
    | ArrayLength { arr = e; _ }
    | Quote { body = e; _ }
    | Unquote { code = e; _ }
    | TransGen { body = e; _ }
    | TransInst { expr = e; _ }
    | Dispatch { code = e; _ }
    | Ascribe { expr = e; _ } ->
        sub e
  in
  go (Set.empty (module String)) t
