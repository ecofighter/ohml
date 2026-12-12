open! Base

exception Desugar_error of string

(* Surface annotations must be transition-closed relative to the enclosing
   scope: a source-written transition variable is bound only by an enclosing
   [gen] (tracked in [bound_trans_vars]) or by a [forall] inside the annotation
   itself (already excluded by [Ty.free_trans_vars]), and the classifiers that
   desugaring generates are reserved names no annotation can mention, so any
   other one refers to nothing. *)
let check_annot ~bound_trans_vars (ty : Ty.t) : Ty.t =
  let unbound = Set.diff (Ty.free_trans_vars ty) bound_trans_vars in
  if Set.is_empty unbound then ty
  else
    raise
      (Desugar_error
         (Printf.sprintf
            "type annotation contains free transition variable(s) %s; bind \
             them with `forall` inside the annotation, or by an enclosing \
             `gen`"
            (String.concat ~sep:", " (Set.to_list unbound))))

let check_annot_opt ~bound_trans_vars =
  Option.map ~f:(check_annot ~bound_trans_vars)

let rec desugar ~bound_trans_vars (t : Surface.term) : Core.term =
  match t with
  | Surface.Var { name } -> Core.Var { name; ty = None }
  | Surface.Abs { param; param_ty; body } ->
      Core.Abs
        {
          param;
          param_ty = check_annot ~bound_trans_vars param_ty;
          body = desugar ~bound_trans_vars body;
          ty = None;
        }
  | Surface.App { func; arg } ->
      Core.App
        {
          func = desugar ~bound_trans_vars func;
          arg = desugar ~bound_trans_vars arg;
          ty = None;
        }
  | Surface.Let { pat; var_ty; value; body } ->
      Core.Let
        {
          pat;
          var_ty = check_annot_opt ~bound_trans_vars var_ty;
          value = desugar ~bound_trans_vars value;
          body = desugar ~bound_trans_vars body;
          ty = None;
        }
  | Surface.LetRec { var; var_ty; value; body } ->
      Core.LetRec
        {
          var;
          var_ty = check_annot_opt ~bound_trans_vars var_ty;
          value = desugar ~bound_trans_vars value;
          body = desugar ~bound_trans_vars body;
          ty = None;
        }
  | Surface.Int n -> Core.Int n
  | Surface.Bool b -> Core.Bool b
  | Surface.BinOp { op; left; right } ->
      Core.BinOp
        {
          op;
          left = desugar ~bound_trans_vars left;
          right = desugar ~bound_trans_vars right;
          ty = None;
        }
  | Surface.UnOp { op; arg } ->
      Core.UnOp { op; arg = desugar ~bound_trans_vars arg; ty = None }
  | Surface.If { cond; then_branch; else_branch } ->
      Core.If
        {
          cond = desugar ~bound_trans_vars cond;
          then_branch = desugar ~bound_trans_vars then_branch;
          else_branch = desugar ~bound_trans_vars else_branch;
          ty = None;
        }
  | Surface.ArrayNew { size; init } ->
      Core.ArrayNew
        {
          size = desugar ~bound_trans_vars size;
          init = desugar ~bound_trans_vars init;
          ty = None;
        }
  | Surface.ArrayGet { arr; idx } ->
      Core.ArrayGet
        {
          arr = desugar ~bound_trans_vars arr;
          idx = desugar ~bound_trans_vars idx;
          ty = None;
        }
  | Surface.ArraySet { arr; idx; value } ->
      Core.ArraySet
        {
          arr = desugar ~bound_trans_vars arr;
          idx = desugar ~bound_trans_vars idx;
          value = desugar ~bound_trans_vars value;
          ty = None;
        }
  | Surface.ArrayLength { arr } ->
      Core.ArrayLength { arr = desugar ~bound_trans_vars arr; ty = None }
  | Surface.ArrayLit { elements } ->
      Core.ArrayLit
        {
          elements = List.map elements ~f:(desugar ~bound_trans_vars);
          ty = None;
        }
  | Surface.Gate1 { gate; target; state } ->
      Core.Gate1
        {
          gate;
          target = desugar ~bound_trans_vars target;
          state = desugar ~bound_trans_vars state;
          ty = None;
        }
  | Surface.Gate2 { gate; control; target; state } ->
      Core.Gate2
        {
          gate;
          control = desugar ~bound_trans_vars control;
          target = desugar ~bound_trans_vars target;
          state = desugar ~bound_trans_vars state;
          ty = None;
        }
  | Surface.Gate3 { gate; control1; control2; target; state } ->
      Core.Gate3
        {
          gate;
          control1 = desugar ~bound_trans_vars control1;
          control2 = desugar ~bound_trans_vars control2;
          target = desugar ~bound_trans_vars target;
          state = desugar ~bound_trans_vars state;
          ty = None;
        }
  | Surface.Tuple { elements } ->
      Core.Tuple
        {
          elements = List.map elements ~f:(desugar ~bound_trans_vars);
          ty = None;
        }
  | Surface.TupleProj { tuple; index } ->
      Core.TupleProj
        { tuple = desugar ~bound_trans_vars tuple; index; ty = None }
  | Surface.ArraySplit { arr; idx } ->
      Core.ArraySplit
        {
          arr = desugar ~bound_trans_vars arr;
          idx = desugar ~bound_trans_vars idx;
          ty = None;
        }
  | Surface.ArrayMerge { arr1; arr2 } ->
      Core.ArrayMerge
        {
          arr1 = desugar ~bound_trans_vars arr1;
          arr2 = desugar ~bound_trans_vars arr2;
          ty = None;
        }
  | Surface.Ascribe { expr; ascribed_ty } ->
      Core.Ascribe
        {
          expr = desugar ~bound_trans_vars expr;
          ascribed_ty = check_annot ~bound_trans_vars ascribed_ty;
          ty = None;
        }
  | Surface.TransInst { expr; trans_seq } ->
      Core.TransInst
        { expr = desugar ~bound_trans_vars expr; trans_seq; ty = None }
  | Surface.TransGen { trans_var; direction; body } ->
      let bound_trans_vars = Set.add bound_trans_vars trans_var in
      Core.TransGen
        {
          trans_var;
          direction;
          body = desugar ~bound_trans_vars body;
          ty = None;
        }
  | Surface.Quote { trans_var; capturing; body } ->
      Core.Quote
        {
          trans_var;
          capturing = Some capturing;
          body = desugar ~bound_trans_vars body;
          ty = None;
        }
  | Surface.Unquote { trans_var; code } ->
      Core.Unquote
        { trans_var; code = desugar ~bound_trans_vars code; ty = None }
  | Surface.Run { code } ->
      Core.Dispatch { code = desugar ~bound_trans_vars code; ty = None }
  | Surface.Region { stmts; result } ->
      (* region { stmts; result }
         ≡ gen c@Classical { quote c { <fold stmts into result> } }
         with [capturing = None]: unlike a user-written quote, whose omitted
         clause means "capture nothing", a region infers its capture set. *)
      let c = Fresh.fresh_reserved "c" in
      let bound_inner = Set.add bound_trans_vars c in
      let rec fold_stmts ~bound stmts =
        match stmts with
        | [] -> desugar ~bound_trans_vars:bound result
        | Surface.RInit { var; init; capturing } :: rest ->
            let q = Fresh.fresh_reserved "q" in
            let bound_q = Set.add bound q in
            Core.TransGen
              {
                trans_var = q;
                direction = Ty.Transition.DirQ;
                ty = None;
                body =
                  Core.LetInit
                    {
                      trans_var = q;
                      var;
                      var_ty = None;
                      init_state = desugar ~bound_trans_vars:bound init;
                      capturing;
                      body = fold_stmts ~bound:bound_q rest;
                      ty = None;
                    };
              }
        | Surface.RMeas { var; meas; capturing } :: rest ->
            let c' = Fresh.fresh_reserved "c" in
            let bound_c' = Set.add bound c' in
            Core.TransGen
              {
                trans_var = c';
                direction = Ty.Transition.DirC;
                ty = None;
                body =
                  Core.LetMeas
                    {
                      trans_var = c';
                      var;
                      var_ty = None;
                      quantum_val = desugar ~bound_trans_vars:bound meas;
                      capturing;
                      body = fold_stmts ~bound:bound_c' rest;
                      ty = None;
                    };
              }
        | Surface.RLet { var; value } :: rest ->
            Core.Let
              {
                pat = Core.PatVar var;
                var_ty = None;
                value = desugar ~bound_trans_vars:bound value;
                body = fold_stmts ~bound rest;
                ty = None;
              }
        | Surface.RLetPat { pat; value } :: rest ->
            Core.Let
              {
                pat;
                var_ty = None;
                value = desugar ~bound_trans_vars:bound value;
                body = fold_stmts ~bound rest;
                ty = None;
              }
        | Surface.RSplice { var; circuit; reg } :: rest ->
            Core.Let
              {
                pat = Core.PatVar var;
                var_ty = None;
                value =
                  Core.App
                    {
                      func =
                        Core.TransInst
                          {
                            expr = desugar ~bound_trans_vars:bound circuit;
                            trans_seq = [];
                            ty = None;
                          };
                      arg = desugar ~bound_trans_vars:bound reg;
                      ty = None;
                    };
                body = fold_stmts ~bound rest;
                ty = None;
              }
      in
      Core.TransGen
        {
          trans_var = c;
          direction = Ty.Transition.DirC;
          ty = None;
          body =
            Core.Quote
              {
                trans_var = c;
                capturing = None;
                body = fold_stmts ~bound:bound_inner stmts;
                ty = None;
              };
        }

let desugar (t : Surface.term) : Core.term =
  desugar ~bound_trans_vars:(Set.empty (module String)) t
