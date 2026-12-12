(* Aliased before [open! Base], which shadows the sibling [Error] module with
   [Base.Error]. *)
module Err = Error
open! Base
open Context

let type_of_binop = function
  | Syntax.Core.Add | Syntax.Core.Sub | Syntax.Core.Mul | Syntax.Core.Div
  | Syntax.Core.Mod ->
      Ty.TFun (Ty.TInt, Ty.TFun (Ty.TInt, Ty.TInt))
  | Syntax.Core.Eq | Syntax.Core.Lt | Syntax.Core.Le | Syntax.Core.Gt
  | Syntax.Core.Ge ->
      Ty.TFun (Ty.TInt, Ty.TFun (Ty.TInt, Ty.TBool))
  | Syntax.Core.And | Syntax.Core.Or ->
      Ty.TFun (Ty.TBool, Ty.TFun (Ty.TBool, Ty.TBool))

let type_of_unop = function
  | Syntax.Core.Not -> Ty.TFun (Ty.TBool, Ty.TBool)
  | Syntax.Core.Neg -> Ty.TFun (Ty.TInt, Ty.TInt)

(* Branching, recursion and operators are Classical-stage only, so a quantum
   stage holds nothing that computes: its integer and boolean operands are
   literals and variables, and an index is computed at the Classical stage
   before the crossing and captured. Callers run this after elaborating the
   construct's own subterms, so a more specific error raised inside them (an
   uncapturable variable, an array operation) is reported rather than hidden by
   this one. *)
let require_classical_stage ctx ~construct =
  let world = current_world ctx in
  if not (Ty.World.equal world Ty.World.Classical) then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "%s only allowed in Classical world, currently in %s world"
               construct
               (Ty.World.string_of_t world))))

(* A quantum stage learns nothing new, so a combinator over circuits can always
   be written as a classical-stage code transformer instead. Restricting the
   parameter is enough for every quantum stage to terminate; the result is left
   free so that curried gate helpers ([fn (i : Int) -> fn (r : Qubits) -> ...])
   stay. *)
let rec is_first_order = function
  | Ty.TInt | Ty.TBool | Ty.TQubits -> true
  | Ty.TTuple ts -> List.for_all ts ~f:is_first_order
  | Ty.TArray _ | Ty.TFun _ | Ty.TCode _ | Ty.TCodeSeq _ | Ty.TForallTrans _
  | Ty.TVar _ ->
      false

let require_first_order_parameter ctx param_ty =
  if
    Ty.World.equal (current_world ctx) Ty.World.Quantum
    && not (is_first_order param_ty)
  then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "Parameter type %s of a function at stage %s is not first-order \
                (a function at a Quantum stage takes only Int, Bool, Qubits, \
                or tuples of them)"
               (Ty.string_of param_ty)
               (Ty.Stage.string_of ctx.current_stage))))

let elaborate_group ~elab ctx term =
  match term with
  | Syntax.Core.Var { name = x; _ } -> (
      match lookup ctx.env x with
      | Some (t, binding_stage) ->
          (* T&I Var rule: use only at the binding stage, unless Δ licenses
             the variable to cross into a later one. *)
          let world = current_world ctx in
          if not (Predicates.stages_compatible binding_stage ctx.current_stage)
          then (
            if
              not
                (stage_is_prefix ~prefix:binding_stage ctx.current_stage
                && delta_licenses ctx.delta x ~binding_stage)
            then
              raise
                (Err.Type_error
                   (Err.Cross_stage_reference
                      {
                        name = x;
                        binding_stage = Ty.Stage.string_of binding_stage;
                        use_stage = Ty.Stage.string_of ctx.current_stage;
                      }));
            (* The captured value must be persistable into the world of the
               USE site (def:persistable, indexed by the current world). A
               licence stays on the stack for every stage entered inside the
               crossing that granted it (only an escape pops it), so a capture
               licensed at an outer boundary stays referable at every deeper
               stage; this per-use check keeps that transitivity sound. E.g. an
               array or a tuple captured across a classical-entering quote
               must not leak into a nested quantum region, whose flat gate
               sequence cannot hold it, yet stays usable in a deeper classical
               continuation, which needs no marshaling. Persistability subsumes
               world validity here, so no separate world check is needed. *)
            let persistable =
              match world with
              | Ty.World.Quantum -> Predicates.is_quantum_capturable_type t
              | Ty.World.Classical ->
                  Predicates.is_classically_capturable_type t
            in
            if not persistable then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "Captured variable %s has type %s, which cannot \
                          persist into the %s world (%s)"
                         x (Ty.string_of t)
                         (Ty.World.string_of_t world)
                         (Predicates.refusal_reason t
                            ~default:
                              (match world with
                              | Ty.World.Quantum ->
                                  "only Int, Bool, and closed quantum code can \
                                   cross a quantum-entering boundary"
                              | Ty.World.Classical ->
                                  "only Int, Bool, closed code, and arrays and \
                                   tuples of them can cross a \
                                   classical-entering boundary"))))))
          else if not (Predicates.is_type_valid_in_world t world) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "Variable %s has type %s which is not valid in %s world"
                       x (Ty.string_of t)
                       (Ty.World.string_of_t world))));
          (Syntax.Core.Var { name = x; ty = Some t }, t, ctx.current_stage)
      | None -> raise (Err.Type_error (Err.Unbound_variable { name = x })))
  | Syntax.Core.Int n -> (Syntax.Core.Int n, Ty.TInt, ctx.current_stage)
  | Syntax.Core.Bool b -> (Syntax.Core.Bool b, Ty.TBool, ctx.current_stage)
  | Syntax.Core.Abs { param; param_ty; body; _ } ->
      let param_ty = elab_annot ctx param_ty in
      require_first_order_parameter ctx param_ty;
      let ctx' = check_pattern ctx param param_ty in
      let body', ret_ty, _ = elab ctx' body in
      let fn_ty = Ty.TFun (param_ty, ret_ty) in
      ( Syntax.Core.Abs { param; param_ty; body = body'; ty = Some fn_ty },
        fn_ty,
        ctx.current_stage )
  | Syntax.Core.App { func = t1; arg = t2; _ } -> (
      let t1', fn_ty, _ = elab ctx t1 in
      let t2', arg_ty, _ = elab ctx t2 in
      match fn_ty with
      | Ty.TFun (param_ty, ret_ty) ->
          if Ty.compat param_ty arg_ty then
            ( Syntax.Core.App { func = t1'; arg = t2'; ty = Some ret_ty },
              ret_ty,
              ctx.current_stage )
          else
            raise
              (Err.Type_error
                 (Err.Type_mismatch
                    {
                      context = "application";
                      expected = Ty.string_of param_ty;
                      actual = Ty.string_of arg_ty;
                    }))
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "Cannot apply non-function type: %s"
                     (Ty.string_of fn_ty)))))
  | Syntax.Core.Let { pat; var_ty; value = t1; body = t2; _ } ->
      let var_ty = elab_annot_opt ctx var_ty in
      let t1', t1_ty, t1_stg = elab ctx t1 in
      (match var_ty with
      | Some declared_ty
        when not (Ty.matches_annotation ~written:declared_ty t1_ty) ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf
                     "Let annotation %s doesn't match value type %s"
                     (Ty.string_of declared_ty) (Ty.string_of t1_ty))))
      | _ -> ());
      let ctx_after = { ctx with current_stage = t1_stg } in
      let ctx' = check_pattern ctx_after pat t1_ty in
      let t2', t2_ty, t2_stg = elab ctx' t2 in
      ( Syntax.Core.Let
          { pat; var_ty = Some t1_ty; value = t1'; body = t2'; ty = Some t2_ty },
        t2_ty,
        t2_stg )
  | Syntax.Core.LetRec { var = x; var_ty; value = t1; body = t2; _ } ->
      let var_ty = elab_annot_opt ctx var_ty in
      (match t1 with
      | Syntax.Core.Abs _ -> ()
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf
                     "Recursive binding %s must be bound to a lambda" x))));
      let rec_ty =
        match var_ty with
        | Some ty -> (
            match ty with
            | Ty.TFun _ -> ty
            | _ ->
                raise
                  (Err.Type_error
                     (Err.Message
                        (Printf.sprintf
                           "Recursive binding %s must have function type, got \
                            %s"
                           x (Ty.string_of ty)))))
        | None ->
            (* Parameter types are annotated; only the return type needs a
               [TVar] placeholder. *)
            let rec extract_lambda_type term =
              match term with
              | Syntax.Core.Abs { param_ty; body; _ } ->
                  let param_ty = elab_annot ctx param_ty in
                  let ret_ty = extract_lambda_type body in
                  Ty.TFun (param_ty, ret_ty)
              | _ -> Ty.fresh_tvar ()
            in
            extract_lambda_type t1
      in
      let ctx' = extend_ctx ctx x rec_ty in
      let t1', t1_ty, _ = elab ctx' t1 in
      let final_ty =
        match var_ty with
        | Some _ ->
            (* Exact, quantifier kinds included: the annotation is the type
               the recursive occurrences were checked against, so a crossing
               layer has to be written [xforall] there. *)
            if not (Ty.alpha_equal t1_ty rec_ty) then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "Recursive binding %s declared as %s but has type %s" x
                         (Ty.string_of rec_ty) (Ty.string_of t1_ty))));
            t1_ty
        | None ->
            if Ty.contains_tvar t1_ty then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "Could not infer return type for recursive binding %s"
                         x)));
            t1_ty
      in
      (* Re-elaborate when the type assumed for [x] was a placeholder or
         differs from the final one, so recursive occurrences in the value
         carry the final type. *)
      let t1'', ctx'' =
        if Ty.compat rec_ty final_ty && not (Ty.contains_tvar rec_ty) then
          (t1', ctx')
        else
          let ctx'' = extend_ctx ctx x final_ty in
          let t1'', _, _ = elab ctx'' t1 in
          (t1'', ctx'')
      in
      (* The scope [t2] is not part of the recursive definition, so it is
         checked after the restriction. *)
      require_classical_stage ctx ~construct:"Recursive bindings (let rec)";
      let t2', t2_ty, t2_stg = elab ctx'' t2 in
      ( Syntax.Core.LetRec
          {
            var = x;
            var_ty = Some final_ty;
            value = t1'';
            body = t2';
            ty = Some t2_ty;
          },
        t2_ty,
        t2_stg )
  | Syntax.Core.BinOp { op; left = t1; right = t2; _ } -> (
      let op_ty = type_of_binop op in
      let t1', t1_ty, _ = elab ctx t1 in
      let t2', t2_ty, _ = elab ctx t2 in
      require_classical_stage ctx
        ~construct:("Operator " ^ Syntax.Core.string_of_binop op);
      match op_ty with
      | Ty.TFun (param1_ty, Ty.TFun (param2_ty, ret_ty)) ->
          if not (Ty.compat param1_ty t1_ty) then
            raise
              (Err.Type_error
                 (Err.Type_mismatch
                    {
                      context = "left operand";
                      expected = Ty.string_of param1_ty;
                      actual = Ty.string_of t1_ty;
                    }));
          if not (Ty.compat param2_ty t2_ty) then
            raise
              (Err.Type_error
                 (Err.Type_mismatch
                    {
                      context = "right operand";
                      expected = Ty.string_of param2_ty;
                      actual = Ty.string_of t2_ty;
                    }));
          ( Syntax.Core.BinOp { op; left = t1'; right = t2'; ty = Some ret_ty },
            ret_ty,
            ctx.current_stage )
      | _ -> assert false)
  | Syntax.Core.UnOp { op; arg; _ } -> (
      let op_ty = type_of_unop op in
      let arg', arg_ty, _ = elab ctx arg in
      require_classical_stage ctx
        ~construct:("Unary operator " ^ Syntax.Core.string_of_unop op);
      match op_ty with
      | Ty.TFun (param_ty, ret_ty) ->
          if not (Ty.compat param_ty arg_ty) then
            raise
              (Err.Type_error
                 (Err.Type_mismatch
                    {
                      context = "unary operand";
                      expected = Ty.string_of param_ty;
                      actual = Ty.string_of arg_ty;
                    }));
          ( Syntax.Core.UnOp { op; arg = arg'; ty = Some ret_ty },
            ret_ty,
            ctx.current_stage )
      | _ -> assert false)
  | Syntax.Core.If { cond; then_branch; else_branch; _ } ->
      let cond', cond_ty, _ = elab ctx cond in
      if not (Ty.equal cond_ty Ty.TBool) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Conditional requires boolean condition, got %s"
                   (Ty.string_of cond_ty))));
      let then_branch', then_ty, _ = elab ctx then_branch in
      let else_branch', else_ty, _ = elab ctx else_branch in
      require_classical_stage ctx ~construct:"Conditionals (if)";
      if not (Ty.compat then_ty else_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Branches of conditional must have same type: then has %s, \
                    else has %s"
                   (Ty.string_of then_ty) (Ty.string_of else_ty))));
      let result_ty = Ty.merge then_ty else_ty in
      ( Syntax.Core.If
          {
            cond = cond';
            then_branch = then_branch';
            else_branch = else_branch';
            ty = Some result_ty;
          },
        result_ty,
        ctx.current_stage )
  | Syntax.Core.ArrayNew { size; init; _ } ->
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let size', size_ty, _ = elab ctx size in
      let init', init_ty, _ = elab ctx init in
      if not (Ty.equal size_ty Ty.TInt) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Array size must be Int, got %s"
                   (Ty.string_of size_ty))));
      let arr_ty = Ty.TArray init_ty in
      ( Syntax.Core.ArrayNew { size = size'; init = init'; ty = Some arr_ty },
        arr_ty,
        ctx.current_stage )
  | Syntax.Core.ArrayGet { arr; idx; _ } -> (
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let idx', idx_ty, _ = elab ctx idx in
      let arr', arr_ty, _ = elab ctx arr in
      if not (Ty.equal idx_ty Ty.TInt) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Array index must be Int, got %s"
                   (Ty.string_of idx_ty))));
      match arr_ty with
      | Ty.TArray elem_ty ->
          ( Syntax.Core.ArrayGet { arr = arr'; idx = idx'; ty = Some elem_ty },
            elem_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "ArrayGet requires array type, got %s"
                     (Ty.string_of arr_ty)))))
  | Syntax.Core.ArraySet { arr; idx; value; _ } -> (
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let idx', idx_ty, _ = elab ctx idx in
      let value', value_ty, _ = elab ctx value in
      let arr', arr_ty, _ = elab ctx arr in
      if not (Ty.equal idx_ty Ty.TInt) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Array index must be Int, got %s"
                   (Ty.string_of idx_ty))));
      match arr_ty with
      | Ty.TArray elem_ty ->
          if not (Ty.compat elem_ty value_ty) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "Array element type mismatch: array has type %s, value \
                        has type %s"
                       (Ty.string_of elem_ty) (Ty.string_of value_ty))));
          let set_ty = Ty.TArray (Ty.merge elem_ty value_ty) in
          ( Syntax.Core.ArraySet
              { arr = arr'; idx = idx'; value = value'; ty = Some set_ty },
            set_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "ArraySet requires array type, got %s"
                     (Ty.string_of arr_ty)))))
  | Syntax.Core.ArrayLength { arr; _ } -> (
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let arr', arr_ty, _ = elab ctx arr in
      match arr_ty with
      | Ty.TArray _ ->
          ( Syntax.Core.ArrayLength { arr = arr'; ty = Some Ty.TInt },
            Ty.TInt,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "ArrayLength requires array type, got %s"
                     (Ty.string_of arr_ty)))))
  | Syntax.Core.ArrayLit { elements; _ } -> (
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      match elements with
      | [] ->
          (* No element to infer from; the ascribed form is handled by the
             Ascribe case. *)
          raise
            (Err.Type_error
               (Err.Message
                  "Empty array literal requires type annotation. Use ([] : \
                   Array T) syntax, e.g., ([] : Array Int)"))
      | e1 :: rest ->
          let e1', first_ty, _ = elab ctx e1 in
          (* Elements are compared as a conditional's branches are: two
             generators or regions carry distinct binder names. *)
          let elem_ty, rest' =
            List.fold_map rest ~init:first_ty ~f:(fun elem_ty e ->
                let e', e_ty, _ = elab ctx e in
                if not (Ty.compat elem_ty e_ty) then
                  raise
                    (Err.Type_error
                       (Err.Message
                          (Printf.sprintf
                             "Array literal elements must have same type: \
                              expected %s, got %s"
                             (Ty.string_of elem_ty) (Ty.string_of e_ty))));
                (Ty.merge elem_ty e_ty, e'))
          in
          check_well_formed ~subject:"Array element type" ctx elem_ty;
          let arr_ty = Ty.TArray elem_ty in
          ( Syntax.Core.ArrayLit { elements = e1' :: rest'; ty = Some arr_ty },
            arr_ty,
            ctx.current_stage ))
  | Syntax.Core.Tuple { elements; _ } ->
      let elaborated_elems, elem_tys =
        List.map elements ~f:(fun e ->
            let e', t, _ = elab ctx e in
            (e', t))
        |> List.unzip
      in
      let result_ty = Ty.TTuple elem_tys in
      ( Syntax.Core.Tuple { elements = elaborated_elems; ty = Some result_ty },
        result_ty,
        ctx.current_stage )
  | Syntax.Core.TupleProj { tuple; index; _ } -> (
      let tuple', tuple_ty, _ = elab ctx tuple in
      match tuple_ty with
      | Ty.TTuple ts ->
          if index < 0 || index >= List.length ts then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "Tuple index %d out of bounds for tuple of size %d" index
                       (List.length ts))));
          let elem_ty = List.nth_exn ts index in
          ( Syntax.Core.TupleProj { tuple = tuple'; index; ty = Some elem_ty },
            elem_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error (Err.Message "Tuple projection requires tuple type"))
      )
  | Syntax.Core.ArraySplit { arr; idx; _ } -> (
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let idx', idx_ty, _ = elab ctx idx in
      let arr', arr_ty, _ = elab ctx arr in
      if not (Ty.equal idx_ty Ty.TInt) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "array_split index must be Int, got %s"
                   (Ty.string_of idx_ty))));
      match arr_ty with
      | Ty.TArray elem_ty ->
          let result_ty = Ty.TTuple [ Ty.TArray elem_ty; Ty.TArray elem_ty ] in
          ( Syntax.Core.ArraySplit
              { arr = arr'; idx = idx'; ty = Some result_ty },
            result_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "array_split requires array type, got %s"
                     (Ty.string_of arr_ty)))))
  | Syntax.Core.ArrayMerge { arr1; arr2; _ } -> (
      if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Array operations only allowed in Classical world, \
                    currently in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let arr1', arr1_ty, _ = elab ctx arr1 in
      let arr2', arr2_ty, _ = elab ctx arr2 in
      match (arr1_ty, arr2_ty) with
      | Ty.TArray elem1_ty, Ty.TArray elem2_ty ->
          if not (Ty.compat elem1_ty elem2_ty) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "array_merge requires arrays of same element type: got \
                        %s and %s"
                       (Ty.string_of elem1_ty) (Ty.string_of elem2_ty))));
          let merged_ty = Ty.TArray (Ty.merge elem1_ty elem2_ty) in
          ( Syntax.Core.ArrayMerge
              { arr1 = arr1'; arr2 = arr2'; ty = Some merged_ty },
            merged_ty,
            ctx.current_stage )
      | Ty.TArray _, _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf
                     "array_merge second argument must be array, got %s"
                     (Ty.string_of arr2_ty))))
      | _, _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf
                     "array_merge first argument must be array, got %s"
                     (Ty.string_of arr1_ty)))))
  | Syntax.Core.Ascribe { expr; ascribed_ty; _ } -> (
      let ascribed_ty = resolve_annot ctx ascribed_ty in
      match (expr, ascribed_ty) with
      | Syntax.Core.ArrayLit { elements = []; _ }, Ty.TArray _ ->
          if not (Ty.World.equal (current_world ctx) Ty.World.Classical) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "Array operations only allowed in Classical world, \
                        currently in %s world"
                       (Ty.World.string_of_t (current_world ctx)))));
          check_well_formed ctx ascribed_ty;
          let arr_lit =
            Syntax.Core.ArrayLit { elements = []; ty = Some ascribed_ty }
          in
          ( Syntax.Core.Ascribe
              { expr = arr_lit; ascribed_ty; ty = Some ascribed_ty },
            ascribed_ty,
            ctx.current_stage )
      | _ ->
          check_well_formed ctx ascribed_ty;
          (* Returns the inferred type: a crossing written [forall] stays a
             crossing downstream. *)
          let expr', inferred_ty, _ = elab ctx expr in
          if not (Ty.matches_annotation ~written:ascribed_ty inferred_ty) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "Type ascription mismatch: expression has type %s, but \
                        ascribed type is %s"
                       (Ty.string_of inferred_ty) (Ty.string_of ascribed_ty))));
          ( Syntax.Core.Ascribe
              { expr = expr'; ascribed_ty; ty = Some inferred_ty },
            inferred_ty,
            ctx.current_stage ))
  | _ ->
      (* Unreachable: Elab.elaborate_and_check routes only this group here. *)
      assert false
