(* Aliased before [open! Base], which shadows the sibling [Error] module with
   [Base.Error]. *)
module Err = Error
open! Base
open Context

(* A let-init or let-meas is one half of a crossing whose other half is the gen
   binding its classifier; on a quote classifier it would push a stage no
   crossing quantifier accounts for. *)
let require_crossing_classifier ctx ~construct name =
  match Map.find ctx.trans_vars name with
  | Some { kind = Crossing_classifier; _ } | None -> ()
  | Some { kind = Quote_classifier; _ } ->
      raise
        (Err.Type_error
           (Err.Message
              (Printf.sprintf
                 "Cannot use %s %s: it is a quote classifier (a let-init or \
                  let-meas must be the body of the gen that binds its \
                  classifier)"
                 construct name)))

let elaborate_group ~elab ctx term =
  match term with
  | Syntax.Core.LetInit
      { trans_var; var; var_ty; init_state; capturing; body; _ } ->
      let var_ty = Option.map var_ty ~f:(resolve_annot ctx) in
      let q_trans =
        match Map.find ctx.trans_vars trans_var with
        | Some { dir = Ty.Transition.DirQ; _ } ->
            Ty.Transition.Var (trans_var, Some Ty.Transition.DirQ)
        | Some { dir = Ty.Transition.DirC; _ } ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "let-init requires a Q transition variable, but %s has \
                        C direction"
                       trans_var)))
        | None ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf "Unbound transition variable: %s" trans_var)))
      in
      if not (Ty.Stage.can_push q_trans ctx.current_stage) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "let-init can only be used in Classical world, but current \
                    world is %s"
                   (Ty.World.string_of_t (current_world ctx)))));
      check_pushable ctx ~construct:"let-init" trans_var;
      require_crossing_classifier ctx ~construct:"let-init" trans_var;
      let actual_var_ty =
        match var_ty with
        | None -> Ty.TQubits
        | Some t ->
            if not (Ty.equal t Ty.TQubits) then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "let-init variable must have Qubits type, got %s"
                         (Ty.string_of t))));
            t
      in
      let init_state', init_ty, _ = elab ctx init_state in
      (match init_ty with
      | Ty.TArray Ty.TBool -> ()
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf
                     "let-init requires Array Bool initialization, got %s"
                     (Ty.string_of init_ty)))));
      (* The register is bound at the NEW stage, so the Var rule confines it
         to the Quantum world. *)
      let new_stage = Ty.Stage.push q_trans ctx.current_stage in
      let cap_list =
        match capturing with
        | Some l -> l
        | None ->
            Predicates.infer_capturing ctx ~entered_world:Ty.World.Quantum ~body
      in
      List.iter cap_list ~f:(fun var_name ->
          match lookup ctx.env var_name with
          | Some (ty, binding_stage) ->
              check_capture_scope ctx var_name binding_stage;
              if not (Predicates.is_quantum_capturable_type ty) then
                raise
                  (Err.Type_error
                     (Err.Message
                        (Printf.sprintf
                           "Cannot capture variable %s of type %s (%s)" var_name
                           (Ty.string_of ty)
                           (Predicates.refusal_reason ty
                              ~default:
                                "only Int, Bool, and closed quantum code can \
                                 be captured"))))
          | None ->
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf "Unbound variable in capturing: %s"
                         var_name))));
      let ctx' =
        {
          env = extend ctx.env var actual_var_ty new_stage;
          current_stage = new_stage;
          trans_vars = ctx.trans_vars;
          delta = delta_enter ctx.delta cap_list;
        }
      in
      let body', body_ty, _ = elab ctx' body in
      (* The body stays suspended as ⊳q τ until an explicit unquote, so
         [body_ty] need not be valid in the current (Classical) world. *)
      let result_ty = Ty.TCode (q_trans, body_ty) in
      ( Syntax.Core.LetInit
          {
            trans_var;
            var;
            var_ty = Some actual_var_ty;
            init_state = init_state';
            capturing = Some cap_list;
            body = body';
            ty = Some result_ty;
          },
        result_ty,
        ctx.current_stage )
  | Syntax.Core.LetMeas
      { trans_var; var; var_ty; quantum_val; capturing; body; _ } ->
      let var_ty = Option.map var_ty ~f:(resolve_annot ctx) in
      let c_trans =
        match Map.find ctx.trans_vars trans_var with
        | Some { dir = Ty.Transition.DirC; _ } ->
            Ty.Transition.Var (trans_var, Some Ty.Transition.DirC)
        | Some { dir = Ty.Transition.DirQ; _ } ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "let-meas requires a C transition variable, but %s has \
                        Q direction"
                       trans_var)))
        | None ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf "Unbound transition variable: %s" trans_var)))
      in
      if not (Ty.Stage.can_push c_trans ctx.current_stage) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "let-meas can only be used in Quantum world, but current \
                    world is %s"
                   (Ty.World.string_of_t (current_world ctx)))));
      check_pushable ctx ~construct:"let-meas" trans_var;
      require_crossing_classifier ctx ~construct:"let-meas" trans_var;
      let actual_var_ty =
        match var_ty with
        | None -> Ty.TArray Ty.TBool
        | Some t ->
            if not (Ty.equal t (Ty.TArray Ty.TBool)) then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "let-meas result must be Array Bool, got %s"
                         (Ty.string_of t))));
            t
      in
      let quantum_val', quantum_ty, _ = elab ctx quantum_val in
      (match quantum_ty with
      | Ty.TQubits -> ()
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "let-meas requires Qubits value, got %s"
                     (Ty.string_of quantum_ty)))));
      (* The result is bound at the NEW stage, so the Var rule confines it to
         the Classical sub-world. *)
      let new_stage = Ty.Stage.push c_trans ctx.current_stage in
      (* Filled list stored on the node as in LetInit. *)
      let cap_list =
        match capturing with
        | Some l -> l
        | None ->
            Predicates.infer_capturing ctx ~entered_world:Ty.World.Classical
              ~body
      in
      List.iter cap_list ~f:(fun var_name ->
          match lookup ctx.env var_name with
          | Some (ty, binding_stage) ->
              check_capture_scope ctx var_name binding_stage;
              if not (Predicates.is_classically_capturable_type ty) then
                raise
                  (Err.Type_error
                     (Err.Message
                        (Printf.sprintf
                           "Cannot capture variable %s of type %s across a \
                            measurement (%s)"
                           var_name (Ty.string_of ty)
                           (Predicates.refusal_reason ty
                              ~default:
                                "only Int, Bool, closed code, and arrays and \
                                 tuples of them persist; a function or a \
                                 register does not"))))
          | None ->
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf "Unbound variable in capturing: %s"
                         var_name))));
      let ctx' =
        {
          env = extend ctx.env var actual_var_ty new_stage;
          current_stage = new_stage;
          trans_vars = ctx.trans_vars;
          delta = delta_enter ctx.delta cap_list;
        }
      in
      let body', body_ty, _ = elab ctx' body in
      (* Suspended as ⊳c τ until an explicit unquote, as in LetInit. *)
      let result_ty = Ty.TCode (c_trans, body_ty) in
      ( Syntax.Core.LetMeas
          {
            trans_var;
            var;
            var_ty = Some actual_var_ty;
            quantum_val = quantum_val';
            capturing = Some cap_list;
            body = body';
            ty = Some result_ty;
          },
        result_ty,
        ctx.current_stage )
  | Syntax.Core.Gate1 { gate; target; state; _ } -> (
      (* The premise is checked before the operands so that a gate written at a
         classical stage is reported as such, whatever its register operand. *)
      if not (Ty.World.equal (current_world ctx) Ty.World.Quantum) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Gate applications only allowed in Quantum world, currently \
                    in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let target', target_ty, _ = elab ctx target in
      let state', state_ty, _ = elab ctx state in
      (* [compat], as for operator operands: an index may be the placeholder
         result of an unannotated let rec in its first pass, which the second
         pass checks with the real type. *)
      if not (Ty.compat Ty.TInt target_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Gate target index must be Int, got %s"
                   (Ty.string_of target_ty))));
      match state_ty with
      | Ty.TQubits ->
          ( Syntax.Core.Gate1
              { gate; target = target'; state = state'; ty = Some state_ty },
            state_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "Gate requires Qubits state, got %s"
                     (Ty.string_of state_ty)))))
  | Syntax.Core.Gate2 { gate; control; target; state; _ } -> (
      (* Quantum-world premise: see Gate1. The register width (n >= 2) is not
         a type-level property and is checked at runtime. *)
      if not (Ty.World.equal (current_world ctx) Ty.World.Quantum) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Gate applications only allowed in Quantum world, currently \
                    in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let control', control_ty, _ = elab ctx control in
      let target', target_ty, _ = elab ctx target in
      let state', state_ty, _ = elab ctx state in
      if not (Ty.compat Ty.TInt control_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Gate control index must be Int, got %s"
                   (Ty.string_of control_ty))));
      if not (Ty.compat Ty.TInt target_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Gate target index must be Int, got %s"
                   (Ty.string_of target_ty))));
      match state_ty with
      | Ty.TQubits ->
          ( Syntax.Core.Gate2
              {
                gate;
                control = control';
                target = target';
                state = state';
                ty = Some state_ty;
              },
            state_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "Gate requires Qubits state, got %s"
                     (Ty.string_of state_ty)))))
  | Syntax.Core.Gate3 { gate; control1; control2; target; state; _ } -> (
      (* Quantum-world premise: see Gate1. The register width (n >= 3) is
         checked at runtime. *)
      if not (Ty.World.equal (current_world ctx) Ty.World.Quantum) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Gate applications only allowed in Quantum world, currently \
                    in %s world"
                   (Ty.World.string_of_t (current_world ctx)))));
      let control1', control1_ty, _ = elab ctx control1 in
      let control2', control2_ty, _ = elab ctx control2 in
      let target', target_ty, _ = elab ctx target in
      let state', state_ty, _ = elab ctx state in
      if not (Ty.compat Ty.TInt control1_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Gate control1 index must be Int, got %s"
                   (Ty.string_of control1_ty))));
      if not (Ty.compat Ty.TInt control2_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Gate control2 index must be Int, got %s"
                   (Ty.string_of control2_ty))));
      if not (Ty.compat Ty.TInt target_ty) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Gate target index must be Int, got %s"
                   (Ty.string_of target_ty))));
      match state_ty with
      | Ty.TQubits ->
          ( Syntax.Core.Gate3
              {
                gate;
                control1 = control1';
                control2 = control2';
                target = target';
                state = state';
                ty = Some state_ty;
              },
            state_ty,
            ctx.current_stage )
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "Gate requires Qubits state, got %s"
                     (Ty.string_of state_ty)))))
  | _ ->
      (* Unreachable: Elab.elaborate_and_check routes only this group here. *)
      assert false
