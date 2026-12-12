(* Aliased before [open! Base], which shadows the sibling [Error] module with
   [Base.Error]. *)
module Err = Error
open! Base
open Context

(* A crossing classifier is only ever pushed by its own let-init or let-meas;
   quoting, escaping or renaming to it would form stages no crossing entered. *)
let require_quote_classifier ~construct name = function
  | Quote_classifier -> ()
  | Crossing_classifier ->
      raise
        (Err.Type_error
           (Err.Message
              (Printf.sprintf
                 "Cannot use %s %s: it is a crossing classifier (bound by \
                  let-init or let-meas), not a quote classifier"
                 construct name)))

let crossing_only_by_dispatch =
  "a crossing quantifier ∀× is opened only by dispatch (run)"

(* (InsE) opens exactly one ∀α@W. ⊳α τ, in world W. Opening any other shape
   would strip a binder that the code under it still depends on, e.g. a tuple
   of quotes would hand out two pieces of code of a classifier nobody binds. A
   crossing layer is left to dispatch, which opens it by entering W; opening it
   in place would let its register outlive the stage it belongs to. Stage
   well-formedness keeps α out of τ, so the result is τ itself. *)
let open_empty ctx expr_ty =
  match expr_ty with
  | Ty.TForallTrans
      (alpha, dir, kind, Ty.TCode (Ty.Transition.Var (alpha', _), tau))
    when String.equal alpha alpha' ->
      if Ty.equal_forall_kind kind Ty.Crossing then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Empty instantiation @[] cannot open %s: %s"
                   (Ty.string_of expr_ty) crossing_only_by_dispatch)));
      let needed = world_of_dir dir in
      let world = current_world ctx in
      if not (Ty.World.equal needed world) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Empty instantiation @[] of %s only allowed in %s world, \
                    currently in %s world"
                   (Ty.string_of expr_ty)
                   (Ty.World.string_of_t needed)
                   (Ty.World.string_of_t world))));
      tau
  | _ ->
      raise
        (Err.Type_error
           (Err.Message
              (Printf.sprintf
                 "Empty instantiation @[] requires a type ∀α@W. ⊳α τ, got %s"
                 (Ty.string_of expr_ty))))

(* (InsR) is a renaming of a ∀ quantifier to one quote classifier β : W @ A, A
   the current stage: the code under ∀α was typed with α pushable onto A, so β
   must be pushable there too. *)
let rename ctx expr_ty ~alpha ~dir ~kind body_ty beta =
  let beta_name = Ty.Transition.name_of beta in
  if Ty.equal_forall_kind kind Ty.Crossing then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf "Cannot instantiate %s with %s: %s"
               (Ty.string_of expr_ty) beta_name crossing_only_by_dispatch)));
  let b = Map.find_exn ctx.trans_vars beta_name in
  (match b.kind with
  | Quote_classifier -> ()
  | Crossing_classifier ->
      raise
        (Err.Type_error
           (Err.Message
              (Printf.sprintf
                 "Cannot instantiate with %s: it is a crossing classifier \
                  (bound by let-init or let-meas), not a quote classifier"
                 beta_name))));
  if not (List.equal Ty.Transition.equal b.bound_at ctx.current_stage) then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "Cannot instantiate with %s at stage %s: %s is bound at stage \
                %s (the classifier must be bound at the current stage)"
               beta_name
               (Ty.Stage.string_of ctx.current_stage)
               beta_name
               (Ty.Stage.string_of b.bound_at))));
  if not (Ty.Transition.equal_direction b.dir dir) then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "Cannot instantiate %s with %s: %s is a %s classifier, but the \
                quantifier ranges over %s classifiers"
               (Ty.string_of expr_ty) beta_name beta_name
               (Ty.World.string_of_t (world_of_dir b.dir))
               (Ty.World.string_of_t (world_of_dir dir)))));
  Ty.subst_trans_seq alpha [ beta ] body_ty

(* (Dispatch): the operand is a layer type L that is not ground, every layer is
   dispatchable from the mode reached so far, the innermost type is ground and
   the mode reached at it is Classical. A quote layer ∀ is opened in its own
   world and stays there; a crossing layer ∀× enters the other world.
   Dispatching a bare ⊳α τ is refused: its α is bound further out, so running
   it would execute code whose classifier is still in scope as a variable. *)
let dispatch_result code_ty =
  let rec peel mode ty =
    match ty with
    | Ty.TForallTrans
        (alpha, dir, kind, Ty.TCode (Ty.Transition.Var (alpha', _), inner))
      when String.equal alpha alpha' ->
        let w = world_of_dir dir in
        let layer =
          Ty.Transition.string_of_t (Ty.Transition.Var (alpha, Some dir))
        in
        (match kind with
        | Ty.Quote ->
            if not (Ty.World.equal w mode) then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "dispatch of %s: the quote layer ∀%s cannot be opened \
                          in %s world (a quote layer stays in its own world)"
                         (Ty.string_of code_ty) layer
                         (Ty.World.string_of_t mode))))
        | Ty.Crossing ->
            if Ty.World.equal w mode then
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf
                         "dispatch of %s: the crossing layer ∀×%s cannot be \
                          opened in %s world (a crossing enters the other \
                          world)"
                         (Ty.string_of code_ty) layer
                         (Ty.World.string_of_t mode)))));
        peel w inner
    | _ -> (ty, mode)
  in
  let result_ty, end_world = peel Ty.World.Classical code_ty in
  if Ty.equal result_ty code_ty then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf "dispatch expects a layer type ∀α@W. ⊳α τ, got %s"
               (Ty.string_of code_ty))));
  if not (Predicates.is_ground result_ty) then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "dispatch of %s returns %s, which is not a ground type (Int, \
                Bool, or arrays and tuples of these)"
               (Ty.string_of code_ty) (Ty.string_of result_ty))));
  if not (Ty.World.equal end_world Ty.World.Classical) then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "dispatch of %s ends in %s world; its last layer must return to \
                Classical world"
               (Ty.string_of code_ty)
               (Ty.World.string_of_t end_world))));
  result_ty

let elaborate_group ~elab ctx term =
  match term with
  | Syntax.Core.Quote { trans_var; capturing; body; _ } ->
      (* T&I Quote: the body is checked at stage A·α; α must be a quote
         classifier bound at A. *)
      let dir =
        match Map.find ctx.trans_vars trans_var with
        | Some { dir; kind; _ } ->
            require_quote_classifier ~construct:"quote" trans_var kind;
            dir
        | None ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf "Unbound transition variable in quote: %s"
                       trans_var)))
      in
      check_pushable ctx ~construct:"quote" trans_var;
      let trans = Ty.Transition.Var (trans_var, Some dir) in
      let capture_world =
        match dir with
        | Ty.Transition.DirQ -> Some Ty.World.Quantum
        | Ty.Transition.DirC -> Some Ty.World.Classical
      in
      let is_classical_quote =
        match capture_world with Some Ty.World.Classical -> true | _ -> false
      in
      let cap_list =
        match capturing with
        | Some l -> l
        | None ->
            let entered_world =
              if is_classical_quote then Ty.World.Classical
              else Ty.World.Quantum
            in
            Predicates.infer_capturing ctx ~entered_world ~body
      in
      List.iter cap_list ~f:(fun var_name ->
          match lookup ctx.env var_name with
          | Some (ty, binding_stage) ->
              check_capture_scope ctx var_name binding_stage;
              let allowed =
                if is_classical_quote then
                  Predicates.is_classically_capturable_type ty
                else Predicates.is_quantum_capturable_type ty
              in
              if not allowed then
                raise
                  (Err.Type_error
                     (Err.Message
                        (Printf.sprintf
                           "Cannot capture variable %s of type %s in quote %s \
                            (%s)"
                           var_name (Ty.string_of ty)
                           (Ty.Transition.string_of_t trans)
                           (Predicates.refusal_reason ty
                              ~default:
                                (if is_classical_quote then
                                   "only Int, Bool, closed code, and arrays \
                                    and tuples of them can be captured"
                                 else
                                   "only Int, Bool, and closed quantum code \
                                    can be captured")))))
          | None ->
              raise
                (Err.Type_error
                   (Err.Message
                      (Printf.sprintf "Unbound variable in capturing: %s"
                         var_name))));
      let new_stage = Ty.Stage.push_unchecked trans ctx.current_stage in
      (* Captures persist purely through Δ, as in LetInit/LetMeas: they keep
         their original binding stage in [env], and the Var rule licenses each
         cross-stage use via Δ with a use-site persistability check. *)
      let ctx' =
        {
          ctx with
          current_stage = new_stage;
          delta = delta_enter ctx.delta cap_list;
        }
      in
      let body', body_ty, _ = elab ctx' body in
      let code_ty = Ty.TCode (trans, body_ty) in
      ( Syntax.Core.Quote
          {
            trans_var;
            capturing = Some cap_list;
            body = body';
            ty = Some code_ty;
          },
        code_ty,
        ctx.current_stage )
  | Syntax.Core.Unquote { trans_var; code; _ } -> (
      let dir =
        match Map.find ctx.trans_vars trans_var with
        | Some { dir; kind; _ } ->
            require_quote_classifier ~construct:"unquote" trans_var kind;
            dir
        | None ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf "Unbound transition variable in unquote: %s"
                       trans_var)))
      in
      let trans = Ty.Transition.Var (trans_var, Some dir) in
      (* T&I Unquote:
           Γ ⊢^A M : ⊳α τ
           ─────────────────────
           Γ ⊢^{Aα} ◭α M : τ
         so the current stage must end with α, and M is checked at A. *)
      let can_unquote =
        match Ty.Stage.pop ctx.current_stage with
        | None -> false
        | Some (last_trans, _) -> Ty.Transition.equal trans last_trans
      in
      (if not can_unquote then
         match Ty.Stage.pop ctx.current_stage with
         | None ->
             raise
               (Err.Type_error
                  (Err.Message
                     (Printf.sprintf
                        "Cannot use unquote %s at stage %s (stage does not end \
                         with %s)"
                        (Ty.Transition.string_of_t trans)
                        (Ty.Stage.string_of ctx.current_stage)
                        (Ty.Transition.string_of_t trans))))
         | Some (last_trans, _) ->
             raise
               (Err.Type_error
                  (Err.Message
                     (Printf.sprintf
                        "Cannot use unquote %s: stage %s does not end with %s \
                         (ends with %s)"
                        (Ty.Transition.string_of_t trans)
                        (Ty.Stage.string_of ctx.current_stage)
                        (Ty.Transition.string_of_t trans)
                        (Ty.Transition.string_of_t last_trans)))));
      let popped_stage =
        match Ty.Stage.pop ctx.current_stage with
        | Some (_, rest) -> rest
        | None -> ctx.current_stage
      in
      (* The contents run at the stage the escape returns to, before any
         licence granted by the quote being escaped exists. *)
      let ctx' =
        { ctx with current_stage = popped_stage; delta = delta_leave ctx.delta }
      in
      check_pushable ctx' ~construct:"unquote" trans_var;
      let code', code_ty, _ = elab ctx' code in
      match code_ty with
      | Ty.TCode (code_trans, t) when Ty.Transition.equal trans code_trans ->
          let world = current_world ctx in
          if not (Predicates.is_type_valid_in_world t world) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "unquote %s result has type %s which is not valid in %s \
                        world"
                       (Ty.Transition.string_of_t trans)
                       (Ty.string_of t)
                       (Ty.World.string_of_t world))));
          ( Syntax.Core.Unquote { trans_var; code = code'; ty = Some t },
            t,
            ctx.current_stage )
      | Ty.TCode _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "Unquote %s requires code type ⊳%s τ, got %s"
                     (Ty.Transition.string_of_t trans)
                     (Ty.Transition.string_of_t trans)
                     (Ty.string_of code_ty))))
      | _ ->
          raise
            (Err.Type_error
               (Err.Message
                  (Printf.sprintf "Unquote requires code type, got %s"
                     (Ty.string_of code_ty)))))
  | Syntax.Core.TransGen { trans_var; direction; body; _ } ->
      (* T&I Gen:
           Γ ⊢^A M : τ    α ∉ FTV(Γ) ∪ FTV(A)
           ─────────────────────────────────────
           Γ ⊢^A Λα.M : ∀α@W.τ
         The stage does not change; captures are handled by the crossings
         (Quote/LetInit/LetMeas) inside M. *)
      if Map.mem ctx.trans_vars trans_var then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Transition variable %s is already bound"
                   trans_var)));
      if Predicates.trans_var_in_context trans_var ctx then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Transition variable %s appears free in the type context \
                    (cannot generalize)"
                   trans_var)));
      if Predicates.trans_var_in_stage trans_var ctx.current_stage then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Transition variable %s appears in current stage %s (cannot \
                    generalize)"
                   trans_var
                   (Ty.Stage.string_of ctx.current_stage))));
      let crossing = Predicates.is_crossing_body trans_var body in
      (if crossing then
         let sites = Predicates.crossing_sites trans_var body in
         if sites > 1 then
           raise
             (Err.Type_error
                (Err.Message
                   (Printf.sprintf
                      "Classifier %s is used by %d let-init/let-meas; a \
                       crossing classifier is used by exactly one"
                      trans_var sites))));
      let classifier_kind, forall_kind =
        if crossing then (Context.Crossing_classifier, Ty.Crossing)
        else (Context.Quote_classifier, Ty.Quote)
      in
      let ctx' = bind_classifier ctx trans_var direction classifier_kind in
      let body', body_ty, _ = elab ctx' body in
      let forall_ty =
        Ty.TForallTrans (trans_var, direction, forall_kind, body_ty)
      in
      ( Syntax.Core.TransGen
          { trans_var; direction; body = body'; ty = Some forall_ty },
        forall_ty,
        ctx.current_stage )
  | Syntax.Core.TransInst { expr; trans_seq; _ } ->
      let trans_seq = resolve_trans_seq ctx trans_seq in
      List.iter trans_seq ~f:(function Ty.Transition.Var (name, _) ->
          if not (Map.mem ctx.trans_vars name) then
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf "Unbound transition variable: %s" name))));
      let expr', expr_ty, _ = elab ctx expr in
      let result_ty =
        match expr_ty with
        | Ty.TForallTrans (alpha, dir, kind, body_ty) -> (
            match trans_seq with
            | [] -> open_empty ctx expr_ty
            | [ beta ] -> rename ctx expr_ty ~alpha ~dir ~kind body_ty beta
            | _ :: _ :: _ ->
                raise
                  (Err.Type_error
                     (Err.Message
                        (Printf.sprintf
                           "Instantiation @[%s] has %d classifiers; only @[] \
                            and a single classifier @[β] exist"
                           (String.concat ~sep:" "
                              (List.map trans_seq ~f:Ty.Transition.string_of_t))
                           (List.length trans_seq)))))
        | _ ->
            raise
              (Err.Type_error
                 (Err.Message
                    (Printf.sprintf
                       "Transition instantiation requires forall type, got %s"
                       (Ty.string_of expr_ty))))
      in
      ( Syntax.Core.TransInst { expr = expr'; trans_seq; ty = Some result_ty },
        result_ty,
        ctx.current_stage )
  | Syntax.Core.Dispatch { code; _ } ->
      let code', code_ty, _ = elab ctx code in
      let world = current_world ctx in
      if not (Ty.World.equal world Ty.World.Classical) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Dispatch (run) only allowed in Classical world, currently \
                    in %s world"
                   (Ty.World.string_of_t world))));
      let result_ty = dispatch_result code_ty in
      ( Syntax.Core.Dispatch { code = code'; ty = Some result_ty },
        result_ty,
        ctx.current_stage )
  | _ ->
      (* Unreachable: Elab.elaborate_and_check routes only this group here. *)
      assert false
