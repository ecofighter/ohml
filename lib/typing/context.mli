(** Type checking context: the type environment, transition-variable and Δ
    tracking, and the annotation/pattern helpers that only need the context
    shape (no full elaboration). *)

open! Base

type ty = Ty.t

type type_env = (ty * Ty.Stage.t) Map.M(String).t
(** Maps each variable to its type and binding stage; the stage is kept because
    T&I's Var rule allows use only at the binding stage (Δ aside). *)

type classifier_kind =
  | Quote_classifier
  | Crossing_classifier
      (** A [TransGen] whose body is the let-init or let-meas of its own
          classifier ([Predicates.is_crossing_body]) binds a crossing classifier
          and has a [∀×] type; every other [TransGen] binds a quote classifier.
          Quote, unquote and instantiation take quote classifiers only, and
          let-init/let-meas take crossing classifiers only. *)

type classifier = {
  dir : Ty.Transition.direction;
      (** The family — quantum or classical — fixed at the binder. *)
  bound_at : Ty.Stage.t;
      (** The stage of the binder: the only stage the classifier can be pushed
          onto ({!check_pushable}), and the stage at which [@[β]] may rename to
          it. *)
  kind : classifier_kind;
}

type delta = Set.M(String).t list
(** The persistence context Δ as a stack of name sets, one frame per transition
    of the current stage, innermost first. *)

type type_context = {
  env : type_env;
  current_stage : Ty.Stage.t;
  trans_vars : classifier Map.M(String).t;
      (** The classifier environment: each classifier bound by a [TransGen]
          (rule Gen/GenE) with its family, binding stage and kind. This is the
          third, implicit context of the paper's judgement, NOT Δ; every side
          condition that speaks of a classifier reads it (W(α) and the binding
          stage at TransInst, md(Aα) and the binding stage at Quote/Unquote, and
          the in-scope-classifier premises of LetInit/LetMeas). *)
  delta : delta;
      (** The persistence context (Δ): the variable names licensed to be used
          across a stage boundary. The crossings (Quote, LetInit, LetMeas) push
          a frame holding their [capturing] manifest as they enter a stage
          ({!delta_enter}), and Unquote pops it as it returns ({!delta_leave}).
          Every frame therefore belongs to a transition of the current stage, so
          a licence is valid exactly where its stage is a prefix of the current
          one, and the contents of an escape cannot use a licence granted
          further in. Only the Var rule reads Δ. *)
}
(** Δ is indexed by name, and typing runs before [Syntax.Rename.uniquify], so
    binders may repeat. A Δ entry shadowed by an inner binder would licence a
    variable that no [capturing] clause named; {!delta_licenses} prevents that
    by consulting only the frames entered above the variable's binding stage. *)

val empty_env : type_env

val check_capture_scope : type_context -> string -> Ty.Stage.t -> unit
(** [check_capture_scope ctx x binding_stage] raises unless [binding_stage] is a
    prefix of the stage the crossing leaves: a crossing can only capture what is
    in scope on the side it starts from. *)

val empty_trans_vars : classifier Map.M(String).t

val bind_classifier :
  type_context ->
  string ->
  Ty.Transition.direction ->
  classifier_kind ->
  type_context
(** Binds a classifier at [ctx.current_stage]. *)

val check_pushable : type_context -> construct:string -> string -> unit
(** [check_pushable ctx ~construct α] raises unless α is bound at exactly
    [ctx.current_stage], the stage [construct] extends with α. An unbound α is
    left to the caller to report. *)

val empty_delta : delta

val stage_is_prefix : prefix:Ty.Stage.t -> Ty.Stage.t -> bool
(** Reflexive: a stage is a prefix of itself. *)

val delta_enter : delta -> string list -> delta
(** The frame of a crossing that enters a stage capturing these names. *)

val delta_leave : delta -> delta
(** Drops the innermost frame: an escape returns to the stage below it. *)

val delta_licenses : delta -> string -> binding_stage:Ty.Stage.t -> bool
(** Whether a crossing entered above [binding_stage] captured the variable. *)

val extend : type_env -> string -> ty -> Ty.Stage.t -> type_env
(** Low-level; prefer {!extend_env_with_type} or {!extend_ctx}, which choose the
    stage. *)

val extend_env_with_type : type_env -> string -> ty -> type_env
(** Binds [x] at the empty (top-level) stage; for seeding the initial
    environment with primitives. *)

val current_world : type_context -> Ty.World.t
(** The world of [ctx.current_stage] (see {!Ty.Stage.world_of}).
    @raise Invalid_argument if the stage holds an unresolved transition. *)

val resolve_trans_seq :
  type_context -> Ty.Transition.t list -> Ty.Transition.t list
(** Materializes the direction of each parser-emitted ([None]-direction)
    reference from [ctx.trans_vars]. An unbound reference is returned
    unresolved, not rejected, so the caller's check can report it. *)

val extend_ctx : type_context -> string -> ty -> type_context
(** Binds [x] at [ctx.current_stage]; leaves Δ unchanged. *)

val lookup : type_env -> string -> (ty * Ty.Stage.t) option

val resolve_ty : Ty.Transition.direction Base.Map.M(String).t -> Ty.t -> Ty.t
(** Materializes the direction of every transition reference in an annotation
    from its binder: an annotation-internal [TForallTrans] (which shadows
    [trans_vars]) or a [trans_vars] entry. Directions come from binders, never
    from names.
    @raise Error.Type_error on an unbound reference. *)

val world_of_dir : Ty.Transition.direction -> Ty.World.t

val check_well_formed : ?subject:string -> type_context -> Ty.t -> unit
(** Type well-formedness at [ctx.current_stage]: [Qubits] only at a Quantum
    stage, arrays only at a Classical one, a function's argument and result at
    the stage of the arrow, [Code α τ] only for a quote classifier α bound at
    exactly the current stage (τ is then checked one stage further), and
    [xforall α@W. Code α τ] only when W differs from the current world.
    @raise Error.Type_error
      naming [subject] (default ["Type annotation"]), the type and the violated
      condition. *)

val is_closed_well_formed_classically : Ty.t -> bool
(** The type has no free classifier and satisfies {!check_well_formed} at a
    Classical stage (ok_C in the persistability definition). *)

val resolve_annot : type_context -> Ty.t -> Ty.t
(** {!resolve_ty} against [ctx.trans_vars], without the well-formedness check.
*)

val elab_annot : type_context -> Ty.t -> Ty.t
(** {!resolve_annot}, then {!check_well_formed} at the current stage: every type
    the program writes is checked where it is written. *)

val elab_annot_opt : type_context -> Ty.t option -> Ty.t option

val check_pattern : type_context -> Syntax.Core.pattern -> Ty.t -> type_context
(** Binds the pattern's variables at the current stage.
    @raise Error.Type_error on a pattern/type mismatch (arity or shape). *)
