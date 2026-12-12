(** Type checking and elaboration for OHML's world-indexed modal calculus
    (Tsukada & Igarashi's λ▷ specialised to two worlds, with transition
    polymorphism via [TForallTrans]). Types are synthesized bottom-up in a
    single traversal that also fills annotations; lambda parameters must be
    annotated, and placeholder ([TVar]) inference is limited to let-rec return
    types. See docs/design/typing-elaboration.md. *)

open! Base

val elaborate :
  Context.type_env ->
  Syntax.Core.term ->
  Syntax.Core.term * Context.ty * Ty.World.t Map.M(String).t
(** [elaborate env t] returns [(term, ty, constraints)]: [term] has every [ty]
    field filled, is binder-unique (via [Syntax.Rename.uniquify]) and in ANF;
    [constraints] maps each [TransGen]-bound transition variable to the world
    its direction targets.

    Type errors are reported on the user's names, but the returned term is
    renamed, so names like [x_0] can appear in eval or runtime messages.

    @raise Error.Type_error if [t] is not well-typed. *)

val elaborate_stages :
  Context.type_env ->
  Syntax.Core.term ->
  Syntax.Core.term * Syntax.Core.term * Ty.World.t Map.M(String).t
(** [(uniquified, anf, constraints)] — the pre-ANF (uniquify-only) term and the
    post-ANF term (plus the stage-constraint map), used by the test suite to
    check that the single [Eval] engine agrees on the term before and after ANF.
    Test-only. *)
