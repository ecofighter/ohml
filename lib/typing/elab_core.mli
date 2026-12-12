(** Internal to {!Elab}: elaborates one group of {!Syntax.Core.term}
    constructors. Not part of the public [Typing] API. *)

open! Base

val elaborate_group :
  elab:
    (Context.type_context ->
    Syntax.Core.term ->
    Syntax.Core.term * Ty.t * Ty.Stage.t) ->
  Context.type_context ->
  Syntax.Core.term ->
  Syntax.Core.term * Ty.t * Ty.Stage.t
(** [elaborate_group ~elab ctx term] elaborates [term], which must be one of
    this module's assigned {!Syntax.Core.term} constructors; recursive calls
    into subterms go through [elab] (the full recursion knot in {!Elab}), not
    back into this module directly, since the group modules must not depend on
    {!Elab} (that would create a module cycle). *)
