(** Naive (non-capture-avoiding) substitution over {!Core.term}.

    Sound only on terms whose binders are globally unique — the pipeline
    guarantees this via [Syntax.Rename.uniquify] at the tail of elaboration (see
    docs/design/naming-shadowing.md). Substitution stops at any binder that
    rebinds the substituted variable, so shadowing inputs fail loudly
    (wrong-but-detectable) rather than capture silently. *)

val pattern_binds : string -> Core.pattern -> bool
(** [pattern_binds x pat] is [true] iff [pat] binds the variable [x]. *)

val subst : string -> Core.term -> Core.term -> Core.term
(** [subst x replacement term] replaces free occurrences of [x] in [term]. *)

val subst_pattern : Core.pattern -> Core.term -> Core.term -> Core.term
(** [subst_pattern pat arg body] substitutes the components of [arg] for the
    variables bound by [pat] in [body] (tuple patterns project componentwise).
*)
