(** Barendregt uniquification of Core terms.

    The calculus is defined up to alpha-equivalence; this module realizes the
    variable convention ("bound variables are pairwise distinct and distinct
    from free variables") as an explicit, idempotent normalization pass. After
    [uniquify], the staged evaluator's naive (non-capture-avoiding) substitution
    can treat names naively: each name has exactly one binding site. See
    docs/design/naming-shadowing.md. *)

open! Base

val uniquify : Core.term -> Core.term
(** [uniquify t] returns an alpha-equivalent term satisfying the Barendregt
    condition (all binder names pairwise distinct and disjoint from the
    program's free names). Minimal renaming: the identity on terms that already
    satisfy the condition. Deterministic (least-k [x_k] suffixes checked against
    every name in the term; no global [Fresh] counter) and idempotent.
    Transition variables and [ty] annotations are untouched; [capturing]-list
    entries are use-occurrences and follow their binder's renaming. *)

val check_barendregt : Core.term -> (unit, string) Result.t
(** [check_barendregt t] is [Ok ()] iff every binder name in [t] is distinct
    from every other binder name and from every free name of [t]. The [Error]
    carries the offending name. One O(n log n) traversal. *)
