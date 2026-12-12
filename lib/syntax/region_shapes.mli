(** Region-shape predicates that the quantum-region normaliser in {!Anf}
    dispatches on (docs/design/anf.md). *)

open! Base

val is_pure_classical_region_value : Core.term -> bool
(** [true] for Tuple/TupleProj/Array* (and Ascribe over them): region let-values
    evaluated call-by-value with their operands in order, hence safe to
    normalise. *)

val effect_free : Core.term -> bool
(** [true] only if strict evaluation of the term cannot raise. Conservative: any
    unrecognised non-atom (including every gate) is not effect_free. Guards
    region β-reduction so a discarded or relocated failing operand is never
    erased. *)
