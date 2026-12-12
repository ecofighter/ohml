(** A-normal-form normalisation of elaborated Core terms (docs/design/anf.md).

    Runs after {!Rename.uniquify} in [Typing.Elab.elaborate]; both engines
    consume the result. *)

open! Base

val make_fresh : Set.M(String).t -> unit -> string
(** Deterministic [a_k] allocator avoiding [avoid] and prior outputs. *)

val normalize : Core.term -> Core.term
(** [normalize t] hoists every non-atomic operand of a strict primitive into a
    let-binding, in [Semantics.Eval]'s evaluation order. Identity on terms
    already in ANF (idempotent). Preserves the Barendregt invariant (fresh
    binders [a_k] are pairwise distinct and disjoint from existing names).

    The classical pass is opaque to the stage barriers (Quote, TransGen, Unquote
    bodies, and the [quantum_val] of LetMeas); LetInit's [init_state] and
    LetMeas's classical continuation ARE normalised. Quantum-region bodies
    (LetInit bodies and [fn (q : Qubits) -> ...] fragments, including those
    under quotes) are then brought to region normal form; in-region [let rec]
    bodies are left opaque. *)

val region_renormalize_fix :
  fresh:(unit -> string) -> qstate_var:string -> Core.term -> Core.term
(** Iterates [norm_region] on a region sub-term to a fixpoint, so no reducible
    region shape survives into the output the engines consume. [fresh] MUST be
    the program-wide allocator so minted [a_k] cannot collide with names the
    first {!normalize} already allocated. Fails loudly instead of hanging if no
    fixpoint is reached. *)

val check_region_anf : Core.term -> (unit, string) Result.t
(** Idempotence witness of region normal form: [Ok ()] iff every quantum-region
    body equals [norm_region] applied to it and contains no applied region
    lambda that head resolution should have eliminated. A boundary-assertion
    utility (exercised in the test suite, not wired into the production
    pipeline) alongside {!check_anf}. *)

val check_anf : Core.term -> (unit, string) Result.t
(** [Ok ()] iff every strict operand position holds an atom or a barrier node.
    Quote/TransGen/Unquote bodies are not inspected; in a quantum region only
    the positions {!normalize} normalises are checked. [Error] carries the first
    offending operand. A validation utility (exercised by the unit tests, not
    wired into the production pipeline) alongside {!Rename.check_barendregt}. *)
