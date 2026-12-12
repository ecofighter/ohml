(** Gate application and measurement on a quantum register, shared by both
    engines so that range checks, error messages and the shape of the residual
    gate sequence cannot drift apart. Each engine checks the shapes of its own
    values (an index is an integer, a register is one of the current frontier)
    and calls {!ok} and {!stmt}. Failures raise [Errors.Runtime_error]. *)

type qubits = {
  nqubits : int;
  init : bool array;
  gates : Quantum_resolved.stmt list;
      (** Reversed: head = most-recently-applied gate. *)
}

(** A gate constant κ, by arity. *)
type gate =
  | One of Syntax.Core.gate1
  | Two of Syntax.Core.gate2
  | Three of Syntax.Core.gate3

val ok : gate -> nqubits:int -> int list -> unit
(** [ok κ ~nqubits:n [p1; …; pj]] is the gate check ok_κ(n; p1 … pj): every
    index is in \[0, n) and the indices are pairwise distinct. Raises
    [Errors.Runtime_error (Invalid_gate_arguments _)] otherwise. The index list
    must have the gate's arity ([Invalid_argument] otherwise). *)

val stmt : gate -> int list -> Quantum_resolved.stmt
(** The residual statement for an application that passed {!ok}. *)

val measure : Backend.t -> qubits -> bool array
(** Resolves the residual and runs it on the backend. *)
