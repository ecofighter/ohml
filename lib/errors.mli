(** {1 Runtime Errors} *)

type runtime_error =
  | Division_by_zero
  | Type_mismatch of { expected : string; got : string }
  | Array_index_out_of_bounds of { index : int; length : int }
  | Array_size_negative of int
  | Invalid_gate_arguments of string

exception Runtime_error of runtime_error

(** {1 Quantum Errors} *)

(** Raised by the [Quantum] simulator's gate embedding ([Unitary.apply_gate_*]).
*)
type quantum_error =
  | Invalid_qubit_index of { index : int; num_qubits : int }
  | Invalid_gate_application of { gate : string; reason : string }
  | Qubit_index_collision of { indices : int list }

exception Quantum_error of quantum_error

(** {1 Transition Errors} *)

exception Transition_error of string
(** Errors in type-level world transitions *)

val string_of_runtime_error : runtime_error -> string
