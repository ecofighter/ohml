open! Base

type runtime_error =
  | Division_by_zero
  | Type_mismatch of { expected : string; got : string }
  | Array_index_out_of_bounds of { index : int; length : int }
  | Array_size_negative of int
  | Invalid_gate_arguments of string

exception Runtime_error of runtime_error

type quantum_error =
  | Invalid_qubit_index of { index : int; num_qubits : int }
  | Invalid_gate_application of { gate : string; reason : string }
  | Qubit_index_collision of { indices : int list }

exception Quantum_error of quantum_error
exception Transition_error of string

let string_of_runtime_error = function
  | Division_by_zero -> "Division by zero"
  | Type_mismatch { expected; got } ->
      Printf.sprintf "Type mismatch: expected %s, got %s" expected got
  | Array_index_out_of_bounds { index; length } ->
      Printf.sprintf "Array index %d out of bounds (length %d)" index length
  | Array_size_negative n ->
      Printf.sprintf "Array size must be non-negative, got %d" n
  | Invalid_gate_arguments s -> s
