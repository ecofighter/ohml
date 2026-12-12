(** Executes resolved fragments on the OCaml state-vector simulator
    ({!Quantum}); the reference backend for semantic verification. *)

val execute : Quantum_resolved.t -> init:bool array -> bool array
(** Starts from basis state [init] and measures all qubits once at the end; the
    result is indexed like [init]. *)
