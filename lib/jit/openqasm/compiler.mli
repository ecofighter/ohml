val compile : Quantum_resolved.t -> num_qubits:int -> Ast.program
(** Emits a single register [q] of [num_qubits] qubits (fragment indices are
    used directly as register offsets), the gates, and one final measurement of
    all of [q] into [c]. *)
