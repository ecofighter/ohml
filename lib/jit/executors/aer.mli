(** Executes resolved fragments on Qiskit's Aer simulator by compiling to
    OpenQASM and shelling out to [python3] (requires [qiskit] and [qiskit_aer]
    importable). *)

val execute : Quantum_resolved.t -> init:bool array -> bool array
(** Single-shot run; the result is indexed like [init] (little-endian, matching
    the internal executor).

    @raise Failure if Python execution or result parsing fails. *)
