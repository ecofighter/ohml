(** Quantum execution targets for the resolved residual dispatched at
    measurement. See docs/design/jit-backend.md. *)

type t =
  | Internal  (** OCaml state vector simulation (no JIT) *)
  | Openqasm of [ `Aer | `Ibmq ]
      (** OpenQASM 3.0 with a Qiskit executor. [`Ibmq] parses but {!execute}
          fails on it (not implemented). *)
  | Custom of (Quantum_resolved.t -> init:bool array -> bool array)
      (** Test-only programmatic backend: receives each resolved residual and
          returns measured bits. The agreement harness uses it to record the
          residual and supply a deterministic measurement oracle. Never parsed
          from a CLI string. *)

exception Unknown_backend of string
exception Unknown_executor of string

val parse : string -> t
(** Format: "backend" or "backend:executor". [Custom] is never produced.

    Examples:
    - "internal" -> Internal
    - "openqasm" -> Openqasm `Aer (default)
    - "openqasm:aer" -> Openqasm `Aer
    - "openqasm:ibmq" -> Openqasm `Ibmq

    @raise Unknown_backend if backend name is not recognized
    @raise Unknown_executor if executor name is not recognized *)

val string_of : t -> string
(** Inverse of {!parse} (except [Custom], rendered as ["<custom>"]). *)

val execute : t -> Quantum_resolved.t -> init:bool array -> bool array
(** [init] is the initial basis state; the result measures every qubit, indexed
    like [init].

    @raise Failure for [Openqasm `Ibmq] (not implemented). *)
