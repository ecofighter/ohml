(** State-vector quantum simulation on Lacaml, backing the internal JIT
    executor. It builds full [2^n × 2^n] operators, so it is meant for small
    circuits and for clarity, not performance.

    {b Qubit ordering}: little-endian throughout. Array index [i] is qubit
    [q_i], and state-vector index [k] is

    {m k = q_0 \cdot 2^0 + q_1 \cdot 2^1 + \cdots + q_{n-1} \cdot 2^{n-1}}

    Kets below are written [|q_{n-1} ... q_1 q_0⟩], so [|01⟩] is [q_0 = 1],
    index 1. Gate matrices and the [apply_gate_*] embeddings share this
    convention.

    The dimension [2^n] is always derived from [n], never stored, so the two
    cannot disagree. *)

open Lacaml.Z

(** {1 Exceptions} *)

exception DimensionMismatch of string
(** Raised by {!Unitary.apply} and {!Unitary.mul} when qubit counts differ. *)

(** {1 Quantum State Module} *)

module QState : sig
  type t = { n : int; vec : vec }
  (** [vec] has dimension [2^n]. Normalization ([|ψ|² = 1]) is not enforced;
      callers must supply physically valid states. *)

  type cstate = bool array
  (** A computational basis state: [cstate.(i)] is the value of [q_i]. *)

  val dim : t -> int
  val of_cstate : cstate -> t

  val observe : t -> cstate
  (** Samples a basis state with probability [|α_k|²]. Does NOT collapse or
      mutate the state, so repeated calls on a superposition may differ. *)

  val num_qubits : t -> int
end

(** {1 Unitary Operation Module} *)

module Unitary : sig
  type t = { n : int; mat : mat }
  (** A [2^n × 2^n] matrix, expected (not checked) to be unitary. *)

  type target = QState.t

  val dim : t -> int

  val apply : t -> target -> target
  (** @raise DimensionMismatch if [u.n <> q.n]. *)

  val mul : t -> t -> t
  (** [mul a b] applies [b] first, then [a]:
      [apply (mul a b) qs ≡ apply a (apply b qs)].

      @raise DimensionMismatch if [a.n <> b.n]. *)

  val identity : int -> t

  val invert : t -> t
  (** Hermitian conjugate; correct only because the argument is unitary. *)

  val tensor_product : t -> t -> t
  (** [tensor_product a b] is [A ⊗ B]: [b] acts on the low qubits [0 .. n_B-1],
      [a] on [n_B .. n_B+n_A-1]. *)

  val apply_gate_1 : int -> int -> t -> t
  (** [apply_gate_1 total_n target_q gate] embeds a 1-qubit gate at [target_q]
      in a [total_n]-qubit system (e.g. [apply_gate_1 3 1 Gates.h] is
      [I ⊗ H ⊗ I]).

      @raise Errors.Quantum_error
        if [gate] is not 1-qubit or [target_q] is out of bounds. *)

  val apply_gate_2 : int -> int -> int -> t -> t
  (** [apply_gate_2 total_n target_q_0 target_q_1 gate] embeds [gate] so that
      its own [q_0] acts on [target_q_0] and its [q_1] on [target_q_1]. E.g.
      CNOT with control [q_2] and target [q_0] is
      [apply_gate_2 3 0 2 Gates.cnot].

      @raise Errors.Quantum_error
        if [gate] is not 2-qubit, a target is out of bounds, or the targets
        coincide. *)

  val apply_gate_3 : int -> int -> int -> int -> t -> t
  (** [apply_gate_3 total_n target_q_0 target_q_1 target_q_2 gate] embeds [gate]
      with its [q_0]/[q_1]/[q_2] on the given indices. For {!Gates.toffoli},
      [target_q_0] is the flipped qubit.

      @raise Errors.Quantum_error
        if [gate] is not 3-qubit, a target is out of bounds, or any targets
        coincide. *)
end

(** {1 Standard Quantum Gates} *)

module Gates : sig
  val x : Unitary.t
  (** {m \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}} *)

  val y : Unitary.t
  (** {m \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}} *)

  val z : Unitary.t
  (** {m \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}} *)

  val h : Unitary.t
  (** {m \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}} *)

  val cnot : Unitary.t
  (** Control [q_1], target [q_0]: [|10⟩ ↔ |11⟩], other basis states fixed.

      {m \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \\ \end{pmatrix}}
  *)

  val swap : Unitary.t
  (** [|01⟩ ↔ |10⟩], other basis states fixed. *)

  val h_tensor_h : Unitary.t
  (** Equal to [Unitary.tensor_product h h]. *)

  val toffoli : Unitary.t
  (** Controls [q_1], [q_2], target [q_0]: [|110⟩ ↔ |111⟩], other basis states
      fixed. *)
end
