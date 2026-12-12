(** Lacaml-based n-qubit state-vector quantum simulation. See
    docs/design/quantum-simulation.md. *)

open! Base
open Lacaml.Z

let cstate_to_index (cstate : bool array) : int * int * int =
  let n = Array.length cstate in
  let dim = 1 lsl n in
  let k =
    Array.foldi ~init:0
      ~f:(fun i acc b -> acc + if b then 1 lsl i else 0)
      cstate
  in
  (n, dim, k)

let index_to_cstate (n : int) (k : int) : bool array =
  Array.init n ~f:(fun i -> (k lsr i) land 1 = 1)

module QState = struct
  type t = { n : int; vec : vec }

  let dim (qstate : t) : int = 1 lsl qstate.n

  type cstate = bool array

  let of_cstate (cstate : cstate) : t =
    let n, dim, k = cstate_to_index cstate in
    let vec = Vec.make dim Stdlib.Complex.zero in
    Stdlib.Bigarray.Array1.set vec (k + 1) Stdlib.Complex.one;
    { n; vec }

  let observe (qstate : t) : cstate =
    let state_dim = dim qstate in
    let r = Random.float 1.0 in
    let cumulative_prob = ref 0.0 in
    let found_index = ref (-1) in
    for k = 1 to state_dim do
      if !found_index = -1 then (
        let prob_k =
          Stdlib.Complex.norm2 (Stdlib.Bigarray.Array1.get qstate.vec k)
        in
        cumulative_prob := !cumulative_prob +. prob_k;
        if Float.(r <= !cumulative_prob) then found_index := k - 1)
    done;
    (* Fallback absorbs floating-point shortfall when the probabilities sum
       to slightly less than [r]. *)
    let final_index =
      if !found_index = -1 then state_dim - 1 else !found_index
    in
    index_to_cstate qstate.n final_index

  let num_qubits (qstate : t) : int = qstate.n
end

exception DimensionMismatch of string

module Unitary = struct
  type t = { n : int; mat : mat }

  let dim (u : t) : int = 1 lsl u.n

  type target = QState.t

  let apply (u : t) (q : target) : target =
    if u.n <> q.n then
      raise
        (DimensionMismatch
           (Printf.sprintf
              "Unitary.apply: Matrix (n=%d) and QState (n=%d) mismatch" u.n q.n));
    let new_vec = gemv u.mat q.vec in
    { n = q.n; vec = new_vec }

  let mul (a : t) (b : t) : t =
    if a.n <> b.n then
      raise
        (DimensionMismatch
           (Printf.sprintf
              "Unitary.mul: Matrix A (n=%d) and Matrix B (n=%d) mismatch" a.n
              b.n));
    let new_mat = gemm a.mat b.mat in
    { n = a.n; mat = new_mat }

  let identity (n : int) : t =
    let dim = 1 lsl n in
    { n; mat = Mat.identity dim }

  let invert (u : t) : t =
    let inv_mat = Mat.map Stdlib.Complex.conj (Mat.transpose_copy u.mat) in
    { n = u.n; mat = inv_mat }

  let tensor_product (a : t) (b : t) : t =
    let n = a.n + b.n in
    let a_dim = dim a in
    let b_dim = dim b in
    let result_dim = a_dim * b_dim in
    let new_mat = Mat.make result_dim result_dim Stdlib.Complex.zero in
    for i_a = 1 to a_dim do
      for j_a = 1 to a_dim do
        let a_val = Stdlib.Bigarray.Array2.get a.mat i_a j_a in
        if not (phys_equal a_val Stdlib.Complex.zero) then
          for i_b = 1 to b_dim do
            for j_b = 1 to b_dim do
              let b_val = Stdlib.Bigarray.Array2.get b.mat i_b j_b in
              let c_val = Stdlib.Complex.mul a_val b_val in
              let i_c = ((i_a - 1) * b_dim) + i_b in
              let j_c = ((j_a - 1) * b_dim) + j_b in
              Stdlib.Bigarray.Array2.set new_mat i_c j_c c_val
            done
          done
      done
    done;
    { n; mat = new_mat }

  let apply_gate_1 (total_n : int) (target_q : int) (gate1 : t) : t =
    if gate1.n <> 1 then
      raise
        (Errors.Quantum_error
           (Invalid_gate_application
              { gate = "1-qubit"; reason = Printf.sprintf "got n=%d" gate1.n }));
    if target_q < 0 || target_q >= total_n then
      raise
        (Errors.Quantum_error
           (Invalid_qubit_index { index = target_q; num_qubits = total_n }));
    let id1 = identity 1 in
    let gates =
      List.init total_n ~f:(fun i -> if i = target_q then gate1 else id1)
    in
    let reversed_gates = List.rev gates in
    match reversed_gates with
    | [] -> identity 0
    | g :: gs -> List.fold gs ~init:g ~f:tensor_product

  let apply_gate_2 (total_n : int) (target_q_0 : int) (target_q_1 : int)
      (gate2 : t) : t =
    if gate2.n <> 2 then
      raise
        (Errors.Quantum_error
           (Invalid_gate_application
              { gate = "2-qubit"; reason = Printf.sprintf "got n=%d" gate2.n }));
    List.iter [ target_q_0; target_q_1 ] ~f:(fun q ->
        if q < 0 || q >= total_n then
          raise
            (Errors.Quantum_error
               (Invalid_qubit_index { index = q; num_qubits = total_n })));
    if target_q_0 = target_q_1 then
      raise
        (Errors.Quantum_error
           (Qubit_index_collision { indices = [ target_q_0; target_q_1 ] }));
    let n = total_n in
    let result_dim = 1 lsl n in
    let new_mat = Mat.make result_dim result_dim Stdlib.Complex.zero in
    let g = gate2.mat in
    for k = 0 to result_dim - 1 do
      let cstate_in = index_to_cstate n k in
      let b0_in = cstate_in.(target_q_0) in
      let b1_in = cstate_in.(target_q_1) in
      let idx_in = (if b1_in then 2 else 0) + if b0_in then 1 else 0 in
      for idx_out = 0 to 3 do
        let g_val = Stdlib.Bigarray.Array2.get g (idx_out + 1) (idx_in + 1) in
        if not (phys_equal g_val Stdlib.Complex.zero) then (
          let cstate_out = Array.copy cstate_in in
          let b0_out = (idx_out lsr 0) land 1 = 1 in
          let b1_out = (idx_out lsr 1) land 1 = 1 in
          cstate_out.(target_q_0) <- b0_out;
          cstate_out.(target_q_1) <- b1_out;
          let _, _, k' = cstate_to_index cstate_out in
          Stdlib.Bigarray.Array2.set new_mat (k' + 1) (k + 1) g_val)
      done
    done;
    { n; mat = new_mat }

  let apply_gate_3 (total_n : int) (target_q_0 : int) (target_q_1 : int)
      (target_q_2 : int) (gate3 : t) : t =
    if gate3.n <> 3 then
      raise
        (Errors.Quantum_error
           (Invalid_gate_application
              { gate = "3-qubit"; reason = Printf.sprintf "got n=%d" gate3.n }));
    List.iter [ target_q_0; target_q_1; target_q_2 ] ~f:(fun q ->
        if q < 0 || q >= total_n then
          raise
            (Errors.Quantum_error
               (Invalid_qubit_index { index = q; num_qubits = total_n })));
    if
      target_q_0 = target_q_1 || target_q_1 = target_q_2
      || target_q_0 = target_q_2
    then
      raise
        (Errors.Quantum_error
           (Qubit_index_collision
              { indices = [ target_q_0; target_q_1; target_q_2 ] }));
    let n = total_n in
    let result_dim = 1 lsl n in
    let new_mat = Mat.make result_dim result_dim Stdlib.Complex.zero in
    let g = gate3.mat in
    for k = 0 to result_dim - 1 do
      let cstate_in = index_to_cstate n k in
      let b0_in = cstate_in.(target_q_0) in
      let b1_in = cstate_in.(target_q_1) in
      let b2_in = cstate_in.(target_q_2) in
      let idx_in =
        (if b2_in then 4 else 0)
        + (if b1_in then 2 else 0)
        + if b0_in then 1 else 0
      in
      for idx_out = 0 to 7 do
        let g_val = Stdlib.Bigarray.Array2.get g (idx_out + 1) (idx_in + 1) in
        if not (phys_equal g_val Stdlib.Complex.zero) then (
          let cstate_out = Array.copy cstate_in in
          let b0_out = (idx_out lsr 0) land 1 = 1 in
          let b1_out = (idx_out lsr 1) land 1 = 1 in
          let b2_out = (idx_out lsr 2) land 1 = 1 in
          cstate_out.(target_q_0) <- b0_out;
          cstate_out.(target_q_1) <- b1_out;
          cstate_out.(target_q_2) <- b2_out;
          let _, _, k' = cstate_to_index cstate_out in
          Stdlib.Bigarray.Array2.set new_mat (k' + 1) (k + 1) g_val)
      done
    done;
    { n; mat = new_mat }
end

module Gates = struct
  let c_of_float r = Stdlib.Complex.{ re = r; im = 0.0 }
  let c_zero = Stdlib.Complex.zero
  let c_one = Stdlib.Complex.one
  let c_i = Stdlib.Complex.{ re = 0.0; im = 1.0 }
  let c_neg_i = Stdlib.Complex.{ re = 0.0; im = -1.0 }
  let c_neg_one = c_of_float (-1.0)
  let c_sqrt2_inv = c_of_float (1.0 /. Float.sqrt 2.0)
  let c_half = c_of_float 0.5

  let x : Unitary.t =
    { n = 1; mat = Mat.of_array [| [| c_zero; c_one |]; [| c_one; c_zero |] |] }

  let y : Unitary.t =
    { n = 1; mat = Mat.of_array [| [| c_zero; c_neg_i |]; [| c_i; c_zero |] |] }

  let z : Unitary.t =
    {
      n = 1;
      mat = Mat.of_array [| [| c_one; c_zero |]; [| c_zero; c_neg_one |] |];
    }

  let h : Unitary.t =
    {
      n = 1;
      mat =
        Mat.of_array
          [|
            [| c_sqrt2_inv; c_sqrt2_inv |];
            [| c_sqrt2_inv; Stdlib.Complex.mul c_neg_one c_sqrt2_inv |];
          |];
    }

  let cnot : Unitary.t =
    {
      n = 2;
      mat =
        Mat.of_array
          [|
            [| c_one; c_zero; c_zero; c_zero |];
            [| c_zero; c_one; c_zero; c_zero |];
            [| c_zero; c_zero; c_zero; c_one |];
            [| c_zero; c_zero; c_one; c_zero |];
          |];
    }

  let swap : Unitary.t =
    {
      n = 2;
      mat =
        Mat.of_array
          [|
            [| c_one; c_zero; c_zero; c_zero |];
            [| c_zero; c_zero; c_one; c_zero |];
            [| c_zero; c_one; c_zero; c_zero |];
            [| c_zero; c_zero; c_zero; c_one |];
          |];
    }

  let h_tensor_h : Unitary.t =
    let open Stdlib in
    {
      n = 2;
      mat =
        Mat.of_array
          [|
            [| c_half; c_half; c_half; c_half |];
            [|
              c_half;
              Complex.mul c_neg_one c_half;
              c_half;
              Complex.mul c_neg_one c_half;
            |];
            [|
              c_half;
              c_half;
              Complex.mul c_neg_one c_half;
              Complex.mul c_neg_one c_half;
            |];
            [|
              c_half;
              Complex.mul c_neg_one c_half;
              Complex.mul c_neg_one c_half;
              c_half;
            |];
          |];
    }

  let toffoli : Unitary.t =
    {
      n = 3;
      mat =
        Mat.of_array
          [|
            [| c_one; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero |];
            [| c_zero; c_one; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero |];
            [| c_zero; c_zero; c_one; c_zero; c_zero; c_zero; c_zero; c_zero |];
            [| c_zero; c_zero; c_zero; c_one; c_zero; c_zero; c_zero; c_zero |];
            [| c_zero; c_zero; c_zero; c_zero; c_one; c_zero; c_zero; c_zero |];
            [| c_zero; c_zero; c_zero; c_zero; c_zero; c_one; c_zero; c_zero |];
            [| c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_one |];
            [| c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_one; c_zero |];
          |];
    }
end
