(** Unit tests for Quantum module *)

open! Base
open Ohml.Quantum
open Lacaml.Z

(** {1 Helper Functions} *)

(** Complex number creation helpers *)
let c_of_float r = Stdlib.Complex.{ re = r; im = 0.0 }

let c_zero = Stdlib.Complex.zero
let c_one = Stdlib.Complex.one
let c_i = Stdlib.Complex.{ re = 0.0; im = 1.0 }

(** Check if two complex numbers are approximately equal *)
let complex_approx_equal ?(epsilon = 1e-10) c1 c2 =
  let open Stdlib.Complex in
  let diff = norm (sub c1 c2) in
  Float.(diff < epsilon)

(** Check if two vectors are approximately equal *)
let vec_approx_equal ?(epsilon = 1e-10) v1 v2 =
  let n1 = Bigarray.Array1.dim v1 in
  let n2 = Bigarray.Array1.dim v2 in
  if n1 <> n2 then false
  else
    let rec check i =
      if i > n1 then true
      else
        let c1 = Bigarray.Array1.get v1 i in
        let c2 = Bigarray.Array1.get v2 i in
        complex_approx_equal ~epsilon c1 c2 && check (i + 1)
    in
    check 1

(** Check if two matrices are approximately equal *)
let mat_approx_equal ?(epsilon = 1e-10) m1 m2 =
  let rows1 = Mat.dim1 m1 in
  let cols1 = Mat.dim2 m1 in
  let rows2 = Mat.dim1 m2 in
  let cols2 = Mat.dim2 m2 in
  if rows1 <> rows2 || cols1 <> cols2 then false
  else
    let rec check i j =
      if i > rows1 then true
      else if j > cols1 then check (i + 1) 1
      else
        let c1 = Bigarray.Array2.get m1 i j in
        let c2 = Bigarray.Array2.get m2 i j in
        complex_approx_equal ~epsilon c1 c2 && check i (j + 1)
    in
    check 1 1

(** Check if a vector is normalized (norm = 1) *)
let is_normalized ?(epsilon = 1e-10) v =
  let norm_sq = ref 0.0 in
  let n = Bigarray.Array1.dim v in
  for i = 1 to n do
    let c = Bigarray.Array1.get v i in
    norm_sq := Float.(!norm_sq + Stdlib.Complex.norm2 c)
  done;
  Float.(abs (!norm_sq - 1.0) < epsilon)

(** Check if a matrix is unitary (U * U† = I) *)
let is_unitary ?(epsilon = 1e-10) u =
  let u_dagger = Mat.map Stdlib.Complex.conj (Mat.transpose_copy u) in
  let product = gemm u u_dagger in
  let n = Mat.dim1 u in
  let identity = Mat.identity n in
  mat_approx_equal ~epsilon product identity

(** {1 QState Module Tests} *)

module TestQState = struct
  (** Test of_cstate for 1-qubit |0> *)
  let test_of_cstate_1qubit_0 () =
    let qstate = QState.of_cstate [| false |] in
    Alcotest.(check int) "n = 1" 1 qstate.n;
    Alcotest.(check int) "dim = 2" 2 (QState.dim qstate);
    let expected = Vec.of_array [| c_one; c_zero |] in
    Alcotest.(check bool)
      "|0> state" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 1-qubit |1> *)
  let test_of_cstate_1qubit_1 () =
    let qstate = QState.of_cstate [| true |] in
    Alcotest.(check int) "n = 1" 1 qstate.n;
    Alcotest.(check int) "dim = 2" 2 (QState.dim qstate);
    let expected = Vec.of_array [| c_zero; c_one |] in
    Alcotest.(check bool)
      "|1> state" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 2-qubit |00> *)
  let test_of_cstate_2qubit_00 () =
    let qstate = QState.of_cstate [| false; false |] in
    Alcotest.(check int) "n = 2" 2 qstate.n;
    Alcotest.(check int) "dim = 4" 4 (QState.dim qstate);
    let expected = Vec.of_array [| c_one; c_zero; c_zero; c_zero |] in
    Alcotest.(check bool)
      "|00> state" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 2-qubit [|false; true|] (k=2) -> |10> *)
  let test_of_cstate_2qubit_01 () =
    let qstate = QState.of_cstate [| false; true |] in
    (* [|false; true|]: q0=0, q1=1 -> k = 2, so vec[3] = 1 *)
    let expected = Vec.of_array [| c_zero; c_zero; c_one; c_zero |] in
    Alcotest.(check bool)
      "|10> state (k=2)" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 2-qubit [|true; false|] (k=1) -> |01> *)
  let test_of_cstate_2qubit_10 () =
    let qstate = QState.of_cstate [| true; false |] in
    (* [|true; false|]: q0=1, q1=0 -> k = 1, so vec[2] = 1 *)
    let expected = Vec.of_array [| c_zero; c_one; c_zero; c_zero |] in
    Alcotest.(check bool)
      "|01> state (k=1)" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 2-qubit |11> *)
  let test_of_cstate_2qubit_11 () =
    let qstate = QState.of_cstate [| true; true |] in
    let expected = Vec.of_array [| c_zero; c_zero; c_zero; c_one |] in
    Alcotest.(check bool)
      "|11> state" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 3-qubit |000> *)
  let test_of_cstate_3qubit_000 () =
    let qstate = QState.of_cstate [| false; false; false |] in
    Alcotest.(check int) "n = 3" 3 qstate.n;
    Alcotest.(check int) "dim = 8" 8 (QState.dim qstate);
    let expected =
      Vec.of_array
        [| c_one; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero |]
    in
    Alcotest.(check bool)
      "|000> state" true
      (vec_approx_equal qstate.vec expected)

  (** Test of_cstate for 3-qubit |111> *)
  let test_of_cstate_3qubit_111 () =
    let qstate = QState.of_cstate [| true; true; true |] in
    let expected =
      Vec.of_array
        [| c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_zero; c_one |]
    in
    Alcotest.(check bool)
      "|111> state" true
      (vec_approx_equal qstate.vec expected)

  (** Test that basis states are normalized *)
  let test_basis_states_normalized () =
    let qstate1_0 = QState.of_cstate [| false |] in
    let qstate1_1 = QState.of_cstate [| true |] in
    let qstate2_00 = QState.of_cstate [| false; false |] in
    let qstate2_11 = QState.of_cstate [| true; true |] in
    Alcotest.(check bool) "|0> normalized" true (is_normalized qstate1_0.vec);
    Alcotest.(check bool) "|1> normalized" true (is_normalized qstate1_1.vec);
    Alcotest.(check bool) "|00> normalized" true (is_normalized qstate2_00.vec);
    Alcotest.(check bool) "|11> normalized" true (is_normalized qstate2_11.vec)

  (** Test observe on 1-qubit |0> state (should always return [|false|]) *)
  let test_observe_1qubit_0 () =
    let qstate = QState.of_cstate [| false |] in
    for _i = 1 to 100 do
      let result = QState.observe qstate in
      Alcotest.(check int) "result length" 1 (Array.length result);
      Alcotest.(check bool) "observe |0>" false result.(0)
    done

  (** Test observe on 1-qubit |1> state (should always return [|true|]) *)
  let test_observe_1qubit_1 () =
    let qstate = QState.of_cstate [| true |] in
    for _i = 1 to 100 do
      let result = QState.observe qstate in
      Alcotest.(check int) "result length" 1 (Array.length result);
      Alcotest.(check bool) "observe |1>" true result.(0)
    done

  (** Test observe on 2-qubit |00> state *)
  let test_observe_2qubit_00 () =
    let qstate = QState.of_cstate [| false; false |] in
    for _i = 1 to 100 do
      let result = QState.observe qstate in
      Alcotest.(check int) "result length" 2 (Array.length result);
      Alcotest.(check bool) "observe |00> bit 0" false result.(0);
      Alcotest.(check bool) "observe |00> bit 1" false result.(1)
    done

  (** Test observe on 2-qubit |11> state *)
  let test_observe_2qubit_11 () =
    let qstate = QState.of_cstate [| true; true |] in
    for _i = 1 to 100 do
      let result = QState.observe qstate in
      Alcotest.(check int) "result length" 2 (Array.length result);
      Alcotest.(check bool) "observe |11> bit 0" true result.(0);
      Alcotest.(check bool) "observe |11> bit 1" true result.(1)
    done

  (** Test observe on 1-qubit superposition state *)
  let test_observe_1qubit_superposition () =
    (* Create |+> = (|0> + |1>) / sqrt(2) using Hadamard *)
    let hadamard = Gates.h in
    let qstate0 = QState.of_cstate [| false |] in
    let qstate = Unitary.apply hadamard qstate0 in
    (* Run multiple times and collect results *)
    let results = ref (false, false) in
    for _i = 1 to 1000 do
      let result = QState.observe qstate in
      if not result.(0) then results := (true, snd !results)
      else results := (fst !results, true)
    done;
    (* Should have observed both outcomes *)
    Alcotest.(check bool) "observed |0>" true (fst !results);
    Alcotest.(check bool) "observed |1>" true (snd !results)

  (** Test observe on 2-qubit superposition state *)
  let test_observe_2qubit_superposition () =
    (* Create uniform superposition using Hadamard on each qubit *)
    (* H ⊗ H |00> = (|00> + |01> + |10> + |11>) / 2 *)
    let hadamard_hadamard = Gates.h_tensor_h in
    let qstate00 = QState.of_cstate [| false; false |] in
    let qstate = Unitary.apply hadamard_hadamard qstate00 in
    (* Run multiple times and collect results *)
    let results = Array.init 4 ~f:(fun _ -> ref false) in
    for _i = 1 to 1000 do
      let result = QState.observe qstate in
      let b0 = result.(0) in
      let b1 = result.(1) in
      match (b0, b1) with
      | false, false -> results.(0) := true (* |00> (k=0) *)
      | true, false -> results.(1) := true (* |01> (k=1) *)
      | false, true -> results.(2) := true (* |10> (k=2) *)
      | true, true -> results.(3) := true (* |11> (k=3) *)
    done;
    (* Should have observed all four outcomes *)
    Alcotest.(check bool) "observed |00>" true !(results.(0));
    Alcotest.(check bool) "observed |01>" true !(results.(1));
    Alcotest.(check bool) "observed |10>" true !(results.(2));
    Alcotest.(check bool) "observed |11>" true !(results.(3))

  let suite =
    [
      ("of_cstate 1-qubit |0>", `Quick, test_of_cstate_1qubit_0);
      ("of_cstate 1-qubit |1>", `Quick, test_of_cstate_1qubit_1);
      ("of_cstate 2-qubit |00> (k=0)", `Quick, test_of_cstate_2qubit_00);
      ("of_cstate 2-qubit |10> (k=2)", `Quick, test_of_cstate_2qubit_01);
      ("of_cstate 2-qubit |01> (k=1)", `Quick, test_of_cstate_2qubit_10);
      ("of_cstate 2-qubit |11> (k=3)", `Quick, test_of_cstate_2qubit_11);
      ("of_cstate 3-qubit |000>", `Quick, test_of_cstate_3qubit_000);
      ("of_cstate 3-qubit |111>", `Quick, test_of_cstate_3qubit_111);
      ("basis states normalized", `Quick, test_basis_states_normalized);
      ("observe 1-qubit |0>", `Quick, test_observe_1qubit_0);
      ("observe 1-qubit |1>", `Quick, test_observe_1qubit_1);
      ("observe 2-qubit |00>", `Quick, test_observe_2qubit_00);
      ("observe 2-qubit |11>", `Quick, test_observe_2qubit_11);
      ( "observe 1-qubit superposition",
        `Quick,
        test_observe_1qubit_superposition );
      ( "observe 2-qubit superposition",
        `Quick,
        test_observe_2qubit_superposition );
    ]
end

(** {1 Unitary Module Tests} *)

module TestUnitary = struct
  (** Test identity for 1-qubit *)
  let test_identity_1qubit () =
    let id = Unitary.identity 1 in
    Alcotest.(check int) "n = 1" 1 id.n;
    Alcotest.(check int) "dim = 2" 2 (Unitary.dim id);
    let expected = Mat.identity 2 in
    Alcotest.(check bool)
      "identity matrix" true
      (mat_approx_equal id.mat expected)

  (** Test identity for 2-qubit *)
  let test_identity_2qubit () =
    let id = Unitary.identity 2 in
    Alcotest.(check int) "n = 2" 2 id.n;
    Alcotest.(check int) "dim = 4" 4 (Unitary.dim id);
    let expected = Mat.identity 4 in
    Alcotest.(check bool)
      "identity matrix" true
      (mat_approx_equal id.mat expected)

  (** Test identity is unitary *)
  let test_identity_unitary () =
    let id1 = Unitary.identity 1 in
    let id2 = Unitary.identity 2 in
    Alcotest.(check bool)
      "1-qubit identity is unitary" true (is_unitary id1.mat);
    Alcotest.(check bool)
      "2-qubit identity is unitary" true (is_unitary id2.mat)

  (** Test apply identity (should not change state) *)
  let test_apply_identity () =
    let qstate1 = QState.of_cstate [| false |] in
    let qstate2 = QState.of_cstate [| true; false |] in
    let result1 = Unitary.apply (Unitary.identity 1) qstate1 in
    let result2 = Unitary.apply (Unitary.identity 2) qstate2 in
    Alcotest.(check bool)
      "identity preserves 1-qubit state" true
      (vec_approx_equal qstate1.vec result1.vec);
    Alcotest.(check bool)
      "identity preserves 2-qubit state" true
      (vec_approx_equal qstate2.vec result2.vec)

  (** Test apply dimension mismatch *)
  let test_apply_dimension_mismatch () =
    let unitary1 = Unitary.identity 1 in
    let qstate2 = QState.of_cstate [| false; false |] in
    Alcotest.check_raises "dimension mismatch"
      (DimensionMismatch "Unitary.apply: Matrix (n=1) and QState (n=2) mismatch")
      (fun () -> ignore (Unitary.apply unitary1 qstate2))

  (** Test mul with identity (should return other matrix) *)
  let test_mul_identity () =
    let id = Unitary.identity 1 in
    let x = Gates.x in
    let result1 = Unitary.mul id x in
    let result2 = Unitary.mul x id in
    Alcotest.(check bool) "I * X = X" true (mat_approx_equal result1.mat x.mat);
    Alcotest.(check bool) "X * I = X" true (mat_approx_equal result2.mat x.mat)

  (** Test mul dimension mismatch *)
  let test_mul_dimension_mismatch () =
    let unitary1 = Unitary.identity 1 in
    let unitary2 = Unitary.identity 2 in
    Alcotest.check_raises "dimension mismatch"
      (DimensionMismatch
         "Unitary.mul: Matrix A (n=1) and Matrix B (n=2) mismatch") (fun () ->
        ignore (Unitary.mul unitary1 unitary2))

  (** Test invert of identity *)
  let test_invert_identity () =
    let id = Unitary.identity 1 in
    let inv = Unitary.invert id in
    Alcotest.(check bool) "invert(I) = I" true (mat_approx_equal inv.mat id.mat)

  (** Test Pauli X gate (bit flip) *)
  let test_pauli_x () =
    (* X = [[0, 1], [1, 0]] *)
    let x = Gates.x in
    (* X is unitary *)
    Alcotest.(check bool) "X is unitary" true (is_unitary x.mat);
    (* X|0> = |1> *)
    let qstate0 = QState.of_cstate [| false |] in
    let result0 = Unitary.apply x qstate0 in
    let expected1 = QState.of_cstate [| true |] in
    Alcotest.(check bool)
      "X|0> = |1>" true
      (vec_approx_equal result0.vec expected1.vec);
    (* X|1> = |0> *)
    let qstate1 = QState.of_cstate [| true |] in
    let result1 = Unitary.apply x qstate1 in
    let expected0 = QState.of_cstate [| false |] in
    Alcotest.(check bool)
      "X|1> = |0>" true
      (vec_approx_equal result1.vec expected0.vec)

  (** Test Pauli Y gate *)
  let test_pauli_y () =
    (* Y = [[0, -i], [i, 0]] *)
    let y = Gates.y in
    (* Y is unitary *)
    Alcotest.(check bool) "Y is unitary" true (is_unitary y.mat);
    (* Y|0> = i|1> *)
    let qstate0 = QState.of_cstate [| false |] in
    let result0 = Unitary.apply y qstate0 in
    let expected = Vec.of_array [| c_zero; c_i |] in
    Alcotest.(check bool)
      "Y|0> = i|1>" true
      (vec_approx_equal result0.vec expected)

  (** Test Pauli Z gate *)
  let test_pauli_z () =
    (* Z = [[1, 0], [0, -1]] *)
    let z = Gates.z in
    (* Z is unitary *)
    Alcotest.(check bool) "Z is unitary" true (is_unitary z.mat);
    (* Z|0> = |0> *)
    let qstate0 = QState.of_cstate [| false |] in
    let result0 = Unitary.apply z qstate0 in
    Alcotest.(check bool)
      "Z|0> = |0>" true
      (vec_approx_equal result0.vec qstate0.vec);
    (* Z|1> = -|1> *)
    let qstate1 = QState.of_cstate [| true |] in
    let result1 = Unitary.apply z qstate1 in
    let expected = Vec.of_array [| c_zero; c_of_float (-1.0) |] in
    Alcotest.(check bool)
      "Z|1> = -|1>" true
      (vec_approx_equal result1.vec expected)

  (** Test Hadamard gate *)
  let test_hadamard () =
    (* H = [[1, 1], [1, -1]] / sqrt(2) *)
    let h = Gates.h in
    (* H is unitary *)
    Alcotest.(check bool) "H is unitary" true (is_unitary h.mat);
    (* H|0> = |+> *)
    let qstate0 = QState.of_cstate [| false |] in
    let result0 = Unitary.apply h qstate0 in
    Alcotest.(check bool) "H|0> normalized" true (is_normalized result0.vec);
    (* H|1> = |-> *)
    let qstate1 = QState.of_cstate [| true |] in
    let result1 = Unitary.apply h qstate1 in
    Alcotest.(check bool) "H|1> normalized" true (is_normalized result1.vec)

  (** Test invert *)
  let test_invert () =
    (* Create arbitrary unitary (Pauli X) *)
    let x = Gates.x in
    let x_inv = Unitary.invert x in
    (* X * X† = I *)
    let product = Unitary.mul x x_inv in
    Alcotest.(check bool)
      "X * X† = I" true
      (mat_approx_equal product.mat (Unitary.identity 1).mat);
    (* X is self-inverse: X * X = I *)
    let x_squared = Unitary.mul x x in
    Alcotest.(check bool)
      "X² = I" true
      (mat_approx_equal x_squared.mat (Unitary.identity 1).mat)

  (** Test mul associativity *)
  let test_mul_associativity () =
    let x = Gates.x in
    let z = Gates.z in
    let h = Gates.h in
    (* (X * Z) * H = X * (Z * H) *)
    let left = Unitary.mul (Unitary.mul x z) h in
    let right = Unitary.mul x (Unitary.mul z h) in
    Alcotest.(check bool)
      "associativity" true
      (mat_approx_equal left.mat right.mat)

  (** Test CNOT gate (controlled-NOT) with control=q1 (MSB), target=q0 (LSB) *)
  let test_cnot () =
    (* Standard CNOT with control=q1 (MSB), target=q0 (LSB) *)
    let cnot = Gates.cnot in
    (* CNOT is unitary *)
    Alcotest.(check bool) "CNOT is unitary" true (is_unitary cnot.mat);
    (* CNOT |00> = |00> (k=0 -> k=0) *)
    let qstate_00 = QState.of_cstate [| false; false |] in
    let result_00 = Unitary.apply cnot qstate_00 in
    Alcotest.(check bool)
      "CNOT |00> = |00>" true
      (vec_approx_equal result_00.vec qstate_00.vec);
    (* CNOT |01> = |01> (k=1 -> k=1) *)
    let qstate_10a = QState.of_cstate [| true; false |] in
    let result_10a = Unitary.apply cnot qstate_10a in
    Alcotest.(check bool)
      "CNOT |01> = |01>" true
      (vec_approx_equal result_10a.vec qstate_10a.vec);
    (* CNOT |10> = |11> (k=2 -> k=3) *)
    let qstate_01a = QState.of_cstate [| false; true |] in
    let result_01a = Unitary.apply cnot qstate_01a in
    let expected_11 = QState.of_cstate [| true; true |] in
    Alcotest.(check bool)
      "CNOT |10> = |11>" true
      (vec_approx_equal result_01a.vec expected_11.vec);
    (* CNOT |11> = |10> (k=3 -> k=2) *)
    let qstate_11 = QState.of_cstate [| true; true |] in
    let result_11 = Unitary.apply cnot qstate_11 in
    let expected_01a = QState.of_cstate [| false; true |] in
    Alcotest.(check bool)
      "CNOT |11> = |10>" true
      (vec_approx_equal result_11.vec expected_01a.vec)

  (** Test SWAP gate *)
  let test_swap () =
    (* SWAP |q1 q0> -> |q0 q1> *)
    let swap = Gates.swap in
    (* SWAP is unitary *)
    Alcotest.(check bool) "SWAP is unitary" true (is_unitary swap.mat);
    (* SWAP|01> = |10> *)
    let qstate01 = QState.of_cstate [| true; false |] in
    (* k=1 *)
    let result01 = Unitary.apply swap qstate01 in
    let expected10 = QState.of_cstate [| false; true |] in
    (* k=2 *)
    Alcotest.(check bool)
      "SWAP|01> = |10>" true
      (vec_approx_equal result01.vec expected10.vec);
    (* SWAP|10> = |01> *)
    let qstate10 = QState.of_cstate [| false; true |] in
    (* k=2 *)
    let result10 = Unitary.apply swap qstate10 in
    let expected01 = QState.of_cstate [| true; false |] in
    (* k=1 *)
    Alcotest.(check bool)
      "SWAP|10> = |01>" true
      (vec_approx_equal result10.vec expected01.vec)

  (** Test tensor_product (I(1) ⊗ X) *)
  let test_tensor_product_ix () =
    let id1 = Unitary.identity 1 in
    let x = Gates.x in
    (* I ⊗ X (n=2, dim=4) *)
    let ix = Unitary.tensor_product id1 x in
    Alcotest.(check int) "n = 2" 2 ix.n;
    Alcotest.(check int) "dim = 4" 4 (Unitary.dim ix);
    (*
     * I = [[1, 0], [0, 1]]
     * X = [[0, 1], [1, 0]]
     * I ⊗ X = [[1*X, 0*X], [0*X, 1*X]]
     * = [[0, 1, 0, 0],
     * [1, 0, 0, 0],
     * [0, 0, 0, 1],
     * [0, 0, 1, 0]]
     *)
    let expected_mat =
      Mat.of_array
        [|
          [| c_zero; c_one; c_zero; c_zero |];
          [| c_one; c_zero; c_zero; c_zero |];
          [| c_zero; c_zero; c_zero; c_one |];
          [| c_zero; c_zero; c_one; c_zero |];
        |]
    in
    Alcotest.(check bool)
      "I o X matrix" true
      (mat_approx_equal ix.mat expected_mat)

  (** Test tensor_product (X ⊗ I(1)) *)
  let test_tensor_product_xi () =
    let id1 = Unitary.identity 1 in
    let x = Gates.x in
    (* X ⊗ I (n=2, dim=4) *)
    let xi = Unitary.tensor_product x id1 in
    Alcotest.(check int) "n = 2" 2 xi.n;
    Alcotest.(check int) "dim = 4" 4 (Unitary.dim xi);
    (*
     * X = [[0, 1], [1, 0]]
     * I = [[1, 0], [0, 1]]
     * X ⊗ I = [[0*I, 1*I], [1*I, 0*I]]
     * = [[0, 0, 1, 0],
     * [0, 0, 0, 1],
     * [1, 0, 0, 0],
     * [0, 1, 0, 0]]
     *)
    let expected_mat =
      Mat.of_array
        [|
          [| c_zero; c_zero; c_one; c_zero |];
          [| c_zero; c_zero; c_zero; c_one |];
          [| c_one; c_zero; c_zero; c_zero |];
          [| c_zero; c_one; c_zero; c_zero |];
        |]
    in
    Alcotest.(check bool)
      "X o I matrix" true
      (mat_approx_equal xi.mat expected_mat)

  (** Test apply_gate_1 (n=3, target=q0, X) -> I ⊗ I ⊗ X *)
  let test_apply_gate_1_q0 () =
    let x = Gates.x in
    let n = 3 in
    let u = Unitary.apply_gate_1 n 0 x in
    Alcotest.(check int) "n = 3" 3 u.n;
    Alcotest.(check int) "dim = 8" 8 (Unitary.dim u);
    (* |000> (k=0) -> |001> (k=1) *)
    let q_in = QState.of_cstate [| false; false; false |] in
    let q_out = Unitary.apply u q_in in
    let q_exp = QState.of_cstate [| true; false; false |] in
    (* |001> (q0=1) *)
    Alcotest.(check bool)
      "X(q0) |000> = |001>" true
      (vec_approx_equal q_out.vec q_exp.vec);
    (* |010> (k=2) -> |011> (k=3) *)
    let q_in = QState.of_cstate [| false; true; false |] in
    let q_out = Unitary.apply u q_in in
    let q_exp = QState.of_cstate [| true; true; false |] in
    (* |011> (q0=1) *)
    Alcotest.(check bool)
      "X(q0) |010> = |011>" true
      (vec_approx_equal q_out.vec q_exp.vec)

  (** Test apply_gate_1 (n=3, target=q2, X) -> X ⊗ I ⊗ I *)
  let test_apply_gate_1_q2 () =
    let x = Gates.x in
    let n = 3 in
    let u = Unitary.apply_gate_1 n 2 x in
    Alcotest.(check int) "n = 3" 3 u.n;
    Alcotest.(check int) "dim = 8" 8 (Unitary.dim u);
    (* |000> (k=0) -> |100> (k=4) *)
    let q_in = QState.of_cstate [| false; false; false |] in
    let q_out = Unitary.apply u q_in in
    let q_exp = QState.of_cstate [| false; false; true |] in
    (* |100> (q2=1) *)
    Alcotest.(check bool)
      "X(q2) |000> = |100>" true
      (vec_approx_equal q_out.vec q_exp.vec);
    (* |001> (k=1) -> |101> (k=5) *)
    let q_in = QState.of_cstate [| true; false; false |] in
    let q_out = Unitary.apply u q_in in
    let q_exp = QState.of_cstate [| true; false; true |] in
    (* |101> (q2=1) *)
    Alcotest.(check bool)
      "X(q2) |001> = |101>" true
      (vec_approx_equal q_out.vec q_exp.vec)

  (** Test apply_gate_2 (n=3, CNOT(q1, q0)) -> I ⊗ CNOT *)
  let test_apply_gate_2_cnot_10 () =
    let cnot = Gates.cnot in
    (* control=q1, target=q0 *)
    let n = 3 in
    (* CNOT gate's q0 -> target 0 *)
    (* CNOT gate's q1 -> target 1 *)
    let u = Unitary.apply_gate_2 n 0 1 cnot in
    (* I ⊗ CNOT (n=3) *)
    let i1 = Unitary.identity 1 in
    let expected_u = Unitary.tensor_product i1 cnot in
    Alcotest.(check bool)
      "I o CNOT matrix" true
      (mat_approx_equal u.mat expected_u.mat)

  (** Test apply_gate_2 (n=3, CNOT(q2, q0)) -> Non-adjacent *)
  let test_apply_gate_2_cnot_20 () =
    let cnot = Gates.cnot in
    (* control=q1, target=q0 *)
    let n = 3 in
    (* CNOT gate's q0 (target) -> target 0 *)
    (* CNOT gate's q1 (control) -> target 2 *)
    let u = Unitary.apply_gate_2 n 0 2 cnot in
    (* |100> (k=4) -> C=q2=1, T=q0=0 -> T flips *)
    (* |100> (cstate=[|false; false; true|]) *)
    (* |101> (cstate=[|true; false; true|]) (k=5) *)
    let q_in_100 = QState.of_cstate [| false; false; true |] in
    let q_out_100 = Unitary.apply u q_in_100 in
    let q_exp_101 = QState.of_cstate [| true; false; true |] in
    Alcotest.(check bool)
      "CNOT(q2,q0) |100> = |101>" true
      (vec_approx_equal q_out_100.vec q_exp_101.vec);
    (* |110> (k=6) -> C=q2=1, T=q0=0 -> T flips *)
    (* |110> (cstate=[|false; true; true|]) *)
    (* |111> (cstate=[|true; true; true|]) (k=7) *)
    let q_in_110 = QState.of_cstate [| false; true; true |] in
    let q_out_110 = Unitary.apply u q_in_110 in
    let q_exp_111 = QState.of_cstate [| true; true; true |] in
    Alcotest.(check bool)
      "CNOT(q2,q0) |110> = |111>" true
      (vec_approx_equal q_out_110.vec q_exp_111.vec);
    (* |010> (k=2) -> C=q2=0, T=q0=0 -> T no flip *)
    (* |010> (cstate=[|false; true; false|]) *)
    let q_in_010 = QState.of_cstate [| false; true; false |] in
    let q_out_010 = Unitary.apply u q_in_010 in
    Alcotest.(check bool)
      "CNOT(q2,q0) |010> = |010>" true
      (vec_approx_equal q_out_010.vec q_in_010.vec)

  (** Test apply_gate_2 (n=3, CNOT(q0, q2)) -> Flipped control/target *)
  let test_apply_gate_2_cnot_02 () =
    let cnot = Gates.cnot in
    (* control=q1, target=q0 *)
    let n = 3 in
    (* CNOT gate's q0 (target) -> target 2 *)
    (* CNOT gate's q1 (control) -> target 0 *)
    let u = Unitary.apply_gate_2 n 2 0 cnot in
    (* |001> (k=1) -> C=q0=1, T=q2=0 -> T flips *)
    (* |001> (cstate=[|true; false; false|]) *)
    (* |101> (cstate=[|true; false; true|]) (k=5) *)
    let q_in_001 = QState.of_cstate [| true; false; false |] in
    let q_out_001 = Unitary.apply u q_in_001 in
    let q_exp_101 = QState.of_cstate [| true; false; true |] in
    Alcotest.(check bool)
      "CNOT(q0,q2) |001> = |101>" true
      (vec_approx_equal q_out_001.vec q_exp_101.vec);
    (* |000> (k=0) -> C=q0=0, T=q2=0 -> T no flip *)
    (* |000> (cstate=[|false; false; false|]) *)
    let q_in_000 = QState.of_cstate [| false; false; false |] in
    let q_out_000 = Unitary.apply u q_in_000 in
    Alcotest.(check bool)
      "CNOT(q0,q2) |000> = |000>" true
      (vec_approx_equal q_out_000.vec q_in_000.vec)

  let suite =
    [
      ("identity 1-qubit", `Quick, test_identity_1qubit);
      ("identity 2-qubit", `Quick, test_identity_2qubit);
      ("identity is unitary", `Quick, test_identity_unitary);
      ("apply identity", `Quick, test_apply_identity);
      ("apply dimension mismatch", `Quick, test_apply_dimension_mismatch);
      ("mul with identity", `Quick, test_mul_identity);
      ("mul dimension mismatch", `Quick, test_mul_dimension_mismatch);
      ("invert identity", `Quick, test_invert_identity);
      ("Pauli X gate", `Quick, test_pauli_x);
      ("Pauli Y gate", `Quick, test_pauli_y);
      ("Pauli Z gate", `Quick, test_pauli_z);
      ("Hadamard gate", `Quick, test_hadamard);
      ("invert", `Quick, test_invert);
      ("mul associativity", `Quick, test_mul_associativity);
      ("CNOT gate", `Quick, test_cnot);
      ("SWAP gate", `Quick, test_swap);
      ("tensor_product I ⊗ X", `Quick, test_tensor_product_ix);
      ("tensor_product X ⊗ I", `Quick, test_tensor_product_xi);
      ("apply_gate_1 X(q0) n=3", `Quick, test_apply_gate_1_q0);
      ("apply_gate_1 X(q2) n=3", `Quick, test_apply_gate_1_q2);
      ("apply_gate_2 CNOT(q1,q0) n=3", `Quick, test_apply_gate_2_cnot_10);
      ("apply_gate_2 CNOT(q2,q0) n=3", `Quick, test_apply_gate_2_cnot_20);
      ("apply_gate_2 CNOT(q0,q2) n=3", `Quick, test_apply_gate_2_cnot_02);
    ]
end

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Quantum - QState", TestQState.suite);
    ("Quantum - Unitary", TestUnitary.suite);
  ]
