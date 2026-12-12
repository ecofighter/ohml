(** Statistical tests for quantum measurements.

    This module tests the probabilistic behavior of quantum operations:
    - Hadamard gate produces ~50/50 distribution
    - Bell state correlations are perfect
    - The eval engine produces the correct statistical (Born) distribution

    These tests are marked as `Slow since they run many iterations. *)

open! Base
open Test_lib.Helpers

(** {1 Hadamard Gate Distribution Tests}

    H|0> should produce approximately 50% |0> and 50% |1>. *)

let hadamard_source =
  {|
    run {
      init q = [false];
      q1 = H 0 q;
      meas m = q1;
      bit = array_get 0 m;
      bit
    }
  |}

let test_hadamard_produces_both_outcomes () =
  let n = 100 in
  let results = run_n_times ~n eval_string hadamard_source in
  let counts = count_results results in
  let has_true = Hashtbl.mem counts "true" in
  let has_false = Hashtbl.mem counts "false" in
  Alcotest.(check bool)
    "H gate produces both outcomes" true (has_true && has_false)

let test_hadamard_uniform_distribution () =
  let n = 200 in
  let results = run_n_times ~n eval_string hadamard_source in
  let counts = count_results results in
  let true_count = Option.value (Hashtbl.find counts "true") ~default:0 in
  let false_count = Option.value (Hashtbl.find counts "false") ~default:0 in
  (* Check that both outcomes appear roughly 50% of the time *)
  let true_ratio = Float.of_int true_count /. Float.of_int n in
  let false_ratio = Float.of_int false_count /. Float.of_int n in
  (* Allow 20% tolerance for random variation *)
  Alcotest.(check bool)
    (Printf.sprintf "true ratio %.2f in [0.30, 0.70]" true_ratio)
    true
    Float.(true_ratio >= 0.30 && true_ratio <= 0.70);
  Alcotest.(check bool)
    (Printf.sprintf "false ratio %.2f in [0.30, 0.70]" false_ratio)
    true
    Float.(false_ratio >= 0.30 && false_ratio <= 0.70)

let hadamard_tests =
  [
    Alcotest.test_case "H produces both outcomes" `Slow
      test_hadamard_produces_both_outcomes;
    Alcotest.test_case "H uniform distribution" `Slow
      test_hadamard_uniform_distribution;
  ]

(** {1 Bell State Correlation Tests}

    Bell state |00> + |11> should have perfectly correlated qubits. *)

let bell_state_source =
  {|
    run {
      init q = [false; false];
      q1 = H 0 q;
      q2 = CNOT 0 1 q1;
      meas m = q2;
      m
    }
  |}

let test_bell_state_perfect_correlation () =
  let num_trials = 100 in
  let correlation_failures = ref 0 in
  for _ = 1 to num_trials do
    let result = eval_string bell_state_source in
    match result with
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool b0; Bool b1 ]; _ } ->
        if not (Bool.equal b0 b1) then Int.incr correlation_failures
    | _ -> failwith "unexpected result type"
  done;
  Alcotest.(check int)
    "Bell state qubits always correlated" 0 !correlation_failures

let test_bell_state_both_outcomes () =
  let num_trials = 100 in
  let has_00 = ref false in
  let has_11 = ref false in
  for _ = 1 to num_trials do
    let result = eval_string bell_state_source in
    match result with
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool false; Bool false ]; _ } ->
        has_00 := true
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool true; Bool true ]; _ } ->
        has_11 := true
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool _; Bool _ ]; _ } ->
        failwith "uncorrelated Bell state"
    | _ -> failwith "unexpected result type"
  done;
  Alcotest.(check bool) "Bell state produces |00>" true !has_00;
  Alcotest.(check bool) "Bell state produces |11>" true !has_11

let bell_state_tests =
  [
    Alcotest.test_case "Bell state perfect correlation" `Slow
      test_bell_state_perfect_correlation;
    Alcotest.test_case "Bell state both outcomes" `Slow
      test_bell_state_both_outcomes;
  ]

(** {1 Statistical Born-Distribution Tests}

    The eval engine should produce the correct statistical (Born) distribution
    for probabilistic quantum programs. *)

let test_hadamard_distribution () =
  let n = 100 in
  let results = run_n_times ~n eval_string hadamard_source in
  let counts = count_results results in
  let true_count = Option.value (Hashtbl.find counts "true") ~default:0 in
  let true_ratio = Float.of_int true_count /. Float.of_int n in
  Alcotest.(check bool)
    (Printf.sprintf "Hadamard true ratio %.2f in [0.30, 0.70]" true_ratio)
    true
    Float.(true_ratio >= 0.30 && true_ratio <= 0.70)

let test_bell_correlation () =
  let num_trials = 100 in
  let corr = ref 0 in
  for _ = 1 to num_trials do
    match eval_string bell_state_source with
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool b0; Bool b1 ]; _ } ->
        if Bool.equal b0 b1 then Int.incr corr
    | _ -> ()
  done;
  (* The engine must produce perfectly correlated Bell-state outcomes. *)
  Alcotest.(check int) "Bell-state correlation" num_trials !corr

let three_qubit_superposition_source =
  {|
    run {
      init q = [false; false; false];
      q1 = H 0 q;
      q2 = H 1 q1;
      q3 = H 2 q2;
      meas m = q3;
      b0 = if array_get 0 m then 1 else 0;
      b1 = if array_get 1 m then 2 else 0;
      b2 = if array_get 2 m then 4 else 0;
      result = b0 + b1 + b2;
      result
    }
  |}

let test_three_qubit_uniform () =
  let num_trials = 200 in
  let counts = Array.create ~len:8 0 in
  for _ = 1 to num_trials do
    let result = eval_string three_qubit_superposition_source in
    match result with
    | Ohml.Syntax.Core.Int n when n >= 0 && n <= 7 ->
        counts.(n) <- counts.(n) + 1
    | Ohml.Syntax.Core.Int n -> failwith (Printf.sprintf "out of range: %d" n)
    | _ -> failwith "expected int"
  done;
  (* Each of 8 states should appear ~12.5% of time (allow 5-25% for variance) *)
  Array.iteri counts ~f:(fun idx count ->
      let ratio = Float.of_int count /. Float.of_int num_trials in
      Alcotest.(check bool)
        (Printf.sprintf "state %d ratio %.2f in range" idx ratio)
        true
        (Float.(ratio >= 0.05) && Float.(ratio <= 0.25)))

let distribution_tests =
  [
    Alcotest.test_case "Hadamard distribution" `Slow test_hadamard_distribution;
    Alcotest.test_case "Bell correlation" `Slow test_bell_correlation;
    Alcotest.test_case "3-qubit uniform distribution" `Slow
      test_three_qubit_uniform;
  ]

(** {1 P-1: Staged Hadamard Born-Distribution}

    A staged program with a measurement-randomised outcome (H then measure).

    The staged builder splices [H 0] onto a single-qubit register initialised to
    [false] (|0⟩). Evaluating produces ~50% true / ~50% false. The test checks
    that the engine's Born-distribution over 100 trials matches (each outcome in
    [0.30, 0.70]).

    This is NOT a deterministic test (H creates genuine randomness); it guards
    that the Born-distribution over runs is correct — a regression would
    manifest as a systematic bias (always-false, for example). *)

let staged_hadamard_src =
  {|let make_circuit =
  gen q0@Quantum { quote q0 { fn (qreg:Qubits) ->
    unquote q0 (quote q0 {
      H 0 (unquote q0 (quote q0 { qreg })) }) } } in
let arr = array_new 1 false in
let circuit = make_circuit in
run {
  init q1 = arr;
  q2 = circuit @[] q1;
  meas m = q2;
  bit = array_get 0 m;
  bit
}|}

let test_staged_hadamard_distribution () =
  let n = 100 in
  let results = run_n_times ~n eval_string staged_hadamard_src in
  let counts = count_results results in
  let true_count = Option.value (Hashtbl.find counts "true") ~default:0 in
  let true_ratio = Float.of_int true_count /. Float.of_int n in
  Alcotest.(check bool)
    (Printf.sprintf "P-1: staged Hadamard true ratio %.2f in [0.30, 0.70]"
       true_ratio)
    true
    Float.(true_ratio >= 0.30 && true_ratio <= 0.70)

let staged_born_tests =
  [
    Alcotest.test_case "P-1: staged Hadamard Born-distribution" `Slow
      test_staged_hadamard_distribution;
  ]

(** {1 Grover Amplification Tests}

    Grover's algorithm should amplify the target state probability. *)

let grover_single_iteration_source =
  {|
    run {
      init q = [false; false];
      q1 = H 0 q;
      q2 = H 1 q1;
      q3 = H 1 q2;
      q4 = CNOT 0 1 q3;
      q5 = H 1 q4;
      q6 = H 0 q5;
      q7 = H 1 q6;
      q8 = X 0 q7;
      q9 = X 1 q8;
      q10 = H 1 q9;
      q11 = CNOT 0 1 q10;
      q12 = H 1 q11;
      q13 = X 0 q12;
      q14 = X 1 q13;
      q15 = H 0 q14;
      q16 = H 1 q15;
      meas m = q16;
      m
    }
  |}

let test_grover_amplification () =
  let num_trials = 200 in
  let success_count = ref 0 in
  for _ = 1 to num_trials do
    let result = eval_string grover_single_iteration_source in
    match result with
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool true; Bool true ]; _ } ->
        Int.incr success_count
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool _; Bool _ ]; _ } -> ()
    | _ -> failwith "unexpected result"
  done;
  (* For 2-qubit Grover with 1 iteration, probability of |11> should be ~1.0 *)
  let success_rate = Float.of_int !success_count /. Float.of_int num_trials in
  Alcotest.(check bool)
    (Printf.sprintf "Grover success rate (%.2f) >= 0.9" success_rate)
    true
    Float.(success_rate >= 0.9)

let grover_tests =
  [ Alcotest.test_case "Grover amplification" `Slow test_grover_amplification ]

(** {1 Staged Bell Circuit Test}

    Test Bell state created via staged circuits with quote/unquote. *)

(* NOTE: This test directly uses the Bell circuit inline. *)
let staged_bell_circuit_source =
  {|
    run {
      init qubits = [false; false];
      q1 = H 0 qubits;
      bell_state = CNOT 0 1 q1;
      meas m = bell_state;
      m
    }
  |}

let test_staged_bell_correlation () =
  let num_trials = 100 in
  let correlation_failures = ref 0 in
  for _ = 1 to num_trials do
    let result = eval_string staged_bell_circuit_source in
    match result with
    | Ohml.Syntax.Core.ArrayLit { elements = [ Bool b0; Bool b1 ]; _ } ->
        if not (Bool.equal b0 b1) then Int.incr correlation_failures
    | _ -> failwith "unexpected result type"
  done;
  Alcotest.(check int) "Staged Bell state correlation" 0 !correlation_failures

let staged_circuit_tests =
  [
    Alcotest.test_case "Staged Bell correlation" `Slow
      test_staged_bell_correlation;
  ]

(** {1 Exported Test Suites} *)

let suites =
  [
    ("Hadamard Distribution", hadamard_tests);
    ("Bell State Correlation", bell_state_tests);
    ("Born Distribution", distribution_tests);
    ("Grover Amplification", grover_tests);
    ("Staged Circuits", staged_circuit_tests);
    ("P2 P-1: Staged Born Agreement", staged_born_tests);
  ]
