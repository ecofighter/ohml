(** Unit tests for the quantum_resolved flat gate sequence
    (lib/jit/quantum_resolved.ml).

    Tests the resolved fragment type which represents a flat gate sequence with
    all control flow removed - flat gate sequences with concrete indices. *)

open! Base
open Ohml.Jit

(** {1 Helper Functions} *)

let make_resolved ?(id = "test") ?(input = "q") ?(output = "q") body =
  Quantum_resolved.{ id; input; body; output }

(** {1 Construction Tests} *)

let test_create_empty_fragment () =
  let frag = make_resolved [] in
  Alcotest.(check string) "id" "test" frag.id;
  Alcotest.(check string) "input" "q" frag.input;
  Alcotest.(check int) "body length" 0 (List.length frag.body);
  Alcotest.(check string) "output" "q" frag.output

let test_create_fragment_with_gates () =
  let body =
    [
      Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateH, 0, "q");
      Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateX, 1, "q");
    ]
  in
  let frag = make_resolved body in
  Alcotest.(check int) "body length" 2 (List.length frag.body)

let test_gate2 () =
  let stmt = Quantum_resolved.Gate2 (Ohml.Jit.Qir.GateCNOT, 0, 1, "q") in
  let frag = make_resolved [ stmt ] in
  Alcotest.(check int) "body length" 1 (List.length frag.body)

let test_gate3 () =
  let stmt = Quantum_resolved.Gate3 (Ohml.Jit.Qir.GateToffoli, 0, 1, 2, "q") in
  let frag = make_resolved [ stmt ] in
  Alcotest.(check int) "body length" 1 (List.length frag.body)

let construction_tests =
  [
    Alcotest.test_case "create empty fragment" `Quick test_create_empty_fragment;
    Alcotest.test_case "create fragment with gates" `Quick
      test_create_fragment_with_gates;
    Alcotest.test_case "gate2" `Quick test_gate2;
    Alcotest.test_case "gate3" `Quick test_gate3;
  ]

(** {1 String Conversion Tests} *)

let test_string_of_stmt_gate1 () =
  let stmt = Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateH, 0, "q") in
  Alcotest.(check string)
    "H gate" "H q[0]"
    (Quantum_resolved.string_of_stmt stmt)

let test_string_of_stmt_gate2 () =
  let stmt = Quantum_resolved.Gate2 (Ohml.Jit.Qir.GateCNOT, 0, 1, "q") in
  Alcotest.(check string)
    "CNOT gate" "CNOT q[0, 1]"
    (Quantum_resolved.string_of_stmt stmt)

let test_string_of_stmt_gate3 () =
  let stmt = Quantum_resolved.Gate3 (Ohml.Jit.Qir.GateToffoli, 0, 1, 2, "q") in
  Alcotest.(check string)
    "Toffoli gate" "Toffoli q[0, 1, 2]"
    (Quantum_resolved.string_of_stmt stmt)

let test_string_of_empty () =
  let frag = make_resolved [] in
  let s = Quantum_resolved.string_of frag in
  Alcotest.(check bool)
    "contains id" true
    (String.is_substring s ~substring:"test")

let test_string_of_with_gates () =
  let frag =
    make_resolved [ Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateH, 0, "q") ]
  in
  let s = Quantum_resolved.string_of frag in
  Alcotest.(check bool) "contains H" true (String.is_substring s ~substring:"H")

let string_tests =
  [
    Alcotest.test_case "string of gate1" `Quick test_string_of_stmt_gate1;
    Alcotest.test_case "string of gate2" `Quick test_string_of_stmt_gate2;
    Alcotest.test_case "string of gate3" `Quick test_string_of_stmt_gate3;
    Alcotest.test_case "string of empty" `Quick test_string_of_empty;
    Alcotest.test_case "string of with gates" `Quick test_string_of_with_gates;
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Quantum_resolved - Construction", construction_tests);
    ("Quantum_resolved - String Conversion", string_tests);
  ]
