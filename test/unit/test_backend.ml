(** Unit tests for JIT backend dispatch (lib/jit/backend.ml).

    Tests backend type parsing and dispatch logic. *)

open! Base
open Ohml.Jit

(** {1 Backend Parsing Tests} *)

let test_parse_internal () =
  match Backend.parse "internal" with
  | Backend.Internal -> Alcotest.(check pass) "internal" () ()
  | _ -> Alcotest.fail "expected Internal"

let test_parse_openqasm_default () =
  match Backend.parse "openqasm" with
  | Backend.Openqasm `Aer ->
      Alcotest.(check pass) "openqasm defaults to aer" () ()
  | _ -> Alcotest.fail "expected Openqasm `Aer"

let test_parse_openqasm_aer () =
  match Backend.parse "openqasm:aer" with
  | Backend.Openqasm `Aer -> Alcotest.(check pass) "openqasm:aer" () ()
  | _ -> Alcotest.fail "expected Openqasm `Aer"

let test_parse_openqasm_ibmq () =
  match Backend.parse "openqasm:ibmq" with
  | Backend.Openqasm `Ibmq -> Alcotest.(check pass) "openqasm:ibmq" () ()
  | _ -> Alcotest.fail "expected Openqasm `Ibmq"

let test_parse_invalid () =
  match Backend.parse "unknown" with
  | exception Backend.Unknown_backend _ ->
      Alcotest.(check pass) "raises Unknown_backend" () ()
  | _ -> Alcotest.fail "expected Unknown_backend exception"

let test_parse_invalid_executor () =
  match Backend.parse "openqasm:unknown" with
  | exception Backend.Unknown_executor _ ->
      Alcotest.(check pass) "raises Unknown_executor" () ()
  | _ -> Alcotest.fail "expected Unknown_executor exception"

let parsing_tests =
  [
    Alcotest.test_case "parse internal" `Quick test_parse_internal;
    Alcotest.test_case "parse openqasm (default)" `Quick
      test_parse_openqasm_default;
    Alcotest.test_case "parse openqasm:aer" `Quick test_parse_openqasm_aer;
    Alcotest.test_case "parse openqasm:ibmq" `Quick test_parse_openqasm_ibmq;
    Alcotest.test_case "parse invalid backend" `Quick test_parse_invalid;
    Alcotest.test_case "parse invalid executor" `Quick
      test_parse_invalid_executor;
  ]

(** {1 String Conversion Tests} *)

let test_string_of_internal () =
  Alcotest.(check string)
    "internal" "internal"
    (Backend.string_of Backend.Internal)

let test_string_of_openqasm_aer () =
  Alcotest.(check string)
    "openqasm:aer" "openqasm:aer"
    (Backend.string_of (Backend.Openqasm `Aer))

let test_string_of_openqasm_ibmq () =
  Alcotest.(check string)
    "openqasm:ibmq" "openqasm:ibmq"
    (Backend.string_of (Backend.Openqasm `Ibmq))

let string_tests =
  [
    Alcotest.test_case "string of internal" `Quick test_string_of_internal;
    Alcotest.test_case "string of openqasm:aer" `Quick
      test_string_of_openqasm_aer;
    Alcotest.test_case "string of openqasm:ibmq" `Quick
      test_string_of_openqasm_ibmq;
  ]

(** {1 Internal Execution Tests} *)

let test_execute_internal_x_gate () =
  let resolved =
    Quantum_resolved.
      {
        id = "test";
        input = "q";
        body = [ Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateX, 0, "q") ];
        output = "q";
      }
  in
  let result = Backend.execute Backend.Internal resolved ~init:[| false |] in
  Alcotest.(check (array bool)) "X flips |0> to |1>" [| true |] result

let test_execute_internal_h_double () =
  let resolved =
    Quantum_resolved.
      {
        id = "test";
        input = "q";
        body =
          [
            Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateH, 0, "q");
            Quantum_resolved.Gate1 (Ohml.Jit.Qir.GateH, 0, "q");
          ];
        output = "q";
      }
  in
  let result = Backend.execute Backend.Internal resolved ~init:[| false |] in
  Alcotest.(check (array bool)) "HH = I" [| false |] result

let test_execute_internal_cnot () =
  let resolved =
    Quantum_resolved.
      {
        id = "test";
        input = "q";
        body = [ Quantum_resolved.Gate2 (Ohml.Jit.Qir.GateCNOT, 1, 0, "q") ];
        output = "q";
      }
  in
  (* CNOT with control=q1, target=q0: init=[false;true] means q0=0, q1=1
     Since ctrl=q1=1, target q0 flips: 0->1. Result: [true;true] *)
  let result =
    Backend.execute Backend.Internal resolved ~init:[| false; true |]
  in
  Alcotest.(check (array bool)) "CNOT with ctrl=1" [| true; true |] result

let execution_tests =
  [
    Alcotest.test_case "execute internal X gate" `Quick
      test_execute_internal_x_gate;
    Alcotest.test_case "execute internal HH = I" `Quick
      test_execute_internal_h_double;
    Alcotest.test_case "execute internal CNOT" `Quick test_execute_internal_cnot;
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Backend - Parsing", parsing_tests);
    ("Backend - String Conversion", string_tests);
    ("Backend - Execution", execution_tests);
  ]
