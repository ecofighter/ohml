(** Unit tests for OpenQASM Compiler (lib/jit/openqasm/compiler.ml).

    Tests compilation from resolved fragments to OpenQASM AST. *)

open! Base
open Ohml.Jit
open Ohml.Jit.Openqasm

(** {1 Helper Functions} *)

let make_resolved ?(id = "test") ?(input = "q") ?(output = "q") body =
  Quantum_resolved.{ id; input; body; output }

(** {1 Gate Compilation Tests} *)

let test_compile_x_gate () =
  let resolved = make_resolved [ Quantum_resolved.Gate1 (Qir.GateX, 0, "q") ] in
  let prog = Compiler.compile resolved ~num_qubits:1 in
  Alcotest.(check string) "version" "3.0" prog.Ast.version;
  (* Should have: qubit decl, bit decl, x gate, measure *)
  Alcotest.(check int) "stmt count" 4 (List.length prog.Ast.stmts)

let test_compile_h_gate () =
  let resolved = make_resolved [ Quantum_resolved.Gate1 (Qir.GateH, 0, "q") ] in
  let prog = Compiler.compile resolved ~num_qubits:1 in
  let gate_stmts =
    List.filter prog.Ast.stmts ~f:(function Ast.Gate1 _ -> true | _ -> false)
  in
  Alcotest.(check int) "one gate" 1 (List.length gate_stmts);
  match List.hd_exn gate_stmts with
  | Ast.Gate1 (name, _, _) -> Alcotest.(check string) "gate name" "h" name
  | _ -> Alcotest.fail "expected Gate1"

let test_compile_cnot () =
  let resolved =
    make_resolved [ Quantum_resolved.Gate2 (Qir.GateCNOT, 0, 1, "q") ]
  in
  let prog = Compiler.compile resolved ~num_qubits:2 in
  let gate_stmts =
    List.filter prog.Ast.stmts ~f:(function Ast.Gate2 _ -> true | _ -> false)
  in
  Alcotest.(check int) "one gate" 1 (List.length gate_stmts);
  match List.hd_exn gate_stmts with
  | Ast.Gate2 (name, _, _, _) -> Alcotest.(check string) "gate name" "cx" name
  | _ -> Alcotest.fail "expected Gate2"

let test_compile_toffoli () =
  let resolved =
    make_resolved [ Quantum_resolved.Gate3 (Qir.GateToffoli, 0, 1, 2, "q") ]
  in
  let prog = Compiler.compile resolved ~num_qubits:3 in
  let gate_stmts =
    List.filter prog.Ast.stmts ~f:(function Ast.Gate3 _ -> true | _ -> false)
  in
  Alcotest.(check int) "one gate" 1 (List.length gate_stmts);
  match List.hd_exn gate_stmts with
  | Ast.Gate3 (name, _, _, _, _) ->
      Alcotest.(check string) "gate name" "ccx" name
  | _ -> Alcotest.fail "expected Gate3"

let gate_tests =
  [
    Alcotest.test_case "X gate" `Quick test_compile_x_gate;
    Alcotest.test_case "H gate" `Quick test_compile_h_gate;
    Alcotest.test_case "CNOT" `Quick test_compile_cnot;
    Alcotest.test_case "Toffoli" `Quick test_compile_toffoli;
  ]

(** {1 Multiple Gates Tests} *)

let test_compile_bell_state () =
  let resolved =
    make_resolved
      [
        Quantum_resolved.Gate1 (Qir.GateH, 0, "q");
        Quantum_resolved.Gate2 (Qir.GateCNOT, 0, 1, "q");
      ]
  in
  let prog = Compiler.compile resolved ~num_qubits:2 in
  let gate_stmts =
    List.filter prog.Ast.stmts ~f:(function
      | Ast.Gate1 _ | Ast.Gate2 _ -> true
      | _ -> false)
  in
  Alcotest.(check int) "two gates" 2 (List.length gate_stmts)

let test_compile_empty () =
  let resolved = make_resolved [] in
  let prog = Compiler.compile resolved ~num_qubits:1 in
  (* Should have: qubit decl, bit decl, measure *)
  Alcotest.(check int) "stmt count" 3 (List.length prog.Ast.stmts)

let multiple_tests =
  [
    Alcotest.test_case "Bell state circuit" `Quick test_compile_bell_state;
    Alcotest.test_case "empty fragment" `Quick test_compile_empty;
  ]

(** Export test suites *)
let suites : unit Alcotest.test list =
  [
    ("OpenQASM Compiler - Gates", gate_tests);
    ("OpenQASM Compiler - Multiple Gates", multiple_tests);
  ]
