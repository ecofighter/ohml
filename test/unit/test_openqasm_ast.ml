(** Unit tests for OpenQASM AST (lib/jit/openqasm/ast.ml). *)

open! Base
open Ohml.Jit.Openqasm

(** {1 Construction Tests} *)

let test_create_program () =
  let prog =
    Ast.
      {
        version = "3.0";
        includes = [ "stdgates.inc" ];
        stmts =
          [
            QRegDecl ("q", 2);
            CRegDecl ("c", 2);
            Gate1 ("h", "q", Int 0);
            Measure ("q", "c");
          ];
      }
  in
  Alcotest.(check string) "version" "3.0" prog.version;
  Alcotest.(check int) "stmts count" 4 (List.length prog.stmts)

let test_gate_stmts () =
  let _g1 = Ast.Gate1 ("h", "q", Ast.Int 0) in
  let _g2 = Ast.Gate2 ("cx", "q", Ast.Int 0, Ast.Int 1) in
  let _g3 = Ast.Gate3 ("ccx", "q", Ast.Int 0, Ast.Int 1, Ast.Int 2) in
  Alcotest.(check pass) "gate1 created" () ();
  Alcotest.(check pass) "gate2 created" () ();
  Alcotest.(check pass) "gate3 created" () ()

let construction_tests =
  [
    Alcotest.test_case "create program" `Quick test_create_program;
    Alcotest.test_case "gate statements" `Quick test_gate_stmts;
  ]

(** Export test suites *)
let suites : unit Alcotest.test list =
  [ ("OpenQASM AST - Construction", construction_tests) ]
