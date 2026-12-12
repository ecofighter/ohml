(** Unit tests for OpenQASM Printer (lib/jit/openqasm/printer.ml).

    Tests printing of OpenQASM AST to source code. *)

open! Base
open Ohml.Jit.Openqasm

(** {1 Program Printing Tests} *)

let test_print_minimal_program () =
  let prog =
    Ast.
      {
        version = "3.0";
        includes = [];
        stmts = [ QRegDecl ("q", 1); CRegDecl ("c", 1); Measure ("q", "c") ];
      }
  in
  let output = Printer.print prog in
  Alcotest.(check bool)
    "contains OPENQASM" true
    (String.is_substring output ~substring:"OPENQASM 3.0");
  Alcotest.(check bool)
    "contains qubit decl" true
    (String.is_substring output ~substring:"qubit[1] q")

let test_print_with_gates () =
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
            Gate2 ("cx", "q", Int 0, Int 1);
            Measure ("q", "c");
          ];
      }
  in
  let output = Printer.print prog in
  Alcotest.(check bool)
    "contains include" true
    (String.is_substring output ~substring:"include \"stdgates.inc\"");
  Alcotest.(check bool)
    "contains h gate" true
    (String.is_substring output ~substring:"h q[0]");
  Alcotest.(check bool)
    "contains cx gate" true
    (String.is_substring output ~substring:"cx q[0], q[1]")

let printing_tests =
  [
    Alcotest.test_case "minimal program" `Quick test_print_minimal_program;
    Alcotest.test_case "program with gates" `Quick test_print_with_gates;
  ]

(** Export test suites *)
let suites : unit Alcotest.test list =
  [ ("OpenQASM Printer - Printing", printing_tests) ]
