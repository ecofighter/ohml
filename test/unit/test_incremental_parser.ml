(** Unit tests for incremental parser (lib/incremental_parser.ml).

    Tests the REPL's multi-line input handling:
    - Complete expressions that parse successfully
    - Incomplete expressions that need more input
    - Syntax errors that should be reported immediately *)

open! Base
open Ohml

let parse = Incremental_parser.parse_incremental
let is_complete = function Incremental_parser.Complete _ -> true | _ -> false

let is_incomplete = function
  | Incremental_parser.Incomplete -> true
  | _ -> false

let is_error = function Incremental_parser.Error _ -> true | _ -> false

(** {1 Complete Expression Tests} *)

let test_complete_int () =
  Alcotest.(check bool) "integer literal" true (is_complete (parse "42"))

let test_complete_bool_true () =
  Alcotest.(check bool) "bool true" true (is_complete (parse "true"))

let test_complete_bool_false () =
  Alcotest.(check bool) "bool false" true (is_complete (parse "false"))

let test_complete_let () =
  Alcotest.(check bool)
    "let expression" true
    (is_complete (parse "let x = 1 in x"))

let test_complete_lambda () =
  Alcotest.(check bool) "lambda" true (is_complete (parse "fn (x : Int) -> x"))

let test_complete_application () =
  Alcotest.(check bool)
    "application" true
    (is_complete (parse "(fn (x : Int) -> x) 42"))

let test_complete_if () =
  Alcotest.(check bool)
    "if expression" true
    (is_complete (parse "if true then 1 else 2"))

let test_complete_binop () =
  Alcotest.(check bool) "binary op" true (is_complete (parse "1 + 2 * 3"))

let test_complete_tuple () =
  Alcotest.(check bool) "tuple" true (is_complete (parse "(1, 2, 3)"))

let complete_tests =
  [
    Alcotest.test_case "int" `Quick test_complete_int;
    Alcotest.test_case "bool true" `Quick test_complete_bool_true;
    Alcotest.test_case "bool false" `Quick test_complete_bool_false;
    Alcotest.test_case "let" `Quick test_complete_let;
    Alcotest.test_case "lambda" `Quick test_complete_lambda;
    Alcotest.test_case "application" `Quick test_complete_application;
    Alcotest.test_case "if" `Quick test_complete_if;
    Alcotest.test_case "binop" `Quick test_complete_binop;
    Alcotest.test_case "tuple" `Quick test_complete_tuple;
  ]

(** {1 Incomplete Expression Tests} *)

let test_incomplete_let_in () =
  Alcotest.(check bool)
    "let without body" true
    (is_incomplete (parse "let x = 1 in"))

let test_incomplete_fun_arrow () =
  Alcotest.(check bool)
    "fn without body" true
    (is_incomplete (parse "fn (x : Int) ->"))

let test_incomplete_if_else () =
  Alcotest.(check bool)
    "if without else branch" true
    (is_incomplete (parse "if true then 1 else"))

let test_incomplete_comment () =
  Alcotest.(check bool)
    "unterminated comment" true
    (is_incomplete (parse "(* comment"))

let test_incomplete_paren () =
  Alcotest.(check bool) "unclosed paren" true (is_incomplete (parse "(1 + 2"))

let test_incomplete_binary_op () =
  Alcotest.(check bool)
    "binary op without rhs" true
    (is_incomplete (parse "1 +"))

let test_incomplete_tuple () =
  Alcotest.(check bool) "incomplete tuple" true (is_incomplete (parse "(1, 2,"))

let incomplete_tests =
  [
    Alcotest.test_case "let in" `Quick test_incomplete_let_in;
    Alcotest.test_case "fun arrow" `Quick test_incomplete_fun_arrow;
    Alcotest.test_case "if else" `Quick test_incomplete_if_else;
    Alcotest.test_case "comment" `Quick test_incomplete_comment;
    Alcotest.test_case "paren" `Quick test_incomplete_paren;
    Alcotest.test_case "binary op" `Quick test_incomplete_binary_op;
    Alcotest.test_case "tuple" `Quick test_incomplete_tuple;
  ]

(** {1 Error Tests} *)

let test_error_double_keyword () =
  Alcotest.(check bool) "double keyword" true (is_error (parse "let let"))

let test_error_double_op () =
  Alcotest.(check bool) "double operator" true (is_error (parse "1 + * 2"))

let test_error_misplaced_in () =
  Alcotest.(check bool) "misplaced in" true (is_error (parse "in x"))

let test_error_misplaced_then () =
  Alcotest.(check bool) "misplaced then" true (is_error (parse "then 1"))

let test_error_misplaced_else () =
  Alcotest.(check bool) "misplaced else" true (is_error (parse "else 1"))

let error_tests =
  [
    Alcotest.test_case "double keyword" `Quick test_error_double_keyword;
    Alcotest.test_case "double operator" `Quick test_error_double_op;
    Alcotest.test_case "misplaced in" `Quick test_error_misplaced_in;
    Alcotest.test_case "misplaced then" `Quick test_error_misplaced_then;
    Alcotest.test_case "misplaced else" `Quick test_error_misplaced_else;
  ]

(** {1 Test Suite} *)

let suites =
  [
    ("Incremental_parser.complete", complete_tests);
    ("Incremental_parser.incomplete", incomplete_tests);
    ("Incremental_parser.error", error_tests);
  ]
