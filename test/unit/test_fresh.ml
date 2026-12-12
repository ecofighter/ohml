(** Unit tests for fresh name generation (lib/fresh.ml).

    Tests the fresh name generator:
    - Basic name generation
    - Counter increment behavior
    - Reset functionality *)

open! Base
open Ohml

(** {1 Basic Generation Tests} *)

let test_fresh_basic () =
  Fresh.reset ();
  let name = Fresh.fresh "x" in
  Alcotest.(check string) "fresh generates x_0" "x_0" name

let test_fresh_increments () =
  Fresh.reset ();
  let name1 = Fresh.fresh "y" in
  let name2 = Fresh.fresh "y" in
  let name3 = Fresh.fresh "y" in
  Alcotest.(check string) "first fresh" "y_0" name1;
  Alcotest.(check string) "second fresh" "y_1" name2;
  Alcotest.(check string) "third fresh" "y_2" name3

let test_fresh_different_bases () =
  Fresh.reset ();
  let alpha = Fresh.fresh "alpha" in
  let beta = Fresh.fresh "beta" in
  let gamma = Fresh.fresh "gamma" in
  Alcotest.(check string) "alpha" "alpha_0" alpha;
  Alcotest.(check string) "beta" "beta_1" beta;
  Alcotest.(check string) "gamma" "gamma_2" gamma

let basic_tests =
  [
    Alcotest.test_case "basic generation" `Quick test_fresh_basic;
    Alcotest.test_case "increments" `Quick test_fresh_increments;
    Alcotest.test_case "different bases" `Quick test_fresh_different_bases;
  ]

(** {1 Reset Tests} *)

let test_reset () =
  Fresh.reset ();
  let _ = Fresh.fresh "a" in
  let _ = Fresh.fresh "b" in
  let _ = Fresh.fresh "c" in
  Fresh.reset ();
  let after_reset = Fresh.fresh "x" in
  Alcotest.(check string) "reset resets counter" "x_0" after_reset

let test_reset_multiple () =
  Fresh.reset ();
  let _ = Fresh.fresh "test" in
  Fresh.reset ();
  let _ = Fresh.fresh "test" in
  Fresh.reset ();
  let final = Fresh.fresh "test" in
  Alcotest.(check string) "multiple resets" "test_0" final

let reset_tests =
  [
    Alcotest.test_case "reset" `Quick test_reset;
    Alcotest.test_case "multiple resets" `Quick test_reset_multiple;
  ]

(** {1 Edge Case Tests} *)

let test_empty_base () =
  Fresh.reset ();
  let name = Fresh.fresh "" in
  Alcotest.(check string) "empty base" "_0" name

let test_special_chars () =
  Fresh.reset ();
  let name = Fresh.fresh "x'" in
  Alcotest.(check string) "special chars in base" "x'_0" name

let edge_case_tests =
  [
    Alcotest.test_case "empty base" `Quick test_empty_base;
    Alcotest.test_case "special chars" `Quick test_special_chars;
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Fresh - Basic", basic_tests);
    ("Fresh - Reset", reset_tests);
    ("Fresh - Edge Cases", edge_case_tests);
  ]
