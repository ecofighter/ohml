(* Unit tests for Syntax.Subst — naive substitution on uniquified terms. *)

open! Base
module Core = Ohml.Syntax.Core
module Subst = Ohml.Syntax.Subst

let var name = Core.Var { name; ty = None }
let int n = Core.Int n

let test_subst_free_var () =
  Alcotest.(check bool)
    "x replaced" true
    (Core.alpha_equal (Subst.subst "x" (int 42) (var "x")) (int 42))

let test_subst_stops_at_shadowing_binder () =
  (* fn x -> x : the binder rebinds x, so the body occurrence is untouched *)
  let lam =
    Core.Abs
      {
        param = Core.PatVar "x";
        param_ty = Ohml.Ty.TInt;
        body = var "x";
        ty = None;
      }
  in
  Alcotest.(check bool)
    "no capture under binder" true
    (Core.alpha_equal (Subst.subst "x" (int 1) lam) lam)

let test_subst_under_non_shadowing_binder () =
  let lam =
    Core.Abs
      {
        param = Core.PatVar "y";
        param_ty = Ohml.Ty.TInt;
        body = var "x";
        ty = None;
      }
  in
  let expected =
    Core.Abs
      {
        param = Core.PatVar "y";
        param_ty = Ohml.Ty.TInt;
        body = int 7;
        ty = None;
      }
  in
  Alcotest.(check bool)
    "substitutes under distinct binder" true
    (Core.alpha_equal (Subst.subst "x" (int 7) lam) expected)

let test_pattern_binds_tuple () =
  Alcotest.(check bool)
    "tuple pattern binds nested var" true
    (Subst.pattern_binds "b"
       (Core.PatTuple [ Core.PatVar "a"; Core.PatVar "b" ]));
  Alcotest.(check bool)
    "wildcard binds nothing" false
    (Subst.pattern_binds "a" Core.PatWildcard)

let test_subst_pattern_tuple () =
  (* (a, b) := (1, 2) in a + b  ~>  1 + 2 *)
  let body =
    Core.BinOp { op = Core.Add; left = var "a"; right = var "b"; ty = None }
  in
  let arg = Core.Tuple { elements = [ int 1; int 2 ]; ty = None } in
  let expected =
    Core.BinOp { op = Core.Add; left = int 1; right = int 2; ty = None }
  in
  Alcotest.(check bool)
    "componentwise projection" true
    (Core.alpha_equal
       (Subst.subst_pattern
          (Core.PatTuple [ Core.PatVar "a"; Core.PatVar "b" ])
          arg body)
       expected)

let suites : unit Alcotest.test list =
  [
    ( "subst",
      [
        Alcotest.test_case "free var" `Quick test_subst_free_var;
        Alcotest.test_case "stops at shadowing binder" `Quick
          test_subst_stops_at_shadowing_binder;
        Alcotest.test_case "under non-shadowing binder" `Quick
          test_subst_under_non_shadowing_binder;
        Alcotest.test_case "pattern_binds tuple" `Quick test_pattern_binds_tuple;
        Alcotest.test_case "subst_pattern tuple" `Quick test_subst_pattern_tuple;
      ] );
  ]
