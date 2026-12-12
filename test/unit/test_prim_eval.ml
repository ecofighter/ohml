open! Base
open Ohml.Syntax.Prim_eval

let tc name f = Alcotest.test_case name `Quick f

let raises_div_zero f =
  try
    f () |> ignore;
    Alcotest.fail "expected Division_by_zero"
  with Ohml.Errors.Runtime_error Ohml.Errors.Division_by_zero -> ()

let suites =
  [
    ( "Prim_eval",
      [
        tc "add" (fun () ->
            match apply_binop Ohml.Syntax.Core.Add (PInt 2) (PInt 3) with
            | PInt 5 -> ()
            | _ -> Alcotest.fail "add");
        tc "div_zero" (fun () ->
            raises_div_zero (fun () ->
                apply_binop Ohml.Syntax.Core.Div (PInt 1) (PInt 0)));
        tc "mod_zero" (fun () ->
            raises_div_zero (fun () ->
                apply_binop Ohml.Syntax.Core.Mod (PInt 1) (PInt 0)));
        tc "lt" (fun () ->
            match apply_binop Ohml.Syntax.Core.Lt (PInt 1) (PInt 2) with
            | PBool true -> ()
            | _ -> Alcotest.fail "lt");
        tc "and" (fun () ->
            match
              apply_binop Ohml.Syntax.Core.And (PBool true) (PBool false)
            with
            | PBool false -> ()
            | _ -> Alcotest.fail "and");
        tc "eq_bool" (fun () ->
            match apply_binop Ohml.Syntax.Core.Eq (PBool true) (PBool true) with
            | PBool true -> ()
            | _ -> Alcotest.fail "eq_bool");
        tc "not" (fun () ->
            match apply_unop Ohml.Syntax.Core.Not (PBool true) with
            | PBool false -> ()
            | _ -> Alcotest.fail "not");
        tc "neg" (fun () ->
            match apply_unop Ohml.Syntax.Core.Neg (PInt 5) with
            | PInt -5 -> ()
            | _ -> Alcotest.fail "neg");
      ] );
  ]
