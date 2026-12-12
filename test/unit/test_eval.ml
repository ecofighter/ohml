(** Unit tests for big-step evaluator (lib/semantics/eval.ml).

    Tests the environment-based big-step evaluator:
    - Literal evaluation
    - Arithmetic and logical operations
    - Let bindings and recursion
    - Lambda and application
    - Conditionals
    - Arrays
    - Modal operations
    - World transitions *)

open! Base
open Ohml
open Test_lib.Testables

let eval expr = Semantics.Eval.eval Semantics.Eval.empty_env expr

(** {1 Literal Tests} *)

let test_int () =
  let result = eval (Syntax.Core.Int 42) in
  Alcotest.(check bigstep_value) "int literal" (Semantics.Eval.VInt 42) result

let test_bool_true () =
  let result = eval (Syntax.Core.Bool true) in
  Alcotest.(check bigstep_value) "bool true" (Semantics.Eval.VBool true) result

let test_bool_false () =
  let result = eval (Syntax.Core.Bool false) in
  Alcotest.(check bigstep_value)
    "bool false" (Semantics.Eval.VBool false) result

let literal_tests =
  [
    Alcotest.test_case "int" `Quick test_int;
    Alcotest.test_case "bool true" `Quick test_bool_true;
    Alcotest.test_case "bool false" `Quick test_bool_false;
  ]

(** {1 Arithmetic Tests} *)

let test_add () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Add;
        left = Syntax.Core.Int 1;
        right = Syntax.Core.Int 2;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "1 + 2" (Semantics.Eval.VInt 3) result

let test_mul () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Mul;
        left = Syntax.Core.Int 3;
        right = Syntax.Core.Int 4;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "3 * 4" (Semantics.Eval.VInt 12) result

let test_sub () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Sub;
        left = Syntax.Core.Int 10;
        right = Syntax.Core.Int 3;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "10 - 3" (Semantics.Eval.VInt 7) result

let test_div () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Div;
        left = Syntax.Core.Int 20;
        right = Syntax.Core.Int 4;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "20 / 4" (Semantics.Eval.VInt 5) result

let arithmetic_tests =
  [
    Alcotest.test_case "add" `Quick test_add;
    Alcotest.test_case "mul" `Quick test_mul;
    Alcotest.test_case "sub" `Quick test_sub;
    Alcotest.test_case "div" `Quick test_div;
  ]

(** {1 Comparison Tests} *)

let test_eq_true () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Eq;
        left = Syntax.Core.Int 5;
        right = Syntax.Core.Int 5;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "5 = 5" (Semantics.Eval.VBool true) result

let test_lt () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Lt;
        left = Syntax.Core.Int 3;
        right = Syntax.Core.Int 5;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "3 < 5" (Semantics.Eval.VBool true) result

let test_le () =
  let expr =
    Syntax.Core.BinOp
      {
        op = Syntax.Core.Le;
        left = Syntax.Core.Int 5;
        right = Syntax.Core.Int 5;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "5 <= 5" (Semantics.Eval.VBool true) result

let comparison_tests =
  [
    Alcotest.test_case "eq true" `Quick test_eq_true;
    Alcotest.test_case "lt" `Quick test_lt;
    Alcotest.test_case "le" `Quick test_le;
  ]

(** {1 Let Binding Tests} *)

let test_let () =
  let expr =
    Syntax.Core.Let
      {
        pat = Syntax.Core.PatVar "x";
        var_ty = None;
        value = Syntax.Core.Int 5;
        body =
          Syntax.Core.BinOp
            {
              op = Syntax.Core.Mul;
              left = Syntax.Core.Var { name = "x"; ty = None };
              right = Syntax.Core.Int 2;
              ty = None;
            };
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value)
    "let x = 5 in x * 2" (Semantics.Eval.VInt 10) result

let test_nested_let () =
  let expr =
    Syntax.Core.Let
      {
        pat = Syntax.Core.PatVar "x";
        var_ty = None;
        value = Syntax.Core.Int 1;
        body =
          Syntax.Core.Let
            {
              pat = Syntax.Core.PatVar "y";
              var_ty = None;
              value = Syntax.Core.Int 2;
              body =
                Syntax.Core.BinOp
                  {
                    op = Syntax.Core.Add;
                    left = Syntax.Core.Var { name = "x"; ty = None };
                    right = Syntax.Core.Var { name = "y"; ty = None };
                    ty = None;
                  };
              ty = None;
            };
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value)
    "let x=1 in let y=2 in x+y" (Semantics.Eval.VInt 3) result

let let_binding_tests =
  [
    Alcotest.test_case "simple let" `Quick test_let;
    Alcotest.test_case "nested let" `Quick test_nested_let;
  ]

(** {1 Lambda Tests} *)

let test_identity () =
  let expr =
    Syntax.Core.App
      {
        func =
          Syntax.Core.Abs
            {
              param = Syntax.Core.PatVar "x";
              param_ty = Ty.TInt;
              body = Syntax.Core.Var { name = "x"; ty = None };
              ty = None;
            };
        arg = Syntax.Core.Int 42;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value)
    "(fn x -> x) 42" (Semantics.Eval.VInt 42) result

let test_add_one () =
  let expr =
    Syntax.Core.App
      {
        func =
          Syntax.Core.Abs
            {
              param = Syntax.Core.PatVar "x";
              param_ty = Ty.TInt;
              body =
                Syntax.Core.BinOp
                  {
                    op = Syntax.Core.Add;
                    left = Syntax.Core.Var { name = "x"; ty = None };
                    right = Syntax.Core.Int 1;
                    ty = None;
                  };
              ty = None;
            };
        arg = Syntax.Core.Int 41;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value)
    "(fn x -> x + 1) 41" (Semantics.Eval.VInt 42) result

let lambda_tests =
  [
    Alcotest.test_case "identity" `Quick test_identity;
    Alcotest.test_case "add one" `Quick test_add_one;
  ]

(** {1 Conditional Tests} *)

let test_if_true () =
  let expr =
    Syntax.Core.If
      {
        cond = Syntax.Core.Bool true;
        then_branch = Syntax.Core.Int 1;
        else_branch = Syntax.Core.Int 2;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value)
    "if true then 1 else 2" (Semantics.Eval.VInt 1) result

let test_if_false () =
  let expr =
    Syntax.Core.If
      {
        cond = Syntax.Core.Bool false;
        then_branch = Syntax.Core.Int 1;
        else_branch = Syntax.Core.Int 2;
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value)
    "if false then 1 else 2" (Semantics.Eval.VInt 2) result

let conditional_tests =
  [
    Alcotest.test_case "if true" `Quick test_if_true;
    Alcotest.test_case "if false" `Quick test_if_false;
  ]

(** {1 Recursion Tests} *)

let test_factorial () =
  let expr =
    Syntax.Core.LetRec
      {
        var = "fact";
        var_ty = Some (Ty.TFun (Ty.TInt, Ty.TInt));
        value =
          Syntax.Core.Abs
            {
              param = Syntax.Core.PatVar "n";
              param_ty = Ty.TInt;
              body =
                Syntax.Core.If
                  {
                    cond =
                      Syntax.Core.BinOp
                        {
                          op = Syntax.Core.Le;
                          left = Syntax.Core.Var { name = "n"; ty = None };
                          right = Syntax.Core.Int 1;
                          ty = None;
                        };
                    then_branch = Syntax.Core.Int 1;
                    else_branch =
                      Syntax.Core.BinOp
                        {
                          op = Syntax.Core.Mul;
                          left = Syntax.Core.Var { name = "n"; ty = None };
                          right =
                            Syntax.Core.App
                              {
                                func =
                                  Syntax.Core.Var { name = "fact"; ty = None };
                                arg =
                                  Syntax.Core.BinOp
                                    {
                                      op = Syntax.Core.Sub;
                                      left =
                                        Syntax.Core.Var
                                          { name = "n"; ty = None };
                                      right = Syntax.Core.Int 1;
                                      ty = None;
                                    };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            };
        body =
          Syntax.Core.App
            {
              func = Syntax.Core.Var { name = "fact"; ty = None };
              arg = Syntax.Core.Int 5;
              ty = None;
            };
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "fact 5" (Semantics.Eval.VInt 120) result

let recursion_tests = [ Alcotest.test_case "factorial" `Quick test_factorial ]

(** {1 Array Tests} *)

let test_array_literal () =
  let expr =
    Syntax.Core.ArrayLit
      {
        elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2; Syntax.Core.Int 3 ];
        ty = None;
      }
  in
  let result = eval expr in
  match result with
  | Semantics.Eval.VArray arr when Array.length arr = 3 ->
      Alcotest.(check pass) "array literal has 3 elements" () ()
  | _ -> Alcotest.fail "Expected VArray with 3 elements"

let test_array_get () =
  let expr =
    Syntax.Core.Let
      {
        pat = Syntax.Core.PatVar "arr";
        var_ty = None;
        value =
          Syntax.Core.ArrayLit
            {
              elements =
                [ Syntax.Core.Int 10; Syntax.Core.Int 20; Syntax.Core.Int 30 ];
              ty = None;
            };
        body =
          Syntax.Core.ArrayGet
            {
              arr = Syntax.Core.Var { name = "arr"; ty = None };
              idx = Syntax.Core.Int 1;
              ty = None;
            };
        ty = None;
      }
  in
  let result = eval expr in
  Alcotest.(check bigstep_value) "arr[1]" (Semantics.Eval.VInt 20) result

let array_tests =
  [
    Alcotest.test_case "array literal" `Quick test_array_literal;
    Alcotest.test_case "array get" `Quick test_array_get;
  ]

(** {1 Value to Term Conversion Tests} *)

let test_value_to_term_int () =
  let value = Semantics.Eval.VInt 42 in
  let result = Semantics.Eval.value_to_term value in
  Alcotest.(check term) "VInt 42 -> Int 42" (Syntax.Core.Int 42) result

let test_value_to_term_bool () =
  let value = Semantics.Eval.VBool true in
  let result = Semantics.Eval.value_to_term value in
  Alcotest.(check term) "VBool true -> Bool true" (Syntax.Core.Bool true) result

let test_value_to_term_array () =
  let value =
    Semantics.Eval.VArray
      [| Semantics.Eval.VInt 1; Semantics.Eval.VInt 2; Semantics.Eval.VInt 3 |]
  in
  let result = Semantics.Eval.value_to_term value in
  let expected =
    Syntax.Core.ArrayLit
      {
        elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2; Syntax.Core.Int 3 ];
        ty = None;
      }
  in
  Alcotest.(check term) "VArray -> ArrayLit" expected result

let value_to_term_tests =
  [
    Alcotest.test_case "int" `Quick test_value_to_term_int;
    Alcotest.test_case "bool" `Quick test_value_to_term_bool;
    Alcotest.test_case "array" `Quick test_value_to_term_array;
  ]

(** {1 Tuple Tests} *)

let tuple_eval_tests =
  [
    Alcotest.test_case "unit value" `Quick (fun () ->
        let result = Test_lib.Helpers.eval_string "()" in
        Alcotest.(check term)
          "()"
          (Syntax.Core.Tuple { elements = []; ty = None })
          result);
    Alcotest.test_case "binary tuple" `Quick (fun () ->
        let result = Test_lib.Helpers.eval_string "(1, 2)" in
        Alcotest.(check term)
          "(1, 2)"
          (Syntax.Core.Tuple
             { elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2 ]; ty = None })
          result);
    Alcotest.test_case "tuple projection" `Quick (fun () ->
        let result = Test_lib.Helpers.eval_string "(1, 2).0" in
        Alcotest.(check term) "1" (Syntax.Core.Int 1) result);
    Alcotest.test_case "multi-arg function" `Quick (fun () ->
        let result =
          Test_lib.Helpers.eval_string
            "(fn ((x, y) : Int * Int) -> x + y) (1, 2)"
        in
        Alcotest.(check term) "3" (Syntax.Core.Int 3) result);
    Alcotest.test_case "let pattern" `Quick (fun () ->
        let result =
          Test_lib.Helpers.eval_string "let (a, b) = (1, 2) in a + b"
        in
        Alcotest.(check term) "3" (Syntax.Core.Int 3) result);
    Alcotest.test_case "nested tuple" `Quick (fun () ->
        let result = Test_lib.Helpers.eval_string "((1, 2), 3).0.1" in
        Alcotest.(check term) "2" (Syntax.Core.Int 2) result);
    Alcotest.test_case "wildcard pattern" `Quick (fun () ->
        let result = Test_lib.Helpers.eval_string "(fn (_ : Int) -> 42) 999" in
        Alcotest.(check term) "42" (Syntax.Core.Int 42) result);
    Alcotest.test_case "array split returns tuple" `Quick (fun () ->
        let result =
          Test_lib.Helpers.eval_string
            "let p = array_split 2 [1; 2; 3; 4] in p.0"
        in
        Alcotest.(check term)
          "[1; 2]"
          (Syntax.Core.ArrayLit
             { elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2 ]; ty = None })
          result);
  ]

(** {1 Alpha-Equivalence Tests} *)

let test_alpha_equal_value_basic () =
  let open Semantics.Eval in
  Alcotest.(check bool) "VInt eq" true (alpha_equal_value (VInt 42) (VInt 42));
  Alcotest.(check bool) "VInt neq" false (alpha_equal_value (VInt 42) (VInt 43));
  Alcotest.(check bool)
    "VBool eq" true
    (alpha_equal_value (VBool true) (VBool true));
  Alcotest.(check bool)
    "diff type" false
    (alpha_equal_value (VInt 1) (VBool true))

let lam x body =
  Semantics.Eval.Lam { param = Syntax.Core.PatVar x; param_ty = Ty.TInt; body }

let test_alpha_equal_value_closure () =
  let open Semantics.Eval in
  (* Functions are λ-terms; λx.x = λy.y *)
  let v1 = VFun (lam "x" (Var "x")) in
  let v2 = VFun (lam "y" (Var "y")) in
  Alcotest.(check bool) "closure alpha-equiv" true (alpha_equal_value v1 v2)

let test_alpha_equal_value_closure_mismatch () =
  let open Semantics.Eval in
  (* Different free variable names are not equal: λx.z ≠ λy.w *)
  let v1 = VFun (lam "x" (Var "z")) in
  let v2 = VFun (lam "y" (Var "w")) in
  Alcotest.(check bool)
    "closure free var mismatch" false (alpha_equal_value v1 v2)

let test_alpha_equal_value_tuple () =
  let open Semantics.Eval in
  Alcotest.(check bool)
    "VTuple eq" true
    (alpha_equal_value
       (VTuple [ VInt 1; VBool true ])
       (VTuple [ VInt 1; VBool true ]));
  Alcotest.(check bool)
    "VTuple neq" false
    (alpha_equal_value (VTuple [ VInt 1 ]) (VTuple [ VInt 1; VInt 2 ]))

let test_alpha_equal_value_array () =
  let open Semantics.Eval in
  let v1 = VArray [| VInt 1; VInt 2 |] in
  let v2 = VArray [| VInt 1; VInt 2 |] in
  let v3 = VArray [| VInt 1; VInt 3 |] in
  Alcotest.(check bool) "VArray eq" true (alpha_equal_value v1 v2);
  Alcotest.(check bool) "VArray neq" false (alpha_equal_value v1 v3)

(* (E-LetRec) builds V = λx.(let rec f = λx.M in M), which re-binds x; values
   that differ only in such names must still compare equal. *)
let test_alpha_equal_value_shadowing () =
  let open Semantics.Eval in
  Alcotest.(check bool)
    "λx.λx.x = λy.λz.z" true
    (alpha_equal_value
       (VFun (lam "x" (lam "x" (Var "x"))))
       (VFun (lam "y" (lam "z" (Var "z")))));
  Alcotest.(check bool)
    "λx.λx.x ≠ λy.λz.y" false
    (alpha_equal_value
       (VFun (lam "x" (lam "x" (Var "x"))))
       (VFun (lam "y" (lam "z" (Var "y")))));
  let letrec_value x f inner =
    lam x
      (LetRec
         {
           f;
           f_ty = None;
           param = Syntax.Core.PatVar inner;
           param_ty = Ty.TInt;
           fbody = Var inner;
           body = Var x;
         })
  in
  Alcotest.(check bool)
    "λx.(let rec f = λx.x in x) = λa.(let rec g = λb.b in a)" true
    (alpha_equal_value
       (VFun (letrec_value "x" "f" "x"))
       (VFun (letrec_value "a" "g" "b")))

let test_alpha_equal_value_letrec_program () =
  (* The value of [f] re-binds x; the λ written by hand uses two names. *)
  let value src = eval (Test_lib.Engines.elaborate src) in
  Alcotest.(check bool)
    "let rec value = its unfolding with distinct names" true
    (Semantics.Eval.alpha_equal_value
       (value
          "let rec f : Int -> Int = fn (x : Int) -> if x = 0 then 0 else f (x \
           - 1) in f")
       (value
          "fn (a : Int) -> let rec g : Int -> Int = fn (b : Int) -> if b = 0 \
           then 0 else g (b - 1) in if a = 0 then 0 else g (a - 1)"))

let alpha_equal_tests =
  [
    Alcotest.test_case "alpha_equal_value with re-bound names" `Quick
      test_alpha_equal_value_shadowing;
    Alcotest.test_case "alpha_equal_value of let rec values" `Quick
      test_alpha_equal_value_letrec_program;
    Alcotest.test_case "alpha_equal_value basic" `Quick
      test_alpha_equal_value_basic;
    Alcotest.test_case "alpha_equal_value closure" `Quick
      test_alpha_equal_value_closure;
    Alcotest.test_case "alpha_equal_value closure mismatch" `Quick
      test_alpha_equal_value_closure_mismatch;
    Alcotest.test_case "alpha_equal_value tuple" `Quick
      test_alpha_equal_value_tuple;
    Alcotest.test_case "alpha_equal_value array" `Quick
      test_alpha_equal_value_array;
  ]

(** {1 Fragment Dispatch Tests} *)

let frag_dispatch_eval_tests =
  [
    Alcotest.test_case "dispatch frag@Classical" `Quick (fun () ->
        (* dispatch on frag@Classical should work *)
        let result =
          Test_lib.Helpers.eval_string
            "let f = gen cc@Classical { quote cc { fn (x : Int) -> x * 2 } } \
             in (f @[]) 21"
        in
        Alcotest.(check term) "42" (Syntax.Core.Int 42) result);
    Alcotest.test_case "dispatch frag@Classical add one" `Quick (fun () ->
        let result =
          Test_lib.Helpers.eval_string
            "let f = gen cc@Classical { quote cc { fn (x : Int) -> x + 1 } } \
             in (f @[]) 41"
        in
        Alcotest.(check term) "42" (Syntax.Core.Int 42) result);
    Alcotest.test_case "dispatch empty transitions (classical value)" `Quick
      (fun () ->
        let result =
          Test_lib.Helpers.eval_string
            "let pure_frag = gen cc@Classical { quote cc { 42 } } in run \
             pure_frag"
        in
        Alcotest.(check term) "42" (Syntax.Core.Int 42) result);
    Alcotest.test_case "dispatch classical frag capturing" `Quick (fun () ->
        let result =
          Test_lib.Helpers.eval_string
            "let f = fn (x : Int) -> gen cc@Classical { quote cc capturing(x) \
             { x } } in run (f 2)"
        in
        Alcotest.(check term) "2" (Syntax.Core.Int 2) result);
    (* Auto let-init/let-meas round-trip agrees with its explicit twin. *)
    Alcotest.test_case "auto let-init/let-meas matches explicit (eval)" `Quick
      (fun () ->
        let auto =
          Test_lib.Helpers.eval_string "run { init q = [false]; meas m = q; m }"
        in
        (* Explicit twin of the surface program `run { init q = [false]; meas m = q; m }`:
           a Core TransGen/LetInit nested in a TransGen/LetMeas.
           Built as Core term to avoid parsing explicit transition-variable syntax. *)
        let letmeas =
          Syntax.Core.LetMeas
            {
              trans_var = "c1";
              var = "m";
              var_ty = None;
              quantum_val = Syntax.Core.Var { name = "q"; ty = None };
              capturing = Some [];
              body = Syntax.Core.Var { name = "m"; ty = None };
              ty = None;
            }
        in
        let meas_region =
          Syntax.Core.TransGen
            {
              trans_var = "c1";
              direction = Ty.Transition.DirC;
              ty = None;
              body = letmeas;
            }
        in
        let letinit =
          Syntax.Core.LetInit
            {
              trans_var = "q1";
              var = "q";
              var_ty = None;
              init_state =
                Syntax.Core.ArrayLit
                  { elements = [ Syntax.Core.Bool false ]; ty = None };
              capturing = Some [];
              ty = None;
              body = meas_region;
            }
        in
        let init_region =
          Syntax.Core.TransGen
            {
              trans_var = "q1";
              direction = Ty.Transition.DirQ;
              ty = None;
              body = letinit;
            }
        in
        let frag_code =
          Syntax.Core.TransGen
            {
              trans_var = "c0";
              direction = Ty.Transition.DirC;
              ty = None;
              body =
                Syntax.Core.Quote
                  {
                    trans_var = "c0";
                    capturing = Some [];
                    ty = None;
                    body = init_region;
                  };
            }
        in
        let explicit_term =
          Syntax.Core.Dispatch { ty = None; code = frag_code }
        in
        let explicit =
          Semantics.Eval.value_to_term
            (Test_lib.Helpers.eval_core_bigstep explicit_term)
        in
        Alcotest.(check bool)
          "auto == explicit" true
          (Syntax.Core.alpha_equal auto explicit));
  ]

(** {1 Rules of the operational semantics}

    Small terms of the specification's syntax, run directly, one or two rules
    each. [wrong] states are built by hand: no well-typed program reaches them.
*)

module E = Semantics.Eval

let x_gate = Jit.Residual.One Syntax.Core.GateX
let cnot = Jit.Residual.Two Syntax.Core.GateCNOT
let gen_c body = E.Gen { cls = "c"; world = Ty.Transition.DirC; body }
let quote_c body = E.Quote { cls = "c"; manifest = []; body }
let esc_c body = E.Escape { cls = "c"; body }

let lam_int x body =
  E.Lam { param = Syntax.Core.PatVar x; param_ty = Ty.TInt; body }

let plus a b = E.BinOp (Syntax.Core.Add, a, b)

(* job(n, g, U…) is recorded and answered by the internal simulator. *)
let run_recording (m : E.term) =
  let jobs = ref [] in
  let backend =
    Jit.Backend.Custom
      (fun resolved ~init ->
        jobs := !jobs @ [ (Array.length init, List.length resolved.body) ];
        Jit.Backend.execute Jit.Backend.Internal resolved ~init)
  in
  let v = E.run ~backend m in
  (v, !jobs)

let check_term label expected actual =
  Alcotest.(check bool)
    (Printf.sprintf "%s: %s" label
       (Syntax.Core.string_of_term (E.to_core actual)))
    true
    (Syntax.Code_alpha.equivalent ~free:Exact (E.to_core expected)
       (E.to_core actual))

let expect_wrong label m =
  match E.run m with
  | v ->
      Alcotest.failf "%s: expected wrong, got %s" label
        (Syntax.Core.string_of_term (E.to_core v))
  | exception E.Wrong _ -> ()

let expect_err label m =
  match E.run m with
  | v ->
      Alcotest.failf "%s: expected err, got %s" label
        (Syntax.Core.string_of_term (E.to_core v))
  | exception Errors.Runtime_error _ -> ()

let region ~init ~body =
  E.Dispatch
    (gen_c
       (quote_c
          (E.Init
             {
               cls = "g";
               var = "q";
               rhs = E.ArrayLit (List.map init ~f:(fun b -> E.Bool b));
               manifest = [];
               body;
             })))

let measure_into m reg =
  E.Meas { cls = "d"; var = m; rhs = reg; manifest = []; body = E.Var m }

let id_int = lam_int "x" (E.Var "x")

let lam_code cls x body =
  E.Lam
    {
      param = Syntax.Core.PatVar x;
      param_ty = Ty.TCode (Ty.Transition.Var (cls, Some DirC), Ty.TInt);
      body;
    }

let beta_b = Ty.Transition.Var ("b", Some Ty.Transition.DirC)

(* λu:Int. (λc:▷a Int. u) (▶a 1), with the classifier a free. *)
let uses_a =
  lam_int "u"
    (E.App
       ( lam_code "a" "c" (E.Var "u"),
         E.Quote { cls = "a"; manifest = []; body = E.Int 1 } ))

let rule_tests =
  [
    Alcotest.test_case "(E-Val) a λ is not evaluated under" `Quick (fun () ->
        let m = lam_int "x" (E.BinOp (Syntax.Core.Div, E.Int 1, E.Int 0)) in
        check_term "λx. 1/0" m (E.run m));
    Alcotest.test_case "(E-App) substitutes the argument" `Quick (fun () ->
        check_term "(λx. x + 1) 2" (E.Int 3)
          (E.run (E.App (lam_int "x" (plus (E.Var "x") (E.Int 1)), E.Int 2))));
    Alcotest.test_case "(E-Let) with a tuple pattern" `Quick (fun () ->
        let m =
          E.Let
            {
              pat = Syntax.Core.PatTuple [ PatVar "a"; PatWildcard; PatVar "b" ];
              value = E.Tuple [ E.Int 1; E.Int 2; E.Int 3 ];
              body = plus (E.Var "a") (E.Var "b");
            }
        in
        check_term "a + b" (E.Int 4) (E.run m));
    Alcotest.test_case "(E-Op) division by zero is err" `Quick (fun () ->
        expect_err "1 / 0" (E.BinOp (Syntax.Core.Div, E.Int 1, E.Int 0)));
    Alcotest.test_case "(E-ArrOp) index out of range is err" `Quick (fun () ->
        expect_err "array_get 1 [7]"
          (E.ArrOp (E.Array_get, [ E.Int 1; E.ArrayLit [ E.Int 7 ] ])));
    Alcotest.test_case "(E-Gen) the body is evaluated" `Quick (fun () ->
        check_term "Λc. 1 + 1" (gen_c (E.Int 2))
          (E.run (gen_c (plus (E.Int 1) (E.Int 1)))));
    Alcotest.test_case "(E-Quote) builds: escapes spliced, the rest kept" `Quick
      (fun () ->
        (* ▶c (1 + ◀c (▶c (2 + 3))) ⇓ ▶c (1 + (2 + 3)) *)
        let m =
          gen_c
            (quote_c
               (plus (E.Int 1) (esc_c (quote_c (plus (E.Int 2) (E.Int 3))))))
        in
        check_term "build"
          (gen_c (quote_c (plus (E.Int 1) (plus (E.Int 2) (E.Int 3)))))
          (E.run m));
    Alcotest.test_case
      "(B-EscS) a depth-2 escape stays, its inner one is spliced" `Quick
      (fun () ->
        let quote_d body = E.Quote { cls = "d"; manifest = []; body } in
        let esc_d body = E.Escape { cls = "d"; body } in
        (* ▶c ▶d ◀d (◀c (▶c (▶d 5))) ⇓ ▶c ▶d ◀d (▶d 5) *)
        let m =
          gen_c
            (quote_c (quote_d (esc_d (esc_c (quote_c (quote_d (E.Int 5)))))))
        in
        check_term "depth 2"
          (gen_c (quote_c (quote_d (esc_d (quote_d (E.Int 5))))))
          (E.run m));
    Alcotest.test_case "substitution avoids capture of a variable in code"
      `Quick (fun () ->
        (* ▶c λx. ◀c ((λy. ▶c λx. ◀c y) (▶c x)): the code ▶c x carries the
           symbolic x under another λx, which must be renamed. (E-App)'s
           substitution of ▶c x for y renames the inner λx; build's renaming of
           binders is not needed for this, and the test passes without it. *)
        let m =
          gen_c
            (quote_c
               (lam_int "x"
                  (esc_c
                     (E.App
                        ( lam_int "y" (quote_c (lam_int "x" (esc_c (E.Var "y")))),
                          quote_c (E.Var "x") )))))
        in
        check_term "λx. λz. x"
          (gen_c (quote_c (lam_int "x" (lam_int "z" (E.Var "x")))))
          (E.run m));
    Alcotest.test_case
      "substitution renames a Λ that would capture a classifier" `Quick
      (fun () ->
        (* (λh. Λa. (h, λc:▷a Int. c)) v, with a free in v: the Λa must be
           renamed, here and in the annotation it binds; a later @[b] then
           leaves v's a alone. *)
        let m =
          E.App
            ( lam_int "h"
                (E.Gen
                   {
                     cls = "a";
                     world = Ty.Transition.DirC;
                     body = E.Tuple [ E.Var "h"; lam_code "a" "c" (E.Var "c") ];
                   }),
              uses_a )
        in
        check_term "Λz. (v, λc:▷z Int. c)"
          (E.Gen
             {
               cls = "z";
               world = Ty.Transition.DirC;
               body = E.Tuple [ uses_a; lam_code "z" "c" (E.Var "c") ];
             })
          (E.run m);
        check_term "(v, λc:▷b Int. c)"
          (E.Tuple [ uses_a; lam_code "b" "c" (E.Var "c") ])
          (E.run (E.InsR (m, beta_b))));
    Alcotest.test_case
      "substitution renames a crossing that would capture a classifier" `Quick
      (fun () ->
        (* (λh. init a q = [false]. h) v, with a free in v *)
        let crossing cls =
          E.Init
            {
              cls;
              var = "q";
              rhs = E.ArrayLit [ E.Bool false ];
              manifest = [];
              body = E.Var "h";
            }
        in
        let expected =
          match crossing "z" with
          | E.Init c -> E.Init { c with body = uses_a }
          | _ -> assert false
        in
        check_term "init z q = [false]. v" expected
          (E.run (E.App (lam_int "h" (crossing "a"), uses_a))));
    Alcotest.test_case "(E-LetRec) binds f to λx.(let rec f = λx.M in M)" `Quick
      (fun () ->
        let fbody = plus (E.Var "x") (E.Int 1) in
        let letrec body =
          E.LetRec
            {
              f = "f";
              f_ty = None;
              param = Syntax.Core.PatVar "x";
              param_ty = Ty.TInt;
              fbody;
              body;
            }
        in
        check_term "V" (lam_int "x" (letrec fbody)) (E.run (letrec (E.Var "f")));
        check_term "f 2" (E.Int 3) (E.run (letrec (E.App (E.Var "f", E.Int 2)))));
    Alcotest.test_case "(E-If) evaluates only the branch taken" `Quick
      (fun () ->
        let div0 = E.BinOp (Syntax.Core.Div, E.Int 1, E.Int 0) in
        check_term "then" (E.Int 1) (E.run (E.If (E.Bool true, E.Int 1, div0)));
        check_term "else" (E.Int 2) (E.run (E.If (E.Bool false, div0, E.Int 2))));
    Alcotest.test_case "(E-Proj) picks the component" `Quick (fun () ->
        let triple = E.Tuple [ E.Int 1; E.Int 2; E.Int 3 ] in
        check_term ".1" (E.Int 2) (E.run (E.Proj (triple, 1)));
        expect_wrong ".3 of a triple" (E.Proj (triple, 3)));
    Alcotest.test_case "evaluation and build go left to right" `Quick (fun () ->
        let one = region ~init:[ false ] ~body:(measure_into "m" (E.Var "q")) in
        let two =
          region ~init:[ false; false ] ~body:(measure_into "m" (E.Var "q"))
        in
        let in_order label m =
          let _, jobs = run_recording m in
          Alcotest.(check (list (pair int int))) label [ (1, 0); (2, 0) ] jobs
        in
        in_order "(E-Tuple)" (E.Tuple [ one; two ]);
        in_order "(E-App): function, then argument"
          (E.App
             ( E.Let
                 { pat = Syntax.Core.PatWildcard; value = one; body = id_int },
               two ));
        (* (B-Cong) on an application inside a quote: both escapes run at
           build, the function's first. *)
        let spliced r =
          esc_c
            (E.Let { pat = PatVar "r"; value = r; body = quote_c (E.Var "r") })
        in
        in_order "(B-Cong)" (gen_c (quote_c (E.App (spliced one, spliced two)))));
    Alcotest.test_case "(B-Cross) right-hand side at k, continuation at k+1"
      `Quick (fun () ->
        (* ▶c (init g q = ◀c (▶c [false]). ◀c ◀c (▶c ▶c 5)): the right-hand
           side's escape is spliced; in the continuation the outer escape is
           at depth 2 and stays, the inner one is spliced. *)
        let init rhs body =
          E.Init { cls = "g"; var = "q"; rhs; manifest = []; body }
        in
        let m =
          gen_c
            (quote_c
               (init
                  (esc_c (quote_c (E.ArrayLit [ E.Bool false ])))
                  (esc_c (esc_c (quote_c (quote_c (E.Int 5)))))))
        in
        check_term "built"
          (gen_c
             (quote_c
                (init (E.ArrayLit [ E.Bool false ]) (esc_c (quote_c (E.Int 5))))))
          (E.run m));
    Alcotest.test_case "(D-Quote) evaluates the code and dispatches the result"
      `Quick (fun () ->
        (* dispatch (Λc.▶c (Λc.▶c (3 + 4))): the code evaluates to a generator,
           which is dispatched again. *)
        check_term "7" (E.Int 7)
          (E.run
             (E.Dispatch
                (gen_c (quote_c (gen_c (quote_c (plus (E.Int 3) (E.Int 4)))))))));
    Alcotest.test_case "(D-Meas) substitutes the bits into the continuation"
      `Quick (fun () ->
        let bit i = E.ArrOp (E.Array_get, [ E.Int i; E.Var "m" ]) in
        let m =
          region ~init:[ false; false ]
            ~body:
              (E.Let
                 {
                   pat = Syntax.Core.PatVar "r";
                   value = E.Gate (x_gate, [ E.Int 0; E.Var "q" ]);
                   body =
                     E.Meas
                       {
                         cls = "d";
                         var = "m";
                         rhs = E.Var "r";
                         manifest = [];
                         body = E.Tuple [ bit 0; bit 1 ];
                       };
                 })
        in
        let v, jobs = run_recording m in
        check_term "(m[0], m[1])" (E.Tuple [ E.Bool true; E.Bool false ]) v;
        Alcotest.(check (list (pair int int))) "one job" [ (2, 1) ] jobs);
    Alcotest.test_case "(E-InsE) opens and evaluates" `Quick (fun () ->
        check_term "(Λc.▶c (1 + 2)) @[]" (E.Int 3)
          (E.run (E.InsE (gen_c (quote_c (plus (E.Int 1) (E.Int 2)))))));
    Alcotest.test_case "(E-InsR) renames the classifier" `Quick (fun () ->
        let beta = Ty.Transition.Var ("b", Some Ty.Transition.DirC) in
        match E.run (E.InsR (gen_c (quote_c (E.Int 1)), beta)) with
        | E.Quote { cls = "b"; manifest = []; body = E.Int 1 } -> ()
        | v ->
            Alcotest.failf "expected ▶b 1, got %s"
              (Syntax.Core.string_of_term (E.to_core v)));
    Alcotest.test_case "(E-Init) (D-Init) (E-Gate) (E-Meas) (D-Meas)" `Quick
      (fun () ->
        let m =
          region ~init:[ false; false ]
            ~body:
              (E.Let
                 {
                   pat = Syntax.Core.PatVar "r";
                   value = E.Gate (x_gate, [ E.Int 1; E.Var "q" ]);
                   body = measure_into "m" (E.Var "r");
                 })
        in
        let v, jobs = run_recording m in
        check_term "bits" (E.ArrayLit [ E.Bool false; E.Bool true ]) v;
        Alcotest.(check (list (pair int int)))
          "one job, one gate"
          [ (2, 1) ]
          jobs);
    Alcotest.test_case "(E-Gate) ok_κ: index out of range is err" `Quick
      (fun () ->
        expect_err "X 2 on 2 qubits"
          (region ~init:[ false; false ]
             ~body:(measure_into "m" (E.Gate (x_gate, [ E.Int 2; E.Var "q" ])))));
    Alcotest.test_case "(E-Gate) ok_κ: repeated index is err" `Quick (fun () ->
        expect_err "CNOT 0 0"
          (region ~init:[ false; false ]
             ~body:
               (measure_into "m"
                  (E.Gate (cnot, [ E.Int 0; E.Int 0; E.Var "q" ])))));
    Alcotest.test_case "(E-Gate) a discarded gate is still checked" `Quick
      (fun () ->
        (* let r1 = X 5 q in meas m = q: call by value, so err *)
        expect_err "discarded X 5"
          (region ~init:[ false ]
             ~body:
               (E.Let
                  {
                    pat = Syntax.Core.PatVar "r1";
                    value = E.Gate (x_gate, [ E.Int 5; E.Var "q" ]);
                    body = measure_into "m" (E.Var "q");
                  })));
    Alcotest.test_case "(D-Ground) a ground value dispatches to itself" `Quick
      (fun () ->
        check_term "dispatch 3" (E.Int 3) (E.run (E.Dispatch (E.Int 3))));
    Alcotest.test_case "(w1) a variable at depth 0 is wrong" `Quick (fun () ->
        expect_wrong "x" (E.Var "x"));
    Alcotest.test_case "(w2) an escape at depth 0 is wrong" `Quick (fun () ->
        expect_wrong "◀c 1" (esc_c (E.Int 1)));
    Alcotest.test_case "(w3) applying a non-λ is wrong" `Quick (fun () ->
        expect_wrong "1 2" (E.App (E.Int 1, E.Int 2)));
    Alcotest.test_case "(w4) a register of another frontier is wrong" `Quick
      (fun () ->
        let reg =
          E.Reg
            {
              frontier = [ "elsewhere" ];
              nqubits = 1;
              init = [| false |];
              gates = [];
            }
        in
        expect_wrong "X 0 r" (E.Gate (x_gate, [ E.Int 0; reg ])));
    Alcotest.test_case "(w5) dispatch of a λ is wrong" `Quick (fun () ->
        expect_wrong "dispatch λx.x" (E.Dispatch (lam_int "x" (E.Var "x"))));
    Alcotest.test_case "(w6) build meeting a register is wrong" `Quick
      (fun () ->
        let reg =
          E.Reg { frontier = []; nqubits = 1; init = [| false |]; gates = [] }
        in
        expect_wrong "▶c r" (gen_c (quote_c reg)));
    Alcotest.test_case "values and code_k" `Quick (fun () ->
        Alcotest.(check bool)
          "◀c x is not code_1" false
          (E.is_code 1 (esc_c (E.Var "x")));
        Alcotest.(check bool)
          "◀c x is code_2" true
          (E.is_code 2 (esc_c (E.Var "x")));
        Alcotest.(check bool)
          "▶c ◀c x is not a value" false
          (E.is_value (gen_c (quote_c (esc_c (E.Var "x")))));
        Alcotest.(check bool)
          "Λc.▶c (λx. x) is a value" true
          (E.is_value (gen_c (quote_c (lam_int "x" (E.Var "x"))))));
  ]

(** {1 Programs exercising the rules through the front end} *)

module Eng = Test_lib.Engines

let run_source ?(oracle = Eng.simulate) src =
  Eng.run_eval ~oracle (Eng.elaborate src)

let check_outcome label ~value ~jobs (o : Eng.outcome) =
  (match o.result with
  | Ok v ->
      Alcotest.(check string) (label ^ ": value") value (Eng.render_value v)
  | Error f -> Alcotest.failf "%s: failed with %s" label (Eng.render_failure f));
  Alcotest.(check (list string))
    (label ^ ": jobs") jobs
    (List.map o.jobs ~f:Eng.render_job)

let program_tests =
  [
    (* ANF names the operand of the measured register expression with a [let]
       between [gen δ] and [let-meas]; the evaluator puts that [let] before the
       one crossing node. Its gates run once, before the measurement. *)
    Alcotest.test_case "let between gen and let-meas: order and count" `Quick
      (fun () ->
        let src =
          {|let c1 = gen a@Quantum { quote a { fn (p : Qubits) -> X 0 p } } in
let c2 = gen b@Quantum { quote b { fn (p : Qubits) -> X 1 p } } in
run { init q = [false; false]; meas m = (c2 @[]) ((c1 @[]) q); m }|}
        in
        let rec has_let_in_crossing (t : Syntax.Core.term) =
          match t with
          | TransGen
              {
                trans_var;
                body = Let { body = LetMeas { trans_var = tv; _ }; _ };
                _;
              }
            when String.equal trans_var tv ->
              true
          | TransGen { body; _ }
          | Quote { body; _ }
          | Dispatch { code = body; _ } ->
              has_let_in_crossing body
          | Let { body; _ } | LetInit { body; _ } -> has_let_in_crossing body
          | _ -> false
        in
        Alcotest.(check bool)
          "elaborated crossing has a let" true
          (has_let_in_crossing (Eng.elaborate src));
        check_outcome "c2 after c1" ~value:"[true; true]"
          ~jobs:[ "job(2, 00, [x 0; x 1])" ]
          (run_source src));
    (* A written [forall] in an ascription stands for crossing layers; the
       ascription is erased and nothing is read from it. *)
    Alcotest.test_case "ascription of a region is erased" `Quick (fun () ->
        check_outcome "ascribed region" ~value:"[false]"
          ~jobs:[ "job(1, 0, [])" ]
          (run_source
             {|run ((region { init q = [false]; meas m = q; m }) : forall c@Classical. Code c (forall g@Quantum. Code g (forall d@Classical. Code d (Array Bool))))|}));
    (* Four live instances of the parameter [n], each captured by code built
       at its own recursion depth and opened at the top. *)
    Alcotest.test_case "parameter instances captured at several depths" `Quick
      (fun () ->
        check_outcome "f 3" ~value:"60" ~jobs:[]
          (run_source
             {|let rec f : Int -> (forall c@Classical. Code c Int) = fn (n : Int) ->
  if n = 0 then gen c@Classical { quote c { 0 } }
  else (let prev = f (n - 1) in gen c@Classical { quote c capturing (n, prev) { n * 10 + (prev @[]) } })
in (f 3) @[]|}));
    (* The same at a quantum stage: [k] is captured by a renamed generator and
       by the quote around it at two recursion depths; each level applies X k
       twice, the deeper level first. *)
    Alcotest.test_case "parameter instances in quantum code" `Quick (fun () ->
        check_outcome "f 2" ~value:"[false; false; false]"
          ~jobs:[ "job(3, 000, [x 2; x 2; x 1; x 1])" ]
          (run_source
             {|let circ = gen q@Quantum {
  let rec f : Int -> Code q Qubits -> Code q Qubits = fn (k : Int) -> fn (acc : Code q Qubits) ->
    if k = 0 then acc
    else (let inner = gen d@Quantum { quote d capturing (k) { fn (r : Qubits) -> X k r } } in
          f (k - 1) (quote q capturing (k) { (unquote q (inner @[q])) (X k (unquote q (acc))) }))
  in quote q { fn (r : Qubits) -> unquote q (f 2 (quote q { r })) } } in
run { init reg = [false; false; false]; reg2 = splice circ reg; meas m = reg2; m }|}));
    (* The generator value holds the built quote, not the source body. *)
    Alcotest.test_case "a generator value is Λα.▶α c" `Quick (fun () ->
        match
          Semantics.Eval.eval Semantics.Eval.empty_env
            (Eng.elaborate
               {|(gen a@Classical { quote a { (gen b@Quantum { quote b { 99 } }) } }) @[]|})
        with
        | VCode t ->
            check_term "Λb.▶b 99"
              (E.Gen
                 {
                   cls = "b";
                   world = Ty.Transition.DirQ;
                   body = E.Quote { cls = "b"; manifest = []; body = E.Int 99 };
                 })
              t
        | v -> Alcotest.failf "expected code, got %s" (E.string_of_value v));
    (* Recursion through a generator substitutes h2, whose quote mentions the
       outer a, into a body under another Λa; the quote must keep referring to
       the outer one. *)
    Alcotest.test_case "a classifier carried by a function is not captured"
      `Quick (fun () ->
        match
          Semantics.Eval.eval Semantics.Eval.empty_env
            (Eng.elaborate
               {|let rec f : Int -> (Int -> Int) -> (forall a@Classical. forall b@Classical. Int -> Int) =
  fn (n : Int) -> fn (h : Int -> Int) ->
    gen a@Classical {
      let h2 = fn (u : Int) -> (fn (c : Code a Int) -> u) (quote a { 1 }) in
      gen b@Classical {
        if n = 0 then (fn (u : Int) -> h u) else ((f (n - 1) h2) @[b]) @[b] } } in
f 1 (fn (u : Int) -> u)|})
        with
        | VCode t ->
            let gen cls body =
              E.Gen { cls; world = Ty.Transition.DirC; body }
            in
            check_term "Λa.Λb.λu1.(λu0.(λc:▷a Int.u0) (▶a 1)) u1"
              (gen "a"
                 (gen "b"
                    (lam_int "u1"
                       (E.App
                          ( lam_int "u0"
                              (E.App
                                 ( lam_code "a" "c" (E.Var "u0"),
                                   E.Quote
                                     {
                                       cls = "a";
                                       manifest = [];
                                       body = E.Int 1;
                                     } )),
                            E.Var "u1" )))))
              t
        | v -> Alcotest.failf "expected code, got %s" (E.string_of_value v));
    (* Build follows the term left to right through (B-Cong): the let rec's
       λ, the let's right-hand side, the if's condition and both branches,
       then the application; each escape runs a region of a different size. *)
    Alcotest.test_case "build order through let rec, let, if and application"
      `Quick (fun () ->
        check_outcome "o01" ~value:"9"
          ~jobs:
            [
              "job(1, 0, [])";
              "job(2, 00, [])";
              "job(3, 000, [])";
              "job(4, 0000, [])";
              "job(5, 00000, [])";
            ]
          (run_source
             {|let p = gen c@Classical {
  quote c {
    let rec f : Int -> Int = fn (n : Int) -> n + unquote c (let a = run { init r = [false]; meas m = r; 1 } in quote c capturing (a) { a }) in
    let v = (if unquote c (let b = run { init r = [false; false]; meas m = r; true } in quote c capturing (b) { b })
             then unquote c (let d = run { init r = [false; false; false]; meas m = r; 3 } in quote c capturing (d) { d })
             else unquote c (let e = run { init r = [false; false; false; false]; meas m = r; 4 } in quote c capturing (e) { e })) in
    (fn (x : Int) -> x + v + unquote c (let g = run { init r = [false; false; false; false; false]; meas m = r; 5 } in quote c capturing (g) { g })) (f 0)
  } } in
p @[]|}));
    Alcotest.test_case "err and wrong are told apart" `Quick (fun () ->
        (match (run_source "1 / 0").result with
        | Error (Eng.Err _) -> ()
        | _ -> Alcotest.fail "division by zero is err");
        (* An unbound variable cannot come from the front end. *)
        match
          (Eng.run_eval (Syntax.Core.Var { name = "nowhere"; ty = None }))
            .result
        with
        | Error (Eng.Wrong _) -> ()
        | _ -> Alcotest.fail "a variable at depth 0 is wrong");
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Eval - Literals", literal_tests);
    ("Eval - Arithmetic", arithmetic_tests);
    ("Eval - Comparison", comparison_tests);
    ("Eval - Let Bindings", let_binding_tests);
    ("Eval - Lambda", lambda_tests);
    ("Eval - Conditionals", conditional_tests);
    ("Eval - Recursion", recursion_tests);
    ("Eval - Arrays", array_tests);
    ("Eval - Value to Term", value_to_term_tests);
    ("Eval - Tuples", tuple_eval_tests);
    ("Eval - Fragment Dispatch", frag_dispatch_eval_tests);
    ("Eval - Alpha-Equivalence", alpha_equal_tests);
    ("Eval - Rules", rule_tests);
    ("Eval - Programs", program_tests);
  ]
