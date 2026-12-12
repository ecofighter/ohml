(** Unit tests for syntax module (lib/syntax.ml).

    Tests syntax construction and string conversion:
    - Term construction
    - string_of_term conversion
    - is_syntactic_value predicate
    - Operator string conversion *)

open! Base
open Ohml

(** {1 String Conversion Tests} *)

let test_string_of_int () =
  let term = Syntax.Core.Int 42 in
  Alcotest.(check string) "int" "42" (Syntax.Core.string_of_term term)

let test_string_of_bool () =
  let term = Syntax.Core.Bool true in
  Alcotest.(check string) "bool true" "true" (Syntax.Core.string_of_term term)

let test_string_of_var () =
  let term = Syntax.Core.Var { name = "x"; ty = None } in
  Alcotest.(check string) "var" "x" (Syntax.Core.string_of_term term)

let test_string_of_abs () =
  let term =
    Syntax.Core.Abs
      {
        param = Syntax.Core.PatVar "x";
        param_ty = Ty.TInt;
        body = Syntax.Core.Var { name = "x"; ty = None };
        ty = None;
      }
  in
  Alcotest.(check string)
    "abs" "(fn (x : Int) -> x)"
    (Syntax.Core.string_of_term term)

let test_string_of_app () =
  let term =
    Syntax.Core.App
      {
        func = Syntax.Core.Var { name = "f"; ty = None };
        arg = Syntax.Core.Int 1;
        ty = None;
      }
  in
  Alcotest.(check string) "app" "(f 1)" (Syntax.Core.string_of_term term)

let test_string_of_let () =
  let term =
    Syntax.Core.Let
      {
        pat = Syntax.Core.PatVar "x";
        var_ty = None;
        value = Syntax.Core.Int 5;
        body = Syntax.Core.Var { name = "x"; ty = None };
        ty = None;
      }
  in
  Alcotest.(check string)
    "let" "(let x = 5 in x)"
    (Syntax.Core.string_of_term term)

let test_string_of_array_lit () =
  let term =
    Syntax.Core.ArrayLit
      {
        elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2; Syntax.Core.Int 3 ];
        ty = None;
      }
  in
  Alcotest.(check string)
    "array lit" "[1; 2; 3]"
    (Syntax.Core.string_of_term term)

let test_string_of_if () =
  let term =
    Syntax.Core.If
      {
        cond = Syntax.Core.Bool true;
        then_branch = Syntax.Core.Int 1;
        else_branch = Syntax.Core.Int 2;
        ty = None;
      }
  in
  Alcotest.(check string)
    "if" "(if true then 1 else 2)"
    (Syntax.Core.string_of_term term)

let string_of_tests =
  [
    Alcotest.test_case "int" `Quick test_string_of_int;
    Alcotest.test_case "bool" `Quick test_string_of_bool;
    Alcotest.test_case "var" `Quick test_string_of_var;
    Alcotest.test_case "abs" `Quick test_string_of_abs;
    Alcotest.test_case "app" `Quick test_string_of_app;
    Alcotest.test_case "let" `Quick test_string_of_let;
    Alcotest.test_case "array lit" `Quick test_string_of_array_lit;
    Alcotest.test_case "if" `Quick test_string_of_if;
  ]

(** {1 Operator String Conversion Tests} *)

let test_string_of_binop () =
  let cases =
    [
      (Syntax.Core.Add, "+");
      (Syntax.Core.Sub, "-");
      (Syntax.Core.Mul, "*");
      (Syntax.Core.Div, "/");
      (Syntax.Core.Eq, "=");
      (Syntax.Core.Lt, "<");
      (Syntax.Core.Le, "<=");
      (Syntax.Core.Gt, ">");
      (Syntax.Core.Ge, ">=");
      (Syntax.Core.And, "&&");
      (Syntax.Core.Or, "||");
    ]
  in
  List.iter cases ~f:(fun (op, expected) ->
      Alcotest.(check string)
        (Printf.sprintf "binop %s" expected)
        expected
        (Syntax.Core.string_of_binop op))

let test_string_of_unop () =
  Alcotest.(check string)
    "not" "not"
    (Syntax.Core.string_of_unop Syntax.Core.Not);
  Alcotest.(check string) "neg" "-" (Syntax.Core.string_of_unop Syntax.Core.Neg)

let test_string_of_gate1 () =
  let cases =
    [
      (Syntax.Core.GateH, "H");
      (Syntax.Core.GateX, "X");
      (Syntax.Core.GateY, "Y");
      (Syntax.Core.GateZ, "Z");
    ]
  in
  List.iter cases ~f:(fun (gate, expected) ->
      Alcotest.(check string)
        (Printf.sprintf "gate1 %s" expected)
        expected
        (Syntax.Core.string_of_gate1 gate))

let test_string_of_gate2 () =
  Alcotest.(check string)
    "CNOT" "CNOT"
    (Syntax.Core.string_of_gate2 Syntax.Core.GateCNOT);
  Alcotest.(check string)
    "SWAP" "SWAP"
    (Syntax.Core.string_of_gate2 Syntax.Core.GateSWAP)

let test_string_of_gate3 () =
  Alcotest.(check string)
    "Toffoli" "Toffoli"
    (Syntax.Core.string_of_gate3 Syntax.Core.GateToffoli)

let operator_tests =
  [
    Alcotest.test_case "binop" `Quick test_string_of_binop;
    Alcotest.test_case "unop" `Quick test_string_of_unop;
    Alcotest.test_case "gate1" `Quick test_string_of_gate1;
    Alcotest.test_case "gate2" `Quick test_string_of_gate2;
    Alcotest.test_case "gate3" `Quick test_string_of_gate3;
  ]

(** {1 is_syntactic_value Tests} *)

let test_is_value_int () =
  Alcotest.(check bool)
    "int is value" true
    (Syntax.Core.is_syntactic_value (Syntax.Core.Int 1))

let test_is_value_bool () =
  Alcotest.(check bool)
    "bool is value" true
    (Syntax.Core.is_syntactic_value (Syntax.Core.Bool true))

let test_is_value_abs () =
  let term =
    Syntax.Core.Abs
      {
        param = Syntax.Core.PatVar "x";
        param_ty = Ty.TInt;
        body = Syntax.Core.Var { name = "x"; ty = None };
        ty = None;
      }
  in
  Alcotest.(check bool)
    "abs is value" true
    (Syntax.Core.is_syntactic_value term)

let test_is_value_quote () =
  let term =
    Syntax.Core.Quote
      {
        trans_var = "cq";
        capturing = Some [];
        body = Syntax.Core.Int 1;
        ty = None;
      }
  in
  Alcotest.(check bool)
    "quote is value" true
    (Syntax.Core.is_syntactic_value term)

let test_is_value_app_not () =
  let term =
    Syntax.Core.App
      {
        func = Syntax.Core.Var { name = "f"; ty = None };
        arg = Syntax.Core.Int 1;
        ty = None;
      }
  in
  Alcotest.(check bool)
    "app is not value" false
    (Syntax.Core.is_syntactic_value term)

let test_is_value_if_not () =
  let term =
    Syntax.Core.If
      {
        cond = Syntax.Core.Bool true;
        then_branch = Syntax.Core.Int 1;
        else_branch = Syntax.Core.Int 2;
        ty = None;
      }
  in
  Alcotest.(check bool)
    "if is not value" false
    (Syntax.Core.is_syntactic_value term)

let test_is_value_array_lit () =
  let term =
    Syntax.Core.ArrayLit
      { elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2 ]; ty = None }
  in
  Alcotest.(check bool)
    "array lit of values is value" true
    (Syntax.Core.is_syntactic_value term)

let test_is_value_array_lit_not () =
  (* Array containing a non-value is not a value *)
  let term =
    Syntax.Core.ArrayLit
      {
        elements =
          [
            Syntax.Core.Int 1;
            Syntax.Core.App
              {
                func = Syntax.Core.Var { name = "f"; ty = None };
                arg = Syntax.Core.Int 1;
                ty = None;
              };
          ];
        ty = None;
      }
  in
  Alcotest.(check bool)
    "array lit with app is not value" false
    (Syntax.Core.is_syntactic_value term)

let test_is_value_tuple () =
  let term =
    Syntax.Core.Tuple
      { elements = [ Syntax.Core.Int 1; Syntax.Core.Int 2 ]; ty = None }
  in
  Alcotest.(check bool)
    "tuple of values is value" true
    (Syntax.Core.is_syntactic_value term)

let is_value_tests =
  [
    Alcotest.test_case "int" `Quick test_is_value_int;
    Alcotest.test_case "bool" `Quick test_is_value_bool;
    Alcotest.test_case "abs" `Quick test_is_value_abs;
    Alcotest.test_case "quote" `Quick test_is_value_quote;
    Alcotest.test_case "app not" `Quick test_is_value_app_not;
    Alcotest.test_case "if not" `Quick test_is_value_if_not;
    Alcotest.test_case "array lit" `Quick test_is_value_array_lit;
    Alcotest.test_case "array lit not" `Quick test_is_value_array_lit_not;
    Alcotest.test_case "tuple" `Quick test_is_value_tuple;
  ]

(** {1 Pattern Tests} *)

let pattern_tests =
  [
    Alcotest.test_case "PatVar string_of" `Quick (fun () ->
        Alcotest.(check string)
          "x" "x"
          (Syntax.Core.string_of_pattern (Syntax.Core.PatVar "x")));
    Alcotest.test_case "PatWildcard string_of" `Quick (fun () ->
        Alcotest.(check string)
          "_" "_"
          (Syntax.Core.string_of_pattern Syntax.Core.PatWildcard));
    Alcotest.test_case "PatTuple empty string_of" `Quick (fun () ->
        Alcotest.(check string)
          "()" "()"
          (Syntax.Core.string_of_pattern (Syntax.Core.PatTuple [])));
    Alcotest.test_case "PatTuple binary string_of" `Quick (fun () ->
        Alcotest.(check string)
          "(x, y)" "(x, y)"
          (Syntax.Core.string_of_pattern
             (Syntax.Core.PatTuple
                [ Syntax.Core.PatVar "x"; Syntax.Core.PatVar "y" ])));
  ]

(** {1 Tuple Term Tests} *)

let tuple_term_tests =
  [
    Alcotest.test_case "Tuple empty string_of" `Quick (fun () ->
        let term = Syntax.Core.Tuple { elements = []; ty = None } in
        Alcotest.(check string) "()" "()" (Syntax.Core.string_of_term term));
    Alcotest.test_case "Tuple binary string_of" `Quick (fun () ->
        let term =
          Syntax.Core.Tuple
            {
              elements = [ Syntax.Core.Int 1; Syntax.Core.Bool true ];
              ty = None;
            }
        in
        Alcotest.(check string)
          "(1, true)" "(1, true)"
          (Syntax.Core.string_of_term term));
    Alcotest.test_case "TupleProj string_of" `Quick (fun () ->
        let term =
          Syntax.Core.TupleProj
            {
              tuple = Syntax.Core.Var { name = "t"; ty = None };
              index = 0;
              ty = None;
            }
        in
        Alcotest.(check string) "t.0" "t.0" (Syntax.Core.string_of_term term));
  ]

(** {1 Alpha-Equivalence Pattern Tests} *)

let test_alpha_equal_pattern () =
  let open Syntax.Core in
  let bij = Alpha.empty in

  (* PatVar with extension *)
  let bij', eq = alpha_equal_pattern bij (PatVar "x") (PatVar "y") in
  Alcotest.(check bool) "PatVar extends bijection" true eq;
  Alcotest.(check bool)
    "x -> y in bijection" true
    (Alpha.check_term ~left:"x" ~right:"y" bij');

  (* PatWildcard always matches *)
  let _, eq = alpha_equal_pattern bij PatWildcard PatWildcard in
  Alcotest.(check bool) "wildcards match" true eq;

  (* PatTuple *)
  let bij', eq =
    alpha_equal_pattern bij
      (PatTuple [ PatVar "a"; PatVar "b" ])
      (PatTuple [ PatVar "x"; PatVar "y" ])
  in
  Alcotest.(check bool) "tuple patterns match" true eq;
  Alcotest.(check bool)
    "a -> x" true
    (Alpha.check_term ~left:"a" ~right:"x" bij');
  Alcotest.(check bool)
    "b -> y" true
    (Alpha.check_term ~left:"b" ~right:"y" bij')

let test_alpha_equal_pattern_mismatch () =
  let open Syntax.Core in
  let bij = Alpha.empty in

  (* Different pattern types don't match *)
  let _, eq = alpha_equal_pattern bij (PatVar "x") PatWildcard in
  Alcotest.(check bool) "PatVar vs PatWildcard" false eq;

  (* Different tuple lengths don't match *)
  let _, eq =
    alpha_equal_pattern bij (PatTuple [ PatVar "a" ])
      (PatTuple [ PatVar "x"; PatVar "y" ])
  in
  Alcotest.(check bool) "tuple length mismatch" false eq

let alpha_equal_pattern_tests =
  [
    Alcotest.test_case "pattern matching" `Quick test_alpha_equal_pattern;
    Alcotest.test_case "pattern mismatch" `Quick
      test_alpha_equal_pattern_mismatch;
  ]

(** {1 Alpha-Equivalence Term Tests} *)

let test_alpha_equal_abs () =
  let open Syntax.Core in
  (* λx.x = λy.y *)
  let t1 =
    Abs
      {
        param = PatVar "x";
        param_ty = Ty.TInt;
        body = Var { name = "x"; ty = None };
        ty = None;
      }
  in
  let t2 =
    Abs
      {
        param = PatVar "y";
        param_ty = Ty.TInt;
        body = Var { name = "y"; ty = None };
        ty = None;
      }
  in
  Alcotest.(check bool) "λx.x = λy.y" true (alpha_equal t1 t2);

  (* λx.x != λy.z (free var mismatch) *)
  let t3 =
    Abs
      {
        param = PatVar "y";
        param_ty = Ty.TInt;
        body = Var { name = "z"; ty = None };
        ty = None;
      }
  in
  Alcotest.(check bool) "λx.x != λy.z" false (alpha_equal t1 t3)

let test_alpha_equal_let () =
  let open Syntax.Core in
  (* let x = 1 in x = let y = 1 in y *)
  let t1 =
    Let
      {
        pat = PatVar "x";
        var_ty = None;
        value = Int 1;
        body = Var { name = "x"; ty = None };
        ty = None;
      }
  in
  let t2 =
    Let
      {
        pat = PatVar "y";
        var_ty = None;
        value = Int 1;
        body = Var { name = "y"; ty = None };
        ty = None;
      }
  in
  Alcotest.(check bool) "let x=1 in x = let y=1 in y" true (alpha_equal t1 t2)

let test_alpha_equal_letrec () =
  let open Syntax.Core in
  (* let rec f = λx.f x in f = let rec g = λy.g y in g *)
  let mk_rec name param =
    LetRec
      {
        var = name;
        var_ty = None;
        value =
          Abs
            {
              param = PatVar param;
              param_ty = Ty.TInt;
              body =
                App
                  {
                    func = Var { name; ty = None };
                    arg = Var { name = param; ty = None };
                    ty = None;
                  };
              ty = None;
            };
        body = Var { name; ty = None };
        ty = None;
      }
  in
  Alcotest.(check bool)
    "letrec alpha-equiv" true
    (alpha_equal (mk_rec "f" "x") (mk_rec "g" "y"))

let test_alpha_equal_trans_gen () =
  let open Syntax.Core in
  (* gen@Q alpha. quote alpha 42 = gen@Q beta. quote beta 42 *)
  let t1 =
    TransGen
      {
        trans_var = "alpha";
        direction = Ty.Transition.DirQ;
        body =
          Quote
            {
              trans_var = "alpha";
              capturing = Some [];
              body = Int 42;
              ty = None;
            };
        ty = None;
      }
  in
  let t2 =
    TransGen
      {
        trans_var = "beta";
        direction = Ty.Transition.DirQ;
        body =
          Quote
            {
              trans_var = "beta";
              capturing = Some [];
              body = Int 42;
              ty = None;
            };
        ty = None;
      }
  in
  Alcotest.(check bool) "trans gen alpha-equiv" true (alpha_equal t1 t2)

let test_alpha_equal_capturing () =
  let open Syntax.Core in
  (* Quote with capturing - order shouldn't matter *)
  let t1 =
    Quote
      {
        trans_var = "cq";
        capturing = Some [ "x"; "y" ];
        body = Int 1;
        ty = None;
      }
  in
  let t2 =
    Quote
      {
        trans_var = "cq";
        capturing = Some [ "y"; "x" ];
        body = Int 1;
        ty = None;
      }
  in
  Alcotest.(check bool) "capturing order independent" true (alpha_equal t1 t2)

let test_capturing_option_alpha () =
  let mk c =
    Ohml.Syntax.Core.Quote
      {
        trans_var = "q";
        capturing = c;
        body = Ohml.Syntax.Core.Int 1;
        ty = None;
      }
  in
  Alcotest.(check bool)
    "None=None" true
    (Ohml.Syntax.Core.alpha_equal (mk None) (mk None));
  Alcotest.(check bool)
    "Some=Some(set)" true
    (Ohml.Syntax.Core.alpha_equal
       (mk (Some [ "x"; "y" ]))
       (mk (Some [ "y"; "x" ])));
  Alcotest.(check bool)
    "None<>Some" false
    (Ohml.Syntax.Core.alpha_equal (mk None) (mk (Some [ "x" ])))

(* A LetInit/LetMeas classifier is an occurrence of its enclosing [gen]'s
   binder, so two forms naming different classifiers are different terms,
   while forms under bijected [gen] binders are alpha-equivalent. *)
let test_alpha_equal_region_classifier () =
  let module C = Syntax.Core in
  let init tv =
    C.LetInit
      {
        trans_var = tv;
        var = "r";
        var_ty = None;
        init_state = C.ArrayLit { elements = []; ty = None };
        capturing = None;
        body = C.Int 0;
        ty = None;
      }
  in
  let meas tv =
    C.LetMeas
      {
        trans_var = tv;
        var = "m";
        var_ty = None;
        quantum_val = C.Int 0;
        capturing = None;
        body = C.Int 0;
        ty = None;
      }
  in
  let gen tv dir body =
    C.TransGen { trans_var = tv; direction = dir; body; ty = None }
  in
  Alcotest.(check bool)
    "let-init classifiers differ" false
    (C.alpha_equal (init "a") (init "b"));
  Alcotest.(check bool)
    "let-meas classifiers differ" false
    (C.alpha_equal (meas "a") (meas "b"));
  Alcotest.(check bool)
    "bound let-init classifiers are bijected" true
    (C.alpha_equal
       (gen "a" Ty.Transition.DirQ (init "a"))
       (gen "b" Ty.Transition.DirQ (init "b")));
  Alcotest.(check bool)
    "bound let-meas classifiers are bijected" true
    (C.alpha_equal
       (gen "a" Ty.Transition.DirC (meas "a"))
       (gen "b" Ty.Transition.DirC (meas "b")))

let alpha_equal_tests =
  [
    Alcotest.test_case "abs" `Quick test_alpha_equal_abs;
    Alcotest.test_case "let" `Quick test_alpha_equal_let;
    Alcotest.test_case "letrec" `Quick test_alpha_equal_letrec;
    Alcotest.test_case "trans gen" `Quick test_alpha_equal_trans_gen;
    Alcotest.test_case "capturing" `Quick test_alpha_equal_capturing;
    Alcotest.test_case "capturing option" `Quick test_capturing_option_alpha;
    Alcotest.test_case "region classifier" `Quick
      test_alpha_equal_region_classifier;
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Syntax - String Conversion", string_of_tests);
    ("Syntax - Operators", operator_tests);
    ("Syntax - Is Value", is_value_tests);
    ("Syntax - Patterns", pattern_tests);
    ("Syntax - Tuples", tuple_term_tests);
    ("Syntax - Alpha-Equal Pattern", alpha_equal_pattern_tests);
    ("Syntax - Alpha-Equal", alpha_equal_tests);
  ]
