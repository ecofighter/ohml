(** Unit tests for Parser module *)

open Ohml.Syntax.Core
open Ohml.Syntax.Surface
open Test_lib.Helpers
open Test_lib.Testables

(** {1 Literal Tests} *)

module TestLiterals = struct
  (* Test integer literals *)
  let integer_cases =
    [
      ("integer 42", "42", 42);
      ("zero", "0", 0);
      ("large integer", "999999", 999999);
    ]

  let test_integer input expected =
    match parse_ok input with
    | Ok (Int n) -> Alcotest.(check int) "integer value" expected n
    | _ -> Alcotest.fail "expected integer"

  (* Test boolean literals *)
  let test_bool_true () =
    match parse_ok "true" with
    | Ok (Bool b) -> Alcotest.(check bool) "bool true" true b
    | _ -> Alcotest.fail "expected bool"

  let test_bool_false () =
    match parse_ok "false" with
    | Ok (Bool b) -> Alcotest.(check bool) "bool false" false b
    | _ -> Alcotest.fail "expected bool"

  let suite =
    test_cases "integers" test_integer integer_cases
    @ [
        Alcotest.test_case "bool true" `Quick test_bool_true;
        Alcotest.test_case "bool false" `Quick test_bool_false;
      ]
end

(** {1 Variable Tests} *)

module TestVariables = struct
  let variable_cases =
    [
      ("simple var", "x", "x");
      ("var with underscore", "my_var", "my_var");
      ("var with digits", "var123", "var123");
    ]

  let test_variable input expected =
    match parse_ok input with
    | Ok (Var { name; _ }) -> Alcotest.(check string) "var name" expected name
    | _ -> Alcotest.fail "expected variable"

  let suite = test_cases "variables" test_variable variable_cases
end

(** {1 Abstraction Tests} *)

module TestAbstractions = struct
  let test_identity_fun () =
    match parse_ok "fn (x : Int) -> x" with
    | Ok
        (Abs
           { param = PatVar param; param_ty; body = Var { name = body; _ }; _ })
      ->
        Alcotest.(check string) "param" "x" param;
        Alcotest.(check string) "body" "x" body;
        Alcotest.(check bool)
          "param_ty is Int" true
          (Ohml.Ty.equal param_ty Ohml.Ty.TInt)
    | _ -> Alcotest.fail "expected abstraction"

  let test_nested_lambda () =
    match parse_ok "fn (x : Int) -> fn (y : Bool) -> x" with
    | Ok
        (Abs
           {
             param = PatVar x;
             param_ty = pty1;
             body =
               Abs
                 {
                   param = PatVar y;
                   param_ty = pty2;
                   body = Var { name = body; _ };
                   _;
                 };
             _;
           }) ->
        Alcotest.(check string) "outer param" "x" x;
        Alcotest.(check string) "inner param" "y" y;
        Alcotest.(check string) "body" "x" body;
        Alcotest.(check bool)
          "outer param_ty is Int" true
          (Ohml.Ty.equal pty1 Ohml.Ty.TInt);
        Alcotest.(check bool)
          "inner param_ty is Bool" true
          (Ohml.Ty.equal pty2 Ohml.Ty.TBool)
    | _ -> Alcotest.fail "expected nested abstraction"

  let test_lambda_with_expr () =
    match parse_ok "fn (x : Int) -> x + 1" with
    | Ok
        (Abs
           {
             param = PatVar param;
             param_ty;
             body =
               BinOp { op = Add; left = Var { name = v; _ }; right = Int n; _ };
             _;
           }) ->
        Alcotest.(check string) "param" "x" param;
        Alcotest.(check string) "var in body" "x" v;
        Alcotest.(check int) "constant" 1 n;
        Alcotest.(check bool)
          "param_ty is Int" true
          (Ohml.Ty.equal param_ty Ohml.Ty.TInt)
    | _ -> Alcotest.fail "expected abstraction with binop"

  let suite =
    [
      Alcotest.test_case "identity fun" `Quick test_identity_fun;
      Alcotest.test_case "nested lambda" `Quick test_nested_lambda;
      Alcotest.test_case "lambda with expr" `Quick test_lambda_with_expr;
    ]
end

(** {1 Application Tests} *)

module TestApplications = struct
  let test_simple_app () =
    match parse_ok "f x" with
    | Ok (App { func = Var { name = f; _ }; arg = Var { name = x; _ }; _ }) ->
        Alcotest.(check string) "function" "f" f;
        Alcotest.(check string) "argument" "x" x
    | _ -> Alcotest.fail "expected application"

  let test_app_with_parens () =
    match parse_ok "(f x)" with
    | Ok (App { func = Var { name = f; _ }; arg = Var { name = x; _ }; _ }) ->
        Alcotest.(check string) "function" "f" f;
        Alcotest.(check string) "argument" "x" x
    | _ -> Alcotest.fail "expected application"

  let test_multiple_app () =
    match parse_ok "f x y" with
    | Ok
        (App
           {
             func =
               App { func = Var { name = f; _ }; arg = Var { name = x; _ }; _ };
             arg = Var { name = y; _ };
             _;
           }) ->
        Alcotest.(check string) "function" "f" f;
        Alcotest.(check string) "first arg" "x" x;
        Alcotest.(check string) "second arg" "y" y
    | _ -> Alcotest.fail "expected nested application"

  let test_app_with_literal () =
    match parse_ok "f 42" with
    | Ok (App { func = Var { name = f; _ }; arg = Int n; _ }) ->
        Alcotest.(check string) "function" "f" f;
        Alcotest.(check int) "argument" 42 n
    | _ -> Alcotest.fail "expected application"

  let test_lambda_application () =
    match parse_ok "(fn (x : Int) -> x) 42" with
    | Ok (App { func = Abs _; arg = Int n; _ }) ->
        Alcotest.(check int) "argument" 42 n
    | _ -> Alcotest.fail "expected lambda application"

  let suite =
    [
      Alcotest.test_case "simple app" `Quick test_simple_app;
      Alcotest.test_case "app with parens" `Quick test_app_with_parens;
      Alcotest.test_case "multiple app" `Quick test_multiple_app;
      Alcotest.test_case "app with literal" `Quick test_app_with_literal;
      Alcotest.test_case "lambda application" `Quick test_lambda_application;
    ]
end

(** {1 Let Binding Tests} *)

module TestLetBindings = struct
  let test_simple_let () =
    match parse_ok "let x = 5 in x" with
    | Ok
        (Let
           {
             pat = PatVar name;
             value = Int n;
             body = Var { name = body; _ };
             _;
           }) ->
        Alcotest.(check string) "binding name" "x" name;
        Alcotest.(check int) "binding value" 5 n;
        Alcotest.(check string) "body" "x" body
    | _ -> Alcotest.fail "expected let binding"

  let test_let_with_expr () =
    match parse_ok "let x = 2 + 3 in x" with
    | Ok
        (Let
           {
             pat = PatVar name;
             value = BinOp { op = Add; _ };
             body = Var { name = body; _ };
             _;
           }) ->
        Alcotest.(check string) "binding name" "x" name;
        Alcotest.(check string) "body" "x" body
    | _ -> Alcotest.fail "expected let with binop"

  let test_nested_let () =
    match parse_ok "let x = 5 in let y = 10 in x + y" with
    | Ok
        (Let
           {
             pat = PatVar x;
             value = Int nx;
             body =
               Let
                 {
                   pat = PatVar y;
                   value = Int ny;
                   body = BinOp { op = Add; _ };
                   _;
                 };
             _;
           }) ->
        Alcotest.(check string) "outer binding" "x" x;
        Alcotest.(check int) "outer value" 5 nx;
        Alcotest.(check string) "inner binding" "y" y;
        Alcotest.(check int) "inner value" 10 ny
    | _ -> Alcotest.fail "expected nested let"

  let test_let_with_function () =
    match parse_ok "let f = fn (x : Int) -> x in f 5" with
    | Ok (Let { pat = PatVar name; value = Abs _; body = App _; _ }) ->
        Alcotest.(check string) "binding name" "f" name
    | _ -> Alcotest.fail "expected let with function"

  let test_let_with_type_annotation () =
    match parse_ok "let x : Int = 5 in x" with
    | Ok
        (Let { pat = PatVar name; var_ty = Some Ohml.Ty.TInt; value = Int n; _ })
      ->
        Alcotest.(check string) "binding name" "x" name;
        Alcotest.(check int) "binding value" 5 n
    | _ -> Alcotest.fail "expected let with type annotation"

  let test_let_with_function_type_annotation () =
    match parse_ok "let f : Int -> Int = fn (x : Int) -> x + 1 in f 5" with
    | Ok
        (Let
           {
             pat = PatVar name;
             var_ty = Some (Ohml.Ty.TFun (Ohml.Ty.TInt, Ohml.Ty.TInt));
             _;
           }) ->
        Alcotest.(check string) "binding name" "f" name
    | _ -> Alcotest.fail "expected let with function type annotation"

  let suite =
    [
      Alcotest.test_case "simple let" `Quick test_simple_let;
      Alcotest.test_case "let with expr" `Quick test_let_with_expr;
      Alcotest.test_case "nested let" `Quick test_nested_let;
      Alcotest.test_case "let with function" `Quick test_let_with_function;
      Alcotest.test_case "let with type annotation" `Quick
        test_let_with_type_annotation;
      Alcotest.test_case "let with function type annotation" `Quick
        test_let_with_function_type_annotation;
    ]
end

(** {1 Binary Operation Tests} *)

module TestBinaryOps = struct
  (* Table-driven tests for basic binary operations *)
  let binop_cases =
    [
      ("addition", "2 + 3", Add, 2, 3);
      ("subtraction", "10 - 3", Sub, 10, 3);
      ("subtraction without spaces", "10-3", Sub, 10, 3);
      ("multiplication", "4 * 5", Mul, 4, 5);
      ("division", "20 / 4", Div, 20, 4);
      ("remainder", "20 % 3", Mod, 20, 3);
      ("equality", "5 = 5", Eq, 5, 5);
      ("less than", "3 < 5", Lt, 3, 5);
    ]

  let test_binop_int (label, input, expected_op, left_val, right_val) =
    Alcotest.test_case label `Quick (fun () ->
        match parse_ok input with
        | Ok (BinOp { op; left = Int n1; right = Int n2; _ }) ->
            Alcotest.(check bool) "operator" true (op = expected_op);
            Alcotest.(check int) "left" left_val n1;
            Alcotest.(check int) "right" right_val n2
        | _ -> Alcotest.fail "expected binary operation")

  let test_logical_and () =
    match parse_ok "true && false" with
    | Ok (BinOp { op = And; left = Bool b1; right = Bool b2; _ }) ->
        Alcotest.(check bool) "left" true b1;
        Alcotest.(check bool) "right" false b2
    | _ -> Alcotest.fail "expected logical and"

  let test_logical_or () =
    match parse_ok "true || false" with
    | Ok (BinOp { op = Or; left = Bool b1; right = Bool b2; _ }) ->
        Alcotest.(check bool) "left" true b1;
        Alcotest.(check bool) "right" false b2
    | _ -> Alcotest.fail "expected logical or"

  (* [x-1] is a subtraction, not the application [x (-1)]. *)
  let test_var_minus_int_no_spaces () =
    match parse_ok "x-1" with
    | Ok (BinOp { op = Sub; left = Var { name = "x"; _ }; right = Int 1; _ }) ->
        ()
    | _ -> Alcotest.fail "expected x - 1"

  let suite =
    List.map test_binop_int binop_cases
    @ [
        Alcotest.test_case "var minus int without spaces" `Quick
          test_var_minus_int_no_spaces;
        Alcotest.test_case "logical and" `Quick test_logical_and;
        Alcotest.test_case "logical or" `Quick test_logical_or;
      ]
end

(** {1 Precedence Tests} *)

module TestPrecedence = struct
  let test_mul_before_add () =
    match parse_ok "2 + 3 * 4" with
    | Ok
        (BinOp
           {
             op = Add;
             left = Int 2;
             right = BinOp { op = Mul; left = Int 3; right = Int 4; _ };
             _;
           }) ->
        Alcotest.(check bool) "mul before add" true true
    | _ -> Alcotest.fail "expected correct precedence"

  let test_parens_override () =
    match parse_ok "(2 + 3) * 4" with
    | Ok
        (BinOp
           {
             op = Mul;
             left = BinOp { op = Add; left = Int 2; right = Int 3; _ };
             right = Int 4;
             _;
           }) ->
        Alcotest.(check bool) "parens override precedence" true true
    | _ -> Alcotest.fail "expected parens to override"

  let test_comparison_before_and () =
    match parse_ok "3 < 5 && 10 > 2" with
    | Ok
        (BinOp
           {
             op = And;
             left = BinOp { op = Lt; _ };
             right = BinOp { op = Gt; _ };
             _;
           }) ->
        Alcotest.(check bool) "comparison before and" true true
    | _ -> Alcotest.fail "expected correct precedence"

  let test_and_before_or () =
    match parse_ok "true || false && true" with
    | Ok
        (BinOp
           {
             op = Or;
             left = Bool true;
             right = BinOp { op = And; left = Bool false; right = Bool true; _ };
             _;
           }) ->
        Alcotest.(check bool) "and before or" true true
    | _ -> Alcotest.fail "expected correct precedence"

  let test_left_associativity () =
    match parse_ok "10 - 3 - 2" with
    | Ok
        (BinOp
           {
             op = Sub;
             left = BinOp { op = Sub; left = Int 10; right = Int 3; _ };
             right = Int 2;
             _;
           }) ->
        Alcotest.(check bool) "left associative" true true
    | _ -> Alcotest.fail "expected left associativity"

  let suite =
    [
      Alcotest.test_case "mul before add" `Quick test_mul_before_add;
      Alcotest.test_case "parens override" `Quick test_parens_override;
      Alcotest.test_case "comparison before and" `Quick
        test_comparison_before_and;
      Alcotest.test_case "and before or" `Quick test_and_before_or;
      Alcotest.test_case "left associativity" `Quick test_left_associativity;
    ]
end

(** {1 Conditional Tests} *)

module TestConditionals = struct
  let test_simple_if () =
    match parse_ok "if true then 1 else 2" with
    | Ok (If { cond = Bool true; then_branch = Int 1; else_branch = Int 2; _ })
      ->
        Alcotest.(check bool) "simple if" true true
    | _ -> Alcotest.fail "expected if expression"

  let test_if_with_condition () =
    match parse_ok "if x > 0 then x else -x" with
    | Ok (If { cond = BinOp { op = Gt; _ }; _ }) ->
        Alcotest.(check bool) "if with condition" true true
    | _ -> Alcotest.fail "expected if with condition"

  let test_nested_if () =
    match parse_ok "if true then (if false then 1 else 2) else 3" with
    | Ok
        (If
           {
             cond = Bool true;
             then_branch =
               If
                 {
                   cond = Bool false;
                   then_branch = Int 1;
                   else_branch = Int 2;
                   _;
                 };
             else_branch = Int 3;
             _;
           }) ->
        Alcotest.(check bool) "nested if" true true
    | _ -> Alcotest.fail "expected nested if"

  let suite =
    [
      Alcotest.test_case "simple if" `Quick test_simple_if;
      Alcotest.test_case "if with condition" `Quick test_if_with_condition;
      Alcotest.test_case "nested if" `Quick test_nested_if;
    ]
end

(** {1 Complex Expression Tests} *)

module TestComplexExpressions = struct
  let test_function_composition () =
    match
      parse_ok
        "let f = fn (x : Int) -> x + 1 in let g = fn (x : Int) -> x * 2 in g \
         (f 5)"
    with
    | Ok
        (Let { value = Abs _; body = Let { value = Abs _; body = App _; _ }; _ })
      ->
        Alcotest.(check bool) "function composition" true true
    | _ -> Alcotest.fail "expected function composition"

  let test_curried_function () =
    match parse_ok "(fn (x : Int) -> fn (y : Int) -> x + y) 10 5" with
    | Ok
        (App
           {
             func =
               App
                 {
                   func = Abs { param_ty = _; body = Abs _; _ };
                   arg = Int 10;
                   _;
                 };
             arg = Int 5;
             _;
           }) ->
        Alcotest.(check bool) "curried function" true true
    | _ -> Alcotest.fail "expected curried function"

  let test_complex_arithmetic () =
    match parse_ok "2 + 3 * 4 - 5 / 2" with
    | Ok
        (BinOp
           {
             op = Sub;
             left = BinOp { op = Add; _ };
             right = BinOp { op = Div; _ };
             _;
           }) ->
        Alcotest.(check bool) "complex arithmetic" true true
    | _ -> Alcotest.fail "expected complex arithmetic"

  let suite =
    [
      Alcotest.test_case "function composition" `Quick test_function_composition;
      Alcotest.test_case "curried function" `Quick test_curried_function;
      Alcotest.test_case "complex arithmetic" `Quick test_complex_arithmetic;
    ]
end

(** {1 Error Tests} *)

module TestErrors = struct
  let test_empty_input () =
    Alcotest.check_raises "empty input" Ohml.Parser.Error (fun () ->
        ignore (parse ""))

  let test_incomplete_let () =
    Alcotest.check_raises "incomplete let" Ohml.Parser.Error (fun () ->
        ignore (parse "let x ="))

  let test_incomplete_if () =
    Alcotest.check_raises "incomplete if" Ohml.Parser.Error (fun () ->
        ignore (parse "if true then"))

  let test_missing_arrow () =
    Alcotest.check_raises "missing arrow" Ohml.Parser.Error (fun () ->
        ignore (parse "fn x x"))

  let suite =
    [
      Alcotest.test_case "empty input" `Quick test_empty_input;
      Alcotest.test_case "incomplete let" `Quick test_incomplete_let;
      Alcotest.test_case "incomplete if" `Quick test_incomplete_if;
      Alcotest.test_case "missing arrow" `Quick test_missing_arrow;
    ]
end

(** {1 String Conversion Tests (from test_syntax.ml)} *)

module TestStringConversion = struct
  (* These tests build Core terms directly to exercise Core's printer, so
     shadow Surface with Core within this module. *)
  open Ohml.Syntax.Core

  (* Test all binary operators *)
  let test_string_of_binop () =
    let binop_cases =
      [
        (Add, "+");
        (Sub, "-");
        (Mul, "*");
        (Div, "/");
        (Mod, "%");
        (Eq, "=");
        (Lt, "<");
        (Le, "<=");
        (Gt, ">");
        (Ge, ">=");
        (And, "&&");
        (Or, "||");
      ]
    in
    List.iter
      (fun (op, expected) ->
        Alcotest.(check string)
          (Printf.sprintf "%s operator" expected)
          expected (string_of_binop op))
      binop_cases

  (* Test string_of_term for various term types *)
  let test_string_of_term_var () =
    Alcotest.(check string)
      "variable" "x"
      (string_of_term (Var { name = "x"; ty = None }))

  let test_string_of_term_int () =
    Alcotest.(check string) "integer" "42" (string_of_term (Int 42))

  let test_string_of_term_bool () =
    Alcotest.(check string) "boolean true" "true" (string_of_term (Bool true));
    Alcotest.(check string)
      "boolean false" "false"
      (string_of_term (Bool false))

  let test_string_of_term_abs () =
    Alcotest.(check string)
      "abstraction" "(fn (x : Int) -> x)"
      (string_of_term
         (Abs
            {
              param = PatVar "x";
              param_ty = Ohml.Ty.TInt;
              body = Var { name = "x"; ty = None };
              ty = None;
            }))

  let test_string_of_term_app () =
    Alcotest.(check string)
      "application" "(f x)"
      (string_of_term
         (App
            {
              func = Var { name = "f"; ty = None };
              arg = Var { name = "x"; ty = None };
              ty = None;
            }))

  let test_string_of_term_let () =
    Alcotest.(check string)
      "let binding" "(let x = 5 in x)"
      (string_of_term
         (Let
            {
              pat = PatVar "x";
              var_ty = None;
              value = Int 5;
              body = Var { name = "x"; ty = None };
              ty = None;
            }))

  let test_string_of_term_binop () =
    Alcotest.(check string)
      "binary operation" "(2 + 3)"
      (string_of_term
         (BinOp { op = Add; left = Int 2; right = Int 3; ty = None }))

  let test_string_of_term_if () =
    Alcotest.(check string)
      "conditional" "(if true then 1 else 2)"
      (string_of_term
         (If
            {
              cond = Bool true;
              then_branch = Int 1;
              else_branch = Int 2;
              ty = None;
            }))

  let suite =
    [
      Alcotest.test_case "string_of_binop" `Quick test_string_of_binop;
      Alcotest.test_case "string_of_term var" `Quick test_string_of_term_var;
      Alcotest.test_case "string_of_term int" `Quick test_string_of_term_int;
      Alcotest.test_case "string_of_term bool" `Quick test_string_of_term_bool;
      Alcotest.test_case "string_of_term abs" `Quick test_string_of_term_abs;
      Alcotest.test_case "string_of_term app" `Quick test_string_of_term_app;
      Alcotest.test_case "string_of_term let" `Quick test_string_of_term_let;
      Alcotest.test_case "string_of_term binop" `Quick test_string_of_term_binop;
      Alcotest.test_case "string_of_term if" `Quick test_string_of_term_if;
    ]
end

(** {1 Round-Trip Tests} *)

module TestRoundTrip = struct
  (** Test that parse -> string_of_term -> parse is identity *)
  let test_roundtrip name expr =
    Alcotest.test_case name `Quick (fun () ->
        let parsed1 = Ohml.Syntax.Desugar.desugar (parse expr) in
        let str = string_of_term parsed1 in
        let parsed2 = Ohml.Syntax.Desugar.desugar (parse str) in
        Alcotest.(check term) (name ^ " round trip") parsed1 parsed2)

  let suite =
    [
      test_roundtrip "int" "42";
      test_roundtrip "bool true" "true";
      test_roundtrip "bool false" "false";
      test_roundtrip "variable" "x";
      test_roundtrip "addition" "1 + 2";
      test_roundtrip "multiplication" "3 * 4";
      test_roundtrip "comparison" "5 < 10";
      test_roundtrip "lambda" "fn (x : Int) -> x + 1";
      test_roundtrip "application" "(fn (x : Int) -> x) 42";
      test_roundtrip "let binding" "let x = 5 in x";
      test_roundtrip "if expression" "if true then 1 else 2";
    ]
end

(** {1 Type Ascription Tests} *)

module TestAscription = struct
  let test_int_ascription () =
    match parse_ok "(42 : Int)" with
    | Ok (Ascribe { expr = Int n; ascribed_ty = Ohml.Ty.TInt; _ }) ->
        Alcotest.(check int) "value" 42 n
    | _ -> Alcotest.fail "expected type ascription"

  let test_bool_ascription () =
    match parse_ok "(true : Bool)" with
    | Ok (Ascribe { expr = Bool b; ascribed_ty = Ohml.Ty.TBool; _ }) ->
        Alcotest.(check bool) "value" true b
    | _ -> Alcotest.fail "expected type ascription"

  let test_empty_array_ascription () =
    match parse_ok "([] : Array Int)" with
    | Ok
        (Ascribe
           {
             expr = ArrayLit { elements = []; _ };
             ascribed_ty = Ohml.Ty.TArray Ohml.Ty.TInt;
             _;
           }) ->
        ()
    | _ -> Alcotest.fail "expected type ascription with empty array"

  let test_nested_ascription () =
    match parse_ok "((42 : Int) : Int)" with
    | Ok
        (Ascribe
           {
             expr = Ascribe { expr = Int 42; ascribed_ty = Ohml.Ty.TInt; _ };
             ascribed_ty = Ohml.Ty.TInt;
             _;
           }) ->
        ()
    | _ -> Alcotest.fail "expected nested type ascription"

  let test_string_of_ascribe () =
    Alcotest.(check string)
      "ascription" "(42 : Int)"
      (string_of_term
         (Ascribe { expr = Int 42; ascribed_ty = Ohml.Ty.TInt; ty = None }))

  let test_string_of_empty_array_ascribe () =
    Alcotest.(check string)
      "empty array ascription" "([] : Array Int)"
      (string_of_term
         (Ascribe
            {
              expr = ArrayLit { elements = []; ty = None };
              ascribed_ty = Ohml.Ty.TArray Ohml.Ty.TInt;
              ty = None;
            }))

  let suite =
    [
      Alcotest.test_case "int ascription" `Quick test_int_ascription;
      Alcotest.test_case "bool ascription" `Quick test_bool_ascription;
      Alcotest.test_case "empty array ascription" `Quick
        test_empty_array_ascription;
      Alcotest.test_case "nested ascription" `Quick test_nested_ascription;
      Alcotest.test_case "string_of_term ascribe" `Quick test_string_of_ascribe;
      Alcotest.test_case "string_of_term empty array ascribe" `Quick
        test_string_of_empty_array_ascribe;
    ]
end

(** {1 Tuple and Pattern Tests} *)

module TestTupleAndPattern = struct
  let test_parse_unit_value () =
    let term = parse "()" in
    Alcotest.(check bool)
      "is Tuple []" true
      (match term with Tuple { elements = []; _ } -> true | _ -> false)

  let test_parse_binary_tuple () =
    let term = parse "(1, 2)" in
    Alcotest.(check bool)
      "is Tuple [Int 1; Int 2]" true
      (match term with
      | Tuple { elements = [ Int 1; Int 2 ]; _ } -> true
      | _ -> false)

  let test_parse_ternary_tuple () =
    let term = parse "(1, 2, 3)" in
    Alcotest.(check bool)
      "is Tuple [Int 1; Int 2; Int 3]" true
      (match term with
      | Tuple { elements = [ Int 1; Int 2; Int 3 ]; _ } -> true
      | _ -> false)

  let test_parse_tuple_projection () =
    let term = parse "x.0" in
    Alcotest.(check bool)
      "is TupleProj" true
      (match term with TupleProj { index = 0; _ } -> true | _ -> false)

  let test_parse_tuple_projection_1 () =
    let term = parse "t.1" in
    Alcotest.(check bool)
      "is TupleProj index 1" true
      (match term with TupleProj { index = 1; _ } -> true | _ -> false)

  let test_parse_tuple_type () =
    let term = parse "fn (x : Int * Bool) -> x" in
    Alcotest.(check bool)
      "param_ty is TTuple" true
      (match term with
      | Abs { param_ty = Ohml.Ty.TTuple [ Ohml.Ty.TInt; Ohml.Ty.TBool ]; _ } ->
          true
      | _ -> false)

  let test_parse_ternary_tuple_type () =
    let term = parse "fn (x : Int * Bool * Int) -> x" in
    Alcotest.(check bool)
      "param_ty is TTuple [Int; Bool; Int]" true
      (match term with
      | Abs
          {
            param_ty =
              Ohml.Ty.TTuple [ Ohml.Ty.TInt; Ohml.Ty.TBool; Ohml.Ty.TInt ];
            _;
          } ->
          true
      | _ -> false)

  let test_parse_unit_type () =
    let term = parse "fn (x : Unit) -> x" in
    Alcotest.(check bool)
      "param_ty is TTuple []" true
      (match term with
      | Abs { param_ty = Ohml.Ty.TTuple []; _ } -> true
      | _ -> false)

  let test_parse_pattern_in_lambda () =
    let term = parse "fn ((x, y) : Int * Int) -> x" in
    Alcotest.(check bool)
      "param is PatTuple" true
      (match term with
      | Abs { param = PatTuple [ PatVar "x"; PatVar "y" ]; _ } -> true
      | _ -> false)

  let test_parse_pattern_in_let () =
    let term = parse "let (a, b) = (1, 2) in a" in
    Alcotest.(check bool)
      "pat is PatTuple" true
      (match term with Let { pat = PatTuple _; _ } -> true | _ -> false)

  let test_parse_wildcard_pattern () =
    let term = parse "fn (_ : Int) -> 42" in
    Alcotest.(check bool)
      "param is PatWildcard" true
      (match term with Abs { param = PatWildcard; _ } -> true | _ -> false)

  let test_parse_nested_pattern () =
    let term = parse "fn (((a, b), c) : (Int * Int) * Int) -> a" in
    Alcotest.(check bool)
      "param is nested PatTuple" true
      (match term with
      | Abs
          {
            param = PatTuple [ PatTuple [ PatVar "a"; PatVar "b" ]; PatVar "c" ];
            _;
          } ->
          true
      | _ -> false)

  let test_parse_unit_pattern () =
    let term = parse "fn (() : Unit) -> 42" in
    Alcotest.(check bool)
      "param is PatTuple []" true
      (match term with Abs { param = PatTuple []; _ } -> true | _ -> false)

  let test_projection_binds_tighter_than_application () =
    let term = parse "f x.0" in
    Alcotest.(check bool)
      "projection before application" true
      (match term with
      | App { arg = TupleProj { index = 0; _ }; _ } -> true
      | _ -> false)

  let test_chained_projection () =
    let term = parse "x.0.1" in
    Alcotest.(check bool)
      "chained projection" true
      (match term with
      | TupleProj { tuple = TupleProj { index = 0; _ }; index = 1; _ } -> true
      | _ -> false)

  let suite =
    [
      Alcotest.test_case "parse unit value" `Quick test_parse_unit_value;
      Alcotest.test_case "parse binary tuple" `Quick test_parse_binary_tuple;
      Alcotest.test_case "parse ternary tuple" `Quick test_parse_ternary_tuple;
      Alcotest.test_case "parse tuple projection" `Quick
        test_parse_tuple_projection;
      Alcotest.test_case "parse tuple projection .1" `Quick
        test_parse_tuple_projection_1;
      Alcotest.test_case "parse tuple type" `Quick test_parse_tuple_type;
      Alcotest.test_case "parse ternary tuple type" `Quick
        test_parse_ternary_tuple_type;
      Alcotest.test_case "parse Unit type" `Quick test_parse_unit_type;
      Alcotest.test_case "parse pattern in lambda" `Quick
        test_parse_pattern_in_lambda;
      Alcotest.test_case "parse pattern in let" `Quick test_parse_pattern_in_let;
      Alcotest.test_case "parse wildcard pattern" `Quick
        test_parse_wildcard_pattern;
      Alcotest.test_case "parse nested pattern" `Quick test_parse_nested_pattern;
      Alcotest.test_case "parse unit pattern" `Quick test_parse_unit_pattern;
      Alcotest.test_case "projection binds tighter than application" `Quick
        test_projection_binds_tighter_than_application;
      Alcotest.test_case "chained projection" `Quick test_chained_projection;
    ]
end

(** {1 Code Type Tests} *)

module TestCodeType = struct
  let test_code_cq_int () =
    match parse_ok "(x : Code q1 Int)" with
    | Ok
        (Ascribe
           {
             ascribed_ty =
               Ohml.Ty.TCode (Ohml.Ty.Transition.Var ("q1", None), Ohml.Ty.TInt);
             _;
           }) ->
        ()
    | _ -> Alcotest.fail "expected Code q1 Int"

  let test_code_qc_bool () =
    match parse_ok "(x : Code c1 Bool)" with
    | Ok
        (Ascribe
           {
             ascribed_ty =
               Ohml.Ty.TCode (Ohml.Ty.Transition.Var ("c1", None), Ohml.Ty.TBool);
             _;
           }) ->
        ()
    | _ -> Alcotest.fail "expected Code c1 Bool"

  let test_code_var_fun () =
    match parse_ok "(x : Code q1 (Int -> Int))" with
    | Ok
        (Ascribe
           {
             ascribed_ty =
               Ohml.Ty.TCode
                 ( Ohml.Ty.Transition.Var ("q1", None),
                   Ohml.Ty.TFun (Ohml.Ty.TInt, Ohml.Ty.TInt) );
             _;
           }) ->
        ()
    | _ -> Alcotest.fail "expected Code q1 (Int -> Int)"

  let test_forall_code () =
    match parse_ok "(x : forall q1@Quantum. Code q1 Int)" with
    | Ok
        (Ascribe
           {
             ascribed_ty =
               Ohml.Ty.TForallTrans
                 ( "q1",
                   Ohml.Ty.Transition.DirQ,
                   Ohml.Ty.Quote,
                   Ohml.Ty.TCode
                     (Ohml.Ty.Transition.Var ("q1", None), Ohml.Ty.TInt) );
             _;
           }) ->
        ()
    | _ -> Alcotest.fail "expected forall q1@Quantum. Code q1 Int"

  let suite =
    [
      Alcotest.test_case "code q1 Int" `Quick test_code_cq_int;
      Alcotest.test_case "code c1 Bool" `Quick test_code_qc_bool;
      Alcotest.test_case "code q1 (Int -> Int)" `Quick test_code_var_fun;
      Alcotest.test_case "forall q1@Quantum. code q1 Int" `Quick
        test_forall_code;
    ]
end

(** {1 Named Staging Tests (P1)} *)

let named_staging_tests =
  [
    Alcotest.test_case "gen q@Quantum parses to TransGen" `Quick (fun () ->
        match Test_lib.Helpers.parse "gen q@Quantum { 1 }" with
        | Ohml.Syntax.Surface.TransGen
            { trans_var = "q"; direction = Ohml.Ty.Transition.DirQ; _ } ->
            ()
        | _ -> Alcotest.fail "expected TransGen DirQ");
    Alcotest.test_case "gen c@Classical parses to TransGen" `Quick (fun () ->
        match Test_lib.Helpers.parse "gen c@Classical { 1 }" with
        | Ohml.Syntax.Surface.TransGen
            { trans_var = "c"; direction = Ohml.Ty.Transition.DirC; _ } ->
            ()
        | _ -> Alcotest.fail "expected TransGen DirC");
    Alcotest.test_case "quote with capturing parses to Quote" `Quick (fun () ->
        match
          Test_lib.Helpers.parse "gen q@Quantum { quote q capturing (x) { x } }"
        with
        | Ohml.Syntax.Surface.TransGen
            {
              body =
                Ohml.Syntax.Surface.Quote
                  { trans_var = "q"; capturing = [ "x" ]; _ };
              _;
            } ->
            ()
        | _ -> Alcotest.fail "expected nested Quote with capturing [x]");
    Alcotest.test_case "unquote parses to Unquote" `Quick (fun () ->
        match Test_lib.Helpers.parse "gen q@Quantum { unquote q (x) }" with
        | Ohml.Syntax.Surface.TransGen
            { body = Ohml.Syntax.Surface.Unquote { trans_var = "q"; _ }; _ } ->
            ()
        | _ -> Alcotest.fail "expected nested Unquote");
    Alcotest.test_case "non-empty @[q] parses to TransInst" `Quick (fun () ->
        match Test_lib.Helpers.parse "f @[q]" with
        | Ohml.Syntax.Surface.TransInst { trans_seq = [ _ ]; _ } -> ()
        | _ -> Alcotest.fail "expected TransInst with one transition");
  ]

(** {1 Region / Run Syntax Tests (Task 3)} *)

let region_run_tests =
  let open Ohml.Syntax.Surface in
  [
    Alcotest.test_case "run t parses to Run (application form)" `Quick
      (fun () ->
        match Test_lib.Helpers.parse "run t" with
        | Run { code = Var { name = "t" } } -> ()
        | _ -> Alcotest.fail "expected Run { code = Var t }");
    Alcotest.test_case "run { ... } parses to Run (Region ...)" `Quick
      (fun () ->
        match
          Test_lib.Helpers.parse
            "run { init q = arr; m = splice circuit q; meas r = m; r }"
        with
        | Run
            {
              code =
                Region
                  {
                    stmts =
                      [
                        RInit { var = "q"; capturing = None; _ };
                        RSplice
                          {
                            var = "m";
                            circuit = Var { name = "circuit" };
                            reg = Var { name = "q" };
                          };
                        RMeas { var = "r"; capturing = None; _ };
                      ];
                    result = Var { name = "r" };
                  };
            } ->
            ()
        | _ -> Alcotest.fail "expected Run (Region with init/splice/meas)");
    Alcotest.test_case "region { ... } parses to Region" `Quick (fun () ->
        match
          Test_lib.Helpers.parse "region { init q = arr; meas r = q; r }"
        with
        | Region
            {
              stmts =
                [
                  RInit { var = "q"; capturing = None; _ };
                  RMeas { var = "r"; capturing = None; _ };
                ];
              result = Var { name = "r" };
            } ->
            ()
        | _ -> Alcotest.fail "expected Region with init/meas");
    Alcotest.test_case "init capturing override parses to Some [n]" `Quick
      (fun () ->
        match
          Test_lib.Helpers.parse
            "run { init q = arr capturing (n); meas r = q; r }"
        with
        | Run
            {
              code =
                Region
                  {
                    stmts =
                      [
                        RInit { var = "q"; capturing = Some [ "n" ]; _ };
                        RMeas { var = "r"; capturing = None; _ };
                      ];
                    result = Var { name = "r" };
                  };
            } ->
            ()
        | _ -> Alcotest.fail "expected RInit capturing Some [n]");
    (* Task 1: tuple-pattern region statement [(x, y) = e]. *)
    Alcotest.test_case "region { (x, y) = (1, 2); ... } parses to RLetPat"
      `Quick (fun () ->
        match
          Test_lib.Helpers.parse "region { (x, y) = (1, 2); meas m = q; x }"
        with
        | Region
            {
              stmts =
                [
                  RLetPat
                    {
                      pat =
                        Ohml.Syntax.Core.PatTuple
                          [
                            Ohml.Syntax.Core.PatVar "x";
                            Ohml.Syntax.Core.PatVar "y";
                          ];
                      value = Tuple { elements = [ Int 1; Int 2 ] };
                    };
                  RMeas { var = "m"; _ };
                ];
              result = Var { name = "x" };
            } ->
            ()
        | _ -> Alcotest.fail "expected Region with RLetPat (x, y)");
    (* Task 1: a bare tuple is still a valid region *result*. *)
    Alcotest.test_case "region { ...; (a, b) } tuple result still parses" `Quick
      (fun () ->
        match Test_lib.Helpers.parse "region { meas m = q; (m, m) }" with
        | Region
            {
              stmts = [ RMeas { var = "m"; _ } ];
              result =
                Tuple { elements = [ Var { name = "m" }; Var { name = "m" } ] };
            } ->
            ()
        | _ -> Alcotest.fail "expected Region with tuple result");
    (* Task 1: array-headed region result (validated gap on search.ohml). *)
    Alcotest.test_case "region { ...; array_get 0 m } parses (array result)"
      `Quick (fun () ->
        match
          Test_lib.Helpers.parse
            "region { init q = [false]; meas m = q; array_get 0 m }"
        with
        | Region
            {
              stmts = [ RInit { var = "q"; _ }; RMeas { var = "m"; _ } ];
              result = ArrayGet { arr = Var { name = "m" }; idx = Int 0 };
            } ->
            ()
        | _ -> Alcotest.fail "expected Region with array_get result");
    (* Task 1: gate-headed region result. *)
    Alcotest.test_case "region { ...; H 0 q } parses (gate result)" `Quick
      (fun () ->
        match Test_lib.Helpers.parse "region { init q = [false]; H 0 q }" with
        | Region { stmts = [ RInit { var = "q"; _ } ]; result = Gate1 _ } -> ()
        | _ -> Alcotest.fail "expected Region with gate result");
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Parser - Literals", TestLiterals.suite);
    ("Parser - Variables", TestVariables.suite);
    ("Parser - Abstractions", TestAbstractions.suite);
    ("Parser - Applications", TestApplications.suite);
    ("Parser - Let Bindings", TestLetBindings.suite);
    ("Parser - Binary Operations", TestBinaryOps.suite);
    ("Parser - Precedence", TestPrecedence.suite);
    ("Parser - Conditionals", TestConditionals.suite);
    ("Parser - Complex Expressions", TestComplexExpressions.suite);
    ("Parser - Errors", TestErrors.suite);
    ("Parser - String Conversion", TestStringConversion.suite);
    ("Parser - Round-Trip", TestRoundTrip.suite);
    ("Parser - Type Ascription", TestAscription.suite);
    ("Parser - Tuple and Pattern", TestTupleAndPattern.suite);
    ("Parser - Code Type", TestCodeType.suite);
    ("Parser - Named Staging (P1)", named_staging_tests);
    ("Parser - Region / Run (Task 3)", region_run_tests);
  ]
