(** End-to-end pipeline tests.

    Tests the complete Source -> Lexer -> Parser -> Typing -> Evaluator ->
    Result pipeline for various language features.

    Run with: dune exec test/integration/run.exe *)

open Ohml.Syntax.Core
open Test_lib.Helpers
open Test_lib.Testables

(** {1 Arithmetic Pipeline Tests} *)

let arithmetic_suite =
  [
    Alcotest.test_case "integer literal" `Quick (fun () ->
        Alcotest.(check term) "42" (Int 42) (eval_string "42"));
    Alcotest.test_case "addition" `Quick (fun () ->
        Alcotest.(check term) "1 + 2" (Int 3) (eval_string "1 + 2"));
    Alcotest.test_case "subtraction" `Quick (fun () ->
        Alcotest.(check term) "10 - 3" (Int 7) (eval_string "10 - 3"));
    Alcotest.test_case "multiplication" `Quick (fun () ->
        Alcotest.(check term) "4 * 5" (Int 20) (eval_string "4 * 5"));
    Alcotest.test_case "division" `Quick (fun () ->
        Alcotest.(check term) "20 / 4" (Int 5) (eval_string "20 / 4"));
    Alcotest.test_case "arithmetic precedence" `Quick (fun () ->
        Alcotest.(check term) "(2 + 3) * 4" (Int 20) (eval_string "(2 + 3) * 4"));
    Alcotest.test_case "complex arithmetic" `Quick (fun () ->
        Alcotest.(check term)
          "((1 + 2) * 3) + (4 * (5 - 1))" (Int 25)
          (eval_string "((1 + 2) * 3) + (4 * (5 - 1))"));
    Alcotest.test_case "unary minus" `Quick (fun () ->
        Alcotest.(check term) "-5" (Int (-5)) (eval_string "-5"));
    Alcotest.test_case "unary minus expression" `Quick (fun () ->
        Alcotest.(check term) "-(3 + 4)" (Int (-7)) (eval_string "-(3 + 4)"));
  ]

(** {1 Boolean Pipeline Tests} *)

let boolean_suite =
  [
    Alcotest.test_case "boolean true" `Quick (fun () ->
        Alcotest.(check term) "true" (Bool true) (eval_string "true"));
    Alcotest.test_case "boolean false" `Quick (fun () ->
        Alcotest.(check term) "false" (Bool false) (eval_string "false"));
    Alcotest.test_case "logical and (false)" `Quick (fun () ->
        Alcotest.(check term)
          "true && false" (Bool false)
          (eval_string "true && false"));
    Alcotest.test_case "logical or (true)" `Quick (fun () ->
        Alcotest.(check term)
          "true || false" (Bool true)
          (eval_string "true || false"));
    Alcotest.test_case "not true" `Quick (fun () ->
        Alcotest.(check term) "not true" (Bool false) (eval_string "not true"));
    Alcotest.test_case "not false" `Quick (fun () ->
        Alcotest.(check term) "not false" (Bool true) (eval_string "not false"));
  ]

(** {1 Comparison Pipeline Tests} *)

let comparison_suite =
  [
    Alcotest.test_case "equality (true)" `Quick (fun () ->
        Alcotest.(check term) "5 = 5" (Bool true) (eval_string "5 = 5"));
    Alcotest.test_case "equality (false)" `Quick (fun () ->
        Alcotest.(check term) "5 = 3" (Bool false) (eval_string "5 = 3"));
    Alcotest.test_case "less than (true)" `Quick (fun () ->
        Alcotest.(check term) "3 < 5" (Bool true) (eval_string "3 < 5"));
    Alcotest.test_case "less than (false)" `Quick (fun () ->
        Alcotest.(check term) "5 < 3" (Bool false) (eval_string "5 < 3"));
    Alcotest.test_case "less or equal" `Quick (fun () ->
        Alcotest.(check term) "5 <= 5" (Bool true) (eval_string "5 <= 5"));
    Alcotest.test_case "greater than" `Quick (fun () ->
        Alcotest.(check term) "3 > 5" (Bool false) (eval_string "3 > 5"));
    Alcotest.test_case "greater or equal" `Quick (fun () ->
        Alcotest.(check term) "5 >= 5" (Bool true) (eval_string "5 >= 5"));
  ]

(** {1 Conditional Pipeline Tests} *)

let conditional_suite =
  [
    Alcotest.test_case "if true branch" `Quick (fun () ->
        Alcotest.(check term)
          "if true then 1 else 2" (Int 1)
          (eval_string "if true then 1 else 2"));
    Alcotest.test_case "if false branch" `Quick (fun () ->
        Alcotest.(check term)
          "if false then 1 else 2" (Int 2)
          (eval_string "if false then 1 else 2"));
    Alcotest.test_case "if with condition (true)" `Quick (fun () ->
        Alcotest.(check term)
          "if 5 > 3 then 10 else 20" (Int 10)
          (eval_string "if 5 > 3 then 10 else 20"));
    Alcotest.test_case "nested if" `Quick (fun () ->
        Alcotest.(check term)
          "if true then (if false then 1 else 2) else 3" (Int 2)
          (eval_string "if true then (if false then 1 else 2) else 3"));
  ]

(** {1 Function Pipeline Tests} *)

let function_suite =
  [
    Alcotest.test_case "identity function" `Quick (fun () ->
        Alcotest.(check term)
          "(fn (x : Int) -> x) 42" (Int 42)
          (eval_string "(fn (x : Int) -> x) 42"));
    Alcotest.test_case "constant function" `Quick (fun () ->
        Alcotest.(check term)
          "(fn (x : Int) -> 10) 42" (Int 10)
          (eval_string "(fn (x : Int) -> 10) 42"));
    Alcotest.test_case "lambda with arithmetic" `Quick (fun () ->
        Alcotest.(check term)
          "(fn (x : Int) -> x + 1) 41" (Int 42)
          (eval_string "(fn (x : Int) -> x + 1) 41"));
    Alcotest.test_case "curried application" `Quick (fun () ->
        Alcotest.(check term)
          "(fn (x : Int) -> (fn (y : Int) -> x + y)) 10 5" (Int 15)
          (eval_string "(fn (x : Int) -> (fn (y : Int) -> x + y)) 10 5"));
    Alcotest.test_case "let with function" `Quick (fun () ->
        Alcotest.(check term)
          "let f = fn (x : Int) -> x * 2 in f 21" (Int 42)
          (eval_string "let f = fn (x : Int) -> x * 2 in f 21"));
    Alcotest.test_case "higher-order function" `Quick (fun () ->
        Alcotest.(check term)
          "(fn (f : Int -> Int) -> f 10) (fn (x : Int) -> x + 32)" (Int 42)
          (eval_string "(fn (f : Int -> Int) -> f 10) (fn (x : Int) -> x + 32)"));
    Alcotest.test_case "closure capturing" `Quick (fun () ->
        Alcotest.(check term)
          "let x = 10 in let f = fn (y:Int) -> x + y in f 5" (Int 15)
          (eval_string "let x = 10 in let f = fn (y:Int) -> x + y in f 5"));
  ]

(** {1 Let Binding Pipeline Tests} *)

let let_suite =
  [
    Alcotest.test_case "simple let binding" `Quick (fun () ->
        Alcotest.(check term)
          "let x = 5 in x" (Int 5)
          (eval_string "let x = 5 in x"));
    Alcotest.test_case "let with expression" `Quick (fun () ->
        Alcotest.(check term)
          "let x = 5 in x + 3" (Int 8)
          (eval_string "let x = 5 in x + 3"));
    Alcotest.test_case "nested let bindings" `Quick (fun () ->
        Alcotest.(check term)
          "let x = 5 in let y = 3 in x + y" (Int 8)
          (eval_string "let x = 5 in let y = 3 in x + y"));
    Alcotest.test_case "let shadowing" `Quick (fun () ->
        Alcotest.(check term)
          "let x = 10 in let x = 20 in x" (Int 20)
          (eval_string "let x = 10 in let x = 20 in x"));
    Alcotest.test_case "complex let chain" `Quick (fun () ->
        Alcotest.(check term)
          "let x = 5 in let y = x * 2 in y + 10" (Int 20)
          (eval_string "let x = 5 in let y = x * 2 in y + 10"));
  ]

(** {1 Recursive Pipeline Tests} *)

let recursive_suite =
  [
    Alcotest.test_case "factorial 5" `Quick (fun () ->
        Alcotest.(check term)
          "factorial 5" (Int 120)
          (eval_string
             "let rec fact : Int -> Int = fn (n : Int) -> if n <= 1 then 1 \
              else n * fact (n - 1) in fact 5"));
    Alcotest.test_case "factorial 0" `Quick (fun () ->
        Alcotest.(check term)
          "factorial 0" (Int 1)
          (eval_string
             "let rec fact : Int -> Int = fn (n : Int) -> if n <= 1 then 1 \
              else n * fact (n - 1) in fact 0"));
    Alcotest.test_case "fibonacci 6" `Quick (fun () ->
        Alcotest.(check term)
          "fibonacci 6" (Int 8)
          (eval_string
             "let rec fib : Int -> Int = fn (n : Int) -> if n <= 1 then n else \
              fib (n - 1) + fib (n - 2) in fib 6"));
    Alcotest.test_case "fibonacci 10" `Quick (fun () ->
        Alcotest.(check term)
          "fibonacci 10" (Int 55)
          (eval_string
             "let rec fib : Int -> Int = fn (n : Int) -> if n <= 1 then n else \
              fib (n - 1) + fib (n - 2) in fib 10"));
    Alcotest.test_case "sum up to n" `Quick (fun () ->
        Alcotest.(check term)
          "sum 10" (Int 55)
          (eval_string
             "let rec sum : Int -> Int = fn (n : Int) -> if n <= 0 then 0 else \
              n + sum (n - 1) in sum 10"));
    Alcotest.test_case "recursive with inferred type" `Quick (fun () ->
        Alcotest.(check term)
          "factorial 5 (inferred)" (Int 120)
          (eval_string
             "let rec fact = fn (n : Int) -> if n <= 1 then 1 else n * fact (n \
              - 1) in fact 5"));
  ]

(** {1 Array Pipeline Tests} *)

let array_suite =
  [
    Alcotest.test_case "array creation" `Quick (fun () ->
        let result = eval_string "array_new 3 42" in
        match result with
        | ArrayLit { elements; _ } ->
            Alcotest.(check int) "length" 3 (List.length elements)
        | _ -> Alcotest.fail "Expected array");
    Alcotest.test_case "array get" `Quick (fun () ->
        Alcotest.(check term)
          "array_get 0 (array_new 3 42)" (Int 42)
          (eval_string "array_get 0 (array_new 3 42)"));
    Alcotest.test_case "array length" `Quick (fun () ->
        Alcotest.(check term)
          "array_length (array_new 5 0)" (Int 5)
          (eval_string "array_length (array_new 5 0)"));
    Alcotest.test_case "array set and get" `Quick (fun () ->
        Alcotest.(check term)
          "array_get 1 (array_set 1 99 (array_new 3 10))" (Int 99)
          (eval_string "array_get 1 (array_set 1 99 (array_new 3 10))"));
    Alcotest.test_case "integer array literal" `Quick (fun () ->
        let result = eval_string "[1; 2; 3]" in
        match result with
        | ArrayLit { elements; _ } ->
            Alcotest.(check int) "length" 3 (List.length elements)
        | _ -> Alcotest.fail "Expected array");
    Alcotest.test_case "array literal get" `Quick (fun () ->
        Alcotest.(check term)
          "array_get 1 [1; 2; 3]" (Int 2)
          (eval_string "array_get 1 [1; 2; 3]"));
    Alcotest.test_case "empty array with ascription" `Quick (fun () ->
        Alcotest.(check term)
          "([] : Array Int)"
          (ArrayLit { elements = []; ty = None })
          (eval_string "([] : Array Int)"));
    Alcotest.test_case "empty array length" `Quick (fun () ->
        Alcotest.(check term)
          "array_length ([] : Array Int)" (Int 0)
          (eval_string "array_length ([] : Array Int)"));
    Alcotest.test_case "array split" `Quick (fun () ->
        let result = eval_string "array_split 2 [1; 2; 3; 4]" in
        match result with
        | Tuple
            {
              elements =
                [
                  ArrayLit { elements = left; _ };
                  ArrayLit { elements = right; _ };
                ];
              _;
            } ->
            Alcotest.(check int) "left length" 2 (List.length left);
            Alcotest.(check int) "right length" 2 (List.length right)
        | _ -> Alcotest.fail "Expected tuple of arrays");
    Alcotest.test_case "array merge" `Quick (fun () ->
        let result = eval_string "array_merge [1; 2] [3; 4]" in
        match result with
        | ArrayLit { elements; _ } ->
            Alcotest.(check int) "merged length" 4 (List.length elements)
        | _ -> Alcotest.fail "Expected array");
  ]

(** {1 Pair Pipeline Tests} *)

let pair_suite =
  [
    Alcotest.test_case "pair construction" `Quick (fun () ->
        let result = eval_string "(1, 2)" in
        match result with
        | Tuple { elements = [ Int 1; Int 2 ]; _ } -> ()
        | _ -> Alcotest.fail "Expected tuple");
    Alcotest.test_case "fst projection" `Quick (fun () ->
        Alcotest.(check term) "(1, true).0" (Int 1) (eval_string "(1, true).0"));
    Alcotest.test_case "snd projection" `Quick (fun () ->
        Alcotest.(check term)
          "(1, true).1" (Bool true)
          (eval_string "(1, true).1"));
    Alcotest.test_case "tuple in let" `Quick (fun () ->
        Alcotest.(check term)
          "let p = (10, 20) in p.0 + p.1" (Int 30)
          (eval_string "let p = (10, 20) in p.0 + p.1"));
  ]

(** {1 Quantum Deterministic Pipeline Tests} *)

let quantum_deterministic_suite =
  [
    Alcotest.test_case "X gate flips |0> to |1>" `Quick (fun () ->
        Alcotest.(check term)
          "X|0> = |1>"
          (ArrayLit { elements = [ Bool true ]; ty = None })
          (eval_string "run { init q = [false]; q1 = X 0 q; meas m = q1; m }"));
    Alcotest.test_case "X gate flips |1> to |0>" `Quick (fun () ->
        Alcotest.(check term)
          "X|1> = |0>"
          (ArrayLit { elements = [ Bool false ]; ty = None })
          (eval_string "run { init q = [true]; q1 = X 0 q; meas m = q1; m }"));
    Alcotest.test_case "XX identity" `Quick (fun () ->
        Alcotest.(check term)
          "XX|0> = |0>"
          (ArrayLit { elements = [ Bool false ]; ty = None })
          (eval_string
             "run { init q = [false]; q1 = X 0 q; q2 = X 0 q1; meas m = q2; m }"));
    Alcotest.test_case "Z gate preserves |0>" `Quick (fun () ->
        Alcotest.(check term)
          "Z|0> = |0>"
          (ArrayLit { elements = [ Bool false ]; ty = None })
          (eval_string "run { init q = [false]; q1 = Z 0 q; meas m = q1; m }"));
    Alcotest.test_case "Z gate preserves |1>" `Quick (fun () ->
        Alcotest.(check term)
          "Z|1> = |1>"
          (ArrayLit { elements = [ Bool true ]; ty = None })
          (eval_string "run { init q = [true]; q1 = Z 0 q; meas m = q1; m }"));
    Alcotest.test_case "SWAP exchanges qubits" `Quick (fun () ->
        Alcotest.(check term)
          "SWAP|01> = |10>"
          (ArrayLit { elements = [ Bool true; Bool false ]; ty = None })
          (eval_string
             "run { init q = [false; true]; q1 = SWAP 0 1 q; meas m = q1; m }"));
    Alcotest.test_case "CNOT with control=0" `Quick (fun () ->
        Alcotest.(check term)
          "CNOT|00> = |00>"
          (ArrayLit { elements = [ Bool false; Bool false ]; ty = None })
          (eval_string
             "run { init q = [false; false]; q1 = CNOT 1 0 q; meas m = q1; m }"));
    Alcotest.test_case "CNOT with control=1" `Quick (fun () ->
        Alcotest.(check term)
          "CNOT|01> = |11>"
          (ArrayLit { elements = [ Bool true; Bool true ]; ty = None })
          (eval_string
             "run { init q = [false; true]; q1 = CNOT 1 0 q; meas m = q1; m }"));
  ]

(** {1 Modal Pipeline Tests} *)

let modal_suite =
  [
    Alcotest.test_case "quote q creates code value" `Quick (fun () ->
        let result = eval_bigstep "gen qc@Quantum { quote qc { 42 } }" in
        match result with
        | Ohml.Semantics.Eval.VCode (Ohml.Semantics.Eval.Gen _) -> ()
        | _ -> Alcotest.fail "Expected a generator value");
    Alcotest.test_case "quote delays evaluation" `Quick (fun () ->
        (* A Classical quote: a Quantum one cannot hold the division. *)
        let result = eval_bigstep "gen cc@Classical { quote cc { 1 / 0 } }" in
        match result with
        | Ohml.Semantics.Eval.VCode (Ohml.Semantics.Eval.Gen _) -> ()
        | _ -> Alcotest.fail "Expected a generator value");
    (* NOTE: With typed transition variables, quote/unquote require gen scope.
       Tests below verify quote/unquote roundtrip via dispatch at Classical. *)
    Alcotest.test_case "quote/unquote roundtrip at Classical" `Quick (fun () ->
        (* surface program: dispatch (gen c1 in quote c1 (unquote c1 (quote c1 42))) *)
        let roundtrip_term =
          Dispatch
            {
              ty = None;
              code =
                TransGen
                  {
                    trans_var = "c1";
                    direction = Ohml.Ty.Transition.DirC;
                    ty = None;
                    body =
                      Quote
                        {
                          trans_var = "c1";
                          capturing = Some [];
                          ty = None;
                          body =
                            Unquote
                              {
                                trans_var = "c1";
                                ty = None;
                                code =
                                  Quote
                                    {
                                      trans_var = "c1";
                                      capturing = Some [];
                                      body = Int 42;
                                      ty = None;
                                    };
                              };
                        };
                  };
            }
        in
        Alcotest.(check term)
          "unquote c1 (quote c1 42) = 42" (Int 42)
          (Ohml.Semantics.Eval.value_to_term (eval_core_bigstep roundtrip_term)));
    Alcotest.test_case "unquote function at Classical" `Quick (fun () ->
        (* Test unquoting a function via run + @[] *)
        Alcotest.(check term)
          "unquote function" (Int 11)
          (eval_string
             {|
             run {
               code = gen cc@Classical { quote cc { fn (x:Int) -> x + 1 } };
               f = (code @[]);
               result = f 10;
               result
             }
             |}));
    Alcotest.test_case "internal scoping in quote" `Quick (fun () ->
        (* Test closure capture works correctly in quoted code *)
        Alcotest.(check term)
          "internal scoping" (Int 15)
          (eval_string
             {|
             run {
               code = gen cc@Classical { quote cc { let x = 10 in fn (y : Int) -> x + y } };
               f = (code @[]);
               result = f 5;
               result
             }
             |}));
  ]

(** {1 Transition Polymorphism Pipeline Tests} *)

let trans_poly_suite =
  [
    Alcotest.test_case "gen creates poly value" `Quick (fun () ->
        let result = eval_bigstep "gen qc@Quantum { quote qc { 42 } }" in
        match result with
        | Ohml.Semantics.Eval.VCode (Ohml.Semantics.Eval.Gen _) -> ()
        | _ -> Alcotest.fail "Expected a generator value");
    Alcotest.test_case "transinst instantiates" `Quick (fun () ->
        (* surface program: gen q2 in (gen q1 in quote q1 42) @[q2] *)
        let term =
          TransGen
            {
              trans_var = "q2";
              direction = Ohml.Ty.Transition.DirQ;
              ty = None;
              body =
                TransInst
                  {
                    ty = None;
                    expr =
                      TransGen
                        {
                          trans_var = "q1";
                          direction = Ohml.Ty.Transition.DirQ;
                          ty = None;
                          body =
                            Quote
                              {
                                trans_var = "q1";
                                capturing = Some [];
                                body = Int 42;
                                ty = None;
                              };
                        };
                    trans_seq =
                      [
                        Ohml.Ty.Transition.Var
                          ("q2", Some Ohml.Ty.Transition.DirQ);
                      ];
                  };
            }
        in
        match eval_core_bigstep term with
        | Ohml.Semantics.Eval.VCode (Ohml.Semantics.Eval.Gen _) -> ()
        | _ -> Alcotest.fail "Expected a generator value");
    Alcotest.test_case "empty sequence evaluates" `Quick (fun () ->
        (* Empty transition sequence at Classical means identity transition,
           so the code is immediately evaluated *)
        Alcotest.(check term)
          "empty sequence evaluates" (Int 42)
          (eval_string "(region { 42 }) @[]"));
  ]

(** {1 Error Pipeline Tests} *)

let error_suite =
  [
    Alcotest.test_case "division by zero" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_runtime_error "10 / 0"));
    Alcotest.test_case "array out of bounds" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_runtime_error "array_get 10 (array_new 3 42)"));
    Alcotest.test_case "array negative index" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_runtime_error "array_get (0 - 1) (array_new 3 42)"));
    Alcotest.test_case "array negative size" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_runtime_error "array_new (0 - 1) 42"));
    Alcotest.test_case "type error: applying non-function" `Quick (fun () ->
        Alcotest.(check bool) "should error" true (should_type_error "42 10"));
    Alcotest.test_case "type error: arithmetic on booleans" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "true + false"));
    Alcotest.test_case "type error: let annotation mismatch" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let x : Bool = 5 in x"));
    Alcotest.test_case "type error: cross-stage reference" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let x = 10 in gen qc@Quantum { quote qc { x } }"));
    Alcotest.test_case "type error: unbound transition variable in quote" `Quick
      (fun () ->
        (* surface program: quote q1 42 *)
        Alcotest.(check bool)
          "should error" true
          (should_type_error_term
             (Quote
                {
                  trans_var = "q1";
                  capturing = Some [];
                  body = Int 42;
                  ty = None;
                })));
    Alcotest.test_case "quote/unquote roundtrip via dispatch" `Quick (fun () ->
        (* surface program: dispatch (gen c1 in quote c1 (unquote c1 (quote c1 42))) *)
        let roundtrip_term =
          Dispatch
            {
              ty = None;
              code =
                TransGen
                  {
                    trans_var = "c1";
                    direction = Ohml.Ty.Transition.DirC;
                    ty = None;
                    body =
                      Quote
                        {
                          trans_var = "c1";
                          capturing = Some [];
                          ty = None;
                          body =
                            Unquote
                              {
                                trans_var = "c1";
                                ty = None;
                                code =
                                  Quote
                                    {
                                      trans_var = "c1";
                                      capturing = Some [];
                                      body = Int 42;
                                      ty = None;
                                    };
                              };
                        };
                  };
            }
        in
        Alcotest.(check term)
          "dispatch roundtrip = 42" (Int 42)
          (Ohml.Semantics.Eval.value_to_term (eval_core_bigstep roundtrip_term)));
  ]

(** {1 Exported Test Suites} *)

let suites =
  [
    ("Pipeline: Arithmetic", arithmetic_suite);
    ("Pipeline: Booleans", boolean_suite);
    ("Pipeline: Comparisons", comparison_suite);
    ("Pipeline: Conditionals", conditional_suite);
    ("Pipeline: Functions", function_suite);
    ("Pipeline: Let Bindings", let_suite);
    ("Pipeline: Recursion", recursive_suite);
    ("Pipeline: Arrays", array_suite);
    ("Pipeline: Pairs", pair_suite);
    ("Pipeline: Quantum Deterministic", quantum_deterministic_suite);
    ("Pipeline: Modal", modal_suite);
    ("Pipeline: Transition Polymorphism", trans_poly_suite);
    ("Pipeline: Errors", error_suite);
  ]
