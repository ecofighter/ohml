(** Shared test programs used across multiple test suites *)

(** {1 Simple Literals} *)

let int_literals =
  [
    ("zero", "0", 0);
    ("positive", "42", 42);
    ("negative", "-5", -5);
    ("large", "1000", 1000);
  ]

let bool_literals = [ ("true", "true"); ("false", "false") ]

(** {1 Arithmetic Operations} *)

let arithmetic =
  [
    ("addition", "1 + 2", 3);
    ("subtraction", "10 - 3", 7);
    ("multiplication", "4 * 5", 20);
    ("division", "20 / 4", 5);
    ("precedence", "2 + 3 * 4", 14);
    ("parentheses", "(2 + 3) * 4", 20);
    ("nested", "((1 + 2) * 3) + (4 * (5 - 1))", 25);
  ]

(** {1 Comparison Operations} *)

let comparisons =
  [
    ("equal true", "5 = 5", true);
    ("equal false", "3 = 7", false);
    ("less than true", "3 < 5", true);
    ("less than false", "5 < 3", false);
    ("less or equal true", "3 <= 3", true);
    ("less or equal false", "5 <= 3", false);
    ("greater than true", "5 > 3", true);
    ("greater than false", "3 > 5", false);
    ("greater or equal true", "5 >= 5", true);
    ("greater or equal false", "3 >= 5", false);
  ]

(** {1 Logical Operations} *)

let logical_ops =
  [
    ("and true true", "true && true", true);
    ("and true false", "true && false", false);
    ("and false true", "false && true", false);
    ("and false false", "false && false", false);
    ("or true true", "true || true", true);
    ("or true false", "true || false", true);
    ("or false true", "false || true", true);
    ("or false false", "false || false", false);
  ]

(** {1 Conditionals} *)

let conditionals =
  [
    ("if true", "if true then 1 else 2", 1);
    ("if false", "if false then 1 else 2", 2);
    ("if with comparison", "if 3 < 5 then 10 else 20", 10);
    ("nested if", "if true then (if false then 1 else 2) else 3", 2);
  ]

(** {1 Let Bindings} *)

let let_bindings =
  [
    ("simple", "let x = 5 in x", 5);
    ("with expr", "let x = 5 in x + 3", 8);
    ("multiple", "let x = 5 in let y = 3 in x + y", 8);
    ("nested value", "let x = let y = 5 in y + 1 in x * 2", 12);
    ("shadowing", "let x = 10 in let x = 20 in x", 20);
    ("outer scope", "let x = 5 in let y = x + 1 in y", 6);
  ]

(** {1 Lambda Functions} *)

let lambda_functions =
  [
    ("identity", "(fn (x : Int) -> x) 42", 42);
    ("constant", "(fn (x : Int) -> 10) 5", 10);
    ("arithmetic", "(fn (x : Int) -> x + 1) 41", 42);
    ("multiple ops", "(fn (x : Int) -> x * 2 + 1) 20", 41);
    ("nested lambda", "(fn (x : Int) -> (fn (y : Int) -> x + y) 3) 2", 5);
    ("closure", "let x = 10 in let f = fn (y:Int) -> x + y in f 5", 15);
  ]

(** {1 Recursive Functions} *)

let factorial =
  "\n\
  \  let rec fact : Int -> Int =\n\
  \    fn (n : Int) ->\n\
  \      if n <= 1 then 1\n\
  \      else n * fact (n - 1)\n\
  \  in fact 5\n"

let factorial_tests =
  [
    ( "factorial 0",
      "let rec fact : Int -> Int = fn (n : Int) -> if n <= 1 then 1 else n * \
       fact (n - 1) in fact 0",
      1 );
    ( "factorial 1",
      "let rec fact : Int -> Int = fn (n : Int) -> if n <= 1 then 1 else n * \
       fact (n - 1) in fact 1",
      1 );
    ( "factorial 5",
      "let rec fact : Int -> Int = fn (n : Int) -> if n <= 1 then 1 else n * \
       fact (n - 1) in fact 5",
      120 );
  ]

let fibonacci =
  "\n\
  \  let rec fib : Int -> Int =\n\
  \    fn (n : Int) ->\n\
  \      if n <= 1 then n\n\
  \      else fib (n - 1) + fib (n - 2)\n\
  \  in fib 10\n"

let fibonacci_tests =
  [
    ( "fibonacci 0",
      "let rec fib : Int -> Int = fn (n : Int) -> if n <= 1 then n else fib (n \
       - 1) + fib (n - 2) in fib 0",
      0 );
    ( "fibonacci 1",
      "let rec fib : Int -> Int = fn (n : Int) -> if n <= 1 then n else fib (n \
       - 1) + fib (n - 2) in fib 1",
      1 );
    ( "fibonacci 6",
      "let rec fib : Int -> Int = fn (n : Int) -> if n <= 1 then n else fib (n \
       - 1) + fib (n - 2) in fib 6",
      8 );
  ]

let recursive_tests =
  factorial_tests @ fibonacci_tests
  @ [
      ( "sum to n",
        "let rec sum : Int -> Int = fn (n : Int) -> if n <= 0 then 0 else n + \
         sum (n - 1) in sum 10",
        55 );
    ]

(** {1 Array Operations} *)

let array_operations =
  [
    ("array new", "array_new 5 0");
    ("array get", "let arr = array_new 5 42 in array_get 0 arr");
    ( "array set and get",
      "let arr = array_new 5 0 in let arr2 = array_set 2 42 arr in array_get 2 \
       arr2" );
    ("array length", "let arr = array_new 10 0 in array_length arr");
  ]

let array_literals =
  [
    ("integer array", "[1; 2; 3]");
    ("boolean array", "[true; false; true]");
    ("array literal with ops", "let arr = [1; 2; 3] in array_get 1 arr");
  ]

(** {1 Tuple Operations} *)

let tuple_operations =
  [
    ("tuple construction", "(1, 2)");
    ("tuple with bools", "(true, false)");
    ("tuple mixed", "(42, true)");
    ("fst projection", "(1, true).0");
    ("snd projection", "(1, true).1");
    ("nested tuples", "((1, 2), 3).0.1");
    ("tuple in let", "let p = (10, 20) in p.0 + p.1");
  ]

(** {1 Array Split and Merge Operations} *)

let array_split_merge =
  [
    ("split at 0", "array_split 0 [1; 2; 3]");
    ("split in middle", "array_split 2 [1; 2; 3; 4]");
    ("split at end", "array_split 3 [1; 2; 3]");
    ("merge arrays", "array_merge [1; 2] [3; 4]");
    ("merge single left", "array_merge [1] [2; 3]");
    ("merge single right", "array_merge [1; 2] [3]");
    ( "roundtrip",
      "let p = array_split 2 [1; 2; 3; 4] in array_merge (p.0) (p.1)" );
  ]

(** {1 Higher-Order Functions} *)

let higher_order =
  [
    ( "apply function",
      "let apply = fn (f: Int -> Int) -> fn (x: Int) -> f x in let inc = fn \
       (x: Int) -> x + 1 in apply inc 41",
      42 );
    ( "compose",
      "let compose = fn (f: Int -> Int) -> fn (g: Int -> Int) -> fn (x: Int) \
       -> f (g x) in "
      ^ "let inc = fn (x: Int) -> x + 1 in let double = fn (x: Int) -> x * 2 \
         in " ^ "compose inc double 5",
      11 );
  ]

(** {1 Complex Programs} *)

(** Recursive function with arrays *)
let rec_array_sum =
  "\n\
  \  let rec sum_array : Array Int -> Int -> Int =\n\
  \    fn (arr : Array Int) -> fn (i : Int) ->\n\
  \      if i < 0 then 0\n\
  \      else array_get i arr + sum_array arr (i - 1)\n\
  \  in\n\
  \  let arr = [1; 2; 3; 4; 5] in\n\
  \  sum_array arr 4\n"

(** Array map function *)
let array_map_factorial =
  "\n\
  \  let rec fact : Int -> Int =\n\
  \    fn (n : Int) -> if n <= 1 then 1 else n * fact (n - 1)\n\
  \  in\n\
  \  let arr = [1; 2; 3; 4; 5] in\n\
  \  let a1 = array_set 0 (fact (array_get 0 arr)) (array_new 5 0) in\n\
  \  let a2 = array_set 1 (fact (array_get 1 arr)) a1 in\n\
  \  let a3 = array_set 2 (fact (array_get 2 arr)) a2 in\n\
  \  let a4 = array_set 3 (fact (array_get 3 arr)) a3 in\n\
  \  let a5 = array_set 4 (fact (array_get 4 arr)) a4 in\n\
  \  a5\n"

(** {1 All Test Fixtures Combined} *)

(** All simple test cases (expr, expected_value) *)
let all_simple_tests =
  List.map (fun (name, expr, value) -> (name, expr, `Int value)) int_literals
  @ List.map (fun (name, expr, value) -> (name, expr, `Int value)) arithmetic
  @ List.map (fun (name, expr, value) -> (name, expr, `Bool value)) comparisons
  @ List.map (fun (name, expr, value) -> (name, expr, `Bool value)) logical_ops
  @ List.map (fun (name, expr, value) -> (name, expr, `Int value)) conditionals
  @ List.map (fun (name, expr, value) -> (name, expr, `Int value)) let_bindings
  @ List.map
      (fun (name, expr, value) -> (name, expr, `Int value))
      lambda_functions
  @ List.map
      (fun (name, expr, value) -> (name, expr, `Int value))
      recursive_tests
  @ List.map (fun (name, expr, value) -> (name, expr, `Int value)) higher_order
