(** Unit tests for Lexer module *)

open Ohml.Parser (* For token types *)
open Test_lib.Helpers

(** {1 Keyword Tests} *)

module TestKeywords = struct
  (* Table of keyword test cases: (label, input, expected_token) *)
  let keyword_cases =
    [
      ("let", "let", LET);
      ("in", "in", IN);
      ("if", "if", IF);
      ("then", "then", THEN);
      ("else", "else", ELSE);
      ("true", "true", TRUE);
      ("false", "false", FALSE);
      ("fn", "fn", FN);
    ]

  let test_keyword input expected =
    Alcotest.(check bool)
      "keyword matches" true
      (tokenize_single input = expected)

  let suite = test_cases "keywords" test_keyword keyword_cases
end

(** {1 Operator Tests} *)

module TestOperators = struct
  let operator_cases =
    [
      ("plus", "+", PLUS);
      ("minus", "-", MINUS);
      ("times", "*", TIMES);
      ("div", "/", DIV);
      ("eq", "=", EQ);
      ("lt", "<", LT);
      ("le", "<=", LE);
      ("gt", ">", GT);
      ("ge", ">=", GE);
      ("and", "&&", AND);
      ("or", "||", OR);
    ]

  let test_operator input expected =
    Alcotest.(check bool)
      "operator matches" true
      (tokenize_single input = expected)

  let suite = test_cases "operators" test_operator operator_cases
end

(** {1 Delimiter Tests} *)

module TestDelimiters = struct
  let delimiter_cases =
    [
      ("lparen", "(", LPAREN);
      ("rparen", ")", RPAREN);
      ("arrow", "->", ARROW);
      ("dot", ".", DOT);
    ]

  let test_delimiter input expected =
    Alcotest.(check bool)
      "delimiter matches" true
      (tokenize_single input = expected)

  let suite = test_cases "delimiters" test_delimiter delimiter_cases
end

(** {1 Literal and Identifier Tests} *)

module TestLiteralsAndIdents = struct
  let test_integer_single () =
    match tokenize_single "42" with
    | INT n -> Alcotest.(check int) "integer 42" 42 n
    | _ -> Alcotest.fail "expected INT token"

  let test_integer_zero () =
    match tokenize_single "0" with
    | INT n -> Alcotest.(check int) "integer 0" 0 n
    | _ -> Alcotest.fail "expected INT token"

  let test_integer_large () =
    match tokenize_single "123456" with
    | INT n -> Alcotest.(check int) "integer 123456" 123456 n
    | _ -> Alcotest.fail "expected INT token"

  let test_ident_simple () =
    match tokenize_single "x" with
    | IDENT s -> Alcotest.(check string) "ident x" "x" s
    | _ -> Alcotest.fail "expected IDENT token"

  let test_ident_underscore_prefix () =
    (* Note: "_foo" starts with underscore which continues to match ident rule *)
    match tokenize_single "_foo" with
    | IDENT s -> Alcotest.(check string) "ident _foo" "_foo" s
    | _ -> Alcotest.fail "expected IDENT token"

  let test_ident_with_digits () =
    match tokenize_single "var123" with
    | IDENT s -> Alcotest.(check string) "ident var123" "var123" s
    | _ -> Alcotest.fail "expected IDENT token"

  let test_ident_with_underscore () =
    match tokenize_single "my_var" with
    | IDENT s -> Alcotest.(check string) "ident my_var" "my_var" s
    | _ -> Alcotest.fail "expected IDENT token"

  (* [3-1] is INT MINUS INT; the lexer has no negative literals. *)
  let test_minus_not_part_of_integer () =
    match tokenize "3-1" with
    | [ INT 3; MINUS; INT 1; EOF ] -> ()
    | _ -> Alcotest.fail "expected INT 3; MINUS; INT 1; EOF"

  let suite =
    [
      Alcotest.test_case "minus not part of integer" `Quick
        test_minus_not_part_of_integer;
      Alcotest.test_case "integer single" `Quick test_integer_single;
      Alcotest.test_case "integer zero" `Quick test_integer_zero;
      Alcotest.test_case "integer large" `Quick test_integer_large;
      Alcotest.test_case "ident simple" `Quick test_ident_simple;
      Alcotest.test_case "ident underscore prefix" `Quick
        test_ident_underscore_prefix;
      Alcotest.test_case "ident with digits" `Quick test_ident_with_digits;
      Alcotest.test_case "ident with underscore" `Quick
        test_ident_with_underscore;
    ]
end

(** {1 Whitespace Tests} *)

module TestWhitespace = struct
  (* Test that whitespace is properly skipped *)
  let whitespace_cases =
    [
      ("spaces", "1   +   2");
      ("tabs", "1\t+\t2");
      ("newlines", "1\n+\n2");
      ("mixed", " \t\n1 \t\n+ \t\n2 \t\n");
    ]

  let test_whitespace_skipped input _expected =
    let tokens = tokenize input in
    Alcotest.(check int) "three tokens plus EOF" 4 (List.length tokens)

  let suite =
    test_cases "whitespace" test_whitespace_skipped
      (List.map (fun (label, input) -> (label, input, ())) whitespace_cases)
end

(** {1 Comment Tests} *)

module TestComments = struct
  let test_simple_comment () =
    let tokens = tokenize "1 (* comment *) + 2" in
    Alcotest.(check int) "three tokens plus EOF" 4 (List.length tokens)

  let test_nested_comment () =
    let tokens = tokenize "1 (* outer (* inner *) outer *) + 2" in
    Alcotest.(check int) "three tokens plus EOF" 4 (List.length tokens)

  (* The inner comment close must return to the outer comment without consuming the
     token that follows it. *)
  let test_nested_comment_close_adjacent () =
    let tokens = tokenize "1 + (* (* inner *) *) 2" in
    Alcotest.(check int) "three tokens plus EOF" 4 (List.length tokens)

  let test_nested_comment_hides_tokens () =
    let tokens = tokenize "(* (* inner *) 5 + *) 7" in
    Alcotest.(check int) "one token plus EOF" 2 (List.length tokens)

  let test_comment_with_special_chars () =
    let tokens = tokenize "1 (* +*-/= *) + 2" in
    Alcotest.(check int) "three tokens plus EOF" 4 (List.length tokens)

  let test_unterminated_comment () =
    let lexbuf = Lexing.from_string "1 (* unterminated" in
    Alcotest.check_raises "unterminated comment"
      (Ohml.Lexer.Lexical_error "Unterminated comment") (fun () ->
        ignore (Ohml.Lexer.token lexbuf);
        ignore (Ohml.Lexer.token lexbuf))

  let suite =
    [
      Alcotest.test_case "simple comment" `Quick test_simple_comment;
      Alcotest.test_case "nested comment" `Quick test_nested_comment;
      Alcotest.test_case "nested comment, adjacent closes" `Quick
        test_nested_comment_close_adjacent;
      Alcotest.test_case "nested comment hides tokens" `Quick
        test_nested_comment_hides_tokens;
      Alcotest.test_case "comment with special chars" `Quick
        test_comment_with_special_chars;
      Alcotest.test_case "unterminated comment" `Quick test_unterminated_comment;
    ]
end

(** {1 Tuple Token Tests} *)

module TestTupleTokens = struct
  let test_underscore_token () =
    let tok = tokenize_single "_" in
    Alcotest.(check bool)
      "is UNDERSCORE" true
      (match tok with Ohml.Parser.UNDERSCORE -> true | _ -> false)

  let test_unit_type_token () =
    let tok = tokenize_single "Unit" in
    Alcotest.(check bool)
      "is UNIT_TYPE" true
      (match tok with Ohml.Parser.UNIT_TYPE -> true | _ -> false)

  let suite =
    [
      Alcotest.test_case "underscore token" `Quick test_underscore_token;
      Alcotest.test_case "Unit keyword" `Quick test_unit_type_token;
    ]
end

(** {1 Error Tests} *)

module TestErrors = struct
  let error_cases =
    [
      (* Note: @ is now a valid token, used in gen@Quantum/gen@Classical syntax *)
      ("unexpected #", "#", "Unexpected character: #");
      ("unexpected $", "$", "Unexpected character: $");
    ]

  let test_lexical_error input expected_msg =
    let lexbuf = Lexing.from_string input in
    Alcotest.check_raises ("lexical error: " ^ expected_msg)
      (Ohml.Lexer.Lexical_error expected_msg) (fun () ->
        ignore (Ohml.Lexer.token lexbuf))

  let suite = test_cases "errors" test_lexical_error error_cases
end

(** {1 Complex Expression Tests} *)

module TestComplexExpressions = struct
  (* Test complex expressions produce correct token count *)
  let expression_cases =
    [
      ("arithmetic", "2 + 3 * 4", 6);
      ("let", "let x = 5 in x + 1", 9);
      ("lambda", "fun x -> x + 1", 7);
      ("if", "if true then 1 else 2", 7);
      ("application", "(fun x -> x) 42", 8);
    ]

  let test_expression input expected_count =
    let tokens = tokenize input in
    Alcotest.(check int) "token count" expected_count (List.length tokens)

  let suite = test_cases "complex expressions" test_expression expression_cases
end

(** {1 Fragment Token Tests} *)

module TestFragmentTokens = struct
  let test_lbrace_token () =
    let lexbuf = Lexing.from_string "{" in
    let token = Ohml.Lexer.token lexbuf in
    Alcotest.(check bool) "lbrace token" true (token = Ohml.Parser.LBRACE)

  let test_rbrace_token () =
    let lexbuf = Lexing.from_string "}" in
    let token = Ohml.Lexer.token lexbuf in
    Alcotest.(check bool) "rbrace token" true (token = Ohml.Parser.RBRACE)

  let suite =
    [
      Alcotest.test_case "lbrace token" `Quick test_lbrace_token;
      Alcotest.test_case "rbrace token" `Quick test_rbrace_token;
    ]
end

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Lexer - Keywords", TestKeywords.suite);
    ("Lexer - Operators", TestOperators.suite);
    ("Lexer - Delimiters", TestDelimiters.suite);
    ("Lexer - Literals and Identifiers", TestLiteralsAndIdents.suite);
    ("Lexer - Whitespace", TestWhitespace.suite);
    ("Lexer - Comments", TestComments.suite);
    ("Lexer - Tuple Tokens", TestTupleTokens.suite);
    ("Lexer - Errors", TestErrors.suite);
    ("Lexer - Complex Expressions", TestComplexExpressions.suite);
    ("Lexer - Fragment Tokens", TestFragmentTokens.suite);
  ]
