(** Unit tests for Typing module (lib/typing.ml).

    Tests type inference and elaboration:
    - Type inference for all term forms
    - Type error detection
    - World tracking
    - Elaboration with type annotations *)

open! Base
open Test_lib.Helpers
module Testables = Test_lib.Testables
module Core = Ohml.Syntax.Core

(** Fails unless elaborating [src] raises a type error whose message contains
    [substring], so a test expecting one specific rejection cannot pass on an
    unrelated one. *)
let check_type_error_mentions substring src =
  match parse_and_elaborate src with
  | _ -> Alcotest.fail "expected a type error, but the program was accepted"
  | exception Ohml.Typing.Error.Type_error e ->
      let msg = Ohml.Typing.Error.to_string e in
      if not (String.is_substring msg ~substring) then
        Alcotest.failf "wrong type error: %s (expected one mentioning %S)" msg
          substring

(** The message a let-init or let-meas on a classifier that its gen did not bind
    as a crossing is rejected with. *)
let quote_classifier_crossing ~construct name =
  Printf.sprintf
    "Cannot use %s %s: it is a quote classifier (a let-init or let-meas must \
     be the body of the gen that binds its classifier)"
    construct name

let rejects_term_exactly expected term =
  match elaborate_term term with
  | _ -> Alcotest.fail "expected a type error, but the term was accepted"
  | exception Ohml.Typing.Error.Type_error e ->
      Alcotest.(check string)
        "type error" expected
        (Ohml.Typing.Error.to_string e)

(** {1 Type Inference Tests} *)

let type_inference_tests =
  [
    Alcotest.test_case "int literal" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "42" in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "bool literal" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "true" in
        Alcotest.(check Testables.ty) "type is Bool" Ohml.Ty.TBool result_ty);
    Alcotest.test_case "arithmetic" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "1 + 2" in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "comparison" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "1 < 2" in
        Alcotest.(check Testables.ty) "type is Bool" Ohml.Ty.TBool result_ty);
    Alcotest.test_case "lambda" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "fn (x : Int) -> x + 1" in
        Alcotest.(check Testables.ty)
          "type is Int -> Int"
          (Ohml.Ty.TFun (Ohml.Ty.TInt, Ohml.Ty.TInt))
          result_ty);
    Alcotest.test_case "array literal" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "[1; 2; 3]" in
        Alcotest.(check Testables.ty)
          "type is Array Int" (Ohml.Ty.TArray Ohml.Ty.TInt) result_ty);
  ]

(** {1 Type Error Tests} *)

let type_error_tests =
  [
    Alcotest.test_case "arithmetic on booleans" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "true + false"));
    Alcotest.test_case "applying non-function" `Quick (fun () ->
        Alcotest.(check bool) "should error" true (should_type_error "42 10"));
    Alcotest.test_case "if branches type mismatch" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "if true then 1 else false"));
    Alcotest.test_case "let type annotation mismatch" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let x : Bool = 5 in x"));
    Alcotest.test_case "array get on non-array" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "array_get 0 42"));
    Alcotest.test_case "unbound variable" `Quick (fun () ->
        Alcotest.(check bool) "should error" true (should_type_error "x + 1"));
  ]

(** {1 Complex Expressions Tests} *)

let complex_tests =
  [
    (* New semantics: let-init returns ⊳CQ τ, let-meas returns ⊳QC τ *)
    Alcotest.test_case "let-init returns code type" `Quick (fun () ->
        (* Direct Core for: let-init q = [false] in q *)
        let q = Ohml.Fresh.fresh "q" in
        let term =
          Core.TransGen
            {
              trans_var = q;
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.LetInit
                  {
                    trans_var = q;
                    var = "x";
                    var_ty = None;
                    init_state =
                      Core.ArrayLit
                        { elements = [ Core.Bool false ]; ty = None };
                    capturing = Some [];
                    body = Core.Var { name = "x"; ty = None };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        (* let-init now wraps result in ⊳Q (fresh name from Fresh.fresh "q") *)
        match result_ty with
        | Ohml.Ty.TForallTrans
            ( _,
              Ohml.Ty.Transition.DirQ,
              _,
              Ohml.Ty.TCode
                ( Ohml.Ty.Transition.Var (_, Some Ohml.Ty.Transition.DirQ),
                  Ohml.Ty.TQubits ) ) ->
            ()
        | _ ->
            Alcotest.fail
              (Printf.sprintf "Expected forall cq. ⊳_@Q Qubits, got %s"
                 (Ohml.Ty.string_of result_ty)));
    Alcotest.test_case "let-init/let-meas returns nested code" `Quick (fun () ->
        (* Direct Core for: let-init q = [false] in let-meas m = q in m *)
        let q = Ohml.Fresh.fresh "q" in
        let c = Ohml.Fresh.fresh "c" in
        let term =
          Core.TransGen
            {
              trans_var = q;
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.LetInit
                  {
                    trans_var = q;
                    var = "x";
                    var_ty = None;
                    init_state =
                      Core.ArrayLit
                        { elements = [ Core.Bool false ]; ty = None };
                    capturing = Some [];
                    body =
                      Core.TransGen
                        {
                          trans_var = c;
                          direction = Ohml.Ty.Transition.DirC;
                          body =
                            Core.LetMeas
                              {
                                trans_var = c;
                                var = "m";
                                var_ty = None;
                                quantum_val = Core.Var { name = "x"; ty = None };
                                capturing = Some [];
                                body = Core.Var { name = "m"; ty = None };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        (* gen q wraps: ∀q. ⊳q (∀c. ⊳c (Array Bool)) *)
        match result_ty with
        | Ohml.Ty.TForallTrans
            ( _,
              Ohml.Ty.Transition.DirQ,
              _,
              Ohml.Ty.TCode
                ( Ohml.Ty.Transition.Var (_, Some Ohml.Ty.Transition.DirQ),
                  Ohml.Ty.TForallTrans
                    ( _,
                      Ohml.Ty.Transition.DirC,
                      _,
                      Ohml.Ty.TCode
                        ( Ohml.Ty.Transition.Var
                            (_, Some Ohml.Ty.Transition.DirC),
                          Ohml.Ty.TArray Ohml.Ty.TBool ) ) ) ) ->
            ()
        | _ ->
            Alcotest.fail
              (Printf.sprintf
                 "Expected ∀q1. ⊳q1 (∀c1. ⊳c1 (Array Bool)), got %s"
                 (Ohml.Ty.string_of result_ty)));
    Alcotest.test_case "function application" `Quick (fun () ->
        let str = "(fn (x : Int) -> x + 1) 5" in
        let _, result_ty, _ = parse_and_elaborate str in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "conditional" `Quick (fun () ->
        let str = "if true then 1 else 2" in
        let _, result_ty, _ = parse_and_elaborate str in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
  ]

(** {1 Tuple Type Tests} *)

let tuple_type_tests =
  [
    Alcotest.test_case "unit value" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "()" in
        Alcotest.(check Testables.ty)
          "type is Unit" (Ohml.Ty.TTuple []) result_ty);
    Alcotest.test_case "binary tuple" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "(1, true)" in
        Alcotest.(check Testables.ty)
          "type is Int * Bool"
          (Ohml.Ty.TTuple [ Ohml.Ty.TInt; Ohml.Ty.TBool ])
          result_ty);
    Alcotest.test_case "tuple projection" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "let t = (1, true) in t.0" in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "tuple projection second" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "let t = (1, true) in t.1" in
        Alcotest.(check Testables.ty) "type is Bool" Ohml.Ty.TBool result_ty);
    Alcotest.test_case "pattern in lambda" `Quick (fun () ->
        let _, result_ty, _ =
          parse_and_elaborate "fn ((x, y) : Int * Bool) -> x"
        in
        Alcotest.(check Testables.ty)
          "type is (Int * Bool) -> Int"
          (Ohml.Ty.TFun
             (Ohml.Ty.TTuple [ Ohml.Ty.TInt; Ohml.Ty.TBool ], Ohml.Ty.TInt))
          result_ty);
    Alcotest.test_case "pattern in let" `Quick (fun () ->
        let _, result_ty, _ =
          parse_and_elaborate "let (a, b) = (1, true) in a"
        in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "multi-arg function" `Quick (fun () ->
        let _, result_ty, _ =
          parse_and_elaborate "fn ((x, y, z) : Int * Int * Int) -> x + y + z"
        in
        Alcotest.(check Testables.ty)
          "type is (Int * Int * Int) -> Int"
          (Ohml.Ty.TFun
             ( Ohml.Ty.TTuple [ Ohml.Ty.TInt; Ohml.Ty.TInt; Ohml.Ty.TInt ],
               Ohml.Ty.TInt ))
          result_ty);
    Alcotest.test_case "wildcard pattern" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "fn (_ : Int) -> 42" in
        Alcotest.(check Testables.ty)
          "type is Int -> Int"
          (Ohml.Ty.TFun (Ohml.Ty.TInt, Ohml.Ty.TInt))
          result_ty);
  ]

(** {1 Tuple Error Tests} *)

let tuple_error_tests =
  [
    Alcotest.test_case "projection out of bounds" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let t = (1, 2) in t.5"));
    Alcotest.test_case "projection on non-tuple" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let x = 42 in x.0"));
    Alcotest.test_case "pattern type mismatch" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let (a, b) = 42 in a"));
    Alcotest.test_case "pattern arity mismatch" `Quick (fun () ->
        Alcotest.(check bool)
          "should error" true
          (should_type_error "let (a, b, c) = (1, 2) in a"));
  ]

(** {1 Duplicate Pattern Variable Tests} *)

let duplicate_in_pattern name =
  Printf.sprintf "Variable %s is bound more than once in a pattern" name

let rejects_source_exactly expected src =
  match parse_and_elaborate src with
  | _ -> Alcotest.fail "expected a type error, but the program was accepted"
  | exception Ohml.Typing.Error.Type_error e ->
      Alcotest.(check string)
        "type error" expected
        (Ohml.Typing.Error.to_string e)

let accepts src () = ignore (parse_and_elaborate src)

let duplicate_pattern_tests =
  [
    Alcotest.test_case "let with a repeated variable" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "x")
          "let (x, x) = (1, true) in x");
    Alcotest.test_case "let with a repeated variable of one type" `Quick
      (fun () ->
        rejects_source_exactly (duplicate_in_pattern "x")
          "let (x, x) = (1, 2) in x");
    Alcotest.test_case "repetition across nesting levels" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "x")
          "let (x, (y, x)) = (1, (2, 3)) in y");
    Alcotest.test_case "annotated let" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "a")
          "let (a, a) : Int * Int = (1, 2) in a");
    Alcotest.test_case "fn parameter" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "x")
          "fn ((x, x) : Int * Int) -> x");
    Alcotest.test_case "let rec parameter" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "a")
          "let rec f : (Int * Int) -> Int = fn ((a, a) : Int * Int) -> a in f \
           (1, 2)");
    Alcotest.test_case "statement of a region, classical part" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "a")
          "run { (a, a) = (1, 2); init q = [false]; meas m = q; m }");
    Alcotest.test_case "statement of a region, quantum part" `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "a")
          "run { init q = [false]; (a, a) = (1, q); meas m = a; m }");
    Alcotest.test_case "the duplicate is reported before the type of the value"
      `Quick (fun () ->
        rejects_source_exactly (duplicate_in_pattern "a") "let (a, a) = 42 in a");
    Alcotest.test_case "wildcards may repeat" `Quick
      (accepts "let (_, _) = (1, 2) in 0");
    Alcotest.test_case "a nested let may rebind the name" `Quick
      (accepts "let (x, y) = (1, 2) in let (y, x) = (x, y) in x");
    Alcotest.test_case "distinct variables in one pattern" `Quick
      (accepts "fn ((x, (y, z)) : Int * (Int * Bool)) -> x + y");
  ]

(** {1 Quote Capturing Tests} *)

let quote_capturing_tests =
  [
    Alcotest.test_case "quote without capturing rejects cross-stage var" `Quick
      (fun () ->
        (* This should fail: len crosses stage boundary without capturing *)
        let code =
          {|gen cc@Classical { quote cc { fn (len : Int) ->
              gen qc@Quantum { quote qc { fn (q : Qubits) -> X len q } }
            } }|}
        in
        check_type_error_mentions
          "Variable len bound at stage [cc@C] cannot be used at stage [cc@C; \
           qc@Q] (cross-stage reference)"
          code);
    Alcotest.test_case "quote with capturing allows cross-stage var" `Quick
      (fun () ->
        (* Category (a): type assertion pattern-matches on explicit name "calpha";
           the named-staging surface (gen/quote) generates a FRESH binder name, so
           the term is built directly in Core to pin the explicit name the assertion
           matches on. *)
        (* This should pass: len is captured at quote qbeta boundary *)
        (* gen calpha in quote calpha (fn (len : Int) ->
               gen qbeta in
                 quote qbeta capturing (len) (fn (q : Qubits) -> X len q)
             ) *)
        let term =
          Core.TransGen
            {
              trans_var = "calpha";
              direction = Ohml.Ty.Transition.DirC;
              body =
                Core.Quote
                  {
                    trans_var = "calpha";
                    capturing = Some [];
                    body =
                      Core.Abs
                        {
                          param = Core.PatVar "len";
                          param_ty = Ohml.Ty.TInt;
                          body =
                            Core.TransGen
                              {
                                trans_var = "qbeta";
                                direction = Ohml.Ty.Transition.DirQ;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "qbeta";
                                      capturing = Some [ "len" ];
                                      body =
                                        Core.Abs
                                          {
                                            param = Core.PatVar "q";
                                            param_ty = Ohml.Ty.TQubits;
                                            body =
                                              Core.Gate1
                                                {
                                                  gate = Core.GateX;
                                                  target =
                                                    Core.Var
                                                      {
                                                        name = "len";
                                                        ty = None;
                                                      };
                                                  state =
                                                    Core.Var
                                                      { name = "q"; ty = None };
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
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        (* Should have type: forall calpha@Classical. Code calpha (Int -> forall qbeta@Quantum. Code qbeta (Qubits -> Qubits)) *)
        match result_ty with
        | Ohml.Ty.TForallTrans ("calpha", Ohml.Ty.Transition.DirC, _, _) -> ()
        | _ -> Alcotest.fail "unexpected type");
    Alcotest.test_case
      "quote capturing validates capturable types: a function is not" `Quick
      (fun () ->
        (* Built directly in Core so the message names the explicit classifier
           "calpha". A function never persists, into the classical world
           either. *)
        (* let f = fn (x : Int) -> x in gen calpha in quote calpha capturing (f) 42 *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "f";
              var_ty = None;
              value =
                Core.Abs
                  {
                    param = Core.PatVar "x";
                    param_ty = Ohml.Ty.TInt;
                    body = Core.Var { name = "x"; ty = None };
                    ty = None;
                  };
              body =
                Core.TransGen
                  {
                    trans_var = "calpha";
                    direction = Ohml.Ty.Transition.DirC;
                    body =
                      Core.Quote
                        {
                          trans_var = "calpha";
                          capturing = Some [ "f" ];
                          body = Core.Int 42;
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        rejects_term_exactly
          "Cannot capture variable f of type Int -> Int in quote calpha@C \
           (only Int, Bool, closed code, and arrays and tuples of them can be \
           captured)"
          term);
    Alcotest.test_case "gen QC quote rejects capturing function types" `Quick
      (fun () ->
        (* Built directly in Core so the message names the explicit classifier
           "calpha". A function never persists, into the classical world
           either. *)
        (* let f = fn (x : Int) -> x in gen calpha in quote calpha capturing (f) (f 42) *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "f";
              var_ty = None;
              value =
                Core.Abs
                  {
                    param = Core.PatVar "x";
                    param_ty = Ohml.Ty.TInt;
                    body = Core.Var { name = "x"; ty = None };
                    ty = None;
                  };
              body =
                Core.TransGen
                  {
                    trans_var = "calpha";
                    direction = Ohml.Ty.Transition.DirC;
                    body =
                      Core.Quote
                        {
                          trans_var = "calpha";
                          capturing = Some [ "f" ];
                          body =
                            Core.App
                              {
                                func = Core.Var { name = "f"; ty = None };
                                arg = Core.Int 42;
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        rejects_term_exactly
          "Cannot capture variable f of type Int -> Int in quote calpha@C \
           (only Int, Bool, closed code, and arrays and tuples of them can be \
           captured)"
          term);
    Alcotest.test_case "gen QC quote allows capturing Array Bool" `Quick
      (fun () ->
        (* Category (a): type assertion pattern-matches on explicit name "calpha";
           the named-staging surface (gen/quote) generates a FRESH binder name, so
           the term is built directly in Core to pin the explicit name the assertion
           matches on. *)
        (* let arr = [true; false] in gen calpha in quote calpha capturing (arr) (array_length arr) *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "arr";
              var_ty = None;
              value =
                Core.ArrayLit
                  { elements = [ Core.Bool true; Core.Bool false ]; ty = None };
              body =
                Core.TransGen
                  {
                    trans_var = "calpha";
                    direction = Ohml.Ty.Transition.DirC;
                    body =
                      Core.Quote
                        {
                          trans_var = "calpha";
                          capturing = Some [ "arr" ];
                          body =
                            Core.ArrayLength
                              {
                                arr = Core.Var { name = "arr"; ty = None };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        match result_ty with
        | Ohml.Ty.TForallTrans ("calpha", Ohml.Ty.Transition.DirC, _, _) -> ()
        | _ -> Alcotest.fail "unexpected type");
    Alcotest.test_case "gen QC quote allows capturing tuples" `Quick (fun () ->
        (* Category (a): type assertion pattern-matches on explicit name "calpha";
           the named-staging surface (gen/quote) generates a FRESH binder name, so
           the term is built directly in Core to pin the explicit name the assertion
           matches on. *)
        (* let p = (1, true) in gen calpha in quote calpha capturing (p) p *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "p";
              var_ty = None;
              value =
                Core.Tuple
                  { elements = [ Core.Int 1; Core.Bool true ]; ty = None };
              body =
                Core.TransGen
                  {
                    trans_var = "calpha";
                    direction = Ohml.Ty.Transition.DirC;
                    body =
                      Core.Quote
                        {
                          trans_var = "calpha";
                          capturing = Some [ "p" ];
                          body = Core.Var { name = "p"; ty = None };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        match result_ty with
        | Ohml.Ty.TForallTrans ("calpha", Ohml.Ty.Transition.DirC, _, _) -> ()
        | _ -> Alcotest.fail "unexpected type");
    Alcotest.test_case "gen CQ quote still rejects function types" `Quick
      (fun () ->
        let code =
          {|let f = fn (x : Int) -> x in
              gen qc@Quantum { quote qc capturing (f) { 42 } }|}
        in
        Alcotest.(check bool) "should type error" true (should_type_error code));
    Alcotest.test_case "gen CQ quote still rejects Array types" `Quick
      (fun () ->
        let code =
          {|let arr = [true; false] in
              gen qc@Quantum { quote qc capturing (arr) { 42 } }|}
        in
        Alcotest.(check bool) "should type error" true (should_type_error code));
    Alcotest.test_case "simple quote with capturing Int" `Quick (fun () ->
        (* Category (a): type assertion pattern-matches on explicit name "qbeta";
           the named-staging surface (gen/quote) generates a FRESH binder name, so
           the term is built directly in Core to pin the explicit name the assertion
           matches on. *)
        (* This should pass: capturing an Int *)
        (* let n = 42 in gen qbeta in quote qbeta capturing (n) n *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "n";
              var_ty = None;
              value = Core.Int 42;
              body =
                Core.TransGen
                  {
                    trans_var = "qbeta";
                    direction = Ohml.Ty.Transition.DirQ;
                    body =
                      Core.Quote
                        {
                          trans_var = "qbeta";
                          capturing = Some [ "n" ];
                          body = Core.Var { name = "n"; ty = None };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        match result_ty with
        | Ohml.Ty.TForallTrans
            ( "qbeta",
              Ohml.Ty.Transition.DirQ,
              _,
              Ohml.Ty.TCode (_, Ohml.Ty.TInt) ) ->
            ()
        | _ -> Alcotest.fail "unexpected type");
  ]

(** Tests for constraint map return *)
let constraint_map_tests =
  [
    Alcotest.test_case "elaborate returns constraints" `Quick (fun () ->
        (* Category (a): assertion looks up the constraint map by explicit name
           "qalpha"; the named-staging surface (gen/quote) generates a FRESH binder
           name, so the term is built directly in Core to pin the explicit name the
           lookup keys on. *)
        (* gen qalpha in quote qalpha (fn (q : Qubits) -> q) *)
        let term =
          Core.TransGen
            {
              trans_var = "qalpha";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "qalpha";
                    capturing = Some [];
                    body =
                      Core.Abs
                        {
                          param = Core.PatVar "q";
                          param_ty = Ohml.Ty.TQubits;
                          body = Core.Var { name = "q"; ty = None };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, _, constraints = elaborate_term term in
        (* After elaboration, qalpha should be in constraints with Quantum *)
        Alcotest.(check bool)
          "qalpha bound to Quantum" true
          (match Base.Map.find constraints "qalpha" with
          | Some Ohml.Ty.World.Quantum -> true
          | _ -> false));
    Alcotest.test_case "classical constraint" `Quick (fun () ->
        (* Category (a): assertion looks up the constraint map by explicit name
           "cbeta"; the named-staging surface (gen/quote) generates a FRESH binder
           name, so the term is built directly in Core to pin the explicit name the
           lookup keys on. *)
        (* gen cbeta in quote cbeta 42 *)
        let term =
          Core.TransGen
            {
              trans_var = "cbeta";
              direction = Ohml.Ty.Transition.DirC;
              body =
                Core.Quote
                  {
                    trans_var = "cbeta";
                    capturing = Some [];
                    body = Core.Int 42;
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, _, constraints = elaborate_term term in
        Alcotest.(check bool)
          "cbeta bound to Classical" true
          (match Base.Map.find constraints "cbeta" with
          | Some Ohml.Ty.World.Classical -> true
          | _ -> false));
    Alcotest.test_case "multiple constraints" `Quick (fun () ->
        (* Category (a): assertion looks up the constraint map by explicit names
           "qalpha" and "cbeta"; the named-staging surface (gen/quote) generates
           FRESH binder names, so the term is built directly in Core to pin the
           explicit names the lookups key on. *)
        (* gen qalpha in quote qalpha (fn (q : Qubits) -> gen cbeta in quote cbeta 42).
           cbeta is bound inside the quote, at the stage its quote extends. *)
        let term =
          Core.TransGen
            {
              trans_var = "qalpha";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "qalpha";
                    capturing = Some [];
                    body =
                      Core.Abs
                        {
                          param = Core.PatVar "q";
                          param_ty = Ohml.Ty.TQubits;
                          body =
                            Core.TransGen
                              {
                                trans_var = "cbeta";
                                direction = Ohml.Ty.Transition.DirC;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "cbeta";
                                      capturing = Some [];
                                      body = Core.Int 42;
                                      ty = None;
                                    };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, _, constraints = elaborate_term term in
        Alcotest.(check bool)
          "qalpha bound to Quantum" true
          (match Base.Map.find constraints "qalpha" with
          | Some Ohml.Ty.World.Quantum -> true
          | _ -> false);
        Alcotest.(check bool)
          "cbeta bound to Classical" true
          (match Base.Map.find constraints "cbeta" with
          | Some Ohml.Ty.World.Classical -> true
          | _ -> false));
  ]

(** {1 Concrete Unquote Tests} *)

let concrete_unquote_tests =
  [
    (* q1 is bound by a gen whose body is a quote, so it is a quote classifier
       and the let-init under the unquote is not paired with its gen. *)
    Alcotest.test_case "let-init under an unquote of its quote classifier"
      `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* gen q1 binds q1 in scope, let-init[q1] produces Code(q1, Qubits),
           unquote q1 unwraps it at the correct stage [q1@Q] *)
        (* gen q1 in quote q1 (unquote q1 (let-init[q1] q = [false] in q)) *)
        let term =
          Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "q1";
                    capturing = Some [];
                    body =
                      Core.Unquote
                        {
                          trans_var = "q1";
                          code =
                            Core.LetInit
                              {
                                trans_var = "q1";
                                var = "q";
                                var_ty = None;
                                init_state =
                                  Core.ArrayLit
                                    {
                                      elements = [ Core.Bool false ];
                                      ty = None;
                                    };
                                capturing = Some [];
                                body = Core.Var { name = "q"; ty = None };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        rejects_term_exactly
          (quote_classifier_crossing ~construct:"let-init" "q1")
          term);
    (* c1 is a quote classifier, so the let-meas under its unquote is not
       paired with its gen. *)
    Alcotest.test_case "let-meas under an unquote of its quote classifier"
      `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* Inside a Quantum context (via quote qalpha), push c1 via quote,
           then unquote c1 at stage [qalpha@Q, c1@C] succeeds *)
        (* gen qalpha in quote qalpha (
               fn (q : Qubits) ->
                 gen c1 in quote c1 (unquote c1 (let-meas[c1] m = q in m))
             ) *)
        let term =
          Core.TransGen
            {
              trans_var = "qalpha";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "qalpha";
                    capturing = Some [];
                    body =
                      Core.Abs
                        {
                          param = Core.PatVar "q";
                          param_ty = Ohml.Ty.TQubits;
                          body =
                            Core.TransGen
                              {
                                trans_var = "c1";
                                direction = Ohml.Ty.Transition.DirC;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "c1";
                                      capturing = Some [];
                                      body =
                                        Core.Unquote
                                          {
                                            trans_var = "c1";
                                            code =
                                              Core.LetMeas
                                                {
                                                  trans_var = "c1";
                                                  var = "m";
                                                  var_ty = None;
                                                  quantum_val =
                                                    Core.Var
                                                      { name = "q"; ty = None };
                                                  capturing = Some [];
                                                  body =
                                                    Core.Var
                                                      { name = "m"; ty = None };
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
                    ty = None;
                  };
              ty = None;
            }
        in
        rejects_term_exactly
          (quote_classifier_crossing ~construct:"let-meas" "c1")
          term);
    Alcotest.test_case "unquote CQ in Quantum world fails" `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* Inside Quantum world (stage [qalpha] where qalpha@Q), unquote q2
           should fail because q2 is not the last variable on the stage *)
        (* gen qalpha in quote qalpha (
               gen q2 in unquote q2 (quote q2 (let-init[q2] q = [false] in q))
             ) *)
        let term =
          Core.TransGen
            {
              trans_var = "qalpha";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "qalpha";
                    capturing = Some [];
                    body =
                      Core.TransGen
                        {
                          trans_var = "q2";
                          direction = Ohml.Ty.Transition.DirQ;
                          body =
                            Core.Unquote
                              {
                                trans_var = "q2";
                                code =
                                  Core.Quote
                                    {
                                      trans_var = "q2";
                                      capturing = Some [];
                                      body =
                                        Core.LetInit
                                          {
                                            trans_var = "q2";
                                            var = "q";
                                            var_ty = None;
                                            init_state =
                                              Core.ArrayLit
                                                {
                                                  elements = [ Core.Bool false ];
                                                  ty = None;
                                                };
                                            capturing = Some [];
                                            body =
                                              Core.Var { name = "q"; ty = None };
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
              ty = None;
            }
        in
        Alcotest.(check bool) "should error" true (should_type_error_term term));
    Alcotest.test_case "unquote QC in Classical world fails" `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* At Classical world (stage []), unquote c1 should fail (wrong stage) *)
        (* gen c1 in unquote c1 42 *)
        let term =
          Core.TransGen
            {
              trans_var = "c1";
              direction = Ohml.Ty.Transition.DirC;
              body =
                Core.Unquote { trans_var = "c1"; code = Core.Int 42; ty = None };
              ty = None;
            }
        in
        Alcotest.(check bool) "should error" true (should_type_error_term term));
    Alcotest.test_case "unquote wrong type fails" `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* unquote on non-code type should fail *)
        (* gen q1 in quote q1 (unquote q1 42) *)
        let term =
          Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "q1";
                    capturing = Some [];
                    body =
                      Core.Unquote
                        { trans_var = "q1"; code = Core.Int 42; ty = None };
                    ty = None;
                  };
              ty = None;
            }
        in
        Alcotest.(check bool) "should error" true (should_type_error_term term));
    Alcotest.test_case "unquote unbound variable fails" `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* unquote with unbound transition variable should fail *)
        (* gen q1 in quote q1 (unquote c1 42) *)
        let term =
          Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "q1";
                    capturing = Some [];
                    body =
                      Core.Unquote
                        { trans_var = "c1"; code = Core.Int 42; ty = None };
                    ty = None;
                  };
              ty = None;
            }
        in
        Alcotest.(check bool) "should error" true (should_type_error_term term));
    Alcotest.test_case "nested let-init/let-meas creates nested code type"
      `Quick (fun () ->
        (* Direct Core for: let-init q = [false] in let-meas m = q in m *)
        let q = Ohml.Fresh.fresh "q" in
        let c = Ohml.Fresh.fresh "c" in
        let term =
          Core.TransGen
            {
              trans_var = q;
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.LetInit
                  {
                    trans_var = q;
                    var = "x";
                    var_ty = None;
                    init_state =
                      Core.ArrayLit
                        { elements = [ Core.Bool false ]; ty = None };
                    capturing = Some [];
                    body =
                      Core.TransGen
                        {
                          trans_var = c;
                          direction = Ohml.Ty.Transition.DirC;
                          body =
                            Core.LetMeas
                              {
                                trans_var = c;
                                var = "m";
                                var_ty = None;
                                quantum_val = Core.Var { name = "x"; ty = None };
                                capturing = Some [];
                                body = Core.Var { name = "m"; ty = None };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        (* Result: ∀q. ⊳q (∀c. ⊳c (Array Bool)) *)
        match result_ty with
        | Ohml.Ty.TForallTrans
            ( _,
              Ohml.Ty.Transition.DirQ,
              _,
              Ohml.Ty.TCode
                ( Ohml.Ty.Transition.Var (_, Some Ohml.Ty.Transition.DirQ),
                  Ohml.Ty.TForallTrans
                    ( _,
                      Ohml.Ty.Transition.DirC,
                      _,
                      Ohml.Ty.TCode
                        ( Ohml.Ty.Transition.Var
                            (_, Some Ohml.Ty.Transition.DirC),
                          Ohml.Ty.TArray Ohml.Ty.TBool ) ) ) ) ->
            ()
        | _ ->
            Alcotest.fail
              (Printf.sprintf "Expected nested code type, got %s"
                 (Ohml.Ty.string_of result_ty)));
    (* q2's gen body is a let whose body is a quote, so q2 is a quote
       classifier and the let-init in the let value is not paired. *)
    Alcotest.test_case "let-init bound by a let under a quote-classifier gen"
      `Quick (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* Inside Classical (QC) quote, push q2 via quote, then unquote q2
           at stage [calpha@C, q2@Q] succeeds *)
        (* gen calpha in quote calpha (
               gen q2 in
               let code1 = let-init[q2] q = [false] in q in
               quote q2 (unquote q2 code1)
             ) *)
        let term =
          Core.TransGen
            {
              trans_var = "calpha";
              direction = Ohml.Ty.Transition.DirC;
              body =
                Core.Quote
                  {
                    trans_var = "calpha";
                    capturing = Some [];
                    body =
                      Core.TransGen
                        {
                          trans_var = "q2";
                          direction = Ohml.Ty.Transition.DirQ;
                          body =
                            Core.Let
                              {
                                pat = Core.PatVar "code1";
                                var_ty = None;
                                value =
                                  Core.LetInit
                                    {
                                      trans_var = "q2";
                                      var = "q";
                                      var_ty = None;
                                      init_state =
                                        Core.ArrayLit
                                          {
                                            elements = [ Core.Bool false ];
                                            ty = None;
                                          };
                                      capturing = Some [];
                                      body = Core.Var { name = "q"; ty = None };
                                      ty = None;
                                    };
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "q2";
                                      capturing = Some [];
                                      body =
                                        Core.Unquote
                                          {
                                            trans_var = "q2";
                                            code =
                                              Core.Var
                                                { name = "code1"; ty = None };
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
              ty = None;
            }
        in
        rejects_term_exactly
          (quote_classifier_crossing ~construct:"let-init" "q2")
          term);
    (* c1 is a quote classifier: the let-meas under its unquote is not
       paired with its gen. *)
    Alcotest.test_case
      "let-bound let-meas under an unquote of a quote classifier" `Quick
      (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* Push c1 via quote, then unquote c1 at stage [qalpha@Q, c1@C].
           After unquote, the let body sees Classical world (array_length OK). *)
        (* gen qalpha in quote qalpha (
               fn (q : Qubits) ->
                 gen c1 in
                 quote c1 (
                   let arr = unquote c1 (let-meas[c1] m = q in m) in
                   array_length arr
                 )
             ) *)
        (* let-meas[c1] m = q in m  -- the measurement inside the unquote *)
        let inner_meas =
          Core.LetMeas
            {
              trans_var = "c1";
              var = "m";
              var_ty = None;
              quantum_val = Core.Var { name = "q"; ty = None };
              capturing = Some [];
              body = Core.Var { name = "m"; ty = None };
              ty = None;
            }
        in
        let term =
          Core.TransGen
            {
              trans_var = "qalpha";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.Quote
                  {
                    trans_var = "qalpha";
                    capturing = Some [];
                    body =
                      Core.Abs
                        {
                          param = Core.PatVar "q";
                          param_ty = Ohml.Ty.TQubits;
                          body =
                            Core.TransGen
                              {
                                trans_var = "c1";
                                direction = Ohml.Ty.Transition.DirC;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "c1";
                                      capturing = Some [];
                                      body =
                                        Core.Let
                                          {
                                            pat = Core.PatVar "arr";
                                            var_ty = None;
                                            value =
                                              Core.Unquote
                                                {
                                                  trans_var = "c1";
                                                  code = inner_meas;
                                                  ty = None;
                                                };
                                            body =
                                              Core.ArrayLength
                                                {
                                                  arr =
                                                    Core.Var
                                                      {
                                                        name = "arr";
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
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        rejects_term_exactly
          (quote_classifier_crossing ~construct:"let-meas" "c1")
          term);
    (* q2 is a quote classifier: the let-init under its unquote is not
       paired with its gen. *)
    Alcotest.test_case
      "let-bound let-init under an unquote of a quote classifier" `Quick
      (fun () ->
        (* Category (a): uses unquote which has no sugar equivalent. *)
        (* Push q2 via quote, then unquote q2 at stage [calpha@C, q2@Q].
           After unquote, the let body sees Quantum world (H gate OK). *)
        (* gen calpha in quote calpha (
               fn (x : Int) ->
                 gen q2 in
                 quote q2 (
                   let q = unquote q2 (let-init[q2] q = [false] in q) in
                   H 0 q
                 )
             ) *)
        (* let-init[q2] q = [false] in q  -- the initialization inside the unquote *)
        let inner_init =
          Core.LetInit
            {
              trans_var = "q2";
              var = "q";
              var_ty = None;
              init_state =
                Core.ArrayLit { elements = [ Core.Bool false ]; ty = None };
              capturing = Some [];
              body = Core.Var { name = "q"; ty = None };
              ty = None;
            }
        in
        let term =
          Core.TransGen
            {
              trans_var = "calpha";
              direction = Ohml.Ty.Transition.DirC;
              body =
                Core.Quote
                  {
                    trans_var = "calpha";
                    capturing = Some [];
                    body =
                      Core.Abs
                        {
                          param = Core.PatVar "x";
                          param_ty = Ohml.Ty.TInt;
                          body =
                            Core.TransGen
                              {
                                trans_var = "q2";
                                direction = Ohml.Ty.Transition.DirQ;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "q2";
                                      capturing = Some [];
                                      body =
                                        Core.Let
                                          {
                                            pat = Core.PatVar "q";
                                            var_ty = None;
                                            value =
                                              Core.Unquote
                                                {
                                                  trans_var = "q2";
                                                  code = inner_init;
                                                  ty = None;
                                                };
                                            body =
                                              Core.Gate1
                                                {
                                                  gate = Core.GateH;
                                                  target = Core.Int 0;
                                                  state =
                                                    Core.Var
                                                      { name = "q"; ty = None };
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
                    ty = None;
                  };
              ty = None;
            }
        in
        rejects_term_exactly
          (quote_classifier_crossing ~construct:"let-init" "q2")
          term);
  ]

(** {1 Fragment and Dispatch Tests} *)

let frag_dispatch_tests =
  [
    Alcotest.test_case "frag@Quantum desugars to forall type" `Quick (fun () ->
        let code = "gen qc@Quantum { quote qc { fn (q : Qubits) -> q } }" in
        let _, result_ty, _ = parse_and_elaborate code in
        (* frag@Quantum should produce forall alpha@Quantum. Code[alpha] (Qubits -> Qubits) *)
        match result_ty with
        | Ohml.Ty.TForallTrans
            ( _,
              Ohml.Ty.Transition.DirQ,
              _,
              Ohml.Ty.TCode (_, Ohml.Ty.TFun (_, _)) ) ->
            ()
        | _ ->
            Alcotest.fail
              (Printf.sprintf "expected forall@Quantum Code type, got: %s"
                 (Ohml.Ty.string_of result_ty)));
    Alcotest.test_case "frag@Classical desugars correctly" `Quick (fun () ->
        let code = "gen cc@Classical { quote cc { fn (x : Int) -> x + 1 } }" in
        let _, result_ty, _ = parse_and_elaborate code in
        (* frag@Classical should produce forall alpha@Classical. Code[alpha] (Int -> Int) *)
        match result_ty with
        | Ohml.Ty.TForallTrans
            ( _,
              Ohml.Ty.Transition.DirC,
              _,
              Ohml.Ty.TCode (_, Ohml.Ty.TFun (Ohml.Ty.TInt, Ohml.Ty.TInt)) ) ->
            ()
        | _ ->
            Alcotest.fail
              (Printf.sprintf
                 "expected forall@Classical Code (Int -> Int), got: %s"
                 (Ohml.Ty.string_of result_ty)));
    Alcotest.test_case "invoke types correctly" `Quick (fun () ->
        let code =
          "let f = gen cc@Classical { quote cc { fn (x : Int) -> x + 1 } } in \
           (f @[]) 42"
        in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty)
          "invoke result is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "invoke type error on wrong arg type" `Quick (fun () ->
        let code =
          "let f = gen cc@Classical { quote cc { fn (x : Int) -> x + 1 } } in \
           (f @[]) true"
        in
        Alcotest.(check bool) "should error" true (should_type_error code));
  ]

(** {1 Dispatch Tests} *)

let dispatch_tests =
  [
    Alcotest.test_case "dispatch extracts result from quantum code" `Quick
      (fun () ->
        (* dispatch (gen q1 in let-init[q1] q = [true] in
             gen c1 in let-meas[c1] r = q in r): each crossing is generalised
           where it is entered, so dispatch opens both layers and returns the
           measured array. Built in Core to pin the explicit crossing pairs. *)
        let term =
          Core.Dispatch
            {
              code =
                Core.TransGen
                  {
                    trans_var = "q1";
                    direction = Ohml.Ty.Transition.DirQ;
                    body =
                      Core.LetInit
                        {
                          trans_var = "q1";
                          var = "q";
                          var_ty = None;
                          init_state =
                            Core.ArrayLit
                              { elements = [ Core.Bool true ]; ty = None };
                          capturing = Some [];
                          body =
                            Core.TransGen
                              {
                                trans_var = "c1";
                                direction = Ohml.Ty.Transition.DirC;
                                body =
                                  Core.LetMeas
                                    {
                                      trans_var = "c1";
                                      var = "r";
                                      var_ty = None;
                                      quantum_val =
                                        Core.Var { name = "q"; ty = None };
                                      capturing = Some [];
                                      body = Core.Var { name = "r"; ty = None };
                                      ty = None;
                                    };
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, result_ty, _ = elaborate_term term in
        Alcotest.(check Testables.ty)
          "dispatch returns the measured array" (Ohml.Ty.TArray Ohml.Ty.TBool)
          result_ty);
    Alcotest.test_case "dispatch requires DirC forall at Classical" `Quick
      (fun () ->
        (* dispatch on ∀cq@Q (DirQ) at Classical world should fail *)
        let code =
          "let quantum_code = gen qc@Quantum { quote qc { fn (q: Qubits) -> q \
           } } in run quantum_code"
        in
        Alcotest.(check bool) "should error" true (should_type_error code));
    Alcotest.test_case "dispatch requires code type" `Quick (fun () ->
        (* dispatch on non-forall type should fail *)
        let code = "run 42" in
        Alcotest.(check bool) "should error" true (should_type_error code));
    Alcotest.test_case "dispatch accepts empty transitions (classical)" `Quick
      (fun () ->
        (* dispatch on pure classical fragment without CQ/QC succeeds *)
        let code = "let pure_frag = region { 42 } in run pure_frag" in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty)
          "dispatch with no transitions returns Int" Ohml.Ty.TInt result_ty);
  ]

(** Export test suites for runner *)
let letrec_inference_tests =
  [
    Alcotest.test_case "let rec infers non-Int return type (function)" `Quick
      (fun () ->
        (* let rec returning a function type (not Int) *)
        let code =
          "let rec build_adder = fn (n : Int) ->\n\
          \  if n = 0 then fn (x : Int) -> x\n\
          \  else build_adder (n - 1)\n\
          \ in build_adder 3"
        in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty)
          "type is Int -> Int"
          (Ohml.Ty.TFun (Ohml.Ty.TInt, Ohml.Ty.TInt))
          result_ty);
    Alcotest.test_case "let rec infers Bool return type" `Quick (fun () ->
        let code =
          "let rec is_even = fn (n : Int) ->\n\
          \  if n = 0 then true\n\
          \  else is_even (n - 1)\n\
          \ in is_even 4"
        in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty) "type is Bool" Ohml.Ty.TBool result_ty);
    Alcotest.test_case "let rec with Int return still works" `Quick (fun () ->
        let code =
          "let rec fact = fn (n : Int) ->\n\
          \  if n <= 1 then 1 else n * fact (n - 1)\n\
          \ in fact 5"
        in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "let rec with explicit annotation still works" `Quick
      (fun () ->
        let code =
          "let rec fact : Int -> Int = fn (n : Int) ->\n\
          \  if n <= 1 then 1 else n * fact (n - 1)\n\
          \ in fact 5"
        in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty) "type is Int" Ohml.Ty.TInt result_ty);
    Alcotest.test_case "let rec with tuple return type" `Quick (fun () ->
        let code =
          "let rec build = fn (n : Int) ->\n\
          \  if n = 0 then (0, true)\n\
          \  else build (n - 1)\n\
          \ in build 3"
        in
        let _, result_ty, _ = parse_and_elaborate code in
        Alcotest.(check Testables.ty)
          "type is Int * Bool"
          (Ohml.Ty.TTuple [ Ohml.Ty.TInt; Ohml.Ty.TBool ])
          result_ty);
    Alcotest.test_case
      "unannotated let rec with Code-typed parameter must not raise \
       Invalid_argument"
      `Quick (fun () ->
        (* Unannotated let rec whose parameter annotation mentions a
           classifier (Code q Int) must elaborate (or fail with Type_error),
           never raise Invalid_argument from Transition.direction_of. *)
        let code =
          "gen q@Quantum { let rec f = fn (n : Int) -> fn (c : Code q Int) -> \n\
          \    if n <= 0 then c else f (n - 1) c in f 2 (quote q { 7 }) }"
        in
        match parse_and_elaborate code with
        | _ -> ()
        | exception Ohml.Typing.Error.Type_error _ -> ()
        | exception Invalid_argument msg ->
            Alcotest.failf "raised Invalid_argument %S instead of elaborating"
              msg);
  ]

(** {1 ForallKind (Quote/Crossing) Tests}

    The quantifier of a [gen] is [∀] unless its body is the let-init or let-meas
    of its own classifier, which makes it [∀×]. What the body captures does not
    matter. *)

let forall_kind_tests =
  [
    Alcotest.test_case "TransGen with capturing quote produces ∀" `Quick
      (fun () ->
        (* gen q1 in quote q1 capturing (x) x  where x : Int *)
        let env =
          Ohml.Typing.Context.extend_env_with_type Ohml.Typing.Context.empty_env
            "x" Ohml.Ty.TInt
        in
        let term =
          Ohml.Syntax.Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Ohml.Syntax.Core.Quote
                  {
                    trans_var = "q1";
                    capturing = Some [ "x" ];
                    body = Ohml.Syntax.Core.Var { name = "x"; ty = None };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, ty, _ = Ohml.Typing.Elab.elaborate env term in
        match ty with
        | Ohml.Ty.TForallTrans (_, _, Ohml.Ty.Quote, _) -> ()
        | Ohml.Ty.TForallTrans (_, _, Ohml.Ty.Crossing, _) ->
            Alcotest.fail "Expected ∀ for a TransGen whose body is a quote"
        | _ -> Alcotest.fail ("Unexpected type: " ^ Ohml.Ty.string_of ty));
    Alcotest.test_case "TransGen without capturing produces ∀" `Quick (fun () ->
        (* gen q1 in quote q1 (42)  -- no capturing *)
        let term =
          Ohml.Syntax.Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Ohml.Syntax.Core.Quote
                  {
                    trans_var = "q1";
                    capturing = Some [];
                    body = Ohml.Syntax.Core.Int 42;
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, ty, _ =
          Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env term
        in
        match ty with
        | Ohml.Ty.TForallTrans (_, _, Ohml.Ty.Quote, _) -> ()
        | Ohml.Ty.TForallTrans (_, _, Ohml.Ty.Crossing, _) ->
            Alcotest.fail "Expected ∀ for a TransGen whose body is a quote"
        | _ -> Alcotest.fail ("Unexpected type: " ^ Ohml.Ty.string_of ty));
    Alcotest.test_case "TransGen pairing a let-init produces ∀×" `Quick
      (fun () ->
        let _, ty, _ =
          elaborate_term
            (Core.TransGen
               {
                 trans_var = "q1";
                 direction = Ohml.Ty.Transition.DirQ;
                 body =
                   Core.LetInit
                     {
                       trans_var = "q1";
                       var = "x";
                       var_ty = None;
                       init_state =
                         Core.ArrayLit
                           { elements = [ Core.Bool false ]; ty = None };
                       capturing = Some [];
                       body = Core.Var { name = "x"; ty = None };
                       ty = None;
                     };
                 ty = None;
               })
        in
        match ty with
        | Ohml.Ty.TForallTrans (_, _, Ohml.Ty.Crossing, _) -> ()
        | _ -> Alcotest.fail ("Unexpected type: " ^ Ohml.Ty.string_of ty));
    Alcotest.test_case "capturing generator accepts non-empty instantiation"
      `Quick (fun () ->
        (* Category (a): uses @[q2] explicit trans-instantiation; gen q2 is consumed
           by @[q2], not a quote body. The named-staging surface (gen/quote)
           generates a FRESH binder name, so the term is built directly in Core to
           pin the explicit name. *)
        (* Bind gen result to f, then rename it with f @[q2]: what the quote
           captures does not restrict renaming. *)
        (* let x = 42 in gen q2 in (let f = gen q1 in quote q1 capturing (x) x
             in f @[q2]) *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "x";
              var_ty = None;
              value = Core.Int 42;
              body =
                Core.TransGen
                  {
                    trans_var = "q2";
                    direction = Ohml.Ty.Transition.DirQ;
                    body =
                      Core.Let
                        {
                          pat = Core.PatVar "f";
                          var_ty = None;
                          value =
                            Core.TransGen
                              {
                                trans_var = "q1";
                                direction = Ohml.Ty.Transition.DirQ;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "q1";
                                      capturing = Some [ "x" ];
                                      body = Core.Var { name = "x"; ty = None };
                                      ty = None;
                                    };
                                ty = None;
                              };
                          body =
                            Core.TransInst
                              {
                                expr = Core.Var { name = "f"; ty = None };
                                trans_seq =
                                  [
                                    Ohml.Ty.Transition.Var
                                      ("q2", Some Ohml.Ty.Transition.DirQ);
                                  ];
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, ty, _ = elaborate_term term in
        Alcotest.(check string)
          "renamed into gen q2" "∀q2@Q. ⊳q2@Q Int" (Ohml.Ty.string_of ty));
    Alcotest.test_case "capturing generator accepts empty instantiation" `Quick
      (fun () ->
        (* Category (a): uses @[] on a nested gen/quote expression; the shared
           gen at distance pattern makes a simple sugar rewrite non-trivial. *)
        (* @[] at Quantum world on ∀q1@Q: ends at Quantum, matches @Q *)
        (* let x = 42 in gen q0 in quote q0 ((gen q1 in quote q1 capturing (x)
             x) @[]) *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "x";
              var_ty = None;
              value = Core.Int 42;
              body =
                Core.TransGen
                  {
                    trans_var = "q0";
                    direction = Ohml.Ty.Transition.DirQ;
                    body =
                      Core.Quote
                        {
                          trans_var = "q0";
                          capturing = Some [];
                          body =
                            Core.TransInst
                              {
                                expr =
                                  Core.TransGen
                                    {
                                      trans_var = "q1";
                                      direction = Ohml.Ty.Transition.DirQ;
                                      body =
                                        Core.Quote
                                          {
                                            trans_var = "q1";
                                            capturing = Some [ "x" ];
                                            body =
                                              Core.Var { name = "x"; ty = None };
                                            ty = None;
                                          };
                                      ty = None;
                                    };
                                trans_seq = [];
                                ty = None;
                              };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, ty, _ = elaborate_term term in
        (* Outer gen q0 wraps: ∀q0@Q. ⊳q0 Int *)
        match ty with
        | Ohml.Ty.TForallTrans (_, _, _, Ohml.Ty.TCode (_, Ohml.Ty.TInt)) -> ()
        | _ ->
            Alcotest.fail
              ("Expected ∀q0@Q. ⊳q0 Int, got: " ^ Ohml.Ty.string_of ty));
    Alcotest.test_case
      "generator without capture accepts non-empty instantiation" `Quick
      (fun () ->
        (* Category (a): uses @[q2] explicit trans-instantiation; gen q2 is consumed
           by @[q2], not a quote body. The named-staging surface (gen/quote)
           generates a FRESH binder name, so the term is built directly in Core to
           pin the explicit name. *)
        (* gen q1 produces ∀ (no capturing), then @[q2] should work *)
        (* gen q2 in (gen q1 in quote q1 42) @[q2] *)
        let term =
          Core.TransGen
            {
              trans_var = "q2";
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.TransInst
                  {
                    expr =
                      Core.TransGen
                        {
                          trans_var = "q1";
                          direction = Ohml.Ty.Transition.DirQ;
                          body =
                            Core.Quote
                              {
                                trans_var = "q1";
                                capturing = Some [];
                                body = Core.Int 42;
                                ty = None;
                              };
                          ty = None;
                        };
                    trans_seq =
                      [
                        Ohml.Ty.Transition.Var
                          ("q2", Some Ohml.Ty.Transition.DirQ);
                      ];
                    ty = None;
                  };
              ty = None;
            }
        in
        let _, ty, _ = elaborate_term term in
        (* Should produce ∀q2@Q. ⊳q2 Int *)
        match ty with
        | Ohml.Ty.TForallTrans (_, _, _, Ohml.Ty.TCode (_, Ohml.Ty.TInt)) -> ()
        | _ -> Alcotest.fail ("Unexpected type: " ^ Ohml.Ty.string_of ty));
    (* Kept as a surface string: this test exercises the named-staging path through the parser, not a core-only form. *)
    Alcotest.test_case "delta enables cross-stage var access" `Quick (fun () ->
        (* let x = 42 in gen qc@Quantum { quote qc capturing (x) { x } } *)
        let src =
          "let x = 42 in gen qc@Quantum { quote qc capturing (x) { x } }"
        in
        let term = parse src in
        let _, _, _ =
          Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env
            (Ohml.Syntax.Desugar.desugar term)
        in
        (* Should not raise - x is captured and q1 is in delta *)
        ());
    Alcotest.test_case "missing delta blocks cross-stage var" `Quick (fun () ->
        (* Category (a): exact error message contains "stage [q1@Q]"; the
           named-staging surface (gen/quote) generates a FRESH binder name (e.g.
           q_0), so the term is built directly in Core to pin the explicit name the
           message assertion matches on. *)
        (* let x = 42 in gen q1 in quote q1 x  -- no capturing! *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "x";
              var_ty = None;
              value = Core.Int 42;
              body =
                Core.TransGen
                  {
                    trans_var = "q1";
                    direction = Ohml.Ty.Transition.DirQ;
                    body =
                      Core.Quote
                        {
                          trans_var = "q1";
                          capturing = Some [];
                          body = Core.Var { name = "x"; ty = None };
                          ty = None;
                        };
                    ty = None;
                  };
              ty = None;
            }
        in
        Alcotest.check_raises "cross-stage blocked"
          (Ohml.Typing.Error.Type_error
             (Ohml.Typing.Error.Cross_stage_reference
                { name = "x"; binding_stage = "[]"; use_stage = "[q1@Q]" }))
          (fun () -> ignore (elaborate_term term)));
    Alcotest.test_case
      "let: forall annotation accepts name-mismatched circ binding" `Quick
      (fun () ->
        (* circ generates a fresh binder name (q_N); a forall annotation with a
           different name (q0) must be accepted up to renaming. *)
        let code =
          "let f : forall q0@Quantum. Code q0 (Qubits -> Qubits) = gen \
           qc@Quantum { quote qc { fn (q : Qubits) -> q } } in 0"
        in
        Alcotest.(check bool) "accepted" false (should_type_error code));
    Alcotest.test_case "let: forall annotation accepts a capturing circ binding"
      `Quick (fun () ->
        (* circ with a capturing clause infers ∀ with a fresh name; the forall
           annotation must be accepted (the name is ignored). *)
        let code =
          "let y = 7 in let f : forall qz@Quantum. Code qz Int = gen \
           qc@Quantum { quote qc capturing (y) { y } } in 0"
        in
        Alcotest.(check bool) "accepted" false (should_type_error code));
    Alcotest.test_case "let rec: forall annotation accepts a capturing binding"
      `Quick (fun () ->
        (* The lambda body is a head-capturing circ -> infers
           Int -> ∀q_N@Q. Code q_N Int; the name-mismatched annotation must be
           accepted, and Step-4 re-elaboration must succeed. *)
        let code =
          "let rec go : Int -> (forall qz@Quantum. Code qz Int) = fn (n : Int) \
           -> gen qc@Quantum { quote qc capturing (n) { n } } in 0"
        in
        Alcotest.(check bool) "accepted" false (should_type_error code));
    Alcotest.test_case
      "let rec: a capturing generator result takes a non-empty @[q]" `Quick
      (fun () ->
        (* (go 1) is a ∀ generator whatever its quote captures, so renaming it
           with @[q2] is accepted. The crossing counterpart, where the
           annotation has to be written xforall, is in "Typing - Crossing
           Quantifiers". *)
        let term =
          Core.TransGen
            {
              trans_var = "q2";
              direction = Ohml.Ty.Transition.DirQ;
              ty = None;
              body =
                Core.LetRec
                  {
                    var = "go";
                    var_ty =
                      Some
                        (Ohml.Ty.TFun
                           ( Ohml.Ty.TInt,
                             Ohml.Ty.TForallTrans
                               ( "q",
                                 Ohml.Ty.Transition.DirQ,
                                 Ohml.Ty.Quote,
                                 Ohml.Ty.TCode
                                   ( Ohml.Ty.Transition.Var
                                       ("q", Some Ohml.Ty.Transition.DirQ),
                                     Ohml.Ty.TInt ) ) ));
                    value =
                      Core.Abs
                        {
                          param = Core.PatVar "n";
                          param_ty = Ohml.Ty.TInt;
                          ty = None;
                          body =
                            Core.TransGen
                              {
                                trans_var = "q";
                                direction = Ohml.Ty.Transition.DirQ;
                                ty = None;
                                body =
                                  Core.Quote
                                    {
                                      trans_var = "q";
                                      capturing = Some [ "n" ];
                                      body = Core.Var { name = "n"; ty = None };
                                      ty = None;
                                    };
                              };
                        };
                    body =
                      Core.TransInst
                        {
                          expr =
                            Core.App
                              {
                                func = Core.Var { name = "go"; ty = None };
                                arg = Core.Int 1;
                                ty = None;
                              };
                          trans_seq =
                            [
                              Ohml.Ty.Transition.Var
                                ("q2", Some Ohml.Ty.Transition.DirQ);
                            ];
                          ty = None;
                        };
                    ty = None;
                  };
            }
        in
        let _, ty, _ = elaborate_term term in
        Alcotest.(check string)
          "renamed into gen q2" "∀q2@Q. ⊳q2@Q Int" (Ohml.Ty.string_of ty));
    Alcotest.test_case
      "ascription: forall annotation accepts a capturing circ value" `Quick
      (fun () ->
        let code =
          "let y = 7 in (gen qc@Quantum { quote qc capturing (y) { y } } : \
           forall qz@Quantum. Code qz Int)"
        in
        Alcotest.(check bool) "accepted" false (should_type_error code));
    Alcotest.test_case
      "ascription: a capturing generator takes a non-empty @[q] afterwards"
      `Quick (fun () ->
        (* The ascribed generator is a ∀ whatever its quote captures, so
           renaming it with @[q2] is accepted. The crossing counterpart (the
           ascription keeps the inferred ∀×) is in "Typing - Crossing
           Quantifiers". *)
        let term =
          Core.Let
            {
              pat = Core.PatVar "x";
              var_ty = None;
              value = Core.Int 42;
              body =
                Core.TransGen
                  {
                    trans_var = "q2";
                    direction = Ohml.Ty.Transition.DirQ;
                    ty = None;
                    body =
                      Core.TransInst
                        {
                          expr =
                            Core.Ascribe
                              {
                                expr =
                                  Core.TransGen
                                    {
                                      trans_var = "q1";
                                      direction = Ohml.Ty.Transition.DirQ;
                                      ty = None;
                                      body =
                                        Core.Quote
                                          {
                                            trans_var = "q1";
                                            capturing = Some [ "x" ];
                                            body =
                                              Core.Var { name = "x"; ty = None };
                                            ty = None;
                                          };
                                    };
                                ascribed_ty =
                                  Ohml.Ty.TForallTrans
                                    ( "q1",
                                      Ohml.Ty.Transition.DirQ,
                                      Ohml.Ty.Quote,
                                      Ohml.Ty.TCode
                                        ( Ohml.Ty.Transition.Var
                                            ("q1", Some Ohml.Ty.Transition.DirQ),
                                          Ohml.Ty.TInt ) );
                                ty = None;
                              };
                          trans_seq =
                            [
                              Ohml.Ty.Transition.Var
                                ("q2", Some Ohml.Ty.Transition.DirQ);
                            ];
                          ty = None;
                        };
                  };
              ty = None;
            }
        in
        let _, ty, _ = elaborate_term term in
        Alcotest.(check string)
          "renamed into gen q2" "∀q2@Q. ⊳q2@Q Int" (Ohml.Ty.string_of ty));
    Alcotest.test_case
      "param annotation stays kind-sensitive: forall param rejects a crossing \
       arg"
      `Quick (fun () ->
        (* A forall-annotated parameter must reject a crossing argument at the
           call site (Ty.compat). This guards the scope boundary that parameter
           annotations are NOT made kind-agnostic: a crossing parameter is
           written xforall. *)
        check_type_error_mentions "Type mismatch in application"
          "let h = fn (g : forall q@Quantum. Code q (forall c@Classical. Code \
           c (Array Bool))) -> 0 in h ((region { init x = [true]; meas m = x; \
           m }) @[])");
  ]

(* Use-site Δ persistability (ticket F1: transitive Δ leak).

   Δ grows monotonically through nested crossings, so a capture licensed at an
   outer boundary stays referable at every deeper stage. Each Δ-licensed
   cross-stage USE must therefore be persistable into the world of the use
   site: a classical-entering capture (e.g. a function via frag) must not be
   usable inside a nested quantum region, while remaining usable in a deeper
   classical continuation (tunneling). *)
let delta_persistability_tests =
  [
    Alcotest.test_case "function rejected at quantum use site" `Quick (fun () ->
        (* A function persists into neither world, so the region's inferred
           capture set leaves g out and its use in the quantum part is a
           cross-stage reference. *)
        let code =
          {|let g = fn (x : Int) -> x + 1 in
            run {
              init q = [false];
              meas m = X (g 0) q;
              m }|}
        in
        check_type_error_mentions
          "Variable g bound at stage [] cannot be used at stage" code);
    Alcotest.test_case "tuple Delta-member rejected at quantum use site" `Quick
      (fun () ->
        let code =
          {|let p = (0, true) in
            run {
              init q = [false];
              meas m = X (p.0) q;
              m }|}
        in
        check_type_error_mentions
          "Captured variable p has type Int * Bool, which cannot persist into \
           the Quantum world"
          code);
    Alcotest.test_case "closed classical code tunnels to classical continuation"
      `Quick (fun () ->
        (* g is NOT used inside the quantum region; its use at the deeper
           classical stage [C,Q,C] needs only classical persistability. A
           function would not persist, so the function travels as closed
           classical code and is opened where it is used. *)
        let code =
          {|let g = gen c@Classical { quote c { fn (x : Int) -> x + 1 } } in
            run {
              init q = [false];
              meas m = q;
              r = (g @[]) 5;
              r }|}
        in
        let _, ty, _ = parse_and_elaborate code in
        Alcotest.(check bool)
          "result is Int" true
          (Ohml.Ty.equal ty Ohml.Ty.TInt));
    Alcotest.test_case "Int listed at let-init usable in quantum region" `Quick
      (fun () ->
        let code =
          {|let n = 1 in
            run {
              init q = [false; false];
              meas m = X n q;
              m }|}
        in
        let _, ty, _ = parse_and_elaborate code in
        Alcotest.(check bool)
          "result is Array Bool" true
          (Ohml.Ty.equal ty (Ohml.Ty.TArray Ohml.Ty.TBool)));
    Alcotest.test_case "quantum circ code capturable at let-init" `Quick
      (fun () ->
        let code =
          {|let oracle = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 0 q } } in
            run {
              init qs = [false];
              q2 = splice oracle qs;
              meas m = q2;
              m }|}
        in
        let _, ty, _ = parse_and_elaborate code in
        Alcotest.(check bool)
          "result is Array Bool" true
          (Ohml.Ty.equal ty (Ohml.Ty.TArray Ohml.Ty.TBool)));
    Alcotest.test_case "classical frag code rejected at let-init capture" `Quick
      (fun () ->
        (* A frag-produced value has type forall c. |>_c sigma (classical
           code): the eval engine can only marshal closed quantum code into the
           residual fragment; a classical-code capture would reach the quantum
           side as an unmarshalable closure. Only DirQ (quantum) closed code is
           quantum-persistable, so capturing classical code at let-init is
           rejected. *)
        let code =
          {|let f = gen cc@Classical { quote cc { fn (x : Int) -> x + 1 } } in
            run {
              init q = [false] capturing (f);
              meas m = q;
              m }|}
        in
        Alcotest.(check bool) "should type error" true (should_type_error code));
    Alcotest.test_case "classical frag code rejected at circ capture" `Quick
      (fun () ->
        let code =
          {|let f = gen cc@Classical { quote cc { fn (x : Int) -> x + 1 } } in
            gen qc@Quantum { quote qc capturing (f) { 42 } }|}
        in
        Alcotest.(check bool) "should type error" true (should_type_error code));
    Alcotest.test_case "array Delta-member usable after measurement" `Quick
      (fun () ->
        let code =
          {|let arr = [1; 2; 3] in
            run {
              init q = [false];
              meas m = q;
              bit = array_get 0 arr;
              bit }|}
        in
        let _, ty, _ = parse_and_elaborate code in
        Alcotest.(check bool)
          "result is Int" true
          (Ohml.Ty.equal ty Ohml.Ty.TInt));
    Alcotest.test_case "array Delta-member rejected at quantum use site" `Quick
      (fun () ->
        let code =
          {|let arr = [1; 2; 3] in
            run {
              init q = [false];
              meas m = X (array_get 0 arr) q;
              m }|}
        in
        check_type_error_mentions
          "Array operations only allowed in Classical world, currently in \
           Quantum world"
          code);
    Alcotest.test_case "register escape via Int->Qubits closure rejected" `Quick
      (fun () ->
        (* World-confinement witness: a closure of type Int -> Qubits captures the
           live register [q] at the quantum stage and is persisted across [meas];
           after the crossing [leak 0] would materialise the register at the
           classical stage and [X 0 (leak 0)] gate-operate on it. A function whose
           return type exposes a qubits register in positive position is NOT
           classically persistable, so the capture must be rejected. *)
        let code =
          {|run {
              init q = [true; false];
              leak = fn (i : Int) -> q;
              meas m = q;
              stolen = X 0 (leak 0);
              m }|}
        in
        Alcotest.(check bool) "should type error" true (should_type_error code));
    Alcotest.test_case "register materialisation via closure rejected (no gate)"
      `Quick (fun () ->
        (* The same escape isolated from gate application: merely recovering the
           register classically through the persisted closure must already fail. *)
        let code =
          {|run {
              init q = [true; false];
              leak = fn (i : Int) -> q;
              meas m = q;
              escaped = leak 0;
              m }|}
        in
        Alcotest.(check bool) "should type error" true (should_type_error code));
    (* Gate application at a classical stage must be rejected by the gate's own
       stage-mode premise, before its operands are looked at: here the register
       operand is a quantum-stage variable written inside a classical quote. The
       higher-order form [fn (f : Int -> Qubits) -> X 0 (f 1)] no longer reaches
       the gate: its annotation is not well-formed at a classical stage. *)
    Alcotest.test_case "gate at classical stage rejected" `Quick (fun () ->
        let code =
          "gen q@Quantum { quote q { fn (r : Qubits) -> gen c@Classical { \
           quote c { X 0 r } } } }"
        in
        try
          ignore (parse_and_elaborate code);
          Alcotest.fail "expected a Type_error (gate at classical stage)"
        with Ohml.Typing.Error.Type_error e ->
          let msg = Ohml.Typing.Error.to_string e in
          Alcotest.(check bool)
            "message names the Quantum-world premise" true
            (String.is_substring msg
               ~substring:"Gate applications only allowed in Quantum world"));
    Alcotest.test_case "gate inside quantum stage still accepted" `Quick
      (fun () ->
        let code = "run { init q = [true]; meas m = X 0 q; m }" in
        let _, ty, _ = parse_and_elaborate code in
        Alcotest.(check bool)
          "result is Array Bool" true
          (Ohml.Ty.equal ty (Ohml.Ty.TArray Ohml.Ty.TBool)));
  ]

let elaborate_stages_tests =
  [
    Alcotest.test_case "elaborate_stages: uniq and anf eval agree" `Quick
      (fun () ->
        let ast = Ohml.Syntax.Desugar.desugar (parse "let x = 1 in x + 1") in
        let uniq, anf, _c =
          Ohml.Typing.Elab.elaborate_stages Ohml.Typing.Context.empty_env ast
        in
        let module E = Ohml.Semantics.Eval in
        Alcotest.(check bool)
          "raw and anf eval agree" true
          (E.alpha_equal_value (E.eval E.empty_env uniq)
             (E.eval E.empty_env anf)));
  ]

let compat_orientation_tests =
  let quote_ty =
    Ohml.Ty.TForallTrans
      ("q", Ohml.Ty.Transition.DirQ, Ohml.Ty.Quote, Ohml.Ty.TInt)
  in
  let crossing_ty =
    Ohml.Ty.TForallTrans
      ("q", Ohml.Ty.Transition.DirQ, Ohml.Ty.Crossing, Ohml.Ty.TInt)
  in
  [
    Alcotest.test_case "∀ arg not compat with a ∀× param" `Quick (fun () ->
        Alcotest.(check bool)
          "∀ NOT compat where ∀× expected" false
          (Ohml.Ty.compat crossing_ty quote_ty));
    Alcotest.test_case "∀× arg not compat with a ∀ param" `Quick (fun () ->
        Alcotest.(check bool)
          "∀× NOT compat where ∀ expected" false
          (Ohml.Ty.compat quote_ty crossing_ty));
  ]

let tcode_name_tests =
  [
    Alcotest.test_case "TCode same name compat" `Quick (fun () ->
        let a =
          Ohml.Ty.TCode
            ( Ohml.Ty.Transition.Var ("q", Some Ohml.Ty.Transition.DirQ),
              Ohml.Ty.TInt )
        in
        let b =
          Ohml.Ty.TCode
            ( Ohml.Ty.Transition.Var ("q", Some Ohml.Ty.Transition.DirQ),
              Ohml.Ty.TInt )
        in
        Alcotest.(check bool) "same name compat" true (Ohml.Ty.compat a b));
    Alcotest.test_case "TCode differing names rejected" `Quick (fun () ->
        let a =
          Ohml.Ty.TCode
            ( Ohml.Ty.Transition.Var ("q0", Some Ohml.Ty.Transition.DirQ),
              Ohml.Ty.TInt )
        in
        let b =
          Ohml.Ty.TCode
            ( Ohml.Ty.Transition.Var ("q1", Some Ohml.Ty.Transition.DirQ),
              Ohml.Ty.TInt )
        in
        Alcotest.(check bool)
          "differing names NOT compat" false (Ohml.Ty.compat a b));
  ]

let body_has_capturing_probe_tests =
  [
    (* PROBE A: capturing quote UNDER Abs -> ∀.
       gen q1@Q { fn (idx:Int) -> quote q1 capturing(idx) { idx } } *)
    Alcotest.test_case "Abs-nested capturing quote is ∀" `Quick (fun () ->
        let term =
          Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              ty = None;
              body =
                Core.Abs
                  {
                    param = Core.PatVar "idx";
                    param_ty = Ohml.Ty.TInt;
                    ty = None;
                    body =
                      Core.Quote
                        {
                          trans_var = "q1";
                          capturing = Some [ "idx" ];
                          body = Core.Var { name = "idx"; ty = None };
                          ty = None;
                        };
                  };
            }
        in
        let _, result_ty, _ = elaborate_term term in
        match result_ty with
        | Ohml.Ty.TForallTrans (_, _, kind, _) ->
            Alcotest.(check bool)
              "∀" true
              (Ohml.Ty.equal_forall_kind kind Ohml.Ty.Quote)
        | _ -> Alcotest.fail "expected TForallTrans result");
    (* PROBE B: capturing quote in HEAD position -> also ∀.
       fn (idx:Int) -> gen q1@Q { quote q1 capturing(idx) { idx } } *)
    Alcotest.test_case "head-position capturing quote is ∀" `Quick (fun () ->
        let term =
          Core.Abs
            {
              param = Core.PatVar "idx";
              param_ty = Ohml.Ty.TInt;
              ty = None;
              body =
                Core.TransGen
                  {
                    trans_var = "q1";
                    direction = Ohml.Ty.Transition.DirQ;
                    ty = None;
                    body =
                      Core.Quote
                        {
                          trans_var = "q1";
                          capturing = Some [ "idx" ];
                          body = Core.Var { name = "idx"; ty = None };
                          ty = None;
                        };
                  };
            }
        in
        let _, result_ty, _ = elaborate_term term in
        match result_ty with
        | Ohml.Ty.TFun (_, Ohml.Ty.TForallTrans (_, _, kind, _)) ->
            Alcotest.(check bool)
              "∀" true
              (Ohml.Ty.equal_forall_kind kind Ohml.Ty.Quote)
        | _ -> Alcotest.fail "expected TFun(_, TForallTrans) result");
  ]

(* Capture inference for [None] crossings (Task 2).

   Two facts are load-bearing and observable:

   1. INCLUDE + write-back (positive). A head-position quote with
      capturing=None whose body is free in a persistable [n:Int] infers exactly
      {n}, writes [Some ["n"]] back onto the elaborated Quote node, and the
      generator stays a ∀ (capture does not decide the quantifier).

   2. EXCLUDE (the persistability filter is REQUIRED). Entering Quantum, a
      classically-bound [arr:Array Bool] is NOT quantum-persistable, so inference
      must DROP it from the capture set. Because the filtered set never seeds Δ,
      a body that references [arr] across the quantum boundary is then rejected
      at its use site with the cross-stage reference error -- NOT with the
      "Cannot capture ..." validation error that a [Some [arr]] crossing would
      raise. That distinct failure mode is the witness that the filter excluded
      [arr] (rather than over-capturing it, which would be unsound).

   Built directly as Core to isolate inference from desugar. *)
let infer_capturing_tests =
  [
    Alcotest.test_case
      "None quote infers persistable free var [n:Int]; write-back, still ∀"
      `Quick (fun () ->
        let env =
          Ohml.Typing.Context.extend_env_with_type
            (Ohml.Typing.Context.extend_env_with_type
               Ohml.Typing.Context.empty_env "n" Ohml.Ty.TInt)
            "arr" (Ohml.Ty.TArray Ohml.Ty.TBool)
        in
        (* gen q1@Q { quote q1 capturing=None { n } } -- [arr] in env but not
           free in the body, so inference yields exactly {n}. *)
        let term =
          Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              ty = None;
              body =
                Core.Quote
                  {
                    trans_var = "q1";
                    capturing = None;
                    body = Core.Var { name = "n"; ty = None };
                    ty = None;
                  };
            }
        in
        let elaborated, result_ty, _ = Ohml.Typing.Elab.elaborate env term in
        (* Write-back: the elaborated Quote node carries the inferred [Some ["n"]]. *)
        (match elaborated with
        | Core.TransGen { body = Core.Quote { capturing; _ }; _ } -> (
            match capturing with
            | Some l ->
                Alcotest.(check (list string))
                  "inferred capturing = [n]" [ "n" ] l
            | None -> Alcotest.fail "expected inferred Some capturing, got None"
            )
        | _ -> Alcotest.fail "expected TransGen { body = Quote }");
        match result_ty with
        | Ohml.Ty.TForallTrans (_, _, kind, _) ->
            Alcotest.(check bool)
              "∀ (inferred non-empty)" true
              (Ohml.Ty.equal_forall_kind kind Ohml.Ty.Quote)
        | _ -> Alcotest.fail "expected TForallTrans result");
    Alcotest.test_case
      "None quote EXCLUDES non-persistable [arr:Array Bool] entering Quantum"
      `Quick (fun () ->
        let env =
          Ohml.Typing.Context.extend_env_with_type Ohml.Typing.Context.empty_env
            "arr" (Ohml.Ty.TArray Ohml.Ty.TBool)
        in
        (* gen q1@Q { quote q1 capturing=None { arr } } -- inference drops [arr]
           (Array Bool is not quantum-persistable); the unfiltered [arr] then
           fails the cross-stage Var check, proving it was excluded from the
           inferred capture (not over-captured). *)
        let term =
          Core.TransGen
            {
              trans_var = "q1";
              direction = Ohml.Ty.Transition.DirQ;
              ty = None;
              body =
                Core.Quote
                  {
                    trans_var = "q1";
                    capturing = None;
                    body = Core.Var { name = "arr"; ty = None };
                    ty = None;
                  };
            }
        in
        try
          ignore (Ohml.Typing.Elab.elaborate env term);
          Alcotest.fail "expected a Type_error (arr cannot cross the boundary)"
        with Ohml.Typing.Error.Type_error e ->
          let msg = Ohml.Typing.Error.to_string e in
          let is_cross_stage =
            String.is_substring msg ~substring:"cross-stage reference"
          in
          let is_capture_validation =
            String.is_substring msg ~substring:"Cannot capture"
          in
          Alcotest.(check bool)
            "fails at use site (filter dropped arr), not at capture validation"
            true
            (is_cross_stage && not is_capture_validation));
  ]

let quantum_loop_src =
  {ohml|
let make_circuit = fn (len : Int) ->
  gen q@Quantum {
    let rec build : Int -> Code q Qubits -> Code q Qubits =
      fn (idx : Int) -> fn (qc : Code q Qubits) ->
        if idx = len then qc
        else if idx % 2 = 1 then build (idx+1) (quote q capturing (idx) { X idx (unquote q (qc)) })
        else build (idx+1) qc
    in
    quote q capturing (len) { fn (qreg : Qubits) -> unquote q (build 0 (quote q { qreg })) }
  }
in
let arr = array_new 10 true in
let circuit = make_circuit (array_length arr) in
run {
  init q1 = arr;
  q2 = splice circuit q1;
  meas m = q2;
  m
}
|ohml}

let search_oracle_src =
  {ohml|
let gen_oracle =
  fn (len : Int) ->
    gen q@Quantum {
      if len = 1 then
        quote q { fn (qreg : Qubits) -> CNOT 0 1 qreg }
      else if len = 2 then
        quote q { fn (qreg : Qubits) -> X 2 (X 1 (X 0 (Toffoli 0 1 2 (X 1 (X 0 qreg))))) }
      else
        quote q { fn (qreg : Qubits) -> qreg }
    }
in gen_oracle 1
|ohml}

let canonical_staging_tests =
  [
    Alcotest.test_case "quantum_loop (named staging) elaborates" `Quick
      (fun () ->
        let _, _, _ = parse_and_elaborate quantum_loop_src in
        ());
    Alcotest.test_case "search oracle (named staging) elaborates" `Quick
      (fun () ->
        let _, _, _ = parse_and_elaborate search_oracle_src in
        ());
  ]

let resolve_ty_tests =
  let empty_delta = Base.Map.empty (module Base.String) in
  let qmap = Base.Map.set empty_delta ~key:"g" ~data:Ohml.Ty.Transition.DirQ in
  [
    Alcotest.test_case "forall binder direction wins over reference" `Quick
      (fun () ->
        (* forall qx@Classical. Code qx Bool : inner ref resolves to the
           binder's DirC, regardless of any prior direction on the reference. *)
        let input =
          Ohml.Ty.TForallTrans
            ( "qx",
              Ohml.Ty.Transition.DirC,
              Ohml.Ty.Quote,
              Ohml.Ty.TCode (Ohml.Ty.Transition.Var ("qx", None), Ohml.Ty.TBool)
            )
        in
        let expected =
          Ohml.Ty.TForallTrans
            ( "qx",
              Ohml.Ty.Transition.DirC,
              Ohml.Ty.Quote,
              Ohml.Ty.TCode
                ( Ohml.Ty.Transition.Var ("qx", Some Ohml.Ty.Transition.DirC),
                  Ohml.Ty.TBool ) )
        in
        Alcotest.(check Testables.ty)
          "inner direction = DirC" expected
          (Ohml.Typing.Context.resolve_ty empty_delta input));
    Alcotest.test_case "reference resolves from Delta" `Quick (fun () ->
        let input =
          Ohml.Ty.TCode (Ohml.Ty.Transition.Var ("g", None), Ohml.Ty.TInt)
        in
        let expected =
          Ohml.Ty.TCode
            ( Ohml.Ty.Transition.Var ("g", Some Ohml.Ty.Transition.DirQ),
              Ohml.Ty.TInt )
        in
        Alcotest.(check Testables.ty)
          "g resolves to DirQ" expected
          (Ohml.Typing.Context.resolve_ty qmap input));
    Alcotest.test_case "unbound reference raises" `Quick (fun () ->
        let input =
          Ohml.Ty.TCode (Ohml.Ty.Transition.Var ("zz", None), Ohml.Ty.TBool)
        in
        Alcotest.(check bool)
          "raises Type_error" true
          (try
             let _ = Ohml.Typing.Context.resolve_ty empty_delta input in
             false
           with Ohml.Typing.Error.Type_error _ -> true));
  ]

let resolve_ty_wiring_tests =
  [
    Alcotest.test_case
      "annotation reference resolves to forall binder direction" `Quick
      (fun () ->
        (* Param annotation has a prefix/kind mismatch: name `qx` (prefix q) but
           declared @Classical. After elaboration the inner Code direction must
           follow the binder (DirC), not the prefix (DirQ). *)
        let _, result_ty, _ =
          parse_and_elaborate "fn (x : forall qx@Classical. Code qx Bool) -> x"
        in
        let resolved =
          Ohml.Ty.TForallTrans
            ( "qx",
              Ohml.Ty.Transition.DirC,
              Ohml.Ty.Quote,
              Ohml.Ty.TCode
                ( Ohml.Ty.Transition.Var ("qx", Some Ohml.Ty.Transition.DirC),
                  Ohml.Ty.TBool ) )
        in
        Alcotest.(check Testables.ty)
          "fn type has binder-consistent param/return"
          (Ohml.Ty.TFun (resolved, resolved))
          result_ty);
  ]

let if_branch_kind_join_tests =
  let kind_of ty =
    match ty with
    | Ohml.Ty.TForallTrans (_, _, kind, _) -> Some kind
    | _ -> None
  in
  [
    Alcotest.test_case "if joins a plain then with a capturing else" `Quick
      (fun () ->
        (* Both branches are ∀ generators: capture does not change the
           quantifier, so they join. *)
        let _, result_ty, _ =
          parse_and_elaborate
            "let x = 1 in if true then (gen aa@Classical { quote aa { 2 } }) \
             else (gen bb@Classical { quote bb capturing (x) { x } })"
        in
        match kind_of result_ty with
        | Some kind ->
            Alcotest.(check bool)
              "result kind is ∀" true
              (Ohml.Ty.equal_forall_kind kind Ohml.Ty.Quote)
        | None -> Alcotest.fail "expected TForallTrans result");
    Alcotest.test_case "if joins a capturing then with a plain else" `Quick
      (fun () ->
        let _, result_ty, _ =
          parse_and_elaborate
            "let x = 1 in if true then (gen aa@Classical { quote aa capturing \
             (x) { x } }) else (gen bb@Classical { quote bb { 2 } })"
        in
        match kind_of result_ty with
        | Some kind ->
            Alcotest.(check bool)
              "result kind is ∀" true
              (Ohml.Ty.equal_forall_kind kind Ohml.Ty.Quote)
        | None -> Alcotest.fail "expected TForallTrans result");
  ]

let free_classifier_name_tests =
  [
    Alcotest.test_case "free (non-q/c) classifier name in forall annotation"
      `Quick (fun () ->
        let _, result_ty, _ =
          parse_and_elaborate
            "fn (x : forall alpha@Quantum. Code alpha Bool) -> x"
        in
        let resolved =
          Ohml.Ty.TForallTrans
            ( "alpha",
              Ohml.Ty.Transition.DirQ,
              Ohml.Ty.Quote,
              Ohml.Ty.TCode
                ( Ohml.Ty.Transition.Var ("alpha", Some Ohml.Ty.Transition.DirQ),
                  Ohml.Ty.TBool ) )
        in
        Alcotest.(check Testables.ty)
          "free name resolves to binder DirQ"
          (Ohml.Ty.TFun (resolved, resolved))
          result_ty);
    Alcotest.test_case "free (non-q/c) classifier name in gen" `Quick (fun () ->
        let _, result_ty, _ = parse_and_elaborate "gen alpha@Quantum { 1 }" in
        Alcotest.(check Testables.ty)
          "gen alpha@Quantum { 1 } : forall alpha@Quantum. Int"
          (Ohml.Ty.TForallTrans
             ("alpha", Ohml.Ty.Transition.DirQ, Ohml.Ty.Quote, Ohml.Ty.TInt))
          result_ty);
    Alcotest.test_case "unbound free-name annotation still rejected" `Quick
      (fun () ->
        Alcotest.(check bool)
          "rejected at desugar" true
          (try
             let _ = parse_and_elaborate "fn (x : Code zz Bool) -> x" in
             false
           with Ohml.Syntax.Desugar.Desugar_error _ -> true));
  ]

(* Instantiating [p @[b]] renames [p]'s inner [gen b] to dodge the sequence;
   the new name must not capture the enclosing user classifier, or the
   annotation (correct for every choice of that classifier's name) is
   rejected. The candidate comes from the shared [Fresh] counter, so sweep
   the user name. *)
let classifier_capture_src name =
  Printf.sprintf
    "let g = gen %s@Quantum { let p = gen a@Quantum { gen b@Quantum { (quote a \
     { 1 }, quote b { 1 }, quote %s { 1 }) } } in gen b@Quantum { let r = p \
     @[b] in gen c@Quantum { let s : (Code b Int) * (Code c Int) * (Code %s \
     Int) = r @[c] in quote b { 0 } } } } in 1"
    name name name

let test_instantiation_rename_avoids_user_classifier () =
  for k = 0 to 15 do
    let name = Printf.sprintf "b_%d" k in
    let src = classifier_capture_src name in
    Ohml.Fresh.reset ();
    let v =
      try eval_bigstep src
      with e -> Alcotest.failf "%s: rejected: %s" name (Exn.to_string e)
    in
    match v with
    | Ohml.Semantics.Eval.VInt 1 -> ()
    | _ -> Alcotest.failf "%s: expected 1" name
  done

let generated_name_tests =
  [
    Alcotest.test_case "instantiation rename avoids user classifier" `Quick
      test_instantiation_rename_avoids_user_classifier;
  ]

(** {1 Empty instantiation must preserve worlds}

    [e @[]] erases every [⊳α] in the result type, so the code under each one
    starts running in the world of the position before it. Unless that world is
    already W(α), code typed for one world ends up in the other. *)

let type_error_of src =
  match parse_and_elaborate src with
  | _ -> None
  | exception Ohml.Typing.Error.Type_error e ->
      Some (Ohml.Typing.Error.to_string e)

let rejects_with ~prefix src () =
  match type_error_of src with
  | Some msg when String.is_prefix msg ~prefix -> ()
  | Some msg -> Alcotest.failf "wrong type error: %s" msg
  | None -> Alcotest.fail "expected a type error, but the program was accepted"

(** A cross-stage reference to [name]; the stages hold generated classifier
    names, so only the shape of the message is pinned. *)
let rejects_cross_stage name src () =
  match type_error_of src with
  | Some msg
    when String.is_prefix msg
           ~prefix:(Printf.sprintf "Variable %s bound at stage [" name)
         && String.is_suffix msg ~suffix:"(cross-stage reference)" ->
      ()
  | Some msg -> Alcotest.failf "wrong type error: %s" msg
  | None -> Alcotest.fail "expected a type error, but the program was accepted"

let accepts_at expected src () =
  let _, ty, _ = parse_and_elaborate src in
  Alcotest.(check string) "type" expected (Ohml.Ty.string_of ty)

(* The three smuggling shapes need a ⊳ of a classifier bound at another stage
   under the one being erased; such a quote does not form a stage, so they are
   rejected before any instantiation is checked. *)
let off_binding_stage ~cls ~stage =
  Printf.sprintf
    "Cannot use quote %s at stage %s: %s is bound at stage [] (a classifier \
     can only be pushed onto the stage that binds it)"
    cls stage
    (String.prefix cls (String.index_exn cls '@'))

let empty_inst_world_tests =
  [
    Alcotest.test_case "classical closure smuggled into a quantum stage" `Quick
      (rejects_with
         ~prefix:(off_binding_stage ~cls:"q@Q" ~stage:"[c@C]")
         {|gen q@Quantum { (gen c@Classical { quote c {
             let y = fn (x : Int) -> x + 1 in quote q { quote c { y } } } }) @[] }|});
    Alcotest.test_case "array literal smuggled into a quantum stage" `Quick
      (rejects_with
         ~prefix:(off_binding_stage ~cls:"c@C" ~stage:"[q@Q]")
         {|gen q@Quantum { (gen c@Classical { quote q { quote c { [true] } } }) @[] }|});
    Alcotest.test_case "gate smuggled into a classical stage" `Quick
      (rejects_with
         ~prefix:(off_binding_stage ~cls:"c@C" ~stage:"[q0@Q]")
         {|gen q0@Quantum { gen c@Classical { quote q0 { quote c {
             unquote c ((gen q@Quantum { quote c { quote q { fn (r : Qubits) -> X 0 r } } }) @[]) } } } }|});
    Alcotest.test_case "non-empty instantiation of code of both worlds is fine"
      `Quick
      (accepts_at "∀d@C. ⊳d@C (∀q@Q. ⊳q@Q Int)"
         {|gen d@Classical {
             (gen c@Classical { quote c { gen q@Quantum { quote q { 1 } } } }) @[d] }|});
    Alcotest.test_case "two same-world layers opened one after the other" `Quick
      (accepts_at "Int"
         {|((gen c@Classical { quote c { gen d@Classical { quote d { 1 } } } }) @[]) @[]|});
    Alcotest.test_case "region opened to its init layer" `Quick (fun () ->
        let _, ty, _ =
          parse_and_elaborate
            {|fn (a : Array Bool) -> (region { init x = a; x }) @[]|}
        in
        match ty with
        | Ohml.Ty.TFun
            ( Ohml.Ty.TArray Ohml.Ty.TBool,
              Ohml.Ty.TForallTrans
                ( _,
                  Ohml.Ty.Transition.DirQ,
                  Ohml.Ty.Crossing,
                  Ohml.Ty.TCode (_, Ohml.Ty.TQubits) ) ) ->
            ()
        | _ -> Alcotest.failf "unexpected type %s" (Ohml.Ty.string_of ty));
    Alcotest.test_case "run of a capturing region" `Quick
      (accepts_at "Array Bool"
         {|let b = true in run { init q = [b]; q1 = X 0 q; meas m = q1; m }|});
    Alcotest.test_case "splice of a circuit" `Quick
      (accepts_at "Array Bool"
         {|let c = gen q@Quantum { quote q { fn (r : Qubits) -> X 0 r } } in
           run { init r = [false]; r1 = splice c r; meas m = r1; m }|});
    (* A crossing layer does not persist into the region, so [g] is not
       captured and its use there is a cross-stage reference. *)
    Alcotest.test_case "deferred measurement used inside another region" `Quick
      (rejects_with
         ~prefix:"Variable g bound at stage [] cannot be used at stage"
         {|let g = (region { init x = [false]; x1 = X 0 x; meas m = x1; m }) @[] in
           run { init r = [false]; k = g @[]; meas m0 = r; k }|});
  ]

(** {1 Capture licences are scoped to the stage the capture entered}

    A [capturing] entry licenses its variable only underneath the stage the
    crossing entered. Once an [unquote] has left that stage the licence is gone;
    otherwise a variable could be used at a stage that runs before the variable
    is bound. *)

let accepts src () = ignore (parse_and_elaborate src)

let rejects_exactly expected src () =
  Alcotest.(check (option string))
    "type error" (Some expected) (type_error_of src)

let capture_scope_tests =
  [
    Alcotest.test_case "licence does not survive leaving the entered stage"
      `Quick
      (rejects_exactly
         "Variable x bound at stage [b@C] cannot be used at stage [] \
          (cross-stage reference)"
         {|gen b@Classical { quote b { fn (x : Int) -> gen g@Classical {
               quote g capturing (x) {
                 unquote g (unquote b (let w = x + 1 in quote b { quote g capturing (w) { w } })) } } } }|});
    Alcotest.test_case "capturing a variable bound at a deeper stage" `Quick
      (rejects_exactly
         "Cannot capture variable x: it is bound at stage [q@Q], which is not \
          a prefix of the capturing stage []"
         {|gen q@Quantum { quote q { fn (x : Int) -> unquote q (quote q capturing (x) { x }) } }|});
    Alcotest.test_case "inference skips a variable bound at a deeper stage"
      `Quick (fun () ->
        let q = Ohml.Ty.Transition.Var ("q", Some Ohml.Ty.Transition.DirQ) in
        let ctx =
          {
            Ohml.Typing.Context.env =
              Ohml.Typing.Context.extend
                (Ohml.Typing.Context.extend_env_with_type
                   Ohml.Typing.Context.empty_env "n" Ohml.Ty.TInt)
                "x" Ohml.Ty.TInt [ q ];
            current_stage = Ohml.Ty.Stage.empty;
            trans_vars = Ohml.Typing.Context.empty_trans_vars;
            delta = Ohml.Typing.Context.empty_delta;
          }
        in
        let body =
          Core.BinOp
            {
              op = Core.Add;
              left = Core.Var { name = "n"; ty = None };
              right = Core.Var { name = "x"; ty = None };
              ty = None;
            }
        in
        Alcotest.(check (list string))
          "only the in-scope variable" [ "n" ]
          (Ohml.Typing.Predicates.infer_capturing ctx
             ~entered_world:Ohml.Ty.World.Quantum ~body));
    Alcotest.test_case "same variable captured again by a nested crossing"
      `Quick
      (accepts
         {|let n = 1 in
           gen c@Classical { quote c capturing (n) {
             gen d@Quantum { quote d capturing (n) { n } } } }|});
    Alcotest.test_case "outer licence still holds beside an inner capture"
      `Quick
      (accepts
         {|let n = 1 in
           gen c@Classical { quote c capturing (n) { gen d@Quantum {
             let k = quote d capturing (n) { n } in n } } }|});
    Alcotest.test_case "captured variable used across init and meas" `Quick
      (accepts_at "Int"
         {|let n = 1 in
           run { init q = [false; false]; q1 = X n q; meas m = q1; r = n + 1; r }|});
    Alcotest.test_case "variable used at its own stage inside an unquote" `Quick
      (accepts
         {|gen q@Quantum {
             let f = fn (idx : Int) -> fn (qc : Code q Qubits) ->
               quote q capturing (idx) { X idx (unquote q (qc)) } in
             quote q { fn (r : Qubits) -> unquote q (f 0 (quote q { r })) } }|});
  ]

(** {1 No branching, recursion or operators at a Quantum stage}

    [if], [let rec] and every binary and unary operator type-check only at a
    Classical stage. Integer and boolean literals and variables stay typable at
    a Quantum stage, where they serve as gate indices; computing an index is
    done at the Classical stage before the crossing and the result captured. *)

let quantum_if_msg =
  "Conditionals (if) only allowed in Classical world, currently in Quantum \
   world"

let quantum_letrec_msg =
  "Recursive bindings (let rec) only allowed in Classical world, currently in \
   Quantum world"

let quantum_op_msg op =
  Printf.sprintf
    "Operator %s only allowed in Classical world, currently in Quantum world" op

let quantum_unop_msg op =
  Printf.sprintf
    "Unary operator %s only allowed in Classical world, currently in Quantum \
     world"
    op

let quantum_stage_restriction_tests =
  [
    Alcotest.test_case "if inside a quantum quote" `Quick
      (rejects_exactly quantum_if_msg
         {|let b = true in
           gen q@Quantum { quote q capturing (b) {
             fn (r : Qubits) -> if b then X 0 r else r } }|});
    Alcotest.test_case "let rec inside a quantum quote" `Quick
      (rejects_exactly quantum_letrec_msg
         {|gen q@Quantum { quote q {
             fn (r : Qubits) -> let rec go = fn (i : Int) -> i in X (go 0) r } }|});
    Alcotest.test_case "binary operator inside a quantum quote" `Quick
      (rejects_exactly (quantum_op_msg "-")
         {|let idx = 1 in
           gen q@Quantum { quote q capturing (idx) {
             fn (r : Qubits) -> CNOT (idx - 1) idx r } }|});
    Alcotest.test_case "unary operator inside a quantum quote" `Quick
      (rejects_exactly (quantum_unop_msg "not")
         {|let b = true in
           gen q@Quantum { quote q capturing (b) {
             fn (r : Qubits) -> let c = not b in r } }|});
    Alcotest.test_case "operator as a whole quantum quote body" `Quick
      (rejects_exactly (quantum_op_msg "/")
         {|gen q@Quantum { quote q { 1 / 0 } }|});
    Alcotest.test_case "if in the quantum part of a region" `Quick
      (rejects_exactly quantum_if_msg
         {|let b = true in
           run { init q = [false]; q1 = (if b then X 0 q else q); meas m = q1; m }|});
    Alcotest.test_case "let rec in the quantum part of a region" `Quick
      (rejects_exactly quantum_letrec_msg
         {|run { init q = [false];
                 q1 = (let rec go = fn (i : Int) -> i in X (go 0) q);
                 meas m = q1; m }|});
    Alcotest.test_case "binary operator in the quantum part of a region" `Quick
      (rejects_exactly (quantum_op_msg "-")
         {|let n = 1 in
           run { init q = [false; false]; k = n - 1; q1 = X k q; meas m = q1; m }|});
    Alcotest.test_case "comparison in the quantum part of a region" `Quick
      (rejects_exactly (quantum_op_msg "=")
         {|let n = 1 in
           run { init q = [false]; b = n = 1; meas m = q; m }|});
    Alcotest.test_case "unary operator in the quantum part of a region" `Quick
      (rejects_exactly (quantum_unop_msg "-")
         {|let n = 1 in
           run { init q = [false; false]; k = -n; q1 = X 0 q; meas m = q1; m }|});
    (* Pins that an operand's own error is reported before the quantum-stage
       check; if this operand stops raising its error, swap in another
       erroneous operand rather than dropping the expectation. *)
    Alcotest.test_case "an error inside an operand is reported first" `Quick
      (rejects_exactly
         "Captured variable p has type Int * Bool, which cannot persist into \
          the Quantum world (only Int, Bool, and closed quantum code can cross \
          a quantum-entering boundary)"
         {|let p = (1, true) in
           run { init q = [false]; q1 = (if p.0 = 1 then X 0 q else q);
                 meas m = q1; m }|});
    Alcotest.test_case "if and operators inside an escape of a quantum quote"
      `Quick
      (accepts_at "Array Bool"
         {|let b = true in
           let c1 = gen a@Quantum { quote a { fn (r : Qubits) -> X 0 r } } in
           let c2 = gen a2@Quantum { quote a2 { fn (r : Qubits) -> X 1 r } } in
           let step = gen p@Quantum { quote p { fn (r : Qubits) ->
             (unquote p (if b && 1 < 2 then c1 @[p] else c2 @[p])) r } } in
           run { init q = [false; false]; q1 = splice step q; meas m = q1; m }|});
    Alcotest.test_case "classical quote nested at a quantum stage" `Quick
      (accepts
         {|gen q@Quantum { quote q { fn (r : Qubits) ->
             let cc = gen c@Classical { quote c { if true then 1 + 2 else 0 } } in
             r } }|});
    Alcotest.test_case "classical quote in the quantum part of a region" `Quick
      (accepts
         {|run { init q = [false; false];
                 cc = gen c@Classical { quote c { if true then 1 + 1 else 0 } };
                 meas m = q; m }|});
    Alcotest.test_case "quantum quote written in the quantum part of a region"
      `Quick
      (rejects_exactly (quantum_op_msg "+")
         {|run { init q = [false; false];
                 g = gen a@Quantum { quote a { fn (r : Qubits) -> X (0 + 0) r } };
                 meas m = q; m }|});
    Alcotest.test_case "literals and variables stay usable as gate indices"
      `Quick
      (accepts
         {|let n = 1 in
           gen q@Quantum { quote q capturing (n) {
             fn (r : Qubits) -> let k = n in let b = true in X k (X 0 r) } }|});
    Alcotest.test_case "all four in a gen body outside its quote" `Quick
      (accepts
         {|gen q@Quantum {
             let rec go = fn (i : Int) ->
               if i <= 0 then quote q { fn (r : Qubits) -> r } else go (i - 1) in
             let k = -1 in
             if not (k > 0) then go 2 else go 1 }|});
    Alcotest.test_case "all four after the measurement" `Quick
      (accepts_at "Int"
         {|let n = 1 in
           run { init q = [false]; q1 = X 0 q; meas m = q1;
                 k = n + 1; j = -k; b = not (array_get 0 m);
                 s = (let rec go = fn (i : Int) -> if i <= 0 then 0 else go (i - 1)
                      in go k);
                 r = (if b then j else s); r }|});
    Alcotest.test_case "all four inside a classical quote" `Quick
      (accepts
         {|gen c@Classical { quote c { fn (n : Int) ->
             let rec go = fn (i : Int) -> if i <= 0 then 0 else go (i - 1) in
             if not (n > 0) then -n else go n } }|});
    Alcotest.test_case "index computed before init and captured" `Quick
      (accepts_at "Array Bool"
         {|let n = 1 in
           run { k = n - 1; init q = [false; false]; q1 = X k q; meas m = q1; m }|});
    Alcotest.test_case "branch moved into the generator" `Quick
      (accepts_at "Array Bool"
         {|let n = 1 in
           let step = gen qc@Quantum {
             if n = 1 then quote qc { fn (r : Qubits) -> X 0 r }
             else quote qc { fn (r : Qubits) -> r } } in
           run { init q = [false]; q1 = splice step q; meas m = q1; m }|});
  ]

(** {1 Dispatch layers}

    [run M] needs a Classical stage and a layer type: [∀α. ⊳α] layers, each
    either a quote layer of the current world or a crossing into the other
    world, ending in a ground type at a Classical stage. A bare [⊳α τ] has no
    binder for dispatch to open, so running it would execute code whose
    classifier is still bound outside. *)

let not_a_layer ty =
  Printf.sprintf "dispatch expects a layer type ∀α@W. ⊳α τ, got %s" ty

let not_ground ~layers ~result =
  Printf.sprintf
    "dispatch of %s returns %s, which is not a ground type (Int, Bool, or \
     arrays and tuples of these)"
    layers result

let dispatch_layer_tests =
  [
    Alcotest.test_case "bare code under an erased classifier" `Quick
      (rejects_exactly (not_a_layer "⊳c@C Int")
         "(gen c@Classical { run (quote c { 1 }) }) @[]");
    Alcotest.test_case "let-bound bare code instantiated twice" `Quick
      (rejects_exactly (not_a_layer "⊳c@C Int")
         {|let p = gen c@Classical { let k = quote c { 5 } in run k } in
           let a = p @[] in let b = p @[] in a + b|});
    Alcotest.test_case "bare code run inside an escape" `Quick
      (rejects_exactly (not_a_layer "⊳c@C Int")
         {|gen c@Classical { quote c { fn (x : Int) ->
             unquote c (let y = run (quote c { x }) in quote c capturing (y) { y }) } }|});
    Alcotest.test_case "run returning a function" `Quick
      (rejects_exactly
         (not_ground ~layers:"∀c@C. ⊳c@C (Int -> Int)" ~result:"Int -> Int")
         "run (gen c@Classical { quote c { fn (x : Int) -> x } })");
    Alcotest.test_case "region returning a function" `Quick
      (rejects_with ~prefix:"dispatch of "
         {|run { init q = [false]; meas m = q; f = fn (x : Int) -> x; f }|});
    Alcotest.test_case "run at a quantum stage" `Quick
      (rejects_exactly
         "Dispatch (run) only allowed in Classical world, currently in Quantum \
          world"
         {|run { init q = [false];
                 k = run (gen c@Classical { quote c { 1 } });
                 meas m = q; m }|});
    Alcotest.test_case "quantum quote layer at a classical stage" `Quick
      (rejects_exactly
         "dispatch of ∀q@Q. ⊳q@Q Int: the quote layer ∀q@Q cannot be opened in \
          Classical world (a quote layer stays in its own world)"
         "run (gen q@Quantum { quote q { 1 } })");
    Alcotest.test_case "layers ending at a quantum stage" `Quick (fun () ->
        check_type_error_mentions
          "ends in Quantum world; its last layer must return to Classical world"
          "run { init q = [false]; 1 }");
    Alcotest.test_case "classical quote layer" `Quick
      (accepts_at "Int" "run (gen c@Classical { quote c { 1 } })");
    Alcotest.test_case "two classical quote layers" `Quick
      (accepts_at "Int"
         "run (gen c@Classical { quote c { gen d@Classical { quote d { 3 } } } \
          })");
    Alcotest.test_case "run of a layer inside a quote" `Quick
      (accepts_at "Int"
         {|(gen c@Classical { quote c {
             run (gen d@Classical { quote d { 2 } }) } }) @[]|});
    Alcotest.test_case "region returning a tuple of ground values" `Quick
      (accepts {|run { init q = [false]; meas m = q; (m, 1) }|});
  ]

(** {1 A classifier is pushed only onto the stage that binds it}

    [quote α] at stage A needs α bound at exactly A, so a nested quote of the
    same classifier, or a quote of a classifier bound at another stage, is
    ill-formed. *)

let off_stage ~construct ~cls ~stage ~bound =
  Printf.sprintf
    "Cannot use %s %s at stage %s: %s is bound at stage %s (a classifier can \
     only be pushed onto the stage that binds it)"
    construct cls stage
    (String.prefix cls (String.index_exn cls '@'))
    bound

let stage_formation_tests =
  [
    Alcotest.test_case "outer classifier quoted under an inner one" `Quick
      (rejects_exactly
         (off_stage ~construct:"quote" ~cls:"a@C" ~stage:"[a@C; b@C]"
            ~bound:"[]")
         {|((gen a@Classical { quote a { gen b@Classical { quote b {
             quote a { 1 } } } } }) @[]) @[] + 1|});
    Alcotest.test_case "same classifier quoted twice" `Quick
      (rejects_exactly
         (off_stage ~construct:"quote" ~cls:"c@C" ~stage:"[c@C]" ~bound:"[]")
         "gen c@Classical { quote c { quote c { 1 } } }");
    Alcotest.test_case "classifier quoted after escaping its binding stage"
      `Quick
      (rejects_exactly
         (off_stage ~construct:"quote" ~cls:"b@C" ~stage:"[]" ~bound:"[a@C]")
         {|gen a@Classical { quote a { gen b@Classical {
             unquote a (let k = quote b { 1 } in quote a { 2 }) } } }|});
    Alcotest.test_case "quantum classifier quoted inside a classical quote"
      `Quick
      (rejects_exactly
         (off_stage ~construct:"quote" ~cls:"q@Q" ~stage:"[c@C]" ~bound:"[]")
         {|gen q@Quantum { gen c@Classical { quote c {
             quote q { fn (r : Qubits) -> r } } } }|});
    Alcotest.test_case "inner classifier bound and quoted under a quote" `Quick
      (accepts
         "gen a@Classical { quote a { gen b@Classical { quote b { 1 } } } }");
    Alcotest.test_case "quote at a quantum stage of a region" `Quick
      (accepts_at "Array Bool"
         {|let y = 0 in
           run { init reg = [false];
                 reg2 = splice (gen qc@Quantum { quote qc { fn (p : Qubits) -> X y p } }) reg;
                 meas m = reg2; m }|});
  ]

(** {1 Empty instantiation}

    [M @[]] opens exactly one [∀α@W. ⊳α τ] and needs the current stage to be in
    world W. *)

let empty_inst_shape ty =
  Printf.sprintf "Empty instantiation @[] requires a type ∀α@W. ⊳α τ, got %s" ty

let empty_inst_world ty ~needed ~current =
  Printf.sprintf
    "Empty instantiation @[] of %s only allowed in %s world, currently in %s \
     world"
    ty needed current

let empty_instantiation_tests =
  [
    Alcotest.test_case "tuple of quotes under one gen" `Quick
      (rejects_exactly
         (empty_inst_shape "∀c@C. (⊳c@C Int) * (⊳c@C Int)")
         "(gen c@Classical { (quote c { 1 }, quote c { 2 }) }) @[]");
    Alcotest.test_case "gen whose body is not a quote" `Quick
      (rejects_exactly
         (empty_inst_shape "∀c@C. Int -> Int")
         "(gen c@Classical { fn (x : Int) -> x }) @[]");
    Alcotest.test_case "quantum quote opened at a classical stage" `Quick
      (rejects_exactly
         (empty_inst_world "∀q@Q. ⊳q@Q Int" ~needed:"Quantum"
            ~current:"Classical")
         "(gen q@Quantum { quote q { 1 } }) @[]");
    Alcotest.test_case "classical quote opened at a quantum stage" `Quick
      (rejects_exactly
         (empty_inst_world "∀c@C. ⊳c@C Int" ~needed:"Classical"
            ~current:"Quantum")
         {|run { init q = [false];
                 k = (gen c@Classical { quote c { 1 } }) @[];
                 meas m = q; m }|});
    Alcotest.test_case "classical quote opened at a classical stage" `Quick
      (accepts_at "Int" "(gen c@Classical { quote c { 1 } }) @[]");
  ]

(** {1 Renaming instantiation}

    [M @[β]] renames the quantifier of [M] to one quote classifier β of the same
    world, bound at the current stage. The body need not start with [⊳]. *)

let renaming_instantiation_tests =
  [
    Alcotest.test_case "two classifiers" `Quick
      (rejects_exactly
         "Instantiation @[a@Q b@C] has 2 classifiers; only @[] and a single \
          classifier @[β] exist"
         {|gen a@Quantum { gen b@Classical {
             (gen c@Classical { quote c { 1 } }) @[a b] } }|});
    Alcotest.test_case "classifier bound at another stage" `Quick
      (rejects_exactly
         "Cannot instantiate with q at stage [c@C]: q is bound at stage [] \
          (the classifier must be bound at the current stage)"
         {|gen q@Quantum { gen c@Classical { quote c {
             (gen a@Quantum { quote a { 1 } }) @[q] } } }|});
    Alcotest.test_case "classifier of the other world" `Quick
      (rejects_exactly
         "Cannot instantiate ∀a@Q. ⊳a@Q Int with c: c is a Classical \
          classifier, but the quantifier ranges over Quantum classifiers"
         {|gen c@Classical { (gen a@Quantum { quote a { 1 } }) @[c] }|});
    Alcotest.test_case "crossing classifier" `Quick (fun () ->
        let crossing = "g" in
        let renamed =
          Core.TransInst
            {
              expr =
                Core.TransGen
                  {
                    trans_var = "a";
                    direction = Ohml.Ty.Transition.DirQ;
                    body =
                      Core.Quote
                        {
                          trans_var = "a";
                          capturing = Some [];
                          body = Core.Int 1;
                          ty = None;
                        };
                    ty = None;
                  };
              trans_seq = [ Ohml.Ty.Transition.Var (crossing, None) ];
              ty = None;
            }
        in
        let term =
          Core.TransGen
            {
              trans_var = crossing;
              direction = Ohml.Ty.Transition.DirQ;
              body =
                Core.LetInit
                  {
                    trans_var = crossing;
                    var = "x";
                    var_ty = None;
                    init_state =
                      Core.Let
                        {
                          pat = Core.PatVar "u";
                          var_ty = None;
                          value = renamed;
                          body =
                            Core.ArrayLit
                              { elements = [ Core.Bool false ]; ty = None };
                          ty = None;
                        };
                    capturing = Some [];
                    body = Core.Var { name = "x"; ty = None };
                    ty = None;
                  };
              ty = None;
            }
        in
        match elaborate_term term with
        | _ -> Alcotest.fail "expected a type error"
        | exception Ohml.Typing.Error.Type_error e ->
            Alcotest.(check string)
              "type error"
              "Cannot instantiate with g: it is a crossing classifier (bound \
               by let-init or let-meas), not a quote classifier"
              (Ohml.Typing.Error.to_string e));
    Alcotest.test_case "transformer renamed into a generator" `Quick
      (accepts_at "Array Bool"
         {|let x_gate = gen a@Quantum { fn (i : Int) -> fn (acc : Code a Qubits) ->
             quote a capturing (i) { X i (unquote a (acc)) } } in
           let circuit = gen q@Quantum {
             let x = x_gate @[q] in
             quote q { fn (r : Qubits) -> unquote q (x 0 (x 2 (quote q { r }))) } } in
           run { init reg = [false; false; false]; reg2 = splice circuit reg;
                 meas m = reg2; m }|});
    Alcotest.test_case "renaming at a quantum stage" `Quick
      (accepts_at "Array Bool"
         {|run { init q = [false];
                 q1 = (let c1 = gen a@Quantum { quote a { fn (p : Qubits) -> X 0 p } } in
                       let c2 = gen b@Quantum { quote b { fn (p : Qubits) ->
                                  (unquote b (c1 @[b])) ((unquote b (c1 @[b])) p) } } in
                       (c2 @[]) q);
                 meas m = q1; m }|});
    Alcotest.test_case "closed library opened then renamed after a measurement"
      `Quick
      (accepts_at "Array Bool"
         {|let lib = gen c@Classical { quote c { gen a@Quantum {
             fn (i : Int) -> fn (acc : Code a Qubits) ->
               quote a capturing (i) { X i (unquote a (acc)) } } } } in
           let planner = gen c2@Classical { quote c2 capturing (lib) {
             fn (bits : Array Bool) -> gen p@Quantum {
               let x = (lib @[]) @[p] in
               quote p { fn (r : Qubits) -> unquote p (x 0 (quote p { r })) } } } } in
           run { init r0 = [false]; meas m0 = r0;
                 second = (planner @[]) m0;
                 init r1 = [false]; r2 = splice second r1; meas m1 = r2; m1 }|});
  ]

(** {1 Two quantifiers: ∀ bound by gen, ∀× bound by a crossing}

    A quote layer [∀α@W. ⊳α τ] is opened by [@[]] or [run] in its own world and
    renamed by [@[β]]. A crossing layer [∀×γ@W. ⊳γ τ] (a region's init/meas) is
    opened only by [run], which enters W; it does not persist into a later
    stage. *)

let measured_region = "(region { init x = [true]; meas m = x; m })"

let crossing_only_by_dispatch =
  "a crossing quantifier ∀× is opened only by dispatch (run)"

let rejects_mentioning substring src () =
  check_type_error_mentions substring src

let crossing_quantifier_tests =
  [
    Alcotest.test_case "quantum quote layer dispatched at a classical stage"
      `Quick
      (rejects_mentioning
         "the quote layer ∀q@Q cannot be opened in Classical world"
         "run (gen q@Quantum { quote q { region { 1 } } })");
    Alcotest.test_case "classical quote layers dispatched in order" `Quick
      (accepts_at "Int" "run (gen c@Classical { quote c { region { 1 } } })");
    Alcotest.test_case "quantum quote around a region dispatched" `Quick
      (rejects_mentioning
         "the quote layer ∀a@Q cannot be opened in Classical world"
         ("run (gen a@Quantum { quote a { " ^ measured_region ^ " } })"));
    Alcotest.test_case "opened region renamed to a quote classifier" `Quick
      (rejects_mentioning crossing_only_by_dispatch
         ("let r = gen b@Quantum { " ^ measured_region ^ " @[] @[b] } in run r"));
    Alcotest.test_case "opened region dispatched" `Quick
      (accepts_at "Array Bool" ("let r = " ^ measured_region ^ " @[] in run r"));
    Alcotest.test_case "opened region captured into a quantum quote" `Quick
      (rejects_mentioning "Cannot capture variable k"
         ("let k = " ^ measured_region
        ^ " @[] in run (gen a@Quantum { quote a capturing (k) { k } })"));
    Alcotest.test_case "opened region captured into a classical quote" `Quick
      (rejects_mentioning
         "in quote c@C (a crossing layer ∀× does not persist; only dispatch \
          opens it)"
         ("let k = " ^ measured_region
        ^ " @[] in gen c@Classical { quote c capturing (k) { 1 } }"));
    Alcotest.test_case "opened region captured across a measurement" `Quick
      (rejects_mentioning
         "across a measurement (a crossing layer ∀× does not persist; only \
          dispatch opens it)"
         ("let k = " ^ measured_region
        ^ " @[] in run { init q = [false]; meas m = q capturing (k); m }"));
    Alcotest.test_case "unopened region captured into a classical quote" `Quick
      (accepts_at "Array Bool"
         ("let k = " ^ measured_region
        ^ " in run (gen c@Classical { quote c capturing (k) { run k } })"));
    Alcotest.test_case "crossing layer opened by @[]" `Quick
      (rejects_mentioning crossing_only_by_dispatch
         (measured_region ^ " @[] @[]"));
    Alcotest.test_case "region opened to its crossing layer" `Quick (fun () ->
        let _, ty, _ = parse_and_elaborate (measured_region ^ " @[]") in
        Alcotest.(check bool)
          (Ohml.Ty.string_of ty) true
          (String.is_prefix (Ohml.Ty.string_of ty) ~prefix:"∀×"));
    Alcotest.test_case "xforall parameter takes an opened region" `Quick
      (accepts_at "Array Bool"
         ("let f = fn (k : xforall q@Quantum. Code q (xforall c@Classical. \
           Code c (Array Bool))) -> run k in f (" ^ measured_region ^ " @[])"));
    Alcotest.test_case "forall let annotation matches a crossing" `Quick
      (accepts_at "Array Bool"
         ("let k : forall q@Quantum. Code q (forall c@Classical. Code c (Array \
           Bool)) = " ^ measured_region ^ " @[] in run k"));
    Alcotest.test_case "the annotation does not turn a crossing into ∀" `Quick
      (rejects_mentioning crossing_only_by_dispatch
         ("let k : forall q@Quantum. Code q (forall c@Classical. Code c (Array \
           Bool)) = " ^ measured_region ^ " @[] in k @[]"));
    Alcotest.test_case "xforall let annotation does not match a quote layer"
      `Quick
      (rejects_with ~prefix:"Let annotation"
         "let k : xforall q@Quantum. Code q Int = gen q@Quantum { quote q { 1 \
          } } in 0");
    Alcotest.test_case "forall ascription matches a crossing" `Quick
      (rejects_mentioning crossing_only_by_dispatch
         ("(" ^ measured_region
        ^ " @[] : forall q@Quantum. Code q (forall c@Classical. Code c (Array \
           Bool))) @[]"));
    Alcotest.test_case "let rec annotation must write xforall" `Quick
      (rejects_with ~prefix:"Recursive binding f declared as"
         ("let rec f : Int -> (forall q@Quantum. Code q (forall c@Classical. \
           Code c (Array Bool))) = fn (n : Int) -> " ^ measured_region
        ^ " @[] in run (f 0)"));
    Alcotest.test_case "let rec annotation with xforall" `Quick
      (accepts_at "Array Bool"
         ("let rec f : Int -> (xforall q@Quantum. Code q (xforall c@Classical. \
           Code c (Array Bool))) = fn (n : Int) -> " ^ measured_region
        ^ " @[] in run (f 0)"));
  ]

(** {1 let-init and let-meas pair with their own gen}

    A let-init or let-meas is the body of the [gen] that binds its classifier;
    that classifier is a crossing classifier and takes no quote, unquote or
    renaming. A classifier is never both. *)

let false_reg = Core.ArrayLit { elements = [ Core.Bool false ]; ty = None }

let let_init cls init_state =
  Core.LetInit
    {
      trans_var = cls;
      var = "q";
      var_ty = None;
      init_state;
      capturing = Some [];
      body = Core.Var { name = "q"; ty = None };
      ty = None;
    }

let gen_q cls body =
  Core.TransGen
    { trans_var = cls; direction = Ohml.Ty.Transition.DirQ; body; ty = None }

let crossing_pairing_tests =
  [
    Alcotest.test_case "second let-init of a crossing classifier" `Quick
      (fun () ->
        rejects_term_exactly
          "Classifier q3 is used by 2 let-init/let-meas; a crossing classifier \
           is used by exactly one"
          (gen_q "q3"
             (let_init "q3"
                (Core.Let
                   {
                     pat = Core.PatVar "u";
                     var_ty = None;
                     value = let_init "q3" false_reg;
                     body = false_reg;
                     ty = None;
                   }))));
    Alcotest.test_case "quote of a crossing classifier" `Quick (fun () ->
        rejects_term_exactly
          "Cannot use quote q5: it is a crossing classifier (bound by let-init \
           or let-meas), not a quote classifier"
          (gen_q "q5"
             (let_init "q5"
                (Core.Let
                   {
                     pat = Core.PatVar "u";
                     var_ty = None;
                     value =
                       Core.Quote
                         {
                           trans_var = "q5";
                           capturing = Some [];
                           body = Core.Int 1;
                           ty = None;
                         };
                     body = false_reg;
                     ty = None;
                   }))));
    Alcotest.test_case "paired let-init through a let" `Quick (fun () ->
        let _, ty, _ =
          elaborate_term
            (gen_q "q4"
               (Core.Let
                  {
                    pat = Core.PatVar "a";
                    var_ty = None;
                    value = false_reg;
                    body = let_init "q4" (Core.Var { name = "a"; ty = None });
                    ty = None;
                  }))
        in
        Alcotest.(check string)
          "type" "∀×q4@Q. ⊳q4@Q Qubits" (Ohml.Ty.string_of ty));
  ]

(** {1 Types introduced by the program are well-formed at their stage}

    Qubits only at a Quantum stage, arrays only at a Classical one, a function
    type at the stage it is written, [Code α] only where α is bound, and
    [xforall α@W] only for W other than the current world. *)

let ill_formed ~ty ~stage reason =
  Printf.sprintf "Type annotation %s is not well-formed at stage %s: %s" ty
    stage reason

let type_well_formedness_tests =
  [
    Alcotest.test_case "function returning qubits at a classical stage" `Quick
      (rejects_exactly
         (ill_formed ~ty:"Int -> Qubits" ~stage:"[]"
            "Qubits needs a Quantum stage")
         "fn (f : Int -> Qubits) -> 1");
    Alcotest.test_case "array parameter at a quantum stage" `Quick
      (rejects_exactly
         (ill_formed ~ty:"Array Bool" ~stage:"[q@Q]"
            "Array needs a Classical stage")
         "gen q@Quantum { quote q { fn (a : Array Bool) -> 1 } }");
    Alcotest.test_case "code of a classifier bound one stage out" `Quick
      (rejects_exactly
         (ill_formed ~ty:"⊳a@C Int" ~stage:"[a@C]"
            "Code a needs a bound at stage [a@C], but it is bound at stage []")
         "run (gen a@Classical { quote a { let f = fn (k : Code a Int) -> 1 in \
          5 } })");
    Alcotest.test_case "same, opened by @[]" `Quick
      (rejects_exactly
         (ill_formed ~ty:"⊳a@C Int" ~stage:"[a@C]"
            "Code a needs a bound at stage [a@C], but it is bound at stage []")
         "(gen a@Classical { quote a { fn (k : Code a Int) -> 1 } }) @[]");
    Alcotest.test_case "xforall of the current world" `Quick
      (rejects_exactly
         (ill_formed ~ty:"∀×c@C. ⊳c@C Int" ~stage:"[]"
            "xforall c@C needs a world other than Classical, the world of \
             stage []")
         "fn (k : xforall c@Classical. Code c Int) -> 0");
    Alcotest.test_case "xforall not followed by its Code" `Quick
      (rejects_exactly
         (ill_formed ~ty:"∀×q@Q. Int" ~stage:"[]"
            "xforall q@Q must be followed by Code q")
         "fn (k : xforall q@Quantum. Int) -> 0");
    Alcotest.test_case "ascription at a classical stage" `Quick
      (rejects_exactly
         (ill_formed ~ty:"(Int -> Qubits) -> Int" ~stage:"[]"
            "Qubits needs a Quantum stage")
         "(fn (f : Int -> Int) -> 1 : (Int -> Qubits) -> Int)");
    Alcotest.test_case "let rec annotation at a classical stage" `Quick
      (rejects_exactly
         (ill_formed ~ty:"Int -> Qubits" ~stage:"[]"
            "Qubits needs a Quantum stage")
         "let rec f : Int -> Qubits = fn (i : Int) -> f i in 0");
    (* A quantum-stage function does not persist into the classical
       continuation, so it cannot be put in an array there: the use of [g] is
       rejected before the element type is formed. *)
    Alcotest.test_case "array of quantum-stage functions after a measurement"
      `Quick
      (rejects_cross_stage "g"
         "run { init q = [false]; g = fn (r : Qubits) -> 0; meas m = q; a = \
          [g]; m }");
    Alcotest.test_case "code of the enclosing gen's classifier" `Quick
      (accepts
         "gen q@Quantum { fn (acc : Code q Qubits) -> fn (f : Int -> Int) -> \
          acc }");
    Alcotest.test_case "qubits parameter at a quantum stage" `Quick
      (accepts
         "gen q@Quantum { quote q { fn (i : Int) -> fn (r : Qubits) -> r } }");
    Alcotest.test_case "classifier bound inside the annotation" `Quick
      (accepts
         "fn (k : forall c@Classical. Code c (forall a@Quantum. Code a (Qubits \
          -> Qubits))) -> 0");
  ]

(** {1 An escape resets the capture licences}

    The contents of [unquote α] are checked at the stage the escape returns to,
    without the licences granted further in, so a quote inside an escape
    captures with its own clause. *)

let escape_resets_licence_tests =
  [
    Alcotest.test_case "inner quote relies on the outer clause" `Quick
      (rejects_exactly
         "Variable z bound at stage [] cannot be used at stage [b@C] \
          (cross-stage reference)"
         {|let z = 1 in
           gen b@Classical { quote b capturing (z) { unquote b (quote b { z }) } }|});
    Alcotest.test_case "inner quote with its own clause" `Quick
      (accepts
         {|let z = 1 in
           gen b@Classical { quote b capturing (z) {
             unquote b (quote b capturing (z) { z }) } }|});
    Alcotest.test_case "gate index captured only by the closing quote" `Quick
      (rejects_exactly
         "Variable z bound at stage [] cannot be used at stage [q@Q] \
          (cross-stage reference)"
         {|let z = 1 in
           gen q@Quantum { quote q capturing (z) { fn (r : Qubits) ->
             unquote q (quote q { X z r }) } }|});
    Alcotest.test_case "gate index captured by the inner quote" `Quick
      (accepts
         {|let z = 1 in
           gen q@Quantum { quote q { fn (r : Qubits) ->
             unquote q (quote q capturing (z) { X z r }) } }|});
  ]

(** {1 Functions do not persist}

    A function type is never persistable, into either world: a function is
    usable only at the stage that binds it. An inferred capture set leaves a
    function out, so its use at a later stage is a cross-stage reference; a
    function listed in a [capturing] clause is rejected at the crossing. Closed
    code of a function persists into the classical world and is opened with
    [@[]] where it is used. *)

let classical_capture_msg ~var ~ty ~quote =
  Printf.sprintf
    "Cannot capture variable %s of type %s in quote %s (only Int, Bool, closed \
     code, and arrays and tuples of them can be captured)"
    var ty quote

let functions_do_not_persist_tests =
  [
    Alcotest.test_case "quantum-stage closure called after the measurement"
      `Quick
      (rejects_cross_stage "f"
         {|run { init q = [false]; f = (fn (i : Int) -> let z = X i q in i);
                 meas m = q; n = f 0; m }|});
    Alcotest.test_case "outer function called after the measurement" `Quick
      (rejects_with
         ~prefix:"Variable g bound at stage [] cannot be used at stage"
         {|let g = fn (x : Int) -> x + 1 in
           run { init q = [false]; meas m = q; g 5 }|});
    Alcotest.test_case "outer function called before the init of a region"
      `Quick
      (rejects_with
         ~prefix:"Variable f bound at stage [] cannot be used at stage"
         {|let f = fn (n : Int) -> array_new n false in
           run { a = f 1; init q = a; meas m = q; m }|});
    Alcotest.test_case "function inside a tuple" `Quick
      (rejects_with
         ~prefix:"Variable p bound at stage [] cannot be used at stage"
         {|let p = (1, fn (x : Int) -> x) in
           run { init q = [false]; meas m = q; r = p.0; r }|});
    Alcotest.test_case "function inside an array" `Quick
      (rejects_with
         ~prefix:"Variable a bound at stage [] cannot be used at stage"
         {|let a = [fn (x : Int) -> x] in
           run { init q = [false]; meas m = q; array_length a }|});
    Alcotest.test_case "function listed in a classical quote's clause" `Quick
      (rejects_exactly
         (classical_capture_msg ~var:"f" ~ty:"Int -> Int" ~quote:"c@C")
         {|let f = fn (x : Int) -> x in
           gen c@Classical { quote c capturing (f) { f 1 } }|});
    Alcotest.test_case "function listed in a measurement's clause" `Quick
      (rejects_exactly
         "Cannot capture variable f of type Int -> Int across a measurement \
          (only Int, Bool, closed code, and arrays and tuples of them persist; \
          a function or a register does not)"
         {|let f = fn (x : Int) -> x in
           run { init q = [false]; meas m = q capturing (f); f 1 }|});
    Alcotest.test_case "classifier-polymorphic transformer library" `Quick
      (fun () ->
        check_type_error_mentions "Cannot capture variable x_gate of type ∀a@Q."
          {|let x_gate = gen a@Quantum { fn (i : Int) -> fn (acc : Code a Qubits) ->
              quote a capturing (i) { X i (unquote a (acc)) } } in
            gen c@Classical { quote c capturing (x_gate) { 1 } }|});
    (* A function type shows no crossing layer, so only the rule that a
       function does not persist keeps the opened region [g] it closes over
       from being dispatched at a later stage. *)
    Alcotest.test_case "closure over an opened region run after a measurement"
      `Quick
      (rejects_with
         ~prefix:"Variable f bound at stage [] cannot be used at stage"
         {|let g = (region { init x = [false]; x1 = X 0 x; meas m = x1; m }) @[] in
           let f = fn (u : Int) -> run g in
           run { init r = [false]; meas m0 = r; a = f 0; (m0, a) }|});
    Alcotest.test_case "closed classical code of a function crosses" `Quick
      (accepts_at "Int"
         {|let g = gen c@Classical { quote c { fn (x : Int) -> x + 1 } } in
           run { init q = [false]; meas m = q; r = (g @[]) 5; r }|});
    Alcotest.test_case "the library as closed classical code crosses" `Quick
      (accepts_at "Array Bool"
         {|let lib = gen c@Classical { quote c { gen a@Quantum {
             fn (i : Int) -> fn (acc : Code a Qubits) ->
               quote a capturing (i) { X i (unquote a (acc)) } } } } in
           run { init r = [false]; meas m = r;
                 circuit = gen p@Quantum {
                   let x = (lib @[]) @[p] in
                   quote p { fn (r2 : Qubits) -> unquote p (x 0 (quote p { r2 })) } };
                 init r3 = m; r4 = splice circuit r3; meas m2 = r4; m2 }|});
  ]

(** {1 A function at a quantum stage takes first-order arguments}

    The parameter of a [fn] at a Quantum stage has a type built from [Int],
    [Bool] and [Qubits] by tuples. Its result type is unrestricted, and a [fn]
    at a Classical stage is unrestricted. *)

let not_first_order ~ty ~stage =
  Printf.sprintf
    "Parameter type %s of a function at stage %s is not first-order (a \
     function at a Quantum stage takes only Int, Bool, Qubits, or tuples of \
     them)"
    ty stage

let first_order_parameter_tests =
  [
    Alcotest.test_case "function parameter in a quantum quote" `Quick
      (rejects_exactly
         (not_first_order ~ty:"Int -> Int" ~stage:"[q@Q]")
         "gen q@Quantum { quote q { fn (f : Int -> Int) -> 0 } }");
    Alcotest.test_case "code parameter in a quantum quote" `Quick
      (rejects_exactly
         (not_first_order ~ty:"⊳a@Q Qubits" ~stage:"[q@Q]")
         "gen q@Quantum { quote q { gen a@Quantum { fn (c : Code a Qubits) -> \
          0 } } }");
    Alcotest.test_case "tuple parameter holding a function" `Quick
      (rejects_exactly
         (not_first_order ~ty:"Int * (Int -> Int)" ~stage:"[q@Q]")
         "gen q@Quantum { quote q { fn (p : Int * (Int -> Int)) -> 0 } }");
    Alcotest.test_case "higher-order function in a region's quantum part" `Quick
      (rejects_with
         ~prefix:"Parameter type Qubits -> Qubits of a function at stage ["
         {|run { init q = [false];
                 twice = fn (g : Qubits -> Qubits) -> fn (r : Qubits) -> g (g r);
                 meas m = q; m }|});
    Alcotest.test_case "code-taking function in a region's quantum part" `Quick
      (rejects_with
         ~prefix:
           "Parameter type ∀a@Q. ⊳a@Q (Qubits -> Qubits) of a function at \
            stage ["
         {|run { init q = [false];
                 h = fn (c : forall a@Quantum. Code a (Qubits -> Qubits)) -> 0;
                 meas m = q; m }|});
    Alcotest.test_case "qubits, int and bool parameters in a quantum quote"
      `Quick
      (accepts
         "gen q@Quantum { quote q { fn (b : Bool) -> fn (i : Int) -> fn (r : \
          Qubits) -> X i r } }");
    Alcotest.test_case "tuple parameters in a quantum quote" `Quick
      (accepts
         "gen q@Quantum { quote q { fn ((i, r) : Int * Qubits) -> fn (p : (Int \
          * Bool) * Qubits) -> X i (p.1) } }");
    Alcotest.test_case "curried helper in a region's quantum part" `Quick
      (accepts_at "Array Bool"
         {|run { init q = [false; false];
                 cz = fn (a : Int) -> fn (t : Int) -> fn (r : Qubits) ->
                   H t (CNOT a t (H t r));
                 q1 = cz 0 1 q; meas m = q1; m }|});
    Alcotest.test_case "higher-order functions at a classical stage" `Quick
      (accepts_at "Int"
         {|let app = fn (f : Int -> Int) -> f 1 in
           let k = app (fn (y : Int) -> y) in
           run { init q = [false]; meas m = q;
                 h = fn (g : Int -> Int) -> g 2;
                 r = h (fn (x : Int) -> x + k); r }|});
    Alcotest.test_case "classical function inside an escape of a quantum quote"
      `Quick
      (accepts
         "gen q@Quantum { quote q { fn (r : Qubits) -> unquote q (let h = fn \
          (f : Int -> Int) -> f 1 in let k = h (fn (x : Int) -> x) in quote q \
          capturing (k) { X k r }) } }");
    Alcotest.test_case "classical quote's function nested in a quantum stage"
      `Quick
      (accepts
         "gen q@Quantum { quote q { fn (r : Qubits) -> gen c@Classical { quote \
          c { fn (f : Int -> Int) -> f 1 } } } }");
    Alcotest.test_case "code-taking function at a classical stage" `Quick
      (accepts
         "gen q@Quantum { fn (f : Code q Qubits -> Code q Qubits) -> quote q { \
          fn (r : Qubits) -> unquote q (f (quote q { r })) } }");
  ]

(** {1 Array element types agree up to renaming of bound classifiers}

    Two generators, regions or opened regions carry distinct binder names, so
    the elements of an array literal, the value stored by [array_set] and the
    two halves of [array_merge] are compared as a conditional's branches are. *)

let array_element_renaming_tests =
  [
    Alcotest.test_case "array literal of two generators" `Quick
      (accepts_at "Int"
         {|let arr = [gen a@Classical { quote a { 1 } }; gen b@Classical { quote b { 2 } }] in
           run (array_get 1 arr)|});
    Alcotest.test_case "array literal of two regions" `Quick
      (accepts_at "Array Bool"
         {|let arr = [(region { init x = [false]; meas m = x; m });
                      (region { init y = [true]; meas n = y; n })] in
           run (array_get 1 arr)|});
    Alcotest.test_case "array literal of two opened regions" `Quick
      (accepts_at "Array Bool"
         {|let arr = [(region { init x = [false]; x1 = X 0 x; meas m = x1; m }) @[];
                      (region { init y = [false]; meas n = y; n }) @[]] in
           run (array_get 0 arr)|});
    Alcotest.test_case "array_set of a renamed generator" `Quick
      (accepts_at "Int"
         {|let arr = [gen a@Classical { quote a { 1 } }] in
           run (array_get 0 (array_set 0 (gen b@Classical { quote b { 2 } }) arr))|});
    Alcotest.test_case "array_merge of renamed generators" `Quick
      (accepts_at "Int"
         {|run (array_get 1 (array_merge [gen a@Classical { quote a { 1 } }]
                                       [gen b@Classical { quote b { 2 } }]))|});
    Alcotest.test_case "generators of different bodies still differ" `Quick
      (rejects_exactly
         "Array literal elements must have same type: expected ∀a@C. ⊳a@C Int, \
          got ∀b@C. ⊳b@C Bool"
         {|[gen a@Classical { quote a { 1 } }; gen b@Classical { quote b { true } }]|});
  ]

(** {1 An unannotated let rec persists its placeholder result}

    The first pass over an unannotated [let rec] gives a recursive result a
    placeholder type; the definition is elaborated again with the inferred type,
    so the placeholder is admitted by both persistability checks and the second
    pass decides. *)

let accepts_with_value expected_ty expected src () =
  accepts_at expected_ty src ();
  (match eval_bigstep src with
  | Ohml.Semantics.Eval.VInt n -> Alcotest.(check int) "value" expected n
  | v ->
      Alcotest.failf "expected an Int, got %s"
        (Ohml.Semantics.Eval.string_of_value v));
  Alcotest.(check bool) "eval and VM agree" true (vm_agrees_quantum src)

let letrec_placeholder_tests =
  [
    Alcotest.test_case "recursive result captured into a quantum quote" `Quick
      (accepts_with_value "Int" 0
         {|let rec f = fn (n : Int) -> if n = 0 then 0 else
             (let k = f (n - 1) in
              let c = gen q@Quantum { quote q capturing (k) { fn (r : Qubits) -> X k r } } in
              k) in
           f 2|});
    Alcotest.test_case "recursive result used as a gate index in a region"
      `Quick
      (accepts_with_value "Int" 0
         {|let rec f = fn (n : Int) -> if n = 0 then 0 else
             (let k = f (n - 1) in run { init r = [false]; r1 = X k r; meas m = r1; k }) in
           f 2|});
    Alcotest.test_case "recursive function result refused by the second pass"
      `Quick
      (rejects_exactly
         "Cannot capture variable k of type Int -> Int in quote q@Q (only Int, \
          Bool, and closed quantum code can be captured)"
         {|let rec f = fn (n : Int) -> if n = 0 then (fn (x : Int) -> x) else
             (let k = f (n - 1) in
              let c = gen q@Quantum { quote q capturing (k) { fn (r : Qubits) -> X 0 r } } in
              k) in
           0|});
    Alcotest.test_case "recursive array result refused by the second pass"
      `Quick
      (rejects_with
         ~prefix:
           "Captured variable k has type Array Bool, which cannot persist into \
            the Quantum world"
         {|let rec f = fn (n : Int) -> if n = 0 then [true] else
             (let k = f (n - 1) in run { init r = [false]; t = k; meas m = r; m }) in
           0|});
  ]

let suites : unit Alcotest.test list =
  [
    ("Typing - Type Inference", type_inference_tests);
    ("Typing - Type Errors", type_error_tests);
    ("Typing - Complex Expressions", complex_tests);
    ("Typing - Tuple Types", tuple_type_tests);
    ("Typing - Tuple Errors", tuple_error_tests);
    ("Typing - Duplicate Pattern Variables", duplicate_pattern_tests);
    ("Typing - Quote Capturing", quote_capturing_tests);
    ("Typing - Constraint Map", constraint_map_tests);
    ("Typing - Concrete Unquote", concrete_unquote_tests);
    ("Typing - Fragment and Dispatch", frag_dispatch_tests);
    ("Typing - Dispatch", dispatch_tests);
    ("Typing - LetRec Inference", letrec_inference_tests);
    ("Typing - ForallKind", forall_kind_tests);
    ("Typing - Delta Use-Site Persistability", delta_persistability_tests);
    ("Typing - ElaborateStages", elaborate_stages_tests);
    ("Typing - Compat Orientation (P0)", compat_orientation_tests);
    ("Typing - TCode Name Discipline (P0)", tcode_name_tests);
    ( "Typing - Capture Does Not Decide the Quantifier",
      body_has_capturing_probe_tests );
    ("Typing - Capture Inference (None crossings)", infer_capturing_tests);
    ("Typing - Canonical Staged Examples (O3)", canonical_staging_tests);
    ("Typing - resolve_ty", resolve_ty_tests);
    ("resolve_ty wiring", resolve_ty_wiring_tests);
    ("free classifier names", free_classifier_name_tests);
    ("Typing - If Branch Kind Join", if_branch_kind_join_tests);
    ("Typing - generated names", generated_name_tests);
    ("Typing - Empty Instantiation Preserves Worlds", empty_inst_world_tests);
    ("Typing - Capture Licences Are Stage-Scoped", capture_scope_tests);
    ( "Typing - No If, Let Rec or Operators at a Quantum Stage",
      quantum_stage_restriction_tests );
    ("Typing - Dispatch Layers", dispatch_layer_tests);
    ("Typing - Classifier Pushed at Its Binding Stage", stage_formation_tests);
    ("Typing - Empty Instantiation", empty_instantiation_tests);
    ("Typing - Renaming Instantiation", renaming_instantiation_tests);
    ("Typing - Crossing Quantifiers", crossing_quantifier_tests);
    ("Typing - Crossings Pair With Their Gen", crossing_pairing_tests);
    ("Typing - Type Well-Formedness per Stage", type_well_formedness_tests);
    ("Typing - Escapes Reset Capture Licences", escape_resets_licence_tests);
    ("Typing - Functions Do Not Persist", functions_do_not_persist_tests);
    ( "Typing - First-Order Parameters at a Quantum Stage",
      first_order_parameter_tests );
    ("Typing - Array Element Types up to Renaming", array_element_renaming_tests);
    ("Typing - Let Rec Placeholder Persists", letrec_placeholder_tests);
  ]
