open Base
module P = Ohml.Typing.Predicates
module Ty = Ohml.Ty

let check = Alcotest.(check bool)

let test_world_validity () =
  check "Qubits valid in Quantum" true
    (P.is_type_valid_in_world Ty.TQubits Ty.World.Quantum);
  check "Qubits invalid in Classical" false
    (P.is_type_valid_in_world Ty.TQubits Ty.World.Classical);
  check "Array invalid in Quantum" false
    (P.is_type_valid_in_world (Ty.TArray Ty.TInt) Ty.World.Quantum);
  check "Array valid in Classical" true
    (P.is_type_valid_in_world (Ty.TArray Ty.TInt) Ty.World.Classical);
  check "Tuple restricted by component" false
    (P.is_type_valid_in_world
       (Ty.TTuple [ Ty.TInt; Ty.TQubits ])
       Ty.World.Classical);
  check "Int world-agnostic" true
    (P.is_type_valid_in_world Ty.TInt Ty.World.Quantum)

let test_code_like () =
  check "Qubits is not code-like" false (P.is_code_like Ty.TQubits);
  (* the Story-2 counterexample shape: a function RETURNING a register *)
  check "Int -> Qubits is not code-like" false
    (P.is_code_like (Ty.TFun (Ty.TInt, Ty.TQubits)));
  check "nor is a function taking a register" false
    (P.is_code_like (Ty.TFun (Ty.TQubits, Ty.TInt)));
  check "a tuple of Int and an array of Bool is" true
    (P.is_code_like (Ty.TTuple [ Ty.TInt; Ty.TArray Ty.TBool ]))

let test_classical_capturability () =
  check "Int is classically capturable" true
    (P.is_classically_capturable_type Ty.TInt);
  check "Int -> Qubits is NOT (register escape)" false
    (P.is_classically_capturable_type (Ty.TFun (Ty.TInt, Ty.TQubits)));
  check "Qubits is NOT" false (P.is_classically_capturable_type Ty.TQubits)

let test_quantum_capturability () =
  check "Int is quantum capturable" true (P.is_quantum_capturable_type Ty.TInt);
  check "Bool is quantum capturable" true
    (P.is_quantum_capturable_type Ty.TBool);
  check "Qubits is NOT quantum capturable" false
    (P.is_quantum_capturable_type Ty.TQubits)

let test_crossing_layers_do_not_persist () =
  let code name dir t = Ty.TCode (Ty.Transition.Var (name, Some dir), t) in
  let dq = Ty.Transition.DirQ and dc = Ty.Transition.DirC in
  let layer kind name dir t =
    Ty.TForallTrans (name, dir, kind, code name dir t)
  in
  let quantum_circuit =
    layer Ty.Quote "a" dq (Ty.TFun (Ty.TQubits, Ty.TQubits))
  in
  let opened_region =
    layer Ty.Crossing "g" dq (layer Ty.Crossing "d" dc (Ty.TArray Ty.TBool))
  in
  let region = layer Ty.Quote "c" dc opened_region in
  check "closed quantum code persists into Quantum" true
    (P.is_quantum_capturable_type quantum_circuit);
  check "a crossing layer does not persist into Quantum" false
    (P.is_quantum_capturable_type (layer Ty.Crossing "g" dq Ty.TInt));
  check "a crossing layer does not persist into Classical" false
    (P.is_classically_capturable_type opened_region);
  check "nor inside a tuple" false
    (P.is_classically_capturable_type (Ty.TTuple [ Ty.TInt; opened_region ]));
  check "a region (crossings under a quote layer) persists into Classical" true
    (P.is_classically_capturable_type region)

let test_functions_do_not_persist () =
  let code name dir t = Ty.TCode (Ty.Transition.Var (name, Some dir), t) in
  let dq = Ty.Transition.DirQ and dc = Ty.Transition.DirC in
  let int_fun = Ty.TFun (Ty.TInt, Ty.TInt) in
  let quote name dir t = Ty.TForallTrans (name, dir, Ty.Quote, t) in
  check "a function does not persist into Classical" false
    (P.is_classically_capturable_type int_fun);
  check "nor into Quantum" false (P.is_quantum_capturable_type int_fun);
  check "nor inside a tuple" false
    (P.is_classically_capturable_type (Ty.TTuple [ Ty.TInt; int_fun ]));
  check "nor inside an array" false
    (P.is_classically_capturable_type (Ty.TArray int_fun));
  check "nor under a quote quantifier without its code" false
    (P.is_classically_capturable_type
       (quote "a" dq (Ty.TFun (code "a" dq Ty.TQubits, code "a" dq Ty.TQubits))));
  check "closed classical code of a function persists into Classical" true
    (P.is_classically_capturable_type (quote "c" dc (code "c" dc int_fun)));
  check "an array of closed code persists into Classical" true
    (P.is_classically_capturable_type
       (Ty.TArray (quote "c" dc (code "c" dc int_fun))));
  check "closed classical code does not persist into Quantum" false
    (P.is_quantum_capturable_type (quote "c" dc (code "c" dc int_fun)));
  check "closed code needs a well-formed body" false
    (P.is_classically_capturable_type (quote "c" dc (code "c" dc Ty.TQubits)))

let suites : unit Alcotest.test list =
  [
    ( "typing-predicates",
      [
        Alcotest.test_case "world validity" `Quick test_world_validity;
        Alcotest.test_case "code-like types" `Quick test_code_like;
        Alcotest.test_case "classical capturability" `Quick
          test_classical_capturability;
        Alcotest.test_case "quantum capturability" `Quick
          test_quantum_capturability;
        Alcotest.test_case "crossing layers do not persist" `Quick
          test_crossing_layers_do_not_persist;
        Alcotest.test_case "functions do not persist" `Quick
          test_functions_do_not_persist;
      ] );
  ]
