(** Paired rejections: programs the type system must reject, each pinned by the
    message of the rule that rejects it, so that a type error from an unrelated
    rule cannot satisfy the test. The programs are under [example/rejected/];
    each file's header names the rule. Where a program breaks several rules, the
    message pinned is the one the checker reports first, which is one of those
    rules.

    Run with: dune exec test/integration/run.exe *)

open! Base
open! Stdio
open Test_lib.Helpers

let read_example_file name =
  let path1 = Stdlib.Filename.concat "example" name in
  let path2 = Stdlib.Filename.concat (Stdlib.Filename.concat ".." "..") path1 in
  let path = if Stdlib.Sys.file_exists path1 then path1 else path2 in
  In_channel.read_all path

let type_error_message src =
  match parse_and_elaborate src with
  | _ -> None
  | exception Ohml.Typing.Error.Type_error e ->
      Some (Ohml.Typing.Error.to_string e)

(** The message must contain every one of [parts], in order. *)
let contains_in_order msg parts =
  let rec go from = function
    | [] -> true
    | part :: rest -> (
        match String.substr_index msg ~pattern:part ~pos:from with
        | Some i -> go (i + String.length part) rest
        | None -> false)
  in
  go 0 parts

let rejected ?(parts = []) ~description file =
  Alcotest.test_case (Printf.sprintf "rejected/%s: %s" file description) `Quick
    (fun () ->
      match type_error_message (read_example_file ("rejected/" ^ file)) with
      | None ->
          Alcotest.failf "%s: expected a type error, but it was accepted" file
      | Some msg when contains_in_order msg parts -> ()
      | Some msg -> Alcotest.failf "%s: wrong type error: %s" file msg)

(* A function persists into no other stage, so a region leaves it out of its
   capture set and a use inside is reported as a cross-stage reference. The
   stage the message names says where the use is; [worlds] are the endings of
   its classifiers ("@C", "@Q"), the last one the stage's own world, so the
   check does not depend on the fresh classifier names. *)
let cross_stage name ~worlds =
  let prefix =
    Printf.sprintf "Variable %s bound at stage [] cannot be used at stage ["
      name
  in
  match List.rev worlds with
  | [] -> [ prefix ]
  | last :: earlier ->
      (prefix :: List.rev earlier) @ [ last ^ "] (cross-stage reference)" ]

let not_at_quantum construct =
  [ construct ^ " only allowed in Classical world, currently in Quantum world" ]

(** Programs written in today's style (functions and control flow in a region's
    quantum part); the gallery holds the accepted form of each. *)
let now_style_tests =
  [
    rejected "ghz_now.ohml"
      ~parts:(not_at_quantum "Operator =")
      ~description:"a comparison at a Quantum stage";
    rejected "qft_now.ohml"
      ~parts:(not_at_quantum "Operator =")
      ~description:"a comparison at a Quantum stage";
    rejected "grover_now.ohml"
      ~parts:
        [
          "Parameter type Int -> Qubits -> Qubits of a function at stage [";
          "@Q] is not first-order";
        ]
      ~description:"a higher-order function at a Quantum stage";
    rejected "adder_now.ohml"
      ~parts:(cross_stage "encode" ~worlds:[ "@C" ])
      ~description:"an outer function called in a region's prelude";
    rejected "repetition_now.ohml"
      ~parts:(not_at_quantum "Conditionals (if)")
      ~description:"an if at a Quantum stage";
    rejected "rus_now.ohml"
      ~parts:(cross_stage "rus" ~worlds:[ "@C; "; "@Q; "; "@C" ])
      ~description:"recursion through run after the measurement";
    rejected "variational_now.ohml"
      ~parts:(not_at_quantum "Conditionals (if)")
      ~description:"an if in quantum code";
    rejected "distributed_now.ohml"
      ~parts:(not_at_quantum "Operator *")
      ~description:"index arithmetic in quantum code";
  ]

(** What the language cannot express (the gallery's limits). *)
let limits_tests =
  [
    rejected "a1_reuse_register_after_meas.ohml"
      ~parts:
        [
          "Gate applications only allowed in Quantum world, currently in \
           Classical world";
        ]
      ~description:"a gate on the register after its measurement";
    rejected "a2_partial_measurement.ohml"
      ~parts:(not_at_quantum "Array operations")
      ~description:"array_split on a register";
    rejected "a4_two_inits_in_sequence.ohml"
      ~parts:
        [
          "let-init can only be used in Classical world, but current world is \
           Quantum";
        ]
      ~description:"a second init at a Quantum stage";
    rejected "c4_generator_called_in_region.ohml"
      ~parts:(cross_stage "pick" ~worlds:[ "@C; "; "@Q" ])
      ~description:"a generator-returning function in a region's quantum part";
    rejected "c6_generator_after_meas_closure.ohml"
      ~parts:(cross_stage "prep" ~worlds:[ "@C; "; "@Q; "; "@C" ])
      ~description:"a generator-returning function after a measurement";
  ]

let reject_n_tests =
  [
    rejected "reject1.ohml"
      ~parts:
        [
          "Cannot capture variable q1 of type Qubits across a measurement";
          "a function or a register does not";
        ]
      ~description:"a register captured across its measurement";
    rejected "reject2.ohml"
      ~parts:
        [
          "Cannot capture variable code of type";
          "(only Int, Bool, and closed quantum code can be captured)";
        ]
      ~description:"closed classical code captured into a Quantum stage";
    rejected "reject3.ohml"
      ~parts:
        [
          "Gate applications only allowed in Quantum world, currently in \
           Classical world";
        ]
      ~description:"a gate after the measurement";
    rejected "reject4.ohml"
      ~parts:[ "the quote layer ∀q@Q cannot be opened in Classical world" ]
      ~description:"run on a quantum quote layer";
    rejected "reject5.ohml"
      ~parts:(not_at_quantum "Array operations")
      ~description:"an array literal at a Quantum stage";
    rejected "reject6.ohml"
      ~parts:(not_at_quantum "Conditionals (if)")
      ~description:"a conditional at a Quantum stage";
    rejected "reject7.ohml"
      ~parts:(cross_stage "f" ~worlds:[ "@C" ])
      ~description:"a function used in a region";
  ]

let other_tests =
  [
    rejected "annotation_qubits_at_classical.ohml"
      ~parts:
        [
          "Type annotation Int -> Qubits is not well-formed at stage []: \
           Qubits needs a Quantum stage";
        ]
      ~description:"Qubits in an annotation at a Classical stage";
  ]

(** The accepted half of the limits: deferred measurement written as one
    circuit. Teleporting |1> from qubit 0 to qubit 2: H 1 and CNOT 1 2 make a
    Bell pair, CNOT 0 1 and H 0 rotate the Bell basis onto qubits 0 and 1, and
    CNOT 1 2 and H 2 . CNOT 0 2 . H 2 (a CZ) apply the X and Z corrections
    coherently, so qubit 2 reads 1 whatever qubits 0 and 1 read. *)
let teleport_deferred =
  {|let teleport =
  gen q@Quantum { quote q { fn (r : Qubits) ->
    H 2 (CNOT 0 2 (H 2 (CNOT 1 2 (H 0 (CNOT 0 1 (CNOT 1 2 (H 1 r))))))) } } in
let m = run { init reg = [true; false; false]; reg2 = splice teleport reg; meas m = reg2; m } in
array_get 2 m|}

let test_teleport_deferred () =
  let module E = Test_lib.Engines in
  let elaborated, _, _ = parse_and_elaborate teleport_deferred in
  let check engine =
    let outcome = E.run ~oracle:E.simulate engine elaborated in
    match outcome.result with
    | Ok (E.Bool true) -> outcome
    | _ ->
        Alcotest.failf "%s: expected true, got %s" (E.engine_name engine)
          (E.render_outcome outcome)
  in
  let on_eval = check E.Eval in
  let on_vm = check E.Vm in
  Alcotest.(check (list string))
    "the same circuit on both engines"
    (List.map on_eval.jobs ~f:E.render_job)
    (List.map on_vm.jobs ~f:E.render_job)

let accepted_tests =
  [
    Alcotest.test_case
      "a5: teleport in the deferred-measurement form yields true on both \
       engines"
      `Quick test_teleport_deferred;
  ]

let suites =
  [
    ("Paired rejections: today's style", now_style_tests);
    ("Paired rejections: limits", limits_tests);
    ("Paired rejections: example/rejected/reject1-7", reject_n_tests);
    ("Paired rejections: other rules", other_tests);
    ("Paired rejections: accepted counterpart", accepted_tests);
  ]
