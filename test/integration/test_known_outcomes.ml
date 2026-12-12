(** Known-outcome correctness net — permanent independent reference.

    This suite is the PERMANENT correctness net. Every assertion is:

    1. Evaluated through [eval] (the single engine). 2. Compared against an
    INDEPENDENTLY HAND-DERIVED expected answer (from quantum physics or the
    intended circuit), never copied from an evaluator's output.

    This file must NEVER be changed to make a failing test pass by weakening an
    expected outcome — only fix the engine.

    Run with: dune exec test/integration/run.exe *)

open! Base
open! Stdio
open Test_lib.Helpers

(** {1 Eval-only infrastructure} *)

(** Evaluate [code] through [eval] (the engine) only, returning the value. *)
let eval_engine code =
  let elaborated, _, _ = parse_and_elaborate code in
  Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated

(** Pin an exact integer result from [eval]. *)
let test_engine_int name expected code =
  Alcotest.test_case name `Quick (fun () ->
      match eval_engine code with
      | Ohml.Semantics.Eval.VInt n -> Alcotest.(check int) name expected n
      | v ->
          Alcotest.failf "%s: expected VInt %d, got %s" name expected
            (Ohml.Semantics.Eval.string_of_value v))

(** Pin an exact bool-array result from [eval]. *)
let test_engine_bool_array name expected code =
  Alcotest.test_case name `Quick (fun () ->
      match eval_engine code with
      | Ohml.Semantics.Eval.VArray arr ->
          let got = Array.to_list arr in
          let expected_len = List.length expected in
          if Array.length arr <> expected_len then
            Alcotest.failf "%s: expected length %d, got %d" name expected_len
              (Array.length arr);
          List.iteri expected ~f:(fun i exp_b ->
              match Array.get arr i with
              | Ohml.Semantics.Eval.VBool b ->
                  if not (Bool.equal b exp_b) then
                    Alcotest.failf
                      "%s: index %d expected %b, got %b (full result: [%s])"
                      name i exp_b b
                      (List.map got ~f:(fun v ->
                           Ohml.Semantics.Eval.string_of_value v)
                      |> String.concat ~sep:"; ")
              | v ->
                  Alcotest.failf "%s: index %d is not a bool: %s" name i
                    (Ohml.Semantics.Eval.string_of_value v))
      | v ->
          Alcotest.failf "%s: expected VArray, got %s" name
            (Ohml.Semantics.Eval.string_of_value v))

(** Read an example file from disk. Probes both project-root ("example/...") and
    build-sandbox ("../../example/...") relative paths. *)
let read_example_file name =
  let path1 = Stdlib.Filename.concat "example" name in
  let path2 = Stdlib.Filename.concat (Stdlib.Filename.concat ".." "..") path1 in
  let path =
    if Stdlib.Sys.file_exists path1 then path1
    else if Stdlib.Sys.file_exists path2 then path2
    else
      failwith
        (Printf.sprintf "read_example_file: cannot find %s (tried %s and %s)"
           name path1 path2)
  in
  Stdio.In_channel.read_all path

(** {1 Step 1: Deterministic known-outcome cases} *)

(** --- example/search.ohml -> 3 ---

    Circuit derivation (independent): The program searches for the index of the
    unique [true] in [array_set 3 true (array_new 8 false)] = [F F F T F F F F].
    The [search] function binary-searches using a quantum oracle; it checks a
    candidate sub-array by running an oracle that flips an ancilla target qubit
    iff AT LEAST ONE bit of the sub-array is set -- the disjunction, built by
    [gen_oracle] as an X-conjugated Toffoli network via De Morgan's law. Each
    step splits the candidate in half and tests the first half: on
    [F F F T F F F F] the first half [F F F T] answers true -> descend left; on
    [F F F T] the first half [F F] answers false -> descend right, offset 2; on
    [F T] the first half [F] answers false -> descend right, offset 3; the
    1-element array [T] terminates the recursion and reports the accumulated
    offset = 3.

    This is a classical integer result, independent of any evaluator path. *)
let test_search_ohml () =
  let src = read_example_file "search.ohml" in
  match eval_engine src with
  | Ohml.Semantics.Eval.VInt 3 -> ()
  | v ->
      Alcotest.failf "search.ohml: expected VInt 3, got %s"
        (Ohml.Semantics.Eval.string_of_value v)

(** --- example/quantum_loop.ohml -> [T;F;T;F;T;F;T;F;T;F] ---

    Circuit derivation (independent): [make_circuit 10] builds a 10-qubit
    circuit by recursing over indices 0 to 9:
    - Even indices (0,2,4,6,8): the circuit is passed through unchanged (no gate
      applied).
    - Odd indices (1,3,5,7,9):
      [quote q capturing (idx) { X idx (unquote q qc) }] prepends [X idx] to the
      accumulated circuit code, so qubit [idx] receives an X gate.

    Input state: [array_new 10 true] = all |1>. Gates applied: X on qubits
    1,3,5,7,9 (five odd indices). Effect: X|1> = |0>. Even qubits keep |1>.
    Result: [T F T F T F T F T F] (even = |1> = true, odd = |0> = false). *)
let test_quantum_loop_ohml () =
  let src = read_example_file "quantum_loop.ohml" in
  let expected =
    [ true; false; true; false; true; false; true; false; true; false ]
  in
  match eval_engine src with
  | Ohml.Semantics.Eval.VArray arr ->
      let got_len = Array.length arr in
      if got_len <> 10 then
        Alcotest.failf "quantum_loop.ohml: expected length 10, got %d" got_len;
      List.iteri expected ~f:(fun i exp_b ->
          match Array.get arr i with
          | Ohml.Semantics.Eval.VBool b ->
              if not (Bool.equal b exp_b) then
                Alcotest.failf "quantum_loop.ohml: index %d expected %b, got %b"
                  i exp_b b
          | v ->
              Alcotest.failf "quantum_loop.ohml: index %d is not bool: %s" i
                (Ohml.Semantics.Eval.string_of_value v))
  | v ->
      Alcotest.failf "quantum_loop.ohml: expected VArray, got %s"
        (Ohml.Semantics.Eval.string_of_value v)

(** --- 3 representative deterministic fixtures ---

    Each expected value is independently derived from the circuit semantics.

    (A) X gate flips |0> -> |1>; measure -> [true]. Encoding: bit0 = (if m[0]
    then 1 else 0) -> 1.

    (B) CNOT with control=|1>, target=|0>: CNOT flips target -> |1>; both bits
    set. Encoding: bit0=1, bit1=10 -> 1+10=11.

    (C) Deutsch balanced oracle (f = identity): the circuit [H; H; CNOT; H] on
    |false;true> returns qubit 0 in |1>, so (if array_get 0 m then 1 else 0) =
    1. Derivation: H|0>=|+>, H|1>=|->, CNOT(0,1) entangles -> |+->, H|+>=|1>;
    qubit 0 measures to 1 with certainty (balanced oracle). *)
let deterministic_fixtures_tests =
  [
    (* (A) X gate on |0> -> |1> = [true]. Encoding: (if m[0] then 1 else 0) = 1. *)
    test_engine_int "X|0> -> m[0]=true -> r=1 (engine-only)" 1
      {|run {
            init q = [false];
            q1 = X 0 q;
            meas m = q1;
            r = (if array_get 0 m then 1 else 0); r
        }|};
    (* (B) CNOT control=|1>, target=|0> -> target flips -> both bits true.
       bit0=1, bit1=10 -> sum=11. *)
    test_engine_int "CNOT control=1 target=0: bit0+10*bit1 -> 11 (engine-only)"
      11
      {|run {
            init q = [true; false];
            q1 = CNOT 0 1 q;
            meas m = q1;
            r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 10 else 0);
            r
        }|};
    (* (C) Deutsch balanced oracle (f = identity): H,H,CNOT(0,1),H on |0,1>.
       Qubit 0 ends in |1> -> (if array_get 0 m then 1 else 0) = 1. *)
    test_engine_int "Deutsch balanced: bit0=1 -> r=1 (engine-only)" 1
      {|run {
            init q = [false; true];
            q1 = H 0 q;
            q2 = H 1 q1;
            q3 = CNOT 0 1 q2;
            q4 = H 0 q3;
            meas m = q4;
            r = (if array_get 0 m then 1 else 0); r
        }|};
  ]

(** --- example/rejected/search_region_prelude.ohml: a type error ---

    The original form of the search program: the region's prelude calls the
    outer functions [make_ancillae] and [gen_oracle]. A function persists into
    neither world, so the region's inferred capture set leaves them out and
    their use inside the region is a cross-stage reference. [search.ohml]
    computes the same prelude in [let]s before the region. *)
let test_search_region_prelude_ohml () =
  let src = read_example_file "rejected/search_region_prelude.ohml" in
  match parse_and_elaborate src with
  | _ ->
      Alcotest.fail
        "search_region_prelude.ohml: expected a type error, but it was accepted"
  | exception Ohml.Typing.Error.Type_error e ->
      let msg = Ohml.Typing.Error.to_string e in
      if
        not
          (String.is_prefix msg
             ~prefix:
               "Variable make_ancillae bound at stage [] cannot be used at \
                stage ["
          && String.is_suffix msg ~suffix:"(cross-stage reference)")
      then Alcotest.failf "search_region_prelude.ohml: wrong type error: %s" msg

let example_file_tests =
  [
    Alcotest.test_case
      "rejected/search_region_prelude.ohml: an outer function in a region's \
       prelude is a type error"
      `Quick test_search_region_prelude_ohml;
    Alcotest.test_case "search.ohml: engine yields 3 (independently derived)"
      `Slow test_search_ohml;
    Alcotest.test_case
      "quantum_loop.ohml: engine yields [T;F;T;F;T;F;T;F;T;F] (independently \
       derived)"
      `Slow test_quantum_loop_ohml;
  ]

(** {1 Step 2: Discriminating runtime-HO cases}

    These programs use [gen]/[quote]/[dispatch] ([c @[]]) INSIDE a [run] region
    body. [eval] (the engine) handles them via its [VCode] semantics (accumulate
    -> backend).

    Each assertion pins the [eval] outcome against an independently hand-derived
    expected answer. *)

(** --- Occurrence-multiplicity: X applied twice via in-region dispatch -> r=0
    ---

    Program: two sequential [gen]+[dispatch] ([c @[]]) expressions are
    constructed INSIDE the quantum region body. Each dispatch applies X 0.

    Independent derivation: X composed twice = X^2 = I (X is self-inverse).
    Starting from |false> = |0>, X|0>=|1>, X|1>=|0>. Measurement: m=[false], r =
    0.

    This pins occurrence-multiplicity: if either dispatch were silently dropped,
    the result would be 1 (one X application), not 0. *)
let occurrence_multiplicity_code =
  {|run {
      init q = [false];
      q1 = (let c = gen qc@Quantum { quote qc { fn (p : Qubits) -> X 0 p } }
            in (c @[]) q);
      q2 = (let c = gen qc@Quantum { quote qc { fn (p : Qubits) -> X 0 p } }
            in (c @[]) q1);
      meas m = q2;
      r = (if array_get 0 m then 1 else 0); r
  }|}

(** --- Cross-gen compose: X-then-CNOT via in-region dispatch -> r=3 ---

    Program: two [gen]+[dispatch] expressions inside the quantum region body,
    one applying X 0 and one applying CNOT 0 1, in that order.

    Independent derivation:
    - Start |0,0>.
    - X 0: |0,0> -> |1,0>.
    - CNOT(0,1): control=1 -> target flips -> |1,1>.
    - Measure: bit0=1, bit1=2 -> r = 1+2 = 3.

    Reversed order (CNOT first): CNOT on |0,0> with control=0 -> no flip; X 0 ->
    |1,0>; r = 1. So r=3 uniquely pins the X-before-CNOT application order. *)
let cross_gen_compose_code =
  {|run {
      init q = [false; false];
      q1 = (let cx = gen qc@Quantum { quote qc { fn (p : Qubits) -> X 0 p } }
            in (cx @[]) q);
      q2 = (let cc = gen qc@Quantum { quote qc { fn (p : Qubits) -> CNOT 0 1 p } }
            in (cc @[]) q1);
      meas m = q2;
      r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0); r
  }|}

(** --- Non-commuting ordering: static X, then in-region CNOT dispatch -> r=3
    ---

    Program: a static X 0 gate is followed by a [gen]+[dispatch] CNOT inside the
    quantum region body. Gates are non-commuting: X-then-CNOT != CNOT-then-X.

    Independent derivation:
    - Start |0,0>.
    - Static X 0: |0,0> -> |1,0>.
    - In-region dispatch CNOT(0,1): control=1 -> target flips -> |1,1>.
    - Measure: bit0=1, bit1=2 -> r = 1+2 = 3.

    Reversed order (CNOT first, then X): CNOT on |0,0> with control=0 -> no
    flip; X 0 -> |1,0>; r = 1. So r=3 uniquely pins the program-order (X before
    CNOT). *)
let noncommuting_code =
  {|run {
      init q = [false; false];
      q1 = X 0 q;
      q2 = (let c = gen qc@Quantum { quote qc { fn (p : Qubits) -> CNOT 0 1 p } }
            in (c @[]) q1);
      meas m = q2;
      r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0); r
  }|}

let runtime_ho_tests =
  [
    (* (HO-1) Occurrence-multiplicity: X^2 = I -> r=0. If either in-region
       dispatch were dropped, the surviving single X would give r=1. *)
    test_engine_int "HO: occurrence-multiplicity X^2=I -> r=0 (engine-only)" 0
      occurrence_multiplicity_code;
    (* (HO-2) Cross-gen compose X-then-CNOT -> r=3; reversed gives r=1, pinning
       the application order (|00> -> X -> |10> -> CNOT -> |11> -> 1+2=3). *)
    test_engine_int "HO: cross-gen compose X-then-CNOT -> r=3 (engine-only)" 3
      cross_gen_compose_code;
    (* (HO-3) Non-commuting: static X, then in-region CNOT -> r=3; reversed -> 1.
       Discriminating gate-order pin (analog of RR-1-P0 for in-region dispatch).
       X on |00> -> |10>; in-region CNOT -> |11> -> 1+2=3. *)
    test_engine_int
      "HO: non-commuting static-X then in-region CNOT -> r=3 (engine-only)" 3
      noncommuting_code;
  ]

(** {1 Step 2b: RR-1 ordering pins}

    Discriminating ordering programs whose expected outcome is independently
    hand-derived from the circuit; the reversed gate order would give a
    DIFFERENT measured value, so a reordering miscompile is caught. *)

(** --- T1' staged-builder non-commuting ordering -> [true; false] ---

    [make_circuit] is a staged builder that splices, inner-first,
    [X 0 (CNOT 0 1 qreg)] onto the base register. Start |[false;false]>:
    - CNOT(0,1) with control=q[0]=false -> no flip -> |[false;false]>.
    - X 0 -> |[true;false]>. Measurement: [true; false].

    Reversed append order (X-first-then-CNOT) would give: X 0 -> |[true;false]>,
    then CNOT control=true -> |[true;true]> -> [true; true]. So [true; false]
    uniquely pins the inner-first staged-append order. *)
let t1_staged_noncommuting_code =
  {|let make_circuit =
  gen q0@Quantum { quote q0 { fn (qreg:Qubits) ->
    unquote q0 (quote q0 {
      X 0 (unquote q0 (quote q0 {
        CNOT 0 1 (unquote q0 (quote q0 { qreg })) })) }) } } in
let arr = array_new 2 false in
let circuit = make_circuit in
run {
  init q1 = arr;
  q2 = circuit @[] q1;
  meas m = q2; m }|}

(** --- RR-1-P0 dynamic-operand non-commuting composition -> 3 ---

    A runtime-[if]-selected first-order circuit (here the [true] branch, a
    [CNOT 0 1] fragment) is [splice]d AFTER a static [X 0] prefix; the gates are
    non-commuting. Start |[false;false]>:
    - X 0 (static prefix) -> |[true;false]>.
    - splice CNOT(0,1), control=q[0]=true -> target flips -> |[true;true]>.
      Measurement: bit0=1, bit1=2 -> 3.

    Reversed order (CNOT first, then X) gives 1 (CNOT no-ops on |00>, then X
    sets only bit0). So 3 != 1 pins the static-prefix-then-dynamic order. *)
let rr1_p0_dyn_operand_code =
  {|let chosen = if true
    then gen q@Quantum { quote q { fn (r : Qubits) -> CNOT 0 1 r } }
    else gen q@Quantum { quote q { fn (r : Qubits) -> SWAP 0 1 r } } in
run { init q = [false; false];
      q1 = X 0 q;
      q2 = splice chosen q1;
      meas m = q2;
      r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0);
      r }|}

(** --- RR-1-2dyn two-dynamic-splice non-commuting composition -> 3 ---

    TWO runtime-selected fragments spliced back-to-back: [c1] = [X 0], [c2] =
    [CNOT 0 1] (non-commuting). Start |[false;false]>:
    - splice c1 = X 0 -> |[true;false]>.
    - splice c2 = CNOT(0,1), control=true -> |[true;true]>. Measurement: bit0=1,
      bit1=2 -> 3.

    Reversed (CNOT then X) gives 1. So 3 pins the relative order of the two
    dynamic fragments. *)
let rr1_2dyn_splice_code =
  {|let c1 = gen q@Quantum { quote q { fn (r : Qubits) -> X 0 r } } in
let c2 = gen q@Quantum { quote q { fn (r : Qubits) -> CNOT 0 1 r } } in
run { init q = [false; false];
      q1 = splice c1 q;
      q2 = splice c2 q1;
      meas m = q2;
      r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0);
      r }|}

(** --- P6 two-layer compose at meas: distinct targets -> 11 ---

    The measured register is itself a two-layer applied compose
    [(c2 @[]) ((c1 @[]) q)] where [c1] = [X 0] and [c2] = [CNOT 0 1]. Start
    |[false;false]>:
    - (c1 @[]) = X 0 -> |[true;false]>.
    - (c2 @[]) = CNOT(0,1), control=true -> |[true;true]>.
    Measurement: bit0=1, bit1=10 -> 11. Both bits set distinguishes a per-target
    ordering bug. (Reversed: CNOT no-ops then X -> 1.) *)
let p6_distinct_targets_compose_code =
  {|let c1 = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 0 q } } in
        let c2 = gen qc@Quantum { quote qc { fn (q : Qubits) -> CNOT 0 1 q } } in
        run {
            init q = [false; false];
            meas m = (c2 @[]) ((c1 @[]) q);
              r = (if array_get 0 m then 1 else 0) +
              (if array_get 1 m then 10 else 0); r
        }|}

let rr1_ordering_pin_tests =
  [
    test_engine_bool_array
      "T1': staged-builder non-commuting CNOT-then-X -> [true; false] \
       (engine-only)"
      [ true; false ] t1_staged_noncommuting_code;
    test_engine_int
      "RR-1-P0: dynamic-operand X-then-CNOT non-commuting -> 3 (engine-only)" 3
      rr1_p0_dyn_operand_code;
    test_engine_int
      "RR-1-2dyn: two-dynamic-splice X-then-CNOT non-commuting -> 3 \
       (engine-only)"
      3 rr1_2dyn_splice_code;
    test_engine_int
      "P6: two-layer compose at meas, distinct targets -> 11 (engine-only)" 11
      p6_distinct_targets_compose_code;
  ]

(** {1 Type errors pinned by their message}

    These programs have no outcome: the type checker rejects them, and each test
    names the rule that has to fire, so an unrelated type error cannot satisfy
    it. *)

let type_error_message code =
  match parse_and_elaborate code with
  | _ -> None
  | exception Ohml.Typing.Error.Type_error e ->
      Some (Ohml.Typing.Error.to_string e)

let test_type_error ~prefix name code =
  Alcotest.test_case name `Quick (fun () ->
      match type_error_message code with
      | Some msg when String.is_prefix msg ~prefix -> ()
      | Some msg -> Alcotest.failf "wrong type error: %s" msg
      | None -> Alcotest.fail "expected a type error, but it was accepted")

(** {1 A region's crossing layer does not persist}

    A measurement generator obtained by [g @[]] has a crossing layer, which does
    not persist into another region: [g] is left out of that region's capture
    set, so using it there is a cross-stage reference. Keeping it would hold two
    registers alive at once. *)

let deferred_meas_code body =
  Printf.sprintf
    {|let g = (region { init x = [false]; x1 = X 0 x; meas m = x1; m }) @[] in
run { init r = [false]; k = g @[]; meas m0 = r; %s }|}
    body

let crossing_not_persisted =
  "Variable g bound at stage [] cannot be used at stage"

let empty_inst_crossing_tests =
  [
    test_type_error ~prefix:crossing_not_persisted
      "deferred measurement opened by @[] is a type error"
      (deferred_meas_code "a = k @[]; a");
    test_type_error ~prefix:crossing_not_persisted
      "deferred measurement opened by run is a type error"
      (deferred_meas_code "a = run k; a");
    test_type_error ~prefix:crossing_not_persisted
      "register measured before the deferred one: a type error"
      (deferred_meas_code "a = k @[]; m0");
  ]

(** {1 Dispatch of a bare code layer is rejected}

    [run] applied to a quote whose classifier is bound by an enclosing [gen] has
    no binder to open; the type checker rejects it, so no outcome is pinned. *)

let not_a_layer = "dispatch expects a layer type ∀α@W. ⊳α τ, got ⊳c@C Int"

let dispatch_bare_code_tests =
  [
    test_type_error ~prefix:not_a_layer
      "run (quote c { 1 }) under an enclosing gen is a type error"
      "(gen c@Classical { run (quote c { 1 }) }) @[]";
    test_type_error ~prefix:not_a_layer
      "let-bound quote dispatched under its gen is a type error"
      {|let p = gen c@Classical { let k = quote c { 5 } in run k } in
let a = p @[] in let b = p @[] in a + b|};
  ]

(** {1 Step 2c: representative coverage spread (eval-only)}

    A hand-picked slice — gate combinations, a dynamic-fragment ordering case, a
    classical recursion, and a capture-across-measurement case — each with an
    independently hand-derived expected outcome. This is a coverage spread
    layered on top of adequacy and the discriminators above. *)
let corpus_spread_tests =
  [
    (* SWAP twice = identity. Start |[true;false]>; SWAP -> |[false;true]>;
       SWAP -> |[true;false]>. array_get 0 -> true -> 1. *)
    test_engine_int "corpus: SWAP twice is identity, bit0 -> 1 (engine-only)" 1
      {|run { init q = [true; false]; q1 = SWAP 0 1 q; q2 = SWAP 0 1 q1;
             meas m = q2; r = (if array_get 0 m then 1 else 0); r }|};
    (* Toffoli with both controls 1 flips the target. q[0]=q[1]=true, target
       k=2 (region-bound let used as the gate index). q[2] flips -> bit2=1. *)
    test_engine_int
      "corpus: Toffoli both-controls-1 with region-bound target index -> 1 \
       (engine-only)"
      1
      {|run { init q = [true; true; false]; k = 2; q1 = Toffoli 0 1 k q;
             meas m = q1; r = (if array_get 2 m then 1 else 0); r }|};
    (* Gate AFTER a dynamic fragment must run after it (order-sensitive).
       oracle = X 0; splice it (-> |[true;false]>), then static CNOT 0 1
       (control=true -> |[true;true]>). bit0=1, bit1=10 -> 11. Reversed -> 1. *)
    test_engine_int
      "corpus: gate after dynamic fragment preserves order -> 11 (engine-only)"
      11
      {|let oracle = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 0 q } } in
        run { init q = [false; false]; q1s = splice oracle q;
              q2 = CNOT 0 1 q1s; meas m = q2;
              r = (if array_get 0 m then 1 else 0) +
                  (if array_get 1 m then 10 else 0); r }|};
    (* Nested gate inside a let-bound gate's state arg: CNOT 0 1 (X 0 q).
       X 0 -> |[true;false]>; CNOT control=true -> |[true;true]>.
       bit0=1, bit1=10 -> 11 (the inner X must not be dropped). *)
    test_engine_int
      "corpus: nested gate inside let-bound gate state -> 11 (engine-only)" 11
      {|run { init q = [false; false]; q2 = CNOT 0 1 (X 0 q); meas m = q2;
             r = (if array_get 0 m then 1 else 0) +
                 (if array_get 1 m then 10 else 0); r }|};
    (* Classical recursion (factorial): 5! = 120. Pure classical, no quantum. *)
    test_engine_int "corpus: factorial 5 -> 120 (engine-only)" 120
      {|let rec f = fn (n : Int) -> if n <= 0 then 1 else n * f (n - 1) in f 5|};
    (* Capture an in-region classical value across the measurement: n=100 is
       used in the post-measurement continuation alongside array_length m.
       H 0 measures to a length-2 array -> array_length m = 2 -> 100+2 = 102. *)
    test_engine_int
      "corpus: capture in-region int across let-meas -> 102 (engine-only)" 102
      {|run { init q = [false; false]; n = 100; q2 = H 0 q; meas m = q2;
             r = n + array_length m; r }|};
    (* Classical frag with captures, dispatched: f captures y=10, adds its arg.
       (f @[]) 32 -> 32 + 10 = 42. *)
    test_engine_int "corpus: classical frag with capture -> 42 (engine-only)" 42
      {|let y = 10 in
        let f = gen cc@Classical { quote cc capturing (y) { fn (x : Int) -> x + y } } in
        (f @[]) 32|};
  ]

(** {1 Step 3: Probabilistic known-outcome (Bell distribution)}

    Bell program: H on qubit 0, then CNOT(0,1).

    Starting from |0,0>: H|0> = (|0> + |1>)/sqrt(2) on qubit 0 -> state |+,0> =
    (|0,0>+|1,0>)/sqrt(2). CNOT(0,1): control qubit 0; flips qubit 1 when qubit
    0 = 1. Final state: (|0,0> + |1,1>)/sqrt(2) = Phi+ Bell state.

    Independent derivation of the measurement distribution:
    - P([false;false]) = |<00|Phi+>|^2 = 1/2.
    - P([true;true]) = |<11|Phi+>|^2 = 1/2.
    - P([false;true]) = 0 (the |01> amplitude is zero in Phi+).
    - P([true;false]) = 0 (the |10> amplitude is zero in Phi+).

    This is the only distribution consistent with Phi+; any evaluator that
    produces |01> or |10> has a gate-ordering or entanglement bug. *)
let bell_code =
  {|run {
      init q = [false; false];
      q1 = H 0 q;
      q2 = CNOT 0 1 q1;
      meas m = q2;
      m
    }|}

(** Assert: over [n] runs via [eval_string] (engine-based), every outcome is in
    {[false;false], [true;true]} AND both outcomes appear at least once.

    The "never 01/10" invariant is quantum-physically impossible for Phi+ —
    any engine that produces [false;true] or [true;false] has a gate-ordering
    or entanglement bug. *)
let test_bell_known_distribution () =
  let n = 200 in
  let results = run_n_times ~n eval_string bell_code in
  let has_00 = ref false in
  let has_11 = ref false in
  let bad_outcome = ref None in
  Array.iter results ~f:(fun t ->
      match t with
      | Ohml.Syntax.Core.ArrayLit { elements = [ Bool false; Bool false ]; _ }
        ->
          has_00 := true
      | Ohml.Syntax.Core.ArrayLit { elements = [ Bool true; Bool true ]; _ } ->
          has_11 := true
      | Ohml.Syntax.Core.ArrayLit { elements = [ Bool false; Bool true ]; _ } ->
          bad_outcome :=
            Some "[false;true] (impossible for Phi+: |01> amplitude=0)"
      | Ohml.Syntax.Core.ArrayLit { elements = [ Bool true; Bool false ]; _ } ->
          bad_outcome :=
            Some "[true;false] (impossible for Phi+: |10> amplitude=0)"
      | _ ->
          bad_outcome :=
            Some
              (Printf.sprintf "unexpected term: %s"
                 (Ohml.Syntax.Core.string_of_term t)));
  (match !bad_outcome with
  | Some s -> Alcotest.failf "Bell Phi+: impossible outcome observed: %s" s
  | None -> ());
  Alcotest.(check bool) "Bell Phi+: |00> outcome appears" true !has_00;
  Alcotest.(check bool) "Bell Phi+: |11> outcome appears" true !has_11

(** {1 Step 4: Probabilistic known-outcome (GHZ_3 distribution)}

    A *staged* GHZ_3 builder, mirroring the [quantum_loop.ohml] case study's
    [gen]/[quote]/[unquote]/[capturing] classical-width recursion idiom
    (example/quantum_loop.ohml): [make_ghz] stages an [H 0] on the base
    register, then a classical-length-driven recursive [build] fans out
    [CNOT (idx-1) idx] for idx = 1..len-1, each fan-out step captured and
    spliced with [unquote]/[quote capturing]. For len=3 this residualizes to the
    flat sequence H 0; CNOT 0 1; CNOT 1 2 on |000>.

    GHZ_3 known distribution: H;CNOT(0,1);CNOT(1,2) on |000> gives (|000> +
    |111>)/sqrt(2) - genuine 3-qubit superposition and entanglement (not a
    basis-state permutation). Independent derivation:
    - P([false;false;false]) = |<000|GHZ>|^2 = 1/2.
    - P([true;true;true]) = |<111|GHZ>|^2 = 1/2.
    - every mixed outcome has amplitude 0. Any evaluator producing a mixed
      outcome has a gate-ordering or entanglement bug. *)
let ghz_code =
  {|let make_ghz = fn (len : Int) ->
      gen q@Quantum {
        let rec build : Int -> Code q Qubits -> Code q Qubits =
          fn (idx : Int) -> fn (qc : Code q Qubits) ->
            if idx = len then qc
            else
              let prev = idx - 1 in
              build (idx + 1)
                (quote q capturing (prev, idx) { CNOT prev idx (unquote q (qc)) })
        in
        quote q { fn (qreg : Qubits) -> unquote q (build 1 (quote q { H 0 qreg })) }
      }
    in
    let arr = array_new 3 false in
    let circuit = make_ghz (array_length arr) in
    run {
      init q1 = arr;
      q2 = splice circuit q1;
      meas m = q2;
      m
    }|}

let test_ghz_known_distribution () =
  let n = 200 in
  let results = run_n_times ~n eval_string ghz_code in
  let has_000 = ref false in
  let has_111 = ref false in
  let bad_outcome = ref None in
  Array.iter results ~f:(fun t ->
      match t with
      | Ohml.Syntax.Core.ArrayLit
          { elements = [ Bool false; Bool false; Bool false ]; _ } ->
          has_000 := true
      | Ohml.Syntax.Core.ArrayLit
          { elements = [ Bool true; Bool true; Bool true ]; _ } ->
          has_111 := true
      | Ohml.Syntax.Core.ArrayLit { elements = [ Bool _; Bool _; Bool _ ]; _ }
        ->
          bad_outcome :=
            Some
              "mixed outcome (impossible for GHZ_3: only 000/111 have \
               amplitude)"
      | _ ->
          bad_outcome :=
            Some
              (Printf.sprintf "unexpected term: %s"
                 (Ohml.Syntax.Core.string_of_term t)));
  (match !bad_outcome with
  | Some s -> Alcotest.failf "GHZ_3: impossible outcome observed: %s" s
  | None -> ());
  Alcotest.(check bool) "GHZ_3: |000> outcome appears" true !has_000;
  Alcotest.(check bool) "GHZ_3: |111> outcome appears" true !has_111

let probabilistic_tests =
  [
    Alcotest.test_case
      "Bell Phi+: support={[false;false],[true;true]}, never 01/10 \
       (engine-only)"
      `Slow test_bell_known_distribution;
    Alcotest.test_case
      "GHZ_3: support={[f;f;f],[t;t;t]}, never mixed (engine-only)" `Slow
      test_ghz_known_distribution;
  ]

(** {1 Exported suites} *)

let suites =
  [
    ( "Known-outcomes: deterministic fixtures (engine-only)",
      deterministic_fixtures_tests );
    ("Known-outcomes: example files (engine-only)", example_file_tests);
    ("Known-outcomes: runtime-HO discriminators (engine-only)", runtime_ho_tests);
    ("Known-outcomes: RR-1 ordering pins (engine-only)", rr1_ordering_pin_tests);
    ( "Known-outcomes: a crossing layer does not persist (type error)",
      empty_inst_crossing_tests );
    ( "Known-outcomes: dispatch of a bare code layer is rejected",
      dispatch_bare_code_tests );
    ( "Known-outcomes: agreement-corpus spread (engine-only)",
      corpus_spread_tests );
    ("Known-outcomes: Bell/GHZ probabilistic (engine-only)", probabilistic_tests);
  ]
