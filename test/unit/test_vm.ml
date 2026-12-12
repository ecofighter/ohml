open! Base

let int_lit () =
  let result = Ohml.Vm.Machine.run (Ohml.Syntax.Core.Int 42) in
  match result with
  | Ohml.Vm.Value.VInt n -> Alcotest.(check int) "Int 42" 42 n
  | _ -> Alcotest.fail "expected VInt"

let bool_lit () =
  let result = Ohml.Vm.Machine.run (Ohml.Syntax.Core.Bool true) in
  match result with
  | Ohml.Vm.Value.VBool b -> Alcotest.(check bool) "Bool true" true b
  | _ -> Alcotest.fail "expected VBool"

let suites =
  [
    ( "vm_literals",
      [
        Alcotest.test_case "Int 42" `Quick int_lit;
        Alcotest.test_case "Bool true" `Quick bool_lit;
      ] );
  ]

let agree_literal () =
  Alcotest.(check bool) "42 agrees" true (Test_lib.Helpers.vm_agrees "42")

(* extend the suites list: add this case to the "vm_literals" group, or add a group *)
let agreement_suites =
  [
    ( "vm_agreement_phase0",
      [ Alcotest.test_case "literal 42" `Quick agree_literal ] );
  ]

let suites = suites @ agreement_suites

let agree src () =
  Alcotest.(check bool) src true (Test_lib.Helpers.vm_agrees src)

let phase1_arith =
  [
    ( "vm_arith",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "1 + 2";
          "10 - 3 * 2";
          "(7 - 2) / 2";
          "10 % 3";
          "1 < 2";
          "3 = 3";
          "not (1 < 2)";
          "- (3 + 4)";
          "true && (false || true)";
          "let x = 5 in x + x";
          "let x = 5 in let y = x * 2 in y - 1";
          "if 2 < 3 then 10 else 20";
          "let b = 2 < 3 in if b then 1 else 0";
        ] );
  ]

let suites = suites @ phase1_arith

let phase1_fun =
  [
    ( "vm_functions",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "(fn (x : Int) -> x + 1) 41";
          "(fn (x : Int) -> fn (y : Int) -> x + y) 3 4";
          "let add = fn (x : Int) -> fn (y : Int) -> x + y in add 10 20";
          "let k = fn (x : Int) -> fn (y : Int) -> x in k 7 99";
          "let twice = fn (f : Int -> Int) -> fn (x : Int) -> f (f x) in twice \
           (fn (n : Int) -> n + 1) 10";
          "let x = 100 in let f = fn (y : Int) -> x + y in let x = 1 in f 5";
        ] );
  ]

let suites = suites @ phase1_fun

let phase1_rec =
  [
    ( "vm_recursion",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "let rec fact = fn (n : Int) -> if n <= 1 then 1 else n * fact (n - \
           1) in fact 5";
          "let rec sum = fn (n : Int) -> if n = 0 then 0 else n + sum (n - 1) \
           in sum 100";
          "let rec fib = fn (n : Int) -> if n < 2 then n else fib (n - 1) + \
           fib (n - 2) in fib 15";
          "let rec countdown = fn (n : Int) -> if n = 0 then 7 else countdown \
           (n - 1) in countdown 1000";
        ] );
  ]

(* Deep NON-TAIL recursion: overflows eval's native stack, completes on the VM
   (heap kont stack). Compare VM result against the closed-form sum 1..N. *)
let deep_nontail_headroom () =
  let n = 200_000 in
  let src =
    Printf.sprintf
      "let rec sum = fn (k : Int) -> if k = 0 then 0 else k + sum (k - 1) in \
       sum %d"
      n
  in
  let elaborated, _, _ = Test_lib.Helpers.parse_and_elaborate src in
  let vv = Ohml.Vm.Machine.run elaborated in
  let expected = n * (n + 1) / 2 in
  match vv with
  | Ohml.Vm.Value.VInt got -> Alcotest.(check int) "sum 1..N" expected got
  | _ -> Alcotest.fail "expected VInt"

let phase1_headroom =
  [
    ( "vm_headroom",
      [
        Alcotest.test_case "deep non-tail sum 200000" `Slow
          deep_nontail_headroom;
      ] );
  ]

let suites = suites @ phase1_rec @ phase1_headroom

(* A long-running loop of [run]s and instantiations must not make the VM hold
   more compiled code than a single iteration does. The count of live compiled
   blocks is taken at the end of the run, after a full collection, while the
   program is still held; comparing two loop sizes cancels blocks that other
   tests in the process still keep alive. *)
let iterations = 300_000

let generator_loop n =
  Printf.sprintf
    {|let p = gen c@Classical { quote c { 1 } } in
let rec loop : Int -> Int -> Int = fn (n : Int) -> fn (acc : Int) ->
  if n = 0 then acc
  else loop (n - 1) (acc + p @[] + run (gen d@Classical { quote d { 1 } }))
in loop %d 0|}
    n

let region_loop n =
  Printf.sprintf
    {|let rec loop : Int -> Int -> Int = fn (n : Int) -> fn (acc : Int) ->
  if n = 0 then acc
  else loop (n - 1) (acc + run { init q = [false]; q1 = X 0 q; meas m = q1;
                                 r = if array_get 0 m then 1 else 0; r })
in loop %d 0|}
    n

let live_blocks_after src =
  let elaborated = Test_lib.Engines.elaborate src in
  match Ohml.Vm.Machine.run_with_stats elaborated with
  | Ohml.Vm.Value.VInt v, { live_blocks; _ } -> (v, live_blocks)
  | v, _ -> Alcotest.failf "expected an Int, got %s" (Ohml.Vm.Value.to_string v)

let no_block_growth ~per_iteration program () =
  let v1, live1 = live_blocks_after (program 1) in
  let vn, liven = live_blocks_after (program iterations) in
  Alcotest.(check int) "one iteration" per_iteration v1;
  Alcotest.(check int) "all iterations" (per_iteration * iterations) vn;
  Alcotest.(check int)
    (Printf.sprintf "live blocks after %d iterations (after 1: %d)" iterations
       live1)
    live1 liven

let block_store =
  [
    ( "vm_block_store",
      [
        Alcotest.test_case "300000 @[] and run of generators" `Quick
          (no_block_growth ~per_iteration:2 generator_loop);
        Alcotest.test_case "300000 runs of a region" `Quick
          (no_block_growth ~per_iteration:1 region_loop);
      ] );
  ]

let suites = suites @ block_store

(* {1 Code values: a term and a literal table}

   A quote builds a code value when it is reached: a term, whose binders got
   names of their own in this build, and a table of the captured values that
   are not integers or booleans. Opening translates the term to a block once
   per code value. *)

module E = Test_lib.Engines

let vm_value src =
  match (E.run_vm (E.elaborate src)).result with
  | Ok v -> v
  | Error f -> Alcotest.failf "vm failed: %s" (E.render_failure f)

let agrees_with_eval src =
  match E.engines_agree (E.elaborate src) with
  | Ok _ -> ()
  | Error m -> Alcotest.failf "engines disagree\n%s" m

let captures_src =
  {|let b = true in
let a = [1; 2] in
let t = (3, false) in
let k = gen d@Classical { quote d { 5 } } in
gen c@Classical { quote c capturing (b, a, t, k) {
  if b then (array_get 1 a) + t.0 + (k @[]) else 0 } }|}

(* An array, a tuple and a closed generator go to the literal table; the
   boolean stays in the term. *)
let literal_lifting () =
  (match vm_value captures_src with
  | E.Code { form = E.Generator; term = Some term; literals } ->
      let kinds =
        List.map literals ~f:(fun (_, (t : Ohml.Syntax.Core.term)) ->
            match t with
            | ArrayLit { elements = [ Int 1; Int 2 ]; _ } -> "array [1; 2]"
            | Tuple { elements = [ Int 3; Bool false ]; _ } ->
                "tuple (3, false)"
            | TransGen { body = Quote { body = Int 5; _ }; _ } -> "code 5"
            | t -> "other: " ^ Ohml.Syntax.Core.string_of_term t)
      in
      Alcotest.(check (list string))
        "literals"
        [ "array [1; 2]"; "code 5"; "tuple (3, false)" ]
        (List.sort kinds ~compare:String.compare);
      let shown = Ohml.Syntax.Core.string_of_term term in
      Alcotest.(check bool)
        ("the boolean is in the term: " ^ shown)
        true
        (String.is_substring shown ~substring:"if true then")
  | v ->
      Alcotest.failf "expected a generator with a term, got %s"
        (E.render_value v));
  agrees_with_eval captures_src;
  let opened = "(" ^ captures_src ^ ") @[]" in
  agrees_with_eval opened;
  match vm_value opened with
  | E.Int n -> Alcotest.(check int) "opened" 10 n
  | v -> Alcotest.failf "expected 10, got %s" (E.render_value v)

(* Each build of the same quote gives its binders new names. *)
let per_build_names () =
  let src =
    {|let mk = fn (u : Int) -> gen c@Classical { quote c { fn (x : Int) -> x } } in
(mk 0, mk 1)|}
  in
  let param = function
    | E.Code
        {
          term =
            Some
              (TransGen
                 { body = Quote { body = Abs { param = PatVar x; _ }; _ }; _ });
          _;
        } ->
        x
    | v -> Alcotest.failf "expected Λc.▶c λx.x, got %s" (E.render_value v)
  in
  (match vm_value src with
  | E.Tuple [ a; b ] ->
      let xa = param a and xb = param b in
      Alcotest.(check bool)
        (Printf.sprintf "two builds, two names (%s, %s)" xa xb)
        false (String.equal xa xb)
  | v -> Alcotest.failf "expected a pair, got %s" (E.render_value v));
  agrees_with_eval src

let translations src =
  let _, (stats : Ohml.Vm.Machine.stats) =
    Ohml.Vm.Machine.run_with_stats (E.elaborate src)
  in
  stats.translations

let translation_cache () =
  Alcotest.(check int)
    "one code value opened three times" 1
    (translations
       {|let p = gen c@Classical { quote c { 1 } } in (p @[]) + (p @[]) + (p @[])|});
  Alcotest.(check int)
    "two code values, one opened twice" 2
    (translations
       {|let mk = fn (u : Int) -> gen c@Classical { quote c capturing (u) { u } } in
let g = mk 2 in
((mk 1) @[]) + (g @[]) + (g @[])|})

let code_values =
  [
    ( "vm_code_values",
      [
        Alcotest.test_case "literal lifting of captured values" `Quick
          literal_lifting;
        Alcotest.test_case "each build names its binders afresh" `Quick
          per_build_names;
        Alcotest.test_case "opening translates a code value once" `Quick
          translation_cache;
      ] );
  ]

let suites = suites @ code_values

(* {1 Quantum segments}

   (D-Init) hands the continuation of an opened region to [Segment] with a
   register of a new frontier. Gates and the measurement accept only a
   register of the frontier the segment runs at ((w4)): a register of another
   one is a state no rule covers, not a failure of the program. *)

module Value = Ohml.Vm.Value
module Segment = Ohml.Vm.Segment

let opened_region src =
  match Ohml.Vm.Machine.run (E.elaborate src) with
  | Value.VInit { var; init; code; _ } -> (var, init, code)
  | v -> Alcotest.failf "expected a crossing, got %s" (Value.to_string v)

let register ~frontier init =
  Value.VQubits { frontier; nqubits = Array.length init; init; gates = [] }

let two_gates =
  "(region { init q = [false; false]; q1 = X 0 q; q2 = CNOT 0 1 q1; meas m = \
   q2; m }) @[]"

let segment_own_frontier () =
  let var, init, code = opened_region two_gates in
  let f = Segment.new_frontier () in
  match Segment.run ~frontier:f code [ (var, register ~frontier:f init) ] with
  | Value.VMeas { reg = Value.VQubits { frontier; gates; _ }; _ } ->
      Alcotest.(check int) "the register's frontier" f frontier;
      Alcotest.(check (list string))
        "gates, newest first" [ "cx 0,1"; "x 0" ]
        (List.map gates ~f:E.render_stmt)
  | v -> Alcotest.failf "expected a measurement, got %s" (Value.to_string v)

let wrong_at_other_frontier src () =
  let var, init, code = opened_region src in
  let f = Segment.new_frontier () in
  let other = Segment.new_frontier () in
  match
    Segment.run ~frontier:f code [ (var, register ~frontier:other init) ]
  with
  | exception Value.Wrong m ->
      Alcotest.(check bool)
        ("(w4): " ^ m) true
        (String.is_prefix m ~prefix:"(w4)")
  | v -> Alcotest.failf "expected (w4), got %s" (Value.to_string v)

let quantum_segment =
  [
    ( "vm_quantum_segment",
      [
        Alcotest.test_case "a segment runs on the register of its frontier"
          `Quick segment_own_frontier;
        Alcotest.test_case "(w4) a gate on a register of another frontier"
          `Quick
          (wrong_at_other_frontier two_gates);
        Alcotest.test_case "(w4) a meas of a register of another frontier"
          `Quick
          (wrong_at_other_frontier
             "(region { init q = [false]; meas m = q; m }) @[]");
      ] );
  ]

let suites = suites @ quantum_segment

(* {1 Stuck states are internal errors}

   A state no rule covers — a binder of a build in progress at an evaluation
   position (w1), a value of the wrong shape for its rule (w3) — is
   [Value.Wrong], not the err of a failing program ([Errors.Runtime_error]).
   Type checking keeps well-typed programs out of them, so these terms are only
   desugared. *)

let desugared src = Ohml.Syntax.Desugar.desugar (Test_lib.Helpers.parse src)

let stuck src () =
  match Ohml.Vm.Machine.run (desugared src) with
  | exception Value.Wrong _ -> ()
  | exception e ->
      Alcotest.failf "expected an internal error, got %s" (Exn.to_string e)
  | v -> Alcotest.failf "expected an internal error, got %s" (Value.to_string v)

let stuck_states =
  [
    ( "vm_stuck_states",
      List.map
        ~f:(fun (name, src) -> Alcotest.test_case name `Quick (stuck src))
        [
          ( "(w1) a binder of the quote in its escape, copied",
            "(gen c@Classical { quote c { fn (x : Int) -> unquote c (let y = x \
             in quote c { y }) } }) @[]" );
          ( "(w1) a binder of the quote in its escape, in a tuple",
            "(gen c@Classical { quote c { fn (x : Int) -> unquote c (let y = \
             (x, 1) in quote c { 2 }) } }) @[]" );
          ( "(w1) a binder of the quote in its escape, as an argument",
            "(gen c@Classical { quote c { fn (x : Int) -> unquote c (let f = \
             fn (u : Int) -> quote c { 2 } in f x) } }) @[]" );
          ("(w3) an operator on operands of another kind", "1 + true");
          ("(w3) a condition that is not a boolean", "if 1 then 2 else 3");
          ("(w3) application of a value that is not a function", "1 2");
          ("(w3) projection of a value that is not a tuple", "(1).0");
          ( "(w3) an array operation on a value that is not an array",
            "array_length 3" );
        ] );
  ]

let suites = suites @ stuck_states

let phase1_arrays =
  [
    ( "vm_arrays",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "let a = array_new 3 7 in array_length a";
          "let a = array_new 3 7 in array_get 1 a";
          "let a = [10; 20; 30] in array_get 2 a";
          "let a = [10; 20; 30] in let b = array_set 1 99 a in array_get 1 b + \
           array_get 1 a";
          (* COW: 99 + 20 = 119 *)
          "let a = [1; 2; 3; 4] in let p = array_split 2 a in array_length \
           (p.0) + array_length (p.1)";
          "let a = array_merge [1; 2] [3; 4] in array_length a";
          "array_length ([] : Array Int)";
        ] );
  ]

let suites = suites @ phase1_arrays

let phase1_tuples =
  [
    ( "vm_tuples",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "(1, 2).0";
          "(1, true, 3).2";
          "let p = (10, 20) in p.0 + p.1";
          "let (x, y) = (3, 4) in x * y";
          "let (a, (b, c)) = (1, (2, 3)) in a + b + c";
          "()";
        ] );
  ]

let suites = suites @ phase1_tuples

let phase1_tuple_tail =
  [
    ( "vm_tuple_tail",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "(7, 8)";
          (* Tuple in tail position *)
          "(7, 8).1";
          (* TupleProj in tail position *)
          "let f = fn (x : Int) -> (x, x + 1) in (f 5).0";
        ] );
  ]

let suites = suites @ phase1_tuple_tail

let phase1_corpus =
  [
    ( "vm_classical_corpus",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree src))
        [
          "let rec fact = fn (n : Int) -> if n <= 1 then 1 else n * fact (n - \
           1) in fact 10";
          "let rec gcd = fn (a : Int) -> fn (b : Int) -> if b = 0 then a else \
           gcd b (a % b) in gcd 48 36";
          "let rec range_sum = fn (lo : Int) -> fn (hi : Int) -> if lo > hi \
           then 0 else lo + range_sum (lo + 1) hi in range_sum 1 50";
          "let compose = fn (f : Int -> Int) -> fn (g : Int -> Int) -> fn (x : \
           Int) -> f (g x) in compose (fn (a : Int) -> a + 1) (fn (b : Int) -> \
           b * 2) 10";
          "let a = array_new 5 0 in let b = array_set 2 42 a in array_get 2 b \
           + array_get 0 b";
        ] );
  ]

let suites = suites @ phase1_corpus

let agree_q src () =
  Alcotest.(check bool) src true (Test_lib.Helpers.vm_agrees_quantum src)

let phase2_harness_smoke =
  [
    ( "vm_quantum_harness_smoke",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree_q src))
        [ "1 + 2"; "let x = 5 in x * x" ] );
  ]

let suites = suites @ phase2_harness_smoke

let phase2_quantum =
  [
    ( "vm_quantum",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree_q src))
        [
          (* straight-line quantum programs *)
          {|run { init q = [false]; q1 = X 0 q; meas m = q1; m }|};
          {|run { init q = [true; false]; q1 = CNOT 0 1 q; meas m = q1; m }|};
          {|run { init q = [false; true]; q1 = H 0 q; q2 = H 1 q1; q3 = CNOT 0 1 q2;
                  q4 = H 0 q3; meas m = q4; m }|};
          {|run { init q = [false; false]; q1 = H 0 q; q2 = CNOT 0 1 q1; meas m = q2; m }|};
          (* in-region discriminator: X^2 -> identity (occurrence multiplicity) *)
          {|run { init q = [false];
                  q1 = (let c = gen qc@Quantum { quote qc { fn (p : Qubits) -> X 0 p } }
                        in (c @[]) q);
                  q2 = (let c = gen qc@Quantum { quote qc { fn (p : Qubits) -> X 0 p } }
                        in (c @[]) q1);
                  meas m = q2; m }|};
        ] );
  ]

let suites = suites @ phase2_quantum

(* Verbatim program strings from test/integration/test_known_outcomes.ml *)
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

let noncommuting_code =
  {|run {
      init q = [false; false];
      q1 = X 0 q;
      q2 = (let c = gen qc@Quantum { quote qc { fn (p : Qubits) -> CNOT 0 1 p } }
            in (c @[]) q1);
      meas m = q2;
      r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0); r
  }|}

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

let rr1_2dyn_splice_code =
  {|let c1 = gen q@Quantum { quote q { fn (r : Qubits) -> X 0 r } } in
let c2 = gen q@Quantum { quote q { fn (r : Qubits) -> CNOT 0 1 r } } in
run { init q = [false; false];
      q1 = splice c1 q;
      q2 = splice c2 q1;
      meas m = q2;
      r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0);
      r }|}

let p6_distinct_targets_compose_code =
  {|let c1 = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 0 q } } in
        let c2 = gen qc@Quantum { quote qc { fn (q : Qubits) -> CNOT 0 1 q } } in
        run {
            init q = [false; false];
            meas m = (c2 @[]) ((c1 @[]) q);
              r = (if array_get 0 m then 1 else 0) +
              (if array_get 1 m then 10 else 0); r
        }|}

(* quantum_loop.ohml and search.ohml program bodies *)
let quantum_loop_code =
  {|let make_circuit = fn (len : Int) ->
  gen q@Quantum {
    let rec build : Int -> Code q Qubits -> Code q Qubits =
      fn (idx : Int) -> fn (qc : Code q Qubits) ->
        if idx = len then qc
        else if idx % 2 = 1 then build (idx+1) (quote q capturing (idx) { X idx (unquote q (qc)) })
        else build (idx+1) qc
    in
    quote q { fn (qreg : Qubits) -> unquote q (build 0 (quote q { qreg })) }
  }
in
let arr = array_new 10 true in
let circuit = make_circuit (array_length arr) in
run {
  init q1 = arr;
  q2 = splice circuit q1;
  meas m = q2;
  m
}|}

let search_code =
  {|let gen_oracle = fn (len : Int) ->
  gen q@Quantum {
    if len = 1 then
      quote q { fn (qreg : Qubits) -> CNOT 0 1 qreg }
    else if len = 2 then
      quote q { fn (qreg : Qubits) -> X 2 (X 1 (X 0 (Toffoli 0 1 2 (X 1 (X 0 qreg))))) }
    else if len = 3 then
      quote q { fn (qreg : Qubits) -> X 3 (X 2 (X 1 (X 0 (Toffoli 0 1 4 (Toffoli 2 4 3 (Toffoli 0 1 4 (X 2 (X 1 (X 0 qreg))))))))) }
    else if len = 4 then
      quote q { fn (qreg : Qubits) -> X 4 (X 3 (X 2 (X 1 (X 0 (Toffoli 0 1 5 (Toffoli 2 5 6 (Toffoli 3 6 4 (Toffoli 2 5 6 (Toffoli 0 1 5 (X 3 (X 2 (X 1 (X 0 qreg))))))))))))) }
    else
      quote q { fn (qreg : Qubits) -> qreg }
  }
in
let make_ancillae = fn (len : Int) ->
  if len <= 2 then ([] : Array Bool)
  else if len = 3 then [false]
  else if len = 4 then [false; false]
  else ([] : Array Bool)
in
let check = fn (arr : Array Bool) ->
  let len = array_length arr in
  let target = [false] in
  let ancillae = make_ancillae len in
  let oracle_poly = gen_oracle len in
  let extended = array_merge (array_merge arr target) ancillae in
  region {
    init q = extended;
    oracle_fn = oracle_poly @[];
    meas result = oracle_fn q;
    bit = array_get len result;
    bit
  }
in
let search = fn (arr : Array Bool) ->
  let rec go =
    fn ((idx, arr_) : Int * Array Bool) ->
      let len = array_length arr_ in
      if len = 1 then idx
      else
        let (first, second) = array_split (len/2) arr_ in
        if run (check first) then go (idx, first)
        else go (idx + array_length first, second)
  in
  go (0, arr)
in
search (array_set 3 true (array_new 8 false))|}

(* feed-forward: a measured bit drives a later region's init *)
let feed_forward_code =
  {|run { init q = [true]; q1 = X 0 q; meas m = q1;
                 init q2 = [array_get 0 m]; q3 = X 0 q2; meas m2 = q3; m2 }|}

let phase2_quantum_full =
  [
    ( "vm_quantum_full",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree_q src))
        [
          occurrence_multiplicity_code;
          cross_gen_compose_code;
          noncommuting_code;
          t1_staged_noncommuting_code;
          rr1_p0_dyn_operand_code;
          rr1_2dyn_splice_code;
          p6_distinct_targets_compose_code;
          quantum_loop_code;
          search_code;
          feed_forward_code;
        ] );
  ]

let suites = suites @ phase2_quantum_full

let vm_bell_support () =
  let src =
    {|run { init q = [false; false]; q1 = H 0 q; q2 = CNOT 0 1 q1; meas m = q2; m }|}
  in
  let elaborated, _, _ = Test_lib.Helpers.parse_and_elaborate src in
  let ok = ref true in
  for _ = 1 to 200 do
    match Ohml.Vm.Machine.run ~backend:Ohml.Jit.Backend.Internal elaborated with
    | Ohml.Vm.Value.VArray [| Ohml.Vm.Value.VBool a; Ohml.Vm.Value.VBool b |] ->
        if not (Bool.equal a b) then ok := false
    | _ -> ok := false
  done;
  Alcotest.(check bool) "Bell support {00,11} via VM internal backend" true !ok

let phase2_born =
  [
    ( "vm_quantum_born",
      [ Alcotest.test_case "Bell support via VM" `Slow vm_bell_support ] );
  ]

let suites = suites @ phase2_born

let phase3_red =
  (* non-empty @[q]: currently raises Compile.unsupported -> red via agree_q *)
  [
    ( "vm_phase3_nonempty",
      [
        Alcotest.test_case "V1 non-empty @[q]" `Quick
          (agree_q
             {|let outer = gen q@Quantum { let inner = gen b@Quantum { quote b { fn (qr : Qubits) -> X 0 qr } } in let cc = inner @[q] in quote q { fn (qr : Qubits) -> unquote q (cc) qr } } in run { init r = [false]; r2 = splice outer r; meas m = r2; m }|});
        Alcotest.test_case "V2 nested @[a]" `Quick
          (agree_q
             {|let twice = gen a@Quantum { let inner = gen b@Quantum { quote b { fn (qr : Qubits) -> X 0 qr } } in quote a { unquote a (inner @[a]) } } in run { init r = [false]; r2 = splice twice r; meas m = r2; m }|});
      ] );
    (* @[] over-peel: poly result, compared by VALUE -> red (eval poly vs VM 99) *)
    ( "vm_phase3_overpeel",
      [
        Alcotest.test_case "raw V3 @[] over-peel" `Quick (fun () ->
            Alcotest.(check bool)
              "poly agrees" true
              (Test_lib.Helpers.vm_value_agrees
                 {|(gen a@Classical { quote a { (gen b@Quantum { quote b { 99 } }) } }) @[]|}));
      ] );
  ]

let suites = suites @ phase3_red

(* --- Phase 3 order/count discriminators ---
   These pin that non-empty @[q] instantiation emits gates in the correct ORDER
   and MULTIPLICITY. Each program is verified on eval first; a gate reorder or
   drop flips the measured integer.

   Non-commuting A (X-then-CNOT via inner @[q]):
     Init |00>. Apply ccx (X 0): |00>->|10>. Apply ccc (CNOT 0 1) — control qubit (index 0) is in state |1>: |10>->|11>.
     Measure: bit0=1, bit1=2 -> r=3. Reversed order (CNOT-then-X) gives r=1.

   Non-commuting B (CNOT-then-X via inner @[q]):
     Same shape; outer unquote nesting swapped so CNOT applies first.
     Init |00>. CNOT 0 1 with control=0: no flip. X 0: |00>->|10>. r=1.
     r=1 != 3 -> a reordering miscompile makes A and B agree on the same wrong value.

   Occurrence-multiplicity (X applied twice via the SAME bound inner @[q]):
     X^2 = I. Init |0>. Apply ccx: |0>->|1>. Apply ccx again: |1>->|0>. r=0.
     If either unquote is silently dropped, one X survives and r=1.
*)
let phase3_discriminators =
  [
    ( "vm_phase3_discriminators",
      List.map
        ~f:(fun src -> Alcotest.test_case src `Quick (agree_q src))
        [
          (* Non-commuting A: X 0 first, CNOT 0 1 second -> r=3. *)
          {|let outer = gen q@Quantum {
  let ix = gen b@Quantum { quote b { fn (qr : Qubits) -> X 0 qr } } in
  let ic = gen b@Quantum { quote b { fn (qr : Qubits) -> CNOT 0 1 qr } } in
  let ccx = ix @[q] in
  let ccc = ic @[q] in
  quote q { fn (qr : Qubits) -> unquote q (ccc) (unquote q (ccx) qr) }
} in
run { init r = [false; false]; r2 = splice outer r; meas m = r2;
  result = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0); result }|};
          (* Non-commuting B: CNOT 0 1 first, X 0 second -> r=1. *)
          {|let outer = gen q@Quantum {
  let ix = gen b@Quantum { quote b { fn (qr : Qubits) -> X 0 qr } } in
  let ic = gen b@Quantum { quote b { fn (qr : Qubits) -> CNOT 0 1 qr } } in
  let ccx = ix @[q] in
  let ccc = ic @[q] in
  quote q { fn (qr : Qubits) -> unquote q (ccx) (unquote q (ccc) qr) }
} in
run { init r = [false; false]; r2 = splice outer r; meas m = r2;
  result = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 2 else 0); result }|};
          (* Occurrence-multiplicity: same inner @[q] (X 0) unquoted twice -> X^2=I -> r=0. *)
          {|let outer = gen q@Quantum {
  let ix = gen b@Quantum { quote b { fn (qr : Qubits) -> X 0 qr } } in
  let ccx = ix @[q] in
  quote q { fn (qr : Qubits) -> unquote q (ccx) (unquote q (ccx) qr) }
} in
run { init r = [false]; r2 = splice outer r; meas m = r2;
  result = (if array_get 0 m then 1 else 0); result }|};
        ] );
  ]

let suites = suites @ phase3_discriminators

(* [g @[]] has a crossing layer, which does not persist into another region:
   [g] is left out of that region's capture set and its use there is a
   cross-stage reference. Keeping it would hold two registers alive at once, so
   neither engine is asked to run these programs. *)
let empty_inst_crossing =
  let deferred_meas body =
    Printf.sprintf
      {|let g = (region { init x = [false]; x1 = X 0 x; meas m = x1; m }) @[] in
run { init r = [false]; k = g @[]; meas m0 = r; %s }|}
      body
  in
  let rejected src () =
    match Test_lib.Helpers.parse_and_elaborate src with
    | _ -> Alcotest.failf "expected a type error: %s" src
    | exception Ohml.Typing.Error.Type_error e ->
        let msg = Ohml.Typing.Error.to_string e in
        if
          not
            (String.is_prefix msg
               ~prefix:"Variable g bound at stage [] cannot be used at stage")
        then Alcotest.failf "wrong type error: %s" msg
  in
  [
    ( "vm_empty_inst_crossing_rejected",
      [
        Alcotest.test_case "deferred measurement opened by @[]" `Quick
          (rejected (deferred_meas "a = k @[]; (m0, a)"));
        Alcotest.test_case "deferred measurement opened by run" `Quick
          (rejected (deferred_meas "a = run k; (m0, a)"));
        Alcotest.test_case "deferred measurement opened twice" `Quick
          (rejected (deferred_meas "a = k @[]; b = run k; (a, b)"));
        Alcotest.test_case "deferred measurement returned to dispatch" `Quick
          (rejected (deferred_meas "k"));
      ] );
  ]

let suites = suites @ empty_inst_crossing

(* [run] of a bare code layer, whose classifier is bound by an enclosing [gen],
   is a type error: dispatch has no binder to open, and running the quote would
   execute code under a classifier that is still bound outside. Neither engine
   is asked to run these programs. *)
let dispatch_bare_code =
  let rejected src () =
    match Test_lib.Helpers.parse_and_elaborate src with
    | _ -> Alcotest.failf "expected a type error: %s" src
    | exception Ohml.Typing.Error.Type_error e ->
        Alcotest.(check string)
          src "dispatch expects a layer type ∀α@W. ⊳α τ, got ⊳c@C Int"
          (Ohml.Typing.Error.to_string e)
  in
  [
    ( "dispatch_bare_code_rejected",
      [
        Alcotest.test_case "run of a quote under an erased classifier" `Quick
          (rejected "(gen c@Classical { run (quote c { 1 }) }) @[]");
        Alcotest.test_case "same, after a measurement" `Quick
          (rejected
             {|run { init r = [false]; meas m = r;
  x = (gen c@Classical { run (quote c { 2 }) }) @[]; y = x + 1; y }|});
        Alcotest.test_case "run of a let-bound quote, instantiated twice" `Quick
          (rejected
             {|let p = gen c@Classical { let k = quote c { 5 } in run k } in
let a = p @[] in let b = p @[] in a + b|});
      ] );
  ]

let suites = suites @ dispatch_bare_code

(* Terms reach the compiler without [uniquify] here, so the same binder name
   occurs in nested and sibling scopes and must resolve lexically. *)
let scoping_int src expected () =
  let term = Ohml.Syntax.Desugar.desugar (Test_lib.Helpers.parse src) in
  match Ohml.Vm.Machine.run term with
  | Ohml.Vm.Value.VInt n -> Alcotest.(check int) src expected n
  | _ -> Alcotest.fail "expected VInt"

let scope_restoration =
  [
    ( "vm_scope_restoration",
      [
        Alcotest.test_case "let shadowing in a let value" `Quick
          (scoping_int "let t = 1 in let u = (let t = 2 in t) in t" 1);
        Alcotest.test_case "lambda parameter shadowing" `Quick
          (scoping_int
             "let x = 1 in let f = fn (x : Int) -> x in let y = f 2 in x" 1);
        Alcotest.test_case "tuple pattern shadowing" `Quick
          (scoping_int
             "let a = 1 in let u = (let (a, b) = (5, 6) in a + b) in a" 1);
        Alcotest.test_case "let rec parameter shadows outer name" `Quick
          (scoping_int
             "let n = 7 in let rec f = fn (n : Int) -> if n <= 0 then 0 else f \
              (n - 1) in let r = f 3 in n + r"
             7);
        Alcotest.test_case "let rec name shadows outer name" `Quick
          (scoping_int
             "let f = 10 in let u = (let rec f = fn (k : Int) -> k in f 1) in f"
             10);
        Alcotest.test_case "sibling scopes bind the same name" `Quick
          (scoping_int
             "let a = (let t = 2 in t) in let b = (let t = 3 in t) in a * 10 + \
              b"
             23);
        Alcotest.test_case "sibling if-branches bind the same name" `Quick
          (scoping_int
             "let c = true in let r = (if c then (let t = 4 in t) else (let t \
              = 5 in t)) in let t = 9 in r + t"
             13);
        Alcotest.test_case "closure captures outer binding, sibling rebinds"
          `Quick
          (scoping_int
             "let x = 1 in let f = fn (y : Int) -> x + y in let z = (let x = \
              100 in x) in let w = f 10 in w + z"
             111);
        Alcotest.test_case "closure under a shadowing binder" `Quick
          (scoping_int
             "let x = 1 in let g = (let x = 50 in fn (y : Int) -> x + y) in \
              let r = g 1 in r + x"
             52);
      ] );
  ]

let suites = suites @ scope_restoration

let scope_restoration_branches =
  [
    ( "vm_scope_restoration_branches",
      [
        Alcotest.test_case "let value if reads the outer binding it shadows"
          `Quick
          (scoping_int "let x = 1 in let x = (if true then x else 2) in x" 1);
        Alcotest.test_case "let value if, else branch reads the outer binding"
          `Quick
          (scoping_int "let x = 1 in let x = (if false then 7 else x) in x" 1);
        Alcotest.test_case "tuple pattern over an if reading the outer binding"
          `Quick
          (scoping_int
             "let x = 1 in let (x, y) = (if true then (x, 3) else (4, 5)) in x \
              + y"
             4);
        Alcotest.test_case "nested ifs in a shadowing let value" `Quick
          (scoping_int
             "let x = 1 in let x = (if true then (if true then x else 3) else \
              2) in x"
             1);
        Alcotest.test_case "tail if, then-branch let does not leak (then taken)"
          `Quick
          (scoping_int "let x = 1 in if true then (let x = 2 in x) else x" 2);
        Alcotest.test_case "tail if, then-branch let does not leak (else taken)"
          `Quick
          (scoping_int "let x = 1 in if false then (let x = 2 in x) else x" 1);
        Alcotest.test_case "tail if, then-branch let rec does not leak" `Quick
          (scoping_int
             "let f = 5 in if false then (let rec f = fn (k : Int) -> k in f \
              1) else f"
             5);
        Alcotest.test_case "tail if, else-branch let does not leak (then taken)"
          `Quick
          (scoping_int "let x = 1 in if true then x else (let x = 2 in x)" 1);
        Alcotest.test_case "tail if, else-branch let does not leak (else taken)"
          `Quick
          (scoping_int "let x = 1 in if false then x else (let x = 2 in x)" 2);
        Alcotest.test_case "tail if, else-branch let rec does not leak" `Quick
          (scoping_int
             "let f = 5 in if true then f else (let rec f = fn (k : Int) -> k \
              in f 1)"
             5);
        Alcotest.test_case "tail let rec shadows and is the result" `Quick
          (scoping_int "let f = 5 in let rec f = fn (k : Int) -> k + 1 in f 1" 2);
        Alcotest.test_case "tuple parameter shadows an outer name" `Quick
          (scoping_int
             "let a = 1 in let f = fn ((a, b) : Int * Int) -> a + b in let r = \
              f (2, 3) in a + r"
             6);
        Alcotest.test_case "tuple parameter's name is shadowed afterwards"
          `Quick
          (scoping_int
             "let a = 1 in let f = fn ((a, b) : Int * Int) -> a + b in let r = \
              f (2, 3) in let a = 10 in a + r"
             15);
        Alcotest.test_case "wildcard parameter captures an outer name" `Quick
          (scoping_int
             "let a = 7 in let f = fn (_ : Int) -> a in let r = f 0 in let a = \
              1 in r + a"
             8);
      ] );
  ]

let suites = suites @ scope_restoration_branches

(* {1 Depth of a quantum segment}

   Spliced code is not in ANF, so [Segment] recurses as deep as the code is
   nested: a chain of n gates is n levels. It must not hit a stack limit at a
   size well past what a native stack holds, and a function's cost must not
   grow with the size of the code around it. The small versions pin the same
   programs to eval. *)

let gate_chain n =
  Printf.sprintf
    {|let mk = fn (len : Int) ->
  gen q@Quantum {
    let rec build : Int -> Code q Qubits -> Code q Qubits =
      fn (idx : Int) -> fn (qc : Code q Qubits) ->
        if idx = len then qc
        else build (idx + 1) (quote q { X 0 (unquote q (qc)) })
    in
    quote q { fn (qreg : Qubits) -> unquote q (build 0 (quote q { qreg })) }
  }
in
let circuit = mk %d in
run { init reg = [false]; reg2 = splice circuit reg; meas m = reg2; m }|}
    n

let lambda_chain n =
  Printf.sprintf
    {|let mk = fn (len : Int) ->
  gen q@Quantum {
    let rec build : Int -> Code q (Qubits -> Qubits) -> Code q (Qubits -> Qubits) =
      fn (i : Int) -> fn (acc : Code q (Qubits -> Qubits)) ->
        if i = len then acc
        else build (i + 1) (quote q { fn (p : Qubits) -> unquote q (acc) (X 0 p) })
    in build 0 (quote q { fn (p : Qubits) -> p })
  }
in
let c = mk %d in
run { init r = [false]; r1 = splice c r; meas m = r1; m }|}
    n

let one_job_of_x n src () =
  let o = E.run_vm ~oracle:E.simulate (E.elaborate src) in
  (match o.result with
  | Ok v ->
      Alcotest.(check string)
        "value"
        (if n % 2 = 0 then "[false]" else "[true]")
        (E.render_value v)
  | Error f -> Alcotest.failf "the VM failed: %s" (E.render_failure f));
  match o.jobs with
  | [ j ] ->
      Alcotest.(check int) "gates in the job" n (List.length j.gates);
      Alcotest.(check bool)
        "every gate is x 0" true
        (List.for_all j.gates ~f:(fun g -> String.equal (E.render_stmt g) "x 0"))
  | js -> Alcotest.failf "expected one job, got %d" (List.length js)

let engines_agree src () =
  match E.engines_agree (E.elaborate src) with
  | Ok _ -> ()
  | Error m -> Alcotest.fail m

let segment_depth =
  [
    ( "vm_segment_depth",
      [
        Alcotest.test_case "a spliced chain of 300000 gates" `Slow
          (one_job_of_x 300_000 (gate_chain 300_000));
        Alcotest.test_case "a spliced chain of 20000 nested λ applications"
          `Slow
          (one_job_of_x 20_000 (lambda_chain 20_000));
        Alcotest.test_case "a chain of 200 gates agrees with eval" `Quick
          (engines_agree (gate_chain 200));
        Alcotest.test_case
          "a chain of 50 nested λ applications agrees with eval" `Quick
          (engines_agree (lambda_chain 50));
      ] );
  ]

let suites = suites @ segment_depth

(* {1 (D-Quote) at a quantum frontier}

   A segment whose value is a quantum generator of code is opened by dispatch
   at the same frontier with [Segment] ((D-Quote)). The type checker rejects
   the programs that end there without a measurement, and a register cannot be
   captured into the code, so no well-typed program reaches the rule; this
   desugared term does. *)

let dquote_at_quantum_frontier () =
  match
    Ohml.Vm.Machine.run
      (desugared
         "run { init q = [false]; (gen b@Quantum { quote b { (1, true) } }) }")
  with
  | Value.VTuple [ Value.VInt 1; Value.VBool true ] -> ()
  | v -> Alcotest.failf "expected (1, true), got %s" (Value.to_string v)

let suites =
  suites
  @ [
      ( "vm_dispatch",
        [
          Alcotest.test_case
            "(D-Quote) at a quantum frontier opens with Segment" `Quick
            dquote_at_quantum_frontier;
        ] );
    ]
