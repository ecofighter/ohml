(** Fixed staged programs that tell a correct staged evaluator from a plausible
    wrong one, run on both engines through {!Test_lib.Engines}.

    - Hygiene: code built under a binder and carried out of it (by recursion, a
      function, an array, a tuple) must keep referring to its own binder when it
      is spliced under another binder of the same name.
    - Quantum segments: call-by-value evaluation (discarded gates are checked),
      staging at a quantum stage, the measurement's continuation, and a quote
      without a clause inside a region.
    - A [gen] body runs once, when the [gen] is reached.
    - Programs whose behaviour changed with the build-at-quote semantics.
    - A crossing's right-hand side runs when the crossing is reached.

    Each test pins the value and the jobs, and checks that eval and vm agree. *)

open! Base
module E = Test_lib.Engines

type expected =
  | Value of string  (** the rendered final value *)
  | Fails of string  (** the rendered failure, e.g. [err(division by zero)] *)

type case = {
  name : string;
  source : string;
  expected : expected;
  jobs : string list;  (** rendered with {!E.render_job}, in order *)
}

let render_result (o : E.outcome) =
  match o.result with
  | Ok v -> Value (E.render_value v)
  | Error f -> Fails (E.render_failure f)

let expected_to_string = function Value v -> v | Fails f -> f

let check_case (c : case) () =
  let elaborated = E.elaborate c.source in
  List.iter [ E.Eval; E.Vm ] ~f:(fun engine ->
      let o = E.run ~oracle:E.simulate engine elaborated in
      let label what =
        Printf.sprintf "%s: %s %s" c.name (E.engine_name engine) what
      in
      Alcotest.(check string)
        (label "result")
        (expected_to_string c.expected)
        (expected_to_string (render_result o));
      Alcotest.(check (list string))
        (label "jobs") c.jobs
        (List.map o.jobs ~f:E.render_job));
  match E.engines_agree ~oracle:E.simulate elaborated with
  | Ok _ -> ()
  | Error m -> Alcotest.failf "%s: engines disagree\n%s" c.name m

let to_tests cases =
  List.map cases ~f:(fun c -> Alcotest.test_case c.name `Quick (check_case c))

(** {1 Hygiene} *)

let hygiene =
  [
    (* Two [let t] built by the same recursion: the inner splice refers to the
       outer [t] (2), the innermost to the inner one (1): 2 + (1 + 0). *)
    {
      name = "nested let t from recursion (d01)";
      source =
        {|let p = gen c@Classical {
  let rec two : Int -> Code c Int -> Code c Int =
    fn (n : Int) -> fn (a : Code c Int) ->
      if n = 0 then a
      else quote c capturing (n) { let t = n in
             unquote c (two (n - 1) (quote c { t + unquote c (a) })) }
  in two 2 (quote c { 0 }) } in
p @[]|};
      expected = Value "3";
      jobs = [];
    };
    (* The same code spliced twice, through a wrapper applied twice:
       wrap (wrap id) 1 = wrap id 10 ... = 1022. *)
    {
      name = "same code spliced twice (d02)";
      source =
        {|let p = gen c@Classical {
  let id = quote c { fn (x : Int) -> x + 1 } in
  let wrap = fn (k : Code c (Int -> Int)) -> quote c { fn (x : Int) -> (unquote c (k)) ((unquote c (k)) (x * 10)) } in
  wrap (wrap id) } in
(p @[]) 1|};
      expected = Value "1022";
      jobs = [];
    };
    (* Open code [x] leaks out through a function and is spliced under an inner
       [fn x]; it must still mean the outer [x] (1), not the inner one (2). *)
    {
      name = "leaked open code under a same-named binder (d03)";
      source =
        {|let p = gen c@Classical {
  quote c { fn (x : Int) ->
    unquote c (let leak = (fn (u : Int) -> quote c { x }) in
               quote c { fn (x : Int) -> unquote c (leak 0) }) } } in
((p @[]) 1) 2|};
      expected = Value "1";
      jobs = [];
    };
    {
      name = "run of closed code inside an escape under a binder (d04)";
      source =
        {|let p = gen c@Classical {
  quote c { fn (x : Int) ->
    unquote c (let v = run (gen d@Classical { quote d { 7 } }) in quote c capturing (v) { x + v }) } } in
(p @[]) 1|};
      expected = Value "8";
      jobs = [];
    };
    (* Open code carried in an array: element 1 is [X 1 x]. *)
    {
      name = "open code carried in an array (b04)";
      source =
        {|let c = gen q@Quantum { quote q { fn (x : Qubits) ->
  unquote q (let a = [quote q { X 0 x }; quote q { X 1 x }] in array_get 1 a) } } in
run { init r = [false; false]; r1 = splice c r; meas m = r1; m }|};
      expected = Value "[false; true]";
      jobs = [ "job(2, 00, [x 1])" ];
    };
    (* Open code carried in a tuple next to a function over code. *)
    {
      name = "open code carried in a tuple with a function (b05)";
      source =
        {|let c = gen q@Quantum { quote q { fn (x : Qubits) ->
  unquote q (let p = (quote q { X 0 x }, fn (k : Code q Qubits) -> quote q { X 1 (unquote q (k)) }) in p.1 p.0) } } in
run { init r = [false; false]; r1 = splice c r; meas m = r1; m }|};
      expected = Value "[true; true]";
      jobs = [ "job(2, 00, [x 0; x 1])" ];
    };
    (* A recursive function calls itself in an escape under its own [let t],
       passing code that refers to the caller's [t]: f 1 builds
       [let t1 = 11 in let t2 = 10 in t1]. Capturing gives 10. *)
    {
      name = "recursion passes code over its own let t";
      source =
        {|let p = gen c@Classical {
  let rec f : Int -> Code c Int -> Code c Int = fn (n : Int) -> fn (acc : Code c Int) ->
    quote c capturing (n) { let t = n + 10 in unquote c (if n = 0 then acc else f (n - 1) (quote c { t })) }
  in f 1 (quote c { 0 }) } in
p @[]|};
      expected = Value "11";
      jobs = [];
    };
    (* The same at a quantum stage: [let t1 = X 1 r in let t0 = X 0 r in t1]
       leaves only X 1 on the result. Capturing would give X 0. *)
    {
      name = "recursion passes code over its own let t, quantum";
      source =
        {|let circ = gen q@Quantum {
  let rec f : Int -> Code q Qubits -> Code q Qubits -> Code q Qubits =
    fn (k : Int) -> fn (base : Code q Qubits) -> fn (a : Code q Qubits) ->
      quote q capturing (k) { let t = X k (unquote q (base)) in
        unquote q (if k < 1 then a else f (k - 1) base (quote q { t })) } in
  quote q { fn (r : Qubits) -> unquote q (f 1 (quote q { r }) (quote q { r })) } } in
run { init reg = [false; false]; reg2 = splice circ reg; meas m = reg2; m }|};
      expected = Value "[false; true]";
      jobs = [ "job(2, 00, [x 1])" ];
    };
  ]

(** {1 Staging at a quantum stage} *)

let quantum_stage =
  [
    (* Quantum code made, renamed and spliced twice between init and meas. *)
    {
      name = "gen, quote, escape, @[b] and @[] at a quantum stage";
      source =
        {|run { init q = [false];
      q1 = (let c1 = gen a@Quantum { quote a { fn (p : Qubits) -> X 0 p } } in
            let c2 = gen b@Quantum { quote b { fn (p : Qubits) ->
                       (unquote b (c1 @[b])) ((unquote b (c1 @[b])) p) } } in
            (c2 @[]) q);
      meas m = q1; m }|};
      expected = Value "[false]";
      jobs = [ "job(1, 0, [x 0; x 0])" ];
    };
    (* The inner quote has no clause and uses [y] through the licence the
       region infers for it. *)
    {
      name = "quote without a clause uses the region's inferred licence";
      source =
        {|let y = 0 in
run { init reg = [false];
      reg2 = splice (gen qc@Quantum { quote qc { fn (p : Qubits) -> X y p } }) reg;
      meas m = reg2; m }|};
      expected = Value "[true]";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* A quantum segment is evaluated call by value: [t] and the pair are
       evaluated once, the curried function is applied to the projections, and
       [dd], whose register is never used again, still runs (on a register
       that is then dropped, so its H is not in the job). *)
    {
      name = "quantum-stage let, tuple, curried function and a discarded gate";
      source =
        {|run { init q = [false; false; false];
      q1 = (let t = X 0 q in
            let pr = (CNOT 0 1 t, 2) in
            let f = fn (i : Int) -> fn (p : Qubits) -> X i p in
            let dd = H 1 q in
            f pr.1 pr.0);
      meas m = q1; m }|};
      expected = Value "[true; true; true]";
      jobs = [ "job(3, 000, [x 0; cx 0,1; x 2])" ];
    };
    (* (E-Gate) checks ok_κ on every gate evaluated, also one whose register is
       discarded: a reducer that drops unused lets would return [false]. *)
    {
      name = "discarded gate with an index out of range";
      source = {|run { init q = [false]; r1 = X 5 q; meas m = q; m }|};
      expected = Fails "err(invalid gate arguments)";
      jobs = [];
    };
    {
      name = "discarded gate with a repeated index";
      source =
        {|run { init q = [false; false]; r1 = CNOT 1 1 q; meas m = q; m }|};
      expected = Fails "err(invalid gate arguments)";
      jobs = [];
    };
    (* A λ is a value and a quote's body is only built: their bad gates are
       never evaluated. *)
    {
      name = "bad gates in a function never applied and in code never opened";
      source =
        {|run { init q = [false];
      q1 = (let f = fn (i : Int) -> fn (p : Qubits) -> X i p in
            let g = f 7 in
            let c = gen a@Quantum { quote a { fn (p : Qubits) -> X 5 p } } in
            X 0 q);
      meas m = q1; m }|};
      expected = Value "[true]";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* (B-Esc1) at a quantum frontier: building the quote evaluates the escape,
       whose gate fails, although the code is never opened. *)
    {
      name = "bad gate in an escape of a quote built at a quantum stage";
      source =
        {|run { init q = [false];
      q1 = (let c = gen a@Quantum { quote a { fn (p : Qubits) ->
                      unquote a (let z = X 5 q in quote a { p }) } } in
            X 0 q);
      meas m = q1; m }|};
      expected = Fails "err(invalid gate arguments)";
      jobs = [];
    };
    (* A depth-2 quote built at a quantum stage: the inner escape
       [unquote a (…)] under [unquote b] is an escape at depth 1 of the
       template, evaluated when [quote a] is built; [unquote b] is kept and
       runs when the opened code builds [quote b]. X 1 comes before X 0. *)
    {
      name = "depth-2 quote at a quantum stage with an inner escape";
      source =
        {|run { init r = [false; false];
      r1 = (let u = gen a@Quantum { quote a { gen b@Quantum { quote b { fn (s : Qubits) ->
                 X 0 (unquote b (unquote a (quote a { quote b { X 1 s } }))) } } } } in
            ((u @[]) @[]) r);
      meas m = r1; m }|};
      expected = Value "[true; true]";
      jobs = [ "job(2, 00, [x 1; x 0])" ];
    };
    (* (E-Meas) builds the classical continuation at the quantum frontier. It
       carries an array and an integer captured outside the region, and a
       classical generator built inside the quantum segment (its escape
       evaluated there), all opened only after the measurement. *)
    {
      name = "meas continuation carries an array, an integer and code";
      source =
        {|let arr = [5; 6] in
let n = 3 in
run { init q = [false; false]; q1 = X 0 q;
      k = gen c@Classical { quote c { fn (x : Int) -> x * unquote c (quote c { n }) + array_get 1 arr } };
      q2 = CNOT 0 1 q1;
      meas m = q2; r = (k @[]) 4; (m, r) }|};
      expected = Value "([true; true], 18)";
      jobs = [ "job(2, 00, [x 0; cx 0,1])" ];
    };
  ]

(** {1 Behaviour that changed with build-at-quote semantics}

    A quote is built when it is reached: the escapes in it run then, once,
    whether or not the code is ever used or the branch holding them taken; and a
    [gen] body runs once when the [gen] is reached, not at every instantiation.
    The engines used to run escapes when the code ran and the [gen] body at
    every instantiation. *)

let behaviour_differences =
  [
    (* [run] inside an escape. The program opens the code once and calls the
       result twice; the escape ran once, when the quote was built. *)
    {
      name = "run inside an escape";
      source =
        {|let p = gen c@Classical { quote c { fn (u : Int) ->
  unquote c (let b = run { init r = [false]; r1 = X 0 r; meas m = r1; x = array_get 0 m; x } in quote c capturing (b) { b }) } } in
let f = p @[] in
(f 0, f 1)|};
      expected = Value "(true, true)";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* [run] inside a [gen] body; the generator is opened twice, the body ran
       once, when the [gen] was reached. *)
    {
      name = "run inside a gen body";
      source =
        {|let p = gen c@Classical {
  let b = run { init q = [false]; q1 = X 0 q; meas m = q1; r = array_get 0 m; r } in
  quote c capturing (b) { b } } in
(p @[], p @[])|};
      expected = Value "(true, true)";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* A failing escape in a branch that is not taken: building the quote runs
       it. *)
    {
      name = "failure inside an escape of an untaken branch";
      source =
        {|let c = gen c@Classical { quote c { fn (b : Bool) -> if b then 1 else unquote c (let z = 1 / 0 in quote c capturing (z) { z }) } } in
(c @[]) true|};
      expected = Fails "err(division by zero)";
      jobs = [];
    };
    (* A failing escape in code that is opened but whose function is never
       called. *)
    {
      name = "failure inside an escape of code never called";
      source =
        {|let c = gen c@Classical { quote c { fn (b : Bool) -> unquote c (let z = 1 / 0 in quote c capturing (z) { z }) } } in
let f = c @[] in 7|};
      expected = Fails "err(division by zero)";
      jobs = [];
    };
    (* A failing escape in a quote that is never opened. *)
    {
      name = "failure inside an escape of a quote never opened";
      source =
        {|let c = gen c@Classical { quote c { unquote c (let z = 1 / 0 in quote c capturing (z) { z }) } } in
7|};
      expected = Fails "err(division by zero)";
      jobs = [];
    };
    (* A recursion stopped by an [if] inside the quote no longer terminates
       (every escape runs while building), so the recursion is stopped by an
       [if] around the quotes, at the generator's stage. *)
    {
      name = "recursion stopped by an if around the quotes";
      source =
        {|let circ = gen c@Classical {
  let rec go : Int -> Code c Int = fn (n : Int) ->
    if n = 0 then quote c { 0 }
    else quote c capturing (n) { 1 + unquote c (go (n - 1)) }
  in go 3 } in
circ @[]|};
      expected = Value "3";
      jobs = [];
    };
  ]

(** {1 A [gen] body runs once, when the [gen] is reached}

    (E-Gen) evaluates the body to a value Λα.v; (E-InsE) and (E-InsR) act on
    that value and never run the body again. So the effects of the body (a [run]
    and its job, a failure) happen exactly once per arrival at the [gen],
    whether the generator is then instantiated never, once or many times. *)

let run_x0 =
  "run { init q = [false]; q1 = X 0 q; meas m = q1; r = array_get 0 m; r }"

let gen_with_run =
  Printf.sprintf
    {|let p = gen c@Classical {
  let b = %s in
  quote c capturing (b) { if b then 1 else 0 } } in
|}
    run_x0

let gen_body_once =
  [
    {
      name = "run in a gen body, never instantiated";
      source = gen_with_run ^ "7";
      expected = Value "7";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    {
      name = "run in a gen body, opened once";
      source = gen_with_run ^ "p @[]";
      expected = Value "1";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    {
      name = "run in a gen body, opened three times";
      source = gen_with_run ^ "(p @[], p @[], p @[])";
      expected = Value "(1, 1, 1)";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* (E-InsR) renames the evaluated value; it does not re-run the body. *)
    {
      name = "run in a gen body, renamed three times";
      source =
        gen_with_run
        ^ {|let s = gen d@Classical { quote d {
  (unquote d (p @[d])) + (unquote d (p @[d])) + (unquote d (p @[d])) } } in
s @[]|};
      expected = Value "3";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* One arrival per call: the jobs follow the calls (qubits 0, 1, 2), not
       the instantiations (2, 0, 0). *)
    {
      name = "gen in a function body runs once per call";
      source =
        {|let mk = fn (i : Int) -> gen c@Classical {
  let b = run { init q = [false; false; false]; q1 = X i q; meas m = q1; r = array_get i m; r } in
  quote c capturing (b) { b } } in
let g0 = mk 0 in
let g1 = mk 1 in
let g2 = mk 2 in
(g2 @[], g0 @[], g0 @[])|};
      expected = Value "(true, true, true)";
      jobs =
        [ "job(3, 000, [x 0])"; "job(3, 000, [x 1])"; "job(3, 000, [x 2])" ];
    };
    {
      name = "failure in a gen body never instantiated";
      source =
        {|let p = gen c@Classical { let z = 1 / 0 in quote c capturing (z) { z } } in
7|};
      expected = Fails "err(division by zero)";
      jobs = [];
    };
    (* The failure comes after the body's [run], at the [gen]. *)
    {
      name = "failure after a run in a gen body";
      source =
        Printf.sprintf
          {|let p = gen c@Classical {
  let b = %s in
  let z = 1 / (if b then 0 else 1) in
  quote c capturing (z) { z } } in
7|}
          run_x0;
      expected = Fails "err(division by zero)";
      jobs = [ "job(1, 0, [x 0])" ];
    };
    (* Small versions of the VM's 300000-iteration block-store test, for eval. *)
    {
      name = "loop of @[] and run of generators";
      source =
        {|let p = gen c@Classical { quote c { 1 } } in
let rec loop : Int -> Int -> Int = fn (n : Int) -> fn (acc : Int) ->
  if n = 0 then acc
  else loop (n - 1) (acc + p @[] + run (gen d@Classical { quote d { 1 } }))
in loop 20 0|};
      expected = Value "40";
      jobs = [];
    };
    {
      name = "loop of runs of a region";
      source =
        {|let rec loop : Int -> Int -> Int = fn (n : Int) -> fn (acc : Int) ->
  if n = 0 then acc
  else loop (n - 1) (acc + run { init q = [false]; q1 = X 0 q; meas m = q1;
                                 r = if array_get 0 m then 1 else 0; r })
in loop 3 0|};
      expected = Value "3";
      jobs = [ "job(1, 0, [x 0])"; "job(1, 0, [x 0])"; "job(1, 0, [x 0])" ];
    };
  ]

(** {1 A crossing's right-hand side runs when the crossing is reached}

    (E-Gen) and (E-Init) evaluate the [init] right-hand side once, when [r @[]]
    opens a region's quote layer and reaches its crossing; dispatching the
    crossing later only starts the quantum segment. *)

let rhs_region =
  "region { init q = [run { init q0 = [false; false]; q1 = X 1 q0; meas m0 = \
   q1; r0 = array_get 1 m0; r0 }]; meas m = q; m }"

let crossing_reached =
  [
    {
      name = "failing init right-hand side, crossing never dispatched";
      source =
        {|let r = region { init q = [(1 / 0) = 0]; meas m = q; m } in
let x = r @[] in
5|};
      expected = Fails "err(division by zero)";
      jobs = [];
    };
    (* The right-hand side's job comes at [r @[]], before the later region's. *)
    {
      name = "init right-hand side runs before a later run";
      source =
        Printf.sprintf
          {|let r = %s in
let x = r @[] in
let z = run { init q = [false; false; false]; q1 = X 2 q; meas m = q1; r = array_get 2 m; r } in
(run x, z)|}
          rhs_region;
      expected = Value "([true], true)";
      jobs = [ "job(2, 00, [x 1])"; "job(3, 000, [x 2])"; "job(1, 1, [])" ];
    };
    {
      name = "init right-hand side runs once for two dispatches";
      source =
        Printf.sprintf {|let r = %s in
let x = r @[] in
(run x, run x)|}
          rhs_region;
      expected = Value "([true], [true])";
      jobs = [ "job(2, 00, [x 1])"; "job(1, 1, [])"; "job(1, 1, [])" ];
    };
  ]

(* An opened region is a crossing value, not a generator: eval's value is the
   crossing itself, so the two engines' values must have the same form and be
   equal up to α. Its rendering names binders, which differ between engines, so
   the value is not pinned as a string. *)
let opened_region_value () =
  let elaborated =
    E.elaborate
      {|let r = region { init q = [false]; meas m = q; m } in
(r @[], 1)|}
  in
  (match E.engines_agree elaborated with
  | Ok _ -> ()
  | Error m -> Alcotest.failf "engines disagree\n%s" m);
  List.iter [ E.Eval; E.Vm ] ~f:(fun engine ->
      match (E.run engine elaborated).result with
      | Ok
          (E.Tuple [ E.Code { form = E.Quote_code; term = Some _; _ }; E.Int 1 ])
        ->
          ()
      | _ ->
          Alcotest.failf "%s: expected (a crossing code value, 1)"
            (E.engine_name engine))

(** {1 Captured generators of tuples and arrays of code}

    A generator whose value is a tuple or an array of code is closed code-like
    and may be captured; it becomes a literal of the code that captures it, also
    of a measurement's continuation built in a quantum segment. *)

let pair_gen = "let g = gen a@Classical { (quote a { 1 }, quote a { 2 }) } in\n"

let sum_of_g =
  "let h = gen e@Classical { let t = g @[e] in quote e { unquote e (t.0) + \
   unquote e (t.1) } } in"

let captured_generators =
  [
    {
      name = "captured generator of a pair of code, opened";
      source =
        pair_gen
        ^ Printf.sprintf
            "let p = gen c@Classical { quote c capturing (g) { %s h @[] } } in\n\
             p @[]"
            sum_of_g;
      expected = Value "3";
      jobs = [];
    };
    {
      name = "captured generator of a pair of code, unused";
      source =
        pair_gen
        ^ "let p = gen c@Classical { quote c capturing (g) { let h = g in 5 } \
           } in\n\
           p @[]";
      expected = Value "5";
      jobs = [];
    };
    {
      name = "captured generator of an array of code, unused";
      source =
        {|let g = gen a@Classical { [quote a { 1 }; quote a { 2 }] } in
let p = gen c@Classical { quote c capturing (g) { let h = g in 5 } } in
p @[]|};
      expected = Value "5";
      jobs = [];
    };
    {
      name = "generator of a pair of code carried by a meas continuation";
      source =
        pair_gen
        ^ Printf.sprintf
            {|let r = region { init q = [false]; q1 = X 0 q; meas m = q1;
  (%s
   if array_get 0 m then h @[] else 0) } in
run r|}
            sum_of_g;
      expected = Value "3";
      jobs = [ "job(1, 0, [x 0])" ];
    };
  ]

let suites =
  [
    ( "Staging discriminators: captured generators of tuples and arrays",
      to_tests captured_generators );
    ("Staging discriminators: hygiene", to_tests hygiene);
    ( "Staging discriminators: a crossing's right-hand side runs when reached",
      to_tests crossing_reached
      @ [
          Alcotest.test_case "an opened region is a crossing value" `Quick
            opened_region_value;
        ] );
    ( "Staging discriminators: a gen body runs once when reached",
      to_tests gen_body_once );
    ("Staging discriminators: quantum stage", to_tests quantum_stage);
    ( "Staging discriminators: behaviour changed by build-at-quote",
      to_tests behaviour_differences );
  ]
