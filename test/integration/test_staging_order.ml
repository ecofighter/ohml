(** Fixed staged programs whose jobs come out in an order that tells when an
    escape or a [gen] body is evaluated, and programs in which one binder has
    several live instances at once, so that a generator opened under the wrong
    instance gives a different value or circuit.

    The order cases assert the build-at-quote semantics: an escape runs once,
    when its quote is built, and a [gen] body once, when the [gen] is reached.
    Escapes under binders and inside nested quotes run in build order, at the
    depth they belong to: an escape reaching back through two or three quotes
    runs when the outermost of them is built ((B-EscS), then (B-Esc1)), and an
    escape of an inner quote runs each time that inner quote is built. The
    scoping cases hold under both semantics.

    Each test pins the value and the jobs (on the internal simulator, which is
    deterministic on these basis-state circuits) and checks that eval and vm
    agree. *)

open! Base
module E = Test_lib.Engines

type case = {
  name : string;
  source : string;
  expected : string;  (** the rendered value or failure *)
  jobs : string list;  (** rendered with {!E.render_job}, in order *)
}

let render (o : E.outcome) =
  match o.result with Ok v -> E.render_value v | Error f -> E.render_failure f

let check_case (c : case) () =
  let elaborated = E.elaborate c.source in
  List.iter [ E.Eval; E.Vm ] ~f:(fun engine ->
      let o = E.run ~oracle:E.simulate engine elaborated in
      let label what =
        Printf.sprintf "%s: %s %s" c.name (E.engine_name engine) what
      in
      Alcotest.(check string) (label "result") c.expected (render o);
      Alcotest.(check (list string))
        (label "jobs") c.jobs
        (List.map o.jobs ~f:E.render_job));
  match E.engines_agree ~oracle:E.simulate elaborated with
  | Ok _ -> ()
  | Error m -> Alcotest.failf "%s: engines disagree\n%s" c.name m

let to_tests cases =
  List.map cases ~f:(fun c -> Alcotest.test_case c.name `Quick (check_case c))

(* Two regions whose jobs differ: [escape_region] sends job(1, 0, [x 0]) and
   gives 10; [other_region] sends job(2, 00, [x 1]) and gives 1. *)
let escape_job = "job(1, 0, [x 0])"
let other_job = "job(2, 00, [x 1])"

let escape_region =
  "run { init r = [false]; r1 = X 0 r; meas m = r1; x = if array_get 0 m then \
   10 else 20; x }"

let other_region =
  "run { init s = [false; false]; s1 = X 1 s; meas m2 = s1; y = if array_get 1 \
   m2 then 1 else 2; y }"

(** {1 When escapes and gen bodies run} *)

let order =
  [
    (* The quote is built, and its escape run, when the gen is reached: before
       the later region. The opened function is then called twice. The old
       engines ran the escape at each call, after the later region (other,
       escape, escape). *)
    {
      name = "run inside an escape, against a later run";
      source =
        Printf.sprintf
          {|let p = gen c@Classical { quote c { fn (u : Int) ->
  unquote c (let b = %s in quote c capturing (b) { b + u }) } } in
let f = p @[] in
let a = %s in
(f a, f 0)|}
          escape_region other_region;
      expected = "(11, 10)";
      jobs = [ escape_job; other_job ];
    };
    (* The gen body runs once, when the gen is reached: before the later
       region. The old engines ran it at each instantiation (other, escape,
       escape). *)
    {
      name = "run inside a gen body, against a later run";
      source =
        Printf.sprintf
          {|let p = gen c@Classical { let b = %s in quote c capturing (b) { b } } in
let a = %s in
((p @[]) + a, p @[])|}
          escape_region other_region;
      expected = "(11, 10)";
      jobs = [ escape_job; other_job ];
    };
    (* Each escape runs once, left first, when the quote is built. The old
       engines ran both at each call (escape, other, escape, other). *)
    {
      name = "two escapes with runs in one quote";
      source =
        Printf.sprintf
          {|let p = gen c@Classical { quote c { fn (u : Int) ->
  (unquote c (let b = %s in quote c capturing (b) { b }))
  + (unquote c (let b2 = %s in quote c capturing (b2) { b2 * u })) } } in
let f = p @[] in
(f 1, f 2)|}
          escape_region other_region;
      expected = "(11, 12)";
      jobs = [ escape_job; other_job ];
    };
    (* Two escapes under binders (a [fn] and a [let], then another [fn]) run
       once each, in build order, when the quote is built; the function is
       then called twice. *)
    {
      name = "escapes under binders run once, in build order";
      source =
        Printf.sprintf
          {|let p = gen c@Classical { quote c { fn (u : Int) ->
  let v = unquote c (let b = %s in quote c capturing (b) { b + u }) in
  (fn (w : Int) -> unquote c (let b2 = %s in quote c capturing (b2) { b2 * w })) v } } in
let f = p @[] in
(f 1, f 2)|}
          escape_region other_region;
      expected = "(11, 12)";
      jobs = [ escape_job; other_job ];
    };
    (* An escape inside an escape reaches back through two quotes: (B-EscS)
       at the inner quote, then (B-Esc1). It runs once, when the outer quote
       is built, however often the code is opened. *)
    {
      name = "escape through two quotes runs when the outer one is built";
      source =
        Printf.sprintf
          {|let p = gen a@Classical { quote a {
  let g = gen b@Classical { quote b {
    (unquote b (unquote a (let x = %s in quote a capturing (x) { quote b { x } }))) + 1 } } in
  g @[] } } in
(p @[], p @[])|}
          escape_region;
      expected = "(11, 11)";
      jobs = [ escape_job ];
    };
    {
      name = "escape through three quotes runs when the outer one is built";
      source =
        Printf.sprintf
          {|let p = gen a@Classical { quote a {
  let g = gen b@Classical { quote b {
    let h = gen d@Classical { quote d {
      (unquote d (unquote b (unquote a (let x = %s in
         quote a capturing (x) { quote b { quote d { x } } })))) + 1 } } in
    (h @[]) + 10 } } in
  (g @[]) + 100 } } in
(p @[], p @[])|}
          escape_region;
      expected = "(121, 121)";
      jobs = [ escape_job ];
    };
    (* An escape of the inner quote belongs to it: it runs each time the inner
       quote is built, that is at each opening of the outer code, and once
       for the two openings of the inner generator. *)
    {
      name = "escape of an inner quote runs each time the inner quote is built";
      source =
        Printf.sprintf
          {|let p = gen a@Classical { quote a {
  let g = gen b@Classical { quote b {
    unquote b (let y = %s in quote b capturing (y) { y + 1 }) } } in
  (g @[]) + (g @[]) } } in
(p @[], p @[])|}
          escape_region;
      expected = "(22, 22)";
      jobs = [ escape_job; escape_job ];
    };
  ]

(** {1 One binder, several live instances} *)

let scoping =
  [
    (* The generator capturing [n] is built in the call where [n] is 2 and
       opened in the innermost call, where [n] is 0: 2 * 10 + 0. *)
    {
      name = "generator built at one recursion depth, opened at another";
      source =
        {|let rec f : Int -> (forall k@Classical. Code k Int) -> Int =
  fn (n : Int) -> fn (g : forall k@Classical. Code k Int) ->
    if n < 1 then (g @[]) + n
    else f (n - 1) (if n = 2 then gen c@Classical { quote c capturing (n) { n * 10 } } else g) in
f 3 (gen c0@Classical { quote c0 { 0 } })|};
      expected = "20";
      jobs = [];
    };
    (* The same with [n] as a gate index: the circuit built where [n] is 1 is
       spliced in the call where [n] is 0, and must still flip qubit 1. *)
    {
      name = "gate index captured at one recursion depth, spliced at another";
      source =
        {|let rec f : Int -> (forall k@Quantum. Code k (Qubits -> Qubits)) -> Array Bool =
  fn (n : Int) -> fn (g : forall k@Quantum. Code k (Qubits -> Qubits)) ->
    if n < 1 then run { init r = [false; false]; r1 = splice g r; meas m = r1; m }
    else f (n - 1) (if n = 1 then gen q@Quantum { quote q capturing (n) { fn (p : Qubits) -> X n p } } else g) in
f 1 (gen q0@Quantum { quote q0 { fn (p : Qubits) -> p } })|};
      expected = "[false; true]";
      jobs = [ "job(2, 00, [x 1])" ];
    };
    (* [mk 1] returns a generator over its [n] = 1; [mk 2] opens it while its
       own [n] is 2 (1 * 10 + 2); both generators are opened afterwards. *)
    {
      name = "generators of two calls, one opened inside the other call";
      source =
        {|let mk = fn (n : Int) -> fn (other : forall k@Classical. Code k Int) ->
  (gen c@Classical { quote c capturing (n) { n * 10 } }, (other @[]) + n) in
let p1 = mk 1 (gen c0@Classical { quote c0 { 0 } }) in
let p2 = mk 2 p1.0 in
(p1.0 @[], p2.0 @[], p2.1)|};
      expected = "(10, 20, 12)";
      jobs = [];
    };
  ]

let suites =
  [
    ("Staging order: escapes and gen bodies", to_tests order);
    ("Staging order: binder instances", to_tests scoping);
  ]
