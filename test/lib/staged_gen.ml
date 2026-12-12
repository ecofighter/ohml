(** Generator of well-typed, stage-annotated OHML programs.

    Programs are built by construction, not by filtering: every generator knows
    the stage it emits code for and draws only on the variables a term at that
    stage may use. The rules it respects:
    - a variable is used at its own stage, or at a later stage when its type
      persists there and a capture (clause or inferred manifest) licenses it:
      integers and closed quantum code persist into both worlds, arrays and
      closed classical code only into classical stages, functions and registers
      into neither; a generator whose value is a tuple or an array of code (of
      either world) persists only into classical stages, so it is opened, by
      renaming it to a classifier bound where it is used, in classical code;
    - a quote classifier is quoted only at the stage it was bound at;
    - at a quantum stage there is no [if], [let rec] or operator, and a [fn]
      takes a base-typed parameter or a tuple of a register and an index;
      elaboration inlines the application of a function written there, so the
      function is also made as quantum code at that stage and opened, which the
      quantum segment then applies;
    - a crossing layer is opened only by [run], and [run] returns ground data;
      the crossing that [@[]] leaves of a region is run at the stage it was
      opened at (it is neither captured nor carried across a measurement);
    - [let rec] is annotated about half of the time; otherwise its return type
      is left to inference, whose first pass sees a placeholder for each
      recursive result. The exception is a recursion whose result is unquoted
      directly ([unquote c (f (n - 1) ...)]): the checker's first pass refuses
      to unquote a placeholder, so that one is always annotated.

    Programs stay small and terminating: registers have [n] or [n + 1] qubits
    ([n] is 2 or 3), gate indices are literals below [n] or variables holding
    such literals, and recursion counts a classical integer down to zero.
    Failures are generated on purpose at a few kinds of sites (a division by
    zero, an array access out of range, a gate index out of range, duplicate
    gate indices); a per-program budget of at most two such sites keeps most
    programs running to the end.

    Each construct the generator is asked to reach is wrapped in a
    {!Staged_ir.Mark} where the construct is actually used, so that
    {!Staged_ir.shapes} counts what the checked programs contain. *)

open Staged_ir

type st = {
  rs : Random.State.t;
  mutable next : int;
  n : int;
  mutable fail_budget : int;
      (** how many more deliberately failing sites this program may get *)
  mutable init_sizes : int list;  (** sizes of the register literals made *)
}

let make_st rs =
  let n = 2 + Random.State.int rs 2 in
  {
    rs;
    next = 0;
    n;
    fail_budget = [| 0; 0; 1; 1; 2; 2 |].(Random.State.int rs 6);
    init_sizes = [];
  }

let fresh st prefix =
  st.next <- st.next + 1;
  prefix ^ Int.to_string st.next

let rand st k = Random.State.int st.rs k
let chance st pct = rand st 100 < pct
let pick st l = List.nth l (rand st (List.length l))
let mark s e = Mark (s, e)

let letrec st (f, ty, value, body) =
  LetRec (f, (if chance st 50 then Some ty else None), value, body)

let letrec_annotated (f, ty, value, body) = LetRec (f, Some ty, value, body)

(* Weighted choice among thunks; a weight of 0 disables an alternative. *)
let choose st (alts : (int * (unit -> 'a)) list) : 'a =
  let alts = List.filter (fun (w, _) -> w > 0) alts in
  let total = List.fold_left (fun a (w, _) -> a + w) 0 alts in
  let rec go k = function
    | [ (_, f) ] -> f ()
    | (w, f) :: rest -> if k < w then f () else go (k - w) rest
    | [] -> assert false
  in
  go (rand st total) alts

let circuit_ty q = TCode (q, TFun (TQubits, TQubits))
let qcode q = TCode (q, TQubits)
let xform_ty q = TFun (qcode q, qcode q)

(* Takes one unit of the failure budget when there is one. *)
let spend_failure st =
  if st.fail_budget > 0 then (
    st.fail_budget <- st.fail_budget - 1;
    true)
  else false

type gtup = {
  gname : string;
  gworld : world;  (** the world of the code it holds *)
  codes : (t -> t) list;
      (** paths from the instantiated value to its code components *)
  datas : (t -> t) list;
      (** paths to its [Int] components (valid qubit indices) *)
  gshapes : shape list;  (** the structure's shapes, marked where it is used *)
}
(** A generator whose value is a tuple or an array of code (possibly with data
    beside it): [gen a { (quote a {..}, quote a {..}) }] and the like. *)

type env = {
  ints : string list;  (** Int variables *)
  idx : string list;  (** Int variables holding a valid qubit index *)
  idx_val : (string * int) list;
      (** the values of those [idx] variables known when generating *)
  idx_lic : string list;
      (** the part of [idx] bound at an earlier stage and licensed here (usable
          by a quote without a clause) *)
  idx_inferred : string list;
      (** the part of [idx_lic] licensed by a region's inferred manifest rather
          than by an explicit clause *)
  arrs : string list;
      (** Array Bool of length at least [n] (classical stages only) *)
  bools : string list;  (** Bool variables (classical stages only) *)
  tups : string list;  (** [Int * Bool] variables (classical stages only) *)
  circs : string list;
      (** closed circuits [forall q@Quantum. Code q (Qubits -> Qubits)] *)
  ccodes : string list;
      (** closed classical code [forall c@Classical. Code c Int] *)
  lib : string option;
      (** a classifier-polymorphic transformer: a function, so only at the stage
          it was defined at *)
  libc : string option;
      (** the same transformer wrapped in closed classical code, which persists
          into later classical stages and is opened as [(libc @[]) @[q]] *)
  planner : string option;  (** closed classical code generating a circuit *)
  regions : string list;  (** region values (classical stages only) *)
  gtups : gtup list;
      (** generators of tuples or arrays of code (classical stages only) *)
  crossed : bool;
      (** the current point lies after a measurement of the region it is in, so
          closed code bound before the region has crossed it *)
}
(** What a term at the current point may refer to. *)

let empty_env =
  {
    ints = [];
    idx = [];
    idx_val = [];
    idx_lic = [];
    idx_inferred = [];
    arrs = [];
    bools = [];
    tups = [];
    circs = [];
    ccodes = [];
    lib = None;
    libc = None;
    planner = None;
    regions = [];
    gtups = [];
    crossed = false;
  }

let add_idx env x v =
  {
    env with
    ints = x :: env.ints;
    idx = x :: env.idx;
    idx_val = (x, v) :: env.idx_val;
  }

(* What survives a crossing into a classical stage, through an inferred
   manifest: ground data and closed code; functions do not. *)
let into_classical env =
  { env with idx_lic = env.idx; idx_inferred = env.idx; lib = None }

(* Into a quantum stage: integers and closed quantum code only. *)
let into_quantum env =
  {
    env with
    idx_lic = env.idx;
    idx_inferred = env.idx;
    arrs = [];
    bools = [];
    tups = [];
    ccodes = [];
    lib = None;
    libc = None;
    planner = None;
    regions = [];
    gtups = [];
  }

(* Inside a quote with an explicit clause, only the listed variables; at a
   quantum stage only those whose type persists there. *)
let captured ?(world = C) caps env =
  let keep l = List.filter (fun x -> List.mem x caps) l in
  let classical l = if world = C then keep l else [] in
  {
    empty_env with
    ints = keep env.ints;
    idx = keep env.idx;
    idx_val = List.filter (fun (x, _) -> List.mem x caps) env.idx_val;
    idx_lic = keep env.idx;
    circs = keep env.circs;
    arrs = classical env.arrs;
    bools = classical env.bools;
    tups = classical env.tups;
    ccodes = classical env.ccodes;
    gtups =
      (if world = C then List.filter (fun g -> List.mem g.gname caps) env.gtups
       else []);
  }

let lit_idx st = Int (rand st st.n)

(** A qubit index at a classical stage. *)
let cidx st env =
  if env.idx <> [] && chance st 40 then Var (pick st env.idx) else lit_idx st

(** A qubit index at a quantum stage, and the variable it needs captured. *)
let qidx st env =
  if env.idx <> [] && chance st 40 then
    let i = pick st env.idx in
    (Var i, [ i ])
  else (lit_idx st, [])

let gate st = pick st [ H; X; X; Y; Z ]

let gate1 g i reg =
  let e = Gate1 (g, i, reg) in
  if g = Y then mark Gate_y e else e

(* Two distinct indices below [n], the first possibly a variable whose value
   is known (so that distinctness holds by construction). *)
let two_indices st env =
  let known = List.filter (fun (x, _) -> List.mem x env.idx) env.idx_val in
  if known <> [] && chance st 40 then
    let x, a = pick st known in
    let b = (a + 1 + rand st (st.n - 1)) mod st.n in
    (Var x, Int b, [ x ], true)
  else
    let a = rand st st.n in
    let b = (a + 1 + rand st (st.n - 1)) mod st.n in
    (Int a, Int b, [], false)

(** A multi-qubit gate on [reg], and the variables it needs captured. *)
let multi_gate st env reg =
  if st.n >= 3 && chance st 25 then
    let a = rand st st.n in
    let b = (a + 1) mod st.n and c = (a + 2) mod st.n in
    (mark Gate_toffoli (Toffoli (Int a, Int b, Int c, reg)), [])
  else
    let i, j, caps, var = two_indices st env in
    let i, j = if chance st 50 then (i, j) else (j, i) in
    let g = pick st [ CNOT; CNOT; SWAP ] in
    let e = Gate2 (g, i, j, reg) in
    let e = if g = SWAP then mark Gate_swap e else e in
    ((if var then mark Multi_qubit_variable_index e else e), caps)

(** A gate applied to [reg] at a quantum stage. *)
let gate_on st env reg =
  if st.n >= 2 && chance st 30 then fst (multi_gate st env reg)
  else gate1 (gate st) (fst (qidx st env)) reg

(** {1 Classical stage} *)

let rec cint st env d : t =
  let leaf () =
    if env.ints <> [] && chance st 50 then Var (pick st env.ints)
    else Int (rand st 4)
  in
  if d <= 0 then leaf ()
  else
    choose st
      [
        (3, leaf);
        ( 2,
          fun () ->
            Op (pick st [ Add; Sub ], cint st env (d - 1), cint st env (d - 1))
        );
        ( 1,
          fun () ->
            If (cbool st env (d - 1), cint st env (d - 1), cint st env (d - 1))
        );
        ( 1,
          fun () ->
            let x = fresh st "x" in
            Let
              ( x,
                cint st env (d - 1),
                cint st { env with ints = x :: env.ints } (d - 1) ) );
        ( (if env.ccodes <> [] then 2 else 0),
          fun () ->
            let opened = InstE (Var (pick st env.ccodes)) in
            if env.crossed then mark Classical_code_across_meas opened
            else opened );
        (2, fun () -> InstE (ccode st env (d - 1)));
        (2, fun () -> Run (region st env (d - 1) `Int));
        ( 1,
          fun () ->
            let layer =
              if env.ccodes <> [] && chance st 50 then Var (pick st env.ccodes)
              else ccode st env (d - 1)
            in
            mark Run_code_layer (Run layer) );
        (1, fun () -> counter_loop st env (d - 1));
        ( (if env.regions <> [] then 1 else 0),
          fun () ->
            let rg = pick st env.regions in
            Op (Add, Run (Var rg), mark Region_run_twice (Run (Var rg))) );
        ( (if env.bools @ env.arrs @ env.tups @ env.ccodes <> [] then 2 else 0),
          fun () -> InstE (mark Code_typed_terms (lifted st env)) );
        (1, fun () -> instance_recursion st env (d - 1));
        ((if st.n >= 2 then 1 else 0), fun () -> instance_recursion_gate st env);
        (1, fun () -> instance_calls st env (d - 1));
        (2, fun () -> opened_region st env (d - 1));
        ( (if env.gtups <> [] then 3 else 0),
          fun () -> use_gtup st env (pick st env.gtups) );
        ( (if env.gtups <> [] then 3 else 0),
          fun () ->
            let g = pick st env.gtups in
            let c = fresh st "c" in
            let inner = captured [ g.gname ] env in
            mark Gen_tuple_in_quote
              (InstE (Gen (c, C, Quote (c, [ g.gname ], use_gtup st inner g))))
        );
        ( (if st.fail_budget > 0 then 1 else 0),
          fun () ->
            (* Never opened: the failure is in code nobody runs. *)
            let dead = fresh st "unused" in
            ignore (spend_failure st);
            Let
              ( dead,
                mark Err_in_unused_code (failing_ccode st env),
                cint st env (d - 1) ) );
      ]

and cbool st env d : t =
  choose st
    [
      (1, fun () -> Bool (chance st 50));
      (2, fun () -> Op (pick st [ Eq; Lt ], cint st env d, cint st env d));
      ( (if env.arrs <> [] then 3 else 0),
        fun () -> ArrayGet (lit_idx st, Var (pick st env.arrs)) );
      ((if env.bools <> [] then 2 else 0), fun () -> Var (pick st env.bools));
      ( (if env.tups <> [] then 1 else 0),
        fun () -> Proj (Var (pick st env.tups), 1) );
    ]

(** An [Int] that fails: a division by zero or an array access out of range
    (arrays have [n] or [n + 1] elements). *)
and cfail st env d : t =
  if env.arrs <> [] && chance st 50 then
    If (ArrayGet (Int (st.n + 1), Var (pick st env.arrs)), Int 1, Int 0)
  else Op (Div, cint st env d, Int 0)

(** An [Int] that fails most of the time while the program's failure budget
    lasts, and otherwise is a division that cannot fail; and whether it fails.
*)
and cmaybe st env d : t * bool =
  if chance st 70 && spend_failure st then (cfail st env d, true)
  else (Op (Div, cint st env d, Int (1 + rand st 3)), false)

(* Closed classical code that fails when its quote is built (an escape) or when
   the [gen] is reached (its body). *)
and failing_ccode st env : t =
  let c = fresh st "c" in
  if chance st 50 then
    let u = fresh st "u" and z = fresh st "z" in
    Gen
      ( c,
        C,
        Quote
          ( c,
            [],
            App
              ( Fn
                  ( u,
                    TInt,
                    Op
                      ( Add,
                        Var u,
                        Unquote
                          (c, Let (z, cfail st env 0, Quote (c, [ z ], Var z)))
                      ) ),
                Int (rand st 4) ) ) )
  else
    let z = fresh st "z" in
    Gen (c, C, Let (z, cfail st env 0, Quote (c, [ z ], Op (Add, Var z, Int 1))))

(* Closed classical code lifting a captured value of a persistable kind into
   its quote, and using it so that the result depends on all of the value. *)
and lifted st env : t =
  let c = fresh st "c" in
  let kinds =
    List.filter
      (fun (_, vs) -> vs <> [])
      [
        (`Bool, env.bools);
        (`Array, env.arrs);
        (`Tuple, env.tups);
        (`Code, env.ccodes);
      ]
  in
  let kind, vs = pick st kinds in
  let x = pick st vs in
  let use =
    match kind with
    | `Bool ->
        mark Lifted_bool (If (Var x, Int (4 + rand st 4), Int (rand st 4)))
    | `Array ->
        mark Lifted_array
          (Op
             ( Add,
               Op (Mul, ArrayLength (Var x), Int 10),
               If (ArrayGet (lit_idx st, Var x), Int 1, Int 0) ))
    | `Tuple ->
        mark Lifted_tuple
          (Op (Add, Proj (Var x, 0), If (Proj (Var x, 1), Int 10, Int 20)))
    | `Code -> mark Lifted_code (Op (Mul, InstE (Var x), Int 3))
  in
  Gen (c, C, Quote (c, [ x ], Op (Add, use, cint st (captured [ x ] env) 0)))

(* The binder [n] of a recursive function has one instance per call. A
   generator capturing [n] is built at the call where [n] is [k] and opened at
   the innermost call, where [n] is 0: it must still see [k]. *)
and instance_recursion st env d : t =
  let f = fresh st "f" and n = fresh st "n" and g = fresh st "g" in
  let c = fresh st "c" and c0 = fresh st "c" and k = fresh st "k" in
  let depth = 1 + rand st 3 in
  let at = 1 + rand st depth in
  let gen_ty = TForall (k, C, TCode (k, TInt)) in
  let caps = n :: List.filter (fun _ -> chance st 30) env.ints in
  let inner = captured caps { env with ints = n :: env.ints } in
  let body = Op (Add, Op (Mul, Var n, Int 10), cint st inner (min d 1)) in
  mark Instance_recursion
    (letrec st
       ( f,
         TFun (TInt, TFun (gen_ty, TInt)),
         Fn
           ( n,
             TInt,
             Fn
               ( g,
                 gen_ty,
                 If
                   ( Op (Lt, Var n, Int 1),
                     Op (Add, InstE (Var g), Var n),
                     App
                       ( App (Var f, Op (Sub, Var n, Int 1)),
                         If
                           ( Op (Eq, Var n, Int at),
                             Gen (c, C, Quote (c, caps, body)),
                             Var g ) ) ) ) ),
         App
           (App (Var f, Int depth), Gen (c0, C, Quote (c0, [], Int (rand st 4))))
       ))

(* The same with the parameter as a gate index: the circuit is spliced in a
   region run by the innermost call, where [n] is 0. *)
and instance_recursion_gate st env : t =
  let f = fresh st "f" and n = fresh st "n" and g = fresh st "g" in
  let q = fresh st "q" and q0 = fresh st "q" and k = fresh st "k" in
  let p = fresh st "p" and p0 = fresh st "p" in
  let r = fresh st "r" and r1 = fresh st "r" and m = fresh st "m" in
  let depth = 1 + rand st (st.n - 1) in
  let at = 1 + rand st depth in
  let gen_ty = TForall (k, Q, circuit_ty k) in
  let circuit =
    Gen
      (q, Q, Quote (q, [ n ], Fn (p, TQubits, gate1 (gate st) (Var n) (Var p))))
  in
  let use =
    Region
      ( [ Init (r, arr st env); Splice (r1, Var g, Var r); Meas (m, Var r1) ],
        Op (Add, If (ArrayGet (Int at, Var m), Int 10, Int 0), Var n) )
  in
  mark Instance_recursion_gate
    (letrec st
       ( f,
         TFun (TInt, TFun (gen_ty, TInt)),
         Fn
           ( n,
             TInt,
             Fn
               ( g,
                 gen_ty,
                 If
                   ( Op (Lt, Var n, Int 1),
                     Run use,
                     App
                       ( App (Var f, Op (Sub, Var n, Int 1)),
                         If (Op (Eq, Var n, Int at), circuit, Var g) ) ) ) ),
         App
           ( App (Var f, Int depth),
             Gen (q0, Q, Quote (q0, [], Fn (p0, TQubits, Var p0))) ) ))

(* One function called twice, each call returning a generator closed over its
   own [n]. The second call opens the first call's generator while its own [n]
   is live; both generators are opened again after both calls. *)
and instance_calls st env d : t =
  let mk = fresh st "mk" and n = fresh st "n" and other = fresh st "other" in
  let c = fresh st "c" and c0 = fresh st "c" and k = fresh st "k" in
  let p1 = fresh st "p" and p2 = fresh st "p" in
  let gen_ty = TForall (k, C, TCode (k, TInt)) in
  let a = rand st 4 in
  let b = a + 1 + rand st 3 in
  let caps = n :: List.filter (fun _ -> chance st 30) env.ints in
  let inner = captured caps { env with ints = n :: env.ints } in
  let body = Op (Add, Op (Mul, Var n, Int 10), cint st inner (min d 1)) in
  mark Instance_two_calls
    (Let
       ( mk,
         Fn
           ( n,
             TInt,
             Fn
               ( other,
                 gen_ty,
                 Tuple
                   [
                     Gen (c, C, Quote (c, caps, body));
                     Op (Add, InstE (Var other), Var n);
                   ] ) ),
         Let
           ( p1,
             App (App (Var mk, Int a), Gen (c0, C, Quote (c0, [], Int 0))),
             Let
               ( p2,
                 mark Instance_nested_call
                   (App (App (Var mk, Int b), Proj (Var p1, 0))),
                 Op
                   ( Add,
                     Op (Add, InstE (Proj (Var p1, 0)), InstE (Proj (Var p2, 0))),
                     Proj (Var p2, 1) ) ) ) ))

(** {2 Regions opened by [@[]]}

    [r @[]] on a region value opens its quote layer, which reaches the region's
    [init]: its right-hand side is evaluated there, once, and not when the
    opened region is run. These alternatives open a region, bind the result and
    run it 0, 1 or 2 times, possibly after another run, with an [init]
    right-hand side whose evaluation shows (a [run], a failure, a value that
    depends on which instance of a binder it sees). *)

(* The first register's right-hand side for a region opened by [@[]]: two
   arrays of [n] bits differing in bit 0, chosen by something whose evaluation
   is observable. [inst] is a binder with several live instances. *)
and init_rhs ?inst st env d : t =
  let a = List.init st.n (fun _ -> Bool (chance st 30)) in
  let b = match a with Bool x :: rest -> Bool (not x) :: rest | l -> l in
  let a = Array a and b = Array b in
  choose st
    [
      ( 2,
        fun () ->
          mark Init_rhs_run
            (If (Op (Eq, Run (region st env (max 0 (d - 1)) `Bit), Int 0), a, b))
      );
      ( (if st.fail_budget > 0 then 2 else 0),
        fun () ->
          ignore (spend_failure st);
          mark Init_rhs_failure (If (Op (Eq, cfail st env 0, Int 0), a, b)) );
      ( (match inst with Some _ -> 4 | None -> 0),
        fun () ->
          let k = Option.get inst in
          mark Init_rhs_instance
            (If (Op (Lt, Var k, Int (1 + rand st 2)), a, b)) );
      (1, fun () -> a);
    ]

(* Uses of an opened region reached through [get]: run 0, 1 or 2 times, now and
   then after a run of another region whose first register is one qubit
   larger, so that its job is told apart from the opened region's. *)
and opened_use st env d (get : t) : t =
  let runs =
    choose st [ (2, fun () -> 0); (3, fun () -> 1); (3, fun () -> 2) ]
  in
  let body =
    match runs with
    | 0 -> mark Opened_region_unrun (cint st env 0)
    | 1 -> mark Opened_region_run_once (Op (Add, Run get, cint st env 0))
    | _ -> mark Opened_region_run_twice (Op (Add, Run get, Run get))
  in
  if chance st 40 then
    let y = fresh st "y" in
    let other = Run (region ~size:(st.n + 1) st env (max 0 (d - 1)) `Int) in
    let other =
      if runs > 0 then mark Opened_region_other_run_first other else other
    in
    Let (y, other, Op (Add, Var y, body))
  else body

(* A region value to open, and the definitions it needs around the opening. *)
and region_source st env d : (t -> t) * t =
  let fresh_region ?(single = false) () =
    region ~init:(init_rhs st env d) ~single st env d `Int
  in
  choose st
    [
      (3, fun () -> ((fun e -> e), fresh_region ()));
      ( (if env.regions <> [] then 1 else 0),
        fun () -> ((fun e -> e), Var (pick st env.regions)) );
      ( 1,
        fun () ->
          let mk = fresh st "mk" and b = fresh st "b" in
          let inner = { env with ints = b :: env.ints } in
          ( (fun e ->
              Let
                ( mk,
                  Fn
                    (b, TInt, region ~init:(init_rhs st inner d) st inner d `Int),
                  e )),
            mark Opened_region_indirect (App (Var mk, Int (rand st 4))) ) );
      ( 1,
        fun () ->
          let tp = fresh st "tp" in
          ( (fun e -> Let (tp, Tuple [ fresh_region (); cint st env 0 ], e)),
            mark Opened_region_indirect (Proj (Var tp, 0)) ) );
      ( 1,
        fun () ->
          let ra = fresh st "ra" in
          let r1 = fresh_region ~single:true () in
          let r2 = fresh_region ~single:true () in
          ( (fun e -> Let (ra, Array [ r1; r2 ], e)),
            mark Opened_region_indirect (ArrayGet (Int (rand st 2), Var ra)) )
      );
      ( 1,
        fun () ->
          let r1 = fresh_region ~single:true () in
          let r2 = fresh_region ~single:true () in
          ( (fun e -> e),
            mark Opened_region_indirect (If (cbool st env 0, r1, r2)) ) );
    ]

and opened_region st env d : t =
  let x = fresh st "x" in
  choose st
    [
      ( 4,
        fun () ->
          let wrap, r = region_source st env d in
          wrap (Let (x, InstE r, opened_use st env d (Var x))) );
      (* in a function called twice, the [init] right-hand side seeing the
         call's own parameter *)
      ( 2,
        fun () ->
          let f = fresh st "f" and k = fresh st "k" in
          let inner = { env with ints = k :: env.ints } in
          let r = region ~init:(init_rhs ~inst:k st inner d) st inner d `Int in
          let a = rand st 3 in
          mark Opened_region_in_function
            (Let
               ( f,
                 Fn (k, TInt, Let (x, InstE r, opened_use st inner d (Var x))),
                 Op (Add, App (Var f, Int a), App (Var f, Int (a + 1))) )) );
      (* in a recursion, opened before the recursive call and used after it *)
      ( 2,
        fun () ->
          let f = fresh st "f" and k = fresh st "k" in
          let inner = { env with ints = k :: env.ints } in
          let r = region ~init:(init_rhs ~inst:k st inner d) st inner d `Int in
          mark Opened_region_in_recursion
            (letrec st
               ( f,
                 TFun (TInt, TInt),
                 Fn
                   ( k,
                     TInt,
                     If
                       ( Op (Lt, Var k, Int 1),
                         Int 0,
                         Let
                           ( x,
                             InstE r,
                             Op
                               ( Add,
                                 App (Var f, Op (Sub, Var k, Int 1)),
                                 opened_use st inner d (Var x) ) ) ) ),
                 App (Var f, Int (1 + rand st 2)) )) );
      (* stored in a tuple or an array and run from there *)
      ( 2,
        fun () ->
          let r = region ~init:(init_rhs st env d) ~single:true st env d `Int in
          if chance st 50 then
            let tp = fresh st "tp" in
            mark Opened_region_stored
              (Let
                 ( tp,
                   Tuple [ InstE r; cint st env 0 ],
                   Op
                     ( Add,
                       Proj (Var tp, 1),
                       opened_use st env d (Proj (Var tp, 0)) ) ))
          else
            let rg = fresh st "rg" and ra = fresh st "ra" in
            mark Opened_region_stored
              (Let
                 ( rg,
                   r,
                   Let
                     ( ra,
                       Array [ InstE (Var rg); InstE (Var rg) ],
                       opened_use st env d (ArrayGet (Int (rand st 2), Var ra))
                     ) )) );
    ]

(** {2 Generators of tuples and arrays of code} *)

(* An [Int] from a generator of a tuple of code: classical code is opened in a
   fresh generator that renames [g] to its own classifier; quantum code is
   spliced into a circuit run by a region. *)
and use_gtup st env (g : gtup) : t =
  let used =
    match g.gworld with
    | C ->
        let e = fresh st "e" and t = fresh st "t" in
        let ks = List.map (fun path -> (fresh st "k", path)) g.datas in
        let codes =
          List.filter (fun _ -> chance st 70) g.codes @ [ pick st g.codes ]
        in
        let sum =
          List.fold_left
            (fun acc path -> Op (Add, acc, Unquote (e, path (Var t))))
            (Int 0) codes
        in
        let sum =
          List.fold_left (fun acc (k, _) -> Op (Add, acc, Var k)) sum ks
        in
        let body =
          List.fold_right
            (fun (k, path) b -> Let (k, path (Var t), b))
            ks
            (Quote (e, List.map fst ks, sum))
        in
        mark Gen_tuple_classical_code
          (InstE (Gen (e, C, Let (t, InstR (Var g.gname, e), body))))
    | Q ->
        let cc = fresh st "cc" in
        let circuit = circ_of_gtup st g in
        Let
          ( cc,
            circuit,
            Run (region ~must:cc st { env with circs = cc :: env.circs } 0 `Int)
          )
  in
  let used = List.fold_left (fun e s -> mark s e) used g.gshapes in
  if env.crossed then mark Gen_tuple_after_meas used else used

(* A circuit made of the quantum code a generator of a tuple holds, renamed to
   the circuit's classifier; its [Int] components index extra gates. *)
and circ_of_gtup st (g : gtup) : t =
  let b = fresh st "b" and t = fresh st "t" and p = fresh st "p" in
  let ks = List.map (fun path -> (fresh st "k", path)) g.datas in
  let codes =
    List.filter (fun _ -> chance st 70) g.codes @ [ pick st g.codes ]
  in
  let body =
    List.fold_left
      (fun acc path -> App (Unquote (b, path (Var t)), acc))
      (Var p) codes
  in
  let body =
    List.fold_left (fun acc (k, _) -> gate1 (gate st) (Var k) acc) body ks
  in
  let quote =
    List.fold_right
      (fun (k, path) q -> Let (k, path (Var t), q))
      ks
      (Quote (b, List.map fst ks, Fn (p, TQubits, body)))
  in
  mark Gen_tuple_quantum_code
    (Gen (b, Q, Let (t, InstR (Var g.gname, b), quote)))

(* Bounded recursion on a classical counter. *)
and counter_loop st env d =
  let f = fresh st "f" and k = fresh st "k" in
  let step = cint st env d in
  letrec st
    ( f,
      TFun (TInt, TInt),
      Fn
        ( k,
          TInt,
          If
            ( Op (Lt, Var k, Int 1),
              cint st env 0,
              Op (Add, App (Var f, Op (Sub, Var k, Int 1)), step) ) ),
      App (Var f, Int (rand st 4)) )

(* A fresh array has [n] or, now and then, [n + 1] elements, so that one
   program holds registers of different sizes; every index below [n] stays
   valid for all of them. *)
and arr st env : t =
  if env.arrs <> [] && chance st 50 then Var (pick st env.arrs)
  else arr_lit st (st.n + if chance st 25 then 1 else 0)

and arr_lit st size = Array (List.init size (fun _ -> Bool (chance st 30)))

(** {2 Closed classical code: [forall c@Classical. Code c Int]} *)

and ccode st env d : t =
  let c = fresh st "c" in
  let v () = Int (rand st 5) in
  let body =
    choose st
      [
        ( 3,
          fun () ->
            let caps =
              List.filter
                (fun _ -> chance st 50)
                (env.ints @ env.arrs @ env.bools @ env.tups @ env.ccodes)
            in
            Gen (c, C, Quote (c, caps, cint st (captured caps env) d)) );
        ( (if env.bools @ env.arrs @ env.tups @ env.ccodes <> [] then 3 else 0),
          fun () -> lifted st env );
        (* Two escapes running regions whose first registers differ in size, so
           their jobs tell which escape ran first. *)
        ( (if d > 0 then 4 else 0),
          fun () ->
            let u = fresh st "u" and b1 = fresh st "b" and b2 = fresh st "b" in
            let first = st.n + rand st 2 in
            let second = if first = st.n then st.n + 1 else st.n in
            let esc b size k =
              Unquote
                ( c,
                  Let
                    ( b,
                      Run (region ~size st env (d - 1) `Int),
                      Quote (c, [ b ], k (Var b)) ) )
            in
            mark Two_runs_in_quote
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( u,
                               TInt,
                               Op
                                 ( Add,
                                   esc b1 first (fun b -> Op (Mul, b, Int 10)),
                                   esc b2 second (fun b -> Op (Add, b, Var u))
                                 ) ),
                           v () ) ) )) );
        (* An escape that computes, and may fail, in code that is opened. *)
        ( 4,
          fun () ->
            let u = fresh st "u" and z = fresh st "z" in
            let value, fails = cmaybe st env (max 0 (d - 1)) in
            (if fails then mark Err_in_escape else Fun.id)
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( u,
                               TInt,
                               Op
                                 ( Add,
                                   Var u,
                                   Unquote
                                     (c, Let (z, value, Quote (c, [ z ], Var z)))
                                 ) ),
                           v () ) ) )) );
        (* A gen body that computes before returning its quote, and may fail. *)
        ( 5,
          fun () ->
            let z = fresh st "z" in
            let value, fails = cmaybe st env (max 0 (d - 1)) in
            let value = if fails then mark Err_in_gen_body value else value in
            mark Gen_body_computation
              (Gen
                 ( c,
                   C,
                   Let
                     ( z,
                       value,
                       Quote
                         ( c,
                           [ z ],
                           Op (Add, Var z, cint st (captured [ z ] env) 0) ) )
                 )) );
        (* Three nested quotes; the innermost escape goes out three levels and
           the code it returns is built three levels deep again. *)
        ( 2,
          fun () ->
            let x = fresh st "x" and dd = fresh st "d" and e = fresh st "e" in
            mark Nesting_depth3
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( x,
                               TInt,
                               InstE
                                 (Gen
                                    ( dd,
                                      C,
                                      Quote
                                        ( dd,
                                          [ x ],
                                          InstE
                                            (Gen
                                               ( e,
                                                 C,
                                                 Quote
                                                   ( e,
                                                     [ x ],
                                                     Op
                                                       ( Add,
                                                         Int (rand st 4),
                                                         Unquote
                                                           ( e,
                                                             Unquote
                                                               ( dd,
                                                                 Unquote
                                                                   ( c,
                                                                     Quote
                                                                       ( c,
                                                                         [],
                                                                         Quote
                                                                           ( dd,
                                                                             [
                                                                               x;
                                                                             ],
                                                                             Quote
                                                                               ( 
                                                                               e,
                                                                               [
                                                                                x;
                                                                               ],
                                                                               Op
                                                                                ( 
                                                                                Mul,
                                                                                Var
                                                                                x,
                                                                                Int
                                                                                3
                                                                                )
                                                                               )
                                                                           ) )
                                                                   ) ) ) ) ) ))
                                        ) )) ),
                           v () ) ) )) );
        (* Two nested [let t] generated by recursion: each must keep its own
           binder (the inner one must not capture the outer reference). *)
        ( 2,
          fun () ->
            let two = fresh st "two"
            and n = fresh st "n"
            and a = fresh st "a" in
            let t = fresh st "t" in
            mark Binder_rebuilt
              (mark Escape_via_recursion
                 (Gen
                    ( c,
                      C,
                      (* Always annotated: the recursive result is unquoted
                         directly, and the checker's first pass refuses to
                         unquote a placeholder type. *)
                      letrec_annotated
                        ( two,
                          TFun (TInt, TFun (TCode (c, TInt), TCode (c, TInt))),
                          Fn
                            ( n,
                              TInt,
                              Fn
                                ( a,
                                  TCode (c, TInt),
                                  If
                                    ( Op (Lt, Var n, Int 1),
                                      Var a,
                                      Quote
                                        ( c,
                                          [ n ],
                                          Let
                                            ( t,
                                              Var n,
                                              Unquote
                                                ( c,
                                                  App
                                                    ( App
                                                        ( Var two,
                                                          Op (Sub, Var n, Int 1)
                                                        ),
                                                      Quote
                                                        ( c,
                                                          [],
                                                          Op
                                                            ( Add,
                                                              Var t,
                                                              Unquote (c, Var a)
                                                            ) ) ) ) ) ) ) ) ),
                          App
                            (App (Var two, Int (rand st 4)), Quote (c, [], v ()))
                        ) ))) );
        (* Open code leaking out of a function under a binder named like the
           one it refers to. *)
        ( 2,
          fun () ->
            let x = fresh st "x"
            and leak = fresh st "leak"
            and u = fresh st "u" in
            mark Escape_via_tuple_fn
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( x,
                               TInt,
                               Unquote
                                 ( c,
                                   Let
                                     ( leak,
                                       Fn (u, TInt, Quote (c, [], Var x)),
                                       Quote
                                         ( c,
                                           [],
                                           App
                                             ( Fn
                                                 ( x,
                                                   TInt,
                                                   Unquote
                                                     (c, App (Var leak, Int 0))
                                                 ),
                                               v () ) ) ) ) ),
                           v () ) ) )) );
        (* A recursive function calls itself in an escape under its own
           [let t], passing code that refers to the outer [t]. *)
        ( 2,
          fun () ->
            let f = fresh st "f"
            and n = fresh st "n"
            and acc = fresh st "acc" in
            let t = fresh st "t" in
            mark Binder_rebuilt
              (Gen
                 ( c,
                   C,
                   letrec st
                     ( f,
                       TFun (TInt, TFun (TCode (c, TInt), TCode (c, TInt))),
                       Fn
                         ( n,
                           TInt,
                           Fn
                             ( acc,
                               TCode (c, TInt),
                               Quote
                                 ( c,
                                   [ n ],
                                   Let
                                     ( t,
                                       Op (Add, Var n, Int 10),
                                       Unquote
                                         ( c,
                                           If
                                             ( Op (Lt, Var n, Int 1),
                                               Var acc,
                                               App
                                                 ( App
                                                     ( Var f,
                                                       Op (Sub, Var n, Int 1) ),
                                                   Quote (c, [], Var t) ) ) ) )
                                 ) ) ),
                       App (App (Var f, Int (rand st 3)), Quote (c, [], v ()))
                     ) )) );
        (* One code value spliced twice, through a higher-order wrapper. *)
        ( 2,
          fun () ->
            let k = fresh st "k"
            and wrap = fresh st "wrap"
            and kk = fresh st "kk" in
            let x = fresh st "x" in
            let fn_ty = TCode (c, TFun (TInt, TInt)) in
            mark Shared_splice
              (mark Escape_via_higher_order
                 (Gen
                    ( c,
                      C,
                      Let
                        ( k,
                          Quote (c, [], Fn (x, TInt, Op (Add, Var x, Int 1))),
                          Let
                            ( wrap,
                              Fn
                                ( kk,
                                  fn_ty,
                                  Quote
                                    ( c,
                                      [],
                                      Fn
                                        ( x,
                                          TInt,
                                          App
                                            ( Unquote (c, Var kk),
                                              App
                                                ( Unquote (c, Var kk),
                                                  Op (Add, Var x, Var x) ) ) )
                                    ) ),
                              Quote
                                ( c,
                                  [],
                                  App
                                    ( Unquote
                                        ( c,
                                          App (Var wrap, App (Var wrap, Var k))
                                        ),
                                      v () ) ) ) ) ))) );
        (* A quote inside a quote; the inner escape is at depth 2 and the
           inner quote is built again each time the outer code is opened. *)
        ( 2,
          fun () ->
            let x = fresh st "x" and dd = fresh st "d" in
            mark Nested_quote_depth2
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( x,
                               TInt,
                               InstE
                                 (Gen
                                    ( dd,
                                      C,
                                      Quote
                                        ( dd,
                                          [ x ],
                                          Op
                                            ( Add,
                                              Int 1,
                                              Unquote
                                                ( dd,
                                                  Unquote
                                                    ( c,
                                                      Quote
                                                        ( c,
                                                          [],
                                                          Quote
                                                            ( dd,
                                                              [ x ],
                                                              Op
                                                                ( Add,
                                                                  Var x,
                                                                  Var x ) ) ) )
                                                ) ) ) )) ),
                           v () ) ) )) );
        (* Open code carried through a higher-order function applied twice. *)
        ( 1,
          fun () ->
            let h = fresh st "h" and a = fresh st "a" and x = fresh st "x" in
            mark Escape_via_higher_order
              (Gen
                 ( c,
                   C,
                   Let
                     ( h,
                       Fn
                         ( a,
                           TCode (c, TInt),
                           Quote (c, [], Op (Add, Unquote (c, Var a), Int 1)) ),
                       Quote
                         ( c,
                           [],
                           App
                             ( Fn
                                 ( x,
                                   TInt,
                                   Unquote
                                     ( c,
                                       App
                                         ( Var h,
                                           App (Var h, Quote (c, [], Var x)) )
                                     ) ),
                               v () ) ) ) )) );
        (* Open code carried in an array. *)
        ( 1,
          fun () ->
            let x = fresh st "x" in
            mark Escape_via_array
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( x,
                               TInt,
                               Unquote
                                 ( c,
                                   ArrayGet
                                     ( Int (rand st 2),
                                       Array
                                         [
                                           Quote (c, [], Var x);
                                           Quote (c, [], Op (Add, Var x, Int 1));
                                         ] ) ) ),
                           v () ) ) )) );
        ( (if d > 0 then 2 else 0),
          fun () ->
            let u = fresh st "u" and b = fresh st "b" in
            mark Run_in_escape
              (Gen
                 ( c,
                   C,
                   Quote
                     ( c,
                       [],
                       App
                         ( Fn
                             ( u,
                               TInt,
                               Unquote
                                 ( c,
                                   Let
                                     ( b,
                                       Run (region st env (d - 1) `Int),
                                       Quote (c, [ b ], Op (Add, Var b, Var u))
                                     ) ) ),
                           v () ) ) )) );
        ( (if d > 0 then 2 else 0),
          fun () ->
            let b = fresh st "b" in
            mark Run_in_gen_body
              (Gen
                 ( c,
                   C,
                   Let
                     ( b,
                       Run (region st env (d - 1) `Int),
                       Quote (c, [ b ], Op (Add, Var b, Int 1)) ) )) );
      ]
  in
  mark Code_typed_terms body

(** {2 Circuits: [forall q@Quantum. Code q (Qubits -> Qubits)]} *)

(** A transformer applied to [acc : Code q Qubits], at the stage where [q] is
    bound (classical). *)
and xform st env q d (acc : t) : t =
  let step acc =
    if st.n >= 2 && chance st 25 then
      let g, caps = multi_gate st env (Unquote (q, acc)) in
      Quote (q, caps, g)
    else
      let i, caps = qidx st env in
      Quote (q, caps, gate1 (gate st) i (Unquote (q, acc)))
  in
  let sub acc = if d > 0 then xform st env q (d - 1) acc else step acc in
  choose st
    [
      (3, fun () -> step acc);
      (2, fun () -> sub (sub acc));
      ( 2,
        fun () ->
          let go = fresh st "go" and k = fresh st "k" and a = fresh st "a" in
          let i = fresh st "i" in
          mark Escape_via_recursion
            (letrec st
               ( go,
                 TFun (TInt, xform_ty q),
                 Fn
                   ( k,
                     TInt,
                     Fn
                       ( a,
                         qcode q,
                         If
                           ( Op (Lt, Var k, Int 1),
                             Var a,
                             App
                               ( App (Var go, Op (Sub, Var k, Int 1)),
                                 Let
                                   ( i,
                                     Op (Sub, Var k, Int 1),
                                     Quote
                                       ( q,
                                         [ i ],
                                         Gate1
                                           (gate st, Var i, Unquote (q, Var a))
                                       ) ) ) ) ) ),
                 App (App (Var go, Int (rand st (st.n + 1))), acc) )) );
      ( 2,
        fun () ->
          let f = fresh st "f" and a = fresh st "a" and b = fresh st "b" in
          mark Escape_via_higher_order
            (App
               ( App
                   ( Fn
                       ( f,
                         xform_ty q,
                         Fn (a, qcode q, App (Var f, App (Var f, Var a))) ),
                     Fn (b, qcode q, sub (Var b)) ),
                 acc )) );
      ( 1,
        fun () ->
          mark Escape_via_array
            (ArrayGet (Int (rand st 2), Array [ step acc; step acc ])) );
      ( 1,
        fun () ->
          let p = fresh st "p" and k = fresh st "k" in
          mark Escape_via_tuple_fn
            (Let
               ( p,
                 Tuple [ step acc; Fn (k, qcode q, step (Var k)) ],
                 App (Proj (Var p, 1), Proj (Var p, 0)) )) );
      ( (if env.lib <> None || env.libc <> None then 3 else 0),
        fun () ->
          let x = fresh st "x" in
          mark Classifier_instantiation
            (Let
               (x, instantiate_lib st env q, App (App (Var x, cidx st env), acc)))
      );
      (* The recursive function's own [let t] is built once per call; the code
         passed down refers to the [t] of the caller. *)
      ( 2,
        fun () ->
          let f = fresh st "f"
          and k = fresh st "k"
          and base = fresh st "base" in
          let a = fresh st "a" and t = fresh st "t" in
          mark Binder_rebuilt
            (mark Shared_splice
               (letrec st
                  ( f,
                    TFun (TInt, TFun (qcode q, xform_ty q)),
                    Fn
                      ( k,
                        TInt,
                        Fn
                          ( base,
                            qcode q,
                            Fn
                              ( a,
                                qcode q,
                                Quote
                                  ( q,
                                    [ k ],
                                    Let
                                      ( t,
                                        Gate1 (X, Var k, Unquote (q, Var base)),
                                        Unquote
                                          ( q,
                                            If
                                              ( Op (Lt, Var k, Int 1),
                                                Var a,
                                                App
                                                  ( App
                                                      ( App
                                                          ( Var f,
                                                            Op
                                                              (Sub, Var k, Int 1)
                                                          ),
                                                        Var base ),
                                                    Quote (q, [], Var t) ) ) )
                                      ) ) ) ) ),
                    App (App (App (Var f, Int (rand st st.n)), acc), acc) ))) );
    ]

(* [lib @[q]], or [(libc @[]) @[q]] where only the closed-code form persists. *)
and instantiate_lib st env q : t =
  match (env.lib, env.libc) with
  | Some lib, Some libc ->
      if chance st 50 then InstR (Var lib, q) else InstR (InstE (Var libc), q)
  | Some lib, None -> InstR (Var lib, q)
  | None, Some libc -> InstR (InstE (Var libc), q)
  | None, None -> invalid_arg "instantiate_lib"

and circ st env d : t =
  let q = fresh st "q" and r = fresh st "r" in
  let closing body = Gen (q, Q, Quote (q, [], Fn (r, TQubits, body))) in
  let body () =
    choose st
      [
        ( 3,
          fun () ->
            let caps =
              List.filter (fun _ -> chance st 50) (env.idx @ env.circs)
            in
            let inner = captured ~world:Q caps env in
            Gen (q, Q, Quote (q, caps, Fn (r, TQubits, qreg st inner (Var r) d)))
        );
        ( 5,
          fun () ->
            closing
              (Unquote (q, xform st env q (max d 1) (Quote (q, [], Var r)))) );
        ( (if env.circs <> [] || d > 0 then 2 else 0),
          fun () ->
            let s = fresh st "s" in
            let sub =
              if env.circs <> [] && (d <= 0 || chance st 50) then
                Var (pick st env.circs)
              else circ st env (d - 1)
            in
            let opened = Unquote (q, InstR (Var s, q)) in
            mark Shared_splice
              (Gen
                 ( q,
                   Q,
                   Let
                     ( s,
                       sub,
                       Quote
                         ( q,
                           [],
                           Fn (r, TQubits, App (opened, App (opened, Var r))) )
                     ) )) );
        ( 2,
          fun () ->
            let b = fresh st "b" and s = fresh st "s" in
            let i = rand st st.n in
            mark Nested_quote_depth2
              (mark Quantum_stage_staging
                 (closing
                    (App
                       ( InstE
                           (Gen
                              ( b,
                                Q,
                                Quote
                                  ( b,
                                    [],
                                    Fn
                                      ( s,
                                        TQubits,
                                        Unquote
                                          ( b,
                                            Unquote
                                              ( q,
                                                Quote
                                                  ( q,
                                                    [],
                                                    Quote
                                                      ( b,
                                                        [],
                                                        Gate1
                                                          (gate st, Int i, Var s)
                                                      ) ) ) ) ) ) )),
                         Var r )))) );
        ( (if env.lib <> None || env.libc <> None then 3 else 0),
          fun () ->
            let x = fresh st "x" in
            mark Classifier_instantiation
              (Gen
                 ( q,
                   Q,
                   Let
                     ( x,
                       instantiate_lib st env q,
                       Quote
                         ( q,
                           [],
                           Fn
                             ( r,
                               TQubits,
                               Unquote
                                 ( q,
                                   App
                                     ( App (Var x, cidx st env),
                                       App
                                         ( App (Var x, cidx st env),
                                           Quote (q, [], Var r) ) ) ) ) ) ) ))
        );
        ( (if d > 0 && st.n >= 2 then 2 else 0),
          fun () ->
            let b = fresh st "b" in
            mark Run_in_gen_body
              (Gen
                 ( q,
                   Q,
                   Let
                     ( b,
                       Run (region st env (d - 1) `Bit),
                       Quote (q, [ b ], Fn (r, TQubits, Gate1 (X, Var b, Var r)))
                     ) )) );
        ( (if d > 0 && st.n >= 2 then 2 else 0),
          fun () ->
            let b = fresh st "b" in
            mark Run_in_escape
              (closing
                 (Unquote
                    ( q,
                      Let
                        ( b,
                          Run (region st env (d - 1) `Bit),
                          Quote (q, [ b ], Gate1 (X, Var b, Var r)) ) ))) );
      ]
  in
  let qtups = List.filter (fun g -> g.gworld = Q) env.gtups in
  if env.circs <> [] && chance st 20 then Var (pick st env.circs)
  else if qtups <> [] && chance st 30 then
    let g = pick st qtups in
    let c =
      List.fold_left (fun e s -> mark s e) (circ_of_gtup st g) g.gshapes
    in
    if env.crossed then mark Gen_tuple_after_meas c else c
  else mark Code_typed_terms (body ())

(** {1 Quantum stage} *)

(** A [Qubits] term transforming [reg] at a quantum stage. *)
and qreg st env (reg : t) d : t =
  let again reg =
    if d > 0 then qreg st env reg (d - 1) else gate_on st env reg
  in
  choose st
    [
      (4, fun () -> gate_on st env reg);
      (2, fun () -> again (again reg));
      ( (if env.circs <> [] then 3 else 0),
        fun () -> App (InstE (Var (pick st env.circs)), reg) );
      ( 2,
        fun () ->
          let t = fresh st "t" in
          mark Quantum_let (Let (t, again reg, again (Var t))) );
      ( 2,
        fun () ->
          let i = fresh st "i" and p = fresh st "p" in
          let idx, _ = qidx st env in
          mark Quantum_curried_function
            (App
               ( App
                   ( Fn
                       ( i,
                         TInt,
                         Fn (p, TQubits, gate1 (gate st) (Var i) (Var p)) ),
                     idx ),
                 reg )) );
      ( 2,
        fun () ->
          let pr = fresh st "pr" in
          let idx, _ = qidx st env in
          mark Quantum_tuple
            (Let
               ( pr,
                 Tuple [ again reg; idx ],
                 gate1 (gate st) (Proj (Var pr, 1)) (Proj (Var pr, 0)) )) );
      ( 2,
        fun () ->
          let dd = fresh st "dd" in
          let bad =
            if chance st 10 then Int (st.n + rand st 2) else lit_idx st
          in
          mark Quantum_discarded (Let (dd, gate1 (gate st) bad reg, again reg))
      );
      (* Quantum code made and spliced twice at the quantum stage itself. *)
      ( 2,
        fun () ->
          let c1 = fresh st "c" and c2 = fresh st "c" and a = fresh st "a" in
          let b = fresh st "b" and p = fresh st "p" and p2 = fresh st "p" in
          let opened = Unquote (b, InstR (Var c1, b)) in
          mark Quantum_code_applied_twice
            (mark Quantum_stage_staging
               (mark Shared_splice
                  (Let
                     ( c1,
                       Gen
                         ( a,
                           Q,
                           Quote
                             ( a,
                               [],
                               Fn (p, TQubits, gate_on st empty_env (Var p)) )
                         ),
                       Let
                         ( c2,
                           Gen
                             ( b,
                               Q,
                               Quote
                                 ( b,
                                   [],
                                   Fn
                                     ( p2,
                                       TQubits,
                                       App (opened, App (opened, Var p2)) ) ) ),
                           App (InstE (Var c2), reg) ) )))) );
      ( 1,
        fun () ->
          let a = fresh st "a" and p = fresh st "p" in
          let idx, caps = qidx st env in
          mark Quantum_stage_staging
            (App
               ( InstE
                   (Gen
                      ( a,
                        Q,
                        Quote
                          (a, caps, Fn (p, TQubits, gate1 (gate st) idx (Var p)))
                      )),
                 reg )) );
      ( (if env.idx_lic <> [] then 2 else 0),
        fun () ->
          let a = fresh st "a" and p = fresh st "p" in
          let y = pick st env.idx_lic in
          let e =
            App
              ( InstE
                  (Gen
                     ( a,
                       Q,
                       Quote
                         ( a,
                           [],
                           Fn (p, TQubits, gate1 (gate st) (Var y) (Var p)) ) )),
                reg )
          in
          if List.mem y env.idx_inferred then mark Clauseless_quote_in_region e
          else e );
      (* A first-order function on a tuple of a register and an index,
         returning such a tuple; applied once or twice and projected. Written
         directly, elaboration inlines its applications; made as quantum code
         at this stage and opened, it is applied by the quantum segment. *)
      ( 3,
        fun () ->
          let f = fresh st "f" and pr = fresh st "pr" and o = fresh st "o" in
          let idx, _ = qidx st env in
          let idx2 = lit_idx st in
          let fn () =
            Fn
              ( pr,
                TTuple [ TQubits; TInt ],
                Tuple
                  [
                    gate1 (gate st) (Proj (Var pr, 1)) (Proj (Var pr, 0));
                    Proj (Var pr, 1);
                  ] )
          in
          let bound, call =
            if chance st 65 then
              let a = fresh st "a" in
              (Gen (a, Q, Quote (a, [], fn ())), fun x -> App (InstE (Var f), x))
            else (fn (), fun x -> App (Var f, x))
          in
          let use =
            if chance st 40 then Proj (Var o, 0)
            else Proj (call (Tuple [ Proj (Var o, 0); idx2 ]), 0)
          in
          mark Quantum_fn_tuple
            (Let (f, bound, Let (o, call (Tuple [ again reg; idx ]), use))) );
      (* A curried function applied to its index only; the partial
         application is applied later, once or twice, and another one is left
         unapplied. As for the tuple function, it is either written directly
         or made as quantum code and opened. *)
      ( 3,
        fun () ->
          let d = fresh st "d" and g = fresh st "g" in
          let i = fresh st "i" and p = fresh st "p" in
          let curried =
            Fn (i, TInt, Fn (p, TQubits, gate1 (gate st) (Var i) (Var p)))
          in
          let bound, head =
            if chance st 65 then
              let a = fresh st "a" in
              (Gen (a, Q, Quote (a, [], curried)), InstE (Var d))
            else (curried, Var d)
          in
          let idx, _ = qidx st env in
          let applied =
            if chance st 50 then App (Var g, reg)
            else App (Var g, App (Var g, reg))
          in
          let body =
            if chance st 50 then
              let dd = fresh st "dd" in
              Let (dd, App (head, lit_idx st), applied)
            else applied
          in
          mark Quantum_partial_application
            (Let (d, bound, Let (g, App (head, idx), body))) );
      ( 2,
        fun () ->
          let pr = fresh st "pr" in
          let i1, _ = qidx st env in
          let i2, _ = qidx st env in
          mark Quantum_nested_tuple
            (Let
               ( pr,
                 Tuple [ Tuple [ again reg; i1 ]; i2 ],
                 gate1 (gate st)
                   (Proj (Var pr, 1))
                   (gate1 (gate st)
                      (Proj (Proj (Var pr, 0), 1))
                      (Proj (Proj (Var pr, 0), 0))) )) );
      (* A multi-qubit gate whose indices coincide; its result is discarded,
         and the failure must still happen. *)
      ( (if st.n >= 2 && st.fail_budget > 0 then 2 else 0),
        fun () ->
          let dd = fresh st "dd" in
          let known =
            List.filter (fun (x, _) -> List.mem x env.idx) env.idx_val
          in
          (* the indices coincide half of the time *)
          let dup = chance st 50 && spend_failure st in
          let iv = rand st st.n in
          let jv = if dup then iv else (iv + 1) mod st.n in
          let i =
            match List.find_opt (fun (_, v) -> v = iv) known with
            | Some (x, _) when chance st 50 -> Var x
            | _ -> Int iv
          in
          let gate =
            if st.n >= 3 && chance st 30 then
              let third =
                List.find (fun k -> k <> iv && k <> jv) (List.init st.n Fun.id)
              in
              Toffoli (i, Int third, Int jv, reg)
            else Gate2 (pick st [ CNOT; SWAP ], i, Int jv, reg)
          in
          let e = Let (dd, gate, again reg) in
          if dup then mark Err_gate_duplicate e else e );
    ]

(** {1 Regions} *)

(** A region whose result is ground: an [`Int], a bit as [0]/[1] (a valid index
    when [n >= 2]), or anything ground ([`Any]). [size] fixes the size of the
    first register and [init] its right-hand side; [must] is a circuit the first
    section splices; [single] keeps it to one section, so that its type is the
    same as that of any other single-section region of the same [want]. *)
and region ?size ?init ?must ?(single = false) st env d
    (want : [ `Int | `Bit | `Any ]) : t =
  let env = into_classical env in
  let stmts = ref [] in
  let emit s = stmts := s :: !stmts in
  (* classical prefix *)
  let env =
    let env = ref env in
    for _ = 1 to rand st 3 do
      choose st
        [
          ( 2,
            fun () ->
              let x = fresh st "x" in
              emit (Bind (x, cint st !env (min d 1)));
              env := { !env with ints = x :: !env.ints } );
          ( 2,
            fun () ->
              let x = fresh st "i" in
              let v = rand st st.n in
              emit (Bind (x, Int v));
              env := add_idx !env x v );
          ( 1,
            fun () ->
              let a = fresh st "a" in
              emit (Bind (a, arr st !env));
              env := { !env with arrs = a :: !env.arrs } );
          ( 2,
            fun () ->
              let c = fresh st "sel" in
              emit
                (Bind
                   ( c,
                     If
                       ( cbool st !env 0,
                         circ st !env (d - 1),
                         circ st !env (d - 1) ) ));
              env := { !env with circs = c :: !env.circs } );
        ]
    done;
    !env
  in
  (* [init]: the register's initial bits; [must]: a circuit to splice first *)
  let section ?init ?must ?first env =
    let r = fresh st "r" in
    let init = match init with Some e -> e | None -> arr st env in
    (match init with
    | Array es -> st.init_sizes <- List.length es :: st.init_sizes
    | _ -> ());
    emit (Init (r, init));
    let qenv = ref (into_quantum env) in
    let cur = ref r in
    (match must with
    | Some c ->
        let next = fresh st "r" in
        emit (Splice (next, Var c, Var !cur));
        cur := next
    | None -> ());
    (match first with
    | Some f ->
        let next = fresh st "r" in
        emit (Bind (next, f (Var !cur)));
        cur := next
    | None -> ());
    let made_ccodes = ref [] in
    for _ = 1 to 1 + rand st 3 do
      let next = fresh st "r" in
      choose st
        [
          ( 4,
            fun () ->
              emit (Bind (next, qreg st !qenv (Var !cur) 1));
              cur := next );
          ( (if !qenv.circs <> [] then 2 else 0),
            fun () ->
              emit (Splice (next, Var (pick st !qenv.circs), Var !cur));
              cur := next );
          ( (if !qenv.idx_inferred <> [] then 1 else 0),
            fun () ->
              let a = fresh st "a" and p = fresh st "p" in
              let y = pick st !qenv.idx_inferred in
              emit
                (Splice
                   ( next,
                     mark Clauseless_quote_in_region
                       (Gen
                          ( a,
                            Q,
                            Quote
                              ( a,
                                [],
                                Fn (p, TQubits, gate1 (gate st) (Var y) (Var p))
                              ) )),
                     Var !cur ));
              cur := next );
          ( 1,
            fun () ->
              let j = fresh st "j" in
              let v = rand st st.n in
              emit (Bind (j, Int v));
              qenv := add_idx !qenv j v );
          (* closed classical code made here, capturing indices of this
             stage, and opened after the measurement *)
          ( 1,
            fun () ->
              let cc = fresh st "code" and c = fresh st "c" in
              let caps = List.filter (fun _ -> chance st 70) !qenv.ints in
              let body =
                List.fold_left
                  (fun acc x -> Op (Add, acc, Op (Mul, Var x, Int 10)))
                  (Int (rand st 4))
                  caps
              in
              emit
                (Bind
                   ( cc,
                     mark Classical_quote_at_quantum_stage
                       (Gen (c, C, Quote (c, caps, body))) ));
              made_ccodes := cc :: !made_ccodes );
        ]
    done;
    let m = fresh st "m" in
    emit (Meas (m, Var !cur));
    let opened =
      match !made_ccodes with
      | [] -> []
      | ccs ->
          let x = fresh st "x" in
          emit (Bind (x, InstE (Var (pick st ccs))));
          [ x ]
    in
    (* what the classical continuation may use *)
    let qbound = List.filter (fun x -> not (List.mem x env.idx)) !qenv.idx in
    ( m,
      {
        env with
        ints = opened @ qbound @ env.ints;
        idx = qbound @ env.idx;
        idx_val = !qenv.idx_val;
        idx_lic = env.idx @ qbound;
        arrs = m :: env.arrs;
        ccodes = !made_ccodes @ env.ccodes;
        crossed = true;
      } )
  in
  let init =
    match init with Some _ -> init | None -> Option.map (arr_lit st) size
  in
  let m, cenv = section ?init ?must env in
  let cenv =
    if env.arrs <> [] || env.ccodes <> [] then (
      let x = fresh st "x" in
      let use =
        if env.ccodes <> [] && (env.arrs = [] || chance st 60) then
          mark Classical_code_across_meas (InstE (Var (pick st env.ccodes)))
        else If (ArrayGet (lit_idx st, Var (pick st env.arrs)), Int 1, Int 0)
      in
      emit (Bind (x, mark Continuation_captures use));
      { cenv with ints = x :: cenv.ints })
    else cenv
  in
  let cenv =
    if st.fail_budget > 0 && chance st 10 then (
      ignore (spend_failure st);
      let x = fresh st "x" in
      emit (Bind (x, mark Err_after_meas (cfail st cenv 0)));
      { cenv with ints = x :: cenv.ints })
    else cenv
  in
  (* A measured bit chooses which closed classical code is opened now. *)
  let cenv =
    if chance st 15 then (
      let code () =
        if cenv.ccodes <> [] && chance st 50 then Var (pick st cenv.ccodes)
        else ccode st cenv (max 0 (d - 1))
      in
      let x = fresh st "x" in
      emit
        (Bind
           ( x,
             mark Meas_selects_code
               (InstE (If (ArrayGet (lit_idx st, Var m), code (), code ()))) ));
      { cenv with ints = x :: cenv.ints })
    else cenv
  in
  let m, cenv =
    if d > 0 && (not single) && chance st 40 then
      let second =
        match cenv.planner with
        | Some planner when chance st 50 ->
            (* the planner's circuit flips the qubits whose bit is set, so it
               runs on a register as large as the bits it was given *)
            let c = fresh st "second" in
            let bits = pick st cenv.arrs in
            emit (Bind (c, mark Planner (App (InstE (Var planner), Var bits))));
            let bits_init =
              if bits = m then mark Section_uses_measurement (Var bits)
              else Var bits
            in
            Some (c, Some bits_init)
        | _ when chance st 50 ->
            (* a measured bit chooses the circuit spliced next *)
            let c = fresh st "chosen" in
            let a =
              if cenv.circs <> [] && chance st 50 then Var (pick st cenv.circs)
              else circ st cenv (d - 1)
            in
            emit
              (Bind
                 ( c,
                   mark Meas_selects_code
                     (If (ArrayGet (lit_idx st, Var m), a, circ st cenv (d - 1)))
                 ));
            Some (c, None)
        | _ -> None
      in
      let env2 =
        match second with
        | Some (c, _) -> { cenv with circs = c :: cenv.circs }
        | None -> cenv
      in
      let init =
        match Option.bind second snd with
        | Some i -> Some i
        | None when chance st 25 -> Some (mark Section_uses_measurement (Var m))
        | None -> None
      in
      (* an index computed from the measurement, used by the next section *)
      let env2, first =
        if st.n >= 2 && chance st 30 then (
          let j = fresh st "j" in
          let a = rand st st.n in
          let b = (a + 1) mod st.n in
          emit (Bind (j, If (ArrayGet (lit_idx st, Var m), Int a, Int b)));
          ( { env2 with ints = j :: env2.ints; idx = j :: env2.idx },
            Some
              (fun reg ->
                mark Section_uses_measurement (gate1 (gate st) (Var j) reg)) ))
        else (env2, None)
      in
      let must = Option.map fst second in
      let m2, cenv2 = section ?init ?must ?first env2 in
      (mark Multiple_sections (Var m2), cenv2)
    else (Var m, cenv)
  in
  let bit () = If (ArrayGet (lit_idx st, m), Int 1, Int 0) in
  let result =
    match want with
    | `Bit -> bit ()
    | `Int -> Op (Add, bit (), cint st cenv (min d 1))
    | `Any -> (
        match rand st 3 with
        | 0 -> m
        | 1 -> Tuple [ m; cint st cenv (min d 1) ]
        | _ -> Op (Add, bit (), cint st cenv (min d 1)))
  in
  Region (List.rev !stmts, result)

(** {1 Programs} *)

let lib_def st =
  let a = fresh st "a" and i = fresh st "i" and acc = fresh st "acc" in
  Gen
    ( a,
      Q,
      Fn
        ( i,
          TInt,
          Fn
            ( acc,
              qcode a,
              Quote (a, [ i ], Gate1 (gate st, Var i, Unquote (a, Var acc))) )
        ) )

let planner_def st =
  let c = fresh st "c" and bits = fresh st "bits" and p = fresh st "p" in
  let go = fresh st "go" and i = fresh st "i" and acc = fresh st "acc" in
  let r = fresh st "r" in
  let next = Op (Add, Var i, Int 1) in
  Gen
    ( c,
      C,
      Quote
        ( c,
          [],
          Fn
            ( bits,
              TArray TBool,
              Gen
                ( p,
                  Q,
                  letrec st
                    ( go,
                      TFun (TInt, xform_ty p),
                      Fn
                        ( i,
                          TInt,
                          Fn
                            ( acc,
                              qcode p,
                              If
                                ( Op (Eq, Var i, ArrayLength (Var bits)),
                                  Var acc,
                                  If
                                    ( ArrayGet (Var i, Var bits),
                                      App
                                        ( App (Var go, next),
                                          Quote
                                            ( p,
                                              [ i ],
                                              Gate1
                                                (X, Var i, Unquote (p, Var acc))
                                            ) ),
                                      App (App (Var go, next), Var acc) ) ) ) ),
                      Quote
                        ( p,
                          [],
                          Fn
                            ( r,
                              TQubits,
                              Unquote
                                ( p,
                                  App (App (Var go, Int 0), Quote (p, [], Var r))
                                ) ) ) ) ) ) ) )

(* The transformer as closed classical code: unlike [lib] it persists into
   later classical stages. *)
let libc_def st =
  let c = fresh st "c" in
  Gen (c, C, Quote (c, [], lib_def st))

(* A generator of a tuple or an array of closed code of one world, sometimes
   with indices beside the code. *)
let gtup_def st name : t * gtup =
  let world = if chance st 50 then C else Q in
  let a = fresh st "a" in
  let code () =
    match world with
    | C -> Quote (a, [], Int (1 + rand st 9))
    | Q ->
        let p = fresh st "p" in
        Quote (a, [], Fn (p, TQubits, gate_on st empty_env (Var p)))
  in
  let proj i t = Proj (t, i) and get i t = ArrayGet (Int i, t) in
  let ( >> ) f g t = g (f t) in
  let data () = Int (rand st st.n) in
  let body, codes, datas, gshapes =
    choose st
      [
        (2, fun () -> (Tuple [ code (); code () ], [ proj 0; proj 1 ], [], []));
        ( 2,
          fun () ->
            ( Tuple [ Tuple [ code (); code () ]; code () ],
              [ proj 0 >> proj 0; proj 0 >> proj 1; proj 1 ],
              [],
              [ Gen_tuple_nested ] ) );
        ( 2,
          fun () ->
            ( Array [ code (); code () ],
              [ get 0; get 1 ],
              [],
              [ Gen_tuple_array ] ) );
        ( 2,
          fun () ->
            ( Tuple [ data (); code () ],
              [ proj 1 ],
              [ proj 0 ],
              [ Gen_tuple_mixed ] ) );
        ( 1,
          fun () ->
            ( Tuple [ code (); Array [ code (); code () ]; data () ],
              [ proj 0; proj 1 >> get 0; proj 1 >> get 1 ],
              [ proj 2 ],
              [ Gen_tuple_mixed; Gen_tuple_nested; Gen_tuple_array ] ) );
      ]
  in
  (Gen (a, world, body), { gname = name; gworld = world; codes; datas; gshapes })

(* Top-level definitions the result does not depend on are dropped, so that
   every mark counted lies in code the program can reach; [keep] lists those
   kept on purpose. *)
let prune ~keep defs result =
  let live = ref (fst (fv result)) in
  List.filter
    (fun (x, e) ->
      if SS.mem x !live || List.mem x keep then (
        live := SS.union !live (fst (fv e));
        true)
      else false)
    defs

(** A program and the shapes it was generated for. *)
let program (rs : Random.State.t) : t =
  let st = make_st rs in
  let defs = ref [] in
  let keep = ref [] in
  let def x e = defs := (x, e) :: !defs in
  let env = ref empty_env in
  for _ = 1 to 2 + rand st 5 do
    choose st
      [
        ( 2,
          fun () ->
            let x = fresh st "i" in
            let v = rand st st.n in
            def x (Int v);
            env := add_idx !env x v );
        ( 1,
          fun () ->
            let x = fresh st "x" in
            def x (cint st !env 1);
            env := { !env with ints = x :: !env.ints } );
        ( 1,
          fun () ->
            let a = fresh st "arr" in
            def a (arr st !env);
            env := { !env with arrs = a :: !env.arrs } );
        ( 2,
          fun () ->
            let b = fresh st "flag" in
            def b (cbool st !env 1);
            env := { !env with bools = b :: !env.bools } );
        ( 2,
          fun () ->
            let t = fresh st "pair" in
            def t (Tuple [ cint st !env 1; cbool st !env 1 ]);
            env := { !env with tups = t :: !env.tups } );
        ( 3,
          fun () ->
            let c = fresh st "circ" in
            def c (circ st !env 1);
            env := { !env with circs = c :: !env.circs } );
        ( 3,
          fun () ->
            let c = fresh st "code" in
            def c (ccode st !env 1);
            env := { !env with ccodes = c :: !env.ccodes } );
        ( (if !env.lib = None then 2 else 0),
          fun () ->
            let l = fresh st "lib" in
            def l (lib_def st);
            env := { !env with lib = Some l } );
        ( (if !env.libc = None then 1 else 0),
          fun () ->
            let l = fresh st "libc" in
            def l (libc_def st);
            env := { !env with libc = Some l } );
        ( (if !env.planner = None then 2 else 0),
          fun () ->
            let p = fresh st "planner" in
            def p (planner_def st);
            env := { !env with planner = Some p } );
        ( 3,
          fun () ->
            let g = fresh st "gt" in
            let e, gt = gtup_def st g in
            def g e;
            env := { !env with gtups = gt :: !env.gtups } );
        ( 1,
          fun () ->
            let rg = fresh st "rg" in
            def rg (region st !env 1 `Int);
            env := { !env with regions = rg :: !env.regions } );
        ( (if st.fail_budget > 0 then 1 else 0),
          fun () ->
            ignore (spend_failure st);
            let u = fresh st "unused" in
            def u (mark Err_in_unused_code (failing_ccode st !env));
            keep := u :: !keep );
      ]
  done;
  let env = !env in
  let observe () =
    choose st
      [
        (3, fun () -> cint st env 2);
        (3, fun () -> Run (region st env 1 `Any));
        (2, fun () -> opened_region st env 1);
        ( (if env.circs <> [] then 2 else 0),
          fun () -> Run (region ~must:(pick st env.circs) st env 1 `Any) );
        ( 1,
          fun () ->
            let mk = fresh st "mk" and b = fresh st "b" in
            let v = rand st st.n in
            let inner = add_idx env b v in
            mark Region_from_function
              (Let
                 ( mk,
                   Fn (b, TInt, region st inner 1 `Any),
                   Run (App (Var mk, Int v)) )) );
        ( (if env.regions <> [] then 1 else 0),
          fun () ->
            let rg = pick st env.regions in
            Tuple [ Run (Var rg); mark Region_run_twice (Run (Var rg)) ] );
        ( (if env.circs <> [] || env.ccodes <> [] then 1 else 0),
          fun () -> Var (pick st (env.circs @ env.ccodes)) );
      ]
  in
  let result =
    match 1 + rand st 3 with
    | 1 -> observe ()
    | k -> Tuple (List.init k (fun _ -> observe ()))
  in
  let defs = prune ~keep:!keep !defs result in
  let body = List.fold_left (fun body (x, e) -> Let (x, e, body)) result defs in
  match List.sort_uniq compare st.init_sizes with
  | _ :: _ :: _ -> mark Mixed_register_sizes body
  | _ -> body

(** {1 Terms that must be rejected}

    Each template breaks exactly one typing rule of an otherwise well-typed
    program; the name says which. The random parts (literals, gate, register
    contents) vary the surroundings only. *)

let rejection_templates : (string * string * (st -> string)) list =
  let parts st =
    let k = rand st 4 and i = rand st st.n in
    let bits =
      to_source (Array (List.init st.n (fun _ -> Bool (chance st 30))))
    in
    (k, i, bits, gate_s (gate st))
  in
  let in_region bits body =
    Printf.sprintf "run { init r = %s; %s meas m = r2; m }" bits body
  in
  [
    ( "dispatch result is not ground",
      "not a ground type",
      fun st ->
        let k, i, bits, g = parts st in
        Printf.sprintf
          "run { init r = %s; r2 = %s %d r; meas m = r2; (fn (x : Int) -> x + \
           %d) }"
          bits g i k );
    ( "dispatch of bare code",
      "dispatch expects a layer type",
      fun st ->
        let k, _, _, _ = parts st in
        Printf.sprintf
          "gen d@Classical { quote d { fn (x : Int) -> unquote d (let y = run \
           (quote d { x }) in quote d { %d }) } }"
          k );
    ( "classifier quoted above another stage",
      "onto the stage that binds it",
      fun st ->
        let k, _, _, _ = parts st in
        Printf.sprintf
          "((gen a@Classical { quote a { gen b@Classical { quote b { quote a { \
           %d } } } } }) @[]) @[]"
          k );
    ( "@[] on a body that is not a quote",
      "Empty instantiation @[] requires",
      fun st ->
        let k, _, _, _ = parts st in
        Printf.sprintf
          "(gen c@Classical { (quote c { %d }, quote c { %d }) }) @[]" k (k + 1)
    );
    ( "instantiation of length 2",
      "only @[] and a single classifier",
      fun st ->
        let k, _, _, _ = parts st in
        Printf.sprintf
          "gen q1@Quantum { gen q2@Quantum { (gen a@Quantum { quote a { %d } \
           }) @[q1 q2] } }"
          k );
    ( "function across a measurement",
      "cross-stage reference",
      fun st ->
        let _, i, bits, g = parts st in
        Printf.sprintf
          "run { init q = %s; f = (fn (i : Int) -> let z = %s i q in i); meas \
           m = q; n = f %d; m }"
          bits g i );
    ( "function into a quantum stage",
      "cross-stage reference",
      fun st ->
        let _, i, bits, g = parts st in
        Printf.sprintf "let f = fn (j : Int) -> j in %s"
          (in_region bits (Printf.sprintf "r2 = %s (f %d) r;" g i)) );
    ( "crossing layer opened by @[]",
      "opened only by dispatch",
      fun st ->
        let k, _, bits, _ = parts st in
        Printf.sprintf "((region { init r = %s; meas m = r; %d }) @[]) @[]" bits
          k );
    ( "escape uses the licence of its own quote",
      "cross-stage reference",
      fun st ->
        let k, _, _, _ = parts st in
        Printf.sprintf
          "let z = %d in gen b@Classical { quote b capturing (z) { unquote b \
           (quote b { z }) } }"
          k );
    ( "top-level quote without a clause",
      "cross-stage reference",
      fun st ->
        let _, i, _, g = parts st in
        Printf.sprintf
          "let i = %d in gen q@Quantum { quote q { fn (r : Qubits) -> %s i r } \
           }"
          i g );
    ( "type not well-formed at its stage",
      "is not well-formed at stage",
      fun st ->
        let k, _, _, _ = parts st in
        Printf.sprintf "fn (f : Int -> Qubits) -> %d" k );
    ( "if at a quantum stage",
      "Conditionals (if) only allowed in Classical world",
      fun st ->
        let k, i, bits, g = parts st in
        in_region bits
          (Printf.sprintf "r2 = if %b then %s %d r else r;" (k < 2) g i) );
    ( "operator at a quantum stage",
      "Operator + only allowed in Classical world",
      fun st ->
        let _, i, bits, g = parts st in
        in_region bits (Printf.sprintf "r2 = %s (%d + 0) r;" g i) );
    ( "let rec at a quantum stage",
      "(let rec) only allowed in Classical world",
      fun st ->
        let _, i, bits, g = parts st in
        in_region bits
          (Printf.sprintf
             "r2 = (let rec f : Qubits -> Qubits = fn (p : Qubits) -> %s %d p \
              in f r);"
             g i) );
    ( "higher-order parameter at a quantum stage",
      "is not first-order",
      fun st ->
        let _, i, bits, g = parts st in
        in_region bits
          (Printf.sprintf
             "h = fn (f : Int -> Int) -> %s %d r; r2 = h (fn (x : Int) -> x);" g
             i) );
    ( "code parameter at a quantum stage",
      "is not first-order",
      fun st ->
        let _, i, bits, g = parts st in
        in_region bits
          (Printf.sprintf
             "h = gen a@Quantum { fn (k : Code a Qubits) -> %s %d r }; r2 = r;"
             g i) );
    ( "array at a quantum stage",
      "Array operations only allowed in Classical world",
      fun st ->
        let k, i, bits, g = parts st in
        in_region bits (Printf.sprintf "xs = [%d]; r2 = %s %d r;" k g i) );
  ]

type rejection = { rule : string; reason : string; source : string }
(** A program breaking [rule]; the checker's message must contain [reason]. *)

let rejected (rs : Random.State.t) : rejection =
  let st = make_st rs in
  let rule, reason, template = pick st rejection_templates in
  { rule; reason; source = template st }

(** The [i]-th rejected term of a sample that cycles through the templates, so
    that every rule is broken equally often. *)
let rejected_nth (i : int) (rs : Random.State.t) : rejection =
  let st = make_st rs in
  let rule, reason, template =
    List.nth rejection_templates (i mod List.length rejection_templates)
  in
  { rule; reason; source = template st }
