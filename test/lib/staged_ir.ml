(** A small surface-level syntax for generated staged programs: what the
    generator builds, prints to OHML source, and renames.

    Programs are kept as this tree rather than as strings so that binders are
    explicit (the renaming property needs them) and so that each generated
    construct can carry the shape it was generated for ({!Mark}). *)

module SS = Set.Make (String)
module SM = Map.Make (String)

type world = Q | C

type ty =
  | TInt
  | TBool
  | TQubits
  | TArray of ty
  | TTuple of ty list
  | TFun of ty * ty
  | TCode of string * ty
  | TForall of string * world * ty

(** The shapes the generator must reach. Each is tied to one requirement on the
    staged-program generator; {!row_of_shape} groups them by requirement. *)
type shape =
  | Code_typed_terms  (** terms of code types and of type [Qubits] *)
  | Escape_via_recursion
      (** open code built by an escape under a binder, passed through a
          recursive function *)
  | Escape_via_higher_order  (** ... through a higher-order function *)
  | Escape_via_array  (** ... carried in an array *)
  | Escape_via_tuple_fn
      (** ... carried in a tuple together with a function, or returned by a
          function *)
  | Nested_quote_depth2
      (** a quote inside a quote, with a depth-2 escape, opened and then built
          again *)
  | Shared_splice  (** the same code value spliced in two places *)
  | Binder_rebuilt  (** one source binder built several times by recursion *)
  | Classical_code_across_meas
      (** closed classical code opened after a measurement *)
  | Planner  (** ... which itself generates the next quantum circuit *)
  | Multiple_sections  (** init ... meas ... init ... meas *)
  | Region_from_function
      (** a region value returned by a function, run later *)
  | Region_run_twice  (** one region value run twice *)
  | Classifier_instantiation
      (** [@[b]] on a classifier-polymorphic transformer *)
  | Run_in_escape
  | Run_in_gen_body
  | Quantum_let
  | Quantum_curried_function
  | Quantum_tuple
  | Quantum_discarded
      (** a computation at a quantum stage whose result is unused *)
  | Quantum_stage_staging
      (** gen / quote / escape / [@[b]] / [@[]] at a quantum stage *)
  | Continuation_captures
      (** the classical continuation of a measurement uses an array or closed
          classical code bound before it *)
  | Clauseless_quote_in_region
      (** a quote without a clause using a licence inferred by the region *)
  | Two_runs_in_quote
      (** two escapes containing [run] in one quote, whose jobs differ *)
  | Gen_body_computation
      (** a [gen] body that computes something before returning its quote *)
  | Nesting_depth3  (** quotes nested three deep with a depth-3 escape *)
  | Run_code_layer  (** [run] of closed classical code rather than a region *)
  | Meas_selects_code
      (** a measured bit chooses which code is spliced or opened later *)
  | Err_in_escape  (** an escape that fails when evaluated, in code opened *)
  | Err_in_gen_body  (** a [gen] body that fails when evaluated *)
  | Err_in_unused_code
      (** an escape or [gen] body that fails when evaluated, in code never
          opened *)
  | Err_after_meas  (** a computation after a measurement that fails *)
  | Err_gate_duplicate  (** a multi-qubit gate whose indices coincide *)
  | Lifted_bool  (** a captured Bool used inside a quote *)
  | Lifted_array  (** a captured array used inside a quote *)
  | Lifted_tuple  (** a captured tuple used inside a quote *)
  | Lifted_code  (** captured closed classical code opened inside a quote *)
  | Gate_y
  | Gate_swap
  | Gate_toffoli
  | Multi_qubit_variable_index
      (** a CNOT, SWAP or Toffoli with an index held in a variable *)
  | Mixed_register_sizes  (** registers of different sizes in one program *)
  | Instance_recursion
      (** a generator capturing a recursive function's parameter, built at one
          depth of the recursion and opened at another *)
  | Instance_recursion_gate
      (** ... where the parameter is a gate index in the generated circuit *)
  | Instance_two_calls
      (** generators from two calls of one function, opened after both *)
  | Instance_nested_call
      (** a generator opened inside a later call of the function that made it,
          whose parameter then has another value *)
  | Opened_region_unrun
      (** a region opened by [@[]] whose result is bound and never run *)
  | Opened_region_run_once  (** ... run once *)
  | Opened_region_run_twice  (** ... run twice *)
  | Opened_region_other_run_first
      (** another region run between the [@[]] and the opened region's run *)
  | Opened_region_indirect
      (** the region opened is a function's result, a tuple's component, an
          array's element or an [if]'s result *)
  | Opened_region_in_function
      (** a region opened inside a function called twice *)
  | Opened_region_in_recursion
      (** a region opened inside a recursion, before the recursive call, and
          used after it *)
  | Opened_region_stored
      (** an opened region kept in a tuple or an array and run from there *)
  | Init_rhs_run
      (** the [init] right-hand side of an opened region runs another region *)
  | Init_rhs_failure  (** ... fails *)
  | Init_rhs_instance
      (** ... depends on a binder with several live instances *)
  | Gen_tuple_classical_code
      (** a generator whose value is a tuple or array of classical code, renamed
          with [@[b]] and its components opened *)
  | Gen_tuple_quantum_code
      (** ... of quantum code, its components spliced into a circuit *)
  | Gen_tuple_nested  (** ... a nested tuple of code *)
  | Gen_tuple_array  (** ... an array of code *)
  | Gen_tuple_mixed  (** ... code mixed with data *)
  | Gen_tuple_in_quote
      (** such a generator captured by a clause into a quote and used there *)
  | Gen_tuple_after_meas
      (** ... used in a measurement continuation, licensed by the region *)
  | Quantum_fn_tuple
      (** a first-order function at a quantum stage taking and returning a tuple
          of a register and an index *)
  | Quantum_partial_application
      (** a curried function at a quantum stage applied to its index only, the
          result applied later or never *)
  | Quantum_nested_tuple
      (** a nested tuple of a register and indices at a quantum stage, projected
      *)
  | Quantum_code_applied_twice
      (** quantum code built at the quantum stage and applied twice there *)
  | Classical_quote_at_quantum_stage
      (** closed classical code built at a quantum stage, opened after the
          measurement *)
  | Section_uses_measurement
      (** a later section initialised from, or indexing by, an earlier section's
          measurement *)
  | Rejected of string  (** a term breaking one typing rule; the rule's tag *)

let shape_name = function
  | Code_typed_terms -> "code-typed and qubits-typed terms"
  | Escape_via_recursion -> "open code under a binder, via recursion"
  | Escape_via_higher_order -> "open code under a binder, via higher-order fn"
  | Escape_via_array -> "open code under a binder, via an array"
  | Escape_via_tuple_fn -> "open code under a binder, via tuple or fn"
  | Nested_quote_depth2 -> "nested quote with depth-2 escape"
  | Shared_splice -> "same code spliced at two places"
  | Binder_rebuilt -> "same source binder built repeatedly"
  | Classical_code_across_meas -> "closed classical code across meas"
  | Planner -> "classical code generating quantum code (planner)"
  | Multiple_sections -> "multiple sections init/meas/init/meas"
  | Region_from_function -> "region returned by a function, run later"
  | Region_run_twice -> "same region value run twice"
  | Classifier_instantiation -> "classifier-polymorphic transformer @[b]"
  | Run_in_escape -> "run inside an escape"
  | Run_in_gen_body -> "run inside a gen body"
  | Quantum_let -> "quantum-stage let"
  | Quantum_curried_function -> "quantum-stage curried function"
  | Quantum_tuple -> "quantum-stage tuple and projection"
  | Quantum_discarded -> "quantum-stage discarded computation"
  | Quantum_stage_staging -> "gen/quote/escape/@[b]/@[] at a quantum stage"
  | Continuation_captures -> "meas continuation uses array / closed code"
  | Clauseless_quote_in_region -> "clause-less quote using inferred licence"
  | Two_runs_in_quote -> "two escapes with run in one quote"
  | Gen_body_computation -> "gen body computing before its quote"
  | Nesting_depth3 -> "quote/escape nesting depth 3"
  | Run_code_layer -> "run of closed classical code"
  | Meas_selects_code -> "measured bit selects the code used later"
  | Err_in_escape -> "failing escape, code opened"
  | Err_in_gen_body -> "failing gen body"
  | Err_in_unused_code -> "failing escape or gen body, never opened"
  | Err_after_meas -> "failing computation after meas"
  | Err_gate_duplicate -> "multi-qubit gate with duplicate indices"
  | Lifted_bool -> "captured Bool used in a quote"
  | Lifted_array -> "captured array used in a quote"
  | Lifted_tuple -> "captured tuple used in a quote"
  | Lifted_code -> "captured closed code opened in a quote"
  | Gate_y -> "gate Y"
  | Gate_swap -> "gate SWAP"
  | Gate_toffoli -> "gate Toffoli"
  | Multi_qubit_variable_index -> "multi-qubit gate with a variable index"
  | Mixed_register_sizes -> "registers of different sizes"
  | Instance_recursion -> "generator built at depth i, opened at depth j"
  | Instance_recursion_gate -> "... with the parameter as a gate index"
  | Instance_two_calls -> "generators of two calls, opened after both"
  | Instance_nested_call -> "generator opened inside a later call"
  | Opened_region_unrun -> "region opened by @[], never run"
  | Opened_region_run_once -> "region opened by @[], run once"
  | Opened_region_run_twice -> "region opened by @[], run twice"
  | Opened_region_other_run_first -> "another run between @[] and run"
  | Opened_region_indirect -> "opened region from a fn, tuple, array or if"
  | Opened_region_in_function -> "region opened in a function called twice"
  | Opened_region_in_recursion -> "region opened in a recursion"
  | Opened_region_stored -> "opened region stored in a tuple or array"
  | Init_rhs_run -> "init right-hand side runs a region"
  | Init_rhs_failure -> "init right-hand side fails"
  | Init_rhs_instance -> "init right-hand side reads a multi-instance binder"
  | Gen_tuple_classical_code -> "generator of tuple/array of classical code"
  | Gen_tuple_quantum_code -> "generator of tuple/array of quantum code"
  | Gen_tuple_nested -> "... nested tuple of code"
  | Gen_tuple_array -> "... array of code"
  | Gen_tuple_mixed -> "... code mixed with data"
  | Gen_tuple_in_quote -> "... captured by a clause into a quote"
  | Gen_tuple_after_meas -> "... used in a meas continuation"
  | Quantum_fn_tuple -> "quantum-stage fn on a tuple, returning a tuple"
  | Quantum_partial_application -> "quantum-stage partial application"
  | Quantum_nested_tuple -> "quantum-stage nested tuple and projections"
  | Quantum_code_applied_twice ->
      "quantum code built at quantum stage, applied twice"
  | Classical_quote_at_quantum_stage ->
      "classical quote built at a quantum stage"
  | Section_uses_measurement -> "later section uses an earlier measurement"
  | Rejected rule -> "rejected: " ^ rule

(** Every shape of a well-typed program, in requirement order. *)
let program_shapes =
  [
    Code_typed_terms;
    Escape_via_recursion;
    Escape_via_higher_order;
    Escape_via_array;
    Escape_via_tuple_fn;
    Nested_quote_depth2;
    Shared_splice;
    Binder_rebuilt;
    Classical_code_across_meas;
    Planner;
    Multiple_sections;
    Region_from_function;
    Region_run_twice;
    Classifier_instantiation;
    Run_in_escape;
    Run_in_gen_body;
    Quantum_let;
    Quantum_curried_function;
    Quantum_tuple;
    Quantum_discarded;
    Quantum_stage_staging;
    Continuation_captures;
    Clauseless_quote_in_region;
    Two_runs_in_quote;
    Gen_body_computation;
    Nesting_depth3;
    Run_code_layer;
    Meas_selects_code;
    Err_in_escape;
    Err_in_gen_body;
    Err_in_unused_code;
    Err_after_meas;
    Err_gate_duplicate;
    Lifted_bool;
    Lifted_array;
    Lifted_tuple;
    Lifted_code;
    Gate_y;
    Gate_swap;
    Gate_toffoli;
    Multi_qubit_variable_index;
    Mixed_register_sizes;
    Instance_recursion;
    Instance_recursion_gate;
    Instance_two_calls;
    Instance_nested_call;
    Opened_region_unrun;
    Opened_region_run_once;
    Opened_region_run_twice;
    Opened_region_other_run_first;
    Opened_region_indirect;
    Opened_region_in_function;
    Opened_region_in_recursion;
    Opened_region_stored;
    Init_rhs_run;
    Init_rhs_failure;
    Init_rhs_instance;
    Gen_tuple_classical_code;
    Gen_tuple_quantum_code;
    Gen_tuple_nested;
    Gen_tuple_array;
    Gen_tuple_mixed;
    Gen_tuple_in_quote;
    Gen_tuple_after_meas;
    Quantum_fn_tuple;
    Quantum_partial_application;
    Quantum_nested_tuple;
    Quantum_code_applied_twice;
    Classical_quote_at_quantum_stage;
    Section_uses_measurement;
  ]

(** The generator requirements, in order, as one-line summaries. *)
let rows =
  [
    "code types and qubits";
    "open code from an escape under a binder";
    "nested quote, depth-2 escape";
    "shared splice, binder built repeatedly";
    "closed classical code across meas, planner";
    "sections, region values";
    "classifier instantiation @[b]";
    "run in escape and in gen body";
    "quantum-stage let, curried fn, tuple, discarded computation";
    "staging at a quantum stage, meas continuation captures";
    "clause-less quote in a region";
    "rejected terms (one rule broken)";
    "failures: escapes, gen bodies, unused code, after meas, gates";
    "captured values lifted into quotes";
    "gates and register sizes";
    "one binder with several live instances";
    "regions opened by @[] (when the init right-hand side is evaluated)";
    "generators of tuples and arrays of code, captured";
    "quantum segments: functions, tuples, code, sections";
  ]

let row_of_shape = function
  | Code_typed_terms -> 1
  | Escape_via_recursion | Escape_via_higher_order | Escape_via_array
  | Escape_via_tuple_fn ->
      2
  | Nested_quote_depth2 | Nesting_depth3 -> 3
  | Shared_splice | Binder_rebuilt -> 4
  | Classical_code_across_meas | Planner | Run_code_layer | Meas_selects_code ->
      5
  | Multiple_sections | Region_from_function | Region_run_twice -> 6
  | Classifier_instantiation -> 7
  | Run_in_escape | Run_in_gen_body | Two_runs_in_quote | Gen_body_computation
    ->
      8
  | Quantum_let | Quantum_curried_function | Quantum_tuple | Quantum_discarded
    ->
      9
  | Quantum_stage_staging | Continuation_captures -> 10
  | Clauseless_quote_in_region -> 11
  | Rejected _ -> 12
  | Err_in_escape | Err_in_gen_body | Err_in_unused_code | Err_after_meas
  | Err_gate_duplicate ->
      13
  | Lifted_bool | Lifted_array | Lifted_tuple | Lifted_code -> 14
  | Gate_y | Gate_swap | Gate_toffoli | Multi_qubit_variable_index
  | Mixed_register_sizes ->
      15
  | Instance_recursion | Instance_recursion_gate | Instance_two_calls
  | Instance_nested_call ->
      16
  | Opened_region_unrun | Opened_region_run_once | Opened_region_run_twice
  | Opened_region_other_run_first | Opened_region_indirect
  | Opened_region_in_function | Opened_region_in_recursion
  | Opened_region_stored | Init_rhs_run | Init_rhs_failure | Init_rhs_instance
    ->
      17
  | Gen_tuple_classical_code | Gen_tuple_quantum_code | Gen_tuple_nested
  | Gen_tuple_array | Gen_tuple_mixed | Gen_tuple_in_quote
  | Gen_tuple_after_meas ->
      18
  | Quantum_fn_tuple | Quantum_partial_application | Quantum_nested_tuple
  | Quantum_code_applied_twice | Classical_quote_at_quantum_stage
  | Section_uses_measurement ->
      19

type gate1 = H | X | Y | Z
type gate2 = CNOT | SWAP
type op = Add | Sub | Mul | Div | Eq | Lt

type t =
  | Var of string
  | Int of int
  | Bool of bool
  | Fn of string * ty * t
  | App of t * t
  | Let of string * t * t
  | LetRec of string * ty option * t * t
      (** [let rec f : ty = value in body], or [let rec f = value in body] when
          the return type is left to inference *)
  | If of t * t * t
  | Op of op * t * t
  | Tuple of t list
  | Proj of t * int
  | Array of t list
  | ArrayGet of t * t  (** index, array *)
  | ArrayLength of t
  | Gate1 of gate1 * t * t
  | Gate2 of gate2 * t * t * t
  | Toffoli of t * t * t * t
  | Gen of string * world * t
  | Quote of string * string list * t  (** [[]] is a quote without a clause *)
  | Unquote of string * t
  | InstE of t
  | InstR of t * string
  | Run of t
  | Region of stmt list * t
  | Mark of shape * t  (** records the shape; no meaning of its own *)

and stmt =
  | Init of string * t
  | Meas of string * t
  | Bind of string * t
  | Splice of string * t * t  (** [x = splice circuit register] *)

(** {1 Printing} *)

let world_kw = function Q -> "Quantum" | C -> "Classical"

let rec ty_s = function
  | TInt -> "Int"
  | TBool -> "Bool"
  | TQubits -> "Qubits"
  | TArray t -> "Array " ^ ty_atom t
  | TTuple ts -> String.concat " * " (List.map ty_atom ts)
  | TFun (a, b) -> ty_atom a ^ " -> " ^ ty_atom b
  | TCode (q, t) -> "Code " ^ q ^ " " ^ ty_atom t
  | TForall (q, w, t) -> "forall " ^ q ^ "@" ^ world_kw w ^ ". " ^ ty_s t

and ty_atom t =
  match t with TInt | TBool | TQubits -> ty_s t | _ -> "(" ^ ty_s t ^ ")"

let op_s = function
  | Add -> "+"
  | Sub -> "-"
  | Mul -> "*"
  | Div -> "/"
  | Eq -> "="
  | Lt -> "<"

let gate_s = function H -> "H" | X -> "X" | Y -> "Y" | Z -> "Z"
let gate2_s = function CNOT -> "CNOT" | SWAP -> "SWAP"

let rec expr = function
  | Mark (_, e) -> expr e
  | Fn (x, ty, b) -> Printf.sprintf "fn (%s : %s) -> %s" x (ty_s ty) (expr b)
  | Let (x, e1, e2) -> Printf.sprintf "let %s = %s in\n%s" x (expr e1) (expr e2)
  | LetRec (f, Some ty, v, b) ->
      Printf.sprintf "let rec %s : %s =\n  %s in\n%s" f (ty_s ty) (expr v)
        (expr b)
  | LetRec (f, None, v, b) ->
      Printf.sprintf "let rec %s =\n  %s in\n%s" f (expr v) (expr b)
  | If (c, a, b) ->
      Printf.sprintf "if %s then %s else %s" (expr c) (expr a) (expr b)
  | Gen (q, w, b) -> Printf.sprintf "gen %s@%s { %s }" q (world_kw w) (expr b)
  | Op (o, a, b) -> Printf.sprintf "%s %s %s" (atom a) (op_s o) (atom b)
  | App (f, a) -> Printf.sprintf "%s %s" (head f) (atom a)
  | InstE e -> Printf.sprintf "%s @[]" (head e)
  | InstR (e, b) -> Printf.sprintf "%s @[%s]" (head e) b
  | Proj (e, i) -> Printf.sprintf "%s.%d" (atom e) i
  | Gate1 (g, i, r) -> Printf.sprintf "%s %s %s" (gate_s g) (atom i) (atom r)
  | Gate2 (g, c, t, r) ->
      Printf.sprintf "%s %s %s %s" (gate2_s g) (atom c) (atom t) (atom r)
  | Toffoli (a, b, t, r) ->
      Printf.sprintf "Toffoli %s %s %s %s" (atom a) (atom b) (atom t) (atom r)
  | Run (Region (ss, r)) -> "run " ^ region_body ss r
  | Run e -> "run " ^ atom e
  | Region (ss, r) -> "region " ^ region_body ss r
  | e -> atom e

(* The head of an application or instantiation may itself be one. *)
and head = function
  | Mark (_, e) -> head e
  | (App _ | InstE _ | InstR _) as e -> expr e
  | e -> atom e

and atom = function
  | Mark (_, e) -> atom e
  | Var x -> x
  | Int n -> if n >= 0 then Int.to_string n else "(" ^ Int.to_string n ^ ")"
  | Bool b -> Bool.to_string b
  | Tuple [] -> "()"
  | Tuple es -> "(" ^ String.concat ", " (List.map expr es) ^ ")"
  | Array es -> "[" ^ String.concat "; " (List.map expr es) ^ "]"
  | ArrayGet (i, a) -> Printf.sprintf "array_get %s %s" (atom i) (atom a)
  | ArrayLength a -> Printf.sprintf "array_length %s" (atom a)
  | Quote (q, caps, b) ->
      let clause =
        match caps with
        | [] -> ""
        | _ -> " capturing (" ^ String.concat ", " caps ^ ")"
      in
      Printf.sprintf "quote %s%s { %s }" q clause (expr b)
  | Unquote (q, e) -> Printf.sprintf "unquote %s (%s)" q (expr e)
  | e -> "(" ^ expr e ^ ")"

and region_body ss r =
  let stmt = function
    | Init (x, e) -> Printf.sprintf "init %s = %s;" x (expr e)
    | Meas (x, e) -> Printf.sprintf "meas %s = %s;" x (expr e)
    | Bind (x, e) -> Printf.sprintf "%s = %s;" x (expr e)
    | Splice (x, c, r) ->
        Printf.sprintf "%s = splice %s %s;" x (atom c) (atom r)
  in
  "{\n  "
  ^ String.concat "\n  " (List.map stmt ss @ [ "(" ^ expr r ^ ")" ])
  ^ "\n}"

let to_source = expr

(** {1 Shapes} *)

let rec shapes_acc acc = function
  | Mark (s, e) -> shapes_acc (s :: acc) e
  | Var _ | Int _ | Bool _ -> acc
  | Fn (_, _, e)
  | Proj (e, _)
  | ArrayLength e
  | Gen (_, _, e)
  | Quote (_, _, e)
  | Unquote (_, e)
  | InstE e
  | InstR (e, _)
  | Run e ->
      shapes_acc acc e
  | App (a, b)
  | Let (_, a, b)
  | LetRec (_, _, a, b)
  | Op (_, a, b)
  | ArrayGet (a, b)
  | Gate1 (_, a, b) ->
      shapes_acc (shapes_acc acc a) b
  | If (a, b, c) | Gate2 (_, a, b, c) ->
      List.fold_left shapes_acc acc [ a; b; c ]
  | Toffoli (a, b, c, d) -> List.fold_left shapes_acc acc [ a; b; c; d ]
  | Tuple es | Array es -> List.fold_left shapes_acc acc es
  | Region (ss, r) ->
      let stmt acc = function
        | Init (_, e) | Meas (_, e) | Bind (_, e) -> shapes_acc acc e
        | Splice (_, c, r) -> shapes_acc (shapes_acc acc c) r
      in
      shapes_acc (List.fold_left stmt acc ss) r

(** The shapes a program contains, without repetition. *)
let shapes (t : t) : shape list = List.sort_uniq compare (shapes_acc [] t)

(** {1 Programs whose behaviour depends on build-at-quote}

    Under the build-at-quote semantics an escape is evaluated once, when its
    quote is built (whether or not the code is ever opened or the branch holding
    it taken), and a [gen] body once, when the [gen] is reached. An evaluator
    that instead evaluated an escape each time the code holding it runs, or a
    [gen] body at every instantiation, would agree on a program unless that
    evaluation has an observable effect: it sends a job ([run]), it may fail, or
    it is a recursion that only an untaken branch stopped.
    {!build_at_quote_reasons} finds those places by the program's structure
    alone, not by its marks; the generator's report counts them, as a measure of
    how much of the sample tells the two apart.

    It over-approximates: an operation that may fail counts whether or not it
    does, and whether or not the code is opened (an error that happens under
    both semantics still moves relative to the jobs around it). It sees through
    calls only to functions defined inside the escape or [gen] body examined;
    functions from outside that the generator calls there ([lib], [planner],
    transformer parameters, region values) only build code, and a [run] of a
    region value is a [run] in its own right. *)

type sensitivity =
  | Run_in_escape_operand
  | Run_in_gen_body_direct
  | May_fail_in_escape
  | May_fail_in_gen_body
  | If_guarding_escape

let sensitivity_name = function
  | Run_in_escape_operand -> "run in an escape"
  | Run_in_gen_body_direct -> "run in a gen body"
  | May_fail_in_escape -> "possible failure in an escape"
  | May_fail_in_gen_body -> "possible failure in a gen body"
  | If_guarding_escape -> "if in a quote with an escape in a branch"

(* What evaluating [t] at its own stage may do: send a job, or fail. A quote or
   region literal is only built, so its body is not entered (escapes in it are
   examined on their own). A function bound by [let]/[let rec] is entered where
   it is called; any other function value (an argument, a tuple component, an
   applied literal) is entered where it stands. *)
let effects (t : t) : [ `Run | `Fail ] list =
  let found = ref [] in
  let note e = if not (List.mem e !found) then found := e :: !found in
  let rec go (fns : (string * t) list) (seen : string list) t =
    let g = go fns seen in
    match t with
    | Mark (_, e) -> g e
    | Var _ | Int _ | Bool _ -> ()
    | Quote _ | Region _ -> ()
    | Run e ->
        note `Run;
        g e
    | Op (Div, a, b) ->
        (match b with Int k when k <> 0 -> () | _ -> note `Fail);
        g a;
        g b
    | ArrayGet (Int i, Array es) ->
        if i < 0 || i >= List.length es then note `Fail;
        List.iter g es
    | ArrayGet (a, b) ->
        note `Fail;
        g a;
        g b
    | Gate1 (_, a, b) ->
        note `Fail;
        g a;
        g b
    | Gate2 (_, a, b, c) ->
        note `Fail;
        List.iter g [ a; b; c ]
    | Toffoli (a, b, c, d) ->
        note `Fail;
        List.iter g [ a; b; c; d ]
    | Let (x, (Fn _ as f), body) -> go ((x, f) :: fns) seen body
    | LetRec (f, _, (Fn _ as v), body) -> go ((f, v) :: fns) seen body
    | App (Var f, arg) -> (
        g arg;
        match List.assoc_opt f fns with
        | Some (Fn (_, _, body)) when not (List.mem f seen) ->
            go fns (f :: seen) body
        | _ -> ())
    | App (h, arg) ->
        g h;
        g arg
    | Fn (_, _, e)
    | Proj (e, _)
    | ArrayLength e
    | Gen (_, _, e)
    | Unquote (_, e)
    | InstE e
    | InstR (e, _) ->
        g e
    | Let (_, a, b) | LetRec (_, _, a, b) | Op (_, a, b) ->
        g a;
        g b
    | If (a, b, c) -> List.iter g [ a; b; c ]
    | Tuple es | Array es -> List.iter g es
  in
  go [] [] t;
  !found

(* An escape at the level of the quote being walked, i.e. not inside a quote
   nested in [t]. *)
let rec has_level_escape = function
  | Unquote _ -> true
  | Quote _ -> false
  | t -> List.exists has_level_escape (children t)

and children = function
  | Mark (_, e)
  | Fn (_, _, e)
  | Proj (e, _)
  | ArrayLength e
  | Gen (_, _, e)
  | Quote (_, _, e)
  | Unquote (_, e)
  | InstE e
  | InstR (e, _)
  | Run e ->
      [ e ]
  | Var _ | Int _ | Bool _ -> []
  | App (a, b)
  | Let (_, a, b)
  | LetRec (_, _, a, b)
  | Op (_, a, b)
  | ArrayGet (a, b)
  | Gate1 (_, a, b) ->
      [ a; b ]
  | If (a, b, c) | Gate2 (_, a, b, c) -> [ a; b; c ]
  | Toffoli (a, b, c, d) -> [ a; b; c; d ]
  | Tuple es | Array es -> es
  | Region (ss, r) ->
      List.concat_map
        (function
          | Init (_, e) | Meas (_, e) | Bind (_, e) -> [ e ]
          | Splice (_, c, r) -> [ c; r ])
        ss
      @ [ r ]

(** Why the program may behave differently under build-at-quote; empty when it
    may not. *)
let build_at_quote_reasons (p : t) : sensitivity list =
  let found = ref [] in
  let note s = if not (List.mem s !found) then found := s :: !found in
  (* [depth]: how many quotes enclose the current point, counting an escape as
     leaving one. *)
  let rec walk depth t =
    (match t with
    | Unquote (_, e) ->
        let eff = effects e in
        if List.mem `Run eff then note Run_in_escape_operand;
        if List.mem `Fail eff then note May_fail_in_escape
    | Gen (_, _, body) ->
        let eff = effects body in
        if List.mem `Run eff then note Run_in_gen_body_direct;
        if List.mem `Fail eff then note May_fail_in_gen_body
    | If (_, a, b) when depth > 0 ->
        if has_level_escape a || has_level_escape b then note If_guarding_escape
    | _ -> ());
    let depth' =
      match t with
      | Quote _ -> depth + 1
      | Unquote _ -> max 0 (depth - 1)
      | _ -> depth
    in
    List.iter (walk depth') (children t)
  in
  walk 0 p;
  List.rev !found

(** Whether the program is one on which build-at-quote and evaluating escapes
    and [gen] bodies late may differ. *)
let build_at_quote_sensitive (p : t) : bool = build_at_quote_reasons p <> []

(** {1 Free names} *)

let rec ty_cls = function
  | TInt | TBool | TQubits -> SS.empty
  | TArray t -> ty_cls t
  | TTuple ts -> List.fold_left (fun s t -> SS.union s (ty_cls t)) SS.empty ts
  | TFun (a, b) -> SS.union (ty_cls a) (ty_cls b)
  | TCode (q, t) -> SS.add q (ty_cls t)
  | TForall (q, _, t) -> SS.remove q (ty_cls t)

(** Free term variables and free classifiers. *)
let rec fv (t : t) : SS.t * SS.t =
  let union (a, b) (c, d) = (SS.union a c, SS.union b d) in
  let none = (SS.empty, SS.empty) in
  let all = List.fold_left (fun acc e -> union acc (fv e)) none in
  match t with
  | Mark (_, e) -> fv e
  | Var x -> (SS.singleton x, SS.empty)
  | Int _ | Bool _ -> none
  | Fn (x, ty, b) ->
      let vs, cs = fv b in
      (SS.remove x vs, SS.union cs (ty_cls ty))
  | Let (x, e1, e2) ->
      let vs, cs = fv e2 in
      union (fv e1) (SS.remove x vs, cs)
  | LetRec (f, ty, v, b) ->
      let vs, cs = union (fv v) (fv b) in
      let ann = match ty with Some ty -> ty_cls ty | None -> SS.empty in
      (SS.remove f vs, SS.union cs ann)
  | App (a, b) | Op (_, a, b) | ArrayGet (a, b) | Gate1 (_, a, b) ->
      all [ a; b ]
  | If (a, b, c) | Gate2 (_, a, b, c) -> all [ a; b; c ]
  | Toffoli (a, b, c, d) -> all [ a; b; c; d ]
  | Tuple es | Array es -> all es
  | Proj (e, _) | ArrayLength e | InstE e | Run e -> fv e
  | Gen (q, _, b) ->
      let vs, cs = fv b in
      (vs, SS.remove q cs)
  | Quote (q, caps, b) ->
      let vs, cs = fv b in
      (SS.union vs (SS.of_list caps), SS.add q cs)
  | Unquote (q, e) ->
      let vs, cs = fv e in
      (vs, SS.add q cs)
  | InstR (e, b) ->
      let vs, cs = fv e in
      (vs, SS.add b cs)
  | Region (ss, r) -> fv_region ss r

and fv_region ss r =
  match ss with
  | [] -> fv r
  | s :: rest ->
      let vs, cs = fv_region rest r in
      let bound, rhs =
        match s with
        | Init (x, e) | Meas (x, e) | Bind (x, e) -> (x, [ e ])
        | Splice (x, c, r) -> (x, [ c; r ])
      in
      List.fold_left
        (fun (a, b) e ->
          let c, d = fv e in
          (SS.union a c, SS.union b d))
        (SS.remove bound vs, cs)
        rhs

(** {1 Renaming} *)

type policy = {
  var : avoid:SS.t -> string -> string;
  cls : avoid:SS.t -> string -> string;
  shadow_classifiers : bool;
      (** whether a [gen] may reuse the name of an enclosing [gen] *)
}
(** How a binder is renamed, given the new names of the free names of its scope
    (which the new name must not capture). *)

let lookup env x = match SM.find_opt x env with Some y -> y | None -> x

let rec rename_ty ce = function
  | (TInt | TBool | TQubits) as t -> t
  | TArray t -> TArray (rename_ty ce t)
  | TTuple ts -> TTuple (List.map (rename_ty ce) ts)
  | TFun (a, b) -> TFun (rename_ty ce a, rename_ty ce b)
  | TCode (q, t) -> TCode (lookup ce q, rename_ty ce t)
  (* A [forall] in an annotation binds a name local to the type; it is left as
     written and shields its body from the term's renaming. *)
  | TForall (q, w, t) -> TForall (q, w, rename_ty (SM.remove q ce) t)

let rename (p : policy) (t : t) : t =
  let avoid_vars ve x scope =
    SS.fold
      (fun y acc -> if String.equal x y then acc else SS.add (lookup ve y) acc)
      scope SS.empty
  in
  let rec go ve ce t =
    let g = go ve ce in
    match t with
    | Mark (s, e) -> Mark (s, g e)
    | Var x -> Var (lookup ve x)
    | (Int _ | Bool _) as e -> e
    | Fn (x, ty, b) ->
        let x' = p.var ~avoid:(avoid_vars ve x (fst (fv b))) x in
        Fn (x', rename_ty ce ty, go (SM.add x x' ve) ce b)
    | Let (x, e1, e2) ->
        let x' = p.var ~avoid:(avoid_vars ve x (fst (fv e2))) x in
        Let (x', g e1, go (SM.add x x' ve) ce e2)
    | LetRec (f, ty, v, b) ->
        let scope = SS.union (fst (fv v)) (fst (fv b)) in
        let f' = p.var ~avoid:(avoid_vars ve f scope) f in
        let ve' = SM.add f f' ve in
        LetRec (f', Option.map (rename_ty ce) ty, go ve' ce v, go ve' ce b)
    | App (a, b) -> App (g a, g b)
    | Op (o, a, b) -> Op (o, g a, g b)
    | ArrayGet (a, b) -> ArrayGet (g a, g b)
    | Gate1 (k, a, b) -> Gate1 (k, g a, g b)
    | If (a, b, c) -> If (g a, g b, g c)
    | Gate2 (k, a, b, c) -> Gate2 (k, g a, g b, g c)
    | Toffoli (a, b, c, d) -> Toffoli (g a, g b, g c, g d)
    | Tuple es -> Tuple (List.map g es)
    | Array es -> Array (List.map g es)
    | Proj (e, i) -> Proj (g e, i)
    | ArrayLength e -> ArrayLength (g e)
    | InstE e -> InstE (g e)
    | Run e -> Run (g e)
    | Gen (q, w, b) ->
        let scope = snd (fv b) in
        let avoid =
          SS.fold
            (fun y acc ->
              if String.equal q y then acc else SS.add (lookup ce y) acc)
            scope SS.empty
        in
        let avoid =
          if p.shadow_classifiers then avoid
          else SM.fold (fun _ q' acc -> SS.add q' acc) ce avoid
        in
        let q' = p.cls ~avoid q in
        Gen (q', w, go ve (SM.add q q' ce) b)
    | Quote (q, caps, b) -> Quote (lookup ce q, List.map (lookup ve) caps, g b)
    | Unquote (q, e) -> Unquote (lookup ce q, g e)
    | InstR (e, b) -> InstR (g e, lookup ce b)
    | Region (ss, r) ->
        let rec stmts ve = function
          | [] -> ([], go ve ce r)
          | s :: rest ->
              let x, mk =
                match s with
                | Init (x, e) -> (x, fun x' -> Init (x', go ve ce e))
                | Meas (x, e) -> (x, fun x' -> Meas (x', go ve ce e))
                | Bind (x, e) -> (x, fun x' -> Bind (x', go ve ce e))
                | Splice (x, c, rg) ->
                    (x, fun x' -> Splice (x', go ve ce c, go ve ce rg))
              in
              let scope = fst (fv_region rest r) in
              let x' = p.var ~avoid:(avoid_vars ve x scope) x in
              let rest', r' = stmts (SM.add x x' ve) rest in
              (mk x' :: rest', r')
        in
        let ss', r' = stmts ve ss in
        Region (ss', r')
  in
  go SM.empty SM.empty t

(** Every binder gets a new name used nowhere else. *)
let fresh_policy () : policy =
  let n = ref 0 in
  let next prefix _ =
    incr n;
    Printf.sprintf "%s%d" prefix !n
  in
  {
    var = (fun ~avoid:_ x -> next "rv" x);
    cls = (fun ~avoid:_ q -> next "rk" q);
    shadow_classifiers = false;
  }

(** Every binder takes the first name of a small pool that does not capture a
    free name of its scope, so binders collapse onto as few names as
    alpha-equivalence allows. Term variables may shadow each other freely.
    Classifiers may not shadow an enclosing [gen]'s classifier when
    [shadow_classifiers] is false: the checker refuses a [gen] whose name is
    already bound, even where the program is alpha-equivalent to an accepted
    one. *)
let collapse_policy ~shadow_classifiers : policy =
  let pick prefix ~avoid =
    let rec go i =
      let name = if i = 0 then prefix else prefix ^ Int.to_string i in
      if SS.mem name avoid then go (i + 1) else name
    in
    go 0
  in
  {
    var = (fun ~avoid _ -> pick "v" ~avoid);
    cls = (fun ~avoid _ -> pick "k" ~avoid);
    shadow_classifiers;
  }
