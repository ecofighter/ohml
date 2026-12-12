(** Shared test utilities - DRY principle for test code *)

open! Base

(** {1 Parsing and Elaboration} *)

(** Parse a string into an AST *)
let parse str =
  let lexbuf = Lexing.from_string str in
  Ohml.Parser.prog Ohml.Lexer.token lexbuf

(** Parse a string, returning Result type *)
let parse_ok str =
  try Ok (parse str) with Ohml.Parser.Error -> Error "Parse error"

(** Parse and elaborate a string, returning (term, type, constraints) *)
let parse_and_elaborate str =
  let ast = parse str in
  Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env
    (Ohml.Syntax.Desugar.desugar ast)

(** Evaluate a string expression using big-step evaluator, returning term *)
let eval_string str =
  let elaborated, _, _ = parse_and_elaborate str in
  let result =
    Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated
  in
  Ohml.Semantics.Eval.value_to_term result

(** {1 Evaluation} *)

(** Evaluate with big-step evaluator *)
let eval_bigstep str =
  let elaborated, _, _ = parse_and_elaborate str in
  Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated

(** Evaluate elaborated term with big-step evaluator *)
let eval_bigstep_term term =
  Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env term

(** {1 Core-Term Entry Points}

    These elaborate/evaluate an unelaborated Core term directly, bypassing the
    parser. *)

(** Elaborate an unelaborated Core term in the empty environment. Returns
    (elaborated_term, ty, constraints). *)
let elaborate_term term =
  Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env term

(** Big-step evaluate an unelaborated Core term. *)
let eval_core_bigstep term =
  let elaborated, _, _ = elaborate_term term in
  Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated

(** Check that elaborating a Core term raises Type_error. *)
let should_type_error_term term =
  try
    let _ = elaborate_term term in
    false
  with Ohml.Typing.Error.Type_error _ -> true

(** {1 Value Conversion} *)

(** Convert an eval value to a Core term for display/comparison *)
let direct_value_to_term (v : Ohml.Semantics.Eval.value) : Ohml.Syntax.Core.term
    =
  Ohml.Semantics.Eval.value_to_term v

(** {1 Value Comparison} *)

(** Compare values semantically: data structurally, any two functions as equal,
    code values up to renaming of bound names. *)
let rec values_equal (v1 : Ohml.Semantics.Eval.value)
    (v2 : Ohml.Semantics.Eval.value) : bool =
  match (v1, v2) with
  | VInt n1, VInt n2 -> n1 = n2
  | VBool b1, VBool b2 -> Bool.equal b1 b2
  | VFun _, VFun _ ->
      (* Functions are compared by applying them in test programs. *)
      true
  | VArray a1, VArray a2 ->
      Array.length a1 = Array.length a2
      && Array.for_alli a1 ~f:(fun i elem1 ->
          values_equal elem1 (Array.get a2 i))
  | VTuple vs1, VTuple vs2 ->
      List.length vs1 = List.length vs2
      && List.for_all2_exn vs1 vs2 ~f:values_equal
  | VCode _, VCode _ -> Ohml.Semantics.Eval.alpha_equal_value v1 v2
  | _, _ -> false

(** {1 Error Testing} *)

(** Check that expression raises Type_error *)
let should_type_error str =
  try
    let _ = parse_and_elaborate str in
    false
  with Ohml.Typing.Error.Type_error _ -> true

(** Check that expression raises Runtime_error during big-step evaluation *)
let should_runtime_error str =
  try
    let _ = eval_bigstep str in
    false
  with Ohml.Errors.Runtime_error _ -> true

(** {1 Lexer Helpers} *)

(** Tokenize a string into a list of tokens *)
let tokenize str =
  let lexbuf = Lexing.from_string str in
  let rec collect acc =
    let tok = Ohml.Lexer.token lexbuf in
    match tok with
    | Ohml.Parser.EOF -> List.rev (tok :: acc)
    | _ -> collect (tok :: acc)
  in
  collect []

(** Tokenize expecting single token before EOF *)
let tokenize_single str =
  match tokenize str with
  | [ tok; Ohml.Parser.EOF ] -> tok
  | _ -> failwith "expected single token"

(** {1 Table-Driven Test Utilities} *)

(** Run a list of test cases with a given test function *)
let test_cases _name test_fn cases =
  List.map
    ~f:(fun (label, input, expected) ->
      Alcotest.test_case label `Quick (fun () -> test_fn input expected))
    cases

(** Run a list of test cases that just check predicates *)
let test_predicates _name cases =
  List.map
    ~f:(fun (label, test_fn) -> Alcotest.test_case label `Quick test_fn)
    cases

(** {1 Statistical Test Utilities} *)

(** Run an evaluation n times and collect results as terms *)
let run_n_times ~n eval_fn str =
  Array.init n ~f:(fun _ ->
      let term = eval_fn str in
      term)

(** Count occurrences of each result in a term array, converting to strings *)
let count_results results =
  let tbl = Hashtbl.create (module String) in
  Array.iter results ~f:(fun term ->
      let key = Ohml.Syntax.Core.string_of_term term in
      Hashtbl.update tbl key ~f:(function None -> 1 | Some n -> n + 1));
  tbl

(** Chi-square test for uniform distribution. Returns true if distribution
    matches expected frequencies within tolerance. *)
let chi_square_uniform ~observed ~expected ~tolerance =
  let n = Array.length observed in
  let chi_sq =
    Array.fold observed ~init:0.0 ~f:(fun acc o ->
        let diff = Float.of_int o -. expected in
        acc +. (diff *. diff /. expected))
  in
  (* Rough check: chi-square should be less than n*tolerance for uniform dist *)
  Float.(chi_sq < of_int n *. tolerance)

(** Run evaluation n times and check if result distribution matches expected *)
let check_distribution ~n ~tolerance eval_fn str expected_outcomes =
  let results = run_n_times ~n eval_fn str in
  let counts = count_results results in
  (* Check each expected outcome appears with roughly the expected frequency *)
  List.for_all expected_outcomes ~f:(fun (outcome_str, expected_freq) ->
      let actual_count =
        Option.value (Hashtbl.find counts outcome_str) ~default:0
      in
      let actual_freq = Float.of_int actual_count /. Float.of_int n in
      let diff = Float.abs (actual_freq -. expected_freq) in
      Float.(diff < tolerance))

(** Check that all n evaluations produce the same deterministic result *)
let all_results_equal ~n eval_fn str =
  let results = run_n_times ~n eval_fn str in
  if Array.length results = 0 then true
  else
    let first = Ohml.Syntax.Core.string_of_term (Array.get results 0) in
    Array.for_all results ~f:(fun r ->
        String.equal (Ohml.Syntax.Core.string_of_term r) first)

(** {1 Alcotest Testables} *)

(** Testable for Syntax.Core.term - compares by string representation *)
let term_testable : Ohml.Syntax.Core.term Alcotest.testable =
  Alcotest.testable
    (fun fmt t ->
      Stdlib.Format.fprintf fmt "%s" (Ohml.Syntax.Core.string_of_term t))
    (fun t1 t2 ->
      String.equal
        (Ohml.Syntax.Core.string_of_term t1)
        (Ohml.Syntax.Core.string_of_term t2))

(** Testable for Ty.t - compares by string representation *)
let ty_testable : Ohml.Ty.t Alcotest.testable =
  Alcotest.testable
    (fun fmt t -> Stdlib.Format.fprintf fmt "%s" (Ohml.Ty.string_of t))
    Ohml.Ty.equal

(** {1 VM Agreement Harness} *)

(** Structural agreement between an [Eval.value] (oracle) and a [Vm.Value.t]
    (engine), by {!Engines.values_agree}: scalars/arrays/tuples are compared
    deeply, functions agree when both sides are functions (their behaviour is
    exercised by applying them in test programs), code values as described
    there. *)
let values_agree (ev : Ohml.Semantics.Eval.value) (vv : Ohml.Vm.Value.t) : bool
    =
  Engines.values_agree ~classifiers:Code_alpha.Ignored (Engines.of_eval ev)
    (Engines.of_vm vv)

(** Parse + elaborate [src], run both engines, and report whether their results
    agree. Raises on parse/type errors (test should pass only well-typed src).
*)
let vm_agrees_term (term : Ohml.Syntax.Core.term) : bool =
  let elaborated, _, _ = elaborate_term term in
  let ev = Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated in
  let vv = Ohml.Vm.Machine.run elaborated in
  values_agree ev vv

let vm_agrees (src : string) : bool =
  let elaborated, _, _ = parse_and_elaborate src in
  let ev = Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated in
  let vv = Ohml.Vm.Machine.run elaborated in
  values_agree ev vv

(** {1 Phase 2: shared-measurement-oracle quantum agreement} *)

(* Content-keyed deterministic digest of a residual body + init register.
   PURE function of (init bits, gate kinds, concrete indices) — excludes the
   cosmetic id/input/output and per-stmt label. Both engines, given the SAME
   residual, get the SAME measured bits; a divergence in the residual changes
   the bits, amplifying through feed-forward. *)
let digest_residual (body : Ohml.Jit.Quantum_resolved.stmt list)
    ~(init : bool array) : int =
  (* NB OCaml precedence: land/lxor sit at the [*] level, left-assoc, so this
     is [((acc * 1000003) lxor n) land mask] (NOT C precedence). ocamlformat
     strips the redundant parens; verified equal to the parenthesized form. *)
  let mix acc n = acc * 1000003 lxor n land 0x3FFFFFFFFFFFFFFF in
  let acc =
    Array.fold init ~init:17 ~f:(fun a b -> mix a (if b then 1 else 0))
  in
  List.fold body ~init:acc ~f:(fun a stmt ->
      match stmt with
      | Ohml.Jit.Quantum_resolved.Gate1 (g, t, _) ->
          mix (mix (mix a 1) (Stdlib.Hashtbl.hash g)) t
      | Ohml.Jit.Quantum_resolved.Gate2 (g, c, t, _) ->
          mix (mix (mix (mix a 2) (Stdlib.Hashtbl.hash g)) c) t
      | Ohml.Jit.Quantum_resolved.Gate3 (g, c1, c2, t, _) ->
          mix (mix (mix (mix (mix a 3) (Stdlib.Hashtbl.hash g)) c1) c2) t)

let make_recording_backend
    (recorder : (Ohml.Jit.Quantum_resolved.stmt list * bool array) list ref) :
    Ohml.Jit.Backend.t =
  Ohml.Jit.Backend.Custom
    (fun resolved ~init ->
      recorder :=
        !recorder @ [ (resolved.Ohml.Jit.Quantum_resolved.body, init) ];
      let d = digest_residual resolved.Ohml.Jit.Quantum_resolved.body ~init in
      Array.init (Array.length init) ~f:(fun i -> (d lsr i) land 1 = 1))

let stmt_equal_no_label (s1 : Ohml.Jit.Quantum_resolved.stmt)
    (s2 : Ohml.Jit.Quantum_resolved.stmt) : bool =
  match (s1, s2) with
  | Gate1 (g1, t1, _), Gate1 (g2, t2, _) ->
      Ohml.Jit.Qir.equal_gate1 g1 g2 && t1 = t2
  | Gate2 (g1, c1, t1, _), Gate2 (g2, c2, t2, _) ->
      Ohml.Jit.Qir.equal_gate2 g1 g2 && c1 = c2 && t1 = t2
  | Gate3 (g1, a1, b1, t1, _), Gate3 (g2, a2, b2, t2, _) ->
      Ohml.Jit.Qir.equal_gate3 g1 g2 && a1 = a2 && b1 = b2 && t1 = t2
  | _, _ -> false

(* O1: same number of let-meas events (FAIL on count mismatch), and at each,
   equal residual body (order/count exact) AND equal init register. *)
let residuals_agree
    (a : (Ohml.Jit.Quantum_resolved.stmt list * bool array) list)
    (b : (Ohml.Jit.Quantum_resolved.stmt list * bool array) list) : bool =
  List.length a = List.length b
  && List.for_all2_exn a b ~f:(fun (body_a, init_a) (body_b, init_b) ->
      Array.equal Bool.equal init_a init_b
      && List.length body_a = List.length body_b
      && List.for_all2_exn body_a body_b ~f:stmt_equal_no_label)

let vm_agrees_quantum (src : string) : bool =
  let elaborated, _, _ = parse_and_elaborate src in
  let rec_e = ref [] and rec_v = ref [] in
  let ev =
    Ohml.Semantics.Eval.eval
      ~backend:(make_recording_backend rec_e)
      Ohml.Semantics.Eval.empty_env elaborated
  in
  let vv =
    Ohml.Vm.Machine.run ~backend:(make_recording_backend rec_v) elaborated
  in
  residuals_agree !rec_e !rec_v && values_agree ev vv

(** Value-only agreement (no residual) for non-region poly/code-valued programs.
    [vm_value_agrees src] runs both engines and checks [values_agree]; returns
    [false] when the values diverge (e.g., eval returns a trans-poly value but
    the VM over-peels to a scalar). *)
let vm_value_agrees (src : string) : bool =
  let elaborated, _, _ = parse_and_elaborate src in
  let ev = Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated in
  let vv = Ohml.Vm.Machine.run elaborated in
  values_agree ev vv
