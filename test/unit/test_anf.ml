(** Tests for lib/syntax/anf.ml — the A-normal-form pass. *)

open! Base
module Core = Ohml.Syntax.Core
module Anf = Ohml.Syntax.Anf
module Rename = Ohml.Syntax.Rename
module Ty = Ohml.Ty

let var n = Core.Var { name = n; ty = None }
let int n = Core.Int n
let add l r = Core.BinOp { op = Core.Add; left = l; right = r; ty = None }
let app f a = Core.App { func = f; arg = a; ty = None }

let let_ n value body =
  Core.Let { pat = Core.PatVar n; var_ty = None; value; body; ty = None }

let merge a b = Core.ArrayMerge { arr1 = a; arr2 = b; ty = None }
let get arr idx = Core.ArrayGet { arr; idx; ty = None }
let bool_ b = Core.Bool b

(* region constructors *)
let let_init ?(capturing = Some []) var init_state body =
  Core.LetInit
    {
      trans_var = "q_init";
      var;
      var_ty = None;
      init_state;
      capturing;
      body;
      ty = None;
    }

let let_meas ?(capturing = Some []) var quantum_val body =
  Core.LetMeas
    {
      trans_var = "q_meas";
      var;
      var_ty = None;
      quantum_val;
      capturing;
      body;
      ty = None;
    }

let gate1 g target state = Core.Gate1 { gate = g; target; state; ty = None }
let arr_lit elems = Core.ArrayLit { elements = elems; ty = None }

(* atoms are returned unchanged *)
let test_atoms_unchanged () =
  let t = var "x" in
  Alcotest.(check bool)
    "var unchanged" true
    (Core.alpha_equal (Anf.normalize t) t);
  Alcotest.(check bool)
    "int unchanged" true
    (Core.alpha_equal (Anf.normalize (int 3)) (int 3))

(* a non-atomic operand of a strict primitive is hoisted, arr1 before arr2 *)
let test_merge_left_to_right () =
  (* merge (1+2) (3+4)  ==>  let a0 = 1+2 in let a1 = 3+4 in merge a0 a1 *)
  let input = merge (add (int 1) (int 2)) (add (int 3) (int 4)) in
  let expected =
    let_ "a_0"
      (add (int 1) (int 2))
      (let_ "a_1" (add (int 3) (int 4)) (merge (var "a_0") (var "a_1")))
  in
  Alcotest.(check bool)
    "arr1 hoisted before arr2" true
    (Core.alpha_equal (Anf.normalize input) expected)

(* ArrayGet hoists idx before arr (eval order) *)
let test_arrayget_idx_before_arr () =
  (* get (arr-expr) (idx-expr): idx evaluated first => bound first *)
  let input = get (add (var "a") (int 0)) (add (var "b") (int 1)) in
  let expected =
    let_ "a_0"
      (add (var "b") (int 1)) (* idx first *)
      (let_ "a_1" (add (var "a") (int 0)) (get (var "a_1") (var "a_0")))
  in
  Alcotest.(check bool)
    "idx hoisted before arr" true
    (Core.alpha_equal (Anf.normalize input) expected)

(* let-of-let in value position flattens *)
let test_let_of_let_flattens () =
  let input = let_ "x" (let_ "y" (int 1) (add (var "y") (int 2))) (var "x") in
  (* ==> let y = 1 in let x = y + 2 in x  (no nested let in value position) *)
  let expected =
    let_ "y" (int 1) (let_ "x" (add (var "y") (int 2)) (var "x"))
  in
  Alcotest.(check bool)
    "let-of-let flattened" true
    (Core.alpha_equal (Anf.normalize input) expected)

(* normalize is idempotent *)
let test_idempotent () =
  let input = app (app (var "f") (add (int 1) (int 2))) (var "y") in
  let once = Anf.normalize input in
  let twice = Anf.normalize once in
  Alcotest.(check bool)
    "normalize idempotent" true
    (Core.alpha_equal once twice)

(* normalize preserves the Barendregt invariant *)
let test_preserves_barendregt () =
  let input = merge (add (int 1) (int 2)) (app (var "f") (int 3)) in
  match Rename.check_barendregt (Anf.normalize input) with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "ANF output not binder-unique: %s" msg

(* a Quote body is left un-normalised (opaque barrier) *)
let test_quote_body_opaque () =
  let quoted = merge (add (int 1) (int 2)) (add (int 3) (int 4)) in
  let t =
    Core.Quote
      { trans_var = "c1"; capturing = Some []; body = quoted; ty = None }
  in
  (* normalize must not descend into the quote body *)
  Alcotest.(check bool)
    "quote body untouched" true
    (Core.alpha_equal (Anf.normalize t) t)

(* check_anf accepts the pass's own output and rejects a raw non-atomic operand *)
let test_check_anf () =
  let normalized = Anf.normalize (merge (add (int 1) (int 2)) (var "y")) in
  (match Anf.check_anf normalized with
  | Ok () -> ()
  | Error m -> Alcotest.failf "check_anf rejected ANF output: %s" m);
  let raw = merge (add (int 1) (int 2)) (var "y") in
  match Anf.check_anf raw with
  | Error _ -> () (* a non-atomic ArrayMerge.arr1 is correctly rejected *)
  | Ok () -> Alcotest.fail "check_anf accepted a non-atomic operand"

(* Stage 2 — region ANF.

   (a) A non-atomic, NON-index classical operand inside a region body (here the
   post-measurement classical continuation) is normalised once ANF descends the
   [LetInit] barrier. *)
let test_region_post_meas_continuation_normalised () =
  (* let-init q = [t;f] in
       let q1 = H 0 q in
       let-meas m = q1 in
       merge (1+2) m            <- post-meas continuation, not yet ANF *)
  let region =
    let_init "q"
      (arr_lit [ bool_ true; bool_ false ])
      (let_ "q1"
         (gate1 Core.GateH (int 0) (var "q"))
         (let_meas "m" (var "q1") (merge (add (int 1) (int 2)) (var "m"))))
  in
  let normalized = Anf.normalize region in
  (* the merge's arr1 (1+2) must now be hoisted into a let *)
  let expected =
    let_init "q"
      (arr_lit [ bool_ true; bool_ false ])
      (let_ "q1"
         (gate1 Core.GateH (int 0) (var "q"))
         (let_meas "m" (var "q1")
            (let_ "a_0" (add (int 1) (int 2)) (merge (var "a_0") (var "m")))))
  in
  Alcotest.(check bool)
    "post-meas continuation normalised" true
    (Core.alpha_equal normalized expected);
  match Anf.check_anf normalized with
  | Ok () -> ()
  | Error m -> Alcotest.failf "check_anf rejected region ANF output: %s" m

let normalize_tests =
  [
    Alcotest.test_case "atoms unchanged" `Quick test_atoms_unchanged;
    Alcotest.test_case "merge left-to-right" `Quick test_merge_left_to_right;
    Alcotest.test_case "arrayget idx before arr" `Quick
      test_arrayget_idx_before_arr;
    Alcotest.test_case "let-of-let flattens" `Quick test_let_of_let_flattens;
    Alcotest.test_case "idempotent" `Quick test_idempotent;
    Alcotest.test_case "preserves barendregt" `Quick test_preserves_barendregt;
    Alcotest.test_case "quote body opaque" `Quick test_quote_body_opaque;
    Alcotest.test_case "check_anf accepts/rejects" `Quick test_check_anf;
    Alcotest.test_case "region post-meas continuation normalised" `Quick
      test_region_post_meas_continuation_normalised;
  ]

let test_copyprop_alias () =
  let fresh = Ohml.Syntax.Anf.make_fresh (Set.empty (module String)) in
  let module C = Ohml.Syntax.Core in
  (* let q2 = q in q2  ==>  q *)
  let body =
    C.Let
      {
        pat = C.PatVar "q2";
        var_ty = None;
        value = C.Var { name = "q"; ty = None };
        body = C.Var { name = "q2"; ty = None };
        ty = None;
      }
  in
  let out =
    Ohml.Syntax.Anf.region_renormalize_fix ~fresh ~qstate_var:"q" body
  in
  Alcotest.(check bool)
    "alias copy-propagated to q" true
    (Ohml.Syntax.Core.alpha_equal out (C.Var { name = "q"; ty = None }))

let copyprop_tests =
  [
    Alcotest.test_case "qstate alias copy-propagated" `Quick test_copyprop_alias;
  ]

let test_flatten_let_of_let () =
  let fresh = Ohml.Syntax.Anf.make_fresh (Set.empty (module String)) in
  let module C = Ohml.Syntax.Core in
  (* let q2 = (let r = q in r) in q2  ==>  no Let value is itself a Let *)
  let inner =
    C.Let
      {
        pat = C.PatVar "r";
        var_ty = None;
        value = C.Var { name = "q"; ty = None };
        body = C.Var { name = "r"; ty = None };
        ty = None;
      }
  in
  let body =
    C.Let
      {
        pat = C.PatVar "q2";
        var_ty = None;
        value = inner;
        body = C.Var { name = "q2"; ty = None };
        ty = None;
      }
  in
  let out =
    Ohml.Syntax.Anf.region_renormalize_fix ~fresh ~qstate_var:"q" body
  in
  (* assert: no sub-Let in [out] has a value that is itself a Core.Let *)
  let rec no_let_of_let (t : C.term) : bool =
    match t with
    | C.Let { value = C.Let _; _ } -> false
    | C.Let { value; body; _ } -> no_let_of_let value && no_let_of_let body
    | _ -> true
  in
  Alcotest.(check bool) "no let-of-let remains" true (no_let_of_let out)

let flatten_tests =
  [
    Alcotest.test_case "region let-of-let flattened" `Quick
      test_flatten_let_of_let;
  ]

let test_c1_reduces_direct_lambda () =
  let fresh = Ohml.Syntax.Anf.make_fresh (Set.empty (module String)) in
  let module C = Ohml.Syntax.Core in
  (* let q2 = (fn (p:Qubits) -> X 0 p) q in q2 : the value must no longer be an
     Abs-head App after normalisation (the gate is exposed). *)
  let lam =
    C.Abs
      {
        param = C.PatVar "p";
        param_ty = Ty.TQubits;
        body =
          C.Gate1
            {
              gate = C.GateX;
              target = C.Int 0;
              state = C.Var { name = "p"; ty = None };
              ty = None;
            };
        ty = None;
      }
  in
  let value =
    C.App { func = lam; arg = C.Var { name = "q"; ty = None }; ty = None }
  in
  let body =
    C.Let
      {
        pat = C.PatVar "q2";
        var_ty = None;
        value;
        body = C.Var { name = "q2"; ty = None };
        ty = None;
      }
  in
  let out =
    Ohml.Syntax.Anf.region_renormalize_fix ~fresh ~qstate_var:"q" body
  in
  let rec has_abs_head_app (t : C.term) : bool =
    let rec head = function
      | C.App { func; _ } -> head func
      | C.Ascribe { expr; _ } | C.TransInst { expr; _ } -> head expr
      | x -> x
    in
    match t with
    | C.Let { value = C.App _ as v; body; _ } -> (
        match head v with C.Abs _ -> true | _ -> has_abs_head_app body)
    | C.Let { value; body; _ } ->
        has_abs_head_app value || has_abs_head_app body
    | _ -> false
  in
  Alcotest.(check bool) "no Abs-head App remains" false (has_abs_head_app out)

let c1_tests =
  [
    Alcotest.test_case "C1 reduces direct-Abs-head beta" `Quick
      test_c1_reduces_direct_lambda;
  ]

let test_check_region_anf_rejects_non_fixpoint () =
  let module C = Ohml.Syntax.Core in
  (* LetInit body = (let q2 = q in q2) — region_renormalize reduces it to q,
     so it is NOT a fixpoint and must be rejected. *)
  let body =
    C.Let
      {
        pat = C.PatVar "q2";
        var_ty = None;
        value = C.Var { name = "q"; ty = None };
        body = C.Var { name = "q2"; ty = None };
        ty = None;
      }
  in
  let term =
    C.LetInit
      {
        trans_var = "qx";
        var = "q";
        var_ty = None;
        init_state = C.ArrayLit { elements = [ C.Bool false ]; ty = None };
        capturing = Some [];
        body;
        ty = None;
      }
  in
  match Ohml.Syntax.Anf.check_region_anf term with
  | Error _ -> ()
  | Ok () ->
      Alcotest.fail
        "expected check_region_anf to reject the alias (non-fixpoint)"

let test_check_region_anf_accepts_normalized () =
  let _u, anf, _c =
    Ohml.Typing.Elab.elaborate_stages Ohml.Typing.Context.empty_env
      (Ohml.Syntax.Desugar.desugar
         (Test_lib.Helpers.parse
            "run { init q = [false]; q1 = X 0 q; meas m = q1; m }"))
  in
  match Ohml.Syntax.Anf.check_region_anf anf with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "expected Ok, got Error %s" msg

let check_region_anf_tests =
  [
    Alcotest.test_case "check_region_anf rejects non-fixpoint" `Quick
      test_check_region_anf_rejects_non_fixpoint;
    Alcotest.test_case "check_region_anf accepts normalized" `Quick
      test_check_region_anf_accepts_normalized;
  ]

let test_register_rethreading_alias () =
  let fresh = Ohml.Syntax.Anf.make_fresh (Set.empty (module String)) in
  let module C = Ohml.Syntax.Core in
  (* let q1 = X 0 q in let q2 = q1 in q2 — q2=q1 aliases the GATE RESULT q1;
     norm_region must re-thread the register to q1 so (A) copy-props the alias. *)
  let g =
    C.Gate1
      {
        gate = C.GateX;
        target = C.Int 0;
        state = C.Var { name = "q"; ty = None };
        ty = None;
      }
  in
  let inner_q2 =
    C.Let
      {
        pat = C.PatVar "q2";
        var_ty = None;
        value = C.Var { name = "q1"; ty = None };
        body = C.Var { name = "q2"; ty = None };
        ty = None;
      }
  in
  let term =
    C.Let
      {
        pat = C.PatVar "q1";
        var_ty = None;
        value = g;
        body = inner_q2;
        ty = None;
      }
  in
  let out =
    Ohml.Syntax.Anf.region_renormalize_fix ~fresh ~qstate_var:"q" term
  in
  let rec has_alias_of (name : string) (t : C.term) : bool =
    match t with
    | C.Let { value = C.Var { name = n; _ }; _ } when String.equal n name ->
        true
    | C.Let { value; body; _ } ->
        has_alias_of name value || has_alias_of name body
    | _ -> false
  in
  Alcotest.(check bool)
    "no alias of q1 remains (re-threaded + copy-propagated)" false
    (has_alias_of "q1" out)

let register_rethreading_tests =
  [
    Alcotest.test_case "register re-threading copy-props gate-result alias"
      `Quick test_register_rethreading_alias;
  ]

let test_region_normalize_reaches_quote_region () =
  let module C = Ohml.Syntax.Core in
  let prog =
    {|run { init q = [false]; q1 = X 0 q; q2 = q1; meas m = q2; if array_get 0 m then 1 else 0 }|}
  in
  let ast =
    Ohml.Syntax.Desugar.desugar
      (Ohml.Parser.prog Ohml.Lexer.token (Lexing.from_string prog))
  in
  let _u, anf, _c =
    Ohml.Typing.Elab.elaborate_stages Ohml.Typing.Context.empty_env ast
  in
  (* walk the WHOLE term (through quotes) and count Let bindings whose value is a bare Var
     — the only such binding is the [let q2 = q1] alias, which region_normalize must copy-propagate. *)
  let count = ref 0 in
  let rec w (t : C.term) =
    (match t with C.Let { value = C.Var _; _ } -> Int.incr count | _ -> ());
    match t with
    | C.Var _ | C.Int _ | C.Bool _ -> ()
    | C.Abs { body; _ } -> w body
    | C.App { func; arg; _ } ->
        w func;
        w arg
    | C.Let { value; body; _ } | C.LetRec { value; body; _ } ->
        w value;
        w body
    | C.BinOp { left; right; _ } ->
        w left;
        w right
    | C.UnOp { arg; _ } -> w arg
    | C.If { cond; then_branch; else_branch; _ } ->
        w cond;
        w then_branch;
        w else_branch
    | C.Tuple { elements; _ } | C.ArrayLit { elements; _ } ->
        List.iter elements ~f:w
    | C.TupleProj { tuple; _ } -> w tuple
    | C.ArrayNew { size; init; _ } ->
        w size;
        w init
    | C.ArrayGet { arr; idx; _ } | C.ArraySplit { arr; idx; _ } ->
        w arr;
        w idx
    | C.ArraySet { arr; idx; value; _ } ->
        w arr;
        w idx;
        w value
    | C.ArrayLength { arr; _ } -> w arr
    | C.ArrayMerge { arr1; arr2; _ } ->
        w arr1;
        w arr2
    | C.LetInit { init_state; body; _ } ->
        w init_state;
        w body
    | C.LetMeas { quantum_val; body; _ } ->
        w quantum_val;
        w body
    | C.Quote { body; _ } -> w body
    | C.Unquote { code; _ } -> w code
    | C.Gate1 { target; state; _ } ->
        w target;
        w state
    | C.Gate2 { control; target; state; _ } ->
        w control;
        w target;
        w state
    | C.Gate3 { control1; control2; target; state; _ } ->
        w control1;
        w control2;
        w target;
        w state
    | C.Ascribe { expr; _ } | C.TransInst { expr; _ } -> w expr
    | C.TransGen { body; _ } -> w body
    | C.Dispatch { code; _ } -> w code
  in
  w anf;
  Alcotest.(check int)
    "no qstate alias survives in the quote-wrapped region" 0 !count

let region_normalize_quote_tests =
  [
    Alcotest.test_case "region_normalize reaches quote-wrapped region" `Quick
      test_region_normalize_reaches_quote_region;
  ]

(* Property: the elaboration pipeline's ANF output always satisfies check_anf.
   Runs whole-pipeline over representative surface programs (arithmetic,
   higher-order function + let, let-rec recursion, tuples, arrays, and a
   region/run quantum program). *)
let anf_property_programs =
  [
    "1 + 2";
    "let f = fn (x : Int) -> x + 1 in f (2 * 3)";
    "let rec fact = fn (n : Int) -> if n <= 1 then 1 else n * fact (n - 1) in \
     fact 5";
    "(fn (p : Int * Bool) -> p.0) (1, true)";
    "let a = [ 1; 2; 3 ] in array_get (array_length a - 1) a";
    "run { init q = [false]; q1 = X 0 q; meas m = q1; m }";
  ]

let test_normalize_output_passes_check_anf () =
  List.iter anf_property_programs ~f:(fun src ->
      let elaborated, _, _ = Test_lib.Helpers.parse_and_elaborate src in
      match Ohml.Syntax.Anf.check_anf elaborated with
      | Ok () -> ()
      | Error m ->
          Alcotest.failf "check_anf rejected pipeline output for %S: %s" src m)

let property_tests =
  [
    Alcotest.test_case "normalize output always passes check_anf" `Quick
      test_normalize_output_passes_check_anf;
  ]

(* Regressions for C1/C1' β substituting a non-variable value into a
   [capturing] list, and for [hoist_app_args] minting a binder that already
   occurs in the term. Each checks the elaborated term's naming invariant and
   the known answer on both engines, since the VM (unlike eval) resolves
   captured names and so is where a stale capture surfaces. *)

let check_int_on_both_engines ~expected elaborated =
  (match Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated with
  | Ohml.Semantics.Eval.VInt n -> Alcotest.(check int) "eval answer" expected n
  | _ -> Alcotest.fail "eval: expected an Int");
  match Ohml.Vm.Machine.run elaborated with
  | Ohml.Vm.Value.VInt n -> Alcotest.(check int) "vm answer" expected n
  | _ -> Alcotest.fail "vm: expected an Int"

let capturing_subst_src =
  {|run {
  init q = [false];
  f = fn (n : Int) -> gen cc@Classical { quote cc capturing (n) { n + 1 } };
  k = f 5;
  meas m = q;
  r = run k; r
}|}

let test_beta_value_into_capturing_leaves_no_free_name () =
  let elaborated, _, _ =
    Test_lib.Helpers.parse_and_elaborate capturing_subst_src
  in
  Alcotest.(check (list string))
    "elaborated term is closed" []
    (Set.to_list (Core.free_term_vars elaborated));
  check_int_on_both_engines ~expected:6 elaborated;
  Alcotest.(check bool)
    "vm agrees with eval" true
    (Test_lib.Helpers.vm_agrees capturing_subst_src)

(* A counter-minted hoist binder was [qarg_k] with [k] taken from the shared
   [Fresh] state, so reset it and sweep the user binder over a range that
   covers whatever [k] the pipeline reaches. *)
let hoist_collision_src k =
  Printf.sprintf
    {|let qarg_%d = 100 in
let c1 = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 0 q } } in
let c2 = gen qc@Quantum { quote qc { fn (q : Qubits) -> CNOT 0 1 q } } in
run {
  init q = [false; false];
  q2 = (c2 @[]) ((c1 @[]) q);
  meas m = q2;
  r = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 10 else 0) + qarg_%d; r
}|}
    k k

let test_hoisted_arg_binder_avoids_user_names () =
  for k = 0 to 31 do
    let src = hoist_collision_src k in
    Ohml.Fresh.reset ();
    let elaborated, _, _ = Test_lib.Helpers.parse_and_elaborate src in
    (match Rename.check_barendregt elaborated with
    | Ok () -> ()
    | Error m ->
        Alcotest.failf "qarg_%d: elaborated term not binder-unique: %s" k m);
    check_int_on_both_engines ~expected:111 elaborated;
    Ohml.Fresh.reset ();
    Alcotest.(check bool)
      (Printf.sprintf "qarg_%d: vm agrees with eval" k)
      true
      (Test_lib.Helpers.vm_agrees src)
  done

let naming_regression_tests =
  [
    Alcotest.test_case "C1 beta of a value into capturing leaves no free name"
      `Quick test_beta_value_into_capturing_leaves_no_free_name;
    Alcotest.test_case "hoisted applied-splice binder avoids user names" `Quick
      test_hoisted_arg_binder_avoids_user_names;
  ]

let suites : unit Alcotest.test list =
  [
    ("Anf: normalize", normalize_tests);
    ("Anf: copyprop", copyprop_tests);
    ("Anf: flatten", flatten_tests);
    ("Anf: C1 beta", c1_tests);
    ("Anf: check_region_anf", check_region_anf_tests);
    ("Anf: register re-threading", register_rethreading_tests);
    ("Anf: region_normalize quote", region_normalize_quote_tests);
    ("Anf: pipeline property", property_tests);
    ("Anf: naming regressions", naming_regression_tests);
  ]
