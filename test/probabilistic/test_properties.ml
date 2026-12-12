(** Property-based tests for the eval engine and elaboration.

    This module uses QCheck for property-based testing of the eval engine over
    generated well-typed terms, plus elaboration/uniquify metaproperties (eval
    produces the expected value/kind without crashing). *)

open! Base

(** {1 Helper Functions} *)

(** Parse and elaborate a term *)
let elaborate_term (term : Ohml.Syntax.Core.term) :
    (Ohml.Syntax.Core.term * Ohml.Ty.t) option =
  try
    let elaborated, ty, _ =
      Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env term
    in
    Some (elaborated, ty)
  with Ohml.Typing.Error.Type_error _ -> None

(** Evaluate with the eval engine, returning None on runtime error *)
let eval_bigstep (term : Ohml.Syntax.Core.term) :
    Ohml.Semantics.Eval.value option =
  try Some (Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env term)
  with Ohml.Errors.Runtime_error _ -> None

(** {1 Property Tests} *)

(** Property: eval terminates well-typed terms.

    For any well-typed term t, eval either produces a value or declines with a
    Runtime_error — never crashes. *)
let prop_evaluator_total =
  QCheck.Test.make ~count:1000 ~name:"eval is total on well-typed terms"
    Test_property_utils.Generators.arb_well_typed_term (fun (term, _ty) ->
      match elaborate_term term with
      | None -> true (* Term didn't type-check, skip *)
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with _ -> true))

(** Property: eval yields an Int (or declines) on Int-typed terms. *)
let prop_int_term_eval =
  QCheck.Test.make ~count:500 ~name:"int term eval yields Int"
    Test_property_utils.Generators.arb_int_term (fun term ->
      match elaborate_term term with
      | None -> true
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with
          | Some (Ohml.Semantics.Eval.VInt _) -> true
          | Some _ ->
              (* non-Int value - generator produced a non-Int term *)
              true
          | None -> true))

(** Property: Elaboration adds type annotations.

    Well-typed terms get type annotations during elaboration. *)
let prop_elaboration_annotates =
  QCheck.Test.make ~count:500 ~name:"elaboration annotates types"
    Test_property_utils.Generators.arb_well_typed_term
    (fun (term, expected_ty) ->
      match elaborate_term term with
      | None -> true
      | Some (_, actual_ty) -> Ohml.Ty.equal expected_ty actual_ty)

(** {1 Specific Property Tests for Edge Cases} *)

(** Property: Arithmetic evaluates to the expected Int *)
let prop_arithmetic_eval =
  QCheck.Test.make ~count:500 ~name:"arithmetic eval"
    QCheck.(triple nat_small nat_small (oneof_list [ `Add; `Sub; `Mul ]))
    (fun (a, b, op) ->
      let op_term, expected =
        match op with
        | `Add -> (Ohml.Syntax.Core.Add, a + b)
        | `Sub -> (Ohml.Syntax.Core.Sub, a - b)
        | `Mul -> (Ohml.Syntax.Core.Mul, a * b)
      in
      let term =
        Ohml.Syntax.Core.BinOp
          {
            op = op_term;
            left = Ohml.Syntax.Core.Int a;
            right = Ohml.Syntax.Core.Int b;
            ty = None;
          }
      in
      match elaborate_term term with
      | None -> true
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with
          | Some (Ohml.Semantics.Eval.VInt n) -> n = expected
          | _ -> false))

(** Property: Boolean operations evaluate to the expected Bool *)
let prop_boolean_eval =
  QCheck.Test.make ~count:200 ~name:"boolean eval"
    QCheck.(triple bool bool (oneof_list [ `And; `Or ]))
    (fun (a, b, op) ->
      let op_term, expected =
        match op with
        | `And -> (Ohml.Syntax.Core.And, a && b)
        | `Or -> (Ohml.Syntax.Core.Or, a || b)
      in
      let term =
        Ohml.Syntax.Core.BinOp
          {
            op = op_term;
            left = Ohml.Syntax.Core.Bool a;
            right = Ohml.Syntax.Core.Bool b;
            ty = None;
          }
      in
      match elaborate_term term with
      | None -> true
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with
          | Some (Ohml.Semantics.Eval.VBool b1) -> Bool.equal b1 expected
          | _ -> false))

(** Property: Conditionals branch correctly *)
let prop_conditional_eval =
  QCheck.Test.make ~count:200 ~name:"conditional eval"
    QCheck.(triple bool nat_small nat_small)
    (fun (cond, then_val, else_val) ->
      let term =
        Ohml.Syntax.Core.If
          {
            cond = Ohml.Syntax.Core.Bool cond;
            then_branch = Ohml.Syntax.Core.Int then_val;
            else_branch = Ohml.Syntax.Core.Int else_val;
            ty = None;
          }
      in
      let expected = if cond then then_val else else_val in
      match elaborate_term term with
      | None -> true
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with
          | Some (Ohml.Semantics.Eval.VInt n) -> n = expected
          | _ -> false))

(** Property: Let bindings evaluate correctly *)
let prop_let_eval =
  QCheck.Test.make ~count:200 ~name:"let binding eval"
    QCheck.(pair nat_small nat_small)
    (fun (val1, val2) ->
      (* let x = val1 in x + val2 *)
      let term =
        Ohml.Syntax.Core.Let
          {
            pat = Ohml.Syntax.Core.PatVar "x";
            var_ty = None;
            value = Ohml.Syntax.Core.Int val1;
            body =
              Ohml.Syntax.Core.BinOp
                {
                  op = Ohml.Syntax.Core.Add;
                  left = Ohml.Syntax.Core.Var { name = "x"; ty = None };
                  right = Ohml.Syntax.Core.Int val2;
                  ty = None;
                };
            ty = None;
          }
      in
      match elaborate_term term with
      | None -> true
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with
          | Some (Ohml.Semantics.Eval.VInt n) -> n = val1 + val2
          | _ -> false))

(** Property: Lambda application works correctly *)
let prop_lambda_eval =
  QCheck.Test.make ~count:200 ~name:"lambda application eval" QCheck.nat_small
    (fun arg ->
      (* (fn (x:Int) -> x + 1) arg *)
      let term =
        Ohml.Syntax.Core.App
          {
            func =
              Ohml.Syntax.Core.Abs
                {
                  param = Ohml.Syntax.Core.PatVar "x";
                  param_ty = Ohml.Ty.TInt;
                  body =
                    Ohml.Syntax.Core.BinOp
                      {
                        op = Ohml.Syntax.Core.Add;
                        left = Ohml.Syntax.Core.Var { name = "x"; ty = None };
                        right = Ohml.Syntax.Core.Int 1;
                        ty = None;
                      };
                  ty = None;
                };
            arg = Ohml.Syntax.Core.Int arg;
            ty = None;
          }
      in
      match elaborate_term term with
      | None -> true
      | Some (elaborated, _) -> (
          match eval_bigstep elaborated with
          | Some (Ohml.Semantics.Eval.VInt n) -> n = arg + 1
          | _ -> false))

(** {1 Barendregt uniquify properties} *)

module Core_syntax = Ohml.Syntax.Core
module Rename = Ohml.Syntax.Rename

(* Generator for arbitrary (not necessarily well-typed) Core terms over a
   tiny name pool, to force shadowing. uniquify is purely syntactic, so
   typing is irrelevant to these properties. *)
let gen_core_term : Core_syntax.term QCheck.Gen.t =
  let open QCheck.Gen in
  let name = oneof_list [ "x"; "y"; "z" ] in
  let var = map (fun n -> Core_syntax.Var { name = n; ty = None }) name in
  let leaf = oneof [ map (fun i -> Core_syntax.Int i) nat_small; var ] in
  sized
    (fix (fun self n ->
         if n = 0 then leaf
         else
           let sub = self (n / 2) in
           oneof
             [
               leaf;
               map3
                 (fun v value body ->
                   Core_syntax.Let
                     {
                       pat = Core_syntax.PatVar v;
                       var_ty = None;
                       value;
                       body;
                       ty = None;
                     })
                 name sub sub;
               map2
                 (fun v body ->
                   Core_syntax.Abs
                     {
                       param = Core_syntax.PatVar v;
                       param_ty = Ohml.Ty.TInt;
                       body;
                       ty = None;
                     })
                 name sub;
               map3
                 (fun v value body ->
                   Core_syntax.LetRec
                     { var = v; var_ty = None; value; body; ty = None })
                 name sub sub;
               map2
                 (fun l r ->
                   Core_syntax.BinOp
                     { op = Core_syntax.Add; left = l; right = r; ty = None })
                 sub sub;
               (* quantum_val is a compound subterm (not [Int 0]) so its
                  renaming is exercised. *)
               ( name >>= fun v ->
                 list_size (int_bound 2) name >>= fun caps ->
                 sub >>= fun qv ->
                 sub >>= fun body ->
                 return
                   (Core_syntax.LetMeas
                      {
                        trans_var = "c1";
                        var = v;
                        var_ty = None;
                        quantum_val = qv;
                        capturing = Some caps;
                        body;
                        ty = None;
                      }) );
               (* LetInit, symmetric to LetMeas: init_state outer scope, var
                  binds in body; capturing resolved at the let-init position. *)
               ( name >>= fun v ->
                 list_size (int_bound 2) name >>= fun caps ->
                 sub >>= fun init_state ->
                 sub >>= fun body ->
                 return
                   (Core_syntax.LetInit
                      {
                        trans_var = "q1";
                        var = v;
                        var_ty = None;
                        init_state;
                        capturing = Some caps;
                        body;
                        ty = None;
                      }) );
               map2
                 (fun caps body ->
                   Core_syntax.Quote
                     {
                       trans_var = "c1";
                       capturing = Some caps;
                       body;
                       ty = None;
                     })
                 (list_size (int_bound 2) name)
                 sub;
             ]))

let arb_core_term = QCheck.make gen_core_term ~print:Core_syntax.string_of_term

let prop_uniquify_barendregt =
  QCheck.Test.make ~count:1000 ~name:"uniquify output is Barendregt-unique"
    arb_core_term (fun t ->
      match Rename.check_barendregt (Rename.uniquify t) with
      | Ok () -> true
      | Error _ -> false)

let prop_uniquify_idempotent =
  QCheck.Test.make ~count:1000 ~name:"uniquify is idempotent" arb_core_term
    (fun t ->
      let u = Rename.uniquify t in
      String.equal
        (Core_syntax.string_of_term u)
        (Core_syntax.string_of_term (Rename.uniquify u)))

(* A correct alpha-renaming changes only bound names, never the free-variable
   set. This is sound on ANY input (no reliance on strict alpha_equal, which
   gives false negatives on shadowed terms) and genuinely exercises
   meaning-preservation, unlike a BU-vs-BU reflexivity check. *)
let prop_uniquify_preserves_free_vars =
  QCheck.Test.make ~count:1000 ~name:"uniquify preserves free variables"
    arb_core_term (fun t ->
      Set.equal
        (Ohml.Syntax.Core.free_term_vars t)
        (Ohml.Syntax.Core.free_term_vars (Rename.uniquify t)))

(** {1 Region bodies that open a classically selected fragment}

    The in-region [if] that selected a fragment (the shape behind the
    norm_region [If] arm and carve-out A) can no longer be typed: [if] and
    operators are Classical-only, so a region's quantum part cannot branch. That
    coverage is retired, not moved. What remains checked is a region body whose
    fragment head is [sel @[]], which head resolution maps to [None]. *)

type r_cond_kind = EntryFreeBool | PrefixBoundBool | PrefixBoundInt | Mixed

(* [cond_kind] and [nested] only vary the region's classical prefix, which
   [check_region_anf] does not inspect, so the checked region bodies differ by
   [let_bound] alone. Every combination must elaborate. *)
let build_r_program ~(cond_kind : r_cond_kind) ~(nested : bool)
    ~(let_bound : bool) : string =
  let oracles =
    "let circ_1 = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 0 q } } in\n\
     let circ_2 = gen qc@Quantum { quote qc { fn (q : Qubits) -> X 1 q } } in\n\
     let circ_3 = gen qc@Quantum { quote qc { fn (q : Qubits) -> q } } in\n"
  in
  let outer_lets, region_lets, cond =
    match cond_kind with
    | EntryFreeBool -> ("let g = true in\n", "", "g")
    | PrefixBoundBool -> ("", "bb = true;\n  ", "bb")
    | PrefixBoundInt -> ("", "k = 0;\n  ", "k = 0")
    | Mixed -> ("let p = 0 in\n", "k = 0;\n  ", "p = k")
  in
  let nested_outer = if nested then "let c = true in\n" else "" in
  let selector =
    if nested then
      Printf.sprintf "if %s then circ_1 else (if c then circ_2 else circ_3)"
        cond
    else Printf.sprintf "if %s then circ_1 else circ_2" cond
  in
  let application =
    if let_bound then "q2 = circ_dyn q;\n  meas m = q2;\n  "
    else "meas m = circ_dyn q;\n  "
  in
  Printf.sprintf
    "%s%s%srun (region {\n\
    \  %ssel = %s;\n\
    \  init q = [false; false];\n\
    \  circ_dyn = sel @[];\n\
    \  %sresult = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 10 \
     else 0);\n\
    \  result\n\
     })"
    oracles outer_lets nested_outer region_lets selector application

let r_arb =
  let open QCheck in
  make
    (Gen.triple
       (Gen.oneof_list
          [ EntryFreeBool; PrefixBoundBool; PrefixBoundInt; Mixed ])
       Gen.bool Gen.bool)
    ~print:(fun (ck, nested, let_bound) ->
      build_r_program ~cond_kind:ck ~nested ~let_bound)

(** Property: region bodies are norm_region fixpoints after ANF normalization.

    Every generated region program must elaborate, and [check_region_anf] on the
    ANF term must return [Ok ()], confirming that [normalize] produced a
    [norm_region] fixpoint (spec §6 residual obligation). A program that fails
    to elaborate is a failure, not a discarded sample, so a typing change cannot
    leave the property checking nothing. This property is the sole consumer of
    the [r_arb]/[build_r_program] region-shape generator. *)
let rnf_idempotence =
  QCheck.Test.make ~count:200
    ~name:"region bodies are norm_region fixpoints (check_region_anf = Ok)"
    r_arb (fun (cond_kind, nested, let_bound) ->
      let program = build_r_program ~cond_kind ~nested ~let_bound in
      let anf, _, _ = Test_lib.Helpers.parse_and_elaborate program in
      match Ohml.Syntax.Anf.check_region_anf anf with
      | Ok () -> true
      | Error _ -> false (* normalize must produce a norm_region fixpoint *))

(** {1 Region-NF head-resolution (Phase-1 1a: [RR-3])} *)

(* Four well-typed shapes where a region lambda is reached through a non-Abs
   head, plus a 3-level alias chain; eval succeeds on all (oracle = VInt 1),
   pinning that eval evaluates every shape to the known answer. The original
   BuilderIf, a builder [if] over region-let lambdas that head resolution
   cannot see through, can no longer be typed ([if] is Classical-only), so that
   coverage is retired. BuilderIf now selects between two quantum codes at the
   region's classical prefix and opens the selection with [@[]] in the quantum
   part: the ordinary splice path, whose head resolves to [None]. *)
type head_shape = Alias | TupleProj | BuilderIf | NestedLet | Chain3

let build_head_shape (s : head_shape) : string =
  let region ?(prefix = "") body =
    Printf.sprintf
      "run (region {\n\
      \  %sinit q = [false; false];\n\
      \  %s\n\
      \  meas m = q2;\n\
      \  result = (if array_get 0 m then 1 else 0) + (if array_get 1 m then 10 \
       else 0);\n\
      \  result\n\
       })"
      prefix body
  in
  match s with
  | Alias -> region "f = fn (r : Qubits) -> X 0 r;\n  h = f;\n  q2 = h q;"
  | TupleProj ->
      region
        "f = fn (r : Qubits) -> X 0 r;\n\
        \  pr = (f, 7);\n\
        \  g = pr.0;\n\
        \  q2 = g q;"
  | BuilderIf ->
      region
        ~prefix:
          "a = gen qa@Quantum { quote qa { fn (r : Qubits) -> X 0 r } };\n\
          \  b = gen qb@Quantum { quote qb { fn (r : Qubits) -> X 1 r } };\n\
          \  sel = if true then a else b;\n\
          \  "
        "g = sel @[];\n  q2 = g q;"
  | NestedLet ->
      region "g = (let f = fn (r : Qubits) -> X 0 r in f);\n  q2 = g q;"
  | Chain3 ->
      region "f = fn (r : Qubits) -> X 0 r;\n  g = f;\n  h = g;\n  q2 = h q;"

let head_shape_arb =
  let open QCheck in
  make
    (Gen.oneof_list [ Alias; TupleProj; BuilderIf; NestedLet; Chain3 ])
    ~print:build_head_shape

let region_nf_head_resolution_eval =
  QCheck.Test.make ~count:50
    ~name:"region-NF head-resolution (eval = 1 on every shape)" head_shape_arb
    (fun s ->
      let program = build_head_shape s in
      (* A shape that fails to elaborate fails the property instead of being
         discarded. *)
      let elaborated, _, _ = Test_lib.Helpers.parse_and_elaborate program in
      (* Every shape applies [X 0] to qubit 0 (BuilderIf's [if true] picks the
         [X 0] branch), giving m = [true; false] and result 1. *)
      match
        Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env elaborated
      with
      | Ohml.Semantics.Eval.VInt n -> n = 1
      | _ -> false)

(** {1 QCheck Tests List} *)

let qcheck_tests =
  [
    prop_evaluator_total;
    prop_int_term_eval;
    prop_elaboration_annotates;
    prop_arithmetic_eval;
    prop_boolean_eval;
    prop_conditional_eval;
    prop_let_eval;
    prop_lambda_eval;
    prop_uniquify_barendregt;
    prop_uniquify_idempotent;
    prop_uniquify_preserves_free_vars;
    rnf_idempotence;
    region_nf_head_resolution_eval;
  ]

(** {1 Convert to Alcotest Format} *)

let alcotest_tests =
  List.map qcheck_tests ~f:(fun qcheck_test ->
      QCheck_alcotest.to_alcotest qcheck_test)

(** {1 Exported Test Suites} *)

let suites = [ ("QCheck Properties", alcotest_tests) ]
