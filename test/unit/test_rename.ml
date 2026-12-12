(** Tests for lib/syntax/rename.ml - the Barendregt uniquification pass. *)

open! Base
module Core = Ohml.Syntax.Core
module Rename = Ohml.Syntax.Rename

let var n = Core.Var { name = n; ty = None }

let let_ n value body =
  Core.Let { pat = Core.PatVar n; var_ty = None; value; body; ty = None }

let add l r = Core.BinOp { op = Core.Add; left = l; right = r; ty = None }

let abs n body =
  Core.Abs { param = Core.PatVar n; param_ty = Ohml.Ty.TInt; body; ty = None }

(* check_barendregt: distinct binders, disjoint from free names -> Ok *)
let test_check_accepts_unique () =
  let t =
    let_ "x" (Core.Int 1) (let_ "y" (var "x") (add (var "y") (var "z")))
  in
  match Rename.check_barendregt t with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "expected Ok, got Error: %s" msg

(* duplicate binder name -> Error *)
let test_check_rejects_duplicate_binder () =
  let t = let_ "x" (Core.Int 1) (let_ "x" (Core.Int 2) (var "x")) in
  match Rename.check_barendregt t with
  | Error _ -> ()
  | Ok () -> Alcotest.fail "expected Error on duplicate binder"

(* binder name also occurring free -> Error *)
let test_check_rejects_binder_free_collision () =
  let t = add (let_ "x" (Core.Int 1) (var "x")) (var "x") in
  match Rename.check_barendregt t with
  | Error _ -> ()
  | Ok () -> Alcotest.fail "expected Error on binder/free collision"

(* duplicate binders in sibling scopes (no nesting) are still duplicates *)
let test_check_rejects_sibling_duplicate () =
  let t = add (abs "x" (var "x")) (abs "x" (var "x")) in
  match Rename.check_barendregt t with
  | Error _ -> ()
  | Ok () -> Alcotest.fail "expected Error on sibling duplicate binder"

(* wildcard and tuple patterns: only PatVar names count as binders *)
let test_check_tuple_pattern () =
  let t =
    Core.Let
      {
        pat =
          Core.PatTuple [ Core.PatVar "a"; Core.PatWildcard; Core.PatVar "b" ];
        var_ty = None;
        value = Core.Int 0;
        body = add (var "a") (var "b");
        ty = None;
      }
  in
  match Rename.check_barendregt t with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "expected Ok, got Error: %s" msg

(* LetRec var scopes over value AND body: a free use elsewhere collides *)
let test_check_letrec_binder () =
  let t =
    Core.LetRec
      {
        var = "f";
        var_ty = None;
        value = abs "n" (var "f");
        body = var "f";
        ty = None;
      }
  in
  match Rename.check_barendregt t with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "expected Ok, got Error: %s" msg

(* capturing entries are USES: a binder colliding with a capturing entry of an
   outer-scope name is a binder/free collision *)
let test_check_capturing_is_use () =
  (* quote captures n (free); a sibling binder n collides *)
  let t =
    add
      (Core.Quote
         {
           trans_var = "c1";
           capturing = Some [ "n" ];
           body = Core.Int 1;
           ty = None;
         })
      (let_ "n" (Core.Int 2) (var "n"))
  in
  match Rename.check_barendregt t with
  | Error _ -> ()
  | Ok () ->
      Alcotest.fail
        "expected Error: binder n collides with free capturing entry n"

let check_tests =
  [
    Alcotest.test_case "accepts unique" `Quick test_check_accepts_unique;
    Alcotest.test_case "rejects duplicate binder" `Quick
      test_check_rejects_duplicate_binder;
    Alcotest.test_case "rejects binder/free collision" `Quick
      test_check_rejects_binder_free_collision;
    Alcotest.test_case "rejects sibling duplicate" `Quick
      test_check_rejects_sibling_duplicate;
    Alcotest.test_case "tuple pattern binders" `Quick test_check_tuple_pattern;
    Alcotest.test_case "letrec binder scope" `Quick test_check_letrec_binder;
    Alcotest.test_case "capturing entry is a use" `Quick
      test_check_capturing_is_use;
    Alcotest.test_case "letinit init_state is outer scope" `Quick (fun () ->
        let t =
          Core.LetInit
            {
              trans_var = "q1";
              var = "q";
              var_ty = None;
              init_state = var "q";
              capturing = Some [];
              body = var "q";
              ty = None;
            }
        in
        match Rename.check_barendregt t with
        | Error _ -> ()
        | Ok () ->
            Alcotest.fail
              "expected Error: binder q collides with free init_state q");
    Alcotest.test_case "trans namespace is disjoint" `Quick (fun () ->
        let t =
          Core.Quote
            {
              trans_var = "c1";
              capturing = Some [];
              body = let_ "c1" (Core.Int 1) (var "c1");
              ty = None;
            }
        in
        match Rename.check_barendregt t with
        | Ok () -> ()
        | Error msg ->
            Alcotest.failf "expected Ok (disjoint namespaces): %s" msg);
  ]

(* {1 uniquify tests} *)

let str = Core.string_of_term

(* identity on already-unique programs (minimal renaming) *)
let test_uniquify_identity_on_unique () =
  let t =
    let_ "x" (Core.Int 1) (let_ "y" (var "x") (add (var "y") (var "z")))
  in
  Alcotest.(check string) "unchanged" (str t) (str (Rename.uniquify t))

(* shadowed let: inner binder renamed, uses follow, alpha-equivalence kept *)
let test_uniquify_shadowed_let () =
  let t = let_ "x" (Core.Int 5) (let_ "x" (Core.Int 10) (var "x")) in
  let u = Rename.uniquify t in
  (match Rename.check_barendregt u with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg);
  let want = let_ "x" (Core.Int 5) (let_ "w" (Core.Int 10) (var "w")) in
  Alcotest.(check bool)
    "alpha-equal to BU expected" true (Core.alpha_equal u want);
  (* the inner binding (and its use) got the fresh name; the outer kept x *)
  match u with
  | Core.Let
      {
        pat = Core.PatVar "x";
        body =
          Core.Let
            { pat = Core.PatVar inner; body = Core.Var { name = use; _ }; _ };
        _;
      } ->
      Alcotest.(check bool) "inner renamed" false (String.equal inner "x");
      Alcotest.(check string) "use follows binder" inner use
  | _ -> Alcotest.fail "unexpected shape"

(* binder colliding with a program-free name must be renamed *)
let test_uniquify_binder_vs_free () =
  let t = add (let_ "x" (Core.Int 1) (var "x")) (var "x") in
  let u = Rename.uniquify t in
  (match Rename.check_barendregt u with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg);
  let want = add (let_ "w" (Core.Int 1) (var "w")) (var "x") in
  Alcotest.(check bool)
    "alpha-equal to BU expected" true (Core.alpha_equal u want);
  (* the free x is untouched *)
  match u with
  | Core.BinOp { right = Core.Var { name = "x"; _ }; _ } -> ()
  | _ -> Alcotest.fail "free occurrence must keep its name"

(* LetRec: var scopes over value and body; both occurrences follow a rename *)
let test_uniquify_letrec () =
  let t =
    let_ "f" (Core.Int 0)
      (Core.LetRec
         {
           var = "f";
           var_ty = None;
           value = abs "n" (var "f");
           body = var "f";
           ty = None;
         })
  in
  let u = Rename.uniquify t in
  (match Rename.check_barendregt u with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg);
  let want =
    let_ "f" (Core.Int 0)
      (Core.LetRec
         {
           var = "g";
           var_ty = None;
           value = abs "n" (var "g");
           body = var "g";
           ty = None;
         })
  in
  Alcotest.(check bool)
    "alpha-equal to BU expected" true (Core.alpha_equal u want)

(* capturing lists follow the binder they refer to (lockstep) *)
let test_uniquify_capturing_lockstep () =
  let quote_cap n body =
    Core.Quote { trans_var = "c1"; capturing = Some [ n ]; body; ty = None }
  in
  let t =
    let_ "n" (Core.Int 1) (let_ "n" (Core.Int 2) (quote_cap "n" (var "n")))
  in
  let u = Rename.uniquify t in
  match u with
  | Core.Let
      {
        body =
          Core.Let
            {
              pat = Core.PatVar inner;
              body = Core.Quote { capturing = Some [ cap ]; _ };
              _;
            };
        _;
      } ->
      Alcotest.(check string) "capturing follows inner binder" inner cap
  | _ -> Alcotest.fail "unexpected shape"

(* LetInit: init_state is OUTER scope, body is inner; capturing resolved at
   the let-init position (outer scope) *)
let test_uniquify_letinit_scopes () =
  let t =
    let_ "q" (Core.Int 7)
      (Core.LetInit
         {
           trans_var = "q1";
           var = "q";
           var_ty = None;
           init_state = var "q";
           capturing = Some [ "q" ];
           body = var "q";
           ty = None;
         })
  in
  let u = Rename.uniquify t in
  (match Rename.check_barendregt u with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg);
  match u with
  | Core.Let
      {
        pat = Core.PatVar outer;
        body =
          Core.LetInit
            {
              var = inner;
              init_state = Core.Var { name = init_use; _ };
              capturing = Some [ cap ];
              body = Core.Var { name = body_use; _ };
              _;
            };
        _;
      } ->
      Alcotest.(check string) "init_state sees outer" outer init_use;
      Alcotest.(check string) "capturing sees outer" outer cap;
      Alcotest.(check string) "body sees inner" inner body_use;
      Alcotest.(check bool) "inner distinct" false (String.equal inner outer)
  | _ -> Alcotest.fail "unexpected shape"

(* PatTuple siblings end up distinct *)
let test_uniquify_tuple_siblings () =
  let t =
    Core.Let
      {
        pat = Core.PatTuple [ Core.PatVar "a"; Core.PatVar "a" ];
        var_ty = None;
        value = Core.Tuple { elements = [ Core.Int 1; Core.Int 2 ]; ty = None };
        body = var "a";
        ty = None;
      }
  in
  match Rename.check_barendregt (Rename.uniquify t) with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg

(* transition variables are never touched, even when a term binder shares
   their name *)
let test_uniquify_trans_vars_untouched () =
  let t =
    Core.TransGen
      {
        trans_var = "c1";
        direction = Ohml.Ty.Transition.DirC;
        body = let_ "x" (Core.Int 1) (let_ "x" (Core.Int 2) (var "x"));
        ty = None;
      }
  in
  match Rename.uniquify t with
  | Core.TransGen { trans_var = "c1"; _ } -> ()
  | _ -> Alcotest.fail "trans_var must be untouched"

(* fresh names avoid every name in the program, including user names that
   look generated: shadowed x with a free x_0 in scope must NOT pick x_0 *)
let test_uniquify_avoids_user_suffix_names () =
  let t =
    let_ "x" (Core.Int 1) (let_ "x" (Core.Int 2) (add (var "x") (var "x_0")))
  in
  let u = Rename.uniquify t in
  (match Rename.check_barendregt u with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg);
  match u with
  | Core.Let { body = Core.Let { pat = Core.PatVar inner; _ }; _ } ->
      Alcotest.(check bool) "did not steal x_0" false (String.equal inner "x_0")
  | _ -> Alcotest.fail "unexpected shape"

(* LetMeas: same scoping as LetInit (quantum_val and capturing are outer
   scope, body is inner) - completes the binder inventory *)
let test_uniquify_letmeas_scopes () =
  let t =
    let_ "m" (Core.Int 7)
      (Core.LetMeas
         {
           trans_var = "c1";
           var = "m";
           var_ty = None;
           quantum_val = var "m";
           capturing = Some [ "m" ];
           body = var "m";
           ty = None;
         })
  in
  let u = Rename.uniquify t in
  (match Rename.check_barendregt u with
  | Ok () -> ()
  | Error msg -> Alcotest.failf "output not BU: %s" msg);
  let want =
    let_ "m" (Core.Int 7)
      (Core.LetMeas
         {
           trans_var = "c1";
           var = "w";
           var_ty = None;
           quantum_val = var "m";
           capturing = Some [ "m" ];
           body = var "w";
           ty = None;
         })
  in
  Alcotest.(check bool)
    "alpha-equal to BU expected" true (Core.alpha_equal u want)

(* idempotence: uniquify (uniquify t) = uniquify t, structurally *)
let test_uniquify_idempotent () =
  let t =
    let_ "x" (Core.Int 5) (let_ "x" (Core.Int 10) (add (var "x") (var "y")))
  in
  let u = Rename.uniquify t in
  Alcotest.(check string) "idempotent" (str u) (str (Rename.uniquify u))

let uniquify_tests =
  [
    Alcotest.test_case "identity on unique" `Quick
      test_uniquify_identity_on_unique;
    Alcotest.test_case "shadowed let" `Quick test_uniquify_shadowed_let;
    Alcotest.test_case "binder vs free name" `Quick test_uniquify_binder_vs_free;
    Alcotest.test_case "letrec scope" `Quick test_uniquify_letrec;
    Alcotest.test_case "capturing lockstep" `Quick
      test_uniquify_capturing_lockstep;
    Alcotest.test_case "letinit scopes" `Quick test_uniquify_letinit_scopes;
    Alcotest.test_case "letmeas scopes" `Quick test_uniquify_letmeas_scopes;
    Alcotest.test_case "tuple siblings distinct" `Quick
      test_uniquify_tuple_siblings;
    Alcotest.test_case "trans vars untouched" `Quick
      test_uniquify_trans_vars_untouched;
    Alcotest.test_case "avoids user suffix names" `Quick
      test_uniquify_avoids_user_suffix_names;
    Alcotest.test_case "idempotent" `Quick test_uniquify_idempotent;
  ]

let suites : unit Alcotest.test list =
  [
    ("Rename: check_barendregt", check_tests);
    ("Rename: uniquify", uniquify_tests);
  ]
