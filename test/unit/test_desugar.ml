(** Unit tests for desugaring (lib/syntax/desugar.ml).

    Verifies that Surface sugar lowers to the expected Core terms and that all
    other constructors are preserved by congruence. *)

open! Base
open Ohml
module Surface = Syntax.Surface
module Core = Syntax.Core

let check_desugars_to msg (input : Surface.term) (expected : Core.term) =
  Fresh.reset ();
  let actual = Syntax.Desugar.desugar input in
  Alcotest.(check bool) msg true (Core.alpha_equal expected actual)

(* Congruence: a non-sugar node is preserved structurally. *)
let test_congruence_app () =
  check_desugars_to "app congruence"
    (Surface.App { func = Surface.Var { name = "f" }; arg = Surface.Int 2 })
    (Core.App
       {
         func = Core.Var { name = "f"; ty = None };
         arg = Core.Int 2;
         ty = None;
       })

(* Annotations must not contain free transition variables. *)
let test_free_tv_in_annotation_rejected () =
  let src = "fn (x : Code q_0 Int) -> x" in
  let surface = Test_lib.Helpers.parse src in
  Alcotest.(check bool)
    "free tv rejected" true
    (try
       let _ = Syntax.Desugar.desugar surface in
       false
     with Syntax.Desugar.Desugar_error _ -> true)

(* Forall-bound transition variables inside an annotation are allowed, and
   classifier names are now free identifiers (no q/c prefix requirement). *)
let test_forall_bound_tv_in_annotation_ok () =
  let src = "fn (x : forall a@Quantum. Code a Int) -> 42" in
  let surface = Test_lib.Helpers.parse src in
  let _ = Syntax.Desugar.desugar surface in
  ()

(* Named staging (P1): gen/quote/unquote desugar as identity embeddings. *)
let test_gen_passthrough () =
  check_desugars_to "gen passes through to TransGen"
    (Surface.TransGen
       { trans_var = "q"; direction = Ty.Transition.DirQ; body = Surface.Int 1 })
    (Core.TransGen
       {
         trans_var = "q";
         direction = Ty.Transition.DirQ;
         ty = None;
         body = Core.Int 1;
       })

let test_quote_passthrough () =
  check_desugars_to "quote passes through to Core.Quote"
    (Surface.TransGen
       {
         trans_var = "q";
         direction = Ty.Transition.DirQ;
         body =
           Surface.Quote
             {
               trans_var = "q";
               capturing = [ "x" ];
               body = Surface.Var { name = "x" };
             };
       })
    (Core.TransGen
       {
         trans_var = "q";
         direction = Ty.Transition.DirQ;
         ty = None;
         body =
           Core.Quote
             {
               trans_var = "q";
               capturing = Some [ "x" ];
               body = Core.Var { name = "x"; ty = None };
               ty = None;
             };
       })

let test_unquote_passthrough () =
  check_desugars_to "unquote passes through to Core.Unquote"
    (Surface.TransGen
       {
         trans_var = "q";
         direction = Ty.Transition.DirQ;
         body =
           Surface.Unquote
             { trans_var = "q"; code = Surface.Var { name = "c" } };
       })
    (Core.TransGen
       {
         trans_var = "q";
         direction = Ty.Transition.DirQ;
         ty = None;
         body =
           Core.Unquote
             {
               trans_var = "q";
               code = Core.Var { name = "c"; ty = None };
               ty = None;
             };
       })

let test_gen_bound_annot_ok () =
  (* Code q Int under an enclosing gen q is accepted. *)
  let surface =
    Test_lib.Helpers.parse "gen q@Quantum { fn (x : Code q Int) -> x }"
  in
  let _ = Syntax.Desugar.desugar surface in
  ()

let test_free_annot_still_rejected () =
  (* Code q Int with no enclosing gen q is still rejected. *)
  let surface = Test_lib.Helpers.parse "fn (x : Code q Int) -> x" in
  Alcotest.(check bool)
    "free tv rejected" true
    (try
       let _ = Syntax.Desugar.desugar surface in
       false
     with Syntax.Desugar.Desugar_error _ -> true)

(* run t desugars to dispatch t *)
let test_run_desugars_to_dispatch () =
  check_desugars_to "run desugars to dispatch"
    (Surface.Run { code = Surface.Int 42 })
    (Core.Dispatch { code = Core.Int 42; ty = None })

(* splice inside a region context: x = splice c q -> let x = (c @[]) q *)
let test_splice_desugars_to_let_app () =
  (* Build the expected Core for: let x = (c @[]) q *)
  let expected =
    Core.Let
      {
        pat = Core.PatVar "x";
        var_ty = None;
        value =
          Core.App
            {
              func =
                Core.TransInst
                  {
                    expr = Core.Var { name = "c"; ty = None };
                    trans_seq = [];
                    ty = None;
                  };
              arg = Core.Var { name = "q"; ty = None };
              ty = None;
            };
        body = Core.Int 0;
        ty = None;
      }
  in
  (* We test this standalone by desugaring a region with a single RSplice stmt
     and result = 0.  The outer TransGen+Quote wrapper is also present, so we
     check by alpha_equal against the full expected tree. *)
  Fresh.reset ();
  let c_name = "c_0" in
  let full_expected =
    Core.TransGen
      {
        trans_var = c_name;
        direction = Ty.Transition.DirC;
        ty = None;
        body =
          Core.Quote
            { trans_var = c_name; capturing = None; body = expected; ty = None };
      }
  in
  let actual =
    Syntax.Desugar.desugar
      (Surface.Region
         {
           stmts =
             [
               Surface.RSplice
                 {
                   var = "x";
                   circuit = Surface.Var { name = "c" };
                   reg = Surface.Var { name = "q" };
                 };
             ];
           result = Surface.Int 0;
         })
  in
  Alcotest.(check bool)
    "splice in region" true
    (Core.alpha_equal full_expected actual)

(* region { init q = e; meas m = q; m }
   desugars to:
     gen c_0@Classical {
       quote c_0 capturing=None {
         gen q_1@Quantum {
           let-init[q_1] q = e capturing=None {
             gen c_2@Classical {
               let-meas[c_2] m = q capturing=None {
                 m
               }
             }
           }
         }
       }
     }
*)
let test_region_init_meas () =
  Fresh.reset ();
  let actual =
    Syntax.Desugar.desugar
      (Surface.Region
         {
           stmts =
             [
               Surface.RInit
                 {
                   var = "q";
                   init = Surface.Var { name = "e" };
                   capturing = None;
                 };
               Surface.RMeas
                 {
                   var = "m";
                   meas = Surface.Var { name = "q" };
                   capturing = None;
                 };
             ];
           result = Surface.Var { name = "m" };
         })
  in
  (* Build the expected Core using the same fresh counter (already at 0 after
     reset, and desugar consumed c_0, q_1, c_2 in that order). *)
  let expected =
    Core.TransGen
      {
        trans_var = "c_0";
        direction = Ty.Transition.DirC;
        ty = None;
        body =
          Core.Quote
            {
              trans_var = "c_0";
              capturing = None;
              ty = None;
              body =
                Core.TransGen
                  {
                    trans_var = "q_1";
                    direction = Ty.Transition.DirQ;
                    ty = None;
                    body =
                      Core.LetInit
                        {
                          trans_var = "q_1";
                          var = "q";
                          var_ty = None;
                          init_state = Core.Var { name = "e"; ty = None };
                          capturing = None;
                          ty = None;
                          body =
                            Core.TransGen
                              {
                                trans_var = "c_2";
                                direction = Ty.Transition.DirC;
                                ty = None;
                                body =
                                  Core.LetMeas
                                    {
                                      trans_var = "c_2";
                                      var = "m";
                                      var_ty = None;
                                      quantum_val =
                                        Core.Var { name = "q"; ty = None };
                                      capturing = None;
                                      body = Core.Var { name = "m"; ty = None };
                                      ty = None;
                                    };
                              };
                        };
                  };
            };
      }
  in
  Alcotest.(check bool)
    "region init+meas desugars correctly" true
    (Core.alpha_equal expected actual)

(* region { (x, y) = (1, 2); x }
   The tuple-pattern statement [RLetPat] desugars to a Core [Let] with the
   tuple pattern preserved, wrapped in the region's gen/quote scaffolding. *)
let test_region_letpat () =
  Fresh.reset ();
  let actual =
    Syntax.Desugar.desugar
      (Surface.Region
         {
           stmts =
             [
               Surface.RLetPat
                 {
                   pat = Core.PatTuple [ Core.PatVar "x"; Core.PatVar "y" ];
                   value =
                     Surface.Tuple
                       { elements = [ Surface.Int 1; Surface.Int 2 ] };
                 };
             ];
           result = Surface.Var { name = "x" };
         })
  in
  let expected =
    Core.TransGen
      {
        trans_var = "c_0";
        direction = Ty.Transition.DirC;
        ty = None;
        body =
          Core.Quote
            {
              trans_var = "c_0";
              capturing = None;
              ty = None;
              body =
                Core.Let
                  {
                    pat = Core.PatTuple [ Core.PatVar "x"; Core.PatVar "y" ];
                    var_ty = None;
                    value =
                      Core.Tuple
                        { elements = [ Core.Int 1; Core.Int 2 ]; ty = None };
                    body = Core.Var { name = "x"; ty = None };
                    ty = None;
                  };
            };
      }
  in
  Alcotest.(check bool)
    "region tuple-pattern stmt desugars to Core.Let with tuple pattern" true
    (Core.alpha_equal expected actual)

(* A region's generated classifiers must never coincide with a classifier the
   user wrote, whether it encloses the region or sits inside it; otherwise an
   alpha-equivalent program is rejected as rebinding a classifier. The
   generated names come from the shared [Fresh] counter, so reset it and sweep
   the user name over the forms and range a counter-derived name can take. *)
let region_classifier_collision_programs name =
  [
    Printf.sprintf
      "let g = gen %s@Classical { quote %s { run { init q = [false]; meas m = \
       q; r = 5; r } } } in run g"
      name name;
    Printf.sprintf
      "run { init q = [false]; meas m = q; r = (let g = gen %s@Quantum { quote \
       %s { fn (x : Qubits) -> x } } in 5); r }"
      name name;
  ]

let check_int_on_both_engines ~expected elaborated =
  (match Semantics.Eval.eval Semantics.Eval.empty_env elaborated with
  | Semantics.Eval.VInt n -> Alcotest.(check int) "eval answer" expected n
  | _ -> Alcotest.fail "eval: expected an Int");
  match Vm.Machine.run elaborated with
  | Vm.Value.VInt n -> Alcotest.(check int) "vm answer" expected n
  | _ -> Alcotest.fail "vm: expected an Int"

let test_region_classifiers_avoid_user_classifiers () =
  List.iter [ "c"; "q" ] ~f:(fun base ->
      for k = 0 to 15 do
        let name = Printf.sprintf "%s_%d" base k in
        List.iter (region_classifier_collision_programs name) ~f:(fun src ->
            Fresh.reset ();
            let elaborated, _, _ =
              try Test_lib.Helpers.parse_and_elaborate src
              with e ->
                Alcotest.failf "%s: %s rejected: %s" name src (Exn.to_string e)
            in
            check_int_on_both_engines ~expected:5 elaborated;
            Fresh.reset ();
            Alcotest.(check bool)
              (name ^ ": vm agrees with eval")
              true
              (Test_lib.Helpers.vm_agrees src))
      done)

let suites =
  [
    ( "desugar",
      [
        Alcotest.test_case "app congruence" `Quick test_congruence_app;
        Alcotest.test_case "free tv in annotation rejected" `Quick
          test_free_tv_in_annotation_rejected;
        Alcotest.test_case "forall-bound tv in annotation ok" `Quick
          test_forall_bound_tv_in_annotation_ok;
        Alcotest.test_case "gen passthrough" `Quick test_gen_passthrough;
        Alcotest.test_case "quote passthrough" `Quick test_quote_passthrough;
        Alcotest.test_case "unquote passthrough" `Quick test_unquote_passthrough;
        Alcotest.test_case "gen-bound annot ok" `Quick test_gen_bound_annot_ok;
        Alcotest.test_case "free annot rejected" `Quick
          test_free_annot_still_rejected;
        Alcotest.test_case "run -> dispatch" `Quick
          test_run_desugars_to_dispatch;
        Alcotest.test_case "splice in region -> let app" `Quick
          test_splice_desugars_to_let_app;
        Alcotest.test_case "region init+meas" `Quick test_region_init_meas;
        Alcotest.test_case "region tuple-pattern stmt" `Quick test_region_letpat;
      ] );
    ( "desugar: generated names",
      [
        Alcotest.test_case "region classifiers avoid user classifiers" `Quick
          test_region_classifiers_avoid_user_classifiers;
      ] );
  ]
