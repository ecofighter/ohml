(** Properties over generated staged programs ([Staged_gen]): the programs are
    well-typed, the reference evaluator and the VM agree on them (final value,
    jobs sent to the backend, failure class), renaming their binders changes
    nothing observable, terms breaking one typing rule are rejected for that
    rule, and the generator reaches every shape it is required to reach.

    Every property runs over one fixed sample of programs, and the shape counts
    are taken over that same sample, so that a shape counted is a shape checked.
*)

open! Base
module Ir = Test_property_utils.Staged_ir
module Gen = Test_property_utils.Staged_gen
module E = Test_lib.Engines

(* The defaults are what every ordinary run checks. The two variables let a
   larger comparison of the engines be repeated from a stated seed and size
   without editing this file. *)
let env_int name ~default =
  Option.value_map (Sys.getenv name) ~default ~f:Int.of_string

let seed = env_int "OHML_STAGED_SEED" ~default:20261212
let sample_programs = env_int "OHML_STAGED_N" ~default:300
let sample_renamed = 150
let sample_rejections = 204
let min_per_shape = 8

let programs : Ir.t list Lazy.t =
  lazy
    (let rs = Stdlib.Random.State.make [| seed |] in
     List.init sample_programs ~f:(fun _ -> Gen.program rs))

let rejections : Gen.rejection list Lazy.t =
  lazy
    (let rs = Stdlib.Random.State.make [| seed + 1 |] in
     List.init sample_rejections ~f:(fun i -> Gen.rejected_nth i rs))

(* Runs [check] on every program of the sample; the first failure fails the
   test and prints the program. *)
let for_each_program ?(limit = sample_programs)
    (check : Ir.t -> (unit, string) Result.t) =
  List.iteri (Lazy.force programs) ~f:(fun i p ->
      if i < limit then
        match check p with
        | Ok () -> ()
        | Error m ->
            Alcotest.failf "program %d of the sample: %s\nprogram:\n%s" i m
              (Ir.to_source p))

let elaborate (src : string) : (Ohml.Syntax.Core.term, string) Result.t =
  match E.elaborate src with
  | t -> Ok t
  | exception E.Rejected reason ->
      Error ("generated program was rejected: " ^ reason)

let no_wrong engine (o : E.outcome) =
  match o.result with
  | Error (Wrong m) ->
      Error (Printf.sprintf "%s went wrong: %s" (E.engine_name engine) m)
  | _ -> Ok ()

(* Every program of the sample is run on both engines; the VM's code values
   must also keep each binder name at most once on a root-to-leaf path. *)
let test_engines_agree () =
  let values = ref 0 and errs = Hashtbl.create (module String) in
  for_each_program (fun p ->
      let open Result.Monad_infix in
      elaborate (Ir.to_source p) >>= fun elaborated ->
      E.engines_agree elaborated >>= fun (e, v) ->
      no_wrong Eval e >>= fun () ->
      no_wrong Vm v >>= fun () ->
      (match e.result with
      | Ok _ -> Int.incr values
      | Error f -> Hashtbl.incr errs (E.render_failure f));
      match v.result with
      | Ok value -> (
          match
            List.find (E.code_terms value) ~f:(fun t ->
                not (Test_lib.Code_alpha.binder_paths_unique t))
          with
          | Some t ->
              Error
                ("vm code value repeats a binder name on one path: "
                ^ Ohml.Syntax.Core.string_of_term t)
          | None -> Ok ())
      | Error _ -> Ok ());
  Stdio.printf "Outcomes of the %d programs compared on both engines: %d values"
    sample_programs !values;
  Hashtbl.iteri errs ~f:(fun ~key ~data -> Stdio.printf ", %d %s" data key);
  Stdio.printf "\n"

(* Results of a renamed program are compared up to one consistent renaming of
   the names a code value may mention free (the current engines keep a code
   value's environment beside its term), and without capture clauses, which
   mean nothing in a value and whose inferred form depends on names. *)
let test_renaming_invariant () =
  for_each_program ~limit:sample_renamed (fun p ->
      let open Result.Monad_infix in
      elaborate (Ir.to_source p) >>= fun original ->
      List.fold_result
        [
          ("fresh names", Ir.fresh_policy ());
          ("collapsed names", Ir.collapse_policy ~shadow_classifiers:false);
        ]
        ~init:()
        ~f:(fun () (label, policy) ->
          let src' = Ir.to_source (Ir.rename policy p) in
          Result.map_error (elaborate src') ~f:(fun m ->
              Printf.sprintf "%s: %s\nrenamed program:\n%s" label m src')
          >>= fun renamed ->
          List.fold_result [ E.Eval; E.Vm ] ~init:() ~f:(fun () engine ->
              E.compare_outcomes ~free:Renamed ~manifests:false ~left:"original"
                (E.run engine original) ~right:"renamed" (E.run engine renamed)
              |> Result.map_error ~f:(fun m ->
                  Printf.sprintf "%s, %s: %s\nrenamed program:\n%s" label
                    (E.engine_name engine) m src'))))

let test_rejected () =
  List.iter (Lazy.force rejections) ~f:(fun (r : Gen.rejection) ->
      match E.elaborate r.source with
      | _ -> Alcotest.failf "%s: accepted\n%s" r.rule r.source
      | exception E.Rejected m ->
          if not (String.is_substring m ~substring:r.reason) then
            Alcotest.failf
              "%s: rejected for another reason: %s (expected %S)\n%s" r.rule m
              r.reason r.source)

(** {1 Reach of the generator} *)

let shape_counts () =
  let counts = Hashtbl.Poly.create () in
  let bump s =
    Hashtbl.update counts s ~f:(fun n -> 1 + Option.value n ~default:0)
  in
  List.iter (Lazy.force programs) ~f:(fun p -> List.iter (Ir.shapes p) ~f:bump);
  List.iter (Lazy.force rejections) ~f:(fun (r : Gen.rejection) ->
      bump (Ir.Rejected r.rule));
  let all =
    Ir.program_shapes
    @ List.map Gen.rejection_templates ~f:(fun (rule, _, _) -> Ir.Rejected rule)
  in
  List.map all ~f:(fun s ->
      (s, Option.value (Hashtbl.find counts s) ~default:0))

let print_build_at_quote_summary () =
  let ps = Lazy.force programs in
  let reasons = List.map ps ~f:Ir.build_at_quote_reasons in
  let flagged = List.count reasons ~f:(fun r -> not (List.is_empty r)) in
  Stdio.printf
    "Programs that may behave differently under build-at-quote: %d of %d\n"
    flagged (List.length ps);
  List.iter
    [
      Ir.Run_in_escape_operand;
      Run_in_gen_body_direct;
      May_fail_in_escape;
      May_fail_in_gen_body;
      If_guarding_escape;
    ] ~f:(fun s ->
      Stdio.printf "      %-58s %4d\n" (Ir.sensitivity_name s)
        (List.count reasons ~f:(fun r -> List.mem r s ~equal:Poly.equal)))

let test_every_shape_reached () =
  let counts = shape_counts () in
  Stdio.printf
    "Shapes in the %d checked programs and %d rejected terms (seed %d):\n"
    sample_programs sample_rejections seed;
  List.iteri Ir.rows ~f:(fun i row ->
      Stdio.printf "%2d. %s\n" (i + 1) row;
      List.iter counts ~f:(fun (s, n) ->
          if Ir.row_of_shape s = i + 1 then
            Stdio.printf "      %-58s %4d\n" (Ir.shape_name s) n));
  print_build_at_quote_summary ();
  List.iter counts ~f:(fun (s, n) ->
      Alcotest.(check bool)
        (Printf.sprintf "%s occurs at least %d times (got %d)" (Ir.shape_name s)
           min_per_shape n)
        true (n >= min_per_shape))

(* The structural predicate must flag at least every program generated for a
   shape whose behaviour build-at-quote changes, so that its count is a lower
   bound on what the sample tests of build-at-quote. *)
let test_build_at_quote_predicate () =
  let sensitive_shapes =
    [
      Ir.Run_in_escape;
      Run_in_gen_body;
      Two_runs_in_quote;
      Err_in_escape;
      Err_in_gen_body;
      Err_in_unused_code;
    ]
  in
  for_each_program (fun p ->
      match
        List.find (Ir.shapes p) ~f:(fun s ->
            List.mem sensitive_shapes s ~equal:Poly.equal)
      with
      | Some s when not (Ir.build_at_quote_sensitive p) ->
          Error
            (Printf.sprintf "has shape %S but the predicate does not flag it"
               (Ir.shape_name s))
      | _ -> Ok ())

(* Both forms of [let rec] have to occur: an unannotated one is elaborated twice,
   the first time with a placeholder return type. *)
let test_both_let_rec_forms () =
  let annotated = ref 0 and inferred = ref 0 in
  List.iter (Lazy.force programs) ~f:(fun p ->
      let src = Ir.to_source p in
      List.iter
        (String.substr_index_all src ~may_overlap:false ~pattern:"let rec ")
        ~f:(fun i ->
          let rest = String.drop_prefix src (i + String.length "let rec ") in
          match String.split rest ~on:' ' with
          | _ :: ":" :: _ -> Int.incr annotated
          | _ :: ("=" | "=\n") :: _ -> Int.incr inferred
          | _ -> ()));
  Stdio.printf "let rec in %d programs: %d annotated, %d inferred\n"
    sample_programs !annotated !inferred;
  Alcotest.(check bool)
    (Printf.sprintf
       "both forms occur at least %d times (%d annotated, %d inferred)"
       min_per_shape !annotated !inferred)
    true
    (!annotated >= min_per_shape && !inferred >= min_per_shape)

let suites =
  [
    ( "Staged program generator",
      [
        Alcotest.test_case "every required shape is reached" `Quick
          test_every_shape_reached;
        Alcotest.test_case "both let rec forms are generated" `Quick
          test_both_let_rec_forms;
        Alcotest.test_case
          "the build-at-quote predicate flags the shapes it must" `Quick
          test_build_at_quote_predicate;
        Alcotest.test_case
          "generated staged programs: eval and vm agree (value, jobs, failure)"
          `Quick test_engines_agree;
        Alcotest.test_case
          "renaming all binders changes neither results nor jobs" `Quick
          test_renaming_invariant;
        Alcotest.test_case "terms breaking one typing rule are rejected" `Quick
          test_rejected;
      ] );
  ]
