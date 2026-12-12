(** Measurement distributions of the gallery's probabilistic programs, on both
    engines with the internal backend, against the Born distribution each
    program implies. The gallery's acceptance tests pin these programs' circuits
    and the shape of one run; here many runs are sampled. Each program is
    elaborated once and the elaborated term run [n] times. *)

open! Base
open Test_lib.Helpers
module Core = Ohml.Syntax.Core

let read_gallery_file name =
  let rel = Stdlib.Filename.concat "example/gallery" name in
  let up = Stdlib.Filename.concat "../.." rel in
  let path = if Stdlib.Sys.file_exists rel then rel else up in
  Stdio.In_channel.read_all path

let elaborate_file name =
  let elaborated, _, _ = parse_and_elaborate (read_gallery_file name) in
  elaborated

type engine = { name : string; run : Core.term -> Core.term }

let eval_engine =
  {
    name = "eval";
    run =
      (fun t ->
        Ohml.Semantics.Eval.value_to_term
          (Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env t));
  }

let vm_engine =
  {
    name = "vm";
    run = (fun t -> Test_lib.Engines.vm_term (Ohml.Vm.Machine.run t));
  }

let engines = [ eval_engine; vm_engine ]

(* The measured bits and counts erased: what both engines must agree on
   whatever the measurements return. *)
let rec shape : Core.term -> string = function
  | Int _ -> "int"
  | Bool _ -> "bool"
  | ArrayLit { elements; _ } ->
      "[" ^ String.concat ~sep:"; " (List.map elements ~f:shape) ^ "]"
  | Tuple { elements; _ } ->
      "(" ^ String.concat ~sep:", " (List.map elements ~f:shape) ^ ")"
  | t -> "<" ^ Core.string_of_term t ^ ">"

let shapes results =
  Array.to_list results |> List.map ~f:shape
  |> List.dedup_and_sort ~compare:String.compare

let ratio count n = Float.of_int count /. Float.of_int n
let count_of counts key = Option.value (Hashtbl.find counts key) ~default:0

let check_in_range label ~lo ~hi value =
  Alcotest.(check bool)
    (Printf.sprintf "%s %.3f in [%.2f, %.2f]" label value lo hi)
    true
    Float.(value >= lo && value <= hi)

(** Samples [n] runs per engine, applies [check] to each engine's results and
    requires both engines to produce values of one and the same shape. *)
let distribution_test ~name ~file ~n ~expected_shape check =
  Alcotest.test_case name `Slow (fun () ->
      let elaborated = elaborate_file file in
      List.iter engines ~f:(fun engine ->
          let results = run_n_times ~n engine.run elaborated in
          Alcotest.(check (list string))
            (Printf.sprintf "%s: %s value shape" file engine.name)
            [ expected_shape ] (shapes results);
          check ~engine:engine.name ~n results))

let bools bs =
  "[" ^ String.concat ~sep:"; " (List.map bs ~f:Bool.to_string) ^ "]"

(** GHZ_5 from |00000>: H 0 then a CNOT chain gives (|00000> + |11111>)/sqrt 2,
    so the outcome is all-false or all-true with probability 1/2 each, never
    mixed. *)
let ghz_test =
  let all b = bools (List.init 5 ~f:(fun _ -> b)) in
  distribution_test ~name:"ghz: all-equal bits, all-true with probability 1/2"
    ~file:"01_ghz/ghz.ohml" ~n:100
    ~expected_shape:"[bool; bool; bool; bool; bool]" (fun ~engine ~n results ->
      let counts = count_results results in
      let zeros = count_of counts (all false) in
      let ones = count_of counts (all true) in
      Alcotest.(check int)
        (Printf.sprintf "ghz (%s): no mixed outcome" engine)
        n (zeros + ones);
      check_in_range
        (Printf.sprintf "ghz (%s): all-true ratio" engine)
        ~lo:0.30 ~hi:0.70 (ratio ones n))

(** Grover on 3 qubits with one marked string, 101, and two iterations (the
    program's classical bound picks 2): with sin theta = 1/sqrt 8 the marked
    string has probability sin^2(5 theta) ~ 0.945, the value the gallery's
    README records; one iteration would give ~0.78. *)
let grover_test file =
  distribution_test ~name:(file ^ ": the marked string with probability ~0.945")
    ~file ~n:200 ~expected_shape:"[bool; bool; bool]" (fun ~engine ~n results ->
      let counts = count_results results in
      check_in_range
        (Printf.sprintf "%s (%s): marked ratio" file engine)
        ~lo:0.90 ~hi:1.0
        (ratio (count_of counts (bools [ true; false; true ])) n))

(** Repeat-until-success: an attempt prepares |++0> and computes the AND of the
    two data qubits into the flag, so it succeeds with probability 1/4 and then
    the data reads 11. The attempt count is geometric with p = 1/4: one attempt
    with probability 1/4, a mean of 4. *)
let rus_test =
  distribution_test ~name:"rus: data 11, attempts geometric with p = 1/4"
    ~file:"07_rus/rus.ohml" ~n:400 ~expected_shape:"(int, [bool; bool])"
    (fun ~engine ~n results ->
      let attempts =
        Array.to_list results
        |> List.map ~f:(function
          | Core.Tuple
              {
                elements =
                  [ Int k; ArrayLit { elements = [ Bool true; Bool true ]; _ } ];
                _;
              }
            when k >= 1 ->
              k
          | t ->
              Alcotest.failf "rus (%s): unexpected value %s" engine
                (Core.string_of_term t))
      in
      let first = List.count attempts ~f:(fun k -> k = 1) in
      check_in_range
        (Printf.sprintf "rus (%s): ratio of success at the first attempt" engine)
        ~lo:0.05 ~hi:0.45 (ratio first n);
      check_in_range
        (Printf.sprintf "rus (%s): mean number of attempts" engine)
        ~lo:3.0 ~hi:5.0
        (Float.of_int (List.sum (module Int) attempts ~f:Fn.id)
        /. Float.of_int n))

let suites =
  [
    ( "Gallery measurement distributions",
      [
        ghz_test;
        grover_test "03_grover/grover.ohml";
        grover_test "03_grover/grover_modular.ohml";
        rus_test;
      ] );
  ]
