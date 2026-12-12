(** Gallery acceptance tests: every program under [example/gallery/] runs on
    both engines, the deterministic ones return the recorded value, and the
    circuits reaching the backend (qubit count and gate sequence, per job) are
    the recorded ones on both engines.

    Run with: dune exec test/integration/run.exe *)

open! Base
open! Stdio
open Test_lib.Helpers
module Qr = Ohml.Jit.Quantum_resolved
module Qir = Ohml.Jit.Qir

type job = Qr.stmt list * bool array

let gate1_name = function
  | Qir.GateH -> "h"
  | GateX -> "x"
  | GateY -> "y"
  | GateZ -> "z"

let gate2_name = function Qir.GateCNOT -> "cx" | GateSWAP -> "swap"
let gate3_name = function Qir.GateToffoli -> "ccx"

let stmt_to_string : Qr.stmt -> string = function
  | Gate1 (g, t, _) -> Printf.sprintf "%s %d" (gate1_name g) t
  | Gate2 (g, c, t, _) -> Printf.sprintf "%s %d,%d" (gate2_name g) c t
  | Gate3 (g, c1, c2, t, _) ->
      Printf.sprintf "%s %d,%d,%d" (gate3_name g) c1 c2 t

(** A job as (qubit count, "g t; g c,t; ..."), the notation of the gallery. *)
let render_job ((body, init) : job) : int * string =
  (Array.length init, String.concat ~sep:"; " (List.map body ~f:stmt_to_string))

let circuit n gates = (n, gates)

(* The recorded jobs are executed on the real internal backend so that
   measurement-dependent programs (rus) behave as they do in production. *)
let recording_backend (recorder : job list ref) : Ohml.Jit.Backend.t =
  Ohml.Jit.Backend.Custom
    (fun resolved ~init ->
      recorder := !recorder @ [ (resolved.Qr.body, init) ];
      Ohml.Jit.Backend.execute Ohml.Jit.Backend.Internal resolved ~init)

let read_gallery_file name =
  let rel = Stdlib.Filename.concat "example/gallery" name in
  let up = Stdlib.Filename.concat "../.." rel in
  let path = if Stdlib.Sys.file_exists rel then rel else up in
  In_channel.read_all path

(** Engine-independent final value. Everything engine-specific (entry points and
    value types) lives in [run_eval] / [run_vm] below. *)
type gval =
  | G_int of int
  | G_bool of bool
  | G_array of gval list
  | G_tuple of gval list

let rec gval_to_string = function
  | G_int n -> Int.to_string n
  | G_bool b -> Bool.to_string b
  | G_array vs ->
      "[" ^ String.concat ~sep:"; " (List.map vs ~f:gval_to_string) ^ "]"
  | G_tuple vs ->
      "(" ^ String.concat ~sep:", " (List.map vs ~f:gval_to_string) ^ ")"

type run = { value : gval; jobs : job list }

let rec gval_of_eval : Ohml.Semantics.Eval.value -> gval = function
  | VInt n -> G_int n
  | VBool b -> G_bool b
  | VArray a -> G_array (List.map (Array.to_list a) ~f:gval_of_eval)
  | VTuple vs -> G_tuple (List.map vs ~f:gval_of_eval)
  | v ->
      failwith
        ("gallery: unexpected eval value "
        ^ Ohml.Semantics.Eval.string_of_value v)

let rec gval_of_vm : Ohml.Vm.Value.t -> gval = function
  | VInt n -> G_int n
  | VBool b -> G_bool b
  | VArray a -> G_array (List.map (Array.to_list a) ~f:gval_of_vm)
  | VTuple vs -> G_tuple (List.map vs ~f:gval_of_vm)
  | v -> failwith ("gallery: unexpected vm value " ^ Ohml.Vm.Value.to_string v)

let run_eval elaborated =
  let recorder = ref [] in
  let v =
    Ohml.Semantics.Eval.eval
      ~backend:(recording_backend recorder)
      Ohml.Semantics.Eval.empty_env elaborated
  in
  { value = gval_of_eval v; jobs = !recorder }

let run_vm elaborated =
  let recorder = ref [] in
  let v =
    Ohml.Vm.Machine.run ~backend:(recording_backend recorder) elaborated
  in
  { value = gval_of_vm v; jobs = !recorder }

let run_both name =
  let elaborated, _, _ = parse_and_elaborate (read_gallery_file name) in
  (run_eval elaborated, run_vm elaborated)

let c0 = circuit 10 "x 1; x 3; x 5; x 7; x 9"

let c1 =
  circuit 7
    "x 0; x 1; x 2; x 3; ccx 0,1,5; ccx 2,5,6; ccx 3,6,4; ccx 2,5,6; ccx \
     0,1,5; x 0; x 1; x 2; x 3; x 4"

let c2 = circuit 3 "x 0; x 1; ccx 0,1,2; x 0; x 1; x 2"
let c3 = circuit 2 "cx 0,1"
let c4 = circuit 5 "h 0; cx 0,1; cx 1,2; cx 2,3; cx 3,4"

let c5 =
  circuit 5
    "h 0; h 1; h 2; h 3; h 4; swap 0,4; swap 1,3; h 0; h 1; h 2; h 3; h 4; \
     swap 0,4; swap 1,3"

let c6 =
  circuit 3
    "h 0; h 1; h 2; x 1; h 2; ccx 0,1,2; h 2; x 1; h 0; h 1; h 2; x 0; x 1; x \
     2; h 2; ccx 0,1,2; h 2; x 0; x 1; x 2; h 0; h 1; h 2; x 1; h 2; ccx \
     0,1,2; h 2; x 1; h 0; h 1; h 2; x 0; x 1; x 2; h 2; ccx 0,1,2; h 2; x 0; \
     x 1; x 2; h 0; h 1; h 2"

let c7 =
  circuit 6
    "h 0; h 1; h 2; h 3; h 4; h 5; cx 0,5; cx 2,5; cx 3,5; h 0; h 1; h 2; h 3; \
     h 4"

let c8 = circuit 5 "h 4; h 3; h 2; h 1; h 0; h 3; h 2; h 1; h 0"
let c9 = circuit 5 "h 4; h 3; h 2; h 1; h 0; x 4; h 3; h 2; h 1; h 0"

let c10 =
  circuit 5
    "h 4; h 3; h 2; h 1; h 0; cx 0,4; cx 2,4; cx 3,4; h 3; h 2; h 1; h 0"

let c11 = circuit 5 "h 4; h 3; h 2; h 1; h 0; cx 3,4; x 4; h 3; h 2; h 1; h 0"

let c12 =
  circuit 10
    "cx 2,1; cx 2,0; ccx 0,1,2; cx 4,3; cx 4,2; ccx 2,3,4; cx 6,5; cx 6,4; ccx \
     4,5,6; cx 8,7; cx 8,6; ccx 6,7,8; cx 8,9; ccx 6,7,8; cx 8,6; cx 6,7; ccx \
     4,5,6; cx 6,4; cx 4,5; ccx 2,3,4; cx 4,2; cx 2,3; ccx 0,1,2; cx 2,0; cx \
     0,1"

let c13 =
  circuit 9
    "cx 0,1; cx 0,2; cx 0,3; cx 0,4; x 3; cx 0,5; cx 1,5; cx 1,6; cx 2,6; cx \
     2,7; cx 3,7; cx 3,8; cx 4,8"

let c14 =
  circuit 9
    "cx 0,1; cx 0,2; cx 0,3; cx 0,4; x 0; cx 0,5; cx 1,5; cx 1,6; cx 2,6; cx \
     2,7; cx 3,7; cx 3,8; cx 4,8"

let c15 =
  circuit 9
    "cx 0,1; cx 0,2; cx 0,3; cx 0,4; cx 0,5; cx 1,5; cx 1,6; cx 2,6; cx 2,7; \
     cx 3,7; cx 3,8; cx 4,8"

let c16 =
  circuit 9
    "h 0; cx 0,1; cx 0,2; cx 0,3; cx 0,4; x 4; cx 0,5; cx 1,5; cx 1,6; cx 2,6; \
     cx 2,7; cx 3,7; cx 3,8; cx 4,8"

let c17 = circuit 3 "h 0; h 1; ccx 0,1,2"
let c18 = circuit 6 "cx 0,1; cx 1,2; cx 2,3; cx 3,4; cx 4,5"
let c19 = circuit 6 "x 0; cx 0,1; cx 1,2; cx 2,3; cx 3,4; cx 4,5"
let c20 = circuit 6 "x 0; x 2; cx 0,1; cx 1,2; cx 2,3; cx 3,4; cx 4,5"
let c21 = circuit 6 "x 0; x 2; x 3; cx 0,1; cx 1,2; cx 2,3; cx 3,4; cx 4,5"
let c22 = circuit 6 "x 0; x 2; x 3; x 4; cx 0,1; cx 1,2; cx 2,3; cx 3,4; cx 4,5"
let c23 = circuit 5 "x 0; x 2; x 3"
let c24 = circuit 3 "x 2; x 0"

let c25 =
  circuit 9
    "x 0; x 1; x 2; x 3; x 4; ccx 0,1,6; ccx 6,2,7; ccx 7,3,8; ccx 8,4,5; ccx \
     7,3,8; ccx 6,2,7; ccx 0,1,6; x 0; x 1; x 2; x 3; x 4; x 5"

type expected_circuits =
  | Exact of (int * string) list
  | Repeated of (int * string)
      (** the number of jobs varies; each one is this circuit *)

let all_equal_bools n = function
  | G_array vs when List.length vs = n -> (
      match vs with
      | G_bool b :: rest ->
          List.for_all rest ~f:(function
            | G_bool c -> Bool.equal b c
            | _ -> false)
      | _ -> false)
  | _ -> false

let bool_array n = function
  | G_array vs when List.length vs = n ->
      List.for_all vs ~f:(function G_bool _ -> true | _ -> false)
  | _ -> false

(* The result of rus is (attempts, data bits): one job per attempt, and the
   post-selected data is |11>. *)
let rus_result ~njobs = function
  | G_tuple [ G_int n; G_array [ G_bool true; G_bool true ] ] ->
      n >= 1 && n = njobs
  | _ -> false

type expected_value =
  | Pinned of string
  | Satisfies of (njobs:int -> gval -> bool)
      (** the measured bits are random; check the shape and invariant, given the
          number of jobs the engine sent *)
  | One_of of string list  (** only part of the value is random *)

(** (file, final value, circuits). ghz, grover, grover_modular and rus measure
    with nontrivial probabilities, so their values are not pinned. *)
let gallery : (string * expected_value * expected_circuits) list =
  [
    ( "00_existing/listing1.ohml",
      Pinned "[true; false; true; false; true; false; true; false; true; false]",
      Exact [ c0 ] );
    ("00_existing/listing2.ohml", Pinned "3", Exact [ c1; c2; c3 ]);
    ( "01_ghz/ghz.ohml",
      Satisfies (fun ~njobs:_ -> all_equal_bools 5),
      Exact [ c4 ] );
    ("02_qft/qft.ohml", Pinned "[true; false; false; true; true]", Exact [ c5 ]);
    ( "03_grover/grover.ohml",
      Satisfies (fun ~njobs:_ -> bool_array 3),
      Exact [ c6 ] );
    ( "03_grover/grover_modular.ohml",
      Satisfies (fun ~njobs:_ -> bool_array 3),
      Exact [ c6 ] );
    ("04_bv_dj/bv.ohml", Pinned "[true; false; true; true; false]", Exact [ c7 ]);
    ( "04_bv_dj/dj.ohml",
      Pinned "(true, true, false, false)",
      Exact [ c8; c9; c10; c11 ] );
    ("05_adder/adder.ohml", Pinned "17", Exact [ c12 ]);
    ( "06_repetition/repetition.ohml",
      (* the last trial starts from |+>, so its decoded data is all-true or
         all-false *)
      One_of
        (List.map [ "true"; "false" ] ~f:(fun b ->
             let bits = String.concat ~sep:"; " (List.init 5 ~f:(fun _ -> b)) in
             "((3, [true; true; true; true; true]), (0, [false; false; false; \
              false; false]), (-1, [true; true; true; true; true]), (4, ["
             ^ bits ^ "]))")),
      Exact [ c13; c14; c15; c16 ] );
    ( "06_repetition/repetition_decoder_code.ohml",
      Pinned
        "([true; true; true; true; true], [false; false; false; false; false], \
         [true; true; true; true; true])",
      Exact [ c13; c14; c15 ] );
    ( "07_rus/rus.ohml",
      Satisfies (fun ~njobs v -> rus_result ~njobs v),
      Repeated c17 );
    ( "08_variational/variational.ohml",
      Pinned "([true; false; true; true; true; false], 0, 5)",
      Exact [ c18; c19; c20; c21; c22 ] );
    ( "09_distributed/distributed.ohml",
      Pinned "(7, 5, true)",
      Exact [ c12; c12; c12; c12; c12 ] );
    ( "09_distributed/distributed_adaptive.ohml",
      Pinned
        "([true; false; true; true; false], [true; false; true; true; false])",
      Exact [ c7; c23 ] );
    ( "10_library/polymorphic_generator_library.ohml",
      Pinned "[true; false; true]",
      Exact [ c24 ] );
    ( "00_existing/listing2_generated_oracle.ohml",
      Pinned "7",
      Exact [ c25; c2; c3 ] );
  ]

let render_jobs run = List.map run.jobs ~f:render_job
let circuit_testable = Alcotest.(pair int string)

let check_circuits name expected ~engine run =
  let label = Printf.sprintf "%s: %s circuits" name engine in
  match expected with
  | Exact circuits ->
      Alcotest.(check (list circuit_testable)) label circuits (render_jobs run)
  | Repeated circuit ->
      let jobs = render_jobs run in
      Alcotest.(check bool)
        (label ^ " (at least one job)")
        true
        (not (List.is_empty jobs));
      List.iter jobs ~f:(fun job ->
          Alcotest.(check circuit_testable) label circuit job)

let test_program (name, value, circuits) =
  Alcotest.test_case name `Quick (fun () ->
      let eval_run, vm_run = run_both name in
      check_circuits name circuits ~engine:"eval" eval_run;
      check_circuits name circuits ~engine:"vm" vm_run;
      let check_value engine run =
        let label = Printf.sprintf "%s: %s value" name engine in
        let printed = gval_to_string run.value in
        match value with
        | Satisfies ok ->
            Alcotest.(check bool)
              (label ^ " (" ^ printed ^ ")")
              true
              (ok ~njobs:(List.length run.jobs) run.value)
        | Pinned expected -> Alcotest.(check string) label expected printed
        | One_of accepted ->
            Alcotest.(check bool)
              label true
              (List.mem accepted printed ~equal:String.equal)
      in
      check_value "eval" eval_run;
      check_value "vm" vm_run)

let suites = [ ("Gallery acceptance", List.map gallery ~f:test_program) ]
