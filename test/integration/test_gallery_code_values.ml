(** The code values built by three gallery generators: a flat chain of gates
    with integer-literal indices, as the specification works out by hand for
    listing1, ghz and polymorphic_generator_library. Checked on eval, the
    reference evaluator, and on the VM, whose code value (its term with its
    literals substituted) must be the same chain up to α and equal eval's.

    Each program ends in [let circuit = … in run { … }]; the test evaluates the
    same program with its final [run] replaced by [circuit]. *)

open! Base
module Eval = Ohml.Semantics.Eval
module Engines = Test_lib.Engines

let read_gallery_file name =
  let rel = Stdlib.Filename.concat "example/gallery" name in
  let up = Stdlib.Filename.concat "../.." rel in
  let path = if Stdlib.Sys.file_exists rel then rel else up in
  Stdio.In_channel.read_all path

let generator_source name =
  let src = read_gallery_file name in
  match
    List.last (String.substr_index_all src ~may_overlap:false ~pattern:"run {")
  with
  | Some i -> String.prefix src i ^ "circuit"
  | None -> Alcotest.failf "%s: no final run" name

(* Λq.▶q λr. G … (G r): every application is a gate whose indices are integer
   literals and whose register is the parameter or another gate. *)
let is_flat_gate_chain (t : Eval.term) =
  let rec chain r = function
    | Eval.Var x -> String.equal x r
    | Eval.Gate (_, args) -> (
        match List.rev args with
        | reg :: indices ->
            List.for_all indices ~f:(function Eval.Int _ -> true | _ -> false)
            && chain r reg
        | [] -> false)
    | _ -> false
  in
  match t with
  | Eval.Gen
      {
        body =
          Eval.Quote
            { manifest = []; body = Eval.Lam { param = PatVar r; body; _ }; _ };
        _;
      } ->
      chain r body
  | _ -> false

let check name expected_src () =
  match
    Eval.eval Eval.empty_env (Engines.elaborate (generator_source name))
  with
  | VCode t ->
      let shown = Ohml.Syntax.Core.string_of_term (Eval.to_core t) in
      Alcotest.(check bool)
        (name ^ " is a value: " ^ shown)
        true (Eval.is_value t);
      Alcotest.(check bool)
        (name ^ " is a flat gate chain: " ^ shown)
        true (is_flat_gate_chain t);
      let expected = Eval.of_core (Engines.elaborate expected_src) in
      Alcotest.(check bool)
        (Printf.sprintf "%s: %s is alpha-equal to %s" name shown expected_src)
        true
        (Test_lib.Code_alpha.equivalent ~manifests:false ~free:Exact
           (Eval.to_core expected) (Eval.to_core t))
  | v ->
      Alcotest.failf "%s: expected a code value, got %s" name
        (Eval.string_of_value v)

(* The VM's [@[β]] keeps the classifier it was given, so classifier names are
   not compared (see {!Engines.code_agree}). *)
let check_vm name expected_src () =
  let elaborated = Engines.elaborate (generator_source name) in
  match (Engines.run_vm elaborated).result with
  | Ok (Engines.Code ({ form = Generator; _ } as code)) -> (
      match Engines.denote code with
      | None -> Alcotest.failf "%s: the VM's code value has no term" name
      | Some t -> (
          let shown = Ohml.Syntax.Core.string_of_term t in
          Alcotest.(check bool)
            (name ^ " is a flat gate chain on the VM: " ^ shown)
            true
            (is_flat_gate_chain (Eval.of_core t));
          let expected =
            Eval.to_core (Eval.of_core (Engines.elaborate expected_src))
          in
          Alcotest.(check bool)
            (Printf.sprintf "%s: %s is alpha-equal to %s" name shown
               expected_src)
            true
            (Test_lib.Code_alpha.equivalent ~manifests:false
               ~classifiers:Ignored ~free:Exact expected t);
          match (Engines.run_eval elaborated).result with
          | Ok (Engines.Code eval_code) ->
              Alcotest.(check bool)
                (name ^ ": the VM's code value equals eval's")
                true
                (Engines.code_agree ~classifiers:Ignored eval_code code)
          | _ -> Alcotest.failf "%s: eval gave no code value" name))
  | Ok v ->
      Alcotest.failf "%s: expected a generator, got %s" name
        (Engines.render_value v)
  | Error f -> Alcotest.failf "%s: %s" name (Engines.render_failure f)

let cases =
  [
    ( "00_existing/listing1.ohml",
      "gen q@Quantum { quote q { fn (r : Qubits) -> X 9 (X 7 (X 5 (X 3 (X 1 \
       r)))) } }" );
    ( "01_ghz/ghz.ohml",
      "gen q@Quantum { quote q { fn (r : Qubits) -> CNOT 3 4 (CNOT 2 3 (CNOT 1 \
       2 (CNOT 0 1 (H 0 r)))) } }" );
    ( "10_library/polymorphic_generator_library.ohml",
      "gen q@Quantum { quote q { fn (r : Qubits) -> X 0 (X 2 r) } }" );
  ]

let suites =
  [
    ( "Gallery code values (eval)",
      List.map cases ~f:(fun (name, expected) ->
          Alcotest.test_case name `Quick (check name expected)) );
    ( "Gallery code values (vm)",
      List.map cases ~f:(fun (name, expected) ->
          Alcotest.test_case name `Quick (check_vm name expected)) );
  ]
