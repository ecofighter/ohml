(** The one place where tests touch the two engines for agreement checks.

    Everything engine-specific — the entry points, the backend hook, the value
    representations and the exceptions they raise — is confined to this module.
    The rest of the agreement harness sees only {!outcome}: an engine-neutral
    final value (or failure class) together with the exact sequence of jobs the
    engine sent to the backend. When an engine's internals or value
    representation change, this module is what has to follow. *)

open! Base
module Qr = Ohml.Jit.Quantum_resolved
module Core = Ohml.Syntax.Core

(** {1 Jobs} *)

type job = { init : bool array; gates : Qr.stmt list }
(** One circuit sent to the backend: the initial basis state (its length is the
    qubit count) and the gate sequence in application order. *)

let gate1_name = function
  | Ohml.Jit.Qir.GateH -> "h"
  | GateX -> "x"
  | GateY -> "y"
  | GateZ -> "z"

let gate2_name = function Ohml.Jit.Qir.GateCNOT -> "cx" | GateSWAP -> "swap"
let gate3_name = function Ohml.Jit.Qir.GateToffoli -> "ccx"

let render_stmt : Qr.stmt -> string = function
  | Gate1 (g, t, _) -> Printf.sprintf "%s %d" (gate1_name g) t
  | Gate2 (g, c, t, _) -> Printf.sprintf "%s %d,%d" (gate2_name g) c t
  | Gate3 (g, c1, c2, t, _) ->
      Printf.sprintf "%s %d,%d,%d" (gate3_name g) c1 c2 t

let render_bits bits =
  String.of_char_list
    (List.map (Array.to_list bits) ~f:(fun b -> if b then '1' else '0'))

let render_job (j : job) : string =
  Printf.sprintf "job(%d, %s, [%s])" (Array.length j.init) (render_bits j.init)
    (String.concat ~sep:"; " (List.map j.gates ~f:render_stmt))

(* The debug label carried by each statement is not part of the circuit. *)
let stmt_equal (s1 : Qr.stmt) (s2 : Qr.stmt) : bool =
  match (s1, s2) with
  | Gate1 (g1, t1, _), Gate1 (g2, t2, _) ->
      Ohml.Jit.Qir.equal_gate1 g1 g2 && t1 = t2
  | Gate2 (g1, c1, t1, _), Gate2 (g2, c2, t2, _) ->
      Ohml.Jit.Qir.equal_gate2 g1 g2 && c1 = c2 && t1 = t2
  | Gate3 (g1, a1, b1, t1, _), Gate3 (g2, a2, b2, t2, _) ->
      Ohml.Jit.Qir.equal_gate3 g1 g2 && a1 = a2 && b1 = b2 && t1 = t2
  | _, _ -> false

let job_equal (a : job) (b : job) : bool =
  Array.equal Bool.equal a.init b.init && List.equal stmt_equal a.gates b.gates

(** {1 Deterministic measurement}

    An oracle decides the bits a job measures. It must be a function of the job
    alone, so that two engines sending the same jobs observe the same bits and
    agreement can be required exactly. *)

type oracle = job -> bool array

let all_false : oracle = fun j -> Array.map j.init ~f:(fun _ -> false)

(* The bits depend on the whole circuit, so a divergence in an earlier job
   tends to change the classical control flow downstream instead of being
   masked by a constant outcome. *)
let digest : oracle =
 fun j ->
  let mix acc n = acc * 1000003 lxor n land 0x3FFFFFFFFFFFFFFF in
  let acc =
    Array.fold j.init ~init:17 ~f:(fun a b -> mix a (if b then 1 else 0))
  in
  let acc =
    List.fold j.gates ~init:acc ~f:(fun a s ->
        mix a (String.hash (render_stmt s)))
  in
  Array.init (Array.length j.init) ~f:(fun i -> (acc lsr (i % 60)) land 1 = 1)

(* The internal simulator, which is deterministic on circuits that keep the
   register in a basis state (X, CNOT, ...); for fixed tests whose expected
   bits are worked out by hand. *)
let simulate : oracle =
 fun j ->
  Ohml.Jit.Backend.execute Ohml.Jit.Backend.Internal
    { Qr.id = "job"; input = "q"; body = j.gates; output = "q" }
    ~init:j.init

let recording_backend (oracle : oracle) (log : job list ref) :
    Ohml.Jit.Backend.t =
  Ohml.Jit.Backend.Custom
    (fun resolved ~init ->
      let j = { init = Array.copy init; gates = resolved.Qr.body } in
      log := j :: !log;
      oracle j)

(** {1 Engine-neutral values} *)

type code_form = Quote_code | Generator

type code = {
  form : code_form;
  term : Core.term option;
  literals : (string * Core.term) list;
}
(** A code value. [term] is the engine's own term for it (both engines keep
    one). [literals] gives the values of names free in [term] that stand for
    captured values: the term a code value denotes is [term] with these
    substituted. eval substitutes captured values into the term itself, so its
    list is empty; the VM keeps a literal table beside its term, listed here
    (each value as the term it denotes) to be substituted before comparing. *)

type value =
  | Int of int
  | Bool of bool
  | Array of value list
  | Tuple of value list
  | Function  (** compared by kind only: behaviour is observed by applying it *)
  | Qubits of { init : bool array; gates : Qr.stmt list }
  | Code of code

let rec render_value = function
  | Int n -> Int.to_string n
  | Bool b -> Bool.to_string b
  | Array vs ->
      "[" ^ String.concat ~sep:"; " (List.map vs ~f:render_value) ^ "]"
  | Tuple vs ->
      "(" ^ String.concat ~sep:", " (List.map vs ~f:render_value) ^ ")"
  | Function -> "<fun>"
  | Qubits { init; gates } -> "<qubits " ^ render_job { init; gates } ^ ">"
  | Code { form; term; _ } -> (
      let tag = match form with Quote_code -> "code" | Generator -> "gen" in
      match term with
      | Some t -> Printf.sprintf "<%s %s>" tag (Core.string_of_term t)
      | None -> Printf.sprintf "<%s>" tag)

(** The term a code value denotes, in the one form both engines' terms are
    compared in: the literals substituted, then mapped through eval's reading of
    Core and back ([Eval.of_core], [Eval.to_core]), which drops annotations and
    puts the lets ANF placed inside a crossing's [gen] in front of the crossing,
    as eval's own values have them. *)
let denote (c : code) : Core.term option =
  Option.map c.term ~f:(fun t ->
      let t =
        List.fold c.literals ~init:t ~f:(fun t (name, v) ->
            Ohml.Syntax.Subst.subst name v t)
      in
      Ohml.Semantics.Eval.to_core (Ohml.Semantics.Eval.of_core t))

(* FUNCTION-VALUED GENERATORS. The VM holds a function as a compiled closure,
   with no term, so a generator whose value is or contains a function (a
   library generator Λα.λi.…) has a term only up to its functions. As for a
   function at top level ([Function]), a function in a value position of a
   generator — under Λs, tuples and arrays, outside any quote or crossing —
   is compared by kind only: it becomes the placeholder below on both sides.
   Code (a quote's or a crossing's body) is a term in both engines and is
   compared in full. *)
let function_placeholder = "<function>"

let rec erase_functions (t : Core.term) : Core.term =
  match t with
  | Abs _ -> Var { name = function_placeholder; ty = None }
  | TransGen ({ trans_var; body; _ } as g)
    when not (Ohml.Typing.Predicates.is_crossing_body trans_var body) ->
      TransGen { g with body = erase_functions body }
  | Tuple ({ elements; _ } as r) ->
      Tuple { r with elements = List.map elements ~f:erase_functions }
  | ArrayLit ({ elements; _ } as r) ->
      ArrayLit { r with elements = List.map elements ~f:erase_functions }
  | t -> t

(** Code values agree when they have the same form and the terms they denote
    ({!denote}) are equal up to renaming of bound names (term and classifier
    binders, including those named in annotations and capture clauses), with
    functions in value positions compared by kind. [free] says how names free in
    the terms are compared; [classifiers] whether classifier names are compared
    at all: the VM's [@[β]] is the identity and eval renames, and no rule reads
    a classifier name, so eval and the VM are compared with them [Ignored]. *)
let code_agree ?(classifiers = Code_alpha.Compared) ?(free = Code_alpha.Exact)
    ?manifests (a : code) (b : code) : bool =
  let same_form =
    match (a.form, b.form) with
    | Quote_code, Quote_code | Generator, Generator -> true
    | _ -> false
  in
  same_form
  &&
  match (denote a, denote b) with
  | Some ta, Some tb ->
      Code_alpha.equivalent ?manifests ~classifiers ~free (erase_functions ta)
        (erase_functions tb)
  | _ -> false

let rec values_agree ?classifiers ?free ?manifests (a : value) (b : value) :
    bool =
  match (a, b) with
  | Int x, Int y -> x = y
  | Bool x, Bool y -> Bool.equal x y
  | Array xs, Array ys | Tuple xs, Tuple ys ->
      List.equal (values_agree ?classifiers ?free ?manifests) xs ys
  | Function, Function -> true
  | Qubits q1, Qubits q2 ->
      job_equal
        { init = q1.init; gates = q1.gates }
        { init = q2.init; gates = q2.gates }
  | Code c1, Code c2 -> code_agree ?classifiers ?free ?manifests c1 c2
  | _ -> false

(* eval's values are terms; a code value's term is closed (captured values
   are substituted into it). *)
let rec of_eval : Ohml.Semantics.Eval.value -> value = function
  | VInt n -> Int n
  | VBool b -> Bool b
  | VArray a -> Array (List.map (Array.to_list a) ~f:of_eval)
  | VTuple vs -> Tuple (List.map vs ~f:of_eval)
  | VFun _ -> Function
  | VCode t ->
      let form =
        match t with Ohml.Semantics.Eval.Gen _ -> Generator | _ -> Quote_code
      in
      Code { form; term = Some (Ohml.Semantics.Eval.to_core t); literals = [] }

(* A VM value as the specification's term: a quote's code is ▶α[] tm, a
   crossing init γ. x = g [] in tm (in Core's form, [gen γ { let-init … }]),
   a generator Λα. v. A function, which the VM holds compiled (or, in a
   quantum segment, as a λ with an environment), is the placeholder of
   FUNCTION-VALUED GENERATORS; a register has no Core form and is a
   placeholder too (it never ends up in a value a program returns). The
   literal names in it are those of [vm_literals]. *)
let rec vm_term (v : Ohml.Vm.Value.t) : Core.term =
  match v with
  | VInt n -> Int n
  | VBool b -> Bool b
  | VArray vs ->
      ArrayLit { elements = List.map (Array.to_list vs) ~f:vm_term; ty = None }
  | VTuple vs -> Tuple { elements = List.map vs ~f:vm_term; ty = None }
  | VClosure _ | VRecClosure _ | VLam _ ->
      Var { name = function_placeholder; ty = None }
  | VQubits _ -> Var { name = "<register>"; ty = None }
  | VSym x ->
      raise
        (Ohml.Vm.Value.Wrong
           ("a symbolic variable " ^ x ^ " at an evaluation position"))
  | VCode { cls; code } ->
      Quote { trans_var = cls; capturing = Some []; body = code.tm; ty = None }
  | VInit { cls; var; init; code } ->
      crossing_term cls Ohml.Ty.Transition.DirQ
        (fun body ->
          Core.LetInit
            {
              trans_var = cls;
              var;
              var_ty = None;
              init_state =
                ArrayLit
                  {
                    elements =
                      List.map (Array.to_list init) ~f:(fun b -> Core.Bool b);
                    ty = None;
                  };
              capturing = Some [];
              body;
              ty = None;
            })
        code.tm
  | VMeas { cls; var; reg; code } ->
      crossing_term cls Ohml.Ty.Transition.DirC
        (fun body ->
          Core.LetMeas
            {
              trans_var = cls;
              var;
              var_ty = None;
              quantum_val = vm_term reg;
              capturing = Some [];
              body;
              ty = None;
            })
        code.tm
  | VGen { trans_var; dir; value } ->
      TransGen { trans_var; direction = dir; body = vm_term value; ty = None }

and crossing_term cls dir make body : Core.term =
  TransGen { trans_var = cls; direction = dir; body = make body; ty = None }

(* The literal tables of the code in a value, each literal as the term it
   denotes (its own literals substituted: a literal is closed). *)
and vm_literals (v : Ohml.Vm.Value.t) : (string * Core.term) list =
  match v with
  | VArray vs -> List.concat_map (Array.to_list vs) ~f:vm_literals
  | VTuple vs -> List.concat_map vs ~f:vm_literals
  | VGen { value; _ } -> vm_literals value
  | VCode { code; _ } | VInit { code; _ } | VMeas { code; _ } ->
      List.map (Map.to_alist code.lits) ~f:(fun (name, lit) ->
          (name, vm_denoted lit))
  | VInt _ | VBool _ | VClosure _ | VRecClosure _ | VLam _ | VQubits _ | VSym _
    ->
      []

and vm_denoted (v : Ohml.Vm.Value.t) : Core.term =
  List.fold (vm_literals v) ~init:(vm_term v) ~f:(fun t (name, lit) ->
      Ohml.Syntax.Subst.subst name lit t)

let rec of_vm : Ohml.Vm.Value.t -> value = function
  | VInt n -> Int n
  | VBool b -> Bool b
  | VArray a -> Array (List.map (Array.to_list a) ~f:of_vm)
  | VTuple vs -> Tuple (List.map vs ~f:of_vm)
  | VClosure _ | VRecClosure _ | VLam _ -> Function
  | VQubits { init; gates; _ } -> Qubits { init; gates = List.rev gates }
  | VSym x ->
      raise
        (Ohml.Vm.Value.Wrong
           ("a symbolic variable " ^ x ^ " at an evaluation position"))
  | (VCode _ | VInit _ | VMeas _) as v ->
      Code
        { form = Quote_code; term = Some (vm_term v); literals = vm_literals v }
  | VGen _ as v ->
      Code
        { form = Generator; term = Some (vm_term v); literals = vm_literals v }

(** {1 Failures} *)

(** [Err] is a failure the types cannot rule out (division by zero, an array
    index or size out of range, a gate whose qubit indices are out of range or
    coincide); its class is compared, not its message. [Wrong] is anything else
    escaping an engine on a well-typed program: an engine or checker bug. *)
type failure = Err of string | Wrong of string

let classify_exn (e : exn) : failure =
  match e with
  | Ohml.Errors.Runtime_error err -> (
      match err with
      | Division_by_zero -> Err "division by zero"
      | Array_index_out_of_bounds _ -> Err "array index out of range"
      | Array_size_negative _ -> Err "negative array size"
      | Invalid_gate_arguments _ -> Err "invalid gate arguments"
      | _ -> Wrong ("runtime error: " ^ Ohml.Errors.string_of_runtime_error err)
      )
  | Ohml.Errors.Quantum_error _ -> Err "invalid gate arguments"
  | Ohml.Semantics.Eval.Wrong m -> Wrong ("eval: " ^ m)
  | Ohml.Vm.Value.Wrong m -> Wrong ("vm: " ^ m)
  | Stack_overflow -> Wrong "stack overflow"
  | e -> Wrong ("exception: " ^ Exn.to_string e)

let render_failure = function
  | Err c -> "err(" ^ c ^ ")"
  | Wrong m -> "wrong(" ^ m ^ ")"

let failures_agree a b =
  match (a, b) with
  | Err x, Err y -> String.equal x y
  | Wrong _, Wrong _ -> true
  | _ -> false

(** {1 Running} *)

type outcome = { result : (value, failure) Result.t; jobs : job list }

let render_outcome (o : outcome) : string =
  let result =
    match o.result with Ok v -> render_value v | Error f -> render_failure f
  in
  Printf.sprintf "%s\n  jobs: %s" result
    (match o.jobs with
    | [] -> "none"
    | js -> String.concat ~sep:" . " (List.map js ~f:render_job))

let run_with ~(oracle : oracle) (f : Ohml.Jit.Backend.t -> value) : outcome =
  let log = ref [] in
  let result =
    match f (recording_backend oracle log) with
    | v -> Ok v
    | exception e -> Error (classify_exn e)
  in
  { result; jobs = List.rev !log }

(** Both entry points take an elaborated term. *)
let run_eval ?(oracle = digest) (elaborated : Core.term) : outcome =
  run_with ~oracle (fun backend ->
      of_eval
        (Ohml.Semantics.Eval.eval ~backend Ohml.Semantics.Eval.empty_env
           elaborated))

let run_vm ?(oracle = digest) (elaborated : Core.term) : outcome =
  run_with ~oracle (fun backend ->
      of_vm (Ohml.Vm.Machine.run ~backend elaborated))

type engine = Eval | Vm

let engine_name = function Eval -> "eval" | Vm -> "vm"

let run ?oracle engine elaborated =
  match engine with
  | Eval -> run_eval ?oracle elaborated
  | Vm -> run_vm ?oracle elaborated

(** {1 Elaboration} *)

exception Rejected of string
(** A program the front end refused, with the reason. *)

let elaborate (src : string) : Core.term =
  let parse_and_elaborate src =
    Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env
      (Ohml.Syntax.Desugar.desugar
         (Ohml.Parser.prog Ohml.Lexer.token (Lexing.from_string src)))
  in
  match parse_and_elaborate src with
  | elaborated, _, _ -> elaborated
  | exception Ohml.Typing.Error.Type_error e ->
      raise (Rejected ("type error: " ^ Ohml.Typing.Error.to_string e))
  | exception Ohml.Parser.Error -> raise (Rejected "parse error")
  | exception Failure m -> raise (Rejected ("failure: " ^ m))

let is_rejected (src : string) : bool =
  match elaborate src with _ -> false | exception Rejected _ -> true

(** {1 Agreement} *)

(** [Ok ()] when the two outcomes agree on the job sequence (circuits and
    order), on whether the run failed (and the class of failure), and on the
    final value; otherwise a description of the difference. [classifiers],
    [free] and [manifests] are passed to {!code_agree}. *)
let compare_outcomes ?classifiers ?free ?manifests ~(left : string)
    (a : outcome) ~(right : string) (b : outcome) : (unit, string) Result.t =
  let describe () =
    Printf.sprintf "%s: %s\n%s: %s" left (render_outcome a) right
      (render_outcome b)
  in
  let jobs_ok = List.equal job_equal a.jobs b.jobs in
  let result_ok =
    match (a.result, b.result) with
    | Ok va, Ok vb -> values_agree ?classifiers ?free ?manifests va vb
    | Error fa, Error fb -> failures_agree fa fb
    | _ -> false
  in
  if jobs_ok && result_ok then Ok ()
  else
    Error
      ((if jobs_ok then "final results differ\n" else "job sequences differ\n")
      ^ describe ())

let engines_agree ?oracle (elaborated : Core.term) :
    (outcome * outcome, string) Result.t =
  let e = run_eval ?oracle elaborated in
  let v = run_vm ?oracle elaborated in
  match
    compare_outcomes ~classifiers:Code_alpha.Ignored ~left:"eval" e ~right:"vm"
      v
  with
  | Ok () -> Ok (e, v)
  | Error m -> Error m

(** The terms of the code values inside a value, with their literals
    substituted. *)
let rec code_terms (v : value) : Core.term list =
  match v with
  | Code ({ term = Some t; _ } as c) ->
      [
        List.fold c.literals ~init:t ~f:(fun t (name, v) ->
            Ohml.Syntax.Subst.subst name v t);
      ]
  | Array vs | Tuple vs -> List.concat_map vs ~f:code_terms
  | Int _ | Bool _ | Function | Qubits _ | Code { term = None; _ } -> []
