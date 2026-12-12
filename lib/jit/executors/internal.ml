open! Base

let log_src =
  Logs.Src.create "jit.executors.internal" ~doc:"Internal quantum executor"

module Log = (val Logs.src_log log_src : Logs.LOG)

let apply_gate1 (gate : Quantum_resolved.gate1) (target : int)
    (state : Quantum.QState.t) : Quantum.QState.t =
  let n = Quantum.QState.num_qubits state in
  let gate_unitary =
    match gate with
    | Qir.GateH -> Quantum.Gates.h
    | Qir.GateX -> Quantum.Gates.x
    | Qir.GateY -> Quantum.Gates.y
    | Qir.GateZ -> Quantum.Gates.z
  in
  let extended = Quantum.Unitary.apply_gate_1 n target gate_unitary in
  Quantum.Unitary.apply extended state

(* Target goes to the gate's q_0 and control to q_1, matching the
   little-endian layout of [Quantum.Gates.cnot] (control q_1, target q_0). *)
let apply_gate2 (gate : Quantum_resolved.gate2) (ctrl : int) (target : int)
    (state : Quantum.QState.t) : Quantum.QState.t =
  let n = Quantum.QState.num_qubits state in
  let gate_unitary =
    match gate with
    | Qir.GateCNOT -> Quantum.Gates.cnot
    | Qir.GateSWAP -> Quantum.Gates.swap
  in
  let extended = Quantum.Unitary.apply_gate_2 n target ctrl gate_unitary in
  Quantum.Unitary.apply extended state

(* Target goes to the gate's q_0, as [Quantum.Gates.toffoli] flips q_0. *)
let apply_gate3 (gate : Quantum_resolved.gate3) (ctrl1 : int) (ctrl2 : int)
    (target : int) (state : Quantum.QState.t) : Quantum.QState.t =
  let n = Quantum.QState.num_qubits state in
  let gate_unitary =
    match gate with Qir.GateToffoli -> Quantum.Gates.toffoli
  in
  let extended =
    Quantum.Unitary.apply_gate_3 n target ctrl2 ctrl1 gate_unitary
  in
  Quantum.Unitary.apply extended state

let exec_stmt (state : Quantum.QState.t) (stmt : Quantum_resolved.stmt) :
    Quantum.QState.t =
  match stmt with
  | Quantum_resolved.Gate1 (gate, target, _qvar) ->
      apply_gate1 gate target state
  | Quantum_resolved.Gate2 (gate, ctrl, target, _qvar) ->
      apply_gate2 gate ctrl target state
  | Quantum_resolved.Gate3 (gate, ctrl1, ctrl2, target, _qvar) ->
      apply_gate3 gate ctrl1 ctrl2 target state

let execute (resolved : Quantum_resolved.t) ~(init : bool array) : bool array =
  let num_qubits = Array.length init in
  Log.debug (fun m ->
      m "Executing fragment %s with %d qubits, %d gates" resolved.id num_qubits
        (List.length resolved.body));
  Log.debug (fun m ->
      m "Initial state: [|%s|]"
        (Array.to_list init
        |> List.map ~f:(fun b -> if b then "1" else "0")
        |> String.concat ~sep:""));
  let state = Quantum.QState.of_cstate init in
  let final_state = List.fold resolved.body ~init:state ~f:exec_stmt in
  let result = Quantum.QState.observe final_state in
  Log.debug (fun m ->
      m "Measurement result: [|%s|]"
        (Array.to_list result
        |> List.map ~f:(fun b -> if b then "1" else "0")
        |> String.concat ~sep:""));
  result
