open! Base
open! Stdio

let log_src = Logs.Src.create "jit.executors.aer" ~doc:"Qiskit Aer executor"

module Log = (val Logs.src_log log_src : Logs.LOG)

let generate_python_script (qasm : string) (num_qubits : int)
    (init : bool array) : string =
  let init_gates =
    Array.to_list init
    |> List.mapi ~f:(fun i b -> if b then Printf.sprintf "qc.x(%d)" i else "")
    |> List.filter ~f:(fun s -> not (String.is_empty s))
    |> String.concat ~sep:"\n"
  in
  Printf.sprintf
    {|
from qiskit import QuantumCircuit, transpile
from qiskit_aer import AerSimulator
import json

# Create circuit (qubits only, no classical bits yet)
qc = QuantumCircuit(%d)

# Apply initial state (X gates for |1> qubits)
%s

# Parse the QASM and apply gates
qasm_str = '''%s'''
lines = qasm_str.strip().split('\n')
for line in lines:
    line = line.strip()
    if not line or line.startswith('OPENQASM') or line.startswith('include'):
        continue
    if line.startswith('qubit') or line.startswith('bit'):
        continue
    if line.startswith('c = measure'):
        continue
    # Parse gate operations
    if line.startswith('h '):
        idx = int(line.split('[')[1].split(']')[0])
        qc.h(idx)
    elif line.startswith('x '):
        idx = int(line.split('[')[1].split(']')[0])
        qc.x(idx)
    elif line.startswith('y '):
        idx = int(line.split('[')[1].split(']')[0])
        qc.y(idx)
    elif line.startswith('z '):
        idx = int(line.split('[')[1].split(']')[0])
        qc.z(idx)
    elif line.startswith('cx '):
        parts = line.replace('cx ', '').replace(';', '').split(',')
        ctrl = int(parts[0].split('[')[1].split(']')[0])
        tgt = int(parts[1].split('[')[1].split(']')[0])
        qc.cx(ctrl, tgt)
    elif line.startswith('ccx '):
        parts = line.replace('ccx ', '').replace(';', '').split(',')
        c1 = int(parts[0].split('[')[1].split(']')[0])
        c2 = int(parts[1].split('[')[1].split(']')[0])
        tgt = int(parts[2].split('[')[1].split(']')[0])
        qc.ccx(c1, c2, tgt)
    elif line.startswith('swap '):
        parts = line.replace('swap ', '').replace(';', '').split(',')
        q1 = int(parts[0].split('[')[1].split(']')[0])
        q2 = int(parts[1].split('[')[1].split(']')[0])
        qc.swap(q1, q2)

# Measure all qubits (this adds classical bits automatically)
qc.measure_all()

# Run on Aer simulator
simulator = AerSimulator()
compiled = transpile(qc, simulator)
result = simulator.run(compiled, shots=1).result()
counts = result.get_counts()

# Get the single measurement result (since shots=1)
bitstring = list(counts.keys())[0]
# Qiskit returns in reverse order, so reverse it
bits = [b == '1' for b in reversed(bitstring.replace(' ', ''))]
print(json.dumps(bits))
|}
    num_qubits init_gates qasm

let run_python (script : string) : string =
  let temp_file = Stdlib.Filename.temp_file "ohml_aer_" ".py" in
  Out_channel.write_all temp_file ~data:script;
  let cmd = Printf.sprintf "python3 %s 2>&1" temp_file in
  let ic = Unix.open_process_in cmd in
  let output = In_channel.input_all ic in
  let status = Unix.close_process_in ic in
  Stdlib.Sys.remove temp_file;
  match status with
  | Unix.WEXITED 0 -> String.strip output
  | Unix.WEXITED code ->
      failwith (Printf.sprintf "Python exited with code %d: %s" code output)
  | Unix.WSIGNALED signal ->
      failwith (Printf.sprintf "Python killed by signal %d" signal)
  | Unix.WSTOPPED signal ->
      failwith (Printf.sprintf "Python stopped by signal %d" signal)

(* Hand-rolled rather than a JSON library: the script only ever prints a flat
   list of booleans. *)
let parse_result (output : string) : bool array =
  let s = String.strip output in
  if String.is_prefix s ~prefix:"[" && String.is_suffix s ~suffix:"]" then
    let inner = String.sub s ~pos:1 ~len:(String.length s - 2) in
    let parts = String.split inner ~on:',' in
    parts
    |> List.map ~f:(fun p ->
        let p = String.strip p in
        String.equal p "true")
    |> Array.of_list
  else failwith (Printf.sprintf "Failed to parse result: %s" output)

let execute (resolved : Quantum_resolved.t) ~(init : bool array) : bool array =
  let num_qubits = Array.length init in
  Log.debug (fun m ->
      m "Executing fragment %s via Aer with %d qubits" resolved.id num_qubits);
  let prog = Openqasm.Compiler.compile resolved ~num_qubits in
  let qasm = Openqasm.Printer.print prog in
  Log.debug (fun m -> m "Generated OpenQASM:\n%s" qasm);
  let script = generate_python_script qasm num_qubits init in
  let output = run_python script in
  let result = parse_result output in
  Log.debug (fun m ->
      m "Aer measurement result: [|%s|]"
        (Array.to_list result
        |> List.map ~f:(fun b -> if b then "1" else "0")
        |> String.concat ~sep:""));
  result
