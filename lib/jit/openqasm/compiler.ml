open! Base

let log_src = Logs.Src.create "jit.openqasm.compiler" ~doc:"OpenQASM compiler"

module Log = (val Logs.src_log log_src : Logs.LOG)

let gate1_name : Quantum_resolved.gate1 -> string = function
  | Qir.GateH -> "h"
  | Qir.GateX -> "x"
  | Qir.GateY -> "y"
  | Qir.GateZ -> "z"

let gate2_name : Quantum_resolved.gate2 -> string = function
  | Qir.GateCNOT -> "cx"
  | Qir.GateSWAP -> "swap"

let gate3_name : Quantum_resolved.gate3 -> string = function
  | Qir.GateToffoli -> "ccx"

let compile_stmt (qreg : string) (stmt : Quantum_resolved.stmt) : Ast.stmt =
  match stmt with
  | Quantum_resolved.Gate1 (gate, idx, _qvar) ->
      Ast.Gate1 (gate1_name gate, qreg, Ast.Int idx)
  | Quantum_resolved.Gate2 (gate, idx1, idx2, _qvar) ->
      Ast.Gate2 (gate2_name gate, qreg, Ast.Int idx1, Ast.Int idx2)
  | Quantum_resolved.Gate3 (gate, idx1, idx2, idx3, _qvar) ->
      Ast.Gate3 (gate3_name gate, qreg, Ast.Int idx1, Ast.Int idx2, Ast.Int idx3)

let compile (resolved : Quantum_resolved.t) ~(num_qubits : int) : Ast.program =
  Log.debug (fun m ->
      m "Compiling fragment %s to OpenQASM (%d qubits, %d statements)"
        resolved.id num_qubits
        (List.length resolved.body));
  let qreg = "q" in
  let creg = "c" in
  let gate_stmts = List.map resolved.body ~f:(compile_stmt qreg) in
  Log.debug (fun m ->
      m "Generated %d OpenQASM statements" (List.length gate_stmts));
  {
    Ast.version = "3.0";
    includes = [ "stdgates.inc" ];
    stmts =
      [ Ast.QRegDecl (qreg, num_qubits); Ast.CRegDecl (creg, num_qubits) ]
      @ gate_stmts
      @ [ Ast.Measure (qreg, creg) ];
  }
