open! Base

type qubits = {
  nqubits : int;
  init : bool array;
  gates : Quantum_resolved.stmt list;
}

let fail err = raise (Errors.Runtime_error err)
let invalid msg = fail (Errors.Invalid_gate_arguments msg)

let qir_gate1 = function
  | Syntax.Core.GateH -> Qir.GateH
  | Syntax.Core.GateX -> Qir.GateX
  | Syntax.Core.GateY -> Qir.GateY
  | Syntax.Core.GateZ -> Qir.GateZ

let qir_gate2 = function
  | Syntax.Core.GateCNOT -> Qir.GateCNOT
  | Syntax.Core.GateSWAP -> Qir.GateSWAP

let qir_gate3 = function Syntax.Core.GateToffoli -> Qir.GateToffoli

let check_in_range label idx n =
  if idx < 0 || idx >= n then
    invalid
      (Printf.sprintf "Gate %s index %d out of bounds [0, %d)" label idx n)

let check_distinct gate name1 name2 a b =
  if a = b then
    invalid
      (Printf.sprintf "%s %s and %s must be different qubits (both %d)" gate
         name1 name2 a)

type gate =
  | One of Syntax.Core.gate1
  | Two of Syntax.Core.gate2
  | Three of Syntax.Core.gate3

let ok gate ~nqubits:n indices =
  match (gate, indices) with
  | One _, [ i ] -> check_in_range "target" i n
  | Two _, [ c; t ] ->
      if n < 2 then
        invalid
          (Printf.sprintf "Two-qubit gate requires at least 2 qubits, got %d" n);
      check_in_range "control" c n;
      check_in_range "target" t n;
      check_distinct "Gate2" "control" "target" c t
  | Three _, [ c1; c2; t ] ->
      if n < 3 then
        invalid
          (Printf.sprintf "Three-qubit gate requires at least 3 qubits, got %d"
             n);
      check_in_range "control1" c1 n;
      check_in_range "control2" c2 n;
      check_in_range "target" t n;
      check_distinct "Gate3" "control1" "control2" c1 c2;
      check_distinct "Gate3" "control1" "target" c1 t;
      check_distinct "Gate3" "control2" "target" c2 t
  | _ -> Base.invalid_arg "Residual.ok: wrong number of indices for the gate"

(* Operand order matches the internal executor: (gate, ctrl, target) and
   (gate, ctrl1, ctrl2, target). Toffoli's controls are symmetric, so their
   order is immaterial. *)
let stmt gate indices : Quantum_resolved.stmt =
  match (gate, indices) with
  | One g, [ i ] -> Quantum_resolved.Gate1 (qir_gate1 g, i, "")
  | Two g, [ c; t ] -> Quantum_resolved.Gate2 (qir_gate2 g, c, t, "")
  | Three g, [ c1; c2; t ] -> Quantum_resolved.Gate3 (qir_gate3 g, c1, c2, t, "")
  | _ -> Base.invalid_arg "Residual.stmt: wrong number of indices for the gate"

let measure backend { nqubits = _; init; gates } =
  let resolved : Quantum_resolved.t =
    {
      id = Fresh.fresh "frag";
      input = "q";
      body = List.rev gates;
      output = "q";
    }
  in
  Backend.execute backend resolved ~init
