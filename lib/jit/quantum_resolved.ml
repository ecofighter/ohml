open! Base

type gate1 = Qir.gate1
type gate2 = Qir.gate2
type gate3 = Qir.gate3

type stmt =
  | Gate1 of gate1 * int * string
  | Gate2 of gate2 * int * int * string
  | Gate3 of gate3 * int * int * int * string

type t = { id : string; input : string; body : stmt list; output : string }

let string_of_gate1 : gate1 -> string = function
  | Qir.GateH -> "H"
  | Qir.GateX -> "X"
  | Qir.GateY -> "Y"
  | Qir.GateZ -> "Z"

let string_of_gate2 : gate2 -> string = function
  | Qir.GateCNOT -> "CNOT"
  | Qir.GateSWAP -> "SWAP"

let string_of_gate3 : gate3 -> string = function Qir.GateToffoli -> "Toffoli"

let string_of_stmt : stmt -> string = function
  | Gate1 (gate, target, qvar) ->
      Printf.sprintf "%s %s[%d]" (string_of_gate1 gate) qvar target
  | Gate2 (gate, ctrl, target, qvar) ->
      Printf.sprintf "%s %s[%d, %d]" (string_of_gate2 gate) qvar ctrl target
  | Gate3 (gate, ctrl1, ctrl2, target, qvar) ->
      Printf.sprintf "%s %s[%d, %d, %d]" (string_of_gate3 gate) qvar ctrl1 ctrl2
        target

let string_of (frag : t) : string =
  let body_str =
    String.concat ~sep:"\n  " (List.map frag.body ~f:string_of_stmt)
  in
  Printf.sprintf "resolved %s [input: %s] {\n  %s\n  output: %s\n}" frag.id
    frag.input
    (if String.is_empty body_str then "(empty)" else body_str)
    frag.output
