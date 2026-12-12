open! Base

type t =
  | VInt of int
  | VBool of bool
  | VArray of t array
  | VTuple of t list
  | VClosure of { block : Instr.block; captured : t array }
  | VRecClosure of { block : Instr.block; mutable captured : t array }
  | VLam of { param : Syntax.Core.pattern; body : Syntax.Core.term; env : env }
  | VQubits of {
      frontier : int;
      nqubits : int;
      init : bool array;
      gates : Jit.Quantum_resolved.stmt list;
    }
  | VSym of string
  | VCode of { cls : string; code : code }
  | VInit of { cls : string; var : string; init : bool array; code : code }
  | VMeas of { cls : string; var : string; reg : t; code : code }
  | VGen of { trans_var : string; dir : Ty.Transition.direction; value : t }

and env = t Map.M(String).t

and code = {
  tm : Syntax.Core.term;
  lits : t Map.M(String).t;
  mutable translation : Instr.block option;
}

exception Wrong of string

let wrong fmt = Printf.ksprintf (fun s -> raise (Wrong s)) fmt

let rec to_string = function
  | VInt n -> Int.to_string n
  | VBool b -> Bool.to_string b
  | VArray a ->
      let elems = Array.to_list a |> List.map ~f:to_string in
      "[" ^ String.concat ~sep:"; " elems ^ "]"
  | VTuple [] -> "()"
  | VTuple vs -> "(" ^ String.concat ~sep:", " (List.map vs ~f:to_string) ^ ")"
  | VClosure _ -> "<closure>"
  | VRecClosure _ -> "<rec-closure>"
  | VLam _ -> "<fun>"
  | VQubits { nqubits; gates; _ } ->
      Printf.sprintf "<qubits %d, %d gates>" nqubits (List.length gates)
  | VSym x -> "<symbol " ^ x ^ ">"
  | VCode { cls; code } ->
      Printf.sprintf "<code %s: %s>" cls (Syntax.Core.string_of_term code.tm)
  | VInit { cls; var; code; _ } ->
      Printf.sprintf "<init %s. %s in %s>" cls var
        (Syntax.Core.string_of_term code.tm)
  | VMeas { cls; var; code; _ } ->
      Printf.sprintf "<meas %s. %s in %s>" cls var
        (Syntax.Core.string_of_term code.tm)
  | VGen { trans_var; value; _ } ->
      Printf.sprintf "<gen %s. %s>" trans_var (to_string value)
