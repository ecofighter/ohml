open! Base

type iexpr = Int of int

type stmt =
  | QRegDecl of string * int
  | CRegDecl of string * int
  | Gate1 of string * string * iexpr
  | Gate2 of string * string * iexpr * iexpr
  | Gate3 of string * string * iexpr * iexpr * iexpr
  | Measure of string * string

type program = { version : string; includes : string list; stmts : stmt list }

let string_of_iexpr = function Int n -> Int.to_string n

let string_of_stmt = function
  | QRegDecl (name, size) -> Printf.sprintf "qubit[%d] %s;" size name
  | CRegDecl (name, size) -> Printf.sprintf "bit[%d] %s;" size name
  | Gate1 (gate, qreg, idx) ->
      Printf.sprintf "%s %s[%s];" gate qreg (string_of_iexpr idx)
  | Gate2 (gate, qreg, idx1, idx2) ->
      Printf.sprintf "%s %s[%s], %s[%s];" gate qreg (string_of_iexpr idx1) qreg
        (string_of_iexpr idx2)
  | Gate3 (gate, qreg, idx1, idx2, idx3) ->
      Printf.sprintf "%s %s[%s], %s[%s], %s[%s];" gate qreg
        (string_of_iexpr idx1) qreg (string_of_iexpr idx2) qreg
        (string_of_iexpr idx3)
  | Measure (qreg, creg) -> Printf.sprintf "%s = measure %s;" creg qreg

let string_of_program prog =
  let header = Printf.sprintf "OPENQASM %s;" prog.version in
  let includes =
    List.map prog.includes ~f:(fun inc -> Printf.sprintf "include \"%s\";" inc)
  in
  let stmts = List.map prog.stmts ~f:string_of_stmt in
  String.concat ~sep:"\n" ([ header ] @ includes @ [ "" ] @ stmts)
