(** The subset of OpenQASM 3.0 needed to emit a resolved fragment. *)

type iexpr = Int of int

type stmt =
  | QRegDecl of string * int  (** qubit[n] name; *)
  | CRegDecl of string * int  (** bit[n] name; *)
  | Gate1 of string * string * iexpr  (** gate qreg[idx]; *)
  | Gate2 of string * string * iexpr * iexpr
      (** gate qreg[idx1], qreg[idx2]; *)
  | Gate3 of string * string * iexpr * iexpr * iexpr
      (** gate qreg[idx1], qreg[idx2], qreg[idx3]; *)
  | Measure of string * string  (** creg = measure qreg; *)

type program = {
  version : string;  (** OpenQASM version, e.g., "3.0" *)
  includes : string list;  (** Include files, e.g., ["stdgates.inc"] *)
  stmts : stmt list;
}

val string_of_program : program -> string
