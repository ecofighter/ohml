open! Base

val compile : Syntax.Core.term -> Instr.program
(** Compile an elaborated (uniquified + ANF) Core term into a slot-resolved
    program; closures refer to their blocks directly. A quote, or a crossing's
    continuation, becomes a template that is assembled into a code value when it
    is reached; code values are compiled when they are opened ({!translate}). *)

val translate :
  params:string list -> lits:string list -> Syntax.Core.term -> Instr.block
(** The block of a code value's term, run when the code is opened: [params] (a
    crossing's variable) take the first slots, the literal names the next ones.
    Raises {!Value.Wrong} if another name is free in the term. *)
