(** Distinguishes complete, incomplete (needs another line), and erroneous input
    so the REPL knows when to prompt for continuation. *)

type parse_result =
  | Complete of Syntax.Surface.term
  | Incomplete
      (** A syntax error only at EOF, or an unterminated comment: more lines may
          complete it. *)
  | Error of string

val parse_incremental : string -> parse_result
(** Examples:
    - ["42"] returns [Complete (Int 42)]
    - ["let x = 1 in"] returns [Incomplete]
    - ["let let"] returns [Error "..."] *)
