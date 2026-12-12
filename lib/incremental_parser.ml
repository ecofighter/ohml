module I = Parser.MenhirInterpreter

type parse_result =
  | Complete of Syntax.Surface.term
  | Incomplete
  | Error of string

(* Whether the lexer has produced EOF: a syntax error after EOF means the input
   is a prefix of a valid program (Incomplete), before EOF a real error. *)
type loop_state = { mutable saw_eof : bool }

let rec loop state lexbuf (checkpoint : Syntax.Surface.term I.checkpoint) =
  match checkpoint with
  | I.InputNeeded _env ->
      begin try
        let token = Lexer.token lexbuf in
        let startp = lexbuf.Lexing.lex_start_p in
        let endp = lexbuf.Lexing.lex_curr_p in
        if token = Parser.EOF then state.saw_eof <- true;
        loop state lexbuf (I.offer checkpoint (token, startp, endp))
      with Lexer.Lexical_error msg ->
        (* An unclosed comment can still be closed on a later line. *)
        if String.equal msg "Unterminated comment" then Incomplete
        else Error ("Lexical error: " ^ msg)
      end
  | I.Shifting _ | I.AboutToReduce _ -> loop state lexbuf (I.resume checkpoint)
  | I.HandlingError _env ->
      if state.saw_eof then Incomplete
      else
        let pos = lexbuf.Lexing.lex_curr_p in
        Error
          (Printf.sprintf "Parse error at line %d, column %d" pos.pos_lnum
             (pos.pos_cnum - pos.pos_bol))
  | I.Accepted term -> Complete term
  | I.Rejected ->
      (* Unreachable: [loop] returns at the first HandlingError, before Menhir
         can reach Rejected. *)
      Error "Parse error: input rejected"

let parse_incremental input =
  let lexbuf = Lexing.from_string input in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = ""; pos_lnum = 1 };
  let state = { saw_eof = false } in
  let initial_checkpoint = Parser.Incremental.prog lexbuf.lex_curr_p in
  loop state lexbuf initial_checkpoint
