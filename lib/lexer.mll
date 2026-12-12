{
open Parser

(* The message "Unterminated comment" is matched verbatim by
   [Incremental_parser] to classify REPL input as incomplete. *)
exception Lexical_error of string
}

let whitespace = [' ' '\t' '\r' '\n']+
let digit = ['0'-'9']
(* No negative literals: "-" is always MINUS and [-n] parses as unary
   negation, so "x-1" is a subtraction rather than the application [x (-1)]. *)
let integer = digit+
let lowercase = ['a'-'z']
let uppercase = ['A'-'Z']
let letter = lowercase | uppercase
let ident = (lowercase | '_') (letter | digit | '_')*

rule token = parse
  | whitespace      { token lexbuf }
  | "(*"            { comment lexbuf; token lexbuf }

  (* Keywords (and "_") must precede [ident]: on equal-length matches ocamllex
     picks the earliest rule. *)
  | "capturing"     { CAPTURING }
  | "let"           { LET }
  | "rec"           { REC }
  | "in"            { IN }
  | "if"            { IF }
  | "then"          { THEN }
  | "else"          { ELSE }
  | "true"          { TRUE }
  | "false"         { FALSE }
  | "fn"            { FN }
  | "gen"           { GEN }
  | "forall"        { FORALL }
  | "xforall"       { XFORALL }
  | "quote"         { QUOTE }
  | "unquote"       { UNQUOTE }
  | "Quantum"       { QUANTUM }
  | "Classical"     { CLASSICAL }
  | "Int"           { INT_TYPE }
  | "Bool"          { BOOL_TYPE }
  | "Array"         { ARRAY_TYPE }
  | "Code"          { CODE }
  | "Qubits"        { QUBITS }
  | "array_new"     { ARRAY_NEW }
  | "array_get"     { ARRAY_GET }
  | "array_set"     { ARRAY_SET }
  | "array_length"  { ARRAY_LENGTH }
  | "array_split"   { ARRAY_SPLIT }
  | "array_merge"   { ARRAY_MERGE }
  | "Unit"          { UNIT_TYPE }
  | "not"           { NOT }
  | "region"        { REGION }
  | "run"           { RUN }
  | "init"          { INIT }
  | "meas"          { MEAS }
  | "splice"        { SPLICE }

  | "H"             { GATE_H }
  | "X"             { GATE_X }
  | "Y"             { GATE_Y }
  | "Z"             { GATE_Z }
  | "CNOT"          { GATE_CNOT }
  | "SWAP"          { GATE_SWAP }
  | "Toffoli"       { GATE_TOFFOLI }

  | "+"             { PLUS }
  | "-"             { MINUS }
  | "*"             { TIMES }
  | "/"             { DIV }
  | "%"             { MOD }
  | "="             { EQ }
  | "<"             { LT }
  | "<="            { LE }
  | ">"             { GT }
  | ">="            { GE }
  | "&&"            { AND }
  | "||"            { OR }

  | "("             { LPAREN }
  | ")"             { RPAREN }
  | "@["            { AT_LBRACKET }
  | "@"             { AT }
  | "["             { LBRACKET }
  | "]"             { RBRACKET }
  | ";"             { SEMICOLON }
  | ","             { COMMA }
  | ":"             { COLON }
  | "->"            { ARROW }
  | "."             { DOT }
  | "{"             { LBRACE }
  | "}"             { RBRACE }

  | integer as n    { INT (int_of_string n) }
  | "_"             { UNDERSCORE }
  | ident as id     { IDENT id }

  | eof             { EOF }
  | _ as c          { raise (Lexical_error (Printf.sprintf "Unexpected character: %c" c)) }

(* Skips a (possibly nested) comment body up to and including its matching
   close; the caller resumes tokenizing. *)
and comment = parse
  | "*)"            { () }
  | "(*"            { comment lexbuf; comment lexbuf }
  | eof             { raise (Lexical_error "Unterminated comment") }
  | _               { comment lexbuf }
