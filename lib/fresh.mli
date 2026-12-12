(** Process-global supply of generated names: classifiers introduced by
    desugaring and by capture-avoiding renaming of types ({!fresh_reserved});
    the ids of the circuits sent to a backend ({!fresh}). *)

val fresh : string -> string
(** [fresh "alpha"] returns ["alpha_0"], ["alpha_1"], ... The suffix counter is
    shared across all bases and is unique within a session (or until {!reset}).
*)

val fresh_reserved : string -> string
(** [fresh_reserved "c"] returns ["c#0"], ["c#1"], ... from the same counter as
    {!fresh}. The lexer cannot produce ['#'] in an identifier, so a reserved
    name never coincides with a name written in the source, and the counter
    keeps reserved names pairwise distinct. A base that is itself reserved keeps
    only its stem (["c#3"] yields ["c#n"]). *)

val reset : unit -> unit
(** For deterministic tests only: names generated before a reset may be
    generated again. *)
