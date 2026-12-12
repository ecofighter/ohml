(** Logging setup. Messages go to stderr as ["[source] message"]; the
    ["application"] (default) source is unprefixed. *)

val setup : verbose:bool -> unit
(** Initialize logging. Call once at startup. [verbose:true] enables debug
    output, [false] silences all but warnings. *)
