let reporter () =
  let report src level ~over k msgf =
    let k _ =
      over ();
      k ()
    in
    msgf @@ fun ?header:_ ?tags:_ fmt ->
    let src_name = Logs.Src.name src in
    (* The CLI's own messages go unprefixed; library sources (e.g. jit.backend)
       are tagged so verbose output is attributable. *)
    let prefix =
      if String.equal src_name "application" then "" else "[" ^ src_name ^ "] "
    in
    ignore level;
    Format.kfprintf k Format.err_formatter ("%s@[" ^^ fmt ^^ "@]@.") prefix
  in
  { Logs.report }

let setup ~verbose =
  Fmt_tty.setup_std_outputs ();
  Logs.set_reporter (reporter ());
  Logs.set_level (Some (if verbose then Logs.Debug else Logs.Warning))
