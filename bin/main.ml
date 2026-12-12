open! Base
open! Stdio

let parse_from_channel channel =
  let lexbuf = Lexing.from_channel channel in
  Ohml.Parser.prog Ohml.Lexer.token lexbuf

type engine = Eval | Vm

let engine_conv =
  let parse = function
    | "eval" -> Ok Eval
    | "vm" -> Ok Vm
    | s -> Error (`Msg (Printf.sprintf "Unknown engine: %s (use eval|vm)" s))
  in
  let print fmt = function
    | Eval -> Stdlib.Format.fprintf fmt "eval"
    | Vm -> Stdlib.Format.fprintf fmt "vm"
  in
  Cmdliner.Arg.conv (parse, print)

let repl_engine = ref Vm

let jit_backend_conv =
  let parse s =
    try Ok (Ohml.Jit.Backend.parse s) with
    | Ohml.Jit.Backend.Unknown_backend name ->
        Error (`Msg (Printf.sprintf "Unknown backend: %s" name))
    | Ohml.Jit.Backend.Unknown_executor name ->
        Error (`Msg (Printf.sprintf "Unknown executor: %s" name))
  in
  let print fmt backend =
    Stdlib.Format.fprintf fmt "%s" (Ohml.Jit.Backend.string_of backend)
  in
  Cmdliner.Arg.conv (parse, print)

let run_from_channel ~engine ~backend channel =
  let ast = parse_from_channel channel in
  let elaborated, ty, _constraints =
    Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env
      (Ohml.Syntax.Desugar.desugar ast)
  in
  let result_str =
    match engine with
    | Eval ->
        Ohml.Semantics.Eval.string_of_value
          (Ohml.Semantics.Eval.eval ~backend Ohml.Semantics.Eval.empty_env
             elaborated)
    | Vm -> Ohml.Vm.Value.to_string (Ohml.Vm.Machine.run ~backend elaborated)
  in
  let ty_str = Ohml.Ty.string_of ty in
  print_endline (Printf.sprintf "%s : %s" result_str ty_str)

let get_history_path () =
  let xdg = Xdg.create ~env:Stdlib.Sys.getenv_opt () in
  let cache_dir = Xdg.cache_dir xdg in
  let ohml_dir = Stdlib.Filename.concat cache_dir "ohml" in
  Stdlib.Filename.concat ohml_dir "history"

let rec read_multiline acc =
  match LNoise.linenoise "....> " with
  | None -> Error "Incomplete input (use Ctrl-D on main prompt to exit)"
  | Some line -> (
      let new_input = acc ^ "\n" ^ line in
      match Ohml.Incremental_parser.parse_incremental new_input with
      | Ohml.Incremental_parser.Complete term -> Ok term
      | Ohml.Incremental_parser.Incomplete -> read_multiline new_input
      | Ohml.Incremental_parser.Error msg -> Error msg)

let parse_multiline initial_input =
  match Ohml.Incremental_parser.parse_incremental initial_input with
  | Ohml.Incremental_parser.Complete term -> Ok term
  | Ohml.Incremental_parser.Incomplete -> read_multiline initial_input
  | Ohml.Incremental_parser.Error msg -> Error msg

let eval_expr str =
  (* The parser's [expr_to_pattern] reports a malformed tuple pattern via
     [Failure]. *)
  match try parse_multiline str with Failure msg -> Error msg with
  | Ok ast -> (
      try
        let elaborated, ty, _constraints =
          Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env
            (Ohml.Syntax.Desugar.desugar ast)
        in
        let result_str =
          match !repl_engine with
          | Eval ->
              Ohml.Semantics.Eval.string_of_value
                (Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env
                   elaborated)
          | Vm -> Ohml.Vm.Value.to_string (Ohml.Vm.Machine.run elaborated)
        in
        let ty_str = Ohml.Ty.string_of ty in
        Ok (Printf.sprintf "%s : %s" result_str ty_str)
      with
      | Ohml.Typing.Error.Type_error e ->
          Error ("Type error: " ^ Ohml.Typing.Error.to_string e)
      | Ohml.Syntax.Desugar.Desugar_error msg -> Error ("Desugar error: " ^ msg)
      )
  | Error msg -> Error msg

let print_help () =
  print_endline "OHML REPL Commands:";
  print_endline "  :help           - Show this help message";
  print_endline "  :mode           - Show the current evaluation engine";
  print_endline
    "  :engine eval|vm - Switch evaluation engine (vm = default fast VM, eval \
     = oracle)";
  print_endline "  <expr>          - Evaluate expression";
  print_endline "";
  print_endline "Multi-line input:";
  print_endline "  Incomplete expressions prompt for continuation (....>)";
  print_endline "  Press Ctrl-D on continuation to cancel"

let handle_command line =
  let stripped = String.strip line in
  let parts = String.split ~on:' ' stripped in
  match parts with
  | [ ":help" ] ->
      print_help ();
      true
  | [ ":mode" ] ->
      print_endline
        (Printf.sprintf "Current engine: %s"
           (match !repl_engine with Eval -> "eval" | Vm -> "vm"));
      true
  | [ ":engine"; e ] -> (
      match e with
      | "eval" ->
          repl_engine := Eval;
          print_endline "Engine set to eval (reference oracle).";
          true
      | "vm" ->
          repl_engine := Vm;
          print_endline "Engine set to vm (fast register VM).";
          true
      | _ ->
          print_endline "Usage: :engine eval|vm";
          true)
  | _ -> false

(* A well-typed program never gets stuck, so reaching [wrong] is a bug in the
   type checker or in the evaluator, not in the user's program. *)
let internal_error msg =
  "Internal error: the evaluator got stuck (" ^ msg
  ^ "); this is a bug in OHML, not in the program"

let rec repl () =
  match LNoise.linenoise "ohml> " with
  | None -> print_endline "\nGoodbye!"
  | Some line ->
      if String.is_empty (String.strip line) then repl ()
      else (
        LNoise.history_add line |> ignore;
        if handle_command line then repl ()
        else
          match eval_expr line with
          | Ok result ->
              print_endline result;
              repl ()
          | Error msg ->
              print_endline ("Error: " ^ msg);
              repl ()
          | exception Ohml.Errors.Runtime_error err ->
              print_endline
                ("Runtime error: " ^ Ohml.Errors.string_of_runtime_error err);
              repl ()
          | exception (Ohml.Semantics.Eval.Wrong msg | Ohml.Vm.Value.Wrong msg)
            ->
              print_endline (internal_error msg);
              repl ())

let start_repl engine =
  repl_engine := engine;
  print_endline "Type :help for commands, Ctrl+D to exit";
  print_endline "";
  LNoise.history_set ~max_length:100 |> ignore;
  let history_path = get_history_path () in
  let history_dir = Stdlib.Filename.dirname history_path in
  let _ = Stdlib.Sys.command (Printf.sprintf "mkdir -p '%s'" history_dir) in
  (* No history file on first run. *)
  (try LNoise.history_load ~filename:history_path |> ignore with _ -> ());
  repl ();
  LNoise.history_save ~filename:history_path |> ignore

let open_input filename =
  if String.equal filename "-" then In_channel.stdin
  else In_channel.create filename

let run_cmd_impl ~engine backend filename =
  try
    let channel = open_input filename in
    run_from_channel ~engine ~backend channel;
    if not (String.equal filename "-") then In_channel.close channel
  with
  | Sys_error msg ->
      prerr_endline ("Error: " ^ msg);
      Stdlib.exit 1
  | Ohml.Typing.Error.Type_error e ->
      prerr_endline ("Type error: " ^ Ohml.Typing.Error.to_string e);
      Stdlib.exit 1
  | Ohml.Syntax.Desugar.Desugar_error msg ->
      prerr_endline ("Desugar error: " ^ msg);
      Stdlib.exit 1
  | Ohml.Errors.Runtime_error err ->
      prerr_endline ("Runtime error: " ^ Ohml.Errors.string_of_runtime_error err);
      Stdlib.exit 1
  | Ohml.Semantics.Eval.Wrong msg | Ohml.Vm.Value.Wrong msg ->
      prerr_endline (internal_error msg);
      Stdlib.exit 1
  | exn ->
      prerr_endline ("Error: " ^ Stdlib.Printexc.to_string exn);
      Stdlib.exit 1

open Cmdliner

let verbose_flag =
  let doc = "Enable verbose logging output." in
  Arg.(value & flag & info [ "v"; "verbose" ] ~doc)

let jit_backend_arg =
  let doc =
    "JIT backend for quantum execution: internal (default), openqasm, \
     openqasm:aer, openqasm:ibmq"
  in
  Arg.(
    value
    & opt jit_backend_conv Ohml.Jit.Backend.Internal
    & info [ "backend" ] ~doc)

let engine_arg =
  let doc =
    "Execution engine: vm (default, fast register VM) or eval (the reference \
     oracle / semantic spec)."
  in
  Arg.(value & opt engine_conv Vm & info [ "engine" ] ~doc)

let file_arg =
  let doc = "Path to OHML source file, or '-' for stdin" in
  Arg.(required & pos 0 (some string) None & info [] ~docv:"FILE" ~doc)

let run_cmd =
  let doc = "Execute an OHML program" in
  let info = Cmd.info "run" ~doc in
  let run_with_logging verbose engine backend filename =
    Ohml.Log.setup ~verbose;
    run_cmd_impl ~engine backend filename
  in
  Cmd.v info
    Term.(
      const run_with_logging $ verbose_flag $ engine_arg $ jit_backend_arg
      $ file_arg)

let repl_cmd =
  let doc = "Start interactive REPL" in
  let info = Cmd.info "repl" ~doc in
  let repl_with_logging verbose engine =
    Ohml.Log.setup ~verbose;
    start_repl engine
  in
  Cmd.v info Term.(const repl_with_logging $ verbose_flag $ engine_arg)

let main_cmd =
  let doc = "Modal Quantum Lambda Calculus" in
  let info = Cmd.info "ohml" ~doc in
  Cmd.group info [ repl_cmd; run_cmd ]

let () = Stdlib.exit (Cmd.eval main_cmd)
