open! Base
open! Stdio

(* A classical, gate-free, recursion+arithmetic-heavy workload that stresses the
   classical interpreter spine (the Phase 1 target). *)
let workload =
  "let rec fib = fn (n : Int) -> if n < 2 then n else fib (n - 1) + fib (n - \
   2) in fib 30"

let elaborate src =
  let lexbuf = Stdlib.Lexing.from_string src in
  let ast = Ohml.Parser.prog Ohml.Lexer.token lexbuf in
  let t, _, _ =
    Ohml.Typing.Elab.elaborate Ohml.Typing.Context.empty_env
      (Ohml.Syntax.Desugar.desugar ast)
  in
  t

(* Warmup (untimed) then measured iterations; the workload is a self-contained
   recursion, so a handful of samples stabilises the mean. Override the counts
   with env vars to reproduce with a different budget. *)
let int_env name default =
  match Stdlib.Sys.getenv_opt name with
  | Some s -> ( try Stdlib.int_of_string s with _ -> default)
  | None -> default

let warmup = int_env "OHML_BENCH_WARMUP" 3
let iterations = int_env "OHML_BENCH_ITERS" 10

(* Run [f] [warmup] times untimed, then [iterations] times timed; return the
   per-run wall-clock times in seconds. *)
let samples f =
  for _ = 1 to warmup do
    let _ = f () in
    ()
  done;
  Array.init iterations ~f:(fun _ ->
      let t0 = Unix.gettimeofday () in
      let _ = f () in
      Unix.gettimeofday () -. t0)

let mean xs =
  Array.fold xs ~init:0.0 ~f:( +. ) /. Float.of_int (Array.length xs)

let stddev xs =
  let m = mean xs in
  let var =
    Array.fold xs ~init:0.0 ~f:(fun acc x -> acc +. ((x -. m) *. (x -. m)))
    /. Float.of_int (Array.length xs)
  in
  Float.sqrt var

let time label f =
  let xs = samples f in
  printf "%-8s %.3f s +/- %.3f s  (mean of %d runs, %d warmup)\n" label
    (mean xs) (stddev xs) iterations warmup

let () =
  printf "ohml vm_bench  workload=fib30\n";
  printf "OCaml %s  word_size=%d  backend=%s  profile=%s\n"
    Stdlib.Sys.ocaml_version Stdlib.Sys.word_size
    (match Stdlib.Sys.backend_type with
    | Stdlib.Sys.Native -> "native"
    | Stdlib.Sys.Bytecode -> "bytecode"
    | Stdlib.Sys.Other s -> s)
    (Option.value
       (Stdlib.Sys.getenv_opt "DUNE_PROFILE")
       ~default:"unset (run: dune exec --profile release bench/vm_bench.exe)");
  let t = elaborate workload in
  time "eval" (fun () ->
      Ohml.Semantics.Eval.eval Ohml.Semantics.Eval.empty_env t);
  time "vm" (fun () -> Ohml.Vm.Machine.run t)
