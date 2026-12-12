open! Base

val run : ?backend:Jit.Backend.t -> Syntax.Core.term -> Value.t
(** Compile and run an elaborated (uniquified + ANF) Core term on the register
    VM. [?backend] (default {!Jit.Backend.Internal}) executes the residual at
    each [let-meas], as in {!Semantics.Eval.eval}. *)

type stats = {
  live_blocks : int;
      (** blocks made by the run (the program's and those of code values
          translated on opening) and not yet collected at its end, after a full
          major collection, counted while the program and the result are still
          held *)
  translations : int;  (** code values translated to blocks on opening *)
}

val run_with_stats :
  ?backend:Jit.Backend.t -> Syntax.Core.term -> Value.t * stats
(** {!run}, also reporting {!stats}. For tests: it forces a full collection. *)
