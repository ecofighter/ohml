(** The VM's evaluator of quantum segments: the part of a region between
    (D-Init) and the measurement that ends it, and anything else evaluated at a
    quantum frontier (an opened quantum code value, an escape of a quote built
    there).

    It evaluates terms, call by value, in an environment of {!Value.t}s, by the
    rules that can apply at a quantum frontier: (E-Val), (E-App), (E-Let),
    (E-Tuple), (E-Proj), (E-Gen), (E-Quote) and the build judgement
    ({!Staging.build}, shared with compiled code), (E-InsE), (E-InsR), (E-Meas)
    and (E-Gate). Anything else is {!Value.Wrong} (Theorem W+). Gates are
    checked by [Jit.Residual.ok]; a failing check is [Errors.Runtime_error]. *)

val new_frontier : unit -> int
(** A quantum frontier not used before, for the register (D-Init) makes. *)

val run : frontier:int -> Value.code -> (string * Value.t) list -> Value.t
(** [run ~frontier code params]: the value of [code]'s term at the quantum
    frontier [frontier], its literals and [params] (a crossing's variable)
    bound. Gates and measurements accept only registers of [frontier] ((w4)). *)
