(** A resolved fragment is a flat gate sequence (concrete integer qubit indices,
    no control flow, no free variables) — the normal form every backend may
    assume. *)

type gate1 = Qir.gate1
type gate2 = Qir.gate2
type gate3 = Qir.gate3

(** Index order is [(target)], [(ctrl, target)], [(ctrl1, ctrl2, target)].

    The trailing [string] is a DEBUG-ONLY qstate-name label, surfaced by
    {!string_of_stmt} for verbose logs; it has no execution semantics. *)
type stmt =
  | Gate1 of gate1 * int * string
  | Gate2 of gate2 * int * int * string
  | Gate3 of gate3 * int * int * int * string

type t = { id : string; input : string; body : stmt list; output : string }
(** [id], [input] and [output] are labels for logs only; executors read just
    [body] (in application order). *)

val string_of_stmt : stmt -> string
val string_of : t -> string
