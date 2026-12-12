(** Bijection between bound variable names of two terms being compared for
    alpha-equivalence. Both directions are tracked so that two distinct binders
    cannot map to the same name. Separate namespaces:
    - Term variables (bound by Abs, Let, LetRec, etc.)
    - Transition variables (bound by TransGen and TForallTrans) *)

open! Base

type t

val empty : t

val extend_term : left:string -> right:string -> t -> t option
(** Returns [None] if this would break the bijection (left already maps to a
    different right, or right is already mapped from a different left). *)

val extend_trans : left:string -> right:string -> t -> t option
(** [extend_trans ~left ~right bij] extends the bijection with a new transition
    variable correspondence. Returns [None] on conflict. *)

val check_term : left:string -> right:string -> t -> bool
(** [check_term ~left ~right bij] returns true if:
    - [left] is bound in bij and maps to [right], OR
    - [left] is free (not in bij) and [left = right] (free vars must match) *)

val check_trans : left:string -> right:string -> t -> bool
(** [check_trans ~left ~right bij] returns true if:
    - [left] is bound in bij and maps to [right], OR
    - [left] is free and [left = right] *)
