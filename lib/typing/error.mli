type t =
  | Unbound_variable of { name : string }
  | Cross_stage_reference of {
      name : string;
      binding_stage : string;  (** pre-rendered, e.g. ["[]"] *)
      use_stage : string;  (** pre-rendered, e.g. ["[q1@Q]"] *)
    }
  | Type_mismatch of { context : string; expected : string; actual : string }
  | World_invalid of { subject : string; world : string }
  | Message of string

exception Type_error of t
(** The payload classifies the failure:
    - {!Unbound_variable}: reference to a name not bound in the type environment
    - {!Cross_stage_reference}: a variable used at a stage other than the one it
      was bound at, and not licensed to cross via Δ
    - {!Type_mismatch}: an expected/actual type disagreement in a given context
      (application, operand position, ...)
    - {!World_invalid}: a type or value not valid in the current
      Quantum/Classical world
    - {!Message}: any other type error, carrying the rendered text directly *)

val to_string : t -> string
