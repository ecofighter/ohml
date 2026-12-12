open! Base

type t =
  | Unbound_variable of { name : string }
  | Cross_stage_reference of {
      name : string;
      binding_stage : string;
      use_stage : string;
    }
  | Type_mismatch of { context : string; expected : string; actual : string }
  | World_invalid of { subject : string; world : string }
  | Message of string

exception Type_error of t

let to_string = function
  | Unbound_variable { name } -> Printf.sprintf "Unbound variable: %s" name
  | Cross_stage_reference { name; binding_stage; use_stage } ->
      Printf.sprintf
        "Variable %s bound at stage %s cannot be used at stage %s (cross-stage \
         reference)"
        name binding_stage use_stage
  | Type_mismatch { context; expected; actual } ->
      Printf.sprintf "Type mismatch in %s: expected %s, got %s" context expected
        actual
  | World_invalid { subject; world } ->
      Printf.sprintf "%s is not valid in %s world" subject world
  | Message s -> s
