(** {1 Reference Evaluator}

    The {b semantic specification} of OHML: a transcription, rule by rule and by
    substitution, of the operational semantics of the (TN) specification
    (judgements [F; X ⊢ M ⇓ R], [F; X ⊢_k M ⇑ R] and [F ⊢ u ⤋ R]). Values are
    terms: a function is a λ-term, a code value is the term that the quote
    built, with captured values already substituted in. The register VM
    ([Vm.Machine], the default engine) is checked against it.

    A quote is built when it is reached: its depth-1 escapes are evaluated then,
    once, whether or not the code is ever used; a [gen] body is evaluated once
    when the [gen] is reached. Quantum segments are evaluated by the same rules;
    the gate sequence a register accumulates is sent to the backend at a
    measurement.

    {b Precondition}: the input is an elaborated Core term ({!Typing.Elab}).
    Binder uniqueness is not needed: substitution avoids capture, of term
    variables and of classifiers alike. *)

open! Base

(** {1 Terms}

    The specification's syntax, plus the run-time register. The elaborated Core
    term is mapped onto it by an explicit translation (described at the top of
    the implementation): ascriptions are erased and a [gen]-wrapped
    [let-init]/[let-meas] becomes one crossing node. *)

type array_op =
  | Array_new
  | Array_get
  | Array_set
  | Array_length
  | Array_split
  | Array_merge

type register = {
  frontier : string list;  (** the frontier the register was made at *)
  nqubits : int;
  init : bool array;
  gates : Jit.Quantum_resolved.stmt list;  (** most recent first *)
}

type term =
  | Var of string
  | Int of int
  | Bool of bool
  | Lam of { param : Syntax.Core.pattern; param_ty : Ty.t; body : term }
  | App of term * term
  | Let of { pat : Syntax.Core.pattern; value : term; body : term }
  | LetRec of {
      f : string;
      f_ty : Ty.t option;
      param : Syntax.Core.pattern;
      param_ty : Ty.t;
      fbody : term;
      body : term;
    }  (** [let rec f:τ = λparam:σ. fbody in body] *)
  | If of term * term * term
  | BinOp of Syntax.Core.binop * term * term
  | UnOp of Syntax.Core.unop * term
  | Tuple of term list
  | Proj of term * int
  | ArrayLit of term list
  | ArrOp of array_op * term list  (** operands in evaluation order *)
  | Gate of Jit.Residual.gate * term list  (** indices, then the register *)
  | Gen of { cls : string; world : Ty.Transition.direction; body : term }
  | Quote of { cls : string; manifest : string list; body : term }
  | Escape of { cls : string; body : term }
  | InsE of term  (** [M @[]] *)
  | InsR of term * Ty.Transition.t  (** [M @[β]] *)
  | Init of crossing  (** [init γ. x = M1 [ȳ] in M2] *)
  | Meas of crossing  (** [meas δ. x = M1 [ȳ] in M2] *)
  | Dispatch of term
  | Reg of register

and crossing = {
  cls : string;
  var : string;
  rhs : term;
  manifest : string list;
  body : term;
}

exception Wrong of string
(** A stuck state ([wrong]): no rule applies. No well-typed program reaches one,
    so it signals a bug in the type checker or in this module. Distinct from a
    legitimate run-time error ([err]: division by zero, an array index or size
    out of range, a gate index out of range or repeated), which is raised as
    [Errors.Runtime_error]. *)

val of_core : Syntax.Core.term -> term
(** @raise Wrong on a Core shape the specification has no counterpart for. *)

val to_core : term -> Syntax.Core.term
(** For display and comparison. A crossing becomes the [gen]-wrapped
    [let-init]/[let-meas] again; annotations erased by {!of_core} are absent. *)

val is_value : term -> bool
(** The specification's value grammar. *)

val is_code : int -> term -> bool
(** [is_code k m]: [m] is code of depth [k] (no escape back to the level of its
    quote). *)

val run : ?backend:Jit.Backend.t -> term -> term
(** Evaluates a closed term at the top-level frontier ([F = ε], [X = ∅]).
    [?backend] (default {!Jit.Backend.Internal}) executes each job.
    @raise Errors.Runtime_error on [err]
    @raise Wrong on [wrong] *)

(** {1 Values} *)

(** A final value, with data exposed as OCaml values. Functions and code values
    keep their term. *)
type value =
  | VInt of int
  | VBool of bool
  | VArray of value array
  | VTuple of value list  (** [VTuple []] is unit. *)
  | VFun of term  (** a λ-term *)
  | VCode of term  (** [Λα.v], [▶α[] c], or an [init]/[meas] value *)

type env = value Map.M(String).t
(** Values for free variables of the evaluated term, substituted before
    evaluation. *)

val empty_env : env

val eval : ?backend:Jit.Backend.t -> env -> Syntax.Core.term -> value
(** [eval env m] maps [m] with {!of_core}, substitutes [env], and {!run}s it.
    @raise Errors.Runtime_error on [err]
    @raise Wrong on [wrong] *)

val value_to_term : value -> Syntax.Core.term
(** [to_core] of the value's term. *)

val string_of_value : value -> string
(** Data print as before (["[true; false]"], ["(1, 2)"], ["()"]); functions and
    code values print their term. *)

val alpha_equal_value : value -> value -> bool
(** Data compared structurally; functions and code values by
    {!Syntax.Code_alpha.equivalent} of their terms, with free names compared
    exactly. *)
