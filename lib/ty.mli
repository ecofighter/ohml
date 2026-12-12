(** Type expressions for the OHML modal quantum lambda calculus: Tsukada &
    Igarashi's λ▷ specialised to two worlds (Quantum/Classical) with directed
    transitions. Kept separate from {!Syntax} and {!Typing} because both need
    types, which would otherwise create a dependency cycle. *)

open! Base

(** {1 Worlds and Stages} *)

module World : sig
  type t = Quantum | Classical

  include Comparable.S with type t := t

  val string_of_t : t -> string
end

(** Transition variables. Each carries its direction (DirQ: Classical to
    Quantum, DirC: Quantum to Classical), fixed by its binder rather than
    inferred from its name. *)
module Transition : sig
  type direction = DirQ | DirC

  val equal_direction : direction -> direction -> bool

  type t =
    | Var of string * direction option
        (** [None] is a parser-emitted reference whose direction has not yet
            been materialized from its binder (see [Typing.Context.resolve_ty]
            and [Typing.Context.resolve_trans_seq]). *)

  include Comparable.S with type t := t

  val name_of : t -> string

  val direction_of : t -> direction
  (** @raise Invalid_argument
        if the transition is unresolved ([None] direction). *)

  val string_of_direction : direction -> string

  val string_of_t : t -> string
  (** Prints an unresolved transition as [name@?]. *)
end

(** Argument of transition instantiation [e @[seq]]; [[]] is ε, the identity
    (T&I λ▷). *)
module TransitionSeq : sig
  type t = Transition.t list
end

(** A stage is the list of transitions entered so far. Crossings append and
    never pop (a measurement appends a DirC transition), and a quote may push a
    same-world transition, so the world is given by the trailing transition's
    direction (empty stage: Classical), not by stage length. *)
module Stage : sig
  type t = Transition.t list

  val empty : t

  val world_of : t -> World.t
  (** @raise Invalid_argument if the stage holds an unresolved transition. *)

  val can_push : Transition.t -> t -> bool
  (** DirQ is pushable only at the Classical world, DirC only at the Quantum
      world. *)

  val push : Transition.t -> t -> t
  (** @raise Errors.Transition_error if [can_push] fails. *)

  val push_unchecked : Transition.t -> t -> t
  (** No direction check. Quote uses it deliberately: quotation has no
      stage-validity guard of its own, so a quote may push a same-world
      transition (docs/theory/typing-rules-correspondence.md). *)

  val pop : t -> (Transition.t * t) option
  (** Removes the last transition (used by unquote, which checks under the stage
      without its trailing transition). *)

  val string_of : t -> string
end

(** {1 Type Expressions} *)

(** Which binder a transition quantifier comes from. *)
type forall_kind =
  | Quote
      (** [∀α@W. τ]: bound by a [gen] whose classifier is quoted. Opened by
          [@[]] (when τ is [⊳α σ]) or by dispatch in world W, renamed by [@[β]].
      *)
  | Crossing
      (** [∀×γ@W. ⊳γ τ] (surface [xforall]): bound by a [gen] whose body is the
          let-init or let-meas of γ (a region's [init]/[meas]). Opened only by
          dispatch, which enters W; it does not persist. *)

val equal_forall_kind : forall_kind -> forall_kind -> bool

type t =
  | TInt
  | TBool
  | TArray of t  (** Classical-world only. *)
  | TTuple of t list
      (** [TTuple []] is Unit. A tuple is valid in a world iff every component
          is, so e.g. [Int * Array Bool] is Classical-only. *)
  | TQubits
  | TFun of t * t
  | TCode of Transition.t * t
      (** [⊳α T] (T&I λ▷): code produced by [quote α] and consumed by
          [unquote α]. *)
  | TForallTrans of string * Transition.direction * forall_kind * t
      (** [∀α. T]; the direction is fixed by the binder, not inferred from the
          name. Value-level type variables are not supported: transitions are
          the only thing quantified over. *)
  | TCodeSeq of Transition.t list * t
      (** [⊳[t1, ..., tn] τ]: equivalent to nested [TCode] (see
          {!normalize_code_seq}); an empty sequence denotes [τ] itself. *)
  | TVar of int
      (** Placeholder for let-rec return-type inference only; must not survive
          elaboration. *)

(** {1 Type Operations} *)

val string_of : t -> string
(** Used for error messages and REPL display. Compound types in argument
    position are parenthesized; [->] is printed right-associatively. *)

val equal : t -> t -> bool
(** Structural equality, including bound transition-variable names. Use
    {!alpha_equal} when bound names may differ. *)

val normalize_code_seq : t -> t
(** Rewrites every [TCodeSeq] (recursively) into nested [TCode]; an empty
    sequence disappears. *)

val alpha_equal : t -> t -> bool
(** Equality up to renaming of bound transition variables. Distinguishes
    [forall_kind]. *)

val matches_annotation : written:t -> t -> bool
(** Like [alpha_equal], except that a [Quote] quantifier in [written] also
    matches a [Crossing] one in the actual type (never the converse): in a let
    annotation or an ascription, [forall] also matches a crossing layer. *)

val pp : Formatter.t -> t -> unit
(** Prints {!string_of}; for Format-based logging and Alcotest testables. *)

val subst_trans_seq : string -> TransitionSeq.t -> t -> t
(** [subst_trans_seq α seq ty] substitutes the sequence [seq] for the transition
    variable [α] in [ty]: the elimination form of transition polymorphism (T&I
    λ▷). [⊳α T] becomes [⊳a1 (... ⊳an T)], and the empty sequence (ε) makes the
    code type disappear. Capture-avoiding: a binder that occurs free in [seq] is
    renamed with [Fresh.fresh_reserved]. *)

val fresh_tvar : unit -> t
(** A [TVar] with a globally fresh id; let-rec return-type inference only. *)

val compat : t -> t -> bool
(** [compat expected actual]: equality up to alpha, where a [TVar] on either
    side matches anything (let-rec inference placeholders); quantifier kinds
    must agree. Unlike {!alpha_equal}, [TCodeSeq] entries are compared by
    direction only.
    @raise Invalid_argument
      on an unresolved transition inside [TCode] or [TCodeSeq]. *)

val merge : t -> t -> t
(** Merges two {!compat} types, keeping the concrete side wherever one side is a
    [TVar]; binder names and kinds are taken from the first argument. *)

val contains_tvar : t -> bool
(** Used to reject a let-rec whose return type could not be inferred. *)

val free_trans_vars : t -> Set.M(String).t
(** Free transition-variable names; enforces the Gen side condition α ∉ FTV(Γ) ∪
    FTV(A) of T&I λ▷. *)
