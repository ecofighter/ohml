(** Core terms: the explicit calculus consumed by every stage after
    {!Syntax.Desugar} (elaboration, ANF, [Eval], the VM).

    Variables are plain names rather than de Bruijn indices or locally nameless
    terms. The engines' naive substitution is sound only because
    {!Rename.uniquify} establishes the Barendregt invariant at the tail of
    elaboration (docs/design/naming-shadowing.md).

    Every [ty : Ty.t option] slot is [None] until {!Typing.Elab.elaborate} fills
    it; literals carry no slot because their type is fixed. Lambda parameters
    always carry an explicit [param_ty]. *)

open! Base

type pattern =
  | PatVar of string
  | PatTuple of pattern list  (** [PatTuple []] is the unit pattern. *)
  | PatWildcard

type gate1 = GateH | GateX | GateY | GateZ
type gate2 = GateCNOT | GateSWAP
type gate3 = GateToffoli

(** Typing:
    - Arithmetic ([Add], [Sub], [Mul], [Div], [Mod]): [Int -> Int -> Int]
    - Comparison ([Eq], [Lt], [Le], [Gt], [Ge]): [Int -> Int -> Bool]
    - Logical ([And], [Or]): [Bool -> Bool -> Bool]

    [Div] and [Mod] raise [Errors.Runtime_error Errors.Division_by_zero] on a
    zero divisor. *)
type binop = Add | Sub | Mul | Div | Mod | Eq | Lt | Le | Gt | Ge | And | Or

val equal_binop : binop -> binop -> bool

type unop = Not | Neg

val equal_unop : unop -> unop -> bool

(** All [Array*] forms are Classical-world only (enforced at elaboration and at
    runtime). *)
type term =
  | Var of { name : string; ty : Ty.t option }
  | Abs of { param : pattern; param_ty : Ty.t; body : term; ty : Ty.t option }
  | App of { func : term; arg : term; ty : Ty.t option }
  | Let of {
      pat : pattern;
      var_ty : Ty.t option;
      value : term;
      body : term;
      ty : Ty.t option;
    }
      (** [let pat (: var_ty)? = value in body]. When present, [var_ty] is
          checked against [value]'s type. Bindings are monomorphic (no
          let-polymorphism). *)
  | LetRec of {
      var : string;
      var_ty : Ty.t option;
      value : term;
      body : term;
      ty : Ty.t option;
    }
      (** [let rec var (: var_ty)? = value in body]. [var] scopes over both
          [value] and [body]. [value] must be a syntactic lambda and [var_ty] a
          function type, which rules out immediate divergence (as OCaml's
          [let rec] does). [var_ty] may be omitted when it can be read off the
          lambda. *)
  | Int of int
  | Bool of bool
  | BinOp of { op : binop; left : term; right : term; ty : Ty.t option }
  | UnOp of { op : unop; arg : term; ty : Ty.t option }
  | If of {
      cond : term;
      then_branch : term;
      else_branch : term;
      ty : Ty.t option;
    }
  | ArrayNew of { size : term; init : term; ty : Ty.t option }
      (** [array_new size init]. Raises [Errors.Runtime_error] if [size] is
          negative. *)
  | ArrayGet of { arr : term; idx : term; ty : Ty.t option }
      (** [array_get idx arr]: [idx] is evaluated before [arr] (source order,
          which ANF must preserve). Raises [Errors.Runtime_error] if [idx] is
          out of bounds. *)
  | ArraySet of { arr : term; idx : term; value : term; ty : Ty.t option }
      (** [array_set idx value arr]: evaluated in that source order. A
          functional update: returns a fresh array and leaves [arr] unchanged.
          Raises [Errors.Runtime_error] if [idx] is out of bounds. *)
  | ArrayLength of { arr : term; ty : Ty.t option }
  | ArrayLit of { elements : term list; ty : Ty.t option }
      (** An empty literal needs an [Ascribe]: its element type cannot be
          inferred. *)
  | LetInit of {
      trans_var : string;
      var : string;
      var_ty : Ty.t option;
      init_state : term;
      capturing : string list option;
      body : term;
      ty : Ty.t option;
    }
      (** Classical -> Quantum crossing (state preparation) at [trans_var].
          [init_state] is an [Array Bool] evaluated classically; its runtime
          length fixes the register size. [var : Qubits] and [body] runs in the
          Quantum world. Evaluation seeds a gate-accumulating residual instead
          of simulating (docs/design/quantum-ir.md).

          [capturing = None] means the capture set is inferred at elaboration
          ([Typing.Predicates.infer_capturing]); captured variables must be
          quantum-capturable ([Typing.Predicates.is_quantum_capturable_type]).
      *)
  | LetMeas of {
      trans_var : string;
      var : string;
      var_ty : Ty.t option;
      quantum_val : term;
      capturing : string list option;
      body : term;
      ty : Ty.t option;
    }
      (** Quantum -> Classical crossing (measurement) at [trans_var]. The
          register's accumulated residual is dispatched to the backend; [var]
          binds the outcome as [Array Bool] and [body] runs in the Classical
          world.

          [capturing = None] means the capture set is inferred at elaboration;
          captured variables must be classically-capturable
          ([Typing.Predicates.is_classically_capturable_type]). *)
  | Quote of {
      trans_var : string;
      capturing : string list option;
      body : term;
      ty : Ty.t option;
    }
      (** Tsukada & Igarashi's λ⊳ quote (◮) at [trans_var]: suspends [body] one
          stage deeper, yielding [⊳α T] without evaluating [body]. Captured
          variables persist across the stage boundary and must be capturable
          into the entered world (docs/design/persistability-capturing.md). *)
  | Unquote of { trans_var : string; code : term; ty : Ty.t option }
      (** Tsukada & Igarashi's λ⊳ unquote (◭): splices [code : ⊳α T], giving
          [T]. Well-typed only when the current stage ends with [α]. *)
  | Gate1 of { gate : gate1; target : term; state : term; ty : Ty.t option }
      (** [G target state]. The register comes last so a partial application
          such as [H 0] is a [Qubits -> Qubits] function. Raises
          [Errors.Runtime_error] if [target] is out of bounds. *)
  | Gate2 of {
      gate : gate2;
      control : term;
      target : term;
      state : term;
      ty : Ty.t option;
    }
      (** [G control target state] (register last, as for [Gate1]). Raises
          [Errors.Runtime_error] unless the register has at least 2 qubits, both
          indices are in bounds, and [control <> target]. *)
  | Gate3 of {
      gate : gate3;
      control1 : term;
      control2 : term;
      target : term;
      state : term;
      ty : Ty.t option;
    }
      (** [G control1 control2 target state] (register last). Raises
          [Errors.Runtime_error] unless the register has at least 3 qubits, all
          indices are in bounds, and the three indices are pairwise distinct. *)
  | Tuple of { elements : term list; ty : Ty.t option }
      (** [Tuple {elements = []}] is the unit value. *)
  | TupleProj of { tuple : term; index : int; ty : Ty.t option }
  | ArraySplit of { arr : term; idx : term; ty : Ty.t option }
      (** [array_split idx arr : (Array T, Array T)]: the first [idx] elements
          and the rest. [idx] is evaluated before [arr]. Raises
          [Errors.Runtime_error] if [idx < 0] or [idx > length]. *)
  | ArrayMerge of { arr1 : term; arr2 : term; ty : Ty.t option }
  | Ascribe of { expr : term; ascribed_ty : Ty.t; ty : Ty.t option }
      (** [(e : T)]: supplies a type that cannot be inferred (e.g. an empty
          array literal). Erased at runtime. *)
  | TransGen of {
      trans_var : string;
      direction : Ty.Transition.direction;
      body : term;
      ty : Ty.t option;
    }
      (** [gen α@dir in e : ∀α@dir. T]. [DirQ] ranges over Classical -> Quantum
          transitions, [DirC] over Quantum -> Classical. The stage does not
          change under [gen]; crossing a stage boundary is the job of [Quote]'s
          capturing clause. *)
  | TransInst of {
      expr : term;
      trans_seq : Ty.Transition.t list;
      ty : Ty.t option;
    }
      (** [e @[seq]] with [e : ∀α. T] has type [T[seq/α]]; [@[]] instantiates
          with ε. Evaluation substitutes the sequence [[a1; ...; an]] for [α]:
          [Quote α b] becomes [Quote a1 (... (Quote an b))] and [Unquote α c]
          becomes [Unquote an (... (Unquote a1 c))], since unquote inverts
          quote. *)
  | Dispatch of { code : term; ty : Ty.t option }
      (** [dispatch code : R] for [code : ∀α@Classical. ⊳α (⊳[ts] R)], where
          [ts] is a concrete (possibly empty) transition sequence. The
          desugaring of [run]. *)

val string_of_term : term -> string
(** Omits [ty] annotations, so it is for user-facing display, not for inspecting
    elaboration results. *)

val string_of_pattern : pattern -> string
val string_of_gate1 : gate1 -> string
val string_of_gate2 : gate2 -> string
val string_of_gate3 : gate3 -> string
val string_of_binop : binop -> string
val string_of_unop : unop -> string

val is_syntactic_value : term -> bool
(** [true] for [Int], [Bool], [Abs], [Quote], [TransGen], and [ArrayLit] /
    [Tuple] whose elements are all syntactic values. *)

val alpha_equal_pattern : Alpha.t -> pattern -> pattern -> Alpha.t * bool
(** [alpha_equal_pattern bij p1 p2] compares patterns structurally and returns
    [bij] extended with the correspondences of the variables they bind. *)

val alpha_equal_with_bij : Alpha.t -> term -> term -> bool
(** Like {!alpha_equal}, starting from a bijection already established by the
    caller (e.g. from comparing enclosing patterns). *)

val alpha_equal : term -> term -> bool
(** Alpha-equivalence up to bound term and transition variable names. [ty]
    annotations are ignored; [capturing] clauses are compared as sets since
    their order carries no meaning. *)

val pattern_var_list : pattern -> string list
(** Variables bound by the pattern, left to right. *)

val free_term_vars : term -> Set.M(String).t
(** Variables named in a [capturing] clause ([Some l]) count as free
    occurrences, since they refer to outer bindings; a [None] clause contributes
    only the body's own free variables. The single definition of a Core term's
    free variables, used by [Typing] for capture inference at [None] crossings.
*)
