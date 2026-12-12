(** World-validity, persistability (capturability), and capturing-inference
    predicates, factored out of the elaboration traversal. See
    docs/design/persistability-capturing.md. *)

val stages_compatible : Ty.Stage.t -> Ty.Stage.t -> bool
(** Exact stage equality: T&I's Var rule allows a variable bound at stage A to
    be used only at stage A. *)

val trans_var_in_context : string -> Context.type_context -> bool
(** Whether [alpha] occurs free in [ctx.env] (in a bound variable's type or
    binding stage): the Gen side condition α ∉ FTV(Γ) ∪ FTV(A). *)

val trans_var_in_stage : string -> Ty.Stage.t -> bool

val is_type_valid_in_world : Ty.t -> Ty.World.t -> bool
(** [TQubits] is Quantum-only, [TArray] Classical-only, a [TTuple] inherits its
    components' restrictions; everything else (including functions and code,
    whose bodies are not inspected) is world-agnostic. *)

val is_quantum_capturable_type : Ty.t -> bool
(** Persistable across a quantum-entering crossing (let-init, quantum quote):
    only [Int], [Bool], and closed, well-formed quantum code
    [forall a@Q. |>_a sigma] (a [∀] quantifier, never [∀×]). *)

val is_code_like : Ty.t -> bool
(** [Int], [Bool], arrays and tuples of code-like types, a [∀] quantifier over a
    code-like type, and any [⊳α τ]. Never a function, [Qubits], or a [∀×]
    quantifier outside a [⊳]. *)

val is_classically_capturable_type : Ty.t -> bool
(** Persistable across a classical-entering crossing (let-meas, classical
    quote): {!is_code_like}, transition-closed and well-formed at a Classical
    stage. A function never persists. *)

val refusal_reason : Ty.t -> default:string -> string
(** The reason given when a value of this type is refused persistence: a [∀×]
    quantifier outside a [⊳] (directly or inside arrays, tuples and [∀]) is
    named as such; otherwise [default], the world's list of what persists. *)

val infer_capturing :
  Context.type_context ->
  entered_world:Ty.World.t ->
  body:Syntax.Core.term ->
  string list
(** The capturing set for a crossing written without one: free term-variables of
    [body] that are bound in [ctx.env] at a prefix of the current stage and
    persistable into [entered_world]. A variable bound at any other stage is out
    of scope for the crossing, which would reject it if it were listed. Globals
    and binders interior to [body] are not captures. The result is sorted, hence
    deterministic. *)

val is_crossing_body : string -> Syntax.Core.term -> bool
(** The single test of whether a TransGen of [trans_var] binds a crossing: its
    body, looking only through [Let] bodies, is the let-init or let-meas of
    [trans_var]. It decides both the classifier kind in the context and the
    quantifier kind ([∀] or [∀×]) of the TransGen's type. *)

val crossing_sites : string -> Syntax.Core.term -> int
(** The number of let-init and let-meas nodes on [trans_var] anywhere in the
    term. *)

val is_ground : Ty.t -> bool
(** Ground types: [Int], [Bool], and arrays and tuples of ground types. A [TVar]
    counts as ground: it is a return-type placeholder of an unannotated
    [let rec], which is elaborated again once the placeholder is resolved. *)
