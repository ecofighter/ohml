open! Base

(** Building code values: the VM's (E-Quote), (E-Init) and (E-Meas), and the
    build judgement under them, by assembling a compiled {!Instr.template}.

    The VM has no substitution, so it keeps code apart from its free names by
    naming: every binder of a template gets a fresh name each time the template
    is built, and the captured values that are not integers or booleans go to a
    literal table under names of their own. *)

(** A code value: a term and its literal table ({!Value.code}). *)
module Code : sig
  type t = Value.code = {
    tm : Syntax.Core.term;
    lits : Value.t Map.M(String).t;
    mutable translation : Instr.block option;
  }
end

val pattern_vars : Syntax.Core.pattern -> string list
(** The variables of a pattern, left to right: the order in which the compiler
    and {!assemble} give a pattern's binders their fresh names. *)

val strip_ascription : Syntax.Core.term -> Syntax.Core.term

val fresh_symbol : string -> string
(** A fresh name for one build of a binder named [stem] (or [stem~vN]):
    [stem~vM]. *)

(** {1 Build}

    Both functions below are the build judgement at depth 1 over one walk of the
    term: binders take fresh names of this build, depth-1 escapes are replaced
    by the code values they evaluate to ((B-Esc1)), deeper escapes are kept and
    their bodies built one level down ((B-EscS)), and free variables are
    replaced by what the environment holds for them: an integer or boolean
    constant, the symbolic name of an enclosing build's binder ([VSym]), or a
    literal. Raises {!Value.Wrong} if an escape's value is not code or a
    captured value cannot be a literal (a literal holds no symbolic variable, no
    register and no function, and its code is closed). *)

val build :
  escape:(Value.env -> Syntax.Core.term -> Value.t) ->
  Value.env ->
  Syntax.Core.term ->
  Code.t
(** [build ~escape env body]: the build of [body] in [env], for the quantum
    segment evaluator. Binder names are made as the walk enters the binders;
    [escape env' m] evaluates the body [m] of each depth-1 escape, in build
    order, in the environment [env'] at the escape (where the binders entered so
    far stand for their fresh names). *)

val assemble :
  frame:Value.t array -> ?var:string * string -> Instr.template -> Code.t
(** The build of a compiled template's body, for compiled code. The binders'
    fresh names and the depth-1 escapes' values are already in [frame], made by
    the compiled code in the walk's order; the captured variables are read from
    [frame]. [var] is a crossing's variable and its fresh name. *)
