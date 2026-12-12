(** Shared classical primitive evaluator.

    The single source of truth for the semantics of [Core.binop] / [Core.unop]
    over int/bool primitives, shared by [Semantics.Eval] and the VM so the two
    engines cannot disagree on arithmetic, comparison, or logical results.

    Division/modulo by zero raises
    [Errors.Runtime_error Errors.Division_by_zero] consistently across all
    callers. *)

type prim = PInt of int | PBool of bool

val apply_binop : Core.binop -> prim -> prim -> prim
(** @raise Errors.Runtime_error
      [Errors.Division_by_zero] for [Div]/[Mod] by zero, or
      [Errors.Type_mismatch] if operand prim-kinds do not match [op]. *)

val apply_unop : Core.unop -> prim -> prim
(** @raise Errors.Runtime_error [Errors.Type_mismatch] on kind mismatch. *)
