open! Base

type prim = PInt of int | PBool of bool

let type_error expected =
  raise
    (Errors.Runtime_error
       (Errors.Type_mismatch { expected; got = "mismatched operands" }))

let apply_binop (op : Core.binop) (a : prim) (b : prim) : prim =
  match (op, a, b) with
  | Core.Add, PInt n1, PInt n2 -> PInt (n1 + n2)
  | Core.Sub, PInt n1, PInt n2 -> PInt (n1 - n2)
  | Core.Mul, PInt n1, PInt n2 -> PInt (n1 * n2)
  | Core.Div, PInt _, PInt 0 ->
      raise (Errors.Runtime_error Errors.Division_by_zero)
  | Core.Div, PInt n1, PInt n2 -> PInt (n1 / n2)
  | Core.Mod, PInt _, PInt 0 ->
      raise (Errors.Runtime_error Errors.Division_by_zero)
  | Core.Mod, PInt n1, PInt n2 -> PInt (Int.rem n1 n2)
  | Core.Eq, PInt n1, PInt n2 -> PBool (n1 = n2)
  | Core.Eq, PBool b1, PBool b2 -> PBool (Bool.equal b1 b2)
  | Core.Lt, PInt n1, PInt n2 -> PBool (n1 < n2)
  | Core.Le, PInt n1, PInt n2 -> PBool (n1 <= n2)
  | Core.Gt, PInt n1, PInt n2 -> PBool (n1 > n2)
  | Core.Ge, PInt n1, PInt n2 -> PBool (n1 >= n2)
  | Core.And, PBool b1, PBool b2 -> PBool (b1 && b2)
  | Core.Or, PBool b1, PBool b2 -> PBool (b1 || b2)
  | (Core.Add | Core.Sub | Core.Mul | Core.Div | Core.Mod), _, _ ->
      type_error "Int, Int"
  | (Core.Eq | Core.Lt | Core.Le | Core.Gt | Core.Ge), _, _ ->
      type_error "Int, Int"
  | (Core.And | Core.Or), _, _ -> type_error "Bool, Bool"

let apply_unop (op : Core.unop) (a : prim) : prim =
  match (op, a) with
  | Core.Not, PBool b -> PBool (not b)
  | Core.Not, _ -> type_error "Bool"
  | Core.Neg, PInt n -> PInt (-n)
  | Core.Neg, _ -> type_error "Int"
