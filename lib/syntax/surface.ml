open! Base

type term =
  | Var of { name : string }
  | Abs of { param : Core.pattern; param_ty : Ty.t; body : term }
  | App of { func : term; arg : term }
  | Let of {
      pat : Core.pattern;
      var_ty : Ty.t option;
      value : term;
      body : term;
    }
  | LetRec of { var : string; var_ty : Ty.t option; value : term; body : term }
  | Int of int
  | Bool of bool
  | BinOp of { op : Core.binop; left : term; right : term }
  | UnOp of { op : Core.unop; arg : term }
  | If of { cond : term; then_branch : term; else_branch : term }
  | ArrayNew of { size : term; init : term }
  | ArrayGet of { arr : term; idx : term }
  | ArraySet of { arr : term; idx : term; value : term }
  | ArrayLength of { arr : term }
  | ArrayLit of { elements : term list }
  | Gate1 of { gate : Core.gate1; target : term; state : term }
  | Gate2 of { gate : Core.gate2; control : term; target : term; state : term }
  | Gate3 of {
      gate : Core.gate3;
      control1 : term;
      control2 : term;
      target : term;
      state : term;
    }
  | Tuple of { elements : term list }
  | TupleProj of { tuple : term; index : int }
  | ArraySplit of { arr : term; idx : term }
  | ArrayMerge of { arr1 : term; arr2 : term }
  | Ascribe of { expr : term; ascribed_ty : Ty.t }
  | TransInst of { expr : term; trans_seq : Ty.Transition.t list }
  | TransGen of {
      trans_var : string;
      direction : Ty.Transition.direction;
      body : term;
    }
  | Quote of { trans_var : string; capturing : string list; body : term }
  | Unquote of { trans_var : string; code : term }
  | Run of { code : term }
  | Region of { stmts : region_stmt list; result : term }

and region_stmt =
  | RInit of { var : string; init : term; capturing : string list option }
  | RMeas of { var : string; meas : term; capturing : string list option }
  | RLet of { var : string; value : term }
  | RLetPat of { pat : Core.pattern; value : term }
  | RSplice of { var : string; circuit : term; reg : term }
