(** Surface syntax: the parser-facing AST, lowered to {!Syntax.Core} by
    {!Syntax.Desugar.desugar}.

    It has no [ty] slots (meaningless before elaboration) and no
    [LetInit]/[LetMeas]/[Dispatch]: those exist only as the desugaring of the
    [region]/[run] sugar, so users write crossings through region statements. It
    reuses {!Syntax.Core}'s leaf types (patterns, gates, operators). *)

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
      (** [gen q@Quantum { e }]. The direction is written explicitly, not
          inferred from the classifier name. *)
  | Quote of { trans_var : string; capturing : string list; body : term }
      (** [quote q capturing (x, y) { e }]. An omitted clause is [[]] (capture
          nothing), not "infer" as in region statements. *)
  | Unquote of { trans_var : string; code : term }
  | Run of { code : term }
      (** [run t] / [run { ... }]; desugars to [Dispatch]. *)
  | Region of { stmts : region_stmt list; result : term }
      (** [region { s1; s2; ...; result }]; desugars to
          [gen c@Classical { quote c { ... } }] with the capture set inferred.
      *)

and region_stmt =
  | RInit of { var : string; init : term; capturing : string list option }
      (** [init x = e capturing (...)]: Classical->Quantum crossing.
          [capturing = None] means infer the capture set. *)
  | RMeas of { var : string; meas : term; capturing : string list option }
      (** [meas x = e capturing (...)]: Quantum->Classical crossing.
          [capturing = None] means infer the capture set. *)
  | RLet of { var : string; value : term }
  | RLetPat of { pat : Core.pattern; value : term }
      (** [(p1, p2, ...) = e]: tuple-pattern binding. The leading [LPAREN] makes
          this first-token-distinct from the [IDENT]-headed [RLet]/[RSplice]. *)
  | RSplice of { var : string; circuit : term; reg : term }
      (** [x = splice circuit reg]; desugars to [let x = (circuit @[]) reg]. *)
