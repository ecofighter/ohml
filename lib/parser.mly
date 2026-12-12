%{
  open Syntax.Core
  open Syntax.Surface

  (* Needed because [region_body] left-factors the shared [LPAREN ... RPAREN]
     prefix of a tuple-pattern statement [(x, y) = e] and a tuple result
     [(x, y)]: the elements are parsed as exprs and reinterpreted here once [=]
     is seen. Non-pattern expressions in binder position are rejected. *)
  let rec expr_to_pattern (e : Syntax.Surface.term) : Syntax.Core.pattern =
    match e with
    | Var {name} -> Syntax.Core.PatVar name
    | Tuple {elements} -> Syntax.Core.PatTuple (List.map expr_to_pattern elements)
    | _ ->
        failwith
          "tuple-pattern binding expects variables or nested tuples on the \
           left of '='"
%}

%token <int> INT
%token <string> IDENT
%token TRUE FALSE
%token LET REC IN IF THEN ELSE FN
%token CAPTURING
%token GEN FORALL XFORALL
%token QUANTUM CLASSICAL
%token QUOTE UNQUOTE
%token LBRACE RBRACE
%token REGION RUN INIT MEAS SPLICE
%token PLUS MINUS TIMES DIV MOD
%token EQ LT LE GT GE AND OR
%token LPAREN RPAREN LBRACKET RBRACKET AT AT_LBRACKET SEMICOLON COMMA COLON
%token ARROW DOT
%token INT_TYPE BOOL_TYPE ARRAY_TYPE CODE UNIT_TYPE QUBITS
%token ARRAY_NEW ARRAY_GET ARRAY_SET ARRAY_LENGTH ARRAY_SPLIT ARRAY_MERGE
%token UNDERSCORE
%token GATE_H GATE_X GATE_Y GATE_Z GATE_CNOT GATE_SWAP GATE_TOFFOLI
%token NOT
%token EOF

%right OR
%right AND
%left EQ LT LE GT GE
%left PLUS MINUS
%left TIMES DIV MOD
%nonassoc UMINUS NOT

%type <Ty.t> type_expr
%type <Ty.t> atomic_type
%type <Syntax.Surface.term> atomic_expr
%type <Syntax.Surface.term> binop_expr
%type <Syntax.Surface.term> expr

%start <Syntax.Surface.term> prog

%%

prog:
  | e = expr EOF { e }
  ;

type_expr:
  | t = tuple_type { t }
  | FORALL alpha = IDENT AT QUANTUM DOT t = type_expr { Ty.TForallTrans (alpha, Ty.Transition.DirQ, Ty.Quote, t) }
  | FORALL alpha = IDENT AT CLASSICAL DOT t = type_expr { Ty.TForallTrans (alpha, Ty.Transition.DirC, Ty.Quote, t) }
  | XFORALL alpha = IDENT AT QUANTUM DOT t = type_expr { Ty.TForallTrans (alpha, Ty.Transition.DirQ, Ty.Crossing, t) }
  | XFORALL alpha = IDENT AT CLASSICAL DOT t = type_expr { Ty.TForallTrans (alpha, Ty.Transition.DirC, Ty.Crossing, t) }
  ;

tuple_type:
  | t = arrow_type { t }
  | t1 = arrow_type TIMES t2 = tuple_type_rest
      { Ty.TTuple (t1 :: t2) }
  ;

tuple_type_rest:
  | t = arrow_type { [t] }
  | t1 = arrow_type TIMES t2 = tuple_type_rest { t1 :: t2 }
  ;

arrow_type:
  | t1 = atomic_type ARROW t2 = arrow_type { Ty.TFun (t1, t2) }
  | t = atomic_type { t }
  ;

atomic_type:
  | INT_TYPE { Ty.TInt }
  | BOOL_TYPE { Ty.TBool }
  | UNIT_TYPE { Ty.TTuple [] }
  | ARRAY_TYPE t = atomic_type { Ty.TArray t }
  | CODE trans = trans_expr t = atomic_type { Ty.TCode (trans, t) }
  | QUBITS { Ty.TQubits }
  | LPAREN t = type_expr RPAREN { t }
  ;

(* Transition references carry only a name; direction is resolved during
   elaboration from the binder (resolve_ty / resolve_trans_seq). *)
trans_expr:
  | id = IDENT { Ty.Transition.Var (id, None) }
  ;

trans_seq:
  | (* empty *) { [] }
  | trans = trans_expr rest = trans_seq { trans :: rest }
  ;

capturing_clause:
  | (* empty *) { [] }
  | CAPTURING LPAREN vars = separated_nonempty_list(COMMA, IDENT) RPAREN { vars }
  ;

pattern:
  | x = IDENT { Syntax.Core.PatVar x }
  | UNDERSCORE { Syntax.Core.PatWildcard }
  | LPAREN RPAREN { Syntax.Core.PatTuple [] }
  | LPAREN p = pattern COMMA ps = separated_nonempty_list(COMMA, pattern) RPAREN
      { Syntax.Core.PatTuple (p :: ps) }
  ;

expr:
  | FN LPAREN p = pattern COLON t = type_expr RPAREN ARROW e = expr
      { Abs {param= p; param_ty= t; body= e} }
  (* The classifier name is a free identifier; its direction comes only from
     the @Quantum/@Classical keyword, never from the name. *)
  | GEN q = IDENT AT QUANTUM LBRACE body = expr RBRACE
      { TransGen {trans_var= q; direction= Ty.Transition.DirQ; body} }
  | GEN c = IDENT AT CLASSICAL LBRACE body = expr RBRACE
      { TransGen {trans_var= c; direction= Ty.Transition.DirC; body} }
  | LET REC x = IDENT COLON t = type_expr EQ e1 = expr IN e2 = expr
      { LetRec {var= x; var_ty= Some t; value= e1; body= e2} }
  | LET REC x = IDENT EQ e1 = expr IN e2 = expr
      { LetRec {var= x; var_ty= None; value= e1; body= e2} }
  | LET p = pattern COLON t = type_expr EQ e1 = expr IN e2 = expr
      { Let {pat= p; var_ty= Some t; value= e1; body= e2} }
  | LET p = pattern EQ e1 = expr IN e2 = expr
      { Let {pat= p; var_ty= None; value= e1; body= e2} }
  | IF e1 = expr THEN e2 = expr ELSE e3 = expr { If {cond= e1; then_branch= e2; else_branch= e3} }
  | e = binop_expr { e }
  ;

binop_expr:
  | e1 = binop_expr PLUS e2 = binop_expr { BinOp {op= Add; left= e1; right= e2} }
  | e1 = binop_expr MINUS e2 = binop_expr { BinOp {op= Sub; left= e1; right= e2} }
  | e1 = binop_expr TIMES e2 = binop_expr { BinOp {op= Mul; left= e1; right= e2} }
  | e1 = binop_expr DIV e2 = binop_expr { BinOp {op= Div; left= e1; right= e2} }
  | e1 = binop_expr MOD e2 = binop_expr { BinOp {op= Mod; left= e1; right= e2} }
  | e1 = binop_expr EQ e2 = binop_expr { BinOp {op= Eq; left= e1; right= e2} }
  | e1 = binop_expr LT e2 = binop_expr { BinOp {op= Lt; left= e1; right= e2} }
  | e1 = binop_expr LE e2 = binop_expr { BinOp {op= Le; left= e1; right= e2} }
  | e1 = binop_expr GT e2 = binop_expr { BinOp {op= Gt; left= e1; right= e2} }
  | e1 = binop_expr GE e2 = binop_expr { BinOp {op= Ge; left= e1; right= e2} }
  | e1 = binop_expr AND e2 = binop_expr { BinOp {op= And; left= e1; right= e2} }
  | e1 = binop_expr OR e2 = binop_expr { BinOp {op= Or; left= e1; right= e2} }
  | MINUS e = binop_expr %prec UMINUS { UnOp {op= Neg; arg= e} }
  | NOT e = binop_expr %prec NOT { UnOp {op= Not; arg= e} }
  | e = app_expr { e }
  ;

app_expr:
  | e1 = app_expr e2 = proj_expr { App {func= e1; arg= e2} }
  | e = app_expr AT_LBRACKET seq = trans_seq RBRACKET
      { TransInst {expr= e; trans_seq= seq} }
  (* The operand is a [proj_expr]: [run expr] would cause shift/reduce
     conflicts. *)
  | RUN code = proj_expr
      { Run {code} }
  (* Conflict-free because no atom starts with LBRACE, so one token of
     lookahead separates these from [RUN proj_expr]. *)
  | RUN LBRACE r = region_body RBRACE
      { let (stmts, result) = r in Run {code= Region {stmts; result}} }
  | REGION LBRACE r = region_body RBRACE
      { let (stmts, result) = r in Region {stmts; result} }
  | e = proj_expr { e }
  ;

(* Statements end in SEMICOLON; the final result does not.

   The binding statements [x = e] (RLet) and [x = splice c r] (RSplice) share
   a leading [IDENT] with IDENT-headed results. To stay LALR(1)-conflict-free
   the [IDENT] is consumed here and [region_body_ident] dispatches on the next
   token ([EQ] => binding statement, otherwise an IDENT-headed result).

   To avoid re-deriving the expression grammar from a pre-read head, an
   IDENT-headed result is limited to a variable applied to [proj_expr]s; any
   other IDENT-headed compound (e.g. [a + b]) must be parenthesised. *)
region_body:
  | s = region_stmt SEMICOLON rest = region_body
      { let (stmts, result) = rest in (s :: stmts, result) }
  | x = IDENT b = region_body_ident
      { b x }
  (* A parenthesised comma-list is a tuple-pattern statement if [=] follows
     [RPAREN], else the tuple result. Factored here, rather than letting both
     [region_stmt] and [expr_non_ident] start with [LPAREN], to stay
     LALR(1)-conflict-free (see [expr_to_pattern]). *)
  | LPAREN e = expr COMMA es = separated_nonempty_list(COMMA, expr) RPAREN
    t = region_paren_tail
      { t (e :: es) }
  | e = expr_non_ident { ([], e) }
  ;

region_paren_tail:
  | EQ value = expr SEMICOLON rest = region_body
      { fun elements ->
          let pat = Syntax.Core.PatTuple (List.map expr_to_pattern elements) in
          let (stmts, result) = rest in
          (RLetPat {pat; value} :: stmts, result) }
  | (* empty *)
      { fun elements -> ([], Tuple {elements}) }
  ;

region_body_ident:
  | EQ SPLICE c = proj_expr r = proj_expr SEMICOLON rest = region_body
      { fun x -> let (stmts, result) = rest in
                 (RSplice {var= x; circuit= c; reg= r} :: stmts, result) }
  | EQ e = expr SEMICOLON rest = region_body
      { fun x -> let (stmts, result) = rest in
                 (RLet {var= x; value= e} :: stmts, result) }
  | args = list(proj_expr)
      { fun x ->
          let head = Var {name= x} in
          let result =
            List.fold_left (fun func arg -> App {func; arg}) head args
          in
          ([], result) }
  ;

region_stmt:
  | INIT x = IDENT EQ e = expr cap = capturing_clause_opt
      { RInit {var= x; init= e; capturing= cap} }
  | MEAS x = IDENT EQ e = expr cap = capturing_clause_opt
      { RMeas {var= x; meas= e; capturing= cap} }
  ;

(* The region results whose first token is not [IDENT] (IDENT-headed ones go
   through [region_body_ident]), so the two cannot conflict. Not all of [expr]:
   e.g. [fn]/[let]-headed results and binary operations must be
   parenthesised. *)
expr_non_ident:
  | IF e1 = expr THEN e2 = expr ELSE e3 = expr
      { If {cond= e1; then_branch= e2; else_branch= e3} }
  | n = INT { Int n }
  | TRUE { Bool true }
  | FALSE { Bool false }
  | LPAREN RPAREN { Tuple {elements= []} }
  (* No [(e1, e2, ...)] here: the tuple result is parsed by the left-factored
     rule in [region_body]. *)
  | LPAREN e = expr RPAREN { e }
  | LPAREN e = expr COLON t = type_expr RPAREN { Ascribe {expr= e; ascribed_ty= t} }
  | LBRACKET RBRACKET { ArrayLit {elements= []} }
  | LBRACKET elems = separated_nonempty_list(SEMICOLON, expr) RBRACKET
      { ArrayLit {elements= elems} }
  | ARRAY_NEW size = atomic_expr init = atomic_expr
      { ArrayNew {size; init} }
  | ARRAY_GET idx = atomic_expr arr = atomic_expr
      { ArrayGet {arr; idx} }
  | ARRAY_SET idx = atomic_expr value = atomic_expr arr = atomic_expr
      { ArraySet {arr; idx; value} }
  | ARRAY_LENGTH arr = atomic_expr
      { ArrayLength {arr} }
  | ARRAY_SPLIT idx = atomic_expr arr = atomic_expr
      { ArraySplit {arr; idx} }
  | ARRAY_MERGE arr1 = atomic_expr arr2 = atomic_expr
      { ArrayMerge {arr1; arr2} }
  | GATE_H target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateH; target; state} }
  | GATE_X target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateX; target; state} }
  | GATE_Y target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateY; target; state} }
  | GATE_Z target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateZ; target; state} }
  | GATE_CNOT control = atomic_expr target = atomic_expr state = atomic_expr
      { Gate2 {gate= GateCNOT; control; target; state} }
  | GATE_SWAP control = atomic_expr target = atomic_expr state = atomic_expr
      { Gate2 {gate= GateSWAP; control; target; state} }
  | GATE_TOFFOLI control1 = atomic_expr control2 = atomic_expr target = atomic_expr state = atomic_expr
      { Gate3 {gate= GateToffoli; control1; control2; target; state} }
  ;

(* Omitted => None => inferred at elaboration. Non-empty when present, so
   [capturing ()] is a parse error. *)
capturing_clause_opt:
  | (* empty *) { None }
  | CAPTURING LPAREN vs = separated_nonempty_list(COMMA, IDENT) RPAREN { Some vs }
  ;

proj_expr:
  | e = proj_expr DOT n = INT { TupleProj {tuple= e; index= n} }
  | e = atomic_expr { e }
  ;

atomic_expr:
  | n = INT { Int n }
  | TRUE { Bool true }
  | FALSE { Bool false }
  | x = IDENT { Var {name= x} }
  | LPAREN RPAREN { Tuple {elements= []} }
  | LPAREN e = expr COMMA es = separated_nonempty_list(COMMA, expr) RPAREN
      { Tuple {elements= e :: es} }
  | LPAREN e = expr RPAREN { e }
  | LPAREN e = expr COLON t = type_expr RPAREN
      { Ascribe {expr= e; ascribed_ty= t} }
  | LBRACKET RBRACKET
      { ArrayLit {elements= []} }
  | LBRACKET elems = separated_nonempty_list(SEMICOLON, expr) RBRACKET
      { ArrayLit {elements= elems} }
  | ARRAY_NEW size = atomic_expr init = atomic_expr
      { ArrayNew {size; init} }
  | ARRAY_GET idx = atomic_expr arr = atomic_expr
      { ArrayGet {arr; idx} }
  | ARRAY_SET idx = atomic_expr value = atomic_expr arr = atomic_expr
      { ArraySet {arr; idx; value} }
  | ARRAY_LENGTH arr = atomic_expr
      { ArrayLength {arr} }
  | ARRAY_SPLIT idx = atomic_expr arr = atomic_expr
      { ArraySplit {arr; idx} }
  | ARRAY_MERGE arr1 = atomic_expr arr2 = atomic_expr
      { ArrayMerge {arr1; arr2} }
  (* The classifier [q] must be bound by an enclosing [gen]. *)
  | QUOTE q = IDENT cap = capturing_clause LBRACE body = expr RBRACE
      { Quote {trans_var= q; capturing= cap; body} }
  | UNQUOTE q = IDENT LPAREN code = expr RPAREN
      { Unquote {trans_var= q; code} }
  | GATE_H target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateH; target; state} }
  | GATE_X target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateX; target; state} }
  | GATE_Y target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateY; target; state} }
  | GATE_Z target = atomic_expr state = atomic_expr
      { Gate1 {gate= GateZ; target; state} }
  | GATE_CNOT control = atomic_expr target = atomic_expr state = atomic_expr
      { Gate2 {gate= GateCNOT; control; target; state} }
  | GATE_SWAP control = atomic_expr target = atomic_expr state = atomic_expr
      { Gate2 {gate= GateSWAP; control; target; state} }
  | GATE_TOFFOLI control1 = atomic_expr control2 = atomic_expr target = atomic_expr state = atomic_expr
      { Gate3 {gate= GateToffoli; control1; control2; target; state} }
  ;
