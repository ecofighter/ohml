open! Base

type pattern = PatVar of string | PatTuple of pattern list | PatWildcard
type gate1 = GateH | GateX | GateY | GateZ
type gate2 = GateCNOT | GateSWAP
type gate3 = GateToffoli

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
  | LetRec of {
      var : string;
      var_ty : Ty.t option;
      value : term;
      body : term;
      ty : Ty.t option;
    }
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
  | ArrayGet of { arr : term; idx : term; ty : Ty.t option }
  | ArraySet of { arr : term; idx : term; value : term; ty : Ty.t option }
  | ArrayLength of { arr : term; ty : Ty.t option }
  | ArrayLit of { elements : term list; ty : Ty.t option }
  | LetInit of {
      trans_var : string;
      var : string;
      var_ty : Ty.t option;
      init_state : term;
      capturing : string list option;
      body : term;
      ty : Ty.t option;
    }
  | LetMeas of {
      trans_var : string;
      var : string;
      var_ty : Ty.t option;
      quantum_val : term;
      capturing : string list option;
      body : term;
      ty : Ty.t option;
    }
  | Quote of {
      trans_var : string;
      capturing : string list option;
      body : term;
      ty : Ty.t option;
    }
  | Unquote of { trans_var : string; code : term; ty : Ty.t option }
  | Gate1 of { gate : gate1; target : term; state : term; ty : Ty.t option }
  | Gate2 of {
      gate : gate2;
      control : term;
      target : term;
      state : term;
      ty : Ty.t option;
    }
  | Gate3 of {
      gate : gate3;
      control1 : term;
      control2 : term;
      target : term;
      state : term;
      ty : Ty.t option;
    }
  | Tuple of { elements : term list; ty : Ty.t option }
  | TupleProj of { tuple : term; index : int; ty : Ty.t option }
  | ArraySplit of { arr : term; idx : term; ty : Ty.t option }
  | ArrayMerge of { arr1 : term; arr2 : term; ty : Ty.t option }
  | Ascribe of { expr : term; ascribed_ty : Ty.t; ty : Ty.t option }
  | TransGen of {
      trans_var : string;
      direction : Ty.Transition.direction;
      body : term;
      ty : Ty.t option;
    }
  | TransInst of {
      expr : term;
      trans_seq : Ty.Transition.t list;
      ty : Ty.t option;
    }
  | Dispatch of { code : term; ty : Ty.t option }

and binop = Add | Sub | Mul | Div | Mod | Eq | Lt | Le | Gt | Ge | And | Or
and unop = Not | Neg

(* Hand-written because [@@deriving equal] on the mutually recursive group
   would also derive an equality for [term]. *)
let equal_binop (a : binop) (b : binop) = Poly.equal a b
let equal_unop (a : unop) (b : unop) = Poly.equal a b

let rec string_of_pattern = function
  | PatVar name -> name
  | PatWildcard -> "_"
  | PatTuple [] -> "()"
  | PatTuple pats ->
      let pat_strs = List.map pats ~f:string_of_pattern in
      Printf.sprintf "(%s)" (String.concat ~sep:", " pat_strs)

let rec string_of_term = function
  | Var { name; _ } -> name
  | Abs { param; param_ty; body; _ } ->
      Printf.sprintf "(fn (%s : %s) -> %s)" (string_of_pattern param)
        (Ty.string_of param_ty) (string_of_term body)
  | App { func; arg; _ } ->
      Printf.sprintf "(%s %s)" (string_of_term func) (string_of_term arg)
  | Let { pat; var_ty; value; body; _ } ->
      let ty_str =
        match var_ty with None -> "" | Some t -> " : " ^ Ty.string_of t
      in
      Printf.sprintf "(let %s%s = %s in %s)" (string_of_pattern pat) ty_str
        (string_of_term value) (string_of_term body)
  | LetRec { var; var_ty; value; body; _ } ->
      let ty_str =
        match var_ty with None -> "" | Some t -> " : " ^ Ty.string_of t
      in
      Printf.sprintf "(let rec %s%s = %s in %s)" var ty_str
        (string_of_term value) (string_of_term body)
  | Int n -> Int.to_string n
  | Bool b -> Bool.to_string b
  | BinOp { op; left; right; _ } ->
      Printf.sprintf "(%s %s %s)" (string_of_term left) (string_of_binop op)
        (string_of_term right)
  | UnOp { op; arg; _ } ->
      Printf.sprintf "(%s %s)" (string_of_unop op) (string_of_term arg)
  | If { cond; then_branch; else_branch; _ } ->
      Printf.sprintf "(if %s then %s else %s)" (string_of_term cond)
        (string_of_term then_branch)
        (string_of_term else_branch)
  | ArrayNew { size; init; _ } ->
      Printf.sprintf "(array_new %s %s)" (string_of_term size)
        (string_of_term init)
  | ArrayGet { arr; idx; _ } ->
      Printf.sprintf "(array_get %s %s)" (string_of_term idx)
        (string_of_term arr)
  | ArraySet { arr; idx; value; _ } ->
      Printf.sprintf "(array_set %s %s %s)" (string_of_term idx)
        (string_of_term value) (string_of_term arr)
  | ArrayLength { arr; _ } ->
      Printf.sprintf "(array_length %s)" (string_of_term arr)
  | ArrayLit { elements; _ } ->
      let elem_strs = List.map elements ~f:string_of_term in
      Printf.sprintf "[%s]" (String.concat ~sep:"; " elem_strs)
  | LetInit { trans_var; var; var_ty; init_state; capturing; body; _ } ->
      let tv_str = "[" ^ trans_var ^ "]" in
      let ty_str =
        match var_ty with None -> "" | Some t -> " : " ^ Ty.string_of t
      in
      let capturing_str =
        match capturing with
        | None | Some [] -> ""
        | Some vars ->
            Printf.sprintf " capturing (%s)" (String.concat ~sep:", " vars)
      in
      Printf.sprintf "(let-init%s %s%s = %s%s in %s)" tv_str var ty_str
        (string_of_term init_state)
        capturing_str (string_of_term body)
  | LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; _ } ->
      let tv_str = "[" ^ trans_var ^ "]" in
      let ty_str =
        match var_ty with None -> "" | Some t -> " : " ^ Ty.string_of t
      in
      let capturing_str =
        match capturing with
        | None | Some [] -> ""
        | Some vars ->
            Printf.sprintf " capturing (%s)" (String.concat ~sep:", " vars)
      in
      Printf.sprintf "(let-meas%s %s%s = %s%s in %s)" tv_str var ty_str
        (string_of_term quantum_val)
        capturing_str (string_of_term body)
  | Quote { trans_var; capturing; body; _ } ->
      let capturing_str =
        match capturing with
        | None | Some [] -> ""
        | Some vars ->
            Printf.sprintf " capturing (%s)" (String.concat ~sep:", " vars)
      in
      Printf.sprintf "(quote %s%s %s)" trans_var capturing_str
        (string_of_term body)
  | Unquote { trans_var; code; _ } ->
      Printf.sprintf "(unquote %s %s)" trans_var (string_of_term code)
  | Gate1 { gate; target; state; _ } ->
      Printf.sprintf "(%s %s %s)" (string_of_gate1 gate) (string_of_term target)
        (string_of_term state)
  | Gate2 { gate; control; target; state; _ } ->
      Printf.sprintf "(%s %s %s %s)" (string_of_gate2 gate)
        (string_of_term control) (string_of_term target) (string_of_term state)
  | Gate3 { gate; control1; control2; target; state; _ } ->
      Printf.sprintf "(%s %s %s %s %s)" (string_of_gate3 gate)
        (string_of_term control1) (string_of_term control2)
        (string_of_term target) (string_of_term state)
  | Tuple { elements = []; _ } -> "()"
  | Tuple { elements; _ } ->
      let elem_strs = List.map elements ~f:string_of_term in
      Printf.sprintf "(%s)" (String.concat ~sep:", " elem_strs)
  | TupleProj { tuple; index; _ } ->
      Printf.sprintf "%s.%d" (string_of_term tuple) index
  | ArraySplit { arr; idx; _ } ->
      Printf.sprintf "(array_split %s %s)" (string_of_term idx)
        (string_of_term arr)
  | ArrayMerge { arr1; arr2; _ } ->
      Printf.sprintf "(array_merge %s %s)" (string_of_term arr1)
        (string_of_term arr2)
  | Ascribe { expr; ascribed_ty; _ } ->
      Printf.sprintf "(%s : %s)" (string_of_term expr)
        (Ty.string_of ascribed_ty)
  | TransGen { trans_var; direction; body; _ } ->
      Printf.sprintf "(gen %s@%s in %s)" trans_var
        (Ty.Transition.string_of_direction direction)
        (string_of_term body)
  | TransInst { expr; trans_seq; _ } ->
      let seq_str =
        String.concat ~sep:" " (List.map trans_seq ~f:Ty.Transition.string_of_t)
      in
      Printf.sprintf "(%s @[%s])" (string_of_term expr) seq_str
  | Dispatch { code; _ } -> Printf.sprintf "(dispatch %s)" (string_of_term code)

and string_of_gate1 = function
  | GateH -> "H"
  | GateX -> "X"
  | GateY -> "Y"
  | GateZ -> "Z"

and string_of_gate2 = function GateCNOT -> "CNOT" | GateSWAP -> "SWAP"
and string_of_gate3 = function GateToffoli -> "Toffoli"

and string_of_binop = function
  | Add -> "+"
  | Sub -> "-"
  | Mul -> "*"
  | Div -> "/"
  | Mod -> "%"
  | Eq -> "="
  | Lt -> "<"
  | Le -> "<="
  | Gt -> ">"
  | Ge -> ">="
  | And -> "&&"
  | Or -> "||"

and string_of_unop = function Not -> "not" | Neg -> "-"

let rec is_syntactic_value = function
  | Int _ | Bool _ -> true
  | Abs _ -> true
  | Quote _ -> true
  | TransGen _ -> true
  | ArrayLit { elements; _ } -> List.for_all elements ~f:is_syntactic_value
  | Tuple { elements; _ } -> List.for_all elements ~f:is_syntactic_value
  | _ -> false

let rec alpha_equal_pattern bij p1 p2 =
  match (p1, p2) with
  | PatVar v1, PatVar v2 -> (
      match Alpha.extend_term ~left:v1 ~right:v2 bij with
      | None -> (bij, false)
      | Some bij' -> (bij', true))
  | PatWildcard, PatWildcard -> (bij, true)
  | PatTuple ps1, PatTuple ps2 ->
      if List.length ps1 <> List.length ps2 then (bij, false)
      else
        List.fold2_exn ps1 ps2 ~init:(bij, true) ~f:(fun (bij, ok) p1 p2 ->
            if not ok then (bij, false) else alpha_equal_pattern bij p1 p2)
  | _, _ -> (bij, false)

let alpha_equal_with_bij bij t1 t2 =
  let capturing_equal cap1 cap2 =
    match (cap1, cap2) with
    | None, None -> true
    | Some l1, Some l2 ->
        let set1 = Set.of_list (module String) l1 in
        let set2 = Set.of_list (module String) l2 in
        Set.equal set1 set2
    | _, _ -> false
  in
  let trans_equal bij tr1 tr2 =
    match (tr1, tr2) with
    | Ty.Transition.Var (v1, d1), Ty.Transition.Var (v2, d2) ->
        Option.equal Ty.Transition.equal_direction d1 d2
        && Alpha.check_trans ~left:v1 ~right:v2 bij
  in
  let rec go bij t1 t2 =
    match (t1, t2) with
    | Int n1, Int n2 -> n1 = n2
    | Bool b1, Bool b2 -> Bool.equal b1 b2
    | Var { name = n1; _ }, Var { name = n2; _ } ->
        Alpha.check_term ~left:n1 ~right:n2 bij
    | ( Abs { param = p1; param_ty = ty1; body = b1; _ },
        Abs { param = p2; param_ty = ty2; body = b2; _ } ) ->
        Ty.alpha_equal ty1 ty2
        &&
        let bij', eq = alpha_equal_pattern bij p1 p2 in
        eq && go bij' b1 b2
    | App { func = f1; arg = a1; _ }, App { func = f2; arg = a2; _ } ->
        go bij f1 f2 && go bij a1 a2
    | ( Let { pat = p1; value = v1; body = b1; _ },
        Let { pat = p2; value = v2; body = b2; _ } ) ->
        go bij v1 v2
        &&
        let bij', eq = alpha_equal_pattern bij p1 p2 in
        eq && go bij' b1 b2
    | ( LetRec { var = v1; value = val1; body = b1; _ },
        LetRec { var = v2; value = val2; body = b2; _ } ) -> (
        (* var is bound in both value and body *)
        match Alpha.extend_term ~left:v1 ~right:v2 bij with
        | None -> false
        | Some bij' -> go bij' val1 val2 && go bij' b1 b2)
    | ( BinOp { op = op1; left = l1; right = r1; _ },
        BinOp { op = op2; left = l2; right = r2; _ } ) ->
        equal_binop op1 op2 && go bij l1 l2 && go bij r1 r2
    | UnOp { op = op1; arg = a1; _ }, UnOp { op = op2; arg = a2; _ } ->
        equal_unop op1 op2 && go bij a1 a2
    | ( If { cond = c1; then_branch = t1; else_branch = e1; _ },
        If { cond = c2; then_branch = t2; else_branch = e2; _ } ) ->
        go bij c1 c2 && go bij t1 t2 && go bij e1 e2
    | Tuple { elements = es1; _ }, Tuple { elements = es2; _ } ->
        List.length es1 = List.length es2
        && List.for_all2_exn es1 es2 ~f:(go bij)
    | ( TupleProj { tuple = t1; index = i1; _ },
        TupleProj { tuple = t2; index = i2; _ } ) ->
        i1 = i2 && go bij t1 t2
    | ArrayNew { size = s1; init = i1; _ }, ArrayNew { size = s2; init = i2; _ }
      ->
        go bij s1 s2 && go bij i1 i2
    | ArrayGet { arr = a1; idx = i1; _ }, ArrayGet { arr = a2; idx = i2; _ } ->
        go bij a1 a2 && go bij i1 i2
    | ( ArraySet { arr = a1; idx = i1; value = v1; _ },
        ArraySet { arr = a2; idx = i2; value = v2; _ } ) ->
        go bij a1 a2 && go bij i1 i2 && go bij v1 v2
    | ArrayLength { arr = a1; _ }, ArrayLength { arr = a2; _ } -> go bij a1 a2
    | ArrayLit { elements = es1; _ }, ArrayLit { elements = es2; _ } ->
        List.length es1 = List.length es2
        && List.for_all2_exn es1 es2 ~f:(go bij)
    | ArraySplit { arr = a1; idx = i1; _ }, ArraySplit { arr = a2; idx = i2; _ }
      ->
        go bij a1 a2 && go bij i1 i2
    | ( ArrayMerge { arr1 = a1; arr2 = b1; _ },
        ArrayMerge { arr1 = a2; arr2 = b2; _ } ) ->
        go bij a1 a2 && go bij b1 b2
    | ( Quote { trans_var = tv1; capturing = c1; body = b1; _ },
        Quote { trans_var = tv2; capturing = c2; body = b2; _ } ) ->
        Alpha.check_trans ~left:tv1 ~right:tv2 bij
        && capturing_equal c1 c2 && go bij b1 b2
    | ( Unquote { trans_var = tv1; code = c1; _ },
        Unquote { trans_var = tv2; code = c2; _ } ) ->
        Alpha.check_trans ~left:tv1 ~right:tv2 bij && go bij c1 c2
    (* The classifier is an occurrence of the enclosing [gen]'s binder. *)
    | ( LetInit
          {
            trans_var = tv1;
            var = v1;
            init_state = is1;
            capturing = c1;
            body = b1;
            _;
          },
        LetInit
          {
            trans_var = tv2;
            var = v2;
            init_state = is2;
            capturing = c2;
            body = b2;
            _;
          } ) -> (
        Alpha.check_trans ~left:tv1 ~right:tv2 bij
        && go bij is1 is2 && capturing_equal c1 c2
        &&
        match Alpha.extend_term ~left:v1 ~right:v2 bij with
        | None -> false
        | Some bij' -> go bij' b1 b2)
    | ( LetMeas
          {
            trans_var = tv1;
            var = v1;
            quantum_val = q1;
            capturing = c1;
            body = b1;
            _;
          },
        LetMeas
          {
            trans_var = tv2;
            var = v2;
            quantum_val = q2;
            capturing = c2;
            body = b2;
            _;
          } ) -> (
        Alpha.check_trans ~left:tv1 ~right:tv2 bij
        && go bij q1 q2 && capturing_equal c1 c2
        &&
        match Alpha.extend_term ~left:v1 ~right:v2 bij with
        | None -> false
        | Some bij' -> go bij' b1 b2)
    | ( Gate1 { gate = g1; target = t1; state = s1; _ },
        Gate1 { gate = g2; target = t2; state = s2; _ } ) ->
        Poly.equal g1 g2 && go bij t1 t2 && go bij s1 s2
    | ( Gate2 { gate = g1; control = c1; target = t1; state = s1; _ },
        Gate2 { gate = g2; control = c2; target = t2; state = s2; _ } ) ->
        Poly.equal g1 g2 && go bij c1 c2 && go bij t1 t2 && go bij s1 s2
    | ( Gate3
          {
            gate = g1;
            control1 = c1a;
            control2 = c1b;
            target = t1;
            state = s1;
            _;
          },
        Gate3
          {
            gate = g2;
            control1 = c2a;
            control2 = c2b;
            target = t2;
            state = s2;
            _;
          } ) ->
        Poly.equal g1 g2 && go bij c1a c2a && go bij c1b c2b && go bij t1 t2
        && go bij s1 s2
    | ( TransGen { trans_var = tv1; direction = d1; body = b1; _ },
        TransGen { trans_var = tv2; direction = d2; body = b2; _ } ) -> (
        Ty.Transition.equal_direction d1 d2
        &&
        match Alpha.extend_trans ~left:tv1 ~right:tv2 bij with
        | None -> false
        | Some bij' -> go bij' b1 b2)
    | ( TransInst { expr = e1; trans_seq = ts1; _ },
        TransInst { expr = e2; trans_seq = ts2; _ } ) ->
        go bij e1 e2
        && List.length ts1 = List.length ts2
        && List.for_all2_exn ts1 ts2 ~f:(trans_equal bij)
    | Dispatch { code = c1; _ }, Dispatch { code = c2; _ } -> go bij c1 c2
    | ( Ascribe { expr = e1; ascribed_ty = t1; _ },
        Ascribe { expr = e2; ascribed_ty = t2; _ } ) ->
        Ty.alpha_equal t1 t2 && go bij e1 e2
    | _, _ -> false
  in
  go bij t1 t2

let alpha_equal t1 t2 = alpha_equal_with_bij Alpha.empty t1 t2

let rec pattern_var_list (pat : pattern) : string list =
  match pat with
  | PatVar name -> [ name ]
  | PatTuple ps -> List.concat_map ps ~f:pattern_var_list
  | PatWildcard -> []

let free_term_vars (term : term) : Set.M(String).t =
  let empty = Set.empty (module String) in
  let cap_set = function
    | Some l -> Set.of_list (module String) l
    | None -> empty
  in
  let rec go (term : term) : Set.M(String).t =
    match term with
    | Var { name; _ } -> Set.singleton (module String) name
    | Int _ | Bool _ -> empty
    | Abs { param; body; _ } ->
        Set.diff (go body)
          (Set.of_list (module String) (pattern_var_list param))
    | App { func; arg; _ } -> Set.union (go func) (go arg)
    | Let { pat; value; body; _ } ->
        Set.union (go value)
          (Set.diff (go body)
             (Set.of_list (module String) (pattern_var_list pat)))
    | LetRec { var = f; value; body; _ } ->
        Set.remove (Set.union (go value) (go body)) f
    | BinOp { left; right; _ } -> Set.union (go left) (go right)
    | UnOp { arg; _ } -> go arg
    | If { cond; then_branch; else_branch; _ } ->
        Set.union (go cond) (Set.union (go then_branch) (go else_branch))
    | Tuple { elements; _ } | ArrayLit { elements; _ } ->
        List.fold elements ~init:empty ~f:(fun acc e -> Set.union acc (go e))
    | TupleProj { tuple; _ } -> go tuple
    | ArrayNew { size; init; _ } -> Set.union (go size) (go init)
    | ArrayGet { arr; idx; _ } | ArraySplit { arr; idx; _ } ->
        Set.union (go arr) (go idx)
    | ArraySet { arr; idx; value; _ } ->
        Set.union (go arr) (Set.union (go idx) (go value))
    | ArrayLength { arr; _ } -> go arr
    | ArrayMerge { arr1; arr2; _ } -> Set.union (go arr1) (go arr2)
    | LetInit { var = qv; init_state; capturing; body; _ } ->
        Set.union (go init_state)
          (Set.union (cap_set capturing) (Set.remove (go body) qv))
    | LetMeas { var = mv; quantum_val; capturing; body; _ } ->
        Set.union (go quantum_val)
          (Set.union (cap_set capturing) (Set.remove (go body) mv))
    | Quote { capturing; body; _ } -> Set.union (cap_set capturing) (go body)
    | Unquote { code; _ } -> go code
    | Gate1 { target; state; _ } -> Set.union (go target) (go state)
    | Gate2 { control; target; state; _ } ->
        Set.union (go control) (Set.union (go target) (go state))
    | Gate3 { control1; control2; target; state; _ } ->
        Set.union
          (Set.union (go control1) (go control2))
          (Set.union (go target) (go state))
    | Ascribe { expr; _ } -> go expr
    | TransGen { body; _ } -> go body
    | TransInst { expr; _ } -> go expr
    | Dispatch { code; _ } -> go code
  in
  go term
