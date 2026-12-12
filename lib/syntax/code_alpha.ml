open! Base

type free = Exact | Renamed
type classifiers = Compared | Ignored

(* A partial bijection between names on the left and on the right. *)
type bij = { l2r : string Map.M(String).t; r2l : string Map.M(String).t }

let empty_bij =
  { l2r = Map.empty (module String); r2l = Map.empty (module String) }

let bind b l r =
  { l2r = Map.set b.l2r ~key:l ~data:r; r2l = Map.set b.r2l ~key:r ~data:l }

(* The bijection for free names is shared by the whole comparison. *)
type frees = {
  mutable fl2r : string Map.M(String).t;
  mutable fr2l : string Map.M(String).t;
}

let new_frees () =
  { fl2r = Map.empty (module String); fr2l = Map.empty (module String) }

type ctx = {
  free : free;
  manifests : bool;
  classifier_names : classifiers;
  terms : bij;
  classifiers : bij;
  fterms : frees;
  fcls : frees;
}

let same_name free (fr : frees) (b : bij) l r =
  match (Map.find b.l2r l, Map.find b.r2l r) with
  | Some r', Some l' -> String.equal r r' && String.equal l l'
  | None, None -> (
      match free with
      | Exact -> String.equal l r
      | Renamed -> (
          match (Map.find fr.fl2r l, Map.find fr.fr2l r) with
          | Some r', Some l' -> String.equal r r' && String.equal l l'
          | None, None ->
              fr.fl2r <- Map.set fr.fl2r ~key:l ~data:r;
              fr.fr2l <- Map.set fr.fr2l ~key:r ~data:l;
              true
          | _ -> false))
  | _ -> false

let term_name c l r = same_name c.free c.fterms c.terms l r

let cls_name c l r =
  match c.classifier_names with
  | Ignored -> true
  | Compared -> same_name c.free c.fcls c.classifiers l r

let trans_eq c (Ty.Transition.Var (l, dl)) (Ty.Transition.Var (r, dr)) =
  Option.equal Ty.Transition.equal_direction dl dr && cls_name c l r

let rec ty_eq c (a : Ty.t) (b : Ty.t) =
  match (a, b) with
  | TInt, TInt | TBool, TBool | TQubits, TQubits -> true
  | TArray a, TArray b -> ty_eq c a b
  | TTuple xs, TTuple ys -> List.equal (ty_eq c) xs ys
  | TFun (a1, b1), TFun (a2, b2) -> ty_eq c a1 a2 && ty_eq c b1 b2
  | TCode (t1, a), TCode (t2, b) -> trans_eq c t1 t2 && ty_eq c a b
  | TForallTrans (q1, d1, k1, a), TForallTrans (q2, d2, k2, b) ->
      Ty.Transition.equal_direction d1 d2
      && Ty.equal_forall_kind k1 k2
      && ty_eq { c with classifiers = bind c.classifiers q1 q2 } a b
  | TCodeSeq (s1, a), TCodeSeq (s2, b) ->
      List.equal (trans_eq c) s1 s2 && ty_eq c a b
  | TVar m, TVar n -> m = n
  | _ -> false

let opt_ty_eq c a b =
  match (a, b) with
  | None, None -> true
  | Some a, Some b -> ty_eq c a b
  | _ -> false

let rec pattern c (p1 : Core.pattern) (p2 : Core.pattern) : ctx option =
  match (p1, p2) with
  | PatVar l, PatVar r -> Some { c with terms = bind c.terms l r }
  | PatWildcard, PatWildcard -> Some c
  | PatTuple ps, PatTuple qs when List.length ps = List.length qs ->
      List.fold2_exn ps qs ~init:(Some c) ~f:(fun acc p q ->
          Option.bind acc ~f:(fun c -> pattern c p q))
  | _ -> None

let bind_var c l r = { c with terms = bind c.terms l r }

(* Capture clauses are sets; a name is matched through the bijection, which the
   body (compared first) has usually fixed already. *)
let captures c a b =
  (not c.manifests)
  ||
  match (a, b) with
  | None, None -> true
  | Some xs, Some ys ->
      List.length xs = List.length ys
      && List.for_all xs ~f:(fun x ->
          List.exists ys ~f:(fun y ->
              match
                (Map.find c.terms.l2r x, Map.find c.fterms.fl2r x, c.free)
              with
              | Some y', _, _ | None, Some y', _ -> String.equal y y'
              | None, None, Exact -> String.equal x y
              | None, None, Renamed -> not (Map.mem c.fterms.fr2l y)))
  | _ -> false

let rec term c (a : Core.term) (b : Core.term) : bool =
  let t = term c in
  match (a, b) with
  | Int m, Int n -> m = n
  | Bool x, Bool y -> Bool.equal x y
  | Var { name = l; _ }, Var { name = r; _ } -> term_name c l r
  | ( Abs { param = p1; param_ty = t1; body = b1; _ },
      Abs { param = p2; param_ty = t2; body = b2; _ } ) -> (
      ty_eq c t1 t2
      && match pattern c p1 p2 with Some c' -> term c' b1 b2 | None -> false)
  | App { func = f1; arg = a1; _ }, App { func = f2; arg = a2; _ } ->
      t f1 f2 && t a1 a2
  | ( Let { pat = p1; var_ty = t1; value = v1; body = b1; _ },
      Let { pat = p2; var_ty = t2; value = v2; body = b2; _ } ) -> (
      opt_ty_eq c t1 t2 && t v1 v2
      && match pattern c p1 p2 with Some c' -> term c' b1 b2 | None -> false)
  | ( LetRec { var = f1; var_ty = t1; value = v1; body = b1; _ },
      LetRec { var = f2; var_ty = t2; value = v2; body = b2; _ } ) ->
      let c' = bind_var c f1 f2 in
      opt_ty_eq c t1 t2 && term c' v1 v2 && term c' b1 b2
  | ( BinOp { op = o1; left = l1; right = r1; _ },
      BinOp { op = o2; left = l2; right = r2; _ } ) ->
      Core.equal_binop o1 o2 && t l1 l2 && t r1 r2
  | UnOp { op = o1; arg = a1; _ }, UnOp { op = o2; arg = a2; _ } ->
      Core.equal_unop o1 o2 && t a1 a2
  | ( If { cond = c1; then_branch = x1; else_branch = y1; _ },
      If { cond = c2; then_branch = x2; else_branch = y2; _ } ) ->
      t c1 c2 && t x1 x2 && t y1 y2
  | Tuple { elements = xs; _ }, Tuple { elements = ys; _ }
  | ArrayLit { elements = xs; _ }, ArrayLit { elements = ys; _ } ->
      List.equal t xs ys
  | TupleProj { tuple = x; index = i; _ }, TupleProj { tuple = y; index = j; _ }
    ->
      i = j && t x y
  | ArrayNew { size = s1; init = i1; _ }, ArrayNew { size = s2; init = i2; _ }
    ->
      t s1 s2 && t i1 i2
  | ArrayGet { arr = a1; idx = i1; _ }, ArrayGet { arr = a2; idx = i2; _ }
  | ArraySplit { arr = a1; idx = i1; _ }, ArraySplit { arr = a2; idx = i2; _ }
    ->
      t i1 i2 && t a1 a2
  | ( ArraySet { arr = a1; idx = i1; value = v1; _ },
      ArraySet { arr = a2; idx = i2; value = v2; _ } ) ->
      t i1 i2 && t v1 v2 && t a1 a2
  | ArrayLength { arr = a1; _ }, ArrayLength { arr = a2; _ } -> t a1 a2
  | ( ArrayMerge { arr1 = a1; arr2 = b1; _ },
      ArrayMerge { arr1 = a2; arr2 = b2; _ } ) ->
      t a1 a2 && t b1 b2
  | ( LetInit
        {
          trans_var = q1;
          var = x1;
          var_ty = t1;
          init_state = s1;
          capturing = k1;
          body = b1;
          _;
        },
      LetInit
        {
          trans_var = q2;
          var = x2;
          var_ty = t2;
          init_state = s2;
          capturing = k2;
          body = b2;
          _;
        } )
  | ( LetMeas
        {
          trans_var = q1;
          var = x1;
          var_ty = t1;
          quantum_val = s1;
          capturing = k1;
          body = b1;
          _;
        },
      LetMeas
        {
          trans_var = q2;
          var = x2;
          var_ty = t2;
          quantum_val = s2;
          capturing = k2;
          body = b2;
          _;
        } ) ->
      cls_name c q1 q2 && opt_ty_eq c t1 t2 && t s1 s2
      && term (bind_var c x1 x2) b1 b2
      && captures c k1 k2
  | ( Quote { trans_var = q1; capturing = k1; body = b1; _ },
      Quote { trans_var = q2; capturing = k2; body = b2; _ } ) ->
      cls_name c q1 q2 && t b1 b2 && captures c k1 k2
  | ( Unquote { trans_var = q1; code = x; _ },
      Unquote { trans_var = q2; code = y; _ } ) ->
      cls_name c q1 q2 && t x y
  | ( Gate1 { gate = g1; target = x1; state = s1; _ },
      Gate1 { gate = g2; target = x2; state = s2; _ } ) ->
      Poly.equal g1 g2 && t x1 x2 && t s1 s2
  | ( Gate2 { gate = g1; control = c1; target = x1; state = s1; _ },
      Gate2 { gate = g2; control = c2; target = x2; state = s2; _ } ) ->
      Poly.equal g1 g2 && t c1 c2 && t x1 x2 && t s1 s2
  | ( Gate3
        { gate = g1; control1 = a1; control2 = b1; target = x1; state = s1; _ },
      Gate3
        { gate = g2; control1 = a2; control2 = b2; target = x2; state = s2; _ }
    ) ->
      Poly.equal g1 g2 && t a1 a2 && t b1 b2 && t x1 x2 && t s1 s2
  | ( TransGen { trans_var = q1; direction = d1; body = b1; _ },
      TransGen { trans_var = q2; direction = d2; body = b2; _ } ) ->
      Ty.Transition.equal_direction d1 d2
      && term { c with classifiers = bind c.classifiers q1 q2 } b1 b2
  | ( TransInst { expr = x; trans_seq = s1; _ },
      TransInst { expr = y; trans_seq = s2; _ } ) ->
      t x y && List.equal (trans_eq c) s1 s2
  | Dispatch { code = x; _ }, Dispatch { code = y; _ } -> t x y
  | ( Ascribe { expr = x; ascribed_ty = t1; _ },
      Ascribe { expr = y; ascribed_ty = t2; _ } ) ->
      ty_eq c t1 t2 && t x y
  | _ -> false

let equivalent ?(manifests = true) ?(classifiers = Compared) ~(free : free)
    (a : Core.term) (b : Core.term) : bool =
  term
    {
      free;
      manifests;
      classifier_names = classifiers;
      terms = empty_bij;
      classifiers = empty_bij;
      fterms = new_frees ();
      fcls = new_frees ();
    }
    a b
