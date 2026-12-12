(* The reference evaluator: a rule-by-rule transcription of the operational
   semantics of the (TN) specification (docs/theory/language-specification.md,
   chapter 5), by substitution. Values are
   terms; there is no environment, closure or literal table. It is the oracle
   the VM is checked against, so clarity comes before speed: when a rule and a
   shortcut disagree, the rule wins.

   Correspondence table (rule -> where it is implemented)

   eval f x m                      (F; X ⊢ M ⇓ R)
     (E-Val)     eval, arm [Int | Bool | Lam | Reg]
     (E-App)     eval, arm [App]
     (E-Let)     eval, arm [Let]
     (E-LetRec)  eval, arm [LetRec]
     (E-If)      eval, arm [If]
     (E-Op)      eval, arms [BinOp] and [UnOp]
     (E-Tuple)   eval, arm [Tuple]
     (E-Array)   eval, arm [ArrayLit]
     (E-Proj)    eval, arm [Proj]
     (E-ArrOp)   eval, arm [ArrOp] (computation in [array_op])
     (E-Gen)     eval, arm [Gen]
     (E-Quote)   eval, arm [Quote]
     (E-InsE)    eval, arm [InsE]
     (E-InsR)    eval, arm [InsR]
     (E-Init)    eval, arm [Init]
     (E-Meas)    eval, arm [Meas]
     (E-Gate)    eval, arm [Gate] (ok_κ in [Jit.Residual.ok])
     (E-Disp)    eval, arm [Dispatch]
     (w1)        eval, arm [Var]
     (w2)        eval, arm [Escape]
   build f x k m                   (F; X ⊢_k M ⇑ R)
     (B-Var)     build, arm [Var]
     (B-Lit)     build, arm [Int | Bool]
     (B-Abs)     build, arm [Lam]
     (B-Cong)    build, arms [App], [Let], [LetRec], [If], [BinOp], [UnOp],
                 [Tuple], [Proj], [ArrayLit], [ArrOp], [Gate], [Gen], [InsE],
                 [InsR], [Dispatch]
     (B-Quote)   build, arm [Quote]
     (B-Cross)   build, arms [Init] and [Meas]
     (B-Esc1)    build, arm [Escape] with k = 1
     (B-EscS)    build, arm [Escape] with k >= 2
     (w6)        build, arm [Reg]
   dispatch f x u                  (F ⊢ u ⤋ R)
     (D-Ground)  dispatch, first arm
     (D-Quote)   dispatch, arm [Gen {body = Quote _}]
     (D-Init)    dispatch, arm [Init]
     (D-Meas)    dispatch, arm [Meas]
     (w5)        dispatch, last arm
   auxiliaries
     substitution M[x := v], manifests emptied   [subst], [subst_pattern]
     classifier renaming M[α := β]                [rename_cls]
     ok_κ                                         [Jit.Residual.ok]
     values and code_k, for checks                [is_value], [is_code]
     err                                          [Errors.Runtime_error]
     wrong                                        [Wrong]
     propagation of err and wrong                 OCaml exceptions; premises
                                                  run left to right ([map_lr])

   Where the rules leave a choice:
   - (E-Op) is written for binary operators; [UnOp] follows it.
   - (E-Init) and (E-Meas) build a continuation that binds [x]; X grows by
     [x] as in (B-Abs), so that the free variables stay inside X.
   - (D-Quote), (D-Init) and (D-Meas) pass on the X of the (E-Disp) they
     came from, as the rules are written; X = ∅ would give the same result.
   - Build renames term binders only. Classifier binders keep their names: no
     rule reads a classifier, and substitution and (E-InsR) rename a
     classifier binder that would capture.
   - No rule reads a classifier name or a manifest's entries: (E-InsE),
     (D-Quote), (D-Init) and (D-Meas) check only that the manifest is empty.

   Mapping from the elaborated Core term to the specification's syntax
   ([of_core]):
   - An ascription and the annotation of a [let] or of a crossing variable are
     erased: they mean nothing after type checking, and in particular the
     quantifier kind of a written type is never consulted.
   - A crossing is [gen γ { let p1 = e1 in … let-init[γ] x = M1 in M2 }]
     (likewise let-meas). The [let]s are put by ANF, which names operands of
     the right-hand side. It becomes [let p1 = e1 in … init γ. x = M1 [ȳ] in
     M2]: the [gen] body is evaluated exactly once when it is reached ((E-Gen)),
     and so are these [let]s, in the same order and before the right-hand side;
     floating them out of [Λγ] keeps both, and keeps their scope over M2.
   - The array operations are the constants κ of (E-ArrOp) with their operands
     in source order ([array_get i a] evaluates [i] first); a gate is the
     constant κ of (E-Gate) with the register last.
   - A pattern binder ([let (x, y) = …], [fn (x, y) -> …]) binds componentwise:
     the substitution matches the pattern against the value, and build renames
     each component like a single binder. *)

open! Base
module Core = Syntax.Core

type gate = Jit.Residual.gate

type array_op =
  | Array_new
  | Array_get
  | Array_set
  | Array_length
  | Array_split
  | Array_merge

type register = {
  frontier : string list;
  nqubits : int;
  init : bool array;
  gates : Jit.Quantum_resolved.stmt list;
}

type term =
  | Var of string
  | Int of int
  | Bool of bool
  | Lam of { param : Core.pattern; param_ty : Ty.t; body : term }
  | App of term * term
  | Let of { pat : Core.pattern; value : term; body : term }
  | LetRec of {
      f : string;
      f_ty : Ty.t option;
      param : Core.pattern;
      param_ty : Ty.t;
      fbody : term;
      body : term;
    }
  | If of term * term * term
  | BinOp of Core.binop * term * term
  | UnOp of Core.unop * term
  | Tuple of term list
  | Proj of term * int
  | ArrayLit of term list
  | ArrOp of array_op * term list
  | Gate of gate * term list
  | Gen of { cls : string; world : Ty.Transition.direction; body : term }
  | Quote of { cls : string; manifest : string list; body : term }
  | Escape of { cls : string; body : term }
  | InsE of term
  | InsR of term * Ty.Transition.t
  | Init of crossing
  | Meas of crossing
  | Dispatch of term
  | Reg of register

and crossing = {
  cls : string;
  var : string;
  rhs : term;
  manifest : string list;
  body : term;
}

exception Wrong of string

let wrong fmt = Printf.ksprintf (fun s -> raise (Wrong s)) fmt
let err e = raise (Errors.Runtime_error e)

(* Effects happen in premises, and premises run left to right; OCaml does not
   promise an order for [List.map] or for constructor arguments. *)
let map_lr l ~f = List.rev (List.fold l ~init:[] ~f:(fun acc a -> f a :: acc))

(* {1 Names} *)

(* A private counter: [Fresh] can be reset by tests, and a generated name must
   differ from every name of the run. '~' cannot occur in a source name. *)
let name_counter = ref 0

let fresh_name base =
  Int.incr name_counter;
  let stem =
    match String.lsplit2 base ~on:'~' with Some (s, _) -> s | None -> base
  in
  Printf.sprintf "%s~%d" stem !name_counter

module SS = Set.M (String)

let empty_names : SS.t = Set.empty (module String)

(* {1 Free variables}

   A manifest names variables bound outside, so its entries count as free
   occurrences. *)

let rec fv (t : term) : SS.t =
  match t with
  | Var x -> Set.singleton (module String) x
  | Int _ | Bool _ | Reg _ -> empty_names
  | Lam { param; body; _ } -> minus_pattern (fv body) param
  | App (a, b) | BinOp (_, a, b) -> Set.union (fv a) (fv b)
  | Let { pat; value; body } ->
      Set.union (fv value) (minus_pattern (fv body) pat)
  | LetRec { f; param; fbody; body; _ } ->
      Set.remove (Set.union (minus_pattern (fv fbody) param) (fv body)) f
  | If (a, b, c) -> Set.union_list (module String) [ fv a; fv b; fv c ]
  | UnOp (_, a)
  | Proj (a, _)
  | Gen { body = a; _ }
  | Escape { body = a; _ }
  | InsE a
  | InsR (a, _)
  | Dispatch a ->
      fv a
  | Tuple ts | ArrayLit ts | ArrOp (_, ts) | Gate (_, ts) ->
      Set.union_list (module String) (List.map ts ~f:fv)
  | Quote { manifest; body; _ } ->
      Set.union (Set.of_list (module String) manifest) (fv body)
  | Init c | Meas c ->
      Set.union_list
        (module String)
        [
          fv c.rhs;
          Set.of_list (module String) c.manifest;
          Set.remove (fv c.body) c.var;
        ]

and minus_pattern s pat =
  List.fold (Core.pattern_var_list pat) ~init:s ~f:Set.remove

(* Free classifiers: those of quotes, escapes and @[β], and those of the types
   in annotations, minus the ones a Λ or a crossing binds. A register's
   frontier names are not counted: they are fresh names no binder carries. *)
let rec fcls (t : term) : SS.t =
  match t with
  | Var _ | Int _ | Bool _ | Reg _ -> empty_names
  | Lam { param_ty; body; _ } ->
      Set.union (Ty.free_trans_vars param_ty) (fcls body)
  | LetRec { f_ty; param_ty; fbody; body; _ } ->
      Set.union_list
        (module String)
        [
          Option.value_map f_ty ~default:empty_names ~f:Ty.free_trans_vars;
          Ty.free_trans_vars param_ty;
          fcls fbody;
          fcls body;
        ]
  | App (a, b) | BinOp (_, a, b) | Let { value = a; body = b; _ } ->
      Set.union (fcls a) (fcls b)
  | If (a, b, c) -> Set.union_list (module String) [ fcls a; fcls b; fcls c ]
  | UnOp (_, a) | Proj (a, _) | InsE a | Dispatch a -> fcls a
  | Tuple ts | ArrayLit ts | ArrOp (_, ts) | Gate (_, ts) ->
      Set.union_list (module String) (List.map ts ~f:fcls)
  | Gen { cls; body; _ } -> Set.remove (fcls body) cls
  | Quote { cls; body; _ } | Escape { cls; body } -> Set.add (fcls body) cls
  | InsR (a, beta) -> Set.add (fcls a) (Ty.Transition.name_of beta)
  | Init c | Meas c -> Set.union (fcls c.rhs) (Set.remove (fcls c.body) c.cls)

(* {1 Classifier renaming M[α := β]}

   No rule reads a classifier name, so this changes nothing observable; it is
   done anyway so that code values print and compare as the specification's
   terms. Capture-avoiding over the classifier binders (Λ and the crossings),
   and applied to the types in annotations. *)

let rec rename_cls (a : string) (b : Ty.Transition.t) (t : term) : term =
  let bn = Ty.Transition.name_of b in
  let r = rename_cls a b in
  let cls c = if String.equal c a then bn else c in
  let ty t = Ty.subst_trans_seq a [ b ] t in
  (* A binder named [a] shadows; one named like [b] would capture it. *)
  let under_cls_binder c world body k =
    if String.equal c a then k c body
    else if String.equal c bn then
      let c' = fresh_name c in
      k c' (r (rename_cls c (Ty.Transition.Var (c', Some world)) body))
    else k c (r body)
  in
  match t with
  | Var _ | Int _ | Bool _ | Reg _ -> t
  | Lam { param; param_ty; body } ->
      Lam { param; param_ty = ty param_ty; body = r body }
  | App (m, n) -> App (r m, r n)
  | Let l -> Let { l with value = r l.value; body = r l.body }
  | LetRec l ->
      LetRec
        {
          l with
          f_ty = Option.map l.f_ty ~f:ty;
          param_ty = ty l.param_ty;
          fbody = r l.fbody;
          body = r l.body;
        }
  | If (m, n1, n2) -> If (r m, r n1, r n2)
  | BinOp (op, m, n) -> BinOp (op, r m, r n)
  | UnOp (op, m) -> UnOp (op, r m)
  | Tuple ts -> Tuple (List.map ts ~f:r)
  | Proj (m, i) -> Proj (r m, i)
  | ArrayLit ts -> ArrayLit (List.map ts ~f:r)
  | ArrOp (op, ts) -> ArrOp (op, List.map ts ~f:r)
  | Gate (g, ts) -> Gate (g, List.map ts ~f:r)
  | Gen { cls = c; world; body } ->
      under_cls_binder c world body (fun cls body -> Gen { cls; world; body })
  | Quote q -> Quote { q with cls = cls q.cls; body = r q.body }
  | Escape e -> Escape { cls = cls e.cls; body = r e.body }
  | InsE m -> InsE (r m)
  | InsR (m, (Ty.Transition.Var (c, _) as tr)) ->
      InsR (r m, if String.equal c a then b else tr)
  | Dispatch m -> Dispatch (r m)
  | Init c ->
      let rhs = r c.rhs in
      under_cls_binder c.cls Ty.Transition.DirQ c.body (fun cls body ->
          Init { c with cls; rhs; body })
  | Meas c ->
      let rhs = r c.rhs in
      under_cls_binder c.cls Ty.Transition.DirC c.body (fun cls body ->
          Meas { c with cls; rhs; body })

(* {1 Substitution}

   A simultaneous substitution maps a variable either to a value ([Val]) or to
   another variable ([Ren], the renaming of a binder). Only the first is the
   specification's M[x := v]: it removes [x] from manifests. A renamed binder's
   manifest entries follow the binder instead. Capture is avoided for both
   kinds of binder: term variables, and the classifiers that Λ and the
   crossings bind, since a value can mention a classifier free (a λ holding a
   quote of an enclosing Λ). *)

type binding = Val of term | Ren of string

type sigma = {
  map : binding Map.M(String).t;
  range_fv : SS.t;
  range_fcls : SS.t;
}

let sigma_of_list (l : (string * binding) list) : sigma =
  let map = Map.of_alist_reduce (module String) l ~f:(fun _ b -> b) in
  let range f_val f_ren =
    List.fold l ~init:empty_names ~f:(fun acc (_, b) ->
        match b with
        | Val v -> Set.union acc (f_val v)
        | Ren y -> Set.union acc (f_ren y))
  in
  {
    map;
    range_fv = range fv (Set.singleton (module String));
    range_fcls = range fcls (fun _ -> empty_names);
  }

(* Going under a binder [y]: [y] shadows any entry for it, and if [y] occurs
   free in the range it is renamed so that it captures nothing. *)
let under_binder (s : sigma) (y : string) : sigma * string =
  let map = Map.remove s.map y in
  if Map.is_empty map then ({ s with map }, y)
  else if Set.mem s.range_fv y then
    let y' = fresh_name y in
    ( {
        s with
        map = Map.set map ~key:y ~data:(Ren y');
        range_fv = Set.add s.range_fv y';
      },
      y' )
  else ({ s with map }, y)

let rec under_pattern (s : sigma) (p : Core.pattern) : sigma * Core.pattern =
  match p with
  | PatWildcard -> (s, p)
  | PatVar y ->
      let s, y = under_binder s y in
      (s, PatVar y)
  | PatTuple ps ->
      let s, rev =
        List.fold ps ~init:(s, []) ~f:(fun (s, acc) p ->
            let s, p = under_pattern s p in
            (s, p :: acc))
      in
      (s, PatTuple (List.rev rev))

let subst_manifest (s : sigma) (ys : string list) : string list =
  List.filter_map ys ~f:(fun y ->
      match Map.find s.map y with
      | Some (Val _) -> None
      | Some (Ren y') -> Some y'
      | None -> Some y)

let rec subst (s : sigma) (t : term) : term =
  if Map.is_empty s.map then t
  else
    let r = subst s in
    match t with
    | Var x -> (
        match Map.find s.map x with
        | Some (Val v) -> v
        | Some (Ren y) -> Var y
        | None -> t)
    | Int _ | Bool _ | Reg _ -> t
    | Lam { param; param_ty; body } ->
        let s', param = under_pattern s param in
        Lam { param; param_ty; body = subst s' body }
    | App (a, b) -> App (r a, r b)
    | Let { pat; value; body } ->
        let value = r value in
        let s', pat = under_pattern s pat in
        Let { pat; value; body = subst s' body }
    | LetRec { f; f_ty; param; param_ty; fbody; body } ->
        let s1, f = under_binder s f in
        let s2, param = under_pattern s1 param in
        LetRec
          {
            f;
            f_ty;
            param;
            param_ty;
            fbody = subst s2 fbody;
            body = subst s1 body;
          }
    | If (a, b, c) -> If (r a, r b, r c)
    | BinOp (op, a, b) -> BinOp (op, r a, r b)
    | UnOp (op, a) -> UnOp (op, r a)
    | Tuple ts -> Tuple (List.map ts ~f:r)
    | Proj (a, i) -> Proj (r a, i)
    | ArrayLit ts -> ArrayLit (List.map ts ~f:r)
    | ArrOp (op, ts) -> ArrOp (op, List.map ts ~f:r)
    | Gate (g, ts) -> Gate (g, List.map ts ~f:r)
    | Gen { cls; world; body } ->
        let cls, body = under_cls_binder s cls world body in
        Gen { cls; world; body = r body }
    | Quote q ->
        Quote { q with manifest = subst_manifest s q.manifest; body = r q.body }
    | Escape e -> Escape { e with body = r e.body }
    | InsE a -> InsE (r a)
    | InsR (a, b) -> InsR (r a, b)
    | Dispatch a -> Dispatch (r a)
    | Init c -> Init (subst_crossing s Ty.Transition.DirQ c)
    | Meas c -> Meas (subst_crossing s Ty.Transition.DirC c)

and subst_crossing s world c =
  let rhs = subst s c.rhs in
  let manifest = subst_manifest s c.manifest in
  let cls, body = under_cls_binder s c.cls world c.body in
  let s', var = under_binder s c.var in
  { cls; rhs; manifest; var; body = subst s' body }

(* Going under a classifier binder [c]: renamed in its scope, before the
   substitution, if it occurs free in the range. Unlike a term binder it never
   shadows an entry of the map, which holds term variables only. *)
and under_cls_binder s c world body =
  if Set.mem s.range_fcls c then
    let c' = fresh_name c in
    (c', rename_cls c (Ty.Transition.Var (c', Some world)) body)
  else (c, body)

(* M[p := v] for a pattern binder: componentwise, simultaneously. *)
let subst_pattern (p : Core.pattern) (v : term) (body : term) : term =
  let rec bindings p v =
    match (p, v) with
    | Core.PatVar x, v -> [ (x, Val v) ]
    | Core.PatWildcard, _ -> []
    | Core.PatTuple ps, Tuple vs when List.length ps = List.length vs ->
        List.concat (List.map2_exn ps vs ~f:bindings)
    | Core.PatTuple _, _ ->
        wrong "(w3) tuple pattern against a value of another shape"
  in
  subst (sigma_of_list (bindings p v)) body

let subst1 x v body = subst (sigma_of_list [ (x, Val v) ]) body

(* {1 Values and code} *)

let rec is_ground (t : term) : bool =
  match t with
  | Int _ | Bool _ -> true
  | Tuple ts | ArrayLit ts -> List.for_all ts ~f:is_ground
  | _ -> false

let bool_array (t : term) : bool array option =
  match t with
  | ArrayLit ts ->
      Option.all (List.map ts ~f:(function Bool b -> Some b | _ -> None))
      |> Option.map ~f:Array.of_list
  | _ -> None

(* code_k: a term with no escape back to the level of its quote. *)
let rec is_code (k : int) (t : term) : bool =
  match t with
  | Var _ | Int _ | Bool _ -> true
  | Reg _ -> false
  | Escape { body; _ } -> k >= 2 && is_code (k - 1) body
  | Quote { body; _ } -> is_code (k + 1) body
  | Init c | Meas c -> is_code k c.rhs && is_code (k + 1) c.body
  | Lam { body; _ }
  | UnOp (_, body)
  | Proj (body, _)
  | Gen { body; _ }
  | InsE body
  | InsR (body, _)
  | Dispatch body ->
      is_code k body
  | App (a, b) | BinOp (_, a, b) -> is_code k a && is_code k b
  | Let { value; body; _ } -> is_code k value && is_code k body
  | LetRec { fbody; body; _ } -> is_code k fbody && is_code k body
  | If (a, b, c) -> is_code k a && is_code k b && is_code k c
  | Tuple ts | ArrayLit ts | ArrOp (_, ts) | Gate (_, ts) ->
      List.for_all ts ~f:(is_code k)

let rec is_value (t : term) : bool =
  match t with
  | Int _ | Bool _ | Lam _ | Reg _ -> true
  | Tuple ts | ArrayLit ts -> List.for_all ts ~f:is_value
  | Gen { body; _ } -> is_value body
  | Quote { manifest = []; body; _ } -> is_code 1 body
  | Init { rhs; manifest = []; body; _ } -> is_ground rhs && is_code 1 body
  | Meas { rhs = Reg _; manifest = []; body; _ } -> is_code 1 body
  | _ -> false

(* {1 Constants} *)

let array_elems what = function
  | ArrayLit ts -> ts
  | _ -> wrong "(w3) %s of a value that is not an array" what

let int_arg what = function
  | Int n -> n
  | _ -> wrong "(w3) %s: an integer was expected" what

let check_index i len =
  if i < 0 || i >= len then
    err (Errors.Array_index_out_of_bounds { index = i; length = len })

let array_op (op : array_op) (args : term list) : term =
  match (op, args) with
  | Array_new, [ size; v ] ->
      let n = int_arg "array_new" size in
      if n < 0 then err (Errors.Array_size_negative n);
      ArrayLit (List.init n ~f:(fun _ -> v))
  | Array_get, [ i; a ] ->
      let i = int_arg "array_get" i and ts = array_elems "array_get" a in
      check_index i (List.length ts);
      List.nth_exn ts i
  | Array_set, [ i; v; a ] ->
      let i = int_arg "array_set" i and ts = array_elems "array_set" a in
      check_index i (List.length ts);
      ArrayLit (List.mapi ts ~f:(fun j t -> if j = i then v else t))
  | Array_length, [ a ] -> Int (List.length (array_elems "array_length" a))
  | Array_split, [ i; a ] ->
      let i = int_arg "array_split" i and ts = array_elems "array_split" a in
      let len = List.length ts in
      (* A split point may equal the length (empty right half). *)
      if i < 0 || i > len then
        err (Errors.Array_index_out_of_bounds { index = i; length = len + 1 });
      let l, r = List.split_n ts i in
      Tuple [ ArrayLit l; ArrayLit r ]
  | Array_merge, [ a; b ] ->
      ArrayLit (array_elems "array_merge" a @ array_elems "array_merge" b)
  | _ -> wrong "(w3) array operation with the wrong number of operands"

let prim what = function
  | Int n -> Syntax.Prim_eval.PInt n
  | Bool b -> Syntax.Prim_eval.PBool b
  | _ -> wrong "(w3) %s of a value that is not an integer or a boolean" what

let of_prim = function
  | Syntax.Prim_eval.PInt n -> Int n
  | Syntax.Prim_eval.PBool b -> Bool b

(* A mistyped operand is wrong; [Prim_eval] reports it as a type mismatch. *)
let prim_result f =
  match f () with
  | p -> of_prim p
  | exception Errors.Runtime_error (Errors.Type_mismatch _) ->
      wrong "(w3) operator applied to operands of the wrong kind"

(* {1 Binders under build}

   Entering a binder, build picks a name not in X: the written one if it is not
   there, a fresh one otherwise. *)

let enter_pattern (x : SS.t) (p : Core.pattern) (bodies : term list) :
    Core.pattern * term list * SS.t =
  let renames =
    List.filter_map (Core.pattern_var_list p) ~f:(fun y ->
        if Set.mem x y then Some (y, fresh_name y) else None)
  in
  let rec rename_pattern (p : Core.pattern) : Core.pattern =
    match p with
    | PatWildcard -> p
    | PatVar y -> (
        match List.Assoc.find renames y ~equal:String.equal with
        | Some y' -> PatVar y'
        | None -> p)
    | PatTuple ps -> PatTuple (List.map ps ~f:rename_pattern)
  in
  let p = rename_pattern p in
  let s = sigma_of_list (List.map renames ~f:(fun (y, y') -> (y, Ren y'))) in
  let bodies = List.map bodies ~f:(subst s) in
  let x = List.fold (Core.pattern_var_list p) ~init:x ~f:Set.add in
  (p, bodies, x)

let enter_var x y body =
  match enter_pattern x (Core.PatVar y) [ body ] with
  | Core.PatVar y, [ body ], x -> (y, body, x)
  | _ -> assert false

let same_frontier = List.equal String.equal

(* {1 The three judgements}

   [job] is the one exchange with the device, job(n, g, U…) ▹ bits. *)

type job = register -> bool array

let rec eval ~(job : job) (f : string list) (x : SS.t) (m : term) : term =
  let ev = eval ~job f x in
  match m with
  (* (E-Val) *)
  | Int _ | Bool _ | Lam _ | Reg _ -> m
  (* (w1) *)
  | Var y -> wrong "(w1) variable %s at depth 0" y
  (* (w2) *)
  | Escape _ -> wrong "(w2) escape at depth 0"
  (* (E-App) *)
  | App (m1, n) -> (
      match ev m1 with
      | Lam { param; body = m0; _ } ->
          let v = ev n in
          ev (subst_pattern param v m0)
      | _ -> wrong "(w3) application of a value that is not a λ")
  (* (E-Let) *)
  | Let { pat; value; body } ->
      let v = ev value in
      ev (subst_pattern pat v body)
  (* (E-LetRec): V = λx:σ.(let rec f:τ = λx:σ.M in M) *)
  | LetRec { f = fn; f_ty; param; param_ty; fbody; body } ->
      let v =
        Lam
          {
            param;
            param_ty;
            body = LetRec { f = fn; f_ty; param; param_ty; fbody; body = fbody };
          }
      in
      ev (subst1 fn v body)
  (* (E-If) *)
  | If (c, n1, n2) -> (
      match ev c with
      | Bool true -> ev n1
      | Bool false -> ev n2
      | _ -> wrong "(w3) condition is not a boolean")
  (* (E-Op); division by zero is err, raised by [Prim_eval] *)
  | BinOp (op, a, b) ->
      let v1 = ev a in
      let v2 = ev b in
      prim_result (fun () ->
          Syntax.Prim_eval.apply_binop op (prim "operator" v1)
            (prim "operator" v2))
  | UnOp (op, a) ->
      let v = ev a in
      prim_result (fun () -> Syntax.Prim_eval.apply_unop op (prim "operator" v))
  (* (E-Tuple) *)
  | Tuple ts -> Tuple (map_lr ts ~f:ev)
  (* (E-Array) *)
  | ArrayLit ts -> ArrayLit (map_lr ts ~f:ev)
  (* (E-Proj) *)
  | Proj (a, i) -> (
      match ev a with
      | Tuple vs when i >= 0 && i < List.length vs -> List.nth_exn vs i
      | _ -> wrong "(w3) projection %d of a value that is not such a tuple" i)
  (* (E-ArrOp) *)
  | ArrOp (op, args) -> array_op op (map_lr args ~f:ev)
  (* (E-Gen) *)
  | Gen { cls; world; body } -> Gen { cls; world; body = ev body }
  (* (E-Quote) *)
  | Quote { cls; manifest; body } ->
      Quote { cls; manifest; body = build ~job f x 1 body }
  (* (E-InsE) *)
  | InsE a -> (
      match ev a with
      | Gen { body = Quote { manifest = []; body = c; _ }; _ } -> ev c
      | _ -> wrong "(w3) @[] of a value that is not Λα.▶α[] c")
  (* (E-InsR) *)
  | InsR (a, beta) -> (
      match ev a with
      | Gen { cls; body = v; _ } -> rename_cls cls beta v
      | _ -> wrong "(w3) @[β] of a value that is not Λα.v")
  (* (E-Init); the continuation binds [var], so build enters it like (B-Abs) *)
  | Init { cls; var; rhs; manifest; body } -> (
      match ev rhs with
      | g when Option.is_some (bool_array g) ->
          let var, body, x' = enter_var x var body in
          Init { cls; var; rhs = g; manifest; body = build ~job f x' 1 body }
      | _ -> wrong "(w3) init of a value that is not an array of booleans")
  (* (E-Meas) *)
  | Meas { cls; var; rhs; manifest; body } -> (
      match ev rhs with
      | Reg r as reg when same_frontier r.frontier f ->
          let var, body, x' = enter_var x var body in
          Meas { cls; var; rhs = reg; manifest; body = build ~job f x' 1 body }
      | _ ->
          wrong "(w4) meas of a value that is not a register of this frontier")
  (* (E-Gate) *)
  | Gate (g, args) -> (
      let indices, reg =
        match List.rev args with
        | reg :: rev_indices -> (List.rev rev_indices, reg)
        | [] -> wrong "(w3) gate without operands"
      in
      let ps =
        map_lr indices ~f:(fun i ->
            match ev i with
            | Int p -> p
            | _ -> wrong "(w3) gate index that is not an integer")
      in
      match ev reg with
      | Reg r when same_frontier r.frontier f ->
          Jit.Residual.ok g ~nqubits:r.nqubits ps;
          Reg { r with gates = Jit.Residual.stmt g ps :: r.gates }
      | _ ->
          wrong "(w4) gate on a value that is not a register of this frontier")
  (* (E-Disp) *)
  | Dispatch a ->
      let u = ev a in
      dispatch ~job f x u

and build ~(job : job) (f : string list) (x : SS.t) (k : int) (m : term) : term
    =
  let b = build ~job f x k in
  match m with
  (* (B-Var) *)
  | Var _ -> m
  (* (B-Lit) *)
  | Int _ | Bool _ -> m
  (* (B-Abs) *)
  | Lam { param; param_ty; body } -> (
      match enter_pattern x param [ body ] with
      | param, [ body ], x' ->
          Lam { param; param_ty; body = build ~job f x' k body }
      | _ -> assert false)
  (* (B-Cong), App *)
  | App (m1, n) ->
      let c1 = b m1 in
      let c2 = b n in
      App (c1, c2)
  (* (B-Cong), Let: the binder as in (B-Abs) *)
  | Let { pat; value; body } -> (
      let value = b value in
      match enter_pattern x pat [ body ] with
      | pat, [ body ], x' -> Let { pat; value; body = build ~job f x' k body }
      | _ -> assert false)
  (* (B-Cong), LetRec: [f] is bound in both parts, the parameter in the λ *)
  | LetRec { f = fn; f_ty; param; param_ty; fbody; body } -> (
      match enter_pattern x (Core.PatVar fn) [ fbody; body ] with
      | Core.PatVar fn, [ fbody; body ], x1 -> (
          match enter_pattern x1 param [ fbody ] with
          | param, [ fbody ], x2 ->
              let fbody = build ~job f x2 k fbody in
              let body = build ~job f x1 k body in
              LetRec { f = fn; f_ty; param; param_ty; fbody; body }
          | _ -> assert false)
      | _ -> assert false)
  (* (B-Cong), the other constructors *)
  | If (c, n1, n2) ->
      let c = b c in
      let n1 = b n1 in
      let n2 = b n2 in
      If (c, n1, n2)
  | BinOp (op, l, r) ->
      let l = b l in
      let r = b r in
      BinOp (op, l, r)
  | UnOp (op, a) -> UnOp (op, b a)
  | Tuple ts -> Tuple (map_lr ts ~f:b)
  | Proj (a, i) -> Proj (b a, i)
  | ArrayLit ts -> ArrayLit (map_lr ts ~f:b)
  | ArrOp (op, ts) -> ArrOp (op, map_lr ts ~f:b)
  | Gate (g, ts) -> Gate (g, map_lr ts ~f:b)
  | Gen { cls; world; body } -> Gen { cls; world; body = b body }
  | InsE a -> InsE (b a)
  | InsR (a, beta) -> InsR (b a, beta)
  | Dispatch a -> Dispatch (b a)
  (* (B-Quote) *)
  | Quote { cls; manifest; body } ->
      Quote { cls; manifest; body = build ~job f x (k + 1) body }
  (* (B-Cross) *)
  | Init c -> Init (build_crossing ~job f x k c)
  | Meas c -> Meas (build_crossing ~job f x k c)
  (* (B-Esc1) *)
  | Escape { body; _ } when k = 1 -> (
      match eval ~job f x body with
      | Quote { body = c; _ } -> c
      | _ -> wrong "(w3) escape of a value that is not code")
  (* (B-EscS) *)
  | Escape { cls; body } -> Escape { cls; body = build ~job f x (k - 1) body }
  (* (w6) *)
  | Reg _ -> wrong "(w6) build met a register"

and build_crossing ~job f x k (c : crossing) : crossing =
  let rhs = build ~job f x k c.rhs in
  let var, body, x' = enter_var x c.var c.body in
  { c with rhs; var; body = build ~job f x' (k + 1) body }

and dispatch ~(job : job) (f : string list) (x : SS.t) (u : term) : term =
  match u with
  (* (D-Ground) *)
  | u when is_ground u -> u
  (* (D-Quote) *)
  | Gen { body = Quote { manifest = []; body = c; _ }; _ } ->
      let u' = eval ~job f x c in
      dispatch ~job f x u'
  (* (D-Init) *)
  | Init { cls = gamma; var; rhs; manifest = []; body = c }
    when Option.is_some (bool_array rhs) ->
      let g0 = Option.value_exn (bool_array rhs) in
      let gamma_hat = fresh_name gamma in
      let f' = f @ [ gamma_hat ] in
      let r0 =
        Reg { frontier = f'; nqubits = Array.length g0; init = g0; gates = [] }
      in
      let c =
        rename_cls gamma
          (Ty.Transition.Var (gamma_hat, Some Ty.Transition.DirQ))
          c
      in
      let u' = eval ~job f' x (subst1 var r0 c) in
      dispatch ~job f' x u'
  (* (D-Meas) *)
  | Meas { cls = delta; var; rhs = Reg r; manifest = []; body = c }
    when same_frontier r.frontier f ->
      let bits = job r in
      let delta_hat = fresh_name delta in
      let f' = f @ [ delta_hat ] in
      let bits =
        ArrayLit (Array.to_list (Array.map bits ~f:(fun b -> Bool b)))
      in
      let c =
        rename_cls delta
          (Ty.Transition.Var (delta_hat, Some Ty.Transition.DirC))
          c
      in
      let u' = eval ~job f' x (subst1 var bits c) in
      dispatch ~job f' x u'
  (* (w5) *)
  | _ -> wrong "(w5) dispatch of a value no rule of ⤋ applies to"

(* {1 From Core} *)

let rec of_core (t : Core.term) : term =
  match t with
  | Var { name; _ } -> Var name
  | Int n -> Int n
  | Bool b -> Bool b
  | Abs { param; param_ty; body; _ } ->
      Lam { param; param_ty; body = of_core body }
  | App { func; arg; _ } -> App (of_core func, of_core arg)
  | Let { pat; value; body; _ } ->
      Let { pat; value = of_core value; body = of_core body }
  | LetRec { var; var_ty; value; body; _ } -> (
      match strip_ascription value with
      | Abs { param; param_ty; body = fbody; _ } ->
          LetRec
            {
              f = var;
              f_ty = var_ty;
              param;
              param_ty;
              fbody = of_core fbody;
              body = of_core body;
            }
      | _ -> wrong "let rec %s whose right-hand side is not a λ" var)
  | BinOp { op; left; right; _ } -> BinOp (op, of_core left, of_core right)
  | UnOp { op; arg; _ } -> UnOp (op, of_core arg)
  | If { cond; then_branch; else_branch; _ } ->
      If (of_core cond, of_core then_branch, of_core else_branch)
  | ArrayNew { size; init; _ } ->
      ArrOp (Array_new, [ of_core size; of_core init ])
  | ArrayGet { arr; idx; _ } -> ArrOp (Array_get, [ of_core idx; of_core arr ])
  | ArraySet { arr; idx; value; _ } ->
      ArrOp (Array_set, [ of_core idx; of_core value; of_core arr ])
  | ArrayLength { arr; _ } -> ArrOp (Array_length, [ of_core arr ])
  | ArraySplit { arr; idx; _ } ->
      ArrOp (Array_split, [ of_core idx; of_core arr ])
  | ArrayMerge { arr1; arr2; _ } ->
      ArrOp (Array_merge, [ of_core arr1; of_core arr2 ])
  | ArrayLit { elements; _ } -> ArrayLit (List.map elements ~f:of_core)
  | Tuple { elements; _ } -> Tuple (List.map elements ~f:of_core)
  | TupleProj { tuple; index; _ } -> Proj (of_core tuple, index)
  | Gate1 { gate; target; state; _ } ->
      Gate (Jit.Residual.One gate, [ of_core target; of_core state ])
  | Gate2 { gate; control; target; state; _ } ->
      Gate
        ( Jit.Residual.Two gate,
          [ of_core control; of_core target; of_core state ] )
  | Gate3 { gate; control1; control2; target; state; _ } ->
      Gate
        ( Jit.Residual.Three gate,
          [ of_core control1; of_core control2; of_core target; of_core state ]
        )
  | Ascribe { expr; _ } -> of_core expr
  | TransGen { trans_var; body; _ }
    when Typing.Predicates.is_crossing_body trans_var body ->
      crossing_of_core trans_var body
  | TransGen { trans_var; direction; body; _ } ->
      Gen { cls = trans_var; world = direction; body = of_core body }
  | Quote { trans_var; capturing; body; _ } ->
      Quote
        {
          cls = trans_var;
          manifest = Option.value capturing ~default:[];
          body = of_core body;
        }
  | Unquote { trans_var; code; _ } ->
      Escape { cls = trans_var; body = of_core code }
  | TransInst { expr; trans_seq = []; _ } -> InsE (of_core expr)
  | TransInst { expr; trans_seq = [ beta ]; _ } -> InsR (of_core expr, beta)
  | TransInst _ -> wrong "instantiation with more than one classifier"
  | Dispatch { code; _ } -> Dispatch (of_core code)
  | LetInit { trans_var; _ } | LetMeas { trans_var; _ } ->
      wrong "crossing at %s outside its gen" trans_var

and strip_ascription : Core.term -> Core.term = function
  | Ascribe { expr; _ } -> strip_ascription expr
  | t -> t

(* [gen γ { let p1 = e1 in … let-init[γ] x = M1 in M2 }] becomes
   [let p1 = e1 in … init γ. x = M1 [ȳ] in M2] (see the header). *)
and crossing_of_core gamma (body : Core.term) : term =
  match body with
  | Let { pat; value; body; _ } ->
      Let { pat; value = of_core value; body = crossing_of_core gamma body }
  | LetInit { var; init_state; capturing; body; _ } ->
      Init
        {
          cls = gamma;
          var;
          rhs = of_core init_state;
          manifest = Option.value capturing ~default:[];
          body = of_core body;
        }
  | LetMeas { var; quantum_val; capturing; body; _ } ->
      Meas
        {
          cls = gamma;
          var;
          rhs = of_core quantum_val;
          manifest = Option.value capturing ~default:[];
          body = of_core body;
        }
  | _ -> wrong "crossing at %s without its let-init/let-meas" gamma

(* {1 Back to Core, for display and comparison} *)

let rec to_core (t : term) : Core.term =
  match t with
  | Var name -> Var { name; ty = None }
  | Int n -> Int n
  | Bool b -> Bool b
  | Lam { param; param_ty; body } ->
      Abs { param; param_ty; body = to_core body; ty = None }
  | App (a, b) -> App { func = to_core a; arg = to_core b; ty = None }
  | Let { pat; value; body } ->
      Let
        {
          pat;
          var_ty = None;
          value = to_core value;
          body = to_core body;
          ty = None;
        }
  | LetRec { f; f_ty; param; param_ty; fbody; body } ->
      LetRec
        {
          var = f;
          var_ty = f_ty;
          value = Abs { param; param_ty; body = to_core fbody; ty = None };
          body = to_core body;
          ty = None;
        }
  | If (c, a, b) ->
      If
        {
          cond = to_core c;
          then_branch = to_core a;
          else_branch = to_core b;
          ty = None;
        }
  | BinOp (op, a, b) ->
      BinOp { op; left = to_core a; right = to_core b; ty = None }
  | UnOp (op, a) -> UnOp { op; arg = to_core a; ty = None }
  | Tuple ts -> Tuple { elements = List.map ts ~f:to_core; ty = None }
  | Proj (a, index) -> TupleProj { tuple = to_core a; index; ty = None }
  | ArrayLit ts -> ArrayLit { elements = List.map ts ~f:to_core; ty = None }
  | ArrOp (op, ts) -> (
      match (op, List.map ts ~f:to_core) with
      | Array_new, [ size; init ] -> ArrayNew { size; init; ty = None }
      | Array_get, [ idx; arr ] -> ArrayGet { arr; idx; ty = None }
      | Array_set, [ idx; value; arr ] ->
          ArraySet { arr; idx; value; ty = None }
      | Array_length, [ arr ] -> ArrayLength { arr; ty = None }
      | Array_split, [ idx; arr ] -> ArraySplit { arr; idx; ty = None }
      | Array_merge, [ arr1; arr2 ] -> ArrayMerge { arr1; arr2; ty = None }
      | _ -> wrong "array operation with the wrong number of operands")
  | Gate (g, ts) -> (
      match (g, List.map ts ~f:to_core) with
      | One gate, [ target; state ] -> Gate1 { gate; target; state; ty = None }
      | Two gate, [ control; target; state ] ->
          Gate2 { gate; control; target; state; ty = None }
      | Three gate, [ control1; control2; target; state ] ->
          Gate3 { gate; control1; control2; target; state; ty = None }
      | _ -> wrong "gate with the wrong number of operands")
  | Gen { cls; world; body } ->
      TransGen
        { trans_var = cls; direction = world; body = to_core body; ty = None }
  | Quote { cls; manifest; body } ->
      Quote
        {
          trans_var = cls;
          capturing = Some manifest;
          body = to_core body;
          ty = None;
        }
  | Escape { cls; body } ->
      Unquote { trans_var = cls; code = to_core body; ty = None }
  | InsE a -> TransInst { expr = to_core a; trans_seq = []; ty = None }
  | InsR (a, beta) ->
      TransInst { expr = to_core a; trans_seq = [ beta ]; ty = None }
  | Dispatch a -> Dispatch { code = to_core a; ty = None }
  | Init c ->
      TransGen
        {
          trans_var = c.cls;
          direction = Ty.Transition.DirQ;
          body =
            LetInit
              {
                trans_var = c.cls;
                var = c.var;
                var_ty = None;
                init_state = to_core c.rhs;
                capturing = Some c.manifest;
                body = to_core c.body;
                ty = None;
              };
          ty = None;
        }
  | Meas c ->
      TransGen
        {
          trans_var = c.cls;
          direction = Ty.Transition.DirC;
          body =
            LetMeas
              {
                trans_var = c.cls;
                var = c.var;
                var_ty = None;
                quantum_val = to_core c.rhs;
                capturing = Some c.manifest;
                body = to_core c.body;
                ty = None;
              };
          ty = None;
        }
  (* Core has no register; it only shows up when reporting a stuck state. *)
  | Reg r ->
      Var
        {
          name =
            Printf.sprintf "<register: %d qubits, %d gates>" r.nqubits
              (List.length r.gates);
          ty = None;
        }

(* {1 Public interface} *)

type value =
  | VInt of int
  | VBool of bool
  | VArray of value array
  | VTuple of value list
  | VFun of term
  | VCode of term

type env = value Map.M(String).t

let empty_env : env = Map.empty (module String)

let rec value_of_term (t : term) : value =
  match t with
  | Int n -> VInt n
  | Bool b -> VBool b
  | ArrayLit ts -> VArray (Array.of_list (List.map ts ~f:value_of_term))
  | Tuple ts -> VTuple (List.map ts ~f:value_of_term)
  | Lam _ -> VFun t
  | Gen _ | Quote _ | Init _ | Meas _ -> VCode t
  | _ -> wrong "result is not a value of the classical frontier"

let rec term_of_value (v : value) : term =
  match v with
  | VInt n -> Int n
  | VBool b -> Bool b
  | VArray vs -> ArrayLit (Array.to_list (Array.map vs ~f:term_of_value))
  | VTuple vs -> Tuple (List.map vs ~f:term_of_value)
  | VFun t | VCode t -> t

let run ?(backend = Jit.Backend.Internal) (m : term) : term =
  let job (r : register) =
    Jit.Residual.measure backend
      { Jit.Residual.nqubits = r.nqubits; init = r.init; gates = r.gates }
  in
  let v = eval ~job [] empty_names m in
  if not (is_value v) then
    wrong "evaluation ended in a term that is not a value";
  v

let eval ?backend (env : env) (t : Core.term) : value =
  let m = of_core t in
  let m =
    subst
      (sigma_of_list
         (List.map (Map.to_alist env) ~f:(fun (y, v) ->
              (y, Val (term_of_value v)))))
      m
  in
  value_of_term (run ?backend m)

let value_to_term (v : value) : Core.term = to_core (term_of_value v)

let rec string_of_value = function
  | VInt n -> Int.to_string n
  | VBool b -> Bool.to_string b
  | VArray arr ->
      "["
      ^ String.concat ~sep:"; "
          (Array.to_list (Array.map arr ~f:string_of_value))
      ^ "]"
  | VTuple [] -> "()"
  | VTuple vs ->
      "(" ^ String.concat ~sep:", " (List.map vs ~f:string_of_value) ^ ")"
  | VFun t -> Printf.sprintf "<fun: %s>" (Core.string_of_term (to_core t))
  | VCode t -> Printf.sprintf "<code: %s>" (Core.string_of_term (to_core t))

let rec alpha_equal_value v1 v2 =
  match (v1, v2) with
  | VInt a, VInt b -> a = b
  | VBool a, VBool b -> Bool.equal a b
  | VArray a, VArray b ->
      Array.length a = Array.length b
      && Array.for_alli a ~f:(fun i e -> alpha_equal_value e b.(i))
  | VTuple a, VTuple b -> List.equal alpha_equal_value a b
  | VFun a, VFun b | VCode a, VCode b ->
      (* Not [Core.alpha_equal]: that one rejects a name re-bound to another
         partner, and (E-LetRec)'s value re-binds its parameter. *)
      Syntax.Code_alpha.equivalent ~free:Exact (to_core a) (to_core b)
  | _ -> false
