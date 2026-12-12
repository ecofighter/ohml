open! Base

module World = struct
  module T = struct
    type t = Quantum | Classical [@@deriving equal, compare, sexp]
  end

  include T
  include Comparable.Make (T)

  let string_of_t = function Quantum -> "Quantum" | Classical -> "Classical"
end

module Transition = struct
  type direction = DirQ | DirC [@@deriving equal, compare, sexp]

  module T = struct
    type t = Var of string * direction option
    [@@deriving equal, compare, sexp]
  end

  include T
  include Comparable.Make (T)

  let direction_of = function
    | Var (_, Some d) -> d
    | Var (_, None) ->
        invalid_arg "Transition.direction_of: unresolved transition variable"

  let name_of = function Var (name, _) -> name
  let string_of_direction = function DirQ -> "Q" | DirC -> "C"

  let string_of_t = function
    | Var (name, Some dir) -> name ^ "@" ^ string_of_direction dir
    | Var (name, None) -> name ^ "@?"
end

module TransitionSeq = struct
  type t = Transition.t list
end

module Stage = struct
  type t = Transition.t list

  let empty = []

  let world_of stage =
    let rec compute current_world = function
      | [] -> current_world
      | Transition.Var (_, Some Transition.DirQ) :: rest ->
          compute World.Quantum rest
      | Transition.Var (_, Some Transition.DirC) :: rest ->
          compute World.Classical rest
      | Transition.Var (_, None) :: _ ->
          invalid_arg "Stage.world_of: unresolved transition in stage"
    in
    compute World.Classical stage

  let can_push trans stage =
    let world = world_of stage in
    match (world, Transition.direction_of trans) with
    | World.Classical, Transition.DirQ -> true
    | World.Quantum, Transition.DirC -> true
    | _ -> false

  let push trans stage =
    if can_push trans stage then stage @ [ trans ]
    else
      let world = world_of stage in
      let world_str = World.string_of_t world in
      let trans_str = Transition.string_of_t trans in
      raise
        (Errors.Transition_error
           (Printf.sprintf "Cannot push transition %s at %s stage" trans_str
              world_str))

  let push_unchecked trans stage = stage @ [ trans ]

  let pop stage =
    match List.rev stage with
    | [] -> None
    | last :: rest -> Some (last, List.rev rest)

  let string_of stage =
    "["
    ^ String.concat ~sep:"; " (List.map stage ~f:Transition.string_of_t)
    ^ "]"
end

type forall_kind = Quote | Crossing [@@deriving compare, sexp, equal]

type t =
  | TInt
  | TBool
  | TArray of t
  | TTuple of t list
  | TQubits
  | TFun of t * t
  | TCode of Transition.t * t
  | TForallTrans of string * Transition.direction * forall_kind * t
  | TCodeSeq of Transition.t list * t
  | TVar of int
[@@deriving compare, sexp, equal]

let next_tvar_id = ref 0

let fresh_tvar () =
  let id = !next_tvar_id in
  next_tvar_id := id + 1;
  TVar id

let rec alpha_rename_trans_impl old_name new_name ty =
  let rename = alpha_rename_trans_impl old_name new_name in
  let rename_trans = function
    | Transition.Var (name, dir) when String.equal name old_name ->
        Transition.Var (new_name, dir)
    | tr -> tr
  in
  match ty with
  | TInt | TBool | TQubits | TVar _ -> ty
  | TArray t -> TArray (rename t)
  | TTuple ts -> TTuple (List.map ts ~f:rename)
  | TFun (t1, t2) -> TFun (rename t1, rename t2)
  | TCode (trans, t) -> TCode (rename_trans trans, rename t)
  | TCodeSeq (ts, t) -> TCodeSeq (List.map ts ~f:rename_trans, rename t)
  | TForallTrans (alpha, dir, kind, t) ->
      if String.equal alpha old_name then ty
      else TForallTrans (alpha, dir, kind, rename t)

let rec trans_names_into acc = function
  | TInt | TBool | TQubits | TVar _ -> acc
  | TArray t -> trans_names_into acc t
  | TTuple ts -> List.fold ts ~init:acc ~f:trans_names_into
  | TFun (t1, t2) -> trans_names_into (trans_names_into acc t1) t2
  | TCode (tr, t) -> trans_names_into (Set.add acc (Transition.name_of tr)) t
  | TCodeSeq (ts, t) ->
      trans_names_into
        (List.fold ts ~init:acc ~f:(fun a tr ->
             Set.add a (Transition.name_of tr)))
        t
  | TForallTrans (alpha, _, _, t) -> trans_names_into (Set.add acc alpha) t

(* Renaming [alpha2] to [alpha1] in [body2] is capture-free only when [alpha1]
   occurs nowhere in [body2]: a free [alpha1] there would become bound, and an
   inner [forall alpha1] would capture renamed occurrences. Otherwise both
   sides open to a reserved name, which occurs in neither body. The common
   case keeps [alpha1] so no name is minted on the elaboration hot path. *)
let open_forall_pair alpha1 body1 alpha2 body2 =
  if String.equal alpha1 alpha2 then (body1, body2)
  else if
    not (Set.mem (trans_names_into (Set.empty (module String)) body2) alpha1)
  then (body1, alpha_rename_trans_impl alpha2 alpha1 body2)
  else
    let z = Fresh.fresh_reserved alpha1 in
    ( alpha_rename_trans_impl alpha1 z body1,
      alpha_rename_trans_impl alpha2 z body2 )

(* [alpha_equal], [matches_annotation] and [compat] are deliberately three
   separate traversals, not one parameterised comparison: they are
   behavior-sensitive (they differ in the [TForallTrans], [TVar], [TCode] and
   [TCodeSeq] arms), test-pinned, and on the elaboration hot path. *)
let rec alpha_equal t1 t2 =
  match (t1, t2) with
  | TInt, TInt -> true
  | TBool, TBool -> true
  | TQubits, TQubits -> true
  | TArray a, TArray b -> alpha_equal a b
  | TTuple ts1, TTuple ts2 ->
      List.length ts1 = List.length ts2
      && List.for_all2_exn ts1 ts2 ~f:alpha_equal
  | TFun (a1, r1), TFun (a2, r2) -> alpha_equal a1 a2 && alpha_equal r1 r2
  | TCode (tr1, t1'), TCode (tr2, t2') ->
      Transition.equal tr1 tr2 && alpha_equal t1' t2'
  | ( TForallTrans (alpha1, dir1, kind1, body1),
      TForallTrans (alpha2, dir2, kind2, body2) ) ->
      Transition.equal_direction dir1 dir2
      && equal_forall_kind kind1 kind2
      &&
      let body1, body2 = open_forall_pair alpha1 body1 alpha2 body2 in
      alpha_equal body1 body2
  | TCodeSeq (ts1, t1'), TCodeSeq (ts2, t2') ->
      List.length ts1 = List.length ts2
      && List.for_all2_exn ts1 ts2 ~f:Transition.equal
      && alpha_equal t1' t2'
  | TVar id1, TVar id2 -> Int.equal id1 id2
  | _, _ -> false

(* [alpha_equal], except that a written [Quote] quantifier also matches a
   [Crossing] one: a crossing layer is written [forall] in a let annotation or
   an ascription, and the elaborator keeps the actual type. *)
let rec matches_annotation ~written actual =
  let go written actual = matches_annotation ~written actual in
  match (written, actual) with
  | TInt, TInt -> true
  | TBool, TBool -> true
  | TQubits, TQubits -> true
  | TArray a, TArray b -> go a b
  | TTuple ts1, TTuple ts2 ->
      List.length ts1 = List.length ts2 && List.for_all2_exn ts1 ts2 ~f:go
  | TFun (a1, r1), TFun (a2, r2) -> go a1 a2 && go r1 r2
  | TCode (tr1, t1'), TCode (tr2, t2') -> Transition.equal tr1 tr2 && go t1' t2'
  | ( TForallTrans (alpha1, dir1, kind1, body1),
      TForallTrans (alpha2, dir2, kind2, body2) ) ->
      Transition.equal_direction dir1 dir2
      && (equal_forall_kind kind1 kind2 || equal_forall_kind kind1 Quote)
      &&
      let body1, body2 = open_forall_pair alpha1 body1 alpha2 body2 in
      go body1 body2
  | TCodeSeq (ts1, t1'), TCodeSeq (ts2, t2') ->
      List.length ts1 = List.length ts2
      && List.for_all2_exn ts1 ts2 ~f:Transition.equal
      && go t1' t2'
  | TVar id1, TVar id2 -> Int.equal id1 id2
  | _, _ -> false

let rec compat t1 t2 =
  match (t1, t2) with
  | TVar _, _ | _, TVar _ -> true
  | TInt, TInt | TBool, TBool | TQubits, TQubits -> true
  | TArray a, TArray b -> compat a b
  | TTuple ts1, TTuple ts2 ->
      List.length ts1 = List.length ts2 && List.for_all2_exn ts1 ts2 ~f:compat
  | TFun (a1, r1), TFun (a2, r2) -> compat a1 a2 && compat r1 r2
  | TCode (tr1, t1'), TCode (tr2, t2') ->
      String.equal (Transition.name_of tr1) (Transition.name_of tr2)
      && Transition.equal_direction
           (Transition.direction_of tr1)
           (Transition.direction_of tr2)
      && compat t1' t2'
  | TForallTrans (a1, d1, kind1, b1), TForallTrans (a2, d2, kind2, b2) ->
      Transition.equal_direction d1 d2
      && equal_forall_kind kind1 kind2
      &&
      let b1, b2 = open_forall_pair a1 b1 a2 b2 in
      compat b1 b2
  | TCodeSeq (ts1, t1'), TCodeSeq (ts2, t2') ->
      List.length ts1 = List.length ts2
      && List.for_all2_exn ts1 ts2 ~f:(fun t1 t2 ->
          Transition.equal_direction
            (Transition.direction_of t1)
            (Transition.direction_of t2))
      && compat t1' t2'
  | _, _ -> false

let rec merge t1 t2 =
  match (t1, t2) with
  | TVar _, t | t, TVar _ -> t
  | TFun (a1, r1), TFun (a2, r2) -> TFun (merge a1 a2, merge r1 r2)
  | TTuple ts1, TTuple ts2 -> TTuple (List.map2_exn ts1 ts2 ~f:merge)
  | TArray a, TArray b -> TArray (merge a b)
  | TCode (tr, t1'), TCode (_, t2') -> TCode (tr, merge t1' t2')
  | TForallTrans (a, d, kind, b1), TForallTrans (_, _, _, b2) ->
      TForallTrans (a, d, kind, merge b1 b2)
  | TCodeSeq (ts, t1'), TCodeSeq (_, t2') -> TCodeSeq (ts, merge t1' t2')
  | _ -> t1

let rec contains_tvar = function
  | TVar _ -> true
  | TFun (a, b) -> contains_tvar a || contains_tvar b
  | TArray t | TCode (_, t) -> contains_tvar t
  | TTuple ts -> List.exists ts ~f:contains_tvar
  | TForallTrans (_, _, _, t) -> contains_tvar t
  | TCodeSeq (_, t) -> contains_tvar t
  | TInt | TBool | TQubits -> false

let rec normalize_code_seq = function
  | TCodeSeq ([], ty) -> normalize_code_seq ty
  | TCodeSeq (t :: ts, ty) -> TCode (t, normalize_code_seq (TCodeSeq (ts, ty)))
  | TCode (t, inner) -> TCode (t, normalize_code_seq inner)
  | TFun (a, b) -> TFun (normalize_code_seq a, normalize_code_seq b)
  | TForallTrans (v, d, kind, inner) ->
      TForallTrans (v, d, kind, normalize_code_seq inner)
  | TArray inner -> TArray (normalize_code_seq inner)
  | TTuple ts -> TTuple (List.map ~f:normalize_code_seq ts)
  | (TInt | TBool | TQubits | TVar _) as t -> t

let rec string_of = function
  | TInt -> "Int"
  | TBool -> "Bool"
  | TArray t -> Printf.sprintf "Array %s" (string_of_arg t)
  | TTuple [] -> "Unit"
  | TTuple ts ->
      let type_strs = List.map ts ~f:string_of_arg in
      String.concat ~sep:" * " type_strs
  | TQubits -> "Qubits"
  | TFun (t1, t2) -> Printf.sprintf "%s -> %s" (string_of_arg t1) (string_of t2)
  | TCode (trans, t) ->
      Printf.sprintf "⊳%s %s" (Transition.string_of_t trans) (string_of_arg t)
  | TForallTrans (alpha, dir, kind, t) ->
      let prefix = match kind with Quote -> "∀" | Crossing -> "∀×" in
      Printf.sprintf "%s%s@%s. %s" prefix alpha
        (Transition.string_of_direction dir)
        (string_of t)
  | TCodeSeq (ts, t) ->
      let ts_str =
        String.concat ~sep:", " (List.map ts ~f:Transition.string_of_t)
      in
      Printf.sprintf "⊳[%s] %s" ts_str (string_of_arg t)
  | TVar id -> Printf.sprintf "?%d" id

and string_of_arg = function
  | TFun _ as t -> Printf.sprintf "(%s)" (string_of t)
  | TTuple (_ :: _ :: _) as t -> Printf.sprintf "(%s)" (string_of t)
  | TArray _ as t -> Printf.sprintf "(%s)" (string_of t)
  | TCode _ as t -> Printf.sprintf "(%s)" (string_of t)
  | TCodeSeq _ as t -> Printf.sprintf "(%s)" (string_of t)
  | TForallTrans _ as t -> Printf.sprintf "(%s)" (string_of t)
  | t -> string_of t

let pp fmt t = Stdlib.Format.pp_print_string fmt (string_of t)

let free_trans_vars_in_seq (seq : Transition.t list) : Set.M(String).t =
  List.fold seq
    ~init:(Set.empty (module String))
    ~f:(fun acc tr ->
      match tr with Transition.Var (name, _) -> Set.add acc name)

let rec free_trans_vars ty =
  match ty with
  | TInt | TBool | TQubits | TVar _ -> Set.empty (module String)
  | TArray t -> free_trans_vars t
  | TTuple ts ->
      List.fold ts
        ~init:(Set.empty (module String))
        ~f:(fun acc t -> Set.union acc (free_trans_vars t))
  | TFun (t1, t2) -> Set.union (free_trans_vars t1) (free_trans_vars t2)
  | TCode (Transition.Var (name, _), t) -> Set.add (free_trans_vars t) name
  | TCodeSeq (ts, t) ->
      Set.union (free_trans_vars_in_seq ts) (free_trans_vars t)
  | TForallTrans (alpha, _dir, _kind, t) -> Set.remove (free_trans_vars t) alpha

let alpha_rename_trans = alpha_rename_trans_impl

let rec subst_trans_seq var_name trans_seq ty =
  match ty with
  | TInt | TBool | TQubits | TVar _ -> ty
  | TArray t -> TArray (subst_trans_seq var_name trans_seq t)
  | TTuple ts -> TTuple (List.map ts ~f:(subst_trans_seq var_name trans_seq))
  | TFun (t1, t2) ->
      TFun
        ( subst_trans_seq var_name trans_seq t1,
          subst_trans_seq var_name trans_seq t2 )
  | TCode (code_trans, t) -> (
      match code_trans with
      | Transition.Var (name, _) when String.equal name var_name ->
          let inner_t = subst_trans_seq var_name trans_seq t in
          List.fold_right trans_seq ~init:inner_t ~f:(fun tr acc ->
              TCode (tr, acc))
      | _ -> TCode (code_trans, subst_trans_seq var_name trans_seq t))
  | TCodeSeq (ts, t) ->
      let expand_tr tr =
        match tr with
        | Transition.Var (name, _) when String.equal name var_name -> trans_seq
        | _ -> [ tr ]
      in
      let expanded_ts = List.concat_map ts ~f:expand_tr in
      TCodeSeq (expanded_ts, subst_trans_seq var_name trans_seq t)
  | TForallTrans (alpha, dir, kind, t) ->
      if String.equal alpha var_name then ty
      else
        let fvs = free_trans_vars_in_seq trans_seq in
        if Set.mem fvs alpha then
          let alpha' = Fresh.fresh_reserved alpha in
          let t' = alpha_rename_trans alpha alpha' t in
          TForallTrans (alpha', dir, kind, subst_trans_seq var_name trans_seq t')
        else
          TForallTrans (alpha, dir, kind, subst_trans_seq var_name trans_seq t)
