(* Aliased before [open! Base], which shadows the sibling [Error] module with
   [Base.Error]. *)
module Err = Error
open! Base

type ty = Ty.t
type type_env = (ty * Ty.Stage.t) Map.M(String).t
type classifier_kind = Quote_classifier | Crossing_classifier

type classifier = {
  dir : Ty.Transition.direction;
  bound_at : Ty.Stage.t;
  kind : classifier_kind;
}

type delta = Set.M(String).t list

type type_context = {
  env : type_env;
  current_stage : Ty.Stage.t;
  trans_vars : classifier Map.M(String).t;
  delta : delta;
}

let empty_env = Map.empty (module String)
let empty_trans_vars = Map.empty (module String)
let empty_delta = []

let stage_is_prefix ~prefix stage =
  List.is_prefix stage ~prefix ~equal:Ty.Transition.equal

(* One frame per transition of the current stage, innermost first: a crossing
   pushes the names its manifest grants as it enters a stage, and an escape pops
   that frame as it returns, so a licence never outlives the stage it was
   granted for and the contents of an escape cannot use a licence granted
   further in. *)
let delta_enter delta names = Set.of_list (module String) names :: delta
let delta_leave = function [] -> [] | _ :: outer -> outer

(* Only frames entered above the binding stage can have captured the variable;
   a frame further out names a different variable that a shadowing binder
   hides. *)
let delta_licenses delta x ~binding_stage =
  let frames_above = List.length delta - List.length binding_stage in
  List.exists (List.take delta frames_above) ~f:(fun frame -> Set.mem frame x)

let extend env x t stage = Map.set env ~key:x ~data:(t, stage)
let extend_env_with_type env x t = extend env x t Ty.Stage.empty
let current_world ctx = Ty.Stage.world_of ctx.current_stage

let bind_classifier ctx name dir kind =
  {
    ctx with
    trans_vars =
      Map.set ctx.trans_vars ~key:name
        ~data:{ dir; bound_at = ctx.current_stage; kind };
  }

(* Stage well-formedness: a stage A·α is formed only when α is bound at A.
   Nesting a quote of the same classifier, or quoting a classifier bound at
   another stage, would let a code value run at a stage its classifier was not
   generalised over. [construct] names the stage-extending construct. *)
let check_pushable ctx ~construct name =
  match Map.find ctx.trans_vars name with
  | None -> ()
  | Some { dir; bound_at; _ } ->
      if not (List.equal Ty.Transition.equal bound_at ctx.current_stage) then
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf
                   "Cannot use %s %s at stage %s: %s is bound at stage %s (a \
                    classifier can only be pushed onto the stage that binds \
                    it)"
                   construct
                   (Ty.Transition.string_of_t
                      (Ty.Transition.Var (name, Some dir)))
                   (Ty.Stage.string_of ctx.current_stage)
                   name
                   (Ty.Stage.string_of bound_at))))

let resolve_trans ctx trans =
  match trans with
  | Ty.Transition.Var (name, _dir) -> (
      match Map.find ctx.trans_vars name with
      | Some { dir; _ } -> Ty.Transition.Var (name, Some dir)
      | None ->
          (* Left unresolved on purpose: the @[...] check downstream reports
             the unbound name. *)
          trans)

let resolve_trans_seq ctx seq = List.map seq ~f:(resolve_trans ctx)

let extend_ctx ctx x t =
  let binding_stage = ctx.current_stage in
  {
    ctx with
    env = extend ctx.env x t binding_stage;
    (* Binding does not touch Δ: only the three crossings extend it. *)
  }

let lookup env x = Map.find env x

let check_capture_scope ctx var_name binding_stage =
  if not (stage_is_prefix ~prefix:binding_stage ctx.current_stage) then
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf
               "Cannot capture variable %s: it is bound at stage %s, which is \
                not a prefix of the capturing stage %s"
               var_name
               (Ty.Stage.string_of binding_stage)
               (Ty.Stage.string_of ctx.current_stage))))

(* The unbound-reference error is defensive: the desugarer's [check_annot]
   already rejects free annotation transitions. *)
let resolve_ty (trans_vars : Ty.Transition.direction Map.M(String).t)
    (ty : Ty.t) : Ty.t =
  let resolve_ref scope (Ty.Transition.Var (name, _)) =
    match Map.find scope name with
    | Some d -> Ty.Transition.Var (name, Some d)
    | None ->
        raise
          (Err.Type_error
             (Err.Message
                (Printf.sprintf "Unbound transition variable in annotation: %s"
                   name)))
  in
  let rec go scope ty =
    match ty with
    | Ty.TInt | Ty.TBool | Ty.TQubits | Ty.TVar _ -> ty
    | Ty.TArray t -> Ty.TArray (go scope t)
    | Ty.TTuple ts -> Ty.TTuple (List.map ts ~f:(go scope))
    | Ty.TFun (a, b) -> Ty.TFun (go scope a, go scope b)
    | Ty.TForallTrans (alpha, dir, kind, body) ->
        let scope' = Map.set scope ~key:alpha ~data:dir in
        Ty.TForallTrans (alpha, dir, kind, go scope' body)
    | Ty.TCode (tr, t) -> Ty.TCode (resolve_ref scope tr, go scope t)
    | Ty.TCodeSeq (ts, t) ->
        Ty.TCodeSeq (List.map ts ~f:(resolve_ref scope), go scope t)
  in
  go trans_vars ty

let world_of_dir = function
  | Ty.Transition.DirQ -> Ty.World.Quantum
  | Ty.Transition.DirC -> Ty.World.Classical

(* Stage-indexed type well-formedness. The arrow carries no world: every arrow
   written at a stage is a function of that stage's world, so its argument and
   result are checked there, which is what rejects [Int -> Qubits] at a
   Classical stage. *)
exception Ill_formed of string

let well_formed_at trans_vars stage ty =
  let fail reason = raise (Ill_formed reason) in
  let rec go scope stage t =
    let mode = Ty.Stage.world_of stage in
    match t with
    | Ty.TInt | Ty.TBool | Ty.TVar _ -> ()
    | Ty.TQubits ->
        if not (Ty.World.equal mode Ty.World.Quantum) then
          fail "Qubits needs a Quantum stage"
    | Ty.TArray elem ->
        if not (Ty.World.equal mode Ty.World.Classical) then
          fail "Array needs a Classical stage";
        go scope stage elem
    | Ty.TTuple ts -> List.iter ts ~f:(go scope stage)
    | Ty.TFun (arg, res) ->
        go scope stage arg;
        go scope stage res
    | Ty.TCodeSeq _ -> go scope stage (Ty.normalize_code_seq t)
    | Ty.TCode (Ty.Transition.Var (name, _), body) -> (
        match Map.find scope name with
        | None -> fail (Printf.sprintf "Code %s names no classifier" name)
        | Some { kind = Crossing_classifier; _ } ->
            fail
              (Printf.sprintf
                 "Code %s needs a quote classifier, but %s is a crossing \
                  classifier"
                 name name)
        | Some { dir; bound_at; kind = Quote_classifier } ->
            if not (List.equal Ty.Transition.equal bound_at stage) then
              fail
                (Printf.sprintf
                   "Code %s needs %s bound at stage %s, but it is bound at \
                    stage %s"
                   name name (Ty.Stage.string_of stage)
                   (Ty.Stage.string_of bound_at));
            go scope (stage @ [ Ty.Transition.Var (name, Some dir) ]) body)
    | Ty.TForallTrans (alpha, dir, Ty.Quote, body) ->
        let scope =
          Map.set scope ~key:alpha
            ~data:{ dir; bound_at = stage; kind = Quote_classifier }
        in
        go scope stage body
    | Ty.TForallTrans (alpha, dir, Ty.Crossing, body) -> (
        let written =
          Ty.Transition.string_of_t (Ty.Transition.Var (alpha, Some dir))
        in
        match body with
        | Ty.TCode (Ty.Transition.Var (alpha', _), inner)
          when String.equal alpha alpha' ->
            if Ty.World.equal (world_of_dir dir) mode then
              fail
                (Printf.sprintf
                   "xforall %s needs a world other than %s, the world of stage \
                    %s"
                   written
                   (Ty.World.string_of_t mode)
                   (Ty.Stage.string_of stage));
            let scope =
              Map.set scope ~key:alpha
                ~data:{ dir; bound_at = stage; kind = Crossing_classifier }
            in
            go scope (stage @ [ Ty.Transition.Var (alpha, Some dir) ]) inner
        | _ ->
            fail
              (Printf.sprintf "xforall %s must be followed by Code %s" written
                 alpha))
  in
  go trans_vars stage ty

let check_well_formed ?(subject = "Type annotation") ctx ty =
  try well_formed_at ctx.trans_vars ctx.current_stage ty
  with Ill_formed reason ->
    raise
      (Err.Type_error
         (Err.Message
            (Printf.sprintf "%s %s is not well-formed at stage %s: %s" subject
               (Ty.string_of ty)
               (Ty.Stage.string_of ctx.current_stage)
               reason)))

(* A closed type names no classifier from outside, so whether it is formed
   depends only on the world it is written in, and the empty stage stands for
   every classical one. *)
let is_closed_well_formed_classically ty =
  Set.is_empty (Ty.free_trans_vars ty)
  &&
  match well_formed_at empty_trans_vars Ty.Stage.empty ty with
  | () -> true
  | exception Ill_formed _ -> false

let resolve_annot ctx ty =
  resolve_ty (Map.map ctx.trans_vars ~f:(fun { dir; _ } -> dir)) ty

let elab_annot ctx ty =
  let ty = resolve_annot ctx ty in
  check_well_formed ctx ty;
  ty

let elab_annot_opt ctx = Option.map ~f:(elab_annot ctx)

let rec bind_pattern ctx pat ty =
  match (pat, ty) with
  | Syntax.Core.PatVar x, t -> extend_ctx ctx x t
  | Syntax.Core.PatWildcard, _ -> ctx
  | Syntax.Core.PatTuple [], Ty.TTuple [] -> ctx
  | Syntax.Core.PatTuple pats, Ty.TTuple tys
    when List.length pats = List.length tys ->
      List.fold2_exn pats tys ~init:ctx ~f:(fun ctx p t -> bind_pattern ctx p t)
  | Syntax.Core.PatTuple _, Ty.TTuple _ ->
      raise (Err.Type_error (Err.Message "Pattern arity mismatch"))
  | Syntax.Core.PatTuple _, _ ->
      raise (Err.Type_error (Err.Message "Tuple pattern requires tuple type"))

(* A later binding of a name would silently hide an earlier one of the same
   pattern, so the calculus takes the variables of one pattern to be distinct;
   this is checked before the type so that the answer does not depend on it. *)
let check_pattern ctx pat ty =
  (match
     List.find_a_dup ~compare:String.compare (Syntax.Core.pattern_var_list pat)
   with
  | Some name ->
      raise
        (Err.Type_error
           (Err.Message
              (Printf.sprintf "Variable %s is bound more than once in a pattern"
                 name)))
  | None -> ());
  bind_pattern ctx pat ty
