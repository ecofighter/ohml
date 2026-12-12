open! Base
module Core = Syntax.Core

(* The rules are those that can apply at a quantum frontier (Theorem W+):
   (E-Val), (E-App), (E-Let), (E-Tuple), (E-Proj), (E-Gen), (E-Quote) with the
   whole build judgement, (E-InsE), (E-InsR), (E-Meas) and (E-Gate). The
   evaluation is call by value, left to right, as in the specification: a
   computation whose result is dropped still runs, and fails if a gate in it
   fails ok_κ. *)

let wrong = Value.wrong

(* A quantum frontier F·γ̂ is told apart from every other by its fresh γ̂, so a
   number per (D-Init) identifies it. *)
let frontiers = ref 0

let new_frontier () =
  Int.incr frontiers;
  !frontiers

(* OCaml does not promise an order for [List.map]; premises run left to
   right. *)
let map_lr l ~f = List.rev (List.fold l ~init:[] ~f:(fun acc a -> f a :: acc))

let rec bind (env : Value.env) (p : Core.pattern) (v : Value.t) : Value.env =
  match (p, v) with
  | PatVar x, v -> Map.set env ~key:x ~data:v
  | PatWildcard, _ -> env
  | PatTuple ps, VTuple vs when List.length ps = List.length vs ->
      List.fold2_exn ps vs ~init:env ~f:bind
  | PatTuple _, _ -> wrong "(w3) tuple pattern against a value of another shape"

let rec eval ~(frontier : int) (env : Value.env) (t : Core.term) : Value.t =
  let ev = eval ~frontier env in
  match t with
  (* (E-Val) *)
  | Int n -> VInt n
  | Bool b -> VBool b
  (* A function keeps the whole environment: it is persistent, so this costs
     nothing, while restricting it to the λ's free variables costs the λ's
     size at every evaluation, quadratic in a chain of nested λs. It holds no
     more than it should for long: a function never leaves its segment (it is
     not a literal, and a segment's result is a crossing or ground). *)
  | Abs { param; body; _ } -> VLam { param; body; env }
  (* The value a variable is bound to; (w1) if it is a binder of a build in
     progress *)
  | Var { name; _ } -> (
      match Map.find env name with
      | Some (VSym x) -> wrong "(w1) variable %s at depth 0" x
      | Some v -> v
      | None -> wrong "(w1) %s is free in a quantum segment" name)
  | Ascribe { expr; _ } -> ev expr
  (* (E-App) *)
  | App { func; arg; _ } -> (
      let f = ev func in
      let v = ev arg in
      match f with
      | VLam { param; body; env } -> eval ~frontier (bind env param v) body
      | _ -> wrong "(w3) application of a value that is not a λ")
  (* (E-Let) *)
  | Let { pat; value; body; _ } ->
      let v = ev value in
      eval ~frontier (bind env pat v) body
  (* (E-Tuple) *)
  | Tuple { elements; _ } -> VTuple (map_lr elements ~f:ev)
  (* (E-Proj) *)
  | TupleProj { tuple; index; _ } -> (
      match ev tuple with
      | VTuple vs when index >= 0 && index < List.length vs ->
          List.nth_exn vs index
      | _ ->
          wrong "(w3) projection %d of a value that is not such a tuple" index)
  (* (E-Meas), with the lets ANF put in front of the crossing *)
  | TransGen { trans_var; body; _ }
    when Typing.Predicates.is_crossing_body trans_var body ->
      crossing ~frontier env trans_var body
  (* (E-Gen) *)
  | TransGen { trans_var; direction; body; _ } ->
      VGen { trans_var; dir = direction; value = ev body }
  (* (E-Quote) *)
  | Quote { trans_var; body; _ } ->
      VCode { cls = trans_var; code = build ~frontier env body }
  (* (E-InsE) *)
  | TransInst { expr; trans_seq = []; _ } -> (
      match ev expr with
      | VGen { value = VCode { code; _ }; _ } -> run ~frontier code []
      | _ -> wrong "(w3) @[] of a value that is not Λα.▶α c")
  (* (E-InsR): the identity, since nothing reads a classifier *)
  | TransInst { expr; trans_seq = [ _ ]; _ } -> (
      match ev expr with
      | VGen { value; _ } -> value
      | _ -> wrong "(w3) @[β] of a value that is not Λα.v")
  | TransInst _ -> wrong "instantiation with more than one classifier"
  (* (E-Gate) *)
  | Gate1 { gate; target; state; _ } ->
      apply ~frontier env (One gate) [ target ] state
  | Gate2 { gate; control; target; state; _ } ->
      apply ~frontier env (Two gate) [ control; target ] state
  | Gate3 { gate; control1; control2; target; state; _ } ->
      apply ~frontier env (Three gate) [ control1; control2; target ] state
  (* (w2) *)
  | Unquote _ -> wrong "(w2) escape at depth 0"
  | LetInit { trans_var; _ } | LetMeas { trans_var; _ } ->
      wrong "a crossing at %s outside its gen" trans_var
  | If _ | LetRec _ | BinOp _ | UnOp _ | ArrayLit _ | ArrayNew _ | ArrayGet _
  | ArraySet _ | ArrayLength _ | ArraySplit _ | ArrayMerge _ | Dispatch _ ->
      wrong "a classical construct at a quantum frontier: %s"
        (Core.string_of_term t)

(* (B-Esc1) evaluates an escape's body at the frontier where the quote is
   built. *)
and build ~frontier env body =
  Staging.build ~escape:(fun env m -> eval ~frontier env m) env body

and apply ~frontier env (g : Jit.Residual.gate) (indices : Core.term list)
    (state : Core.term) : Value.t =
  let ps =
    map_lr indices ~f:(fun i ->
        match eval ~frontier env i with
        | VInt p -> p
        | _ -> wrong "(w3) gate index that is not an integer")
  in
  match eval ~frontier env state with
  | VQubits r when r.frontier = frontier ->
      Jit.Residual.ok g ~nqubits:r.nqubits ps;
      VQubits { r with gates = Jit.Residual.stmt g ps :: r.gates }
  | _ -> wrong "(w4) gate on a value that is not a register of this frontier"

(* The right-hand side is evaluated, then the continuation, which binds [var],
   is built at depth 1: the classical code that runs after the measurement,
   with the values it captures. *)
and crossing ~frontier env cls (body : Core.term) : Value.t =
  match body with
  | Let { pat; value; body; _ } ->
      let v = eval ~frontier env value in
      crossing ~frontier (bind env pat v) cls body
  | LetMeas { var; quantum_val; body = cont; _ } -> (
      match eval ~frontier env quantum_val with
      | VQubits r as reg when r.frontier = frontier ->
          let var' = Staging.fresh_symbol var in
          let code =
            build ~frontier (Map.set env ~key:var ~data:(VSym var')) cont
          in
          VMeas { cls; var = var'; reg; code }
      | _ ->
          wrong "(w4) meas of a value that is not a register of this frontier")
  | LetInit _ -> wrong "(E-Init) at a quantum frontier"
  | _ -> wrong "a crossing at %s without its let-meas" cls

and run ~frontier (code : Value.code) (params : (string * Value.t) list) :
    Value.t =
  let env =
    List.fold params ~init:code.lits ~f:(fun env (x, v) ->
        Map.set env ~key:x ~data:v)
  in
  eval ~frontier env code.tm
