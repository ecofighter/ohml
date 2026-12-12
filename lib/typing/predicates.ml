open! Base
open Context

let stages_compatible binding_stage current_stage =
  List.equal Ty.Transition.equal binding_stage current_stage

(* Captured (Δ-licensed) variables keep their original binding stage in [env];
   they are not re-stamped at the boundary stage they persist across. So the
   [binding_stage] disjunct over-approximates for Δ members; that is sound for
   the Gen check only because TransGen rejects re-binding an already-bound
   transition variable before this is consulted. Any use of [binding_stage] as a
   world/stage oracle for a variable must also consult [ctx.delta]. *)
let trans_var_in_context alpha ctx =
  Map.exists ctx.env ~f:(fun (ty, binding_stage) ->
      Set.mem (Ty.free_trans_vars ty) alpha
      || List.exists binding_stage ~f:(function Ty.Transition.Var (name, _) ->
          String.equal name alpha))

let trans_var_in_stage alpha stage =
  List.exists stage ~f:(function Ty.Transition.Var (name, _) ->
      String.equal name alpha)

(* Shallow on purpose: function returns and code bodies are not inspected, so
   this alone is not a persistability check (see [is_code_like]). *)
let rec is_type_valid_in_world ty world =
  match ty with
  | Ty.TQubits -> Ty.World.equal world Ty.World.Quantum
  | Ty.TArray _ -> Ty.World.equal world Ty.World.Classical
  | Ty.TTuple ts -> List.for_all ts ~f:(fun t -> is_type_valid_in_world t world)
  | _ -> true

(* Thesis def:persistable, quantum clause. A crossing layer [∀×] never
   persists: a stopped init/meas holds a register, so carrying it into a later
   stage would keep two registers alive at once. [Int]/[Bool] and closed quantum code
   are exactly the values that can appear as constants in the flat gate
   sequence ([Jit.Quantum_resolved.t]) accumulated for the quantum stage. A
   function never persists: it is usable only at the stage that binds it, so
   its world is always the world it is applied in. A non-code [forall] would
   capture a closure, and an open code body has no faithful runtime image;
   rejecting both here turns runtime divergences into a compile-time type
   error. The direction must be [DirQ]: classical code is inlined, so capturing
   it at a quantum-entering crossing would reach the runtime as an
   unmarshalable closure even when unused.

   Checked not only at the crossing but at every Δ-licensed use in the Quantum
   world (Var rule): a licence stays on the stack through nested crossings
   until an escape pops it, so a classically captured value stays referable
   past a nested quantum-entering boundary and must be re-checked where it is
   used.

   A [TVar] is the return-type placeholder of an unannotated let rec in its
   first pass. Admitting it is sound because that pass is never the verdict:
   the let rec case of [Elab_core] rejects a final type that still holds a
   placeholder and elaborates the definition again with the final type, where
   this check sees the real type. *)
let is_quantum_capturable_type ty =
  match ty with
  | Ty.TInt | Ty.TBool | Ty.TVar _ -> true
  | Ty.TForallTrans
      ( alpha,
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (Ty.Transition.Var (alpha', _), _) )
    when String.equal alpha alpha' ->
      is_closed_well_formed_classically ty
  | _ -> false

(* Code-like types: data and suspended code, never a function, a register or a
   crossing layer outside a [⊳]. A function is excluded because a closure
   carried to a later stage could be applied in a world other than the one it
   was built in: a quantum-stage closure that touches a register would run its
   gates after the measurement. Under a [⊳] anything goes, since that is code
   that runs only when opened at its own stage. A [TVar] is a let-rec
   placeholder that is elaborated again once resolved. *)
let rec is_code_like = function
  | Ty.TInt | Ty.TBool | Ty.TVar _ | Ty.TCode _ | Ty.TCodeSeq _ -> true
  | Ty.TArray t -> is_code_like t
  | Ty.TTuple ts -> List.for_all ts ~f:is_code_like
  | Ty.TForallTrans (_, _, Ty.Quote, body) -> is_code_like body
  | Ty.TForallTrans (_, _, Ty.Crossing, _) | Ty.TQubits | Ty.TFun _ -> false

(* Thesis def:persistable, classical clause. No marshaling step exists (the
   classical interpreter already holds the value), but only code-like values
   persist. Closedness is required because an open [Code q tau] is only ever
   dead data: using it needs a splice into stage [q], where
   [is_quantum_capturable_type] already demands classifier-closed code; the
   well-formedness check is what keeps a register out of classical code. See
   docs/design/persistability-capturing.md. *)
let is_classically_capturable_type ty =
  is_code_like (Ty.normalize_code_seq ty)
  && is_closed_well_formed_classically ty

(* Only through data and quote quantifiers: a function is refused for being a
   function, and a crossing under a [⊳] belongs to code that has not run. *)
let rec has_crossing_layer = function
  | Ty.TForallTrans (_, _, Ty.Crossing, _) -> true
  | Ty.TForallTrans (_, _, Ty.Quote, body) -> has_crossing_layer body
  | Ty.TArray t -> has_crossing_layer t
  | Ty.TTuple ts -> List.exists ts ~f:has_crossing_layer
  | Ty.TInt | Ty.TBool | Ty.TQubits | Ty.TFun _ | Ty.TCode _ | Ty.TCodeSeq _
  | Ty.TVar _ ->
      false

let refusal_reason ty ~default =
  if has_crossing_layer ty then
    "a crossing layer ∀× does not persist; only dispatch opens it"
  else default

(* The persistability filter is required, not cosmetic: over-capturing is
   unsound because the crossing validates each capture by persistability. *)
let infer_capturing ctx ~entered_world ~body : string list =
  let fvs = Syntax.Core.free_term_vars body in
  Set.to_list
    (Set.filter fvs ~f:(fun x ->
         match lookup ctx.env x with
         | None -> false
         | Some (t, binding_stage) -> (
             stage_is_prefix ~prefix:binding_stage ctx.current_stage
             &&
             match entered_world with
             | Ty.World.Quantum -> is_quantum_capturable_type t
             | Ty.World.Classical -> is_classically_capturable_type t)))

(* Looks through [Let] bodies because ANF may place a [let] between the two. *)
let rec is_crossing_body trans_var = function
  | Syntax.Core.LetInit { trans_var = tv; _ }
  | Syntax.Core.LetMeas { trans_var = tv; _ } ->
      String.equal tv trans_var
  | Syntax.Core.Let { body; _ } -> is_crossing_body trans_var body
  | _ -> false

let crossing_sites trans_var term =
  let rec go acc (t : Syntax.Core.term) =
    match t with
    | Var _ | Int _ | Bool _ -> acc
    | LetInit { trans_var = tv; init_state; body; _ } ->
        let acc = if String.equal tv trans_var then acc + 1 else acc in
        go (go acc init_state) body
    | LetMeas { trans_var = tv; quantum_val; body; _ } ->
        let acc = if String.equal tv trans_var then acc + 1 else acc in
        go (go acc quantum_val) body
    | Abs { body; _ }
    | TransGen { body; _ }
    | Quote { body; _ }
    | Unquote { code = body; _ }
    | UnOp { arg = body; _ }
    | ArrayLength { arr = body; _ }
    | TupleProj { tuple = body; _ }
    | Ascribe { expr = body; _ }
    | TransInst { expr = body; _ }
    | Dispatch { code = body; _ } ->
        go acc body
    | App { func = a; arg = b; _ }
    | Let { value = a; body = b; _ }
    | LetRec { value = a; body = b; _ }
    | BinOp { left = a; right = b; _ }
    | ArrayNew { size = a; init = b; _ }
    | ArrayGet { arr = a; idx = b; _ }
    | ArraySplit { arr = a; idx = b; _ }
    | ArrayMerge { arr1 = a; arr2 = b; _ }
    | Gate1 { target = a; state = b; _ } ->
        go (go acc a) b
    | If { cond; then_branch; else_branch; _ } ->
        go (go (go acc cond) then_branch) else_branch
    | ArraySet { arr; idx; value; _ } -> go (go (go acc arr) idx) value
    | Gate2 { control; target; state; _ } ->
        go (go (go acc control) target) state
    | Gate3 { control1; control2; target; state; _ } ->
        go (go (go (go acc control1) control2) target) state
    | Tuple { elements; _ } | ArrayLit { elements; _ } ->
        List.fold elements ~init:acc ~f:go
  in
  go 0 term

let rec is_ground = function
  | Ty.TInt | Ty.TBool | Ty.TVar _ -> true
  | Ty.TArray t -> is_ground t
  | Ty.TTuple ts -> List.for_all ts ~f:is_ground
  | Ty.TQubits | Ty.TFun _ | Ty.TCode _ | Ty.TForallTrans _ | Ty.TCodeSeq _ ->
      false
