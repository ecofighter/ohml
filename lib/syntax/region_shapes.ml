open! Base

(* A region [let] value is "pure-classical normalisable" when it is a
   [Tuple]/[TupleProj]/[Array*] form or an [Ascribe] over one: the evaluators
   evaluate it call-by-value with its operands in order, so atomising its
   operands is sound CBV normalisation. Every other shape (gates, applications,
   lambdas, nested lets, the staging forms) is one region ANF dispatches on and
   stays as written; a Quantum stage has no conditionals or recursion. *)
let rec is_pure_classical_region_value (t : Core.term) : bool =
  match t with
  | Core.Tuple { elements = []; _ } -> false (* unit is an atom *)
  | Core.Tuple _ | Core.TupleProj _ | Core.ArrayLit _ | Core.ArrayNew _
  | Core.ArrayGet _ | Core.ArraySet _ | Core.ArrayLength _ | Core.ArraySplit _
  | Core.ArrayMerge _ ->
      true
  | Core.Ascribe { expr; _ } -> is_pure_classical_region_value expr
  | _ -> false

(* A quantum stage has no arithmetic operators (the typing rule rejects them),
   so evaluating a value-shaped argument cannot raise. The guard
   [is_atom arg || effect_free arg] on direct-Abs-head β relies on this: such an
   arg may be substituted or discarded without changing eval's result. Gates,
   App/If/Let, and barriers are conservatively rejected: strict evaluation may
   raise, or a stage barrier must not be relocated. *)
let rec effect_free (t : Core.term) : bool =
  match t with
  | Core.Int _ | Core.Bool _ | Core.Var _ | Core.Abs _ -> true
  | Core.Tuple { elements; _ } | Core.ArrayLit { elements; _ } ->
      List.for_all elements ~f:effect_free
  | Core.TupleProj { tuple; _ } -> effect_free tuple
  | Core.Ascribe { expr; _ } -> effect_free expr
  | _ -> false
(* Gates must stay NOT effect_free even though their operands cannot raise:
   [Semantics.Eval]'s gate arms raise [Invalid_gate_arguments] on an
   out-of-bounds index, too few qubits, or a control/target collision, which
   this syntactic predicate cannot see. Treating a gate as effect_free would let
   (C1) erase a discarded out-of-bounds gate, so eval of the source program
   would raise while eval of its normal form returns a value. *)
