open! Base

let pattern_vars (pat : Core.pattern) : string list =
  let rec go acc = function
    | Core.PatVar v -> v :: acc
    | Core.PatWildcard -> acc
    | Core.PatTuple ps -> List.fold ps ~init:acc ~f:go
  in
  List.rev (go [] pat)

type name_info = {
  binders : string list;
      (** every binder occurrence; order deterministic but unspecified *)
  free : Set.M(String).t;
      (** names with a free occurrence (Var or capturing) *)
  trans : Set.M(String).t;
      (** transition-variable names (disjoint namespace); seeds the avoid-set in
          uniquify so fresh picks miss transition names *)
}

(** One traversal collecting binder occurrences, free names and transition
    variable names. [capturing] entries count as uses, mirroring
    [Core.free_term_vars]. *)
let collect_names (term : Core.term) : name_info =
  let binders = ref [] in
  let trans = ref (Set.empty (module String)) in
  let empty = Set.empty (module String) in
  let bind bound names =
    List.iter names ~f:(fun n -> binders := n :: !binders);
    List.fold names ~init:bound ~f:Set.add
  in
  let use bound name =
    if Set.mem bound name then empty else Set.singleton (module String) name
  in
  let uses bound names =
    List.fold names ~init:empty ~f:(fun acc n -> Set.union acc (use bound n))
  in
  let rec go bound (t : Core.term) : Set.M(String).t =
    match t with
    | Core.Var { name; _ } -> use bound name
    | Core.Int _ | Core.Bool _ -> empty
    | Core.Abs { param; body; _ } -> go (bind bound (pattern_vars param)) body
    | Core.App { func; arg; _ } -> Set.union (go bound func) (go bound arg)
    | Core.Let { pat; value; body; _ } ->
        Set.union (go bound value) (go (bind bound (pattern_vars pat)) body)
    | Core.LetRec { var; value; body; _ } ->
        let bound = bind bound [ var ] in
        Set.union (go bound value) (go bound body)
    | Core.BinOp { left; right; _ } ->
        Set.union (go bound left) (go bound right)
    | Core.UnOp { arg; _ } -> go bound arg
    | Core.If { cond; then_branch; else_branch; _ } ->
        Set.union (go bound cond)
          (Set.union (go bound then_branch) (go bound else_branch))
    | Core.Tuple { elements; _ } | Core.ArrayLit { elements; _ } ->
        List.fold elements ~init:empty ~f:(fun acc e ->
            Set.union acc (go bound e))
    | Core.TupleProj { tuple; _ } -> go bound tuple
    | Core.ArrayNew { size; init; _ } ->
        Set.union (go bound size) (go bound init)
    | Core.ArrayGet { arr; idx; _ } | Core.ArraySplit { arr; idx; _ } ->
        Set.union (go bound arr) (go bound idx)
    | Core.ArraySet { arr; idx; value; _ } ->
        Set.union (go bound arr) (Set.union (go bound idx) (go bound value))
    | Core.ArrayLength { arr; _ } -> go bound arr
    | Core.ArrayMerge { arr1; arr2; _ } ->
        Set.union (go bound arr1) (go bound arr2)
    | Core.LetInit { trans_var; var; init_state; capturing; body; _ } ->
        trans := Set.add !trans trans_var;
        Set.union (go bound init_state)
          (Set.union
             (uses bound (Option.value capturing ~default:[]))
             (go (bind bound [ var ]) body))
    | Core.LetMeas { trans_var; var; quantum_val; capturing; body; _ } ->
        trans := Set.add !trans trans_var;
        Set.union (go bound quantum_val)
          (Set.union
             (uses bound (Option.value capturing ~default:[]))
             (go (bind bound [ var ]) body))
    | Core.Quote { trans_var; capturing; body; _ } ->
        trans := Set.add !trans trans_var;
        Set.union
          (uses bound (Option.value capturing ~default:[]))
          (go bound body)
    | Core.Unquote { trans_var; code; _ } ->
        trans := Set.add !trans trans_var;
        go bound code
    | Core.Gate1 { target; state; _ } ->
        Set.union (go bound target) (go bound state)
    | Core.Gate2 { control; target; state; _ } ->
        Set.union (go bound control)
          (Set.union (go bound target) (go bound state))
    | Core.Gate3 { control1; control2; target; state; _ } ->
        Set.union
          (Set.union (go bound control1) (go bound control2))
          (Set.union (go bound target) (go bound state))
    | Core.Ascribe { expr; _ } -> go bound expr
    | Core.TransGen { trans_var; body; _ } ->
        trans := Set.add !trans trans_var;
        go bound body
    | Core.TransInst { expr; _ } -> go bound expr
    | Core.Dispatch { code; _ } -> go bound code
  in
  let free = go empty term in
  { binders = List.rev !binders; free; trans = !trans }

let check_barendregt (term : Core.term) : (unit, string) Result.t =
  let { binders; free; _ } = collect_names term in
  let rec check seen = function
    | [] -> Ok ()
    | b :: rest ->
        if Set.mem seen b then
          Error (Printf.sprintf "duplicate binder name: %s" b)
        else if Set.mem free b then
          Error (Printf.sprintf "binder %s collides with a free name" b)
        else check (Set.add seen b) rest
  in
  check (Set.empty (module String)) binders

let uniquify (term : Core.term) : Core.term =
  let info = collect_names term in
  (* [avoid]: every name in the program (binders, free, trans vars) plus all
     fresh picks - candidates for fresh names must miss it entirely.
     [claimed]: binder names chosen so far - a binder keeps its name only if
     no earlier binder claimed it and it is not free anywhere in the
     program (the two Barendregt conditions). *)
  let avoid =
    ref
      (Set.union
         (Set.of_list (module String) info.binders)
         (Set.union info.free info.trans))
  in
  let claimed = ref (Set.empty (module String)) in
  let pick (x : string) : string =
    if (not (Set.mem !claimed x)) && not (Set.mem info.free x) then (
      claimed := Set.add !claimed x;
      x)
    else
      let rec try_k k =
        let candidate = Printf.sprintf "%s_%d" x k in
        if Set.mem !avoid candidate then try_k (k + 1) else candidate
      in
      let fresh = try_k 0 in
      avoid := Set.add !avoid fresh;
      claimed := Set.add !claimed fresh;
      fresh
  in
  let bind_var rho v =
    let v' = pick v in
    (Map.set rho ~key:v ~data:v', v')
  in
  let bind_pattern rho pat =
    let rec go rho = function
      | Core.PatVar v ->
          let rho, v' = bind_var rho v in
          (rho, Core.PatVar v')
      | Core.PatWildcard -> (rho, Core.PatWildcard)
      | Core.PatTuple ps ->
          let rho, ps = List.fold_map ps ~init:rho ~f:go in
          (rho, Core.PatTuple ps)
    in
    go rho pat
  in
  let ref_name rho n = Map.find rho n |> Option.value ~default:n in
  let rec go rho (t : Core.term) : Core.term =
    match t with
    | Core.Var { name; ty } -> Core.Var { name = ref_name rho name; ty }
    | Core.Int _ | Core.Bool _ -> t
    | Core.Abs { param; param_ty; body; ty } ->
        let rho, param = bind_pattern rho param in
        Core.Abs { param; param_ty; body = go rho body; ty }
    | Core.App { func; arg; ty } ->
        Core.App { func = go rho func; arg = go rho arg; ty }
    | Core.Let { pat; var_ty; value; body; ty } ->
        let value = go rho value in
        let rho, pat = bind_pattern rho pat in
        Core.Let { pat; var_ty; value; body = go rho body; ty }
    | Core.LetRec { var; var_ty; value; body; ty } ->
        let rho, var = bind_var rho var in
        Core.LetRec
          { var; var_ty; value = go rho value; body = go rho body; ty }
    | Core.BinOp { op; left; right; ty } ->
        Core.BinOp { op; left = go rho left; right = go rho right; ty }
    | Core.UnOp { op; arg; ty } -> Core.UnOp { op; arg = go rho arg; ty }
    | Core.If { cond; then_branch; else_branch; ty } ->
        Core.If
          {
            cond = go rho cond;
            then_branch = go rho then_branch;
            else_branch = go rho else_branch;
            ty;
          }
    | Core.Tuple { elements; ty } ->
        Core.Tuple { elements = List.map elements ~f:(go rho); ty }
    | Core.TupleProj { tuple; index; ty } ->
        Core.TupleProj { tuple = go rho tuple; index; ty }
    | Core.ArrayLit { elements; ty } ->
        Core.ArrayLit { elements = List.map elements ~f:(go rho); ty }
    | Core.ArrayNew { size; init; ty } ->
        Core.ArrayNew { size = go rho size; init = go rho init; ty }
    | Core.ArrayGet { arr; idx; ty } ->
        Core.ArrayGet { arr = go rho arr; idx = go rho idx; ty }
    | Core.ArraySet { arr; idx; value; ty } ->
        Core.ArraySet
          { arr = go rho arr; idx = go rho idx; value = go rho value; ty }
    | Core.ArrayLength { arr; ty } -> Core.ArrayLength { arr = go rho arr; ty }
    | Core.ArraySplit { arr; idx; ty } ->
        Core.ArraySplit { arr = go rho arr; idx = go rho idx; ty }
    | Core.ArrayMerge { arr1; arr2; ty } ->
        Core.ArrayMerge { arr1 = go rho arr1; arr2 = go rho arr2; ty }
    | Core.LetInit { trans_var; var; var_ty; init_state; capturing; body; ty }
      ->
        let init_state = go rho init_state in
        let capturing = Option.map capturing ~f:(List.map ~f:(ref_name rho)) in
        let rho, var = bind_var rho var in
        Core.LetInit
          {
            trans_var;
            var;
            var_ty;
            init_state;
            capturing;
            body = go rho body;
            ty;
          }
    | Core.LetMeas { trans_var; var; var_ty; quantum_val; capturing; body; ty }
      ->
        let quantum_val = go rho quantum_val in
        let capturing = Option.map capturing ~f:(List.map ~f:(ref_name rho)) in
        let rho, var = bind_var rho var in
        Core.LetMeas
          {
            trans_var;
            var;
            var_ty;
            quantum_val;
            capturing;
            body = go rho body;
            ty;
          }
    | Core.Quote { trans_var; capturing; body; ty } ->
        Core.Quote
          {
            trans_var;
            capturing = Option.map capturing ~f:(List.map ~f:(ref_name rho));
            body = go rho body;
            ty;
          }
    | Core.Unquote { trans_var; code; ty } ->
        Core.Unquote { trans_var; code = go rho code; ty }
    | Core.Gate1 { gate; target; state; ty } ->
        Core.Gate1 { gate; target = go rho target; state = go rho state; ty }
    | Core.Gate2 { gate; control; target; state; ty } ->
        Core.Gate2
          {
            gate;
            control = go rho control;
            target = go rho target;
            state = go rho state;
            ty;
          }
    | Core.Gate3 { gate; control1; control2; target; state; ty } ->
        Core.Gate3
          {
            gate;
            control1 = go rho control1;
            control2 = go rho control2;
            target = go rho target;
            state = go rho state;
            ty;
          }
    | Core.Ascribe { expr; ascribed_ty; ty } ->
        Core.Ascribe { expr = go rho expr; ascribed_ty; ty }
    | Core.TransGen { trans_var; direction; body; ty } ->
        Core.TransGen { trans_var; direction; body = go rho body; ty }
    | Core.TransInst { expr; trans_seq; ty } ->
        Core.TransInst { expr = go rho expr; trans_seq; ty }
    | Core.Dispatch { code; ty } -> Core.Dispatch { code = go rho code; ty }
  in
  go (Map.empty (module String)) term
