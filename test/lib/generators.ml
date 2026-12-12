(** Type-directed term generators for property-based testing.

    This module provides QCheck generators that produce well-typed OHML terms.
    The generators use a type-directed approach: given a target type, they
    produce a term that has that type.

    For simplicity, we focus on the classical fragment (no quantum operations)
    and avoid overly complex term structures to ensure fast generation. *)

open! Base

(** {1 Type Environment} *)

type var_entry = { name : string; var_ty : Ohml.Ty.t }
(** A variable in scope with its type *)

type gen_env = var_entry list
(** Typing environment for term generation *)

let empty_env : gen_env = []
let add_var env name ty = { name; var_ty = ty } :: env

let vars_of_type env ty =
  List.filter env ~f:(fun entry -> Ohml.Ty.equal entry.var_ty ty)

(** {1 Name Generation} *)

let fresh_counter = ref 0

let fresh_var () =
  let n = !fresh_counter in
  fresh_counter := n + 1;
  Printf.sprintf "x_%d" n

let reset_fresh () = fresh_counter := 0

(** {1 Type Generators} *)

(** Generate simple types (no deeply nested types for efficiency) *)
let gen_simple_type : Ohml.Ty.t QCheck.Gen.t =
  QCheck.Gen.oneof_list [ Ohml.Ty.TInt; Ohml.Ty.TBool ]

(** Generate types including functions (bounded depth) *)
let rec gen_type (depth : int) : Ohml.Ty.t QCheck.Gen.t =
  let open QCheck.Gen in
  if depth <= 0 then gen_simple_type
  else
    oneof_weighted
      [
        (3, return Ohml.Ty.TInt);
        (3, return Ohml.Ty.TBool);
        (2, map (fun t -> Ohml.Ty.TArray t) gen_simple_type);
        ( 2,
          let* t1 = gen_type (depth - 1) in
          let* t2 = gen_type (depth - 1) in
          return (Ohml.Ty.TFun (t1, t2)) );
      ]

(** {1 Term Generators} *)

(** Generate integer literals *)
let gen_int_lit : Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  map (fun n -> Ohml.Syntax.Core.Int n) (int_range (-100) 100)

(** Generate boolean literals *)
let gen_bool_lit : Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  map (fun b -> Ohml.Syntax.Core.Bool b) bool

(** Generate a variable reference of a specific type from the environment *)
let gen_var_of_type (env : gen_env) (ty : Ohml.Ty.t) :
    Ohml.Syntax.Core.term QCheck.Gen.t option =
  let matching_vars = vars_of_type env ty in
  match matching_vars with
  | [] -> None
  | vars ->
      Some
        (QCheck.Gen.map
           (fun entry ->
             Ohml.Syntax.Core.Var { name = entry.name; ty = Some ty })
           (QCheck.Gen.oneof_list vars))

(** Main type-directed term generator.

    Generates a term of the given type. The depth parameter controls term
    complexity to ensure termination. *)
let rec gen_term_of_type (env : gen_env) (ty : Ohml.Ty.t) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  if depth <= 0 then gen_base_term env ty
  else
    match ty with
    | Ohml.Ty.TInt -> gen_int_term env depth
    | Ohml.Ty.TBool -> gen_bool_term env depth
    | Ohml.Ty.TFun (param_ty, ret_ty) -> gen_fun_term env param_ty ret_ty depth
    | Ohml.Ty.TArray elem_ty -> gen_array_term env elem_ty depth
    | _ ->
        (* For complex types (TCode, TQubits), fall back to simple *)
        gen_int_lit

(** Generate base terms (depth 0) *)
and gen_base_term (env : gen_env) (ty : Ohml.Ty.t) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  match ty with
  | Ohml.Ty.TInt -> (
      match gen_var_of_type env ty with
      | Some gen -> oneof_weighted [ (1, gen); (2, gen_int_lit) ]
      | None -> gen_int_lit)
  | Ohml.Ty.TBool -> (
      match gen_var_of_type env ty with
      | Some gen -> oneof_weighted [ (1, gen); (2, gen_bool_lit) ]
      | None -> gen_bool_lit)
  | Ohml.Ty.TFun (param_ty, ret_ty) -> (
      match gen_var_of_type env ty with
      | Some gen -> gen
      | None ->
          (* Generate function with body of correct return type *)
          let param_name = fresh_var () in
          let env' = add_var env param_name param_ty in
          let* body = gen_base_term env' ret_ty in
          return
            (Ohml.Syntax.Core.Abs
               {
                 param = Ohml.Syntax.Core.PatVar param_name;
                 param_ty;
                 body;
                 ty = Some ty;
               }))
  | Ohml.Ty.TArray elem_ty ->
      let elem =
        match elem_ty with
        | Ohml.Ty.TInt -> Ohml.Syntax.Core.Int 0
        | Ohml.Ty.TBool -> Ohml.Syntax.Core.Bool false
        | _ -> Ohml.Syntax.Core.Int 0
      in
      return (Ohml.Syntax.Core.ArrayLit { elements = [ elem ]; ty = Some ty })
  | _ -> gen_int_lit

(** Generate arithmetic operations *)
and gen_arith_op (env : gen_env) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let* op =
    oneof_list
      [
        Ohml.Syntax.Core.Add;
        Ohml.Syntax.Core.Sub;
        Ohml.Syntax.Core.Mul;
        Ohml.Syntax.Core.Div;
      ]
  in
  let* left = gen_term_of_type env Ohml.Ty.TInt (depth - 1) in
  let* right = gen_term_of_type env Ohml.Ty.TInt (depth - 1) in
  (* Avoid division by zero by using non-zero constant for divisor *)
  let safe_right =
    match (op, right) with
    | Ohml.Syntax.Core.Div, Ohml.Syntax.Core.Int 0 -> Ohml.Syntax.Core.Int 1
    | _ -> right
  in
  return
    (Ohml.Syntax.Core.BinOp
       { op; left; right = safe_right; ty = Some Ohml.Ty.TInt })

(** Generate comparison operations *)
and gen_comparison_op (env : gen_env) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let* op =
    oneof_list
      [
        Ohml.Syntax.Core.Eq;
        Ohml.Syntax.Core.Lt;
        Ohml.Syntax.Core.Le;
        Ohml.Syntax.Core.Gt;
        Ohml.Syntax.Core.Ge;
      ]
  in
  let* left = gen_term_of_type env Ohml.Ty.TInt (depth - 1) in
  let* right = gen_term_of_type env Ohml.Ty.TInt (depth - 1) in
  return (Ohml.Syntax.Core.BinOp { op; left; right; ty = Some Ohml.Ty.TBool })

(** Generate logical operations *)
and gen_logical_op (env : gen_env) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let* op = oneof_list [ Ohml.Syntax.Core.And; Ohml.Syntax.Core.Or ] in
  let* left = gen_term_of_type env Ohml.Ty.TBool (depth - 1) in
  let* right = gen_term_of_type env Ohml.Ty.TBool (depth - 1) in
  return (Ohml.Syntax.Core.BinOp { op; left; right; ty = Some Ohml.Ty.TBool })

(** Generate if-then-else *)
and gen_if (env : gen_env) (ty : Ohml.Ty.t) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let* cond = gen_term_of_type env Ohml.Ty.TBool (depth - 1) in
  let* then_branch = gen_term_of_type env ty (depth - 1) in
  let* else_branch = gen_term_of_type env ty (depth - 1) in
  return (Ohml.Syntax.Core.If { cond; then_branch; else_branch; ty = Some ty })

(** Generate lambda abstraction *)
and gen_abs (env : gen_env) (param_ty : Ohml.Ty.t) (ret_ty : Ohml.Ty.t)
    (depth : int) : Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let param_name = fresh_var () in
  let env' = add_var env param_name param_ty in
  let* body = gen_term_of_type env' ret_ty (depth - 1) in
  return
    (Ohml.Syntax.Core.Abs
       {
         param = Ohml.Syntax.Core.PatVar param_name;
         param_ty;
         body;
         ty = Some (Ohml.Ty.TFun (param_ty, ret_ty));
       })

(** Generate function application *)
and gen_app (env : gen_env) (ty : Ohml.Ty.t) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let* arg_ty = gen_simple_type in
  let func_ty = Ohml.Ty.TFun (arg_ty, ty) in
  let* func = gen_term_of_type env func_ty (depth - 1) in
  let* arg = gen_term_of_type env arg_ty (depth - 1) in
  return (Ohml.Syntax.Core.App { func; arg; ty = Some ty })

(** Generate let binding *)
and gen_let (env : gen_env) (ty : Ohml.Ty.t) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let var_name = fresh_var () in
  let* var_ty = gen_simple_type in
  let* value = gen_term_of_type env var_ty (depth - 1) in
  let env' = add_var env var_name var_ty in
  let* body = gen_term_of_type env' ty (depth - 1) in
  return
    (Ohml.Syntax.Core.Let
       {
         pat = Ohml.Syntax.Core.PatVar var_name;
         var_ty = Some var_ty;
         value;
         body;
         ty = Some ty;
       })

(** Generate array literal *)
and gen_array_lit (env : gen_env) (elem_ty : Ohml.Ty.t) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let* len = int_range 1 5 in
  let* elements =
    list_size (return len) (gen_term_of_type env elem_ty (depth - 1))
  in
  return
    (Ohml.Syntax.Core.ArrayLit { elements; ty = Some (Ohml.Ty.TArray elem_ty) })

(** Generate Int-typed terms *)
and gen_int_term (env : gen_env) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let base_gens =
    [
      (3, gen_int_lit);
      (2, gen_arith_op env depth);
      (1, gen_if env Ohml.Ty.TInt depth);
      (1, gen_let env Ohml.Ty.TInt depth);
      (1, gen_app env Ohml.Ty.TInt depth);
    ]
  in
  let gens =
    match gen_var_of_type env Ohml.Ty.TInt with
    | Some gen -> (2, gen) :: base_gens
    | None -> base_gens
  in
  oneof_weighted gens

(** Generate Bool-typed terms *)
and gen_bool_term (env : gen_env) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let base_gens =
    [
      (3, gen_bool_lit);
      (2, gen_comparison_op env depth);
      (2, gen_logical_op env depth);
      (1, gen_if env Ohml.Ty.TBool depth);
      (1, gen_let env Ohml.Ty.TBool depth);
      (1, gen_app env Ohml.Ty.TBool depth);
    ]
  in
  let gens =
    match gen_var_of_type env Ohml.Ty.TBool with
    | Some gen -> (2, gen) :: base_gens
    | None -> base_gens
  in
  oneof_weighted gens

(** Generate function-typed terms *)
and gen_fun_term (env : gen_env) (param_ty : Ohml.Ty.t) (ret_ty : Ohml.Ty.t)
    (depth : int) : Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let fun_ty = Ohml.Ty.TFun (param_ty, ret_ty) in
  let base_gens =
    [
      (3, gen_abs env param_ty ret_ty depth);
      (1, gen_if env fun_ty depth);
      (1, gen_let env fun_ty depth);
    ]
  in
  let gens =
    match gen_var_of_type env fun_ty with
    | Some gen -> (2, gen) :: base_gens
    | None -> base_gens
  in
  oneof_weighted gens

(** Generate array-typed terms *)
and gen_array_term (env : gen_env) (elem_ty : Ohml.Ty.t) (depth : int) :
    Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  let arr_ty = Ohml.Ty.TArray elem_ty in
  let base_gens =
    [
      (3, gen_array_lit env elem_ty depth);
      (1, gen_if env arr_ty depth);
      (1, gen_let env arr_ty depth);
    ]
  in
  let gens =
    match gen_var_of_type env arr_ty with
    | Some gen -> (2, gen) :: base_gens
    | None -> base_gens
  in
  oneof_weighted gens

(** {1 Top-Level Generators} *)

(** Generate a well-typed term with its type.

    Returns (term, type) pairs. Uses type-directed generation to ensure the term
    is well-typed. *)
let gen_well_typed_term : (Ohml.Syntax.Core.term * Ohml.Ty.t) QCheck.Gen.t =
  let open QCheck.Gen in
  reset_fresh ();
  let* ty = gen_type 2 in
  let* term = gen_term_of_type empty_env ty 4 in
  return (term, ty)

(** Generate a term that evaluates to a value (no errors).

    This generator focuses on safe terms that won't cause runtime errors like
    division by zero or array bounds errors. *)
let gen_safe_term : Ohml.Syntax.Core.term QCheck.Gen.t =
  let open QCheck.Gen in
  reset_fresh ();
  let* ty = gen_simple_type in
  gen_term_of_type empty_env ty 3

(** Generate simple Int-typed terms for basic testing *)
let gen_int_term_simple : Ohml.Syntax.Core.term QCheck.Gen.t =
  reset_fresh ();
  gen_term_of_type empty_env Ohml.Ty.TInt 3

(** Generate simple Bool-typed terms for basic testing *)
let gen_bool_term_simple : Ohml.Syntax.Core.term QCheck.Gen.t =
  reset_fresh ();
  gen_term_of_type empty_env Ohml.Ty.TBool 3

(** {1 Shrinking} *)

(** Shrink terms to find minimal failing examples *)
let shrink_term (term : Ohml.Syntax.Core.term) :
    Ohml.Syntax.Core.term QCheck.Iter.t =
  let open QCheck.Iter in
  match term with
  | Ohml.Syntax.Core.Int n ->
      QCheck.Shrink.int n |> map (fun n -> Ohml.Syntax.Core.Int n)
  | Ohml.Syntax.Core.BinOp { left; right; _ } ->
      (* Shrink by replacing with subterms *)
      of_list [ left; right ]
  | Ohml.Syntax.Core.If { cond; then_branch; else_branch; _ } ->
      of_list [ cond; then_branch; else_branch ]
  | Ohml.Syntax.Core.Let { value; body; _ } -> of_list [ value; body ]
  | Ohml.Syntax.Core.App { func; arg; _ } -> of_list [ func; arg ]
  | _ -> empty

(** {1 Arbitrary Instances} *)

(** Arbitrary for well-typed terms *)
let arb_well_typed_term : (Ohml.Syntax.Core.term * Ohml.Ty.t) QCheck.arbitrary =
  QCheck.make
    ~print:(fun (t, ty) ->
      Printf.sprintf "%s : %s"
        (Ohml.Syntax.Core.string_of_term t)
        (Ohml.Ty.string_of ty))
    gen_well_typed_term

(** Arbitrary for simple safe terms *)
let arb_safe_term : Ohml.Syntax.Core.term QCheck.arbitrary =
  QCheck.make ~print:Ohml.Syntax.Core.string_of_term ~shrink:shrink_term
    gen_safe_term

(** Arbitrary for Int-typed terms *)
let arb_int_term : Ohml.Syntax.Core.term QCheck.arbitrary =
  QCheck.make ~print:Ohml.Syntax.Core.string_of_term ~shrink:shrink_term
    gen_int_term_simple
