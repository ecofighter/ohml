(** Unit tests for type module (lib/ty.ml).

    Tests type system components:
    - Type construction and equality
    - World operations
    - Transition operations
    - Stage operations
    - Free variable collection
    - Substitution operations *)

open! Base
open Ohml
module Testables = Test_lib.Testables

(** {1 Type Equality Tests} *)

let test_type_equal_int () =
  Alcotest.(check bool) "TInt = TInt" true (Ty.equal Ty.TInt Ty.TInt)

let test_type_equal_bool () =
  Alcotest.(check bool) "TBool = TBool" true (Ty.equal Ty.TBool Ty.TBool)

let test_type_equal_array () =
  Alcotest.(check bool)
    "Array Int = Array Int" true
    (Ty.equal (Ty.TArray Ty.TInt) (Ty.TArray Ty.TInt))

let test_type_equal_fun () =
  let ty1 = Ty.TFun (Ty.TInt, Ty.TBool) in
  let ty2 = Ty.TFun (Ty.TInt, Ty.TBool) in
  Alcotest.(check bool) "Int -> Bool = Int -> Bool" true (Ty.equal ty1 ty2)

let test_type_not_equal () =
  Alcotest.(check bool) "TInt <> TBool" false (Ty.equal Ty.TInt Ty.TBool)

let test_type_equal_tuple () =
  let ty1 = Ty.TTuple [ Ty.TInt; Ty.TBool ] in
  let ty2 = Ty.TTuple [ Ty.TInt; Ty.TBool ] in
  Alcotest.(check bool) "Int * Bool = Int * Bool" true (Ty.equal ty1 ty2)

let test_type_equal_code () =
  let ty1 =
    Ty.TCode (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ), Ty.TInt)
  in
  let ty2 =
    Ty.TCode (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ), Ty.TInt)
  in
  Alcotest.(check bool) "Code CQ Int = Code CQ Int" true (Ty.equal ty1 ty2)

let test_type_equal_forall_structural () =
  (* equal is structural - different bound var names are NOT equal *)
  let t1 =
    Ty.TForallTrans
      ( "alpha",
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ), Ty.TInt)
      )
  in
  let t2 =
    Ty.TForallTrans
      ( "beta",
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (Ty.Transition.Var ("beta", Some Ty.Transition.DirQ), Ty.TInt)
      )
  in
  Alcotest.(check bool)
    "equal is structural (diff bound vars => not equal)" false (Ty.equal t1 t2);
  (* Same bound var names ARE equal *)
  Alcotest.(check bool) "equal with same names" true (Ty.equal t1 t1)

let type_equal_tests =
  [
    Alcotest.test_case "int" `Quick test_type_equal_int;
    Alcotest.test_case "bool" `Quick test_type_equal_bool;
    Alcotest.test_case "array" `Quick test_type_equal_array;
    Alcotest.test_case "fun" `Quick test_type_equal_fun;
    Alcotest.test_case "not equal" `Quick test_type_not_equal;
    Alcotest.test_case "tuple" `Quick test_type_equal_tuple;
    Alcotest.test_case "code" `Quick test_type_equal_code;
    Alcotest.test_case "forall structural" `Quick
      test_type_equal_forall_structural;
  ]

(** {1 String Conversion Tests} *)

let test_string_of_int () =
  Alcotest.(check string) "Int" "Int" (Ty.string_of Ty.TInt)

let test_string_of_bool () =
  Alcotest.(check string) "Bool" "Bool" (Ty.string_of Ty.TBool)

let test_string_of_array () =
  Alcotest.(check string)
    "Array Int" "Array Int"
    (Ty.string_of (Ty.TArray Ty.TInt))

let test_string_of_fun () =
  Alcotest.(check string)
    "Int -> Bool" "Int -> Bool"
    (Ty.string_of (Ty.TFun (Ty.TInt, Ty.TBool)))

let test_string_of_qubits () =
  Alcotest.(check string) "Qubits" "Qubits" (Ty.string_of Ty.TQubits)

let test_string_of_tuple () =
  Alcotest.(check string)
    "Int * Bool" "Int * Bool"
    (Ty.string_of (Ty.TTuple [ Ty.TInt; Ty.TBool ]))

let test_string_of_code () =
  Alcotest.(check string)
    "Code cq@Q Int" "\226\138\179cq@Q Int"
    (Ty.string_of
       (Ty.TCode (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ), Ty.TInt)))

let string_of_tests =
  [
    Alcotest.test_case "int" `Quick test_string_of_int;
    Alcotest.test_case "bool" `Quick test_string_of_bool;
    Alcotest.test_case "array" `Quick test_string_of_array;
    Alcotest.test_case "fun" `Quick test_string_of_fun;
    Alcotest.test_case "qubits" `Quick test_string_of_qubits;
    Alcotest.test_case "tuple" `Quick test_string_of_tuple;
    Alcotest.test_case "code" `Quick test_string_of_code;
  ]

(** {1 World Tests} *)

let test_world_equal () =
  Alcotest.(check bool)
    "Q = Q" true
    (Ty.World.equal Ty.World.Quantum Ty.World.Quantum);
  Alcotest.(check bool)
    "C = C" true
    (Ty.World.equal Ty.World.Classical Ty.World.Classical);
  Alcotest.(check bool)
    "Q <> C" false
    (Ty.World.equal Ty.World.Quantum Ty.World.Classical)

let test_world_string () =
  Alcotest.(check string)
    "Quantum" "Quantum"
    (Ty.World.string_of_t Ty.World.Quantum);
  Alcotest.(check string)
    "Classical" "Classical"
    (Ty.World.string_of_t Ty.World.Classical)

let world_tests =
  [
    Alcotest.test_case "equal" `Quick test_world_equal;
    Alcotest.test_case "string" `Quick test_world_string;
  ]

(** {1 Transition Tests} *)

let test_transition_equal () =
  (* CC transition removed - only CQ and QC remain as concrete transitions *)
  Alcotest.(check bool)
    "CQ = CQ" true
    (Ty.Transition.equal
       (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ))
       (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ)));
  Alcotest.(check bool)
    "QC = QC" true
    (Ty.Transition.equal
       (Ty.Transition.Var ("qc", Some Ty.Transition.DirC))
       (Ty.Transition.Var ("qc", Some Ty.Transition.DirC)));
  Alcotest.(check bool)
    "CQ <> QC" false
    (Ty.Transition.equal
       (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ))
       (Ty.Transition.Var ("qc", Some Ty.Transition.DirC)));
  Alcotest.(check bool)
    "Var alpha = Var alpha" true
    (Ty.Transition.equal
       (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ))
       (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ)));
  Alcotest.(check bool)
    "Var alpha <> Var beta" false
    (Ty.Transition.equal
       (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ))
       (Ty.Transition.Var ("beta", Some Ty.Transition.DirQ)))

let test_transition_string () =
  (* All transitions are now variables with directions *)
  Alcotest.(check string)
    "cq@Q" "cq@Q"
    (Ty.Transition.string_of_t
       (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ)));
  Alcotest.(check string)
    "qc@C" "qc@C"
    (Ty.Transition.string_of_t
       (Ty.Transition.Var ("qc", Some Ty.Transition.DirC)));
  Alcotest.(check string)
    "alpha@Q" "alpha@Q"
    (Ty.Transition.string_of_t
       (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ)))

let transition_tests =
  [
    Alcotest.test_case "equal" `Quick test_transition_equal;
    Alcotest.test_case "string" `Quick test_transition_string;
  ]

(** {1 Stage Tests} *)

let test_stage_empty () =
  (* Stage format changed from "ε" to "[]" for better readability *)
  Alcotest.(check string) "empty stage" "[]" (Ty.Stage.string_of Ty.Stage.empty)

let test_stage_string_format () =
  let open Ty in
  (* Single transition *)
  Alcotest.(check string)
    "single" "[cq@Q]"
    (Stage.string_of [ Transition.Var ("cq", Some Transition.DirQ) ]);
  (* Multiple transitions *)
  Alcotest.(check string)
    "multiple" "[cq@Q; qc@C]"
    (Stage.string_of
       [
         Transition.Var ("cq", Some Transition.DirQ);
         Transition.Var ("qc", Some Transition.DirC);
       ]);
  (* With variable *)
  Alcotest.(check string)
    "with var" "[cq@Q; alpha@Q; qc@C]"
    (Stage.string_of
       [
         Transition.Var ("cq", Some Transition.DirQ);
         Transition.Var ("alpha", Some Transition.DirQ);
         Transition.Var ("qc", Some Transition.DirC);
       ])

let test_stage_world_of_empty () =
  let world = Ty.Stage.world_of [] in
  Alcotest.(check bool)
    "empty stage is Classical" true
    (Ty.World.equal world Ty.World.Classical)

let test_stage_world_of_cq () =
  let world =
    Ty.Stage.world_of [ Ty.Transition.Var ("cq", Some Ty.Transition.DirQ) ]
  in
  Alcotest.(check bool)
    "stage [CQ] is Quantum" true
    (Ty.World.equal world Ty.World.Quantum)

let test_stage_world_of_cq_qc () =
  let world =
    Ty.Stage.world_of
      [
        Ty.Transition.Var ("cq", Some Ty.Transition.DirQ);
        Ty.Transition.Var ("qc", Some Ty.Transition.DirC);
      ]
  in
  Alcotest.(check bool)
    "stage [CQ; QC] is Classical" true
    (Ty.World.equal world Ty.World.Classical)

let test_stage_push () =
  (* From Classical world, can push CQ *)
  let stage1 =
    Ty.Stage.push (Ty.Transition.Var ("cq", Some Ty.Transition.DirQ)) []
  in
  Alcotest.(check int) "push CQ to empty" 1 (List.length stage1);
  (* From Quantum world, can push QC *)
  let stage2 =
    Ty.Stage.push (Ty.Transition.Var ("qc", Some Ty.Transition.DirC)) stage1
  in
  Alcotest.(check int) "push QC to [CQ]" 2 (List.length stage2)

let test_stage_pop () =
  let stage =
    [
      Ty.Transition.Var ("cq", Some Ty.Transition.DirQ);
      Ty.Transition.Var ("qc", Some Ty.Transition.DirC);
    ]
  in
  match Ty.Stage.pop stage with
  | Some (last, rest) ->
      Alcotest.(check bool)
        "pop last is QC" true
        (Ty.Transition.equal last
           (Ty.Transition.Var ("qc", Some Ty.Transition.DirC)));
      Alcotest.(check int) "pop rest length" 1 (List.length rest)
  | None -> Alcotest.fail "Expected Some from pop"

let test_stage_pop_empty () =
  match Ty.Stage.pop [] with
  | None -> Alcotest.(check pass) "pop empty is None" () ()
  | Some _ -> Alcotest.fail "Expected None from pop empty"

let stage_tests =
  [
    Alcotest.test_case "empty" `Quick test_stage_empty;
    Alcotest.test_case "string format" `Quick test_stage_string_format;
    Alcotest.test_case "world of empty" `Quick test_stage_world_of_empty;
    Alcotest.test_case "world of CQ" `Quick test_stage_world_of_cq;
    Alcotest.test_case "world of CQ;QC" `Quick test_stage_world_of_cq_qc;
    Alcotest.test_case "push" `Quick test_stage_push;
    Alcotest.test_case "pop" `Quick test_stage_pop;
    Alcotest.test_case "pop empty" `Quick test_stage_pop_empty;
  ]

(** {1 Free Trans Vars Tests} *)

let test_free_vars_base_types () =
  Alcotest.(check int)
    "TInt has no free vars" 0
    (Set.length (Ty.free_trans_vars Ty.TInt));
  Alcotest.(check int)
    "TBool has no free vars" 0
    (Set.length (Ty.free_trans_vars Ty.TBool))

let test_free_vars_code () =
  let ty =
    Ty.TCode (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ), Ty.TInt)
  in
  let fvs = Ty.free_trans_vars ty in
  Alcotest.(check int) "Code alpha Int has 1 free var" 1 (Set.length fvs);
  Alcotest.(check bool) "alpha is free" true (Set.mem fvs "alpha")

let test_free_vars_forall () =
  (* forall alpha. Code alpha Int has no free vars (alpha is bound) *)
  let ty =
    Ty.TForallTrans
      ( "alpha",
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ), Ty.TInt)
      )
  in
  let fvs = Ty.free_trans_vars ty in
  Alcotest.(check int) "forall binds alpha" 0 (Set.length fvs)

let test_free_vars_forall_different () =
  (* forall alpha. Code beta Int has beta free *)
  let ty =
    Ty.TForallTrans
      ( "alpha",
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (Ty.Transition.Var ("beta", Some Ty.Transition.DirQ), Ty.TInt)
      )
  in
  let fvs = Ty.free_trans_vars ty in
  Alcotest.(check int) "forall alpha leaves beta free" 1 (Set.length fvs);
  Alcotest.(check bool) "beta is free" true (Set.mem fvs "beta")

let free_vars_tests =
  [
    Alcotest.test_case "base types" `Quick test_free_vars_base_types;
    Alcotest.test_case "code" `Quick test_free_vars_code;
    Alcotest.test_case "forall" `Quick test_free_vars_forall;
    Alcotest.test_case "forall different" `Quick test_free_vars_forall_different;
  ]

(** {1 Tuple Tests} *)

let tuple_tests =
  [
    Alcotest.test_case "TTuple string_of empty (Unit)" `Quick (fun () ->
        Alcotest.(check string) "Unit" "Unit" (Ty.string_of (Ty.TTuple [])));
    Alcotest.test_case "TTuple string_of binary" `Quick (fun () ->
        Alcotest.(check string)
          "Int * Bool" "Int * Bool"
          (Ty.string_of (Ty.TTuple [ Ty.TInt; Ty.TBool ])));
    Alcotest.test_case "TTuple string_of ternary" `Quick (fun () ->
        Alcotest.(check string)
          "Int * Bool * Int" "Int * Bool * Int"
          (Ty.string_of (Ty.TTuple [ Ty.TInt; Ty.TBool; Ty.TInt ])));
    Alcotest.test_case "TTuple equality" `Quick (fun () ->
        Alcotest.(check bool)
          "equal" true
          (Ty.equal
             (Ty.TTuple [ Ty.TInt; Ty.TBool ])
             (Ty.TTuple [ Ty.TInt; Ty.TBool ])));
    Alcotest.test_case "TTuple inequality by length" `Quick (fun () ->
        Alcotest.(check bool)
          "not equal" false
          (Ty.equal (Ty.TTuple [ Ty.TInt ]) (Ty.TTuple [ Ty.TInt; Ty.TInt ])));
  ]

(** {1 Alpha-Equivalence Tests} *)

let test_alpha_equal_base () =
  Alcotest.(check bool) "Int = Int" true (Ty.alpha_equal Ty.TInt Ty.TInt);
  Alcotest.(check bool) "Int != Bool" false (Ty.alpha_equal Ty.TInt Ty.TBool)

let test_alpha_equal_forall_trans () =
  let open Ty in
  (* forall alpha. ⊳alpha Int = forall beta. ⊳beta Int *)
  let t1 =
    TForallTrans
      ( "alpha",
        Transition.DirQ,
        Quote,
        TCode (Transition.Var ("alpha", Some Transition.DirQ), TInt) )
  in
  let t2 =
    TForallTrans
      ( "beta",
        Transition.DirQ,
        Quote,
        TCode (Transition.Var ("beta", Some Transition.DirQ), TInt) )
  in
  Alcotest.(check bool)
    "forall alpha. ⊳alpha Int = forall beta. ⊳beta Int" true (alpha_equal t1 t2);

  (* forall alpha. ⊳alpha Int != forall alpha. ⊳alpha Bool *)
  let t3 =
    TForallTrans
      ( "alpha",
        Transition.DirQ,
        Quote,
        TCode (Transition.Var ("alpha", Some Transition.DirQ), TBool) )
  in
  Alcotest.(check bool) "different body types" false (alpha_equal t1 t3);

  (* forall alpha@Q. T != forall alpha@C. T (different direction constraint) *)
  let t4 =
    TForallTrans
      ( "alpha",
        Transition.DirC,
        Quote,
        TCode (Transition.Var ("alpha", Some Transition.DirC), TInt) )
  in
  Alcotest.(check bool) "different world" false (alpha_equal t1 t4)

let test_alpha_equal_free_trans_var () =
  let open Ty in
  (* ⊳alpha Int = ⊳alpha Int (free var, same name) *)
  let t1 = TCode (Transition.Var ("alpha", Some Transition.DirQ), TInt) in
  let t2 = TCode (Transition.Var ("alpha", Some Transition.DirQ), TInt) in
  Alcotest.(check bool) "free var same name" true (alpha_equal t1 t2);

  (* ⊳alpha Int != ⊳beta Int (free var, different name) *)
  let t3 = TCode (Transition.Var ("beta", Some Transition.DirQ), TInt) in
  Alcotest.(check bool) "free var diff name" false (alpha_equal t1 t3)

let test_alpha_equal_nested () =
  let open Ty in
  (* forall a. forall b. ⊳a (⊳b Int) = forall x. forall y. ⊳x (⊳y Int) *)
  let t1 =
    TForallTrans
      ( "a",
        Transition.DirQ,
        Quote,
        TForallTrans
          ( "b",
            Transition.DirC,
            Quote,
            TCode
              ( Transition.Var ("a", Some Transition.DirQ),
                TCode (Transition.Var ("b", Some Transition.DirC), TInt) ) ) )
  in
  let t2 =
    TForallTrans
      ( "x",
        Transition.DirQ,
        Quote,
        TForallTrans
          ( "y",
            Transition.DirC,
            Quote,
            TCode
              ( Transition.Var ("x", Some Transition.DirQ),
                TCode (Transition.Var ("y", Some Transition.DirC), TInt) ) ) )
  in
  Alcotest.(check bool) "nested forall alpha-equiv" true (alpha_equal t1 t2)

let alpha_equal_tests =
  [
    Alcotest.test_case "base types" `Quick test_alpha_equal_base;
    Alcotest.test_case "forall trans" `Quick test_alpha_equal_forall_trans;
    Alcotest.test_case "free trans var" `Quick test_alpha_equal_free_trans_var;
    Alcotest.test_case "nested forall" `Quick test_alpha_equal_nested;
  ]

(** {1 Substitution Tests} *)

let test_subst_trans_seq_empty () =
  (* Code alpha Int with [alpha := []] -> Int (code disappears) *)
  let ty =
    Ty.TCode (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ), Ty.TInt)
  in
  let result = Ty.subst_trans_seq "alpha" [] ty in
  Alcotest.(check bool) "empty seq removes Code" true (Ty.equal result Ty.TInt)

let test_subst_trans_seq_multi () =
  (* Code alpha Int with [alpha := [CQ; QC]] -> Code CQ (Code QC Int) *)
  let ty =
    Ty.TCode (Ty.Transition.Var ("alpha", Some Ty.Transition.DirQ), Ty.TInt)
  in
  let result =
    Ty.subst_trans_seq "alpha"
      [
        Ty.Transition.Var ("cq", Some Ty.Transition.DirQ);
        Ty.Transition.Var ("qc", Some Ty.Transition.DirC);
      ]
      ty
  in
  let expected =
    Ty.TCode
      ( Ty.Transition.Var ("cq", Some Ty.Transition.DirQ),
        Ty.TCode (Ty.Transition.Var ("qc", Some Ty.Transition.DirC), Ty.TInt) )
  in
  Alcotest.(check bool) "seq nests Code" true (Ty.equal result expected)

let subst_tests =
  [
    Alcotest.test_case "subst seq empty" `Quick test_subst_trans_seq_empty;
    Alcotest.test_case "subst seq multi" `Quick test_subst_trans_seq_multi;
  ]

(** {1 TCodeSeq Tests} *)

let test_code_seq_type () =
  let open Ty in
  (* ⊳[CQ, QC] Int should normalize to ⊳CQ ⊳QC Int *)
  let seq_ty =
    TCodeSeq
      ( [
          Transition.Var ("cq", Some Transition.DirQ);
          Transition.Var ("qc", Some Transition.DirC);
        ],
        TInt )
  in
  let nested_ty =
    TCode
      ( Transition.Var ("cq", Some Transition.DirQ),
        TCode (Transition.Var ("qc", Some Transition.DirC), TInt) )
  in
  let normalized = normalize_code_seq seq_ty in
  Alcotest.(check Testables.ty) "normalizes correctly" nested_ty normalized

let test_code_seq_empty () =
  let open Ty in
  (* ⊳[] Int should normalize to Int *)
  let seq_ty = TCodeSeq ([], TInt) in
  let normalized = normalize_code_seq seq_ty in
  Alcotest.(check Testables.ty) "empty seq disappears" TInt normalized

let test_code_seq_string () =
  let open Ty in
  let seq_ty =
    TCodeSeq
      ( [
          Transition.Var ("cq", Some Transition.DirQ);
          Transition.Var ("qc", Some Transition.DirC);
        ],
        TInt )
  in
  Alcotest.(check string) "string format" "⊳[cq@Q, qc@C] Int" (string_of seq_ty)

let test_code_seq_single () =
  let open Ty in
  (* ⊳[CQ] Int should normalize to ⊳CQ Int *)
  let seq_ty =
    TCodeSeq ([ Transition.Var ("cq", Some Transition.DirQ) ], TInt)
  in
  let nested_ty = TCode (Transition.Var ("cq", Some Transition.DirQ), TInt) in
  let normalized = normalize_code_seq seq_ty in
  Alcotest.(check Testables.ty) "single normalizes" nested_ty normalized

let code_seq_tests =
  [
    Alcotest.test_case "normalize multi" `Quick test_code_seq_type;
    Alcotest.test_case "normalize empty" `Quick test_code_seq_empty;
    Alcotest.test_case "string format" `Quick test_code_seq_string;
    Alcotest.test_case "normalize single" `Quick test_code_seq_single;
  ]

(** {1 TVar Tests} *)

let test_tvar_fresh () =
  let tv1 = Ty.fresh_tvar () in
  let tv2 = Ty.fresh_tvar () in
  Alcotest.(check bool) "fresh tvars differ" false (Ty.equal tv1 tv2)

let test_tvar_string () =
  let tv = Ty.fresh_tvar () in
  let s = Ty.string_of tv in
  Alcotest.(check bool) "starts with ?" true (String.is_prefix s ~prefix:"?")

let test_compat_tvar_matches_any () =
  let tv = Ty.fresh_tvar () in
  Alcotest.(check bool) "TVar compat Int" true (Ty.compat tv Ty.TInt);
  Alcotest.(check bool) "TVar compat Bool" true (Ty.compat tv Ty.TBool);
  Alcotest.(check bool) "TVar compat Qubits" true (Ty.compat tv Ty.TQubits);
  Alcotest.(check bool) "Int compat TVar" true (Ty.compat Ty.TInt tv);
  Alcotest.(check bool)
    "TVar compat TFun" true
    (Ty.compat tv (Ty.TFun (Ty.TInt, Ty.TBool)))

let test_compat_concrete_types () =
  Alcotest.(check bool) "Int compat Int" true (Ty.compat Ty.TInt Ty.TInt);
  Alcotest.(check bool) "Int not compat Bool" false (Ty.compat Ty.TInt Ty.TBool);
  Alcotest.(check bool)
    "Fun compat" true
    (Ty.compat (Ty.TFun (Ty.TInt, Ty.TInt)) (Ty.TFun (Ty.TInt, Ty.TInt)));
  Alcotest.(check bool)
    "Fun not compat" false
    (Ty.compat (Ty.TFun (Ty.TInt, Ty.TInt)) (Ty.TFun (Ty.TBool, Ty.TInt)))

let test_merge_tvar_yields_concrete () =
  let tv = Ty.fresh_tvar () in
  Alcotest.(check Testables.ty) "merge TVar Int" Ty.TInt (Ty.merge tv Ty.TInt);
  Alcotest.(check Testables.ty) "merge Int TVar" Ty.TInt (Ty.merge Ty.TInt tv);
  Alcotest.(check Testables.ty)
    "merge TVar Qubits" Ty.TQubits (Ty.merge tv Ty.TQubits)

let test_merge_concrete_types () =
  Alcotest.(check Testables.ty)
    "merge Int Int" Ty.TInt (Ty.merge Ty.TInt Ty.TInt);
  let fun_ty = Ty.TFun (Ty.TInt, Ty.TInt) in
  Alcotest.(check Testables.ty) "merge fun fun" fun_ty (Ty.merge fun_ty fun_ty)

let test_contains_tvar () =
  let tv = Ty.fresh_tvar () in
  Alcotest.(check bool) "TVar contains" true (Ty.contains_tvar tv);
  Alcotest.(check bool) "TInt no tvar" false (Ty.contains_tvar Ty.TInt);
  Alcotest.(check bool)
    "TFun with TVar" true
    (Ty.contains_tvar (Ty.TFun (Ty.TInt, tv)));
  Alcotest.(check bool)
    "TFun no TVar" false
    (Ty.contains_tvar (Ty.TFun (Ty.TInt, Ty.TInt)))

(** {1 Forall Kind Tests} *)

let test_forall_kind_quote_string () =
  let ty =
    Ty.TForallTrans
      ( "q1",
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (Ty.Transition.Var ("q1", Some Ty.Transition.DirQ), Ty.TInt) )
  in
  Alcotest.(check string)
    "string_of Quote" "\226\136\128q1@Q. \226\138\179q1@Q Int" (Ty.string_of ty)

let test_forall_kind_crossing_string () =
  let ty =
    Ty.TForallTrans
      ( "q1",
        Ty.Transition.DirQ,
        Ty.Crossing,
        Ty.TCode (Ty.Transition.Var ("q1", Some Ty.Transition.DirQ), Ty.TInt) )
  in
  Alcotest.(check string)
    "string_of Crossing" "∀×q1@Q. ⊳q1@Q Int" (Ty.string_of ty)

let forall_kind_tests =
  [
    Alcotest.test_case "forall_kind Quote in TForallTrans" `Quick
      test_forall_kind_quote_string;
    Alcotest.test_case "forall_kind Crossing in TForallTrans" `Quick
      test_forall_kind_crossing_string;
  ]

let tvar_tests =
  [
    Alcotest.test_case "fresh tvars differ" `Quick test_tvar_fresh;
    Alcotest.test_case "tvar string" `Quick test_tvar_string;
    Alcotest.test_case "compat tvar matches any" `Quick
      test_compat_tvar_matches_any;
    Alcotest.test_case "compat concrete types" `Quick test_compat_concrete_types;
    Alcotest.test_case "merge tvar yields concrete" `Quick
      test_merge_tvar_yields_concrete;
    Alcotest.test_case "merge concrete types" `Quick test_merge_concrete_types;
    Alcotest.test_case "contains tvar" `Quick test_contains_tvar;
  ]

let q_layer ?(name = "q") kind body =
  Ty.TForallTrans
    ( name,
      Ty.Transition.DirQ,
      kind,
      Ty.TCode (Ty.Transition.Var (name, Some Ty.Transition.DirQ), body) )

let matches_annotation_tests =
  [
    Alcotest.test_case "written forall matches a crossing (same name)" `Quick
      (fun () ->
        let quote = q_layer Ty.Quote Ty.TInt in
        let crossing = q_layer Ty.Crossing Ty.TInt in
        Alcotest.(check bool)
          "forall matches xforall" true
          (Ty.matches_annotation ~written:quote crossing);
        Alcotest.(check bool)
          "xforall does not match forall" false
          (Ty.matches_annotation ~written:crossing quote);
        Alcotest.(check bool)
          "equal is kind-sensitive" false (Ty.equal quote crossing));
    Alcotest.test_case "ignores binder name (alpha) and written forall together"
      `Quick (fun () ->
        let a = q_layer ~name:"q_7" Ty.Crossing Ty.TInt in
        let b = q_layer ~name:"qz" Ty.Quote Ty.TInt in
        Alcotest.(check bool)
          "name ignored, forall matches xforall" true
          (Ty.matches_annotation ~written:b a);
        Alcotest.(check bool) "equal rejects name diff" false (Ty.equal a b));
    Alcotest.test_case "respects direction" `Quick (fun () ->
        let q = q_layer Ty.Quote Ty.TInt in
        let c =
          Ty.TForallTrans
            ( "c",
              Ty.Transition.DirC,
              Ty.Quote,
              Ty.TCode
                (Ty.Transition.Var ("c", Some Ty.Transition.DirC), Ty.TInt) )
        in
        Alcotest.(check bool)
          "direction differs" false
          (Ty.matches_annotation ~written:q c));
    Alcotest.test_case "respects body structure" `Quick (fun () ->
        Alcotest.(check bool)
          "body differs" false
          (Ty.matches_annotation ~written:(q_layer Ty.Quote Ty.TInt)
             (q_layer Ty.Quote Ty.TBool)));
    Alcotest.test_case "non-forall types behave like equal" `Quick (fun () ->
        Alcotest.(check bool)
          "Int=Int" true
          (Ty.matches_annotation ~written:Ty.TInt Ty.TInt);
        Alcotest.(check bool)
          "Int<>Bool" false
          (Ty.matches_annotation ~written:Ty.TInt Ty.TBool);
        Alcotest.(check bool)
          "Fun differs in result" false
          (Ty.matches_annotation
             ~written:(Ty.TFun (Ty.TInt, Ty.TInt))
             (Ty.TFun (Ty.TInt, Ty.TBool))));
  ]

(* The binder renamed to dodge the substituted sequence must not capture a
   free classifier of the body. [Fresh.reset] makes the counter-derived
   candidate [b_0], which the body mentions freely. *)
let test_subst_rename_avoids_free_body_classifier () =
  Fresh.reset ();
  let v n = Ty.Transition.Var (n, Some Ty.Transition.DirQ) in
  let t =
    Ty.TForallTrans
      ( "b",
        Ty.Transition.DirQ,
        Ty.Quote,
        Ty.TCode (v "a", Ty.TCode (v "b", Ty.TCode (v "b_0", Ty.TInt))) )
  in
  let result = Ty.subst_trans_seq "a" [ v "b" ] t in
  Alcotest.(check (list string))
    "free classifiers survive the rename" [ "b"; "b_0" ]
    (Set.to_list (Ty.free_trans_vars result))

(* Comparing two [forall]s with different binder names must not let one
   binder capture a name of the other body: a name free on one side, or an
   occurrence re-bound by an inner [forall] of the same name, distinguishes
   the types. Each comparison (alpha_equal, matches_annotation, compat) opens
   binders itself, so each is checked. *)
let forall_capture_pairs =
  let v n = Ty.Transition.Var (n, Some Ty.Transition.DirQ) in
  let all n body = Ty.TForallTrans (n, Ty.Transition.DirQ, Ty.Quote, body) in
  [
    ( "outer binder name free on the other side",
      all "a" (Ty.TCode (v "a", Ty.TCode (v "a", Ty.TInt))),
      all "b" (Ty.TCode (v "b", Ty.TCode (v "a", Ty.TInt))) );
    ( "renamed occurrence captured by an inner binder",
      all "a" (all "a" (Ty.TCode (v "a", Ty.TInt))),
      all "b" (all "a" (Ty.TCode (v "b", Ty.TInt))) );
  ]

let test_forall_comparisons_avoid_capture () =
  List.iter forall_capture_pairs ~f:(fun (label, t1, t2) ->
      Alcotest.(check bool)
        (label ^ ": alpha_equal") false (Ty.alpha_equal t1 t2);
      Alcotest.(check bool)
        (label ^ ": alpha_equal (swapped)")
        false (Ty.alpha_equal t2 t1);
      Alcotest.(check bool)
        (label ^ ": matches_annotation")
        false
        (Ty.matches_annotation ~written:t1 t2);
      Alcotest.(check bool) (label ^ ": compat") false (Ty.compat t1 t2))

let test_forall_comparisons_still_identify_alpha_variants () =
  let v n = Ty.Transition.Var (n, Some Ty.Transition.DirQ) in
  let all n body = Ty.TForallTrans (n, Ty.Transition.DirQ, Ty.Quote, body) in
  (* [a] occurs in the right body, but only under its own inner binder. *)
  let t1 = all "a" (Ty.TCode (v "a", all "c" (Ty.TCode (v "c", Ty.TInt)))) in
  let t2 = all "b" (Ty.TCode (v "b", all "a" (Ty.TCode (v "a", Ty.TInt)))) in
  Alcotest.(check bool) "alpha_equal" true (Ty.alpha_equal t1 t2);
  Alcotest.(check bool)
    "matches_annotation" true
    (Ty.matches_annotation ~written:t1 t2);
  Alcotest.(check bool) "compat" true (Ty.compat t1 t2)

let generated_name_tests =
  [
    Alcotest.test_case "subst rename avoids free body classifier" `Quick
      test_subst_rename_avoids_free_body_classifier;
    Alcotest.test_case "forall comparisons avoid capture" `Quick
      test_forall_comparisons_avoid_capture;
    Alcotest.test_case "forall comparisons still identify alpha-variants" `Quick
      test_forall_comparisons_still_identify_alpha_variants;
  ]

(** Export test suites for runner *)
let suites : unit Alcotest.test list =
  [
    ("Ty - Equality", type_equal_tests);
    ("Ty - String Conversion", string_of_tests);
    ("Ty - World", world_tests);
    ("Ty - Transition", transition_tests);
    ("Ty - Stage", stage_tests);
    ("Ty - Free Vars", free_vars_tests);
    ("Ty - Substitution", subst_tests);
    ("Ty - Tuple", tuple_tests);
    ("Ty - Alpha-Equivalence", alpha_equal_tests);
    ("Ty - TCodeSeq", code_seq_tests);
    ("Ty - TVar", tvar_tests);
    ("Ty - Forall Kind", forall_kind_tests);
    ("Ty - matches_annotation", matches_annotation_tests);
    ("Ty - generated names", generated_name_tests);
  ]
