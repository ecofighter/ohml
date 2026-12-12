open! Base

let test_empty_bijection () =
  let bij = Ohml.Alpha.empty in
  (* Free variables should pass through (same name required) *)
  Alcotest.(check bool)
    "free var same name" true
    (Ohml.Alpha.check_term ~left:"x" ~right:"x" bij);
  Alcotest.(check bool)
    "free var diff name" false
    (Ohml.Alpha.check_term ~left:"x" ~right:"y" bij)

let test_extend_term () =
  let bij = Ohml.Alpha.empty in
  let bij' = Ohml.Alpha.extend_term ~left:"x" ~right:"y" bij in
  match bij' with
  | None -> Alcotest.fail "extend_term returned None"
  | Some bij' ->
      Alcotest.(check bool)
        "bound vars match" true
        (Ohml.Alpha.check_term ~left:"x" ~right:"y" bij');
      Alcotest.(check bool)
        "bound vars mismatch" false
        (Ohml.Alpha.check_term ~left:"x" ~right:"z" bij');
      (* Free var still requires same name *)
      Alcotest.(check bool)
        "free var still works" true
        (Ohml.Alpha.check_term ~left:"z" ~right:"z" bij')

let test_extend_conflict () =
  let bij = Ohml.Alpha.empty in
  let bij' = Ohml.Alpha.extend_term ~left:"x" ~right:"y" bij in
  match bij' with
  | None -> Alcotest.fail "first extend failed"
  | Some bij' ->
      (* Conflicting binding should fail *)
      let bij'' = Ohml.Alpha.extend_term ~left:"x" ~right:"z" bij' in
      Alcotest.(check bool) "conflict returns None" true (Option.is_none bij'')

let test_extend_trans () =
  let bij = Ohml.Alpha.empty in
  let bij' = Ohml.Alpha.extend_trans ~left:"alpha" ~right:"beta" bij in
  match bij' with
  | None -> Alcotest.fail "extend_trans returned None"
  | Some bij' ->
      Alcotest.(check bool)
        "trans match" true
        (Ohml.Alpha.check_trans ~left:"alpha" ~right:"beta" bij');
      Alcotest.(check bool)
        "trans mismatch" false
        (Ohml.Alpha.check_trans ~left:"alpha" ~right:"gamma" bij')

let tests =
  [
    ("empty bijection", `Quick, test_empty_bijection);
    ("extend term", `Quick, test_extend_term);
    ("extend conflict", `Quick, test_extend_conflict);
    ("extend trans", `Quick, test_extend_trans);
  ]

let suites = [ ("Alpha", tests) ]
