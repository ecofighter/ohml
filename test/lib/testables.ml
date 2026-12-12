(** Alcotest testable type definitions for OHML types.

    All testables should be defined here and imported by tests. This avoids
    duplication and ensures consistent comparison semantics. *)

open! Base

(** Testable for terms - uses alpha-equivalence *)
let term : Ohml.Syntax.Core.term Alcotest.testable =
  let pp fmt t =
    Stdlib.Format.fprintf fmt "%s" (Ohml.Syntax.Core.string_of_term t)
  in
  Alcotest.testable pp Ohml.Syntax.Core.alpha_equal

(** Testable for types - uses alpha-equivalence *)
let ty : Ohml.Ty.t Alcotest.testable =
  let pp fmt t = Stdlib.Format.fprintf fmt "%s" (Ohml.Ty.string_of t) in
  Alcotest.testable pp Ohml.Ty.alpha_equal

(** Testable for worlds *)
let world : Ohml.Ty.World.t Alcotest.testable =
  let pp fmt w = Stdlib.Format.fprintf fmt "%s" (Ohml.Ty.World.string_of_t w) in
  Alcotest.testable pp Ohml.Ty.World.equal

(** Testable for big-step evaluator values - uses alpha-equivalence *)
let bigstep_value : Ohml.Semantics.Eval.value Alcotest.testable =
  let pp fmt v =
    Stdlib.Format.fprintf fmt "%s" (Ohml.Semantics.Eval.string_of_value v)
  in
  Alcotest.testable pp Ohml.Semantics.Eval.alpha_equal_value

(** Testable for transitions *)
let transition : Ohml.Ty.Transition.t Alcotest.testable =
  let pp fmt t =
    Stdlib.Format.fprintf fmt "%s" (Ohml.Ty.Transition.string_of_t t)
  in
  Alcotest.testable pp Ohml.Ty.Transition.equal

(** Testable for tokens *)
let token : Ohml.Parser.token Alcotest.testable =
  let pp fmt _t = Stdlib.Format.fprintf fmt "<token>" in
  let equal t1 t2 = Poly.equal t1 t2 in
  Alcotest.testable pp equal
