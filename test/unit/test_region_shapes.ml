open! Base
module R = Ohml.Syntax.Region_shapes
module C = Ohml.Syntax.Core
module Ty = Ohml.Ty

(* Core.Int and Core.Bool are plain constructors (not records):
   Int of int, Bool of bool — confirmed from lib/syntax/core.ml line 33-34. *)
let v name : C.term = C.Var { name; ty = None }
let i n : C.term = C.Int n

let test_effect_free () =
  Alcotest.(check bool) "var effect-free" true (R.effect_free (v "x"));
  (* values and structural args over them are effect_free (strict eval cannot
     raise), so aggressive C1 β may substitute/discard them. *)
  Alcotest.(check bool)
    "literal tuple of ints effect-free" true
    (R.effect_free (C.Tuple { elements = [ i 1; i 2 ]; ty = None }));
  Alcotest.(check bool)
    "lambda (a value) effect-free" true
    (R.effect_free
       (C.Abs
          { param = C.PatVar "p"; param_ty = Ty.TInt; body = i 5; ty = None }));
  Alcotest.(check bool)
    "gate NOT effect-free (carries runtime preconditions)" false
    (R.effect_free
       (C.Gate1 { gate = C.GateX; target = i 0; state = v "q"; ty = None }))

let suites =
  [
    ( "Region_shapes",
      [ Alcotest.test_case "effect_free" `Quick test_effect_free ] );
  ]
