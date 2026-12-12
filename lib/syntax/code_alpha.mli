(** Equality of Core terms up to renaming, for comparing code values.

    The one α-equivalence for values: the evaluator's {!Semantics.Eval}
    comparison and the test harness both use it. Unlike {!Core.alpha_equal},
    which is strict on purpose (a re-bound name with a different partner is a
    mismatch), a binder here simply shadows: the terms the evaluator builds
    re-bind names, as (E-LetRec)'s λx.(let rec f = λx.M in M) does. Every
    occurrence of a name goes through the bijection: the classifiers inside type
    annotations and the variables of capture clauses as well as term-level
    occurrences. *)

open! Base

(** How free names are compared: [Exact]ly, or up to one consistent bijection
    over the whole comparison ([Renamed]). The second is for comparing a
    program's result with the result of a renamed copy of the program, where a
    code value may still mention, free, the variables of the environment it
    closes over. *)
type free = Exact | Renamed

(** Whether classifier names are compared (up to renaming of bound ones) or
    [Ignored]. No evaluation rule reads a classifier name, so two code values
    that differ only in classifier names behave alike; an engine that does not
    rename classifiers at [@[β]] (the VM) gives such values. *)
type classifiers = Compared | Ignored

val equivalent :
  ?manifests:bool ->
  ?classifiers:classifiers ->
  free:free ->
  Core.term ->
  Core.term ->
  bool
(** [equivalent ~free a b]: [a] and [b] are equal up to renaming of bound term
    variables and classifiers ([free = Exact]), or additionally up to one
    consistent renaming of their free names ([free = Renamed]). With
    [~manifests:false] the capture clauses of quotes and crossings are not
    compared: in a code value they carry no meaning (substitution empties them),
    and the inferred ones are not invariant under renaming. With
    [~classifiers:Ignored] classifier names are not compared at all. *)
