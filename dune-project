(lang dune 3.20)

(using menhir 3.0)

(name ohml)

(generate_opam_files true)

(source
 (github ecofighter/ohml))

(authors "Shota Arakaki <syotaa1@gmail.com>")

(maintainers "Shota Arakaki <syotaa1@gmail.com>")

(license MIT)

(package
 (name ohml)
 (synopsis "Modal quantum lambda calculus with world-indexed types")
 (description "\
OHML is a prototype interpreter for a multi-stage language for quantum-classical
hybrid programs. Its type system extends Tsukada and Igarashi's
environment-classifier calculus with two families of stages (Classical and
Quantum) and direction-sensitive cross-stage persistence.

Features:
- World-indexed code types with named staging (gen, quote, unquote) and the
  region / run / splice surface
- Code quantifiers and crossing quantifiers (forall / xforall) over classifiers
- Quantum/Classical stage separation enforced by the type checker
- Two engines: a reference evaluator written rule by rule from the operational
  semantics, and a register VM tested for agreement with it
- Staged evaluation that accumulates a flat gate sequence and sends it to a
  backend at each measurement (internal state-vector simulator or
  OpenQASM/Qiskit Aer)
- REPL")
 (depends
  (ocaml (>= 5.4))
  (dune (>= 3.20))
  (menhir (>= 20220210))
  (menhirLib (>= 20220210))
  (base (>= v0.17.0))
  (ppx_base (>= v0.17.0))
  (stdio (>= v0.15.0))
  (lacaml (>= 11.1.1))
  linenoise
  (alcotest :with-test)
  (qcheck :with-test)
  (qcheck-alcotest :with-test)
  (odoc :with-doc))
 (tags
  ("lambda calculus"
   "interpreter"
   "modal logic"
   "modal types"
   "staged computation"
   "quantum computing"
   "world-indexed types"
   "functional programming"
   "programming languages"
   "type systems")))

; See the complete stanza docs at https://dune.readthedocs.io/en/stable/reference/dune-project/index.html
