# OHML

A prototype interpreter for a multi-modal staged language for
quantum-classical hybrid programs. The type system is a two-family
(classical/quantum) extension of Tsukada & Igarashi's environment-classifier
calculus with direction-sensitive cross-stage persistence. A program is
type-checked and elaborated, then executed by staged evaluation: a quote is
built into a term when it is reached, the quantum part of a region applies its
gates to a register that accumulates a flat gate sequence, and the sequence is
sent to a quantum backend at each measurement.

There are two engines. `eval` is the reference evaluator, written rule by rule
from the operational semantics; the register VM is the default and is tested
for agreement with `eval`.

Comments in the source cite design notes under `docs/`; those notes are not part of this distribution.

## Requirements

- OCaml 5.4.1, dune >= 3.20 (opam dependencies include lacaml)
- Optional, for the OpenQASM backend: Python with Qiskit Aer 0.17.2

Install the dependencies with opam, or enter the Nix development shell, which
provides all of them. Qiskit and Qiskit Aer are installed by
[uv](https://docs.astral.sh/uv/) into a local `.venv` from `uv.lock`; the Nix
shell does this on entry and puts the environment on `PATH`. Without Nix, run
`uv sync` and activate `.venv`:

```sh
nix develop                               # Nix: everything
opam install . --deps-only --with-test    # or opam, and for the Aer backend:
uv sync && . .venv/bin/activate
```

## Build and test

```sh
dune build
dune runtest                            # all three test suites
dune exec test/unit/run_unit_tests.exe  # unit tests only
dune exec test/integration/run.exe      # integration tests only
dune exec test/probabilistic/run.exe    # probabilistic tests only
```

The probabilistic suite compares the two engines on 300 generated staged
programs (final value, circuits sent to the backend, kind of failure). A larger
comparison from a chosen seed and size runs with:

```sh
OHML_STAGED_SEED=1 OHML_STAGED_N=3000 \
  dune exec test/probabilistic/run.exe -- test "Staged program generator" 3 -v
```

The test fails, printing the program, if the engines disagree on one. With
`-v` it also prints how the programs ended, on both engines alike: with a
value, or with a run-time error of which kind.

The paper reports this comparison for seeds 1 to 20 with 3,000 programs each,
60,000 programs in all. The following runs them and adds up the counts; it
takes about half a minute after the build.

```sh
for s in $(seq 1 20); do
  OHML_STAGED_SEED=$s OHML_STAGED_N=3000 \
    dune exec test/probabilistic/run.exe -- test "Staged program generator" 3 -v \
    || echo "seed $s: FAILED" >&2
done | sed -n 's/^Outcomes.*engines: //p' | tr ',' '\n' |
  awk '{ n = $1; $1 = ""; total[$0] += n } END { for (k in total) print total[k] k }'
```

It prints the totals, in some order:

```
35537 values
16519 err(division by zero)
4345 err(invalid gate arguments)
3599 err(array index out of range)
```

The three kinds of run-time error add up to 24,463.

## Run

```sh
dune exec ohml -- run example/quantum_loop.ohml   # default engine (vm)
dune exec ohml -- run --engine=eval <file>        # reference evaluator
dune exec ohml -- run --backend=openqasm:aer <file>
dune exec ohml -- repl                            # REPL; prints elaborated types
```

`example/quantum_loop.ohml` and `example/search.ohml` are the case studies of
the accompanying paper, and `example/gallery/` holds further quantum programs
with their expected results. The programs under `example/rejected/` are
ill-typed, each rejected statically: `reject1`-`reject7` are the paper's seven,
in the paper's order, `search_region_prelude` is the original form of
`search.ohml`, whose region calls outer functions in its prelude, and the rest
are programs that break one typing rule each, named in the comment at the top
of the file.

## Proofs

[`PROOFS.md`](PROOFS.md) holds drafts of hand-written proofs of the four
properties (P1-P4) that the paper states of the calculus. They have been
neither mechanically verified nor peer-reviewed, and they say nothing about
this implementation.

## License

MIT
