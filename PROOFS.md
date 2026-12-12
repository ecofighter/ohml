# Drafts of hand-written proofs of Properties P1-P4

## 0. Status of this document

This document accompanies the paper *Interpreter Implementation of a Multi-Modally Typed Staged Language for Quantum-Classical Hybrid Distributed Execution*, which presents a staged calculus for quantum-classical hybrid computation and its implementation, *ohml*. It belongs to the implementation tagged `v0.1.4`, and the numbers of sections, figures, definitions and properties that it quotes are those of the version of the paper that accompanies that tag. The paper states four properties of evaluation, P1-P4, without proof. This document gives the complete system (syntax, typing rules, operational semantics, including everything the paper omits) and our draft proofs of the four properties.

- This document is a **draft of hand-written proofs**. It has been **neither mechanically verified nor peer-reviewed**.
- The paper states Properties P1-P4 as properties that the system is intended to satisfy; it does not claim them as established, and this document does not change that. The labels "Lemma", "Theorem", "Corollary" and "Proposition" below name the statements that these drafts argue for; they are not results claimed as established.
- No step of the proofs relies on the result of running a program.
- The relation between the rules of this document and the implementation is **not proved**. Nothing below is a statement about the implementation.
- Places where the argument is a sketch, where a group of cases is represented by one of them, or where we did not check the details, are marked in place with **(sketch)** or **(not checked in detail)** and are collected in Section 11.
- **Scope of P1-P3.** As in the paper, "in the evaluation of `P`" means "in every derivation of `ε ⊢ P ⇓ o`, for any outcome `o`". A derivation is a finite, complete tree, and a diverging evaluation has none. Corollary 7.2, Theorem 8.1 and Theorem 9.2, like Properties P1-P3 of the paper, are therefore statements about complete derivations: about an evaluation that does not terminate they hold vacuously and say nothing. Corollary 7.3 and Remark 8.4 carry the typing invariant behind P1, and the statement of P2, over to *partial derivations*, which are our formal account of an evaluation in progress; P3 is not carried over. P4 is stated as the existence of derivations.
- **Pattern binders.** The cases for pattern binders (`λp`, `let p` with `p` other than a variable) are written out (Lemma 6.14, Corollary 6.15, and the cases (E-App), (E-Let) of Theorem 7.1 and Lemma 10.2), but they have received less scrutiny than the single-variable cases.
- **Choices.** Where the paper does not fix a detail of the semantics and we had to, the choice is marked † and "our choice" at the place where the rule is stated.

Notation, names and numbering follow the paper. Rules and notions that the paper does not show are marked with a dagger (†) at their first appearance; the dagger also marks our choices, as just said.

Mathematics is written with Unicode symbols. `⊢_A` is the typing judgement at stage `A`; for a compound stage we write `⊢_(Aα)`. `mode(A)` is the mode of a stage, `pers` is persistability, `⌊L⌋` the ground type under the layers of `L`.

A bar denotes a finite list or set (`ȳ` a manifest; `ᾱ`, `γ̄` classifiers and `W̄` their worlds; `Ū` a list of gates; `x̄`, `v̄`, `ℓ̄`), and a hat marks a frontier name (`γ̂`, `δ̂`). Both are combining characters and may appear displaced in some fonts. A few letters serve twice, always in different syntactic positions: `S` is a stage and labels the clauses (S1)-(S3); `D` is a typing derivation and the class of data-or-code types; `W` is a world and labels (W1)-(W5); `B` and `E` are stages, and (E), (B), (D) name the parts of Theorem 7.1; `X`, `Y`, `Z`, `H` occur only as names of gates.

---

## 1. Correspondence with the paper

| Paper | This document |
|-------|---------------|
| Core calculus (Section 3.2), types and contexts (Section 4.1) | Section 2 |
| Definition 1 (well-formed stage) | Section 3, Definition 1 (extended to frontier names) |
| Definition 2 (type well formed at a stage) | Section 3, Definition 2 |
| Definition 3 (classes of types `G`, `R`, `D`, `L`) | Section 3, Definition 3 |
| Definition 4 (persistability) | Section 3, Definition 4 |
| Definition 5 (inferred manifest) | Section 3, Definition 5 |
| Definition 6 (dispatchable layered type) | Section 3, Definition 6 |
| Figure 3 (variables, functions, staging fragment) | Section 4.1 |
| Figure 4 (boundary and execution rules) | Section 4.2 |
| Appendix A (classical constructs) | Section 4.3 |
| Appendix B (constant signatures) | Section 4.4 |
| "third form of classifier binding", "typing rule for registers" (Section 4.1, omitted there) | Section 2.3 (binding `:!`), Section 4.5 (rule (Reg)†), Section 3, Definitions 7-9† |
| Figure 5 (operational semantics) and the rules described in its text | Section 5 (all rules) |
| Lemma 1 (Regularity) | Lemma 6.2 (a) |
| Proposition 1 (Boundary mode inversion) | Proposition 8.2 |
| Proposition 2 (Register variables) | Proposition 8.3 |
| Property P1 (Type safety) | Theorem 7.1, Corollary 7.2 (complete derivations); Corollary 7.3 (partial derivations) |
| Property P2 (World consistency) | Theorem 8.1 (complete derivations); Remark 8.4 (partial derivations) |
| Property P3 (Register confinement) | Theorem 9.2 (complete derivations) |
| Property P4 (Quantum segments) | Theorem 10.4 (existence of derivations); Theorem 10.7: (S1) existence, (S2) every segment, (S3) the circuit (independence of the initial bits by Lemma 10.6; uniqueness by Lemmas 6.13 and 6.12 (b), sketches) |
| Pattern binders `λp`, `let p` (Section 3.2, Appendix A) | Section 4.3 (typing of patterns), Section 5.3 (matching), Lemma 6.14, Corollary 6.15, and the cases (E-App), (E-Let) of Theorem 7.1 and Lemma 10.2; see Section 11, item 4 |
| Restrictions (R1)-(R5) | used as rule premises: (R1) Definition 4; (R2) the mode premises of (If), (LetRec), (Op), (UnOp), (Array), (Const) and the base-type premise of (Abs); (R3) Definition 1, (InsE), (InsR); (R4) the typing rule (Meas), whose register argument is the whole register and whose continuation stands at a new classical stage, and Theorem 10.7 (S2); (R5) not addressed |

---

## 2. Syntax

### 2.1 Core terms

```
M, N ::= x | n | true | false
       | λp:τ.M | M N
       | let p = M in N | let rec f:τ = λx:σ.M in N
       | if M then N1 else N2 | M op N | uop M
       | (M1, …, Mn)   (n ≠ 1) | M.i | [M1; …; Mm]   (m ≥ 0)
       | κ M1 … Mk                         (saturated constant: gate or array operation)
       | Λα:W.M | ▶α[ȳ] M | ◀α M | M @[] | M @[β]
       | init γ. x = M1 [ȳ] in M2
       | meas δ. x = M1 [ȳ] in M2
       | dispatch M
       | r                                 (register; arises only during evaluation)

p ::= x | _ | () | (p, …, p)
r ::= reg^F(n, g, Ū)
```

- `W ∈ {C, Q}` is a world. `op` ranges over `+ - * / %`, `= < <= > >=`, `|| &&`; `uop` over `not` and unary `-`.
- `n` ranges over the mathematical integers†, and `/` and `%` are some fixed total functions on pairs with a non-zero second component† (our choice: the paper fixes neither the range of integers nor the rounding of division and remainder). The proofs depend on neither.
- `ȳ` is a manifest, a finite list of term variables; `[ȳ]` is omitted when empty.
- `Λα:W.M` binds the classifier `α` in `M`. `init γ. x = M1 [ȳ] in M2` binds `γ` and `x` in `M2` (not in `M1`); likewise `meas δ. x = …`.
- A register `reg^F(n, g, Ū)` records the frontier `F` (Section 2.3) at which it was created, its width `n`, its initial bits `g` (an array of booleans of length `n`) and the list `Ū` of gates `κ(ℓ1 … ℓj)` applied so far, the `ℓi` being integer literals. Source programs contain no register.
- Terms are identified up to renaming of bound variables and bound classifiers (α-equivalence). We adopt the paper's convention: bound variables and bound classifiers are distinct from one another and from the names in the context.
- The surface type ascription `(M : τ)` and the annotation of `let p:τ = …` are typed by (Ascribe) (Section 4.3) and have no evaluation rule of their own: the semantics is defined on terms from which they have been erased† (our choice; the paper gives no evaluation rule for an ascription). Since the conclusion of (Ascribe) keeps the synthesised type, erasure preserves typing.
- The variables of a pattern are pairwise distinct (the paper's convention that bound variables, those of one pattern included, are distinct from one another). A single variable is a pattern; rules and proofs are stated for patterns, and where a rule is displayed with a variable `x` it is this special case. A pattern in which a variable occurs twice, such as `(x, x)`, is therefore outside the calculus of this document, and nothing below covers a program that contains one.

### 2.2 Types

```
τ, σ ::= int | bool | qubits | array τ | τ1 × … × τn   (n ≠ 1)
       | τ → σ | ▷α τ | ∀α:W. τ | ∀×α:W. ▷α τ
```

`∀α:W.τ` is the quote quantifier, `∀×α:W.▷α τ` the crossing quantifier. Types are identified up to renaming of bound classifiers. The only substitution of classifiers is a renaming `τ[α := β]`. A type is *closed* if no classifier is free in it; `FTV(τ)` is the set of its free classifiers.

### 2.3 Stages, contexts, frontiers

A *stage* `A`, `B`, `E`, `S`, `T` is a finite sequence of classifiers; `ε` is the empty stage. `A ⊑ A'` means that `A` is a prefix of `A'` (possibly equal).

```
Γ ::= · | Γ, x : τ @ A | Γ, α : W @ A | Γ, γ :× W @ A | Γ, γ̂ :! W @ A  †
Δ ::= finite set of entries y@E
```

- `x : τ @ A` records a variable, its type and the stage at which it was bound.
- `α : W @ A` records a *quote classifier* (bound by a generaliser); `γ :× W @ A` a *crossing classifier* (bound by an `init` or `meas` crossing of a term).
- † `γ̂ :! W @ A` records a *frontier name*: a classifier chosen by rule (D-Init) or (D-Meas) when a dispatch opens a crossing. This is the third form of binding that the paper mentions and omits. No term former binds a frontier name: (Gen) adds a binding of the form `:`, and (Init) and (Meas) add one of the form `:×`. Frontier names never occur in the typing of a source program.
- For a classifier `α` bound in `Γ` at `A` with world `W` we write `bs(α) = A` and `W(α) = W`.
- `mode(ε) = C` and `mode(Aα) = W(α)`.
- `Δ|_A = { y@E ∈ Δ | E ⊑ A }`. `Δ, ȳ@A` adds the entry `yj@A` for each `yj` of `ȳ`. `Δ ∖ x` removes all entries of the form `x@E`.
- A classifier is *fresh* if it occurs in neither `Γ` nor `Δ`.
- † A *frontier* `F` is a sequence of frontier names. `mode(F)` is defined as for stages: a name added by (D-Init) has world `Q`, one added by (D-Meas) has world `C`, and `mode(ε) = C`.

`Γ` is *well formed* (`Γ ok`) if each classifier is bound once, at a stage that is well formed (Definition 1) with respect to the part of `Γ` that precedes the binding; for each `x : τ @ A` the stage `A` is well formed and `τ` is well formed at `A` (Definition 2), both with respect to the preceding part; and † the bindings of the form `:!` form one chain `γ̂1 :! W1 @ ε, γ̂2 :! W2 @ γ̂1, …, γ̂m :! Wm @ γ̂1…γ̂(m-1)`.

Every typing judgement `Γ; Δ ⊢_A M : τ` assumes `Γ ok` and that `A` is well formed in `Γ`.

### 2.4 Values and code

```
v, u ::= n | true | false | (v1, …, vn) | [v1; …; vm]
       | λp:τ.M | Λα:W.v | ▶α c | r
       | init γ. x = g in c | meas δ. x = r in c
g    ::= n | true | false | (g1, …, gn) | [g1; …; gm]          (ground values)
```

Values are terms. In a value the manifests of the outermost quotation or crossing are empty and are not written. `c` in a value is *code of depth 1*. In general `c` is code of depth `k ≥ 1` if `code_k(c)` holds, where

```
code_k(x), code_k(n), code_k(true), code_k(false)
code_k(◀α M)                       iff  k ≥ 2 and code_(k-1)(M)
code_k(▶β[ȳ] M)                    iff  code_(k+1)(M)
code_k(init γ. x = M1 [ȳ] in M2)   iff  code_k(M1) and code_(k+1)(M2)     (same for meas)
code_k(any other term former)      iff  all immediate subterms satisfy code_k
code_k(r) does not hold
```

This is the paper's description: code of depth `k` contains no register, and counting `k` at the root, plus one on entering the body of a quotation or the continuation of a crossing, minus one on entering an unquotation, the count never reaches zero. `code_k(c)` implies `code_(k+1)(c)` (induction on the definition).

A *suspended crossing* is a value of the form `init γ. x = g in c` (suspended initialisation) or `meas δ. x = r in c` (suspended measurement).

Rules (E-Quote), (E-Init) and (E-Meas) keep the manifest of the term they evaluate, as in the paper. If that manifest is not empty the result is not a value of the grammar above. † We then still take it as the outcome of the judgement (our choice; the paper's grammar of values does not show manifests); it has none of the shapes required by (E-InsE), (D-Quote), (D-Init) and (D-Meas), which therefore yield stuck on it (Section 5.6), while (B-Esc1) accepts it, as the paper writes that rule. In typed terms the case does not arise (Lemma 6.3 (b)).

---

## 3. Definitions

**Definition 1 (Well-formed stage).** `Γ ⊢ ε ok`; and `Γ ⊢ Aα ok` iff `Γ ⊢ A ok` and `Γ` binds `α` at `A`, that is, `α : W @ A ∈ Γ` or `α :× W @ A ∈ Γ` or † `α :! W @ A ∈ Γ` for some `W`.

**Definition 2 (Type well formed at a stage).** `int` and `bool` are well formed at every stage, and

```
Γ ⊢_A qubits ok            iff  mode(A) = Q
Γ ⊢_A array τ ok           iff  mode(A) = C and Γ ⊢_A τ ok
Γ ⊢_A τ1 × … × τn ok       iff  Γ ⊢_A τi ok for all i
Γ ⊢_A τ → σ ok             iff  Γ ⊢_A τ ok and Γ ⊢_A σ ok
Γ ⊢_A ▷α τ ok              iff  α : W @ A ∈ Γ and Γ ⊢_(Aα) τ ok
Γ ⊢_A ∀α:W. τ ok           iff  Γ, α : W @ A ⊢_A τ ok
Γ ⊢_A ∀×α:W. ▷α τ ok       iff  W ≠ mode(A) and Γ, α :× W @ A ⊢_(Aα) τ ok
```

In the clause for `▷α τ` the binding of `α` must be of the quote form `:`. Hence a type well formed in some context never contains `▷γ` for a crossing classifier or a frontier name `γ`.

**Definition 3 (Classes of types).**

```
G ::= int | bool | array G | G1 × … × Gn                      (ground types)
R ::= int | bool | qubits | R1 × … × Rn                       (base types)
D ::= int | bool | array D | D1 × … × Dn | ∀α:W. D | ▷α τ     (data-or-code types)
L ::= G | ∀α:W. ▷α L | ∀×α:W. ▷α L                            (layered types)
```

`∀α:W.▷α` is a *quote layer*, `∀×α:W.▷α` a *crossing layer*; `⌊L⌋` is the ground type under all the layers of `L`. Every layered type is closed.

**Definition 4 (Persistability).** `pers(τ, Q)` iff `τ` is `int` or `bool`, or `τ` has the form `∀α:Q.▷α σ`, is closed, and `· ⊢_ε τ ok`. `pers(τ, C)` iff `τ` is a data-or-code type, closed, and `· ⊢_ε τ ok`.

Function types, `qubits` and the crossing types are persistable into neither world.

**Definition 5 (Inferred manifest).** Let a crossing or quotation at stage `A` enter a stage of world `W`, with continuation (respectively body) `M`. Its inferred manifest is `{ x ∈ FV(M) | x : σ @ A' ∈ Γ, A' ⊑ A, pers(σ, W) }`.

The inference of manifests happens before type checking. The typing rules and all proofs below concern terms whose manifests are explicit; Definition 5 plays no role in the proofs.

**Definition 6 (Dispatchable layered type).**

```
disp_w(G)                iff  w = C
disp_w(∀α:W. ▷α L)       iff  W = w and disp_w(L)
disp_w(∀×α:W. ▷α L)      iff  W ≠ w and disp_W(L)
```

The following three notions are not in the paper. They are the "context admissible for a frontier" and "Δ bounded by a frontier" used in the typing of run-time terms.

**Definition 7† (Frontier of a context).** The frontier of a well-formed `Γ` is the sequence `γ̂1 … γ̂m` of its frontier names in the order of the chain (Section 2.3); it is `ε` if `Γ` has no binding of the form `:!`. Bindings of the forms `:` and `:×` do not change the frontier.

**Definition 8† (Admissible context).** `Γ` is *`F`-admissible* if (i) `Γ ok`, (ii) the frontier of `Γ` is exactly `F`, and (iii) every term variable `x : τ @ B` of `Γ` satisfies `F ⊑ B` and `F ≠ B`.

Condition (iii) says that every variable bound at or before the current frontier has already been replaced by a value; the variables that remain in the context are those of binders under which building currently stands, and they belong to strictly later stages. We call them *symbolic variables*.

If `Γ` is `F`-admissible, so is `Γ` extended by a fresh classifier binding of the form `:` or `:×` at a well-formed stage, or by a term variable at a stage `F·S` with `S ≠ ε` (and a type well formed there).

**Definition 9† (Bounded persistence context).** `Δ` is *bounded by `F`* if every entry `y@E` of `Δ` satisfies `E ⊑ F`. The empty `Δ` is bounded by every `F`; `Δ|_F` is bounded by `F`; and if `Δ` is bounded by `F` it is bounded by every extension of `F`, and `Δ|_F = Δ`.

---

## 4. Typing rules

The judgement is `Γ; Δ ⊢_A M : τ`.

### 4.1 Variables, functions and the staging fragment (Figure 3)

```
(Var)    x : τ @ A ∈ Γ
         ⟹  Γ; Δ ⊢_A x : τ

(VarP)   x : τ @ A ∈ Γ    A ⊑ A'    A ≠ A'    x@E ∈ Δ    E ⊑ A'    pers(τ, mode(A'))
         ⟹  Γ; Δ ⊢_(A') x : τ

(Abs)    Γ ⊢_A τ ok    Γ, x:τ@A; Δ ⊢_A M : σ    mode(A) = Q ⇒ τ is a base type
         ⟹  Γ; Δ ⊢_A λx:τ.M : τ → σ

(App)    Γ; Δ ⊢_A M : τ → σ    Γ; Δ ⊢_A N : τ
         ⟹  Γ; Δ ⊢_A M N : σ

(Gen)    Γ, α : W @ A; Δ ⊢_A M : τ    α fresh
         ⟹  Γ; Δ ⊢_A Λα:W.M : ∀α:W. τ

(▶)      α : W @ A ∈ Γ    Γ; Δ, ȳ@Aα ⊢_(Aα) M : τ
         for all j:  yj : σj @ Aj ∈ Γ,  Aj ⊑ A,  pers(σj, W)
         ⟹  Γ; Δ ⊢_A ▶α[ȳ] M : ▷α τ

(◀)      α : W @ A ∈ Γ    Γ; Δ|_A ⊢_A M : ▷α τ
         ⟹  Γ; Δ ⊢_(Aα) ◀α M : τ

(InsE)   Γ; Δ ⊢_A M : ∀α:W. ▷α τ    mode(A) = W
         ⟹  Γ; Δ ⊢_A M @[] : τ

(InsR)   Γ; Δ ⊢_A M : ∀α:W. τ    β : W @ A ∈ Γ
         ⟹  Γ; Δ ⊢_A M @[β] : τ[α := β]
```

In (▶), (◀) and (InsR) the bindings `α : W @ A` and `β : W @ A` are of the quote form. There is no quotation, unquotation, renaming or empty instantiation for a crossing classifier or a frontier name. (Abs) is displayed for a variable; for a pattern parameter the rule is the same with `Γ, p:τ@A` (Section 4.3) in place of `Γ, x:τ@A`, and concludes `λp:τ.M : τ → σ`.

### 4.2 Boundary and execution rules (Figure 4)

```
(Init)   Γ; Δ ⊢_A M1 : array bool    mode(A) = C    γ fresh
         Γ, γ :× Q @ A, x:qubits@Aγ; Δ, ȳ@Aγ ⊢_(Aγ) M2 : τ
         for all j:  yj : σj @ Aj ∈ Γ,  Aj ⊑ A,  pers(σj, Q)
         ⟹  Γ; Δ ⊢_A init γ. x = M1 [ȳ] in M2 : ∀×γ:Q. ▷γ τ

(Meas)   Γ; Δ ⊢_A M1 : qubits    mode(A) = Q    δ fresh
         Γ, δ :× C @ A, x:array bool@Aδ; Δ, ȳ@Aδ ⊢_(Aδ) M2 : τ
         for all j:  yj : σj @ Aj ∈ Γ,  Aj ⊑ A,  pers(σj, C)
         ⟹  Γ; Δ ⊢_A meas δ. x = M1 [ȳ] in M2 : ∀×δ:C. ▷δ τ

(Dispatch)  Γ; Δ ⊢_A M : L    L is not a ground type    mode(A) = C    disp_C(L)
         ⟹  Γ; Δ ⊢_A dispatch M : ⌊L⌋
```

### 4.3 Classical constructs (Appendix A)

Every rule passes `Δ` on unchanged.

```
(True)   Γ; Δ ⊢_A true : bool        (False)  Γ; Δ ⊢_A false : bool        (Int)  Γ; Δ ⊢_A n : int

(Array)  Γ; Δ ⊢_A Mi : τ (1 ≤ i ≤ m)    mode(A) = C    Γ ⊢_A τ ok
         ⟹  Γ; Δ ⊢_A [M1; …; Mm] : array τ

(If)     Γ; Δ ⊢_A M : bool    Γ; Δ ⊢_A N1 : τ    Γ; Δ ⊢_A N2 : τ    mode(A) = C
         ⟹  Γ; Δ ⊢_A if M then N1 else N2 : τ

(Let)    Γ; Δ ⊢_A M : σ    Γ, x:σ@A; Δ ⊢_A N : τ
         ⟹  Γ; Δ ⊢_A let x = M in N : τ

(LetPair) Γ; Δ ⊢_A M : σ    Γ, p:σ@A; Δ ⊢_A N : τ
         ⟹  Γ; Δ ⊢_A let p = M in N : τ
         (Γ, p:σ@A binds each variable of p at the corresponding component of σ)

(LetRec) τ = σ → τ'    Γ ⊢_A τ ok    mode(A) = C
         Γ, f:τ@A; Δ ⊢_A λx:σ.M : τ    Γ, f:τ@A; Δ ⊢_A N : ρ
         ⟹  Γ; Δ ⊢_A let rec f:τ = λx:σ.M in N : ρ          (the right-hand side is a syntactic λ)

(Tuple)  Γ; Δ ⊢_A Mi : τi (i = 1, …, n; n ≠ 1)
         ⟹  Γ; Δ ⊢_A (M1, …, Mn) : τ1 × … × τn

(Proj)   Γ; Δ ⊢_A M : τ1 × … × τn    0 ≤ i < n
         ⟹  Γ; Δ ⊢_A M.i : τ(i+1)

(Ascribe) Γ; Δ ⊢_A M : σ    σ ∼ τ
         ⟹  Γ; Δ ⊢_A (M : τ) : σ

(Op)     Γ; Δ ⊢_A M : ι1    Γ; Δ ⊢_A N : ι2    sig(op) = (ι1 × ι2 → ι)    mode(A) = C
         ⟹  Γ; Δ ⊢_A M op N : ι

(UnOp)   Γ; Δ ⊢_A M : ι1    sig1(uop) = (ι1 → ι)    mode(A) = C
         ⟹  Γ; Δ ⊢_A uop M : ι

(Const)  Γ; Δ ⊢_A Mj : σj (1 ≤ j ≤ k)    κ : σ1 → … → σk → σ    mode(A) = W_κ
         ⟹  Γ; Δ ⊢_A κ M1 … Mk : σ
```

`ι`, `ι1`, `ι2` range over `int` and `bool`. `sig` assigns `int × int → int` to `+ - * / %`, `int × int → bool` to `= < <= > >=`, and `bool × bool → bool` to `|| &&`; `sig1` assigns `bool → bool` to `not` and `int → int` to unary `-`. `σ ∼ τ` holds when the written type `τ` equals `σ` up to renaming of bound classifiers, a written `∀` being allowed to stand for `∀×`. The empty product is the type of `()`; projection is 0-based. There is no subsumption rule: for every term former exactly one rule applies, except for variables, to which (Var) or (VarP) applies.

**Typing of patterns.** `Γ, p:σ@A` is defined by

```
Γ, x:σ@A                 the usual extension
Γ, _:σ@A              =  Γ
Γ, ():σ@A             =  Γ                           if σ is the empty product
Γ, (p1, …, pn):σ@A    =  Γ, p1:σ1@A, …, pn:σn@A      if σ = σ1 × … × σn  (n ≥ 2)
```

and is undefined in all other cases (the shape of `p` does not fit `σ`); (LetPair) and the pattern form of (Abs) then do not apply. The paper states the tuple clause in the caption of its figure; the clauses for `_` and `()` are † our reading. (Let) is the case of (LetPair) in which `p` is a variable.

### 4.4 Constant signatures (Appendix B)

| Constant | Signature | `W_κ` |
|----------|-----------|-------|
| `X`, `H`, `Y`, `Z` | `int → qubits → qubits` | `Q` |
| `CNOT`, `SWAP` | `int → int → qubits → qubits` | `Q` |
| `Toffoli` | `int → int → int → qubits → qubits` | `Q` |
| `array_new` | `int → τ → array τ` | `C` |
| `array_length` | `array τ → int` | `C` |
| `array_get` | `int → array τ → τ` | `C` |
| `array_set` | `int → τ → array τ → array τ` | `C` |
| `array_merge` | `array τ → array τ → array τ` | `C` |
| `array_split` | `int → array τ → (array τ × array τ)` | `C` |

`τ` in the array operations is a schema: each symbol denotes one constant for each type `τ`. A gate has signature `int → … → int → qubits → qubits`: its last argument is the register, the others are qubit indices.

### 4.5 Typing of run-time terms (not shown in the paper)

Run-time terms differ from source terms in two respects: they may contain registers, and they are typed in contexts that contain frontier names (Section 2.3). There is one additional rule.

```
(Reg)†   F is the frontier of Γ    mode(F) = Q
         ⟹  Γ; Δ ⊢_F reg^F(n, g, Ū) : qubits
```

A register is typable only at the stage that equals the frontier of the context, and only if its recorded frontier is that stage. All other rules are unchanged; Definition 1 accepts frontier names in stages.

Values, suspended crossings included, are terms and are typed by the rules above: a suspended initialisation by (Init), a suspended measurement by (Meas) with its register typed by (Reg), a code value `▶α c` by (▶), and so on. The judgements used in the theorems are always of the form `Γ; Δ ⊢_F M : τ` or `Γ; Δ ⊢_(F·S) M : τ` with `Γ` `F`-admissible (Definition 8).

### 4.6 Remarks on manifests and on unquotation

These remarks fix the reading of `Δ`; the proofs do not depend on them.

- An entry `y@E` of `Δ` is a *permission*, not a binding. A variable may be used at a stage other than that of its binding only by (VarP), that is, only if some quotation or crossing that encloses the use has named it in its manifest (and no unquotation in between has cancelled that permission, see below), and only if its type is persistable into the world of the stage of the *use*.
- A boundary need not repeat what an enclosing construct has named: once `y@E` is in `Δ`, every use of `y` at a stage that extends `E` may rely on it, across any number of nested quotations and crossings whose manifests do not mention `y`.
- A manifest is therefore **not** a list of what is transmitted across a boundary, nor a list of everything that is read on the far side. Values that are needed only after a measurement (a classical array, closed classical code) may occur in the continuation of a `meas` inside the continuation of an `init` without being named in the manifest of the `init`; and a variable named by the quotation of an enclosing block needs no entry in the manifests of the crossings inside that block.
- A quotation without a manifest adds no new permission. It does not follow that its body can use no outer variable: permissions granted by enclosing quotations and crossings remain available.
- An unquotation cancels exactly the permissions granted by the quotations that it leaves: the operand of `◀α` at stage `Aα` is typed at stage `A` under `Δ|_A`, which keeps the permissions whose stage is a prefix of `A` and drops the others.

---

## 5. Operational semantics

The semantics is a call-by-value, left-to-right, big-step semantics on core terms, defined by substitution. Rules marked † are not shown in Figure 5 of the paper (the paper describes them in its text as "the usual ones").

### 5.1 Substitution

`M[x := v]` replaces the free occurrences of `x` in `M` by the value `v`, and removes `x` from the manifests in `M`: `(▶α[ȳ] N)[x := v] = ▶α[ȳ ∖ x] (N[x := v])`, and likewise for `init` and `meas`. It avoids capture of term variables *and of classifiers*: `v` may contain free variables (symbolic variables) and free classifiers, and when the substitution passes under a binder (`λ`, `let`, `let rec`, a crossing's `x`; `Λα`, `init γ.`, `meas δ.`) whose name is free in `v`, the binder is renamed.

`M[α := β]` renames the free occurrences of the classifier `α` to `β`, avoiding capture by a binder of `β` in `M`.

### 5.2 Judgements and outcomes

```
F ⊢ M ⇓ o          evaluation at frontier F
F ⊢_k M ⇑ o        building at depth k ≥ 1 from frontier F
F ⊢ u ⇊ o          dispatch of the value u at frontier F
```

An *outcome* `o` is a value (for `⇓`), code (for `⇑`), a ground value (for `⇊`), a **run-time error**, or **stuck**. A diverging evaluation has no derivation.

In the rules below every premise is written with a value outcome of the shape that the rule requires. Section 5.6 completes them with the rules for the other two outcomes.

### 5.3 Evaluation

```
(E-Val)†    F ⊢ n ⇓ n    F ⊢ true ⇓ true    F ⊢ false ⇓ false    F ⊢ λp:τ.M ⇓ λp:τ.M    F ⊢ r ⇓ r

(E-App)†    F ⊢ M ⇓ λp:τ.M0    F ⊢ N ⇓ v    match(p, v) = θ    F ⊢ M0θ ⇓ v'
            ⟹  F ⊢ M N ⇓ v'

(E-Let)†, (E-LetPair)†
            F ⊢ M ⇓ v    match(p, v) = θ    F ⊢ Nθ ⇓ v'
            ⟹  F ⊢ let p = M in N ⇓ v'

(E-LetRec)† V = λx:σ.(let rec f:τ = λx:σ.M in M)    F ⊢ N[f := V] ⇓ v
            ⟹  F ⊢ let rec f:τ = λx:σ.M in N ⇓ v

(E-If)†     F ⊢ M ⇓ true    F ⊢ N1 ⇓ v   ⟹  F ⊢ if M then N1 else N2 ⇓ v
            F ⊢ M ⇓ false   F ⊢ N2 ⇓ v   ⟹  F ⊢ if M then N1 else N2 ⇓ v

(E-Op)†     F ⊢ M ⇓ v1    F ⊢ N ⇓ v2    v = v1 op v2
            ⟹  F ⊢ M op N ⇓ v                       (division or remainder by 0: run-time error)

(E-UnOp)†   F ⊢ M ⇓ v1    v = uop v1
            ⟹  F ⊢ uop M ⇓ v

(E-Tuple)†  F ⊢ Mi ⇓ vi (i = 1, …, n, in this order)
            ⟹  F ⊢ (M1, …, Mn) ⇓ (v1, …, vn)

(E-Array)†  F ⊢ Mi ⇓ vi (i = 1, …, m, in this order)
            ⟹  F ⊢ [M1; …; Mm] ⇓ [v1; …; vm]

(E-Proj)†   F ⊢ M ⇓ (v1, …, vn)    0 ≤ i < n
            ⟹  F ⊢ M.i ⇓ v(i+1)

(E-ArrOp)†  F ⊢ Mj ⇓ vj (1 ≤ j ≤ k, in this order)    v = κ(v1, …, vk)
            ⟹  F ⊢ κ M1 … Mk ⇓ v                    (κ an array operation; index or size out of range: run-time error)

(E-Gen)     F ⊢ M ⇓ v
            ⟹  F ⊢ Λα:W.M ⇓ Λα:W.v

(E-Quote)   F ⊢_1 M ⇑ c
            ⟹  F ⊢ ▶α[ȳ] M ⇓ ▶α[ȳ] c

(E-InsE)    F ⊢ M ⇓ Λα:W.▶α c    F ⊢ c ⇓ v
            ⟹  F ⊢ M @[] ⇓ v

(E-InsR)    F ⊢ M ⇓ Λα:W.v
            ⟹  F ⊢ M @[β] ⇓ v[α := β]

(E-Init)    F ⊢ M1 ⇓ g    F ⊢_1 M2 ⇑ c
            ⟹  F ⊢ init γ. x = M1 [ȳ] in M2 ⇓ init γ. x = g [ȳ] in c

(E-Meas)    F ⊢ M1 ⇓ r    F ⊢_1 M2 ⇑ c
            ⟹  F ⊢ meas δ. x = M1 [ȳ] in M2 ⇓ meas δ. x = r [ȳ] in c

(E-Gate)    F ⊢ Mj ⇓ ℓj (1 ≤ j < m)    F ⊢ Mm ⇓ reg^F(n, g, Ū)    ok_κ(n; ℓ1 … ℓ(m-1))
            ⟹  F ⊢ κ M1 … Mm ⇓ reg^F(n, g, Ū·κ(ℓ1 … ℓ(m-1)))       (κ a gate; ok_κ fails: run-time error)

(E-Disp)    F ⊢ M ⇓ u    F ⊢ u ⇊ g
            ⟹  F ⊢ dispatch M ⇓ g
```

- There is no evaluation rule for a variable and none for an unquotation.
- `ok_κ(n; ℓ1 … ℓj)` holds iff every `ℓi` satisfies `0 ≤ ℓi < n` and the `ℓi` are pairwise distinct.
- The array operations compute as described in Appendix B of the paper: `array_new n v` is `n` copies of `v`; `array_length a`; `array_get i a` and `array_set i v a`; `array_merge a b` concatenates; `array_split k a` yields the pair of the first `k` elements and the rest. Arrays are immutable: `array_set` yields a new array. † The run-time errors are: `n < 0` in `array_new`; `i` not an index of `a` in `array_get` and `array_set`; `k` not between `0` and the length of `a`, inclusive, in `array_split` (our choice: the paper says "index or size out of range" without listing the conditions).
- † (E-Op) evaluates both operands, also for `||` and `&&` (our choice: the paper does not say whether the boolean operators short-circuit). The proofs below go through unchanged for a short-circuiting variant, which has a subset of the premises. Division and remainder: see Section 2.1.
- † *Matching.* `match(p, v)` is a simultaneous substitution of values for the variables of `p`, or is undefined:

  ```
  match(x, v)                         =  [x := v]
  match(_, v)                         =  the empty substitution
  match((), ())                       =  the empty substitution
  match((p1, …, pn), (v1, …, vn))     =  match(p1, v1) ∪ … ∪ match(pn, vn)      (n ≥ 2)
  ```

  and undefined in all other cases; then the outcome of the rule is stuck. `Mθ` applies `θ` simultaneously, with the conventions of Section 5.1 (capture is avoided, and the variables of `p` are removed from the manifests in `M`). For a variable pattern, (E-App) and (E-Let) are the usual rules with `M0[x := v]` and `N[x := v]`. The paper describes these rules only as "the usual ones"; the formulation by `match` is ours.
- In (E-InsE), and in (D-Quote) below, the rule does not check that the two occurrences of `α` in `Λα:W.▶α c` are the same name; in typed terms they are (Lemma 6.3 (a)).

### 5.4 Building

```
(B-Var)†    F ⊢_k x ⇑ x
(B-Lit)†    F ⊢_k n ⇑ n    F ⊢_k true ⇑ true    F ⊢_k false ⇑ false

(B-Abs)†    F ⊢_k M ⇑ c
            ⟹  F ⊢_k λp:τ.M ⇑ λp:τ.c

(B-Cong)†   for application, let, let rec, if, operators, tuple, projection, array literal, constant
            application, Λα, @[], @[β] and dispatch: build the immediate subterms, left to right,
            at the same depth k, and reassemble them with the same term former
            (binders, type annotations and classifier names are kept)

(B-Quote)   F ⊢_(k+1) M ⇑ c
            ⟹  F ⊢_k ▶β[ȳ] M ⇑ ▶β[ȳ] c

(B-Cross)   F ⊢_k M1 ⇑ c1    F ⊢_(k+1) M2 ⇑ c2
            ⟹  F ⊢_k init γ. x = M1 [ȳ] in M2 ⇑ init γ. x = c1 [ȳ] in c2       (same for meas)

(B-Esc1)    F ⊢ M ⇓ ▶α[ȳ] c
            ⟹  F ⊢_1 ◀α M ⇑ c

(B-EscS)    F ⊢_(k-1) M ⇑ c    k ≥ 2
            ⟹  F ⊢_k ◀α M ⇑ ◀α c
```

There is no building rule for a register. Building goes under binders and leaves variables as they are. (B-Esc1) is the only building rule with an evaluation premise.

### 5.5 Dispatch

```
(D-Ground)  F ⊢ g ⇊ g

(D-Quote)   F ⊢ c ⇓ u    F ⊢ u ⇊ g
            ⟹  F ⊢ Λα:W.▶α c ⇊ g

(D-Init)    γ̂ new    r0 = reg^(Fγ̂)(|g0|, g0, ε)
            Fγ̂ ⊢ c[γ := γ̂][x := r0] ⇓ u    Fγ̂ ⊢ u ⇊ g
            ⟹  F ⊢ init γ. x = g0 in c ⇊ g

(D-Meas)    job(n, g0, Ū) ↦ b    δ̂ new
            Fδ̂ ⊢ c[δ := δ̂][x := b] ⇓ u    Fδ̂ ⊢ u ⇊ g
            ⟹  F ⊢ meas δ. x = reg^F(n, g0, Ū) in c ⇊ g
```

- A name is *new* if it occurs neither in `F` nor in the value being dispatched (the paper's definition). The name added by (D-Init) has world `Q`, the one added by (D-Meas) world `C`.
- `|g0|` is the length of `g0`, which (D-Init) requires to be an array of booleans; to a value `init γ. x = g0 in c` in which `g0` is anything else no dispatch rule applies.
- † A register of width 0 is allowed: `init` of the empty array creates `reg^(Fγ̂)(0, [], ε)`, every gate applied to it is a run-time error by `ok_κ`, and (D-Meas) submits `job(0, [], ε)` and receives the empty array (our choice; the paper does not treat this case).
- `job(n, g0, Ū) ↦ b` submits the circuit (width, initial bits, list of gates) to the device, which returns an array `b` of `n` booleans. In the proofs `b` is an arbitrary array of `n` booleans; nothing else is assumed about the device. This is the only interaction with the device and the only source of non-determinism.

### 5.6 Run-time errors, stuck, propagation

For a judgement, the rule that applies is determined by the outermost term former of the term (for an unquotation in building also by `k = 1` or `k ≥ 2`; for a constant application by whether `κ` is a gate or an array operation; for dispatch by the shape of the value). The premises of a rule are processed from left to right. The outcome of the conclusion is determined as follows.

1. **Propagation.** If a premise yields a run-time error or stuck, the conclusion yields the same outcome, and the later premises are not evaluated.
2. **Run-time error.** If the earlier premises have yielded values of the required shapes and a side condition marked "run-time error" fails (division or remainder by zero in (E-Op); index or size out of range in (E-ArrOp); `ok_κ` in (E-Gate)), the conclusion yields a run-time error.
3. **Stuck.** The conclusion yields stuck in the following cases, and only in these:
   - (s1) evaluation meets a variable;
   - (s2) evaluation meets an unquotation;
   - (s3) a premise has yielded a value that is not of the shape the rule requires: not a `λ` in (E-App); not `Λα:W.▶α c` with an empty manifest in (E-InsE); not `Λα:W.v` in (E-InsR); not a tuple, or a tuple too short, in (E-Proj); a value that does not match the pattern; not a boolean in (E-If); operands not literals of the kinds required by the operator in (E-Op), (E-UnOp); arguments of the wrong shape in (E-ArrOp); a right-hand side that is not an array of booleans in (E-Init); an index argument that is not an integer literal in (E-Gate); not a quotation `▶α[ȳ] c` in (B-Esc1);
   - (s4) the register premise of (E-Gate) or (E-Meas) yields a value that is not a register, or, in (E-Gate), a register whose recorded frontier is not the current frontier;
   - (s5) no dispatch rule applies to the value (this includes a suspended measurement whose register has a recorded frontier other than the current one, a suspended initialisation whose right-hand side is not an array of booleans, and a quotation or crossing whose manifest is not empty);
   - (s6) building meets a register.
4. Otherwise the conclusion is as written in the rule.

A *derivation* is a tree built from these rule instances. "A derivation contains an application of rule (X)" includes the instances that end in an error or in stuck.

### 5.7 Names under binders

A rule that goes under a binder (the building rules for `λ`, `let`, `let rec`, patterns, and the continuation of a crossing in (E-Init), (E-Meas), (B-Cross)) chooses the bound name apart from the names in use. Precisely†: each judgement carries a set `Ξ` of the names of the binders under which building currently stands, with the invariant that the free variables of the term are in `Ξ`; a binder rule requires its bound names not to be in `Ξ` (which can always be achieved by α-renaming) and adds them to `Ξ` in the premise; all other rules pass `Ξ` on; at top level `Ξ = ∅`. No rule reads `Ξ` for any other purpose. We omit `Ξ` from the notation, as the paper does. Classifier binders met by building are likewise taken distinct from the classifiers in use; this matters only for the typing contexts used in the proofs.

The outcome of a judgement does not depend on the chosen representatives (Lemma 6.12).

---

## 6. Lemmas

Throughout, "by inversion" refers to the fact that the last rule of a typing derivation is determined by the term former (Section 4.3).

### Structural properties

**Lemma 6.1.**  
(a) (Weakening) If `Γ; Δ ⊢_A M : τ`, the judgement remains derivable after adding to `Γ` term variables and classifier bindings of the forms `:` and `:×` (keeping `Γ ok`, with names not in use) and after adding entries to `Δ`. Bindings of the form `:!` are not added.  
(b) (Strengthening of `Δ`) If `x` does not occur free in `M` (manifests included), the entries `x@E` may be removed from `Δ`.  
(c) (Exchange) Bindings of `Γ` may be permuted as long as `Γ` stays well formed.  
(d) (Free variables) If `Γ; Δ ⊢_A M : τ` then every free variable of `M`, and every variable in a manifest of `M` that is not bound in `M`, is bound in `Γ`.

*Proof.* Induction on the derivation. The rules refer to `Γ` only through the membership of particular variables ((Var), (VarP), the `yj` of a manifest), the membership of particular classifiers ((▶), (◀), (InsR), Definitions 1 and 2), the freshness of a bound classifier ((Gen), (Init), (Meas); kept by α-renaming), and, in (Reg), the frontier, which is unchanged because no binding of the form `:!` is added or removed. Types do not contain term variables. The rules refer to `Δ` only through membership in (VarP) and through `Δ|_A` in (◀); if `Δ ⊆ Δ'` then `Δ|_A ⊆ Δ'|_A`. For (b), a derivation in which `x` does not occur uses no entry for `x`. ∎ *(The induction is not written out rule by rule.)*

### Well-formedness

**Lemma 6.2.**  
(a) (Regularity; Lemma 1 of the paper) If `Γ; Δ ⊢_A M : τ` then `Γ ⊢_A τ ok`, and every judgement of the derivation is at a well-formed stage in a well-formed context.  
(b) If a well-formed stage contains `α`, it has the form `bs(α)·α·S`, and `α` occurs in it once.  
(c) For a closed type `τ`, whether `Γ ⊢_A τ ok` depends only on `mode(A)`. For a closed type of the form `∀α:Q.▷α σ` it does not depend on `mode(A)` either. More generally (c′): if `FTV(τ) ⊆ ᾱ`, the `ᾱ` are quote classifiers bound at `A` in `Γ` and at `A'` in `Γ'` with the same worlds, and `mode(A) = mode(A')`, then `Γ ⊢_A τ ok` iff `Γ' ⊢_(A') τ ok`.  
(d) If `Γ ⊢_A ∀α:W.▷α τ ok` then `α ∉ FTV(τ)`. If moreover `mode(A) = W` then `Γ ⊢_A τ ok`.  
(e) If `Γ ⊢_A ∀×γ:W.▷γ τ ok` then `τ` contains no `▷γ`; hence the well-formedness of `τ` at `Aγ` depends neither on the name `γ` nor on whether `γ` is bound in the form `:×` or `:!`.  
(f) Every layered type is closed.

*Proof.* (b) By Definition 1 a classifier can be pushed only onto the stage that binds it, and `bs(α)` consists of classifiers bound before `α`.

(a) Induction on the derivation, as in the paper. In (VarP), `pers(τ, mode(A'))` and (c) give well-formedness at `A'`. In (InsE) use (d). In (InsR), `α` and `β` are bound at the same stage with the same world. (Var) follows from `Γ ok`, which the premises preserve: (Abs) and (LetRec) check the type they bind, (Init) and (Meas) bind `qubits` at a quantum stage and `array bool` at a classical one, (Let) and (LetPair) bind a type that is well formed by the induction hypothesis. In (Reg), `qubits` is well formed at `F` because `mode(F) = Q`. In (Dispatch), `⌊L⌋` is a ground type and the stage is classical. The other cases follow from the induction hypothesis and Definition 2.

(c), (c′) Induction on `τ`. A position inside `τ` under the binders `S` of `τ` is examined at `A·S`, respectively `A'·S`; its mode is that of the last classifier of `S` if `S ≠ ε`, and `mode(A)`, respectively `mode(A')`, otherwise. A `▷β` at such a position requires `β` to be bound at exactly that stage, so `β` is bound in `τ` or (if `S = ε`) is one of the `ᾱ`. For a closed `∀α:Q.▷α σ`, the type `σ` is examined at a stage ending in `α`, whose mode is `Q` whatever `A` is.

(d) `τ` is well formed at `Aα`, so every position of `τ` is examined at a stage `Aα·S`. A `▷α` there would require `α` to be bound at `Aα·S`, but `α` is bound at `A`. For the second part move every position from `Aα·S` to `A·S`: a `▷δ` in `τ` has `δ` bound in `τ` (no classifier of `Γ` is bound at a stage containing `α`), and its binding stage moves along; modes are unchanged for `S ≠ ε`, and for `S = ε` we have `mode(Aα) = W = mode(A)`.

(e) By Definition 2, `▷γ` requires a binding of the quote form. (f) By the grammar of `L`. ∎ *(Parts (c′) and (d) are argued at the level of detail shown; not checked in more detail.)*

### Canonical forms; what cannot occur at a frontier

**Lemma 6.3.** Let `Γ` be `F`-admissible.  
(a) (Canonical forms) If `v` is a value and `Γ; Δ ⊢_F v : τ`, then according to the form of `τ`: `int`: an integer literal; `bool`: `true` or `false`; a product: a tuple of values of the component types; `array τ'`: an array of values of type `τ'`; `σ → τ'`: `λp:σ.M`; `∀α:W.τ'`: `Λα:W.v'`; `▷α τ'`: `▶α c` with `code_1(c)`; `∀×γ:Q.▷γ τ'`: `init γ. x = g in c` with `g` an array of booleans; `∀×δ:C.▷δ τ'`: `meas δ. x = reg^F(n, g, Ū) in c`; `qubits`: `reg^F(n, g, Ū)`. A value of a ground type is a ground value. In particular a value of type `∀α:W.▷α τ'` is `Λα:W.▶α c` with the same `α`.  
(b) (Empty manifests) If `Γ; Δ ⊢_F ▶α[ȳ] M : τ` then `ȳ` is empty; likewise for `init` and `meas` typed at `F`.  
(c) There is no variable `x` and no unquotation `◀α M` with a typing `Γ; Δ ⊢_F x : τ`, respectively `Γ; Δ ⊢_F ◀α M : τ`.  
(d) (Registers) If `Γ; Δ ⊢_A M : τ` with `F ⊑ A`, then every register in `M` has recorded frontier `F` and stands at a position whose stage is exactly `F`; the names of `F` are not bound in `M`.

*Proof.* (a) For each syntactic form of value exactly one typing rule applies and the form of the type in its conclusion is fixed; conversely each form of type is the conclusion type of exactly one form of value. The right-hand side of a suspended initialisation has type `array bool`, hence is an array of booleans. By (Reg), a register typed at `F` has recorded frontier `F`; this covers `qubits` and the register of a suspended measurement. `code_1(c)` is part of the grammar of values.  
(b) (▶) requires `yj : σj @ Aj ∈ Γ` with `Aj ⊑ F`; by admissibility no variable of `Γ` is bound at a prefix of `F`. Same for (Init), (Meas).  
(c) (Var) requires `x : τ @ F ∈ Γ` and (VarP) requires `x : τ @ B ∈ Γ` with `B` a proper prefix of `F`; both contradict admissibility. The conclusion of (◀) is at a stage `Aα` with `α` bound in the quote form; but `F` is empty or ends in a frontier name, and a name is bound once.  
(d) The only rule for registers is (Reg), which requires the recorded frontier and the stage of the judgement to equal the frontier of the context at that position. The context at a position inside `M` is `Γ` extended by term variables and bindings of the forms `:` and `:×`, so its frontier is still `F`. Bound names of `M` differ from the names of `Γ` by the freshness conditions. ∎

Consequently building never meets a register in a typed term: building works at stages `F·S` with `S ≠ ε`.

### Where the rules depend on stages; replacing a prefix

**Table 1.** The premises of the typing rules and definitions that depend on a stage:

| Rule or definition | Stage-dependent premise | Kind |
|--------------------|-------------------------|------|
| (Abs) | `mode(A) = Q ⇒ τ` base type | mode |
| (Array), (If), (LetRec), (Op), (UnOp), (Const), (Init), (Meas), (Dispatch), (InsE) | `mode(A) = …` | mode |
| Definition 2: `qubits`, `array`, `∀×` | `mode(A)` | mode |
| (▶), (◀), (InsR), Definition 2 for `▷β` | `β : W @ A ∈ Γ` (the current stage equals `bs(β)`) | equality of stages |
| manifests in (▶), (Init), (Meas) | `Aj ⊑ A` | prefix |
| (Var) | binding stage equals current stage | equality |
| (VarP) | `A ⊑ A'`, `A ≠ A'`, `E ⊑ A'`, `pers(τ, mode(A'))` | prefix, mode |
| (◀) | `Δ\|_A` | prefix |
| (Reg) | stage equals the recorded frontier and the frontier of the context | equality |
| (Gen), (Init), (Meas) | freshness of the bound classifier | names |
| Definition 1 | each classifier of the stage is bound at the prefix before it | equality |

`disp_C(L)` and `pers` do not depend on a stage other than through the modes listed. We obtained this table by reading every rule of Section 4; Lemmas 6.4, 6.7, 6.10 and 6.11 depend on its completeness.

**Lemma 6.4 (Replacing a prefix).** Let `D` be a derivation of `Γ; Δ ⊢_(B·S0) M : τ` with `S0 ≠ ε`, and let `γ̄` be a set of classifiers bound at stage `B`, such that (i) every judgement of `D` is at a stage `B·S` with `S ≠ ε`; (ii) the term variables, classifiers and entries of `Δ` to which `D` refers are bound or introduced within `D` or (for classifiers) belong to `γ̄` (the classifiers of `B` itself are referred to only through Definition 1), and (Reg) does not occur in `D`; (iii) `B'` is a well-formed stage that contains none of `γ̄`, and `γ̄` can be bound at `B'` keeping the context well formed. Then replacing the binding stage of `γ̄` by `B'` and every stage `B·S` in `D` (in judgements, in bindings made within `D`, in entries of `Δ` introduced within `D`) by `B'·S` yields a derivation of `Γ'; Δ ⊢_(B'·S0) M : τ`, where `Γ'` is `Γ` with `γ̄` bound at `B'`.

*Proof.* Row by row of Table 1. Equalities and prefix relations are between two stages of the form `B·S` by (ii), and are preserved by the uniform replacement. Modes are those of the last classifier, since `S ≠ ε`. For `Δ|_A` in (◀): the `Δ` of a judgement may contain entries that come from outside `D`, so `Δ|_(B·S)` and `Δ|_(B'·S)` need not agree on them; but by (ii) `D` does not use them, and by Lemma 6.1 (a), (b) unused entries may be added and removed. The entries introduced within `D` move along, and `E ⊑ B·S` iff the moved `E'` satisfies `E' ⊑ B'·S`. ∎ *(Argued row by row of Table 1, not rule by rule.)*

### The position lemma

**Lemma 6.5 (Position).** Let `Γ` be `F`-admissible, `α` a classifier that does not occur in `Γ`, and let the binding of `α` be `α : W @ F` or `α :× W @ F`. Let `Γ0` be empty or a single binding `x : σ @ Fα`. Let `D` be a derivation of

```
Γ, (binding of α), Γ0; Δ ⊢_(Fα) c : τ        with code_1(c).
```

Then  
(1) every judgement of `D` is at a stage of the form `F·α·S`;  
(2) `D` refers to no term variable of `Γ`; hence `FV(c) ⊆ dom(Γ0)`, and the variables named in the manifests of `c` are bound in `c` or in `Γ0`;  
(3) `D` refers to no classifier of `Γ` in (▶), (◀), (InsR) or Definition 2 (it does refer to the names of `F`, through Definition 1);  
(4) (Reg) does not occur in `D`, and `c` contains no register;  
(5) every entry of `Δ` used by a (VarP) in `D` was introduced by a manifest within `D`;  
(6) `D` is also a derivation of `Γ↾F, (binding of α), Γ0; Δ ⊢_(Fα) c : τ`, where `Γ↾F` consists of the frontier-name bindings of `Γ` only.

*Proof.* (1) Only (▶), (Init), (Meas) (which push a classifier) and (◀) (which pops one) change the stage. By `code_1(c)` every `◀β N` in `c` lies under at least one quotation or crossing continuation of `c` that it does not leave, so it pops a classifier pushed within `c`. By induction on the depth of a position, its stage is `Fα·S`.

(2) A term variable `y : σ' @ B` of `Γ` has `B = F·T` with `T ≠ ε` by admissibility, and the first classifier of `T` is bound in `Γ`, hence differs from `α`. `y` can be used only at stage `B` (Var) or at an extension of `B` (VarP), which by (1) would have to be of the form `F·α·S`: the classifier after `F` does not match. A manifest entry `yj` requires `Aj ⊑` (a stage `F·α·S'`) with `Aj` the binding stage of `yj`; for a variable of `Γ` this fails for the same reason.

(3) Let `δ` be a classifier of `Γ`. (▶), (InsR) and `▷δ` in Definition 2 require the current stage to equal `bs(δ)`. `bs(δ)` consists of classifiers bound before `δ` (Lemma 6.2 (b)), hence does not contain `α`; the current stage `F·α·S` does. The conclusion of (◀) for `δ` is at `bs(δ)·δ`; if this equals `F·α·S` then either `S ≠ ε` and `bs(δ)` contains `α`, or `S = ε` and `δ = α`; both are impossible.

(4) (Reg) requires the stage to equal the frontier of the context at that position. That context is `Γ`, the binding of `α`, `Γ0`, and bindings of the forms `:`, `:×` and term variables made within `c`; since the binding of `α` is not of the form `:!`, its frontier is `F`. By (1) the stage is `F·α·S ≠ F`.

(5) (VarP) requires the variable itself to be in the context. By (2) it is bound in `c` or in `Γ0`; bound names are distinct from the names occurring in the outer `Δ`. So the entry was introduced by a manifest within `D`.

(6) By (2) and (3) no rule instance of `D` looks up a term variable or a `:`/`:×` classifier of `Γ`. Stages `F·α·S` are well formed in the smaller context (the names of `F` are kept, `α` and the classifiers of `S` are bound as before). The types bound within `D` are well formed in the smaller context by (3). Freshness conditions become weaker. Entries of `Δ` for variables no longer in the context are harmless: (VarP) needs the variable in `Γ`. ∎

Item (6) is what the (D-Init) and (D-Meas) cases of Theorem 7.1 need in order to work with a name that is new only in the paper's sense, that is, with respect to `F` and the dispatched value: it removes from the context every other name with which the new one could clash. *(Item (6) has received less scrutiny than items (1)-(5); see Section 11.)*

**Corollary 6.6 (Closedness).** Let `Γ` be `F`-admissible and `ᾱ` classifiers that do not occur in `Γ`.  
(a) If `v` is a value, `Γ, ᾱ : W̄ @ F; Δ ⊢_F v : τ`, `τ` is a data-or-code type and `FTV(τ) ⊆ ᾱ`, then `v` has no free term variable, no free classifier other than `ᾱ`, and contains no register.  
(b) If `Γ; Δ ⊢_F v : τ` and `v` is `Λα:W.▶α c`, `init γ. x = g in c` or `meas δ. x = r in c`, then (1)-(6) of Lemma 6.5 hold for the derivation of `c` obtained by inversion (`Γ0` empty in the first case, the binding of `x` in the other two). In particular `c` contains no symbolic variable of `Γ` and no register.

*Proof.* (b) Inversion of (Gen) and (▶), of (Init), of (Meas) gives exactly the hypothesis of Lemma 6.5; the manifests are empty by Lemma 6.3 (b).  
(a) Induction on `v`, using Lemma 6.3 (a): `v` is a literal, a tuple, an array, `Λα':W'.v'` (induction hypothesis with `ᾱ, α'`), or `▶β c`. In the last case `τ = ▷β τ'` and `β ∈ FTV(τ) ⊆ ᾱ`. All of `ᾱ` are bound at `F` and do not depend on one another, so by exchange `β` may be taken last, and Lemma 6.5 applies with `Γ, (ᾱ ∖ β)` for `Γ`. Function types, `qubits` and crossing types are not data-or-code types, so `λ`, registers and suspended crossings do not occur. ∎

Part (b) is the reason why (InsE) and (Dispatch) can open code under binders: the value they open carries its own binder (`Λα`, `init γ`, `meas δ`) at its head, and the code under it cannot refer to symbolic variables. A bare code value `▶α c` may contain symbolic variables; no rule opens it.

### Removing the head quotation

**Lemma 6.7 (Head removal).** Let `Γ` be `F`-admissible, `α` occur in neither `Γ` nor `Δ`, `Γ, α : W @ F; Δ ⊢_(Fα) c : τ`, `code_1(c)` and `mode(F) = W`. Then `Γ; Δ ⊢_F c : τ`.

*Proof.* By Lemma 6.5 every stage of the derivation is `F·α·S`, and everything the derivation refers to is bound or introduced within `c` (or is a name of `F`). Replace every stage `F·α·S` by `F·S`: in the judgements, in the binding stages of the classifiers and variables bound within `c`, and in the entries of `Δ` introduced by the manifests of `c`. We check the rows of Table 1, including the positions with `S = ε`.
- Mode: unchanged for `S ≠ ε`; for `S = ε`, `mode(Fα) = W = mode(F)`. This covers the mode premises, the base-type premise of (Abs) and Definition 2.
- Equality of stages ((▶), (◀), (InsR), Definition 2, (Var), Definition 1): both stages compared are of the form `F·α·S` and move together.
- Prefix (manifests; `A ⊑ A'`, `A ≠ A'`, `E ⊑ A'` in (VarP)): likewise.
- `pers(τ', mode(A'))` in (VarP): `A' = F·α·S·T` with `T ≠ ε`, so the mode is that of the last classifier of `T`.
- `Δ|_A` in (◀): entries introduced within `c` move along. An entry `y@E` from outside does not contain `α`; before the replacement it survives the restriction to `F·α·S` iff `E ⊑ F`, afterwards iff `E ⊑ F·S`. So the restricted set can only grow, and the derivation is restored by weakening.
- (Reg): does not occur.
- Freshness: unchanged.
The type `τ` is unchanged, and it is well formed at `F`: by Lemma 6.2 (a) it is well formed at `Fα`; a classifier `β` free in `τ` would have to be bound in the context at a stage extending `Fα`, and no classifier of `Γ, α : W @ F` is bound at a stage that contains `α` (in particular `α ∉ FTV(τ)`); so `τ` is closed, and by Lemma 6.2 (c) its well-formedness depends only on the mode, where `mode(Fα) = W = mode(F)`. `α` is no longer used and is removed from the context. ∎

After the move, the binders of `c` that stood at stage `Fα` are binders of stage `F`; they are not in `Γ`, so the admissibility of `Γ` is not affected.

### Relocation

Define, for a mode `m`:

```
reloc(int, m), reloc(bool, m), reloc(▷α τ, m)
reloc(array τ, m)        iff  m = C and reloc(τ, C)
reloc(τ1 × … × τn, m)    iff  reloc(τi, m) for all i
reloc(∀α:W. τ, m)        iff  reloc(τ, m)
```

If `pers(τ, m)` then `τ` is a closed data-or-code type with `reloc(τ, m)` (for `m = Q`, `τ` is `int`, `bool` or `∀α:Q.▷α σ`, none of which contains an array outside a code type).

**Lemma 6.8 (Relocation).** Let `Γ` be `F`-admissible, `ᾱ` not occur in `Γ`, `v` a value with `Γ, ᾱ : W̄ @ F; Δ ⊢_F v : τ`, `τ` a data-or-code type with `FTV(τ) ⊆ ᾱ`. Let `A'` be a well-formed stage of `Γ` with `reloc(τ, mode(A'))`. Then `Γ, ᾱ : W̄ @ A'; Δ ⊢_(A') v : τ`.

*Proof.* Induction on `v` (Lemma 6.3 (a)).
- Literal: (Int), (True), (False) hold at every stage.
- Tuple: componentwise.
- Array: `mode(A') = C` by `reloc`, and `mode(F) = C` because `v` is typed by (Array); the premise `Γ ⊢ τ' ok` for the element type carries over by Lemma 6.2 (c′). Elements by the induction hypothesis.
- `Λα':W'.v'`: by inversion `Γ, ᾱ, α' : W' @ F; Δ ⊢_F v' : τ'`; the induction hypothesis gives the judgement with `ᾱ, α'` bound at `A'`; apply (Gen).
- `▶β c` with `β ∈ ᾱ`: by inversion `…; Δ ⊢_(Fβ) c : τ'`. By Corollary 6.6 (via Lemma 6.5 with `β` taken last) hypotheses (i), (ii) of Lemma 6.4 hold with `B = F`, `γ̄ = {β}`. Lemma 6.4 with `B' = A'` gives `…; Δ ⊢_(A'β) c : τ'`; the other classifiers of `ᾱ` are not referred to by this derivation (Lemma 6.5 (3)), so their binding stage may be changed to `A'` as well. (▶), which has no mode premise, concludes. ∎

### Substitution

**Lemma 6.9 (Substitution).** Let `Γ1` be `F`-admissible, `Γ1, x:σ@F, Γ2` well formed, `Γ2` without bindings of the form `:!`, and let the stages of the term variables of `Γ2` and the stage `A` be extensions of `F` (possibly `F` itself). If

```
Γ1, x:σ@F, Γ2; Δ ⊢_A M : τ      and      v is a value with Γ1; Δ0 ⊢_F v : σ,
```

where `Δ0 ⊆ Δ|_F` and `Δ0` has no entry for `x`, then `Γ1, Γ2; Δ ∖ x ⊢_A M[x := v] : τ`.

`v` may contain symbolic variables (those of `Γ1`).

*Proof.* Induction on the derivation for `M`. The bound names of `M` are taken apart from the free names of `v`. Every judgement of the derivation is at an extension of `F`: only (◀) shortens a stage, it pops a quote classifier, and `F` is empty or ends in a frontier name.
- (Var), `M = x`: then `A = F`, `τ = σ`, `M[x := v] = v`. Weaken `Γ1; Δ0 ⊢_F v : σ` to `Γ1, Γ2; Δ ∖ x` (Lemma 6.1 (a); `Δ0 ⊆ Δ ∖ x`).
- (Var), (VarP), `M = y ≠ x`: unchanged; the binding of `y` and the entries for `y` remain.
- (VarP), `M = x`: then `A = F·T` with `T ≠ ε` and `pers(σ, mode(A))`, so `σ` is a closed data-or-code type with `reloc(σ, mode(A))`. `T` may contain classifiers bound in `Γ2`. Let `Γ2c` be the classifier bindings of `Γ2`. `Γ1, Γ2c` is `F`-admissible and `A` is well formed in it. Weaken to `Γ1, Γ2c; Δ0 ⊢_F v : σ`, apply Lemma 6.8 (with `ᾱ` empty) to get `Γ1, Γ2c; Δ0 ⊢_A v : σ`, and weaken by the term variables of `Γ2` and to `Δ ∖ x`.
- (Abs), (Let), (LetPair), (LetRec): the premises have the same form with `Γ2` extended by bindings at stage `A`; induction hypothesis. The type well-formedness premises do not depend on term variables.
- (▶), `M = ▶α[ȳ] N`: the premise is `…; Δ, ȳ@Aα ⊢_(Aα) N : τ'`. Apply the induction hypothesis with `Δ, ȳ@Aα` (note `Δ0 ⊆ (Δ, ȳ@Aα)|_F`) to get `…; (Δ ∖ x), (ȳ ∖ x)@Aα ⊢ N[x := v] : τ'`. The substitution removes `x` from the manifest, so the conclusion is for `▶α[ȳ ∖ x] (N[x := v])`; the conditions on the remaining `yj` are unchanged.
- (Init), (Meas): right-hand side by the induction hypothesis; continuation as for (▶), the binding of the crossing's variable and classifier going into `Γ2`.
- (Gen): `α` is taken fresh; induction hypothesis.
- (◀): the premise is `…; Δ|_(A') ⊢_(A') N : ▷α τ` with `A'` an extension of `F`. Since `Δ0 ⊆ Δ|_F = (Δ|_(A'))|_F`, the induction hypothesis applies and gives `…; (Δ|_(A')) ∖ x ⊢ N[x := v]`; and `(Δ ∖ x)|_(A') = (Δ|_(A')) ∖ x`.
- (App), (If), (Op), (UnOp), (Tuple), (Proj), (Array), (Const), (InsE), (InsR), (Dispatch): induction hypothesis on the subterms; premises on stages and classifiers are unchanged.
- (Int), (True), (False), (Reg): no variable. ∎

In the (VarP) case the value is placed, as a term, at a position of a later stage. When that position is later evaluated or built, the value is treated as an ordinary term; the theorems cover this.

### Renaming and opening

**Lemma 6.10 (Renaming).** If `Γ, α : W @ A, Γ'; Δ ⊢_S M : τ`, `β : W @ A ∈ Γ`, and `α` does not occur in `Γ`, then `Γ, Γ'[α := β]; Δ[α := β] ⊢_(S[α := β]) M[α := β] : τ[α := β]`.

*Proof.* Induction on the derivation. `α` and `β` are bound at the same stage with the same world. A stage containing `α` is `A·α·S'` (Lemma 6.2 (b)) with the classifiers of `S'` bound at or after `A·α`, so none of them is `β` and the renamed stage `A·β·S'` repeats no classifier. Positive premises of Table 1 (equalities, prefix relations, modes, `A ≠ A'` for stages of different length) are preserved. The renaming can create *new* prefix relations (between `A·α` and a stage `A·β·S''`); these only enlarge `Δ|_A` in (◀), which is absorbed by weakening, and no rule has a premise that requires a prefix relation to fail. ∎ *(The remark on new prefix relations has received less scrutiny than the rest of the proof.)*

In the use below `Γ'` is empty and `α` does not occur in `Δ` (freshness in (Gen)).

**Lemma 6.11 (Opening).** If `Γ, γ :× W @ F, Γ'; Δ ⊢_S M : τ` by a derivation in which (Reg) does not occur, the frontier of `Γ` is `F`, `Γ'` has no binding of the form `:!`, and `γ̂` is a name not occurring in the judgement, then `Γ, γ̂ :! W @ F, Γ'[γ := γ̂]; Δ[γ := γ̂] ⊢_(S[γ := γ̂]) M[γ := γ̂] : τ[γ := γ̂]`.

*Proof.* Induction on the derivation. The premises that look at the form of a classifier binding are those requiring a quote classifier ((▶), (◀), (InsR), `▷α` in Definition 2; (InsE) through the type) and (Reg), which looks at the frontier. The former never apply to `γ`, which is bound in the form `:×`; the latter does not occur. Definition 1 does not distinguish the three forms. Types: no type of the derivation contains `▷γ`, and the well-formedness of a type at a stage containing `γ` depends neither on the name nor on the form of its binding (Lemma 6.2 (e)). Modes are unchanged. The frontier of the new context is `F·γ̂`. ∎ *(Argued by the kinds of premise of Table 1, not rule by rule.)*

For the same reason `γ` does not occur free in a typed `M`: a free occurrence of a classifier in a term is in `▶γ`, `◀γ`, `@[γ]` or in a type annotation as `▷γ`, and all four require a binding of the quote form. So `M[γ := γ̂] = M`, and likewise `τ[γ := γ̂] = τ`: what the lemma changes is the form of the binding (`:×` to `:!`) and the name in the stages of the context, of the judgements and of `Δ`. In particular the substitution `c[γ := γ̂]` of (D-Init) and (D-Meas) is the identity on typed terms.

### Names

**Lemma 6.12 (α-invariance).** (sketch)  
(a) If `M =α M'` and `v =α v'` then `M[x := v] =α M'[x := v']`, also when `v` has free variables.  
(b) Let `π` be a bijection on term-variable names (or on classifier names). If `F ⊢ M ⇓ o` then `πF ⊢ πM ⇓ πo`; likewise for building and dispatch.  
(c) If `M =α M'` and `F ⊢ M ⇓ o` then `F ⊢ M' ⇓ o'` for some `o' =α o` (error and stuck are preserved); likewise for building and for dispatch, for the same choice of new names and the same results of `job`.

*Proof sketch.* (a) is the standard fact that capture-avoiding substitution of open terms is well defined on α-equivalence classes; removing `x` from manifests commutes with α-renaming. (b) By induction on the derivation: no rule inspects a name other than by comparing names for equality (the recorded frontier of a register with the current frontier; membership in the set `Ξ` of Section 5.7). (c) By induction on the derivation, using (b) at binder rules and (a) at the rules that substitute. ∎

This lemma is what justifies working with terms up to α-equivalence in a system that substitutes values with free (symbolic) variables. We have not written it out rule by rule.

**Lemma 6.13 (Determinism).** (sketch) For given `F` and `M`, two derivations of `F ⊢ M ⇓ o` and `F ⊢ M ⇓ o'` that choose the same new names and receive the same results from `job` have `o =α o'`; likewise for building and dispatch. In particular a derivation that contains no application of (D-Meas) determines its outcome up to α-equivalence and the choice of new names.

*Proof sketch.* By Section 5.6, for each judgement exactly one rule applies, its premises are processed in a fixed order, and each premise's subject is determined by the term and the outcomes of the earlier premises. Induction on the derivation, with Lemma 6.12 for the choice of bound names. ∎


### Patterns

**Lemma 6.14 (Matching).** Let `Γ` be `F`-admissible, `v` a value with `Γ; Δ0 ⊢_F v : σ`, and let `Γ, p:σ@A` be defined for some stage `A` (Section 4.3). Then `θ = match(p, v)` is defined, its domain is the set of variables of `p`, and for each binding `x : σx @ A` that `p:σ@A` adds, `θ(x)` is a value with `Γ; Δ0 ⊢_F θ(x) : σx`. Each `θ(x)` is `v` or a component of `v`, at some depth.

*Proof.* Induction on `p`. For a variable, `θ = [x := v]` and `σx = σ`. For `_`, `θ` is empty. For `()`, `σ` is the empty product and by Lemma 6.3 (a) `v = ()`. For `(p1, …, pn)`, `σ = σ1 × … × σn`; by Lemma 6.3 (a) `v = (v1, …, vn)`, and by inversion of (Tuple) `Γ; Δ0 ⊢_F vi : σi`; apply the induction hypothesis to each `pi`, `vi`. The domains are disjoint because the variables of a pattern are pairwise distinct. ∎

**Corollary 6.15 (Simultaneous substitution).** Let `Γ1` be `F`-admissible, `Γ1, x1:σ1@F, …, xm:σm@F, Γ2` well formed, and `Γ2`, `A` as in Lemma 6.9. If `Γ1, x1:σ1@F, …, xm:σm@F, Γ2; Δ ⊢_A M : τ` and `v1, …, vm` are values with `Γ1; Δ0 ⊢_F vi : σi`, where `Δ0 ⊆ Δ|_F` has no entry for any `xi`, then `Γ1, Γ2; Δ ∖ x̄ ⊢_A M[x̄ := v̄] : τ`.

*Proof.* Apply Lemma 6.9 `m` times. First to `x1`, with `x2:σ2@F, …, xm:σm@F, Γ2` in the role of `Γ2` (its term variables stand at `F` or at extensions of `F`, which the lemma allows): `Γ1, x2:σ2@F, …, Γ2; Δ ∖ x1 ⊢_A M[x1 := v1] : τ`. Since `Δ0` has no entry for `x1`, `Δ0 ⊆ (Δ ∖ x1)|_F`, and the lemma applies again, to `x2`; and so on. The `vi` are typed in `Γ1`, which contains no `xj`, so no `xj` is free in them (Lemma 6.1 (d)) and the iterated substitution is the simultaneous one. ∎

---

## 7. Type safety (Property P1)

A judgement of a derivation is *typed* if

- it is `F' ⊢ M' ⇓ o'` and `Γ'; Δ' ⊢_(F') M' : τ'` for some `F'`-admissible `Γ'`, some `Δ'` bounded by `F'`, and some `τ'`;
- it is `F' ⊢_k M' ⇑ o'` and `Γ'; Δ' ⊢_(F'·S) M' : τ'` for some `F'`-admissible `Γ'`, some `Δ'`, some `S` of length `k`, and some `τ'`;
- it is `F' ⊢ u' ⇊ o'`, `u'` is a value, and `Γ'; Δ' ⊢_(F') u' : L'` with `disp_(mode(F'))(L')` for some `F'`-admissible `Γ'`, some `Δ'` bounded by `F'`, and some layered `L'`.

A derivation is *typed* if all its judgements are.

**Theorem 7.1 (Typed derivations, preservation, no stuck outcome).** Let `Γ` be `F`-admissible.  
(E) Let `Δ` be bounded by `F` and `Γ; Δ ⊢_F M : τ`. For every derivation of `F ⊢ M ⇓ o`: the derivation is typed; `o` is not stuck; and if `o` is a value `v` then `Γ; Δ ⊢_F v : τ`.  
(B) Let `Γ; Δ ⊢_(F·S) M : τ` with `|S| = k ≥ 1` (`Δ` arbitrary). For every derivation of `F ⊢_k M ⇑ o`: the derivation is typed; `o` is not stuck; and if `o` is code `c` then `Γ; Δ ⊢_(F·S) c : τ` and `code_k(c)`.  
(D) Let `Δ` be bounded by `F`, `u` a value with `Γ; Δ ⊢_F u : L` and `disp_(mode(F))(L)`. For every derivation of `F ⊢ u ⇊ o`: the derivation is typed; `o` is not stuck; and if `o` is a ground value `g` then `g` has type `⌊L⌋` (at every classical stage, in every context).

The proof relies on Lemma 6.12 (a sketch) for the treatment of bound names. The pattern cases ((E-App), (E-Let) with a pattern other than a variable; Lemma 6.14, Corollary 6.15) are written out but have received less scrutiny than the single-variable cases (Section 11, item 4).

*Proof.* Simultaneous induction on the derivation of the evaluation, building or dispatch judgement. In each case we invert the typing of the subject, show that each premise that is actually evaluated satisfies the hypotheses of (E), (B) or (D) (so that it is typed and the induction hypothesis applies), show that a premise that yields a value yields one of the shape the rule requires (so that (s3)-(s5) do not arise), and type the result. Propagation of an error needs no argument; propagation of stuck is excluded by the induction hypothesis. We do not repeat these two remarks.

#### Part (E): evaluation

`Γ` is `F`-admissible, `Δ` bounded by `F`, `Γ; Δ ⊢_F M : τ`.

**`M = x`** and **`M = ◀α N`**: no such typing exists (Lemma 6.3 (c)). So (s1) and (s2) do not arise.

**(E-Val).** The result is `M` itself.

**(E-App).** `M = M1 M2`. Inversion: `Γ; Δ ⊢_F M1 : σ → τ`, `Γ; Δ ⊢_F M2 : σ`. By the induction hypothesis a value of `M1` has type `σ → τ` and by Lemma 6.3 (a) is `λp:σ.M0`; inversion of (Abs) gives `Γ, p:σ@F; Δ ⊢_F M0 : τ`, so `Γ, p:σ@F` is defined. A value `v` of `M2` has `Γ; Δ ⊢_F v : σ`. By Lemma 6.14, `θ = match(p, v)` is defined (the pattern case of (s3) does not arise) and assigns to each variable of `p` a value of the type at which `p:σ@F` binds it. Corollary 6.15 with `Γ1 = Γ`, `Γ2` empty, `Δ0 = Δ` (`Δ|_F = Δ` since `Δ` is bounded by `F`; the variables of `p` are bound names, so `Δ` has no entry for them) gives `Γ; Δ ⊢_F M0θ : τ`. Induction hypothesis for the last premise. For a variable pattern this is Lemma 6.9 applied once.

**(E-Let), (E-LetPair).** `M = let p = M1 in N`. Inversion of (LetPair) (of (Let) if `p` is a variable): `Γ; Δ ⊢_F M1 : σ` and `Γ, p:σ@F; Δ ⊢_F N : τ`. A value `v` of `M1` has type `σ`; Lemma 6.14 and Corollary 6.15 as in (E-App) give `Γ; Δ ⊢_F Nθ : τ`. Induction hypothesis.

**(E-LetRec).** `M = let rec f:τ1 = λx:σ.M1 in N`. Inversion: `τ1 = σ → τ2`, `Γ ⊢_F τ1 ok`, `mode(F) = C`, `Γ, f:τ1@F; Δ ⊢_F λx:σ.M1 : τ1`, `Γ, f:τ1@F; Δ ⊢_F N : τ`; and from (Abs), `Γ, f:τ1@F, x:σ@F; Δ ⊢_F M1 : τ2`. For `V = λx:σ.(let rec f:τ1 = λx':σ.M1' in M1)` (inner copy renamed): under `Γ, x:σ@F`, the two premises of (LetRec) for the inner `let rec` hold by weakening and exchange, so the body has type `τ2`; (Abs) gives `Γ; Δ ⊢_F V : τ1` (its base-type premise is vacuous as `mode(F) = C`). `V` is a value. Lemma 6.9 gives `Γ; Δ ⊢_F N[f := V] : τ`. Induction hypothesis. When the right-hand side is `λp:σ.M1` with a pattern `p`, rule (E-LetRec) and this case read the same with `p` for `x`, the variables of `p` being renamed in the inner copy and (Abs) for patterns (Section 4.3) used in place of (Abs); the case is not written out separately.

**(E-If), (E-Op), (E-UnOp), (E-Tuple), (E-Array), (E-Proj), (E-ArrOp).** Induction hypothesis on the subterms, which are typed at `F` under the same `Γ; Δ`. The shapes of the condition, of operands and of arguments are given by Lemma 6.3 (a). The result of an operator is a literal of the result type of its signature. The result of an array operation is built from the argument values by (Array) and (Tuple), or is an element of an argument array; `mode(F) = C` holds by (Const), and the element type is well formed by Lemma 6.2 (a). *(These seven rules are treated together; the array operations were not checked one by one.)*

**(E-Gen).** `M = Λα:W.M0`. Inversion: `Γ, α : W @ F; Δ ⊢_F M0 : τ0`, `τ = ∀α:W.τ0`. The extended context is `F`-admissible. Induction hypothesis, then (Gen). The result is a value.

**(E-Quote).** `M = ▶α[ȳ] M0`. Inversion: `α : W @ F ∈ Γ`, `Γ; Δ, ȳ@Fα ⊢_(Fα) M0 : τ0`. By Lemma 6.3 (b) `ȳ` is empty. Induction hypothesis (B) with `S = α`, `k = 1`: `Γ; Δ ⊢_(Fα) c : τ0` and `code_1(c)`. By (▶), `▶α c : ▷α τ0`; it is a value.

**(E-InsE).** `M = M0 @[]`. Inversion: `Γ; Δ ⊢_F M0 : ∀α:W.▷α τ`, `mode(F) = W`. A value of `M0` is `Λα:W.▶α c` with `code_1(c)` (Lemma 6.3 (a)). Inversion of (Gen) and (▶): `Γ, α : W @ F; Δ ⊢_(Fα) c : τ`, with `α` fresh. Lemma 6.7: `Γ; Δ ⊢_F c : τ`. Induction hypothesis (E) for the second premise.

**(E-InsR).** `M = M0 @[β]`. Inversion: `Γ; Δ ⊢_F M0 : ∀α:W.τ0`, `β : W @ F ∈ Γ`. A value is `Λα:W.v0` with `Γ, α : W @ F; Δ ⊢_F v0 : τ0`. Lemma 6.10: `Γ; Δ ⊢_F v0[α := β] : τ0[α := β]`. Renaming preserves being a value and `code_k`.

**(E-Init).** `M = init γ. x = M1 [ȳ] in M2`. Inversion: `Γ; Δ ⊢_F M1 : array bool`, `mode(F) = C`, `Γ, γ :× Q @ F, x:qubits@Fγ; Δ, ȳ@Fγ ⊢_(Fγ) M2 : τ0`; `ȳ` is empty (Lemma 6.3 (b)). A value of `M1` is an array of booleans `g`. The extended context is `F`-admissible: `γ` is bound in the form `:×`, so the frontier is still `F`, and `Fγ` properly extends `F`. Induction hypothesis (B) with `S = γ`, `k = 1` for the continuation. (Init) types the result, a value.

**(E-Meas).** Likewise: `M1 : qubits`, `mode(F) = Q`; a value of `M1` is `reg^F(…)` by Lemma 6.3 (a), so (s4) does not arise; the continuation is built under `Γ, δ :× C @ F, x:array bool@Fδ`.

**(E-Gate).** `M = κ M1 … Mm`. Inversion of (Const): `Mj : int` for `j < m`, `Mm : qubits`, `mode(F) = Q`. Values are integer literals and `reg^F(…)` (Lemma 6.3 (a)); (s3), (s4) do not arise. The resulting register has the same recorded frontier `F` and is typed by (Reg). If `ok_κ` fails the outcome is a run-time error.

**(E-Disp).** `M = dispatch M0`. Inversion: `Γ; Δ ⊢_F M0 : L`, `L` not ground, `mode(F) = C`, `disp_C(L)`. By the induction hypothesis (E) a value `u` has type `L`, and (D) applies with `disp_(mode(F))(L)`. Its result is a ground value of type `⌊L⌋`, typed at `F` by (Int), (True), (False), (Tuple), (Array) since `mode(F) = C`.

This case also covers a dispatch that is evaluated while building stands under binders (inside the operand of an unquotation at depth 1): then `Γ` contains symbolic variables, and the argument is unchanged. What makes it work is in case (D-Init) below: the code that is opened contains no symbolic variable (Corollary 6.6 (b)).

#### Part (B): building

`Γ` is `F`-admissible, `Γ; Δ ⊢_(F·S) M : τ`, `|S| = k ≥ 1`.

**(B-Var), (B-Lit).** `c = M`; `code_k` by definition.

**(B-Abs).** `M = λp:σ.M0`. Inversion: `Γ ⊢_(FS) σ ok`, `Γ, p:σ@FS; Δ ⊢_(FS) M0 : τ0`, and the base-type premise. The variables of `p` are chosen outside `Γ` (Section 5.7). `Γ, p:σ@FS` is `F`-admissible since `FS` properly extends `F`. Induction hypothesis, then (Abs) with the same premises.

**(B-Cong) for `let` (with a variable or a pattern), `let rec`.** The same; the bindings are added at stage `FS`.

**(B-Cong) for `Λα`.** `Γ, α : W @ FS` is `F`-admissible. Induction hypothesis and (Gen).

**(B-Cong) for application, `if`, operators, tuple, projection, array literal, constants, `@[]`, `@[β]`, `dispatch`.** The subterms are typed at the same stage `FS` under the same `Γ; Δ`. Apply the induction hypothesis to each and re-apply the same typing rule; the premises that depend only on the stage, on `Γ` and on types (modes, `β : W @ FS ∈ Γ`, `disp_C`) are unchanged. *(Treated together.)*

**(B-Quote).** `M = ▶β[ȳ] M0`. Inversion: `β : W @ FS ∈ Γ`, `Γ; Δ, ȳ@FSβ ⊢_(FSβ) M0 : τ0`, and the conditions on `ȳ`. Induction hypothesis with `Sβ` and depth `k + 1`; (▶) with the same manifest. `code_k(▶β[ȳ] c0)` from `code_(k+1)(c0)`.

**(B-Cross).** `M = init γ. x = M1 [ȳ] in M2`: the right-hand side at stage `FS`, depth `k`; the continuation under `Γ, γ :× Q @ FS, x:qubits@FSγ; Δ, ȳ@FSγ` at stage `FSγ`, depth `k + 1`; this context is `F`-admissible. Induction hypothesis and (Init). Same for `meas`.

**(B-EscS).** `k ≥ 2`, `M = ◀β M0`. Inversion: `S = S'β`, `β : W @ FS' ∈ Γ`, `Γ; Δ|_(FS') ⊢_(FS') M0 : ▷β τ`, `|S'| = k - 1 ≥ 1`. Induction hypothesis (B) and (◀). `code_k(◀β c0)` from `code_(k-1)(c0)`.

**(B-Esc1).** `k = 1`, `M = ◀α M0`. Inversion: `S = α`, `α : W @ F ∈ Γ`, `Γ; Δ|_F ⊢_F M0 : ▷α τ`. `Γ` is `F`-admissible and `Δ|_F` is bounded by `F`, so (E) applies to the premise: a value `v` has `Γ; Δ|_F ⊢_F v : ▷α τ`, and by Lemma 6.3 (a) `v = ▶α c` with `code_1(c)`; (s3) does not arise. Inversion of (▶): `Γ; Δ|_F ⊢_(Fα) c : τ`; weaken to `Δ`.

Here `c` may contain symbolic variables of `Γ`. That is harmless: `c` is inserted at the position of the unquotation, which stands under the same `Γ`.

**Building meets a register (s6).** The subject would be typed at `F·S` with `S ≠ ε`, but a register is typable only at the frontier of the context, which is `F` (Lemma 6.3 (d)). No typing exists.

#### Part (D): dispatch

`Γ` is `F`-admissible, `Δ` bounded by `F`, `u` a value, `Γ; Δ ⊢_F u : L`, `disp_(mode(F))(L)`.

**`L = G`.** `u` is a ground value (Lemma 6.3 (a)); (D-Ground) applies; `mode(F) = C` by `disp`.

**`L = ∀α:W.▷α L'`**, so `W = mode(F)` and `disp_(mode(F))(L')`. By Lemma 6.3 (a), `u = Λα:W.▶α c`; (D-Quote) applies. Inversion and Lemma 6.7: `Γ; Δ ⊢_F c : L'`. Induction hypothesis (E) for the first premise; a value `u'` has type `L'`; induction hypothesis (D).

**`L = ∀×γ:Q.▷γ L'`**, so `mode(F) = C` and `disp_Q(L')`. By Lemma 6.3 (a), `u = init γ. x = g0 in c`; (D-Init) applies. Inversion of (Init): `Γ, γ :× Q @ F, x:qubits@Fγ; Δ ⊢_(Fγ) c : L'`.
1. By Lemma 6.5 (6) (through Corollary 6.6 (b)), `Γ↾F, γ :× Q @ F, x:qubits@Fγ; Δ ⊢_(Fγ) c : L'`, and (Reg) does not occur in this derivation. All symbolic variables and all quote and crossing classifiers of `Γ` are gone from the context.
2. `γ̂` is new: it does not occur in `F` (hence not in `Γ↾F`) nor in `u`; `Δ`, being bounded by `F`, mentions only names of `F`. By Lemma 6.11, `Γ↾F, γ̂ :! Q @ F, x:qubits@Fγ̂; Δ ⊢_(Fγ̂) c[γ := γ̂] : L'` (`L'` is closed, Lemma 6.2 (f), and unaffected; `c[γ := γ̂]` is `c` itself, by the remark after Lemma 6.11).
3. Let `F' = Fγ̂` and `Γ' = Γ↾F, γ̂ :! Q @ F`. `Γ'` is well formed, its frontier is `F'`, and it has no term variable: it is `F'`-admissible. `Δ` is bounded by `F'`. `mode(F') = Q`, so by (Reg) `Γ'; ∅ ⊢_(F') r0 : qubits`.
4. Lemma 6.9 (with `F'` for `F`, `Γ1 = Γ'`, `Γ2` empty, `Δ0 = ∅`): `Γ'; Δ ⊢_(F') c[γ := γ̂][x := r0] : L'`.
5. Induction hypothesis (E) at frontier `F'`; a value `u'` has type `L'`; induction hypothesis (D) at `F'` with `disp_Q(L') = disp_(mode(F'))(L')`.

Step 1 is what allows the frontier to advance: a symbolic variable of `Γ` has a stage that extends `F` but not `F'`, and would violate condition (iii) of admissibility for `F'`. Step 2 is where `γ̂` enters the frontier and a register recorded at `F'` becomes typable.

**`L = ∀×δ:C.▷δ L'`**, so `mode(F) = Q` and `disp_C(L')`. By Lemma 6.3 (a), `u = meas δ. x = reg^F(n, g0, Ū) in c` with recorded frontier `F`; (D-Meas) applies. The same five steps with `F' = Fδ̂`, `mode(F') = C`: the continuation contains no register (Lemma 6.5 (4)), so no register recorded at `F` remains after the frontier advances; `b` is an array of `n` booleans and has type `array bool` at `F'` by (Array); Lemma 6.9 substitutes it (its (VarP) case uses Lemma 6.8, with `pers(array bool, C)`).

**No rule applies (s5).** By the three forms of `L` and Lemma 6.3 (a), `u` has one of the four shapes above, and the register of a suspended measurement is recorded at `F`. ∎

**Corollary 7.2 (Property P1).** Let `·; ∅ ⊢_ε P : τ`. No derivation of `ε ⊢ P ⇓ o` yields stuck: the evaluation of `P` yields a value `v` with `·; ∅ ⊢_ε v : τ`, yields a run-time error, or diverges. No variable is evaluated, and `v` is closed.

*Proof.* The empty context is `ε`-admissible and `∅` is bounded by `ε`; apply Theorem 7.1 (E). A derivation in which a variable is evaluated contains a judgement with outcome stuck by (s1), which then propagates to the root; so there is none. `v` is typed in the empty context, hence has no free variable (Lemma 6.1 (d)). ∎

More generally, a value obtained under an `F`-admissible `Γ` has free variables only among those of `Γ`.

*Reading of "diverges".* The corollary says that every derivation for `P` ends in a value or in a run-time error. "Or diverges" stands for the remaining possibility, that `P` has no derivation. That this possibility means a non-terminating evaluation, and not a halted state for which Section 5.6 provides no rule instance, depends on the completeness of the enumeration (s1)-(s6), which we have not checked other than by reading the rules (Section 11, item 10).

**Partial derivations.** A *partial derivation* of a judgement whose outcome is left open (`F ⊢ M ⇓ ?`, `F ⊢_k M ⇑ ?` or `F ⊢ u ⇊ ?`) is a finite tree, defined inductively: either it is that judgement alone (a *pending* leaf); or it consists of the rule that applies to the subject (Section 5.6), of complete derivations, with value outcomes of the shapes the rule requires, for the first `j ≥ 0` premises of that rule, and of a partial derivation of premise `j + 1`; the later premises are absent. The subject of premise `j + 1` is the one the rule determines from the subject of the conclusion, the outcomes of the first `j` premises, the result of `match`, and, in (D-Init) and (D-Meas), the chosen new name and the array returned by `job`. A partial derivation is our formal account of an evaluation in progress, in particular of an initial part of an evaluation that does not terminate. For a conditional, whose two rules (E-If) differ only after the first premise, "the rule that applies" is read as their common form until the first premise is complete. We do not relate it to a small-step semantics.

**Corollary 7.3 (Partial derivations are typed).** Let the root of a partial derivation satisfy the hypotheses of Theorem 7.1 (E), (B) or (D) on its frontier and subject. Then every judgement of the partial derivation, complete or pending, is typed. In particular no pending evaluation judgement has a variable or an unquotation as its subject, and no pending building judgement has a register as its subject.

*Proof.* Induction on the partial derivation. A pending leaf is typed by hypothesis. Otherwise, go through the premises in order. The corresponding case of the proof of Theorem 7.1 shows, for each premise in turn, that its subject satisfies the hypotheses of (E), (B) or (D) provided the earlier premises have yielded values; these values are typed by Theorem 7.1 applied to the complete derivations of the earlier premises, which are thereby also typed. So the subject of premise `j + 1` satisfies the hypotheses, and the induction hypothesis applies to its partial derivation. The last sentence is Lemma 6.3 (c), (d). ∎ *(This proof reuses the case analysis of Theorem 7.1 without repeating it, and has received less scrutiny than the theorem.)*

---

## 8. World consistency (Property P2)

**Theorem 8.1 (Property P2).** Let `·; ∅ ⊢_ε P : τ`. In every derivation of `ε ⊢ P ⇓ o`:
- every application of (E-Gate), (E-Meas) and (D-Meas) is at a frontier `F` with `mode(F) = Q`;
- every application of (E-Op), (E-UnOp), (E-If), (E-LetRec), (E-Array), (E-ArrOp), (E-Init), (D-Init) and (E-Disp) is at a frontier `F` with `mode(F) = C`.

*Proof.* By Theorem 7.1 the derivation is typed. For an evaluation judgement `F ⊢ M ⇓ o'`, `M` is typed at stage `F`, and the evaluation rule that is applied is determined by the term former of `M`; the typing rule for that term former has a mode premise: (Const) for a gate gives `mode(F) = Q`, (Meas) gives `Q`; (Op), (UnOp), (If), (LetRec), (Array), (Const) for an array operation, (Init) and (Dispatch) give `C`. For a dispatch judgement `F ⊢ u ⇊ o'`, `u` has a layered type `L'` well formed at `F` (Lemma 6.2 (a)): if `u` is a suspended measurement, `L' = ∀×δ:C.▷δ L''` and Definition 2 gives `C ≠ mode(F)`; if `u` is a suspended initialisation, `Q ≠ mode(F)`. ∎

In the wording of the paper: a gate is applied by (E-Gate); a register is measured by a `meas` crossing, evaluated by (E-Meas) and executed by (D-Meas); the unfolding of a recursive definition is (E-LetRec), which is also the rule applied each time the body of the unfolded function re-binds `f`; initialisation is (E-Init) and (D-Init).

The theorem does not say that nothing is computed at a quantum frontier: (E-App), (E-Let), (E-Tuple), (E-Proj), (E-Gen), (E-Quote) (hence building, and through (B-Esc1) evaluation), (E-InsE) and (E-InsR) may all be applied there. Building at a quantum frontier may traverse terms of classical stages (conditionals, operators, recursive definitions); it does not evaluate them.

The two propositions of the paper concern typing derivations only. We restate them with the paper's proofs.

**Proposition 8.2 (Proposition 1 of the paper).** In any typing derivation, every application of (Init) is at a classical stage and types its continuation at a quantum one, and every application of (Meas) is at a quantum stage and types its continuation at a classical one.

*Proof.* Immediate from the premises `mode(A) = C` and `γ :× Q @ A` of (Init) and `mode(A) = Q` and `δ :× C @ A` of (Meas). ∎

**Proposition 8.3 (Proposition 2 of the paper).** In any typing derivation, every use of a variable of type `qubits` is typed by (Var), at the stage of its binding, and that stage is quantum.

*Proof.* `pers(qubits, W)` holds for neither world (Definition 4), so (VarP) does not apply. Every binding `x : τ @ A` of a context of the derivation has `τ` well formed at `A` (Lemma 6.2 (a)), so `mode(A) = Q` by Definition 2. ∎

*Remark 8.4 (Partial derivations).* The proof of Theorem 8.1 uses only that each judgement is typed. By Corollary 7.3 it therefore applies to partial derivations: in a partial derivation of `ε ⊢ P ⇓ ?`, every evaluation judgement, complete or pending, whose subject is a gate application or a `meas` crossing, and every dispatch judgement whose subject is a suspended measurement, is at a quantum frontier; and every judgement whose subject is an operator application, a conditional, a recursive definition, an array literal, an array operation, an `init` crossing, a `dispatch`, or (for dispatch judgements) a suspended initialisation, is at a classical frontier. To the extent that partial derivations describe an evaluation in progress, P2 thus also holds during an evaluation that does not terminate.

---

## 9. Register confinement (Property P3)

**The quantum segment of an application of (D-Init).** Consider, in a derivation, an application of (D-Init) with conclusion `F ⊢ init γ. x = g0 in c ⇊ o`, new name `γ̂`, `F' = Fγ̂` and `r0 = reg^(F')(|g0|, g0, ε)`. Its first premise is `F' ⊢ c[γ := γ̂][x := r0] ⇓ o1`. If `o1` is a value `u1`, its second premise is a dispatch judgement for `u1` at `F'`; if that is an application of (D-Quote), with `u1 = Λα:W.▶α c1`, its first premise is `F' ⊢ c1 ⇓ o2`, and if `o2` is a value `u2`, its second premise is a dispatch judgement for `u2` at `F'`; and so on. The *quantum segment* of the application consists of the sub-derivations of the evaluation judgements `F' ⊢ c[γ := γ̂][x := r0] ⇓ o1`, `F' ⊢ c1 ⇓ o2`, … obtained in this way. It ends when some `oi` is not a value, or when the dispatch judgement for `ui` is not an application of (D-Quote). This is the definition of the paper: the evaluation of `c[γ := γ̂][x := r0]` at `Fγ̂` and of the code of the quote layers that the dispatch then opens there, up to the application of (D-Meas) that extends the frontier again.

Fix a register `r0 = reg^(F')(n, g0, ε)`. A term is *`r0`-pure* if every register occurring in it is `reg^(F')(n, g0, Ū)` for some `Ū`, that is, `r0` with gates appended.

**Lemma 9.1.** Let `M` be `r0`-pure and let a derivation of `F' ⊢ M ⇓ o` or `F' ⊢_k M ⇑ o` contain no application of (E-Disp). Then every term and value occurring in the derivation is `r0`-pure.

*Proof.* Induction on the derivation. The subject of a premise is a subterm of the subject of the conclusion; or it is obtained from such a subterm by substituting values, or components of values, produced by earlier premises ((E-App), (E-Let), (E-LetPair), (E-LetRec)); or it is the code of such a value ((E-InsE)). The result of a rule is assembled from the results of its premises, possibly by selecting a component ((E-Proj), array operations), by renaming a classifier ((E-InsR)), or by taking the code of a value ((B-Esc1)); operators yield literals. The only rule whose result contains a register that is in neither its subject nor the results of its premises is (E-Gate), and it appends a gate to a register that is. ∎ *(Argued by inspection of the rules, by kind of rule.)*

**Theorem 9.2 (Property P3).** Let `·; ∅ ⊢_ε P : τ`. In every derivation of `ε ⊢ P ⇓ o`:  
(1) every application of (E-Gate) and of (D-Meas) to a register `reg^(F'')(…)` is at the frontier `F''`; and the register of a suspended measurement built by (E-Meas) at a frontier `F` is recorded at `F`.  
(2) Let `v` be a value occurring in the derivation as the outcome of a judgement at a frontier `F`, so that `Γ; Δ ⊢_F v : σ` for an `F`-admissible `Γ`. If `pers(σ, W)` for some `W`, then `v` contains no register. If `v` is a suspended measurement `meas δ. x = r in c`, then its continuation `c` contains no register. The result of every dispatch judgement contains no register.  
(3) No register occurs in `P`. A register is created only by (D-Init), one register per application: the `r0` of the rule. Every register that occurs in the quantum segment of that application is this `r0` with gates appended.

The theorem concerns complete derivations (Section 0).

*Proof.* (1) The rules themselves require it (otherwise the outcome is stuck, (s4), (s5)), and no derivation is stuck (Corollary 7.2). For (E-Meas): the derivation is typed (Theorem 7.1), and Lemma 6.3 (a) applies.  
(2) A persistable type is a closed data-or-code type; Corollary 6.6 (a) with `ᾱ` empty. Continuation: Lemma 6.5 (4) via Corollary 6.6 (b). A dispatch result is a ground value, and the grammar of ground values has no register.  
(3) `P` is typed at `ε` in the empty context, whose frontier `ε` is classical, so (Reg) cannot occur in its typing. By inspection of the rules, a register in the subject of a premise or in a result is already present in the subject of the conclusion or in the result of a premise, except for the result of (E-Gate), which is a register of its premise with a gate appended, and for `r0` in (D-Init). For the last sentence, let the application of (D-Init) and its segment be as in the definition above. The subject of the application is typed with a type `∀×γ:Q.▷γ L1` (Theorem 7.1), so `F'` is quantum. Each evaluation derivation of the segment has its root at `F'` and is typed. It contains no application of (E-Disp): dispatch judgements arise only as premises of (E-Disp) and of the dispatch rules, and the frontier changes only in (D-Init) and (D-Meas), so an outermost application of (E-Disp) in it would be at `F'`, with a subject typed by (Dispatch) at a quantum stage, contradicting the mode premise of that rule. The subject `c[γ := γ̂][x := r0]` of the first derivation is `r0`-pure, because `c` contains no register (Lemma 6.5 (4)); by Lemma 9.1 everything in that derivation is `r0`-pure, in particular `u1`, hence `c1`, the subject of the next derivation; and so on along the segment. ∎

**How P3 follows.** The three clauses of the paper's P3 are (1), (2) and (3). In the paper's description of the argument: (1) and the typing facts used in (3) come from Theorem 7.1 and Corollary 7.2 (P1) and from the mode premise of (Dispatch) (the argument of P2); the first clause of (2) is Corollary 6.6 (a), the lemma stating that a value of a persistable type contains no register; and the last sentence of (3) is Lemma 9.1, a separate induction on the evaluation derivations of a quantum segment. For clause (2), a value of a persistable type that has been placed by substitution at a position of a later stage (Lemma 6.9, case (VarP)) is the same term, so it contains no register there either.

*Remark on names.* With the paper's definition of a new name, two applications of (D-Init) that are not nested (for instance two successive dispatches at the same frontier) may choose the same `γ̂`. Clause (3) is stated per application, over its own segment, and does not say that a recorded frontier identifies a register throughout a derivation. Registers of different applications nevertheless do not meet: by (2) no register is contained in the result of a dispatch or in the continuation of a suspended measurement, and by Lemma 6.3 (d) every register in a term typed at a frontier is recorded at that frontier.

Since values are terms, (2) holds literally: there is no environment in which a register could remain hidden.

Linearity is not addressed: a register may be used several times within its segment.

---

## 10. Quantum segments (Property P4)

### The weight

Let `η` map variables to natural numbers `≥ 1`. The weight `w_η(M)` is defined by (bound variables are taken outside the domain of interest of `η`):

```
w(x) = η(x)                     w(literal) = w(register) = 1
w(λp:τ.M)                 = 1 + w_η[xi ↦ size(τi)](M)        xi the variables of p, bound by p:τ at the types τi
w(let p = M in N)         = 1 + w(M) + w_η[xi ↦ w(M)](N)     xi the variables of p
w(let rec f:τ = λx:σ.M in N) = 1 + w_η[f ↦ 1](λx:σ.M) + w_η[f ↦ 1](N)
w(init γ. x = M1 [ȳ] in M2) = 1 + w(M1) + w_η[x ↦ 1](M2)          (same for meas)
w(Λα:W.M) = w(▶α[ȳ] M) = w(◀α M) = w(M @[]) = w(M @[β]) = w(M.i) = w(dispatch M) = 1 + w(M)
w(any other term former)  = 1 + sum of the weights of the immediate subterms

size(int) = size(bool) = size(qubits) = 1      size(R1 × … × Rn) = 1 + Σ size(Ri)      size(τ) = 1 if τ is not a base type
```

For a variable pattern these are `w(λx:τ.M) = 1 + w_η[x ↦ size(τ)](M)` and `w(let x = M in N) = 1 + w(M) + w_η[x ↦ w(M)](N)`. The size of the empty product is 1.

The weight counts a variable once per occurrence, so the duplication of values is accounted for. Through nested `let` the weight can be exponential in the size of the term.

**Lemma 10.1.**  
(W1) If `η(x) ≤ η'(x)` for all `x` then `w_η(M) ≤ w_η'(M)`.  
(W2) `w_η(M[x := v]) ≤ w_η[x ↦ w_η(v)](M)`, also when `v` has free variables. For a simultaneous substitution `θ` whose values do not contain the variables of its domain, `w_η(Mθ) ≤ w_η[xi ↦ w_η(θ(xi))](M)`.  
(W3) Renaming of classifiers and α-renaming do not change the weight.  
(W4) If `Γ` is `F`-admissible, `v` is a value and `Γ; Δ ⊢_F v : R` for a base type `R`, then `w_η(v) = size(R)` for every `η`.  
(W5) The number `nodes(M)` of nodes of `M` (variable occurrences included) is at most `w_η(M)`.

*Proof.* (W1) Induction on `M`; for `let`, `w_η(M1) ≤ w_η'(M1)` and the induction hypothesis give `w_η[x ↦ w_η(M1)](N) ≤ w_η'[x ↦ w_η'(M1)](N)`.  
(W2) Induction on `M`. Under a binder of `y`, `y` is not free in `v`, so changing `η` at `y` does not change `w(v)`. For `let y = M1 in N`: put `a = w_η[x ↦ w(v)](M1)`; by the induction hypothesis `w_η(M1[x := v]) ≤ a`, and `w_η[y ↦ w_η(M1[x := v])](N[x := v]) ≤ w_η[y ↦ w_η(M1[x := v])][x ↦ w(v)](N) ≤ w_η[y ↦ a][x ↦ w(v)](N)` by the induction hypothesis and (W1). `λ`, `let rec` and crossings are similar. At `x` itself equality holds. Removing `x` from manifests does not change the weight. For a simultaneous substitution, apply the single case once for each variable of the domain: since no `θ(xi)` contains an `xj`, the simultaneous substitution is the iterated one, and changing `η` at `xj` does not change `w(θ(xi))`.  
(W3) By definition. (W4) By Lemma 6.3 (a) a value of base type is a literal, a register or a tuple of such, of the shape of `R`, and contains no variable; the weight of a tuple is 1 plus the weights of its components, as is the size of a product. (W5) Every node contributes at least 1. ∎

### Rules applicable at a quantum frontier

Let `mode(F) = Q`. In a typed derivation (Theorem 7.1) every evaluation judgement at `F` has a subject typed at the quantum stage `F`, so, by the mode premises of the typing rules (as in the proof of Theorem 8.1), the evaluation rules applied at `F` are among (E-Val), (E-App), (E-Let), (E-LetPair), (E-Tuple), (E-Proj), (E-Gen), (E-Quote), (E-InsE), (E-InsR), (E-Meas), (E-Gate). All building rules may be applied; the evaluation premise of (B-Esc1) is at the same frontier `F`. No dispatch judgement occurs, hence no `job` is submitted and the frontier does not change. The only possible run-time error is the failure of `ok_κ` in (E-Gate).

In (E-App) at `F`, the function value `λp:σ.M0` is typed at the quantum stage `F` by (Abs), so `σ` is a base type `R`, `p:R@F` binds each variable `xi` of `p` at a base type `Ri`, and by Lemma 6.14 `θ(xi)` is a value of type `Ri`.

The *contraction rules* are (E-App), (E-Let), (E-LetPair), (E-Proj), (E-InsE) and (B-Esc1): the rules that substitute into a term, select a component, or open code.

**Lemma 10.2 (Weight decreases).** Let `Γ` be `F`-admissible, `mode(F) = Q`. Let `Δ` be bounded by `F` and `Γ; Δ ⊢_F M : τ` (for evaluation), respectively `Γ; Δ ⊢_(F·S) M : τ` with `|S| = k` (for building). For every `η` and every derivation of `F ⊢ M ⇓ o` or `F ⊢_k M ⇑ o`, with `K` the number of applications of contraction rules in it:
- if `o` is a value or code, `K + w_η(o) ≤ w_η(M)`;
- if `o` is a run-time error, `K < w_η(M)`.

*Proof.* Induction on the derivation. The premises satisfy the hypotheses by the case analysis of Theorem 7.1. `Ki` is the count for the `i`-th premise. In the table, `M`, `N`, `M0`, `M1`, … are the subterms of the subject as in the rule, and `x̄` are the variables of the pattern `p`. First the value case.

| Rule | Computation |
|------|-------------|
| (E-Val), (B-Var), (B-Lit) | `K = 0`; the result is the term |
| (E-App) `M1 M2` | `K1 + w(λp.M0) ≤ w(M1)`, `K2 + w(v) ≤ w(M2)`. By (W2), (W4): `w(M0θ) ≤ w(λp.M0) - 1` (note (i) below), so `K3 + w(v') ≤ w(λp.M0) - 1`. Hence `K = 1 + K1 + K2 + K3 ≤ w(M1) + w(M2) - w(v) - w(v') ≤ w(M1 M2) - w(v')` |
| (E-Let), (E-LetPair) `let p = M in N` | `K1 + w(v) ≤ w(M)`. By (W2), (W1): `w(Nθ) ≤ w_η[x̄ ↦ w(M)](N)` (note (ii) below). `K = 1 + K1 + K2 ≤ 1 + w(M) - w(v) + w_η[x̄ ↦ w(M)](N) - w(v') ≤ w(let …) - w(v')` |
| (E-Tuple) | `K = ΣKi ≤ Σ(w(Mi) - w(vi)) = w(M) - w(v)` |
| (E-Proj) `M0.i` | `K0 + w(v0) ≤ w(M0)`, and the component weighs at most `w(v0) - 1`. `K = 1 + K0`, so `K + w(result) ≤ w(M0) < w(M)` |
| (E-Gen) | `K = K0 ≤ w(M0) - w(v0) = w(M) - w(Λα.v0)` |
| (E-Quote) | `K = K0 ≤ w(M0) - w(c) = w(M) - w(▶α c)` |
| (E-InsE) `M0 @[]` | `K0 + w(Λα.▶α c) ≤ w(M0)`, `Kc + w(v) ≤ w(c)`. `K = 1 + K0 + Kc ≤ 1 + w(M0) - 2 - w(c) + w(c) - w(v) < w(M) - w(v)` |
| (E-InsR) | by (W3): `K = K0 ≤ w(M0) - w(v) < w(M) - w(v[α := β])` |
| (E-Meas) | `K1 + w(r) ≤ w(M1)`; induction hypothesis with `η[x ↦ 1]`: `K2 + w_η[x ↦ 1](c) ≤ w_η[x ↦ 1](M2)`. Add |
| (E-Gate) | `K = ΣKi ≤ Σ(w(Mi) - w(vi))`; the result weighs 1 and each `w(vi) ≥ 1`, so `K + 1 ≤ w(M)` |
| (B-Abs) `λp:τ.M` | induction hypothesis with `η[xi ↦ size(τi)]`: `K = K0 ≤ w(λp.M) - w(λp.c)` |
| (B-Cong), `let p = M1 in M2` | `K1 + w(c1) ≤ w(M1)`. Induction hypothesis with `η[x̄ ↦ w(c1)]`, then (W1): `K2 + w_η[x̄ ↦ w(c1)](c2) ≤ w_η[x̄ ↦ w(c1)](M2) ≤ w_η[x̄ ↦ w(M1)](M2)`. Add |
| (B-Cong), `let rec`; (B-Cross) | the bound variable has weight 1 on both sides. Add |
| (B-Cong), others; (B-Quote); (B-EscS) | sum over the subterms |
| (B-Esc1) `◀α M0` | `K0 + w(▶α c) ≤ w(M0)`. `K = 1 + K0 ≤ w(M0) - w(c) < w(M) - w(c)` |

Notes. (i) In the row (E-App), by the paragraph before the lemma each `θ(xi)` is a value of the base type `Ri` at which `p` binds `xi`, so `w(θ(xi)) = size(Ri)` by (W4), and by (W2) `w(M0θ) ≤ w_η[xi ↦ size(Ri)](M0) = w(λp.M0) - 1`. (ii) In the row (E-Let), each `θ(xi)` is `v` or a component of `v` (Lemma 6.14), so `w(θ(xi)) ≤ w(v) ≤ w(M)`, and (W2), (W1) give `w(Nθ) ≤ w_η[x̄ ↦ w(M)](N)`. The values `θ(xi)` do not contain the variables of `p`, which are bound names.

For an error outcome: if premise `j` yields the error, premises `i < j` yielded values, so `Ki ≤ w(subject_i) - w(result_i)` with `w(result_i) ≥ 1`, and `Kj < w(subject_j)`; the bounds on `w(subject_i)` are those of the table, and the same sums give `K < w_η(M)` in each row (for (E-App) with the error in the last premise: `K ≤ 1 + (w(M1) - w(λp.M0)) + (w(M2) - w(v)) + (w(λp.M0) - 1) - 1 < w(M1 M2)`). If `ok_κ` fails in (E-Gate), `K = ΣKi ≤ Σ(w(Mi) - 1) < w(M)`. ∎ *(The value rows were computed one by one. The error variants were checked on the rows shown only, and, like the pattern variants, have received less scrutiny than the value rows for single-variable binders.)*

**Corollary 10.3.** Under the hypotheses of Lemma 10.2, in every rule applied at `F`, the subject of each premise has weight strictly smaller than the subject of the conclusion (for the `η` that the table uses for that premise): immediate subterms obviously; `M0θ` and `Nθ` by the rows (E-App), (E-Let); the opened code `c` by the row (E-InsE).

### Existence of derivations

**Theorem 10.4 (Existence at a quantum frontier).** Let `Γ` be `F`-admissible, `mode(F) = Q`, `Δ` bounded by `F`.  
(a) If `Γ; Δ ⊢_F M : τ`, there is an outcome `o`, a value or a run-time error, with `F ⊢ M ⇓ o`. A run-time error can arise only from the failure of `ok_κ` in (E-Gate).  
(b) If `Γ; Δ ⊢_(F·S) M : τ` with `|S| = k ≥ 1` (`Δ` arbitrary), there is an outcome `o`, code or a run-time error, with `F ⊢_k M ⇑ o`.
The derivations so obtained contain no dispatch judgement, and the number of applications of contraction rules in them is at most `w_η(M)` for every `η`.

*Proof.* By induction on `w_η(M)`, simultaneously for (a) and (b) and for all `η`. Consider the form of `M`. For (a), `M` is not a variable or an unquotation (Lemma 6.3 (c)), and not a conditional, operator application, recursive definition, array literal, array operation, `init` or `dispatch` (their typing rules require a classical stage); so one of the evaluation rules listed above under "Rules applicable at a quantum frontier" applies to it. For (b) a building rule applies to every term former except a register, which is not typable at `F·S`. Process the premises of that rule from left to right. The subject of each premise is typed as required (case analysis of Theorem 7.1) and has smaller weight (Corollary 10.3, applied to the derivations already constructed for the earlier premises), so by the induction hypothesis it has a derivation with a value (or code) or an error as outcome. If it is an error, the rule instance ending in that error is the required derivation. If it is a value, it has the shape the rule requires (Theorem 7.1: no stuck outcome), and we proceed to the next premise. When all premises are done, the side condition `ok_κ` of (E-Gate), if any, either holds or yields an error. The bound names required by binder rules can always be chosen (Section 5.7). The last sentence of the theorem follows from the same list of rules and Lemma 10.2. ∎ *(The induction is stated as a scheme; we wrote out the premises rule by rule only for (E-App), (E-Let), (E-InsE), (E-Meas), (B-Abs) and (B-Esc1).)*

*Remark 10.5 (on cost; sketch).* Lemma 10.2 bounds the number of contraction steps by the weight, not the total number of rule applications: the body of a nested quotation is traversed by building each time an enclosing quotation is evaluated, so one node may be visited several times. A bound on all rule applications of the form `w(M)·(w(M) + 1)` can be argued as follows: each rule application consumes the root of its subject; the subjects are subterms of `M` or of one of the *new terms* created by a contraction ((E-App), (E-Let), (E-InsE)); there are at most `w(M)` contractions, and each new term has at most `w(M)` nodes by (W5) and Corollary 10.3. We have not checked this count in detail. Neither bound is in terms of the size of `M`: for `let f1 = λr:qubits. X 0 r in let f2 = λr:qubits. f1 (f1 r) in … let fn = λr:qubits. f(n-1) (f(n-1) r) in fn q`, which is typable at a quantum stage, evaluation appends `2^(n-1)` gates, and the weight is exponential in `n` accordingly.

### Independence of the initial bits

Write `M ≈ M'` if `M` and `M'` are identical except that corresponding registers `reg^(F')(n, g, Ū)` and `reg^(F')(n, g', Ū)` may differ in their initial bits `g`, `g'` (of the same length `n`). Extend `≈` to outcomes: error `≈` error, stuck `≈` stuck.

**Lemma 10.6.** If `M ≈ M'` and `F' ⊢ M ⇓ o` by a derivation without dispatch judgements, then `F' ⊢ M' ⇓ o'` with `o ≈ o'` by a derivation applying the same rules in the same order. Likewise for building.

*Proof.* Induction on the derivation.
- The rules that examine a register are (E-Gate) and (E-Meas). (E-Gate) compares the recorded frontier with `F'`, evaluates `ok_κ(n; ℓ̄)`, which depends on `n` and the indices only, and appends the same gate. (E-Meas) requires only that the value is a register. Neither reads `g`.
- Every other rule, and `match`, is determined by the term former and by the shapes and literals of the values of its premises; `≈` preserves term formers, shapes and all literals outside registers. Operators act on integer and boolean literals, which are equal on both sides; array operations copy and select values, preserving `≈`.
- Substitution preserves `≈`: if `M ≈ M'` and `v ≈ v'` then `M[x := v] ≈ M'[x := v']`. ∎ *(Argued by kind of rule, not rule by rule.)*

### The segment theorem

**Theorem 10.7 (Property P4).** Let `Γ` be `F`-admissible, `mode(F) = C`, `Δ` bounded by `F`, and let `u = init γ. x = g0 in c` be a value with `Γ; Δ ⊢_F u : L` and `disp_C(L)`. (By Theorem 7.1 the subject of every application of (D-Init) in a derivation for a closed typed program satisfies these hypotheses.) Let `γ̂` be new, `F' = Fγ̂`, `n = |g0|`, `r0 = reg^(F')(n, g0, ε)`, and write `L = ∀×γ:Q.▷γ L1`. Let `m ≥ 0` be the number of quote layers at the head of `L1`, and `L2, …, L(m+1)` the types obtained from `L1` by removing them one by one. A *segment for `u`* is a sequence of evaluation derivations as in the definition of Section 9: of `F' ⊢ c[γ := γ̂][x := r0] ⇓ o1`, then, if `o1` is a value `u1 = Λα:W.▶α c1`, of `F' ⊢ c1 ⇓ o2`, and so on, until some `oi` is not such a value.

(S1) *Existence.* There is an outcome `o1`, a value or a run-time error, with `F' ⊢ c[γ := γ̂][x := r0] ⇓ o1`. Whenever a value `ui` of a quote-layer type `Li = ∀α:Q.▷α L(i+1)` has been obtained in this way, `ui = Λα:Q.▶α ci`, rule (D-Quote) applies to it, and there is an outcome `o(i+1)`, a value or a run-time error, with `F' ⊢ ci ⇓ o(i+1)`. Hence there is a segment for `u` all of whose derivations exist; it ends as described in (S2).

(S2) *Every segment.* Let `F' ⊢ c[γ := γ̂][x := r0] ⇓ o1`, `F' ⊢ c1 ⇓ o2`, … be the derivations of any segment for `u`, whether or not it is the one obtained in (S1). Then
- every `oi` is a value `ui` with type `Li` at `F'`, or a run-time error; it is never stuck;
- there are at most `m + 1` derivations;
- none of them contains a dispatch judgement; so no `job` is submitted within them, and nothing is received from the device;
- every register that occurs in them is `r0` with gates appended;
- if no `oi` is a run-time error, there are exactly `m + 1` derivations and the last value is a suspended measurement `meas δ. y = reg^(F')(n, g0, Ū) in c'`; rule (D-Meas) applies to it and submits `job(n, g0, Ū)`.

So a segment ends either in a run-time error or at the measurement of `r0` with gates appended, and in the latter case exactly one circuit is submitted, at its end.

(S3) *The circuit.*  
(i) Independence of the initial bits. Let `g0'` be an array of booleans of length `n`. For every segment for `init γ. x = g0 in c` there is a segment for `init γ. x = g0' in c`, with the same `γ̂`, that applies the same rules in the same order; it ends in a run-time error iff the first one does, and otherwise it submits `job(n, g0', Ū)` with the same list of gates `Ū`.  
(ii) Uniqueness. Any two segments for the same `u` either both end in a run-time error or both end in a measurement with the same list of gates. This rests on Lemma 6.13 and, for the independence of the choice of `γ̂`, on Lemma 6.12 (b); both are **sketches**.
By (i) and (ii), whether the segment ends in a run-time error, and otherwise the list of gates of the circuit, are determined by `c` and `n` alone.

*Proof.* Preliminaries. By steps 1-4 of the (D-Init) case of Theorem 7.1, `Γ'; Δ ⊢_(F') c[γ := γ̂][x := r0] : L1` with `Γ'` `F'`-admissible and `mode(F') = Q`; and `disp_Q(L1)`, hence `disp_Q(Li)` for all `i ≤ m + 1` (Definition 6: a quote layer accepted by `disp_Q` has world `Q` and leaves `disp_Q` for the type under it). If `ui` is a value with `Γ'; Δ ⊢_(F') ui : Li` and `i ≤ m`, then by Lemma 6.3 (a) `ui = Λα:Q.▶α ci`, and by inversion and Lemma 6.7 `Γ'; Δ ⊢_(F') ci : L(i+1)`.

(S1) Theorem 10.4 (a) gives `o1`; if it is a value, it has type `L1` by Theorem 7.1. By the preliminaries Theorem 10.4 (a) applies again to `c1`, and so on; each step removes one layer.

(S2) By Theorem 7.1 (E), applied to each derivation in turn with the typings of the preliminaries, each derivation is typed, `oi` is not stuck, and a value `ui` has type `Li`; so the subject of the next derivation is `ci` with type `L(i+1)`, and after `u(m+1)` there is no further quote layer. No derivation of the segment contains an application of (E-Disp), by the argument in the proof of Theorem 9.2 (3) (its root is typed at the quantum frontier `F'`); hence it contains no dispatch judgement at all, and `job` is a premise of (D-Meas) only. The first subject is `r0`-pure since `c` contains no register (Lemma 6.5 (4)); by Lemma 9.1 everything in the first derivation is `r0`-pure, hence `u1` and `c1`, and so on. If no error occurs, `u(m+1)` has type `L(m+1)`, which is not a quote layer by the choice of `m` and not ground by `disp_Q`; so it is a crossing layer, of world `C` by `disp_Q`, and by Lemma 6.3 (a) `u(m+1) = meas δ. y = reg^(F')(n', g', Ū) in c'`. By `r0`-purity `n' = n` and `g' = g0`. The dispatch judgement for `u(m+1)` at `F'` is therefore an application of (D-Meas).

(S3) (i) `c[γ := γ̂][x := r0] ≈ c[γ := γ̂][x := r0']` for `r0' = reg^(F')(n, g0', ε)`. The derivations of the given segment contain no dispatch judgement by (S2), so Lemma 10.6 applies to the first and gives a derivation for the primed subject with `o1 ≈ o1'`; if these are values `Λα:Q.▶α c1 ≈ Λα:Q.▶α c1'` then `c1 ≈ c1'`, and Lemma 10.6 applies to the next; and so on. Related outcomes are both errors or both values, and related suspended measurements have the same `n` and the same `Ū`. (`init γ. x = g0' in c` has the same type as `u`, so the result is a segment in the sense of the theorem.)  
(ii) The derivations of a segment contain no application of (D-Meas) and choose no new name, so by Lemma 6.13 the outcome of each is determined up to α-equivalence by its subject; `Ū` is a list of gates with integer indices and contains no name; and by Lemma 6.12 (b) it does not depend on the choice of `γ̂` nor on the names of `F`. ∎

**How P4 follows.** The paper's P4 assumes a suspended initialisation typed, as a run-time term, at a classical frontier `F` with a type dispatchable from it: these are the hypotheses of Theorem 10.7, "typed as a run-time term" meaning typed in an `F`-admissible context with `Δ` bounded by `F`. The clauses of P4 rest on different parts of the argument:
- "there is an outcome `o`, a value or a run-time error, with `Fγ̂ ⊢ c[γ := γ̂][x := r0] ⇓ o`, and likewise for the code of each quote layer then opened at `Fγ̂`" is (S1). It rests on Theorem 10.4 (the weight) and Theorem 7.1.
- "the segment ends either in a run-time error or at the measurement of `r0` with gates appended, and in the latter case it submits exactly one circuit", and "the segment receives nothing from the device before it submits the circuit", are (S2). They hold for every segment that occurs in a derivation, and rest on Theorem 7.1, the mode premise of (Dispatch) and Lemma 9.1; they do not use determinism.
- "they do not depend on the values of the initial bits" is (S3) (i), which rests on Lemma 10.6 and does not use determinism.
- "are determined by `c` and the width of the register alone" needs in addition (S3) (ii), which rests on Lemma 6.13 and Lemma 6.12 (b), both sketches.

Existence in (S1) is not by itself the statement that a quantum segment cannot diverge. (S1) provides complete derivations and (S2) describes every complete derivation; that an evaluation of the segment in progress (a partial derivation, Section 7) is always part of a complete one follows from existence only together with determinism (Lemma 6.13, a sketch), and we have not written that argument out.

What P4 does not say: it does not bound the evaluation by the size of the term (Remark 10.5), it says nothing about linearity, and it says nothing about the evaluation after the measurement, which is at a classical frontier and may diverge.

---


## 11. Known weak points

General.

1. **Draft; no mechanisation.** Everything is by hand. No part of the argument has been checked by a proof assistant, and no step relies on running a program. The statements are those the drafts argue for (Section 0).
2. **No proof about the implementation.** The correspondence between the rules of Sections 4-5 and the type checker and evaluators of the implementation is not proved here.
3. **Assumptions on the language.** The proofs are for the calculus of Section 2: pure, with immutable arrays, capture-avoiding substitution, and `dispatch` returning ground data. We have not examined any extension.

Scope of the statements.

4. **Pattern binders.** The cases for patterns other than a variable are written out (typing of patterns in Section 4.3, `match` in Section 5.3, Lemma 6.14, Corollary 6.15, the cases (E-App), (E-Let), (B-Abs) of Theorem 7.1, notes (i), (ii) of Lemma 10.2), but they have received less scrutiny than the single-variable cases. They rest on the paper's convention that the variables of a pattern are pairwise distinct, so that a pattern with a repeated variable is outside the calculus (Section 2.1), and on a reading of the paper that it does not state in this form: `_` and `()` bind nothing.
5. **Complete derivations.** Corollary 7.2, Theorem 8.1 and Theorem 9.2 (P1-P3) quantify over complete derivations and say nothing about an evaluation that does not terminate. Corollary 7.3 and Remark 8.4 extend the typing invariant and P2 to partial derivations; this extension reuses the case analysis of Theorem 7.1 without repeating it and has received less scrutiny, the relation between partial derivations and non-terminating evaluations is not formalised beyond the definition, and P3 is not extended.
6. **The reading of "diverges" in P1.** "Yields a value, yields a run-time error, or diverges" is proved as "every derivation ends in a value or a run-time error". That the absence of a derivation means non-termination depends on the completeness of the enumeration of stuck states (item 10).
7. **Termination** is shown only for quantum segments, as the existence of derivations (Theorem 10.4, Theorem 10.7 (S1)). Evaluation at classical frontiers may diverge; a dispatch as a whole need not terminate. That a quantum segment cannot diverge needs determinism in addition to existence (item 24).
8. **Linearity** of registers is not addressed by any statement here.
9. **Inference of manifests** (Definition 5) and the reconstruction of omitted annotations happen before typing and are outside the proofs.

System and semantics (Sections 2-5).

10. **Enumeration of stuck states (Section 5.6).** The list (s1)-(s6) was obtained by reading the rules; its completeness is not checked otherwise. For untyped terms it includes the cases of a suspended initialisation whose right-hand side is not an array of booleans and of a quotation or crossing whose manifest is not empty.
11. **Our choices (marked †).** The paper does not fix the following, and we chose: (E-Op) evaluates both operands of `||` and `&&`; integers are unbounded and the rounding of `/` and `%` is left open; ascriptions are erased before evaluation; the error conditions of the array operations, in particular the range of `array_split`; a register of width 0 is allowed and `job(0, [], ε)` is submitted; the outcome of (E-Quote), (E-Init), (E-Meas) on a term with a non-empty manifest; the formulation of pattern binding by `match`. The proofs do not depend on the first five. That a generaliser evaluates its body when it is reached is not among our choices: it is rule (E-Gen) of the paper.
12. **The device.** `job` is treated as returning an arbitrary array of `n` booleans. Nothing is proved about the relation between a circuit and its results.
13. **Names (Section 5.7, Lemma 6.12).** The bookkeeping of bound names and the claim that outcomes do not depend on the representatives are a **sketch**: part (a) is quoted as a standard fact, parts (b) and (c) are not written out rule by rule. Theorem 7.1 relies on it at every binder.

Lemmas (Section 6).

14. **Lemma 6.1** is proved by an induction that is not written out rule by rule.
15. **Lemma 6.2 (c′), (d)** are argued briefly; **(not checked in detail)**.
16. **Table 1.** Lemmas 6.4, 6.7, 6.10 and 6.11 are proved by going through the rows of a table of stage-dependent premises, not rule by rule; the proofs of Lemmas 6.4 and 6.11 are a few lines each. If a premise is missing from the table, these proofs have a gap. The table was compiled by reading the rules.
17. **Lemma 6.5 (6)** (cutting the context down to the frontier names) and its use in the (D-Init) and (D-Meas) cases of Theorem 7.1 have received less scrutiny than the rest of Lemma 6.5. The step is needed because the paper asks of a new name only that it occur neither in `F` nor in the dispatched value; with a name distinct from every name in use it would be unnecessary.
18. **Lemma 6.10.** The observation that renaming can create new prefix relations, and that these are harmless, has received less scrutiny than the rest of the proof. The lemma is stated with `Δ[α := β]`; in its only use `α` does not occur in `Δ`.
19. **Lemma 6.13 (determinism)** is a **sketch**.

Theorems.

20. **Theorem 7.1.** The cases (E-If), (E-Op), (E-UnOp), (E-Tuple), (E-Array), (E-Proj), (E-ArrOp) are treated together, and the array operations are not checked one by one. The (B-Cong) cases other than binders are treated together. Well-formedness of the extended contexts and freshness of bound names are assumed by convention in every case rather than verified.
21. **Theorem 9.2 (3) and Lemma 9.1.** Clause (3) is stated per application of (D-Init), over its quantum segment, because the names chosen by sibling dispatches may coincide. Lemma 9.1 is argued by inspection of the rules, by kind of rule; it has received less scrutiny than Theorem 7.1.
22. **Lemma 10.2.** The rows of the table for values were computed one by one. The statement for error outcomes is checked only on the representative rows shown.
23. **Theorem 10.4.** The existence proof states the induction scheme; the premises were written out only for the rules named there.
24. **Theorem 10.7: what depends on determinism.** (S1) (existence) rests on Theorem 10.4; (S2) (the form of every segment) on Theorem 7.1 and Lemma 9.1; (S3) (i) (independence of the initial bits) on Lemma 10.6. Only (S3) (ii) (uniqueness, hence "determined by `c` and `n` alone") and the statement that a segment cannot diverge depend on Lemma 6.13 and, for the independence of the names chosen, on Lemma 6.12 (b); both are sketches.
25. **Remark 10.5.** The quadratic bound on all rule applications is a **sketch** and is not used by any theorem.
26. **Lemma 10.6** is argued by kind of rule, not rule by rule.
