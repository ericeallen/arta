# 3 Abstract syntax

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The grammar of this chapter is printed from the private metatheory at commit
3736ceef6. It follows `syntax.md`, which prints the inductive types of `Syntax.lean` that a core
proof reaches and the rule and host constants. The sentence above each grammar and the
notes quoted in [Chapter 3, §3.1](#31-conventions) are printed with it; the comments are not. Books and modules have no
abstract syntax in the metatheory yet, and [Chapter 3, §3.7](#37-books-and-modules) is not yet mechanized.*

The abstract syntax is the language of core proofs: the trees that the translation of Chapter 6
produces and the rules of Chapter 5 judge. It records only what the rules consult: ten sentence
forms, the reasons and justifications inside them, and the inputs that hold their formulas. A
formula is kept unread, as its text or as a host term, because what it means depends on the
context where it stands, and reading it is a premise of the rules (Figure 5.1).

## 3.1 Conventions

The printed grammar carries these notes:

> Each group of productions gives the types of its metavariables below the alternatives. Braces
> enclose a proof block or a list of branches. The brackets in κ[ts] belong to the closer syntax.
> A core let-definition names its equation explicitly. In Cases the for-list may be empty. The
> side field is some J or none; when it is none the stored reason R is unused.
>
> In the abstract syntax, fact references are names, and any application head with explicit
> arguments may appear as an application justification. Surface forms, reference resolution and
> parser conventions belong to the surface language rather than the abstract syntax.
>
> Have and Suppose bind h in the continuation. Choose binds x there and in its property, and h in
> the continuation. Let binds x in its continuation, where a let-definition also binds its
> equation label. Split binds each label in the following parts, and each case arm binds its own
> names.

The rest of the Definition follows these metavariables. A prime or a subscript makes another
metavariable of the same class, so φ′ and φ₁ are formulas and p₂ is a proof, and a bar marks a
sequence, as s̄ marks the sentences of a block. Names are x, y, h and k, with h and k for facts;
r names a result, f a data constant, E an eliminator and κ a closer. Among inputs, φ is read as a
proposition, A as a domain, and a and t as other terms. The rules of Chapter 5 sometimes name an
input by its role, as domain in Let and Choose, and keep A for the term it reads as; there a also
ranges over arguments. In surface forms (Chapter 6), φ and ψ are formulas, and t, τ and S are
written terms. Host terms (Appendix D, Term) are e, d, F and G, with G for a goal.

## 3.2 Proofs

A core proof p consists of the ten sentence forms below.

```text
Proof ::= have^m R h : φ by J · p
        | show R φ by J
        | suffices R φ by J · p
        | let x : A · p
        | suppose h : φ · p
        | choose R x : A, h : φ by J · p
        | take a · p
        | let x = a naming equation h · p
        | split {parts}
        | cases xs for vs via E bs (reason R, side sideJ) {arms}

  m : HaveMode
  R : Reason
  h x E : Name
  φ A a : Input
  J : JustificationForm
  p : Proof
  parts : List (SplitPart Proof)
  xs vs : List Name
  bs : List Input
  sideJ : Option JustificationForm
  arms : List (CaseArm Proof)
```

The mode m determines what the continuation must use.

```text
HaveMode ::= arg
           | restate
           | remark
```

A split part binds its label in the following parts and proves the corresponding field. A label may
be a phrase, as in `(additivity in the first slot)`.

```text
SplitPart P ::= label : proof

  P : Type
  label : Name
  proof : P
```

A case arm names its case and binds the listed names in its proof, in order.

```text
CaseArm P ::= caseName binders · proof

  P : Type
  caseName : Name
  binders : List Name
  proof : P
```

**Comments.**

**A proof ends in Show, Split or Cases.** Seven forms carry a continuation p, the rest of the
proof after the sentence. The other three end a proof: Show proves the goal outright, and Split
and Cases prove it through their parts and arms, each of which holds a proof of its own. A core
proof is therefore a sequence of sentences nested to the right that ends in one of those three
forms, and so is the translation of every block of a book (Chapter 6).

**Fresh names.** A name in scope is not bound again, by any sentence of a statement, of a
`Throughout` or of a proof. In a proof, every form that binds a name requires it to be fresh for the
context: Have, Suppose, Let, Choose and LetDef by a premise (Figures 5.5 and 5.6), and Split and
Cases through their instances (Appendix D). The grammar admits a proof that binds a name already in
scope, but such a proof has no derivation, so no accepted proof shadows a name. A statement's
preamble builds the context in which its proof starts
([Chapter 7, §7.2](7-books-and-modules.md#72-headings-and-statements)), so there too each name is
fresh for the binders before it. The names of one sentence are distinct: `Let x ∈ ℝ and x > 0` would
bind x twice, and `Let x ∈ ℝ be such that x > 0` binds it once.

A binder inside a formula, such as a quantifier, a sum or a function, binds its name for that formula
alone. So it may take the name of a variable that an earlier sentence bound: after `Let n ∈ ℕ`,
`Then ∃ n : ℕ, φ` speaks of a new n. Two things are refused, since a reader could take the one for
the other. Within one sentence, no binder takes a name in whose scope it stands, as in
`∀ k : ℕ, (∀ k : ℕ, φ) → ψ`. And the index of a sum or a product is not a name in scope that comes
again after its body with no bracket closed between, as i does in `∑ i, x i + y i`, which is
(∑ i, x i) + y i.

While a value aₙ is in scope, no sentence and no binder inside a formula binds a value n: aₙ is one
name, and would only seem to depend on n. The same holds for a value written a_n. The rule does not
concern facts. So `Let n ∈ ℕ` may follow a fact named claim_n, and a fact may be named n beside
aₙ.[^fact-names]
An induction on the variable n, or an analysis of its cases, goes on with that name, in `Case n + 1`
as in a strong induction: n is what the text speaks of throughout.

**Bounds.** What a name ranges over, S in `Let x ∈ S` or in `Choose x ∈ S such that φ`, is read
before the name is bound, so it cannot refer to it. A formula's quantifiers follow the same rule: in
`∃ x ≥ t, φ` the term t does not see x. Nor does it name an earlier x. A condition after `such that`
speaks of the new name, and is read after it.

**Cases.** In cases xs for vs via E bs, the targets xs are the variables the eliminator E
analyzes, the for-list vs holds the variables generalized with them, and bs are E's parameters as
written. The reason R and the justification sideJ discharge E's side premise when it has one, as
Figure 5.7 requires.

## 3.3 Reasons and citations

A reason R records its connective, the named facts and the citations.

```text
Reason ::= (word; facts; citations)

  word : Word
  facts : List Name
  citations : List Citation
```

The connective tells whether the step must use some preceding fact.

```text
Word ::= plain
       | hence
```

A citation names a library result, a data constant, or a local definition.

```text
Citation ::= result r
           | data f
           | definition x

  r f x : Name
```

**Comments.**

**A reason is computed, then checked.** No text writes a reason as a triple. Chapter 6 computes R
from a sentence's leading words and citations ([Chapter 6, §6.3](6-derived-forms.md#63-claims)), and Chapter 5 checks it against the term the
obligation assembles, by Language.met (Appendix D). The word hence requires that term to use some
local fact, and plain requires nothing.

**Facts by name, the rest by citation.** A reason names the local facts it relies on in facts. Its
citations name what is not a local fact: a result, a proposition declared in Σ; a data constant;
or a local definition. Figure 5.2 says when each is met.

## 3.4 Inputs

Supplied readings are deliberately distinct from written parse trees.

```text
Input ::= written s
        | supplied e

  s : String
  e : Term
```

**Comments.**

**Written and supplied.** A written input holds a formula as the book writes it, the string s,
and only a reading premise interprets it (Chapter 4). A supplied input holds a host term e that a
translation computes, such as the domain that `Let x ∈ S` takes from the goal, and Chapter 6
writes it ⌈e⌉. A supplied input has no text, so no parse-tree check applies to it, and the rules
check its type and nothing else (Figure 5.1).

**What the abstract syntax leaves out.** References are resolved by the translation: `this`, ‹φ›
and a result's number become names ([Chapter 6, §6.1](6-derived-forms.md#61-conventions)). The surface also decides which applications are
application justifications ([Chapter 6, §6.2](6-derived-forms.md#62-justifications)); the abstract syntax admits every one.

## 3.5 Justifications

An obligation accepts a justification j or a proof block {p}.

```text
JustificationForm ::= j
                    | {p}

  j : Justification
  p : Proof
```

A justification j supplies a term, an application, a tuple or a closer call.

```text
Justification ::= t
                | c as
                | ⟨bs⟩
                | κ[ts]

  t : Input
  c : Head
  as : List Argument
  bs : List Component
  κ : Name
  ts : List Input
```

An application head c is a local fact or a library result at a universe instance.

```text
Head ::= h
       | r.⟨us⟩

  h r : Name
  us : List Level
```

An application argument a is a term, a data hole or a closer call.

```text
Argument ::= t
           | _
           | κ[ts]

  t : Input
  κ : Name
  ts : List Input
```

A tuple component b is a term or a justification.

```text
Component ::= t
            | j

  t : Input
  j : Justification
```

**Comments.**

**Four justifications, or a block.** An obligation (Figure 5.2) is discharged by a justification
or by a block {p}, a whole proof of its formula. A justification is a term t, an application c as
of a head to explicit arguments, a tuple ⟨bs⟩, or a closer call κ[ts], which asks the closer κ for
a term and bounds what that term may use by the readings of ts (Figure 5.3). An argument may in
turn be a closer call, and a component any justification.

**The head is a proof.** A head is a local fact h or a result r, never a data constant, and
ApplicationInstance (Appendix D) further excludes an eliminator. A result carries its universe
instance us, as a constant does in a host term. An application with any other head, such as a
data constant, can be written only as a term, which J-Term reads.

## 3.6 Rule and host constants

These are the values of `Builtin.type` at a symbolic universe u. At a use site with U universe
parameters, u may use any of those parameters. The host syntax erases binder names and
visibility. Fresh names display dependencies, and the types include every argument. The rule
constants take the goal as written, except that Split and Take use the form exposed by weak-head
reduction. In prose, ¬φ abbreviates Not φ and x = d abbreviates Eq A x d.

```text
note : Π φ : Prop · Π G : Prop · φ → (φ → G) → G
suffices : Π φ : Prop · Π G : Prop · (φ → G) → φ → G
choose.⟨u⟩ : Π A : Sort u · Π P : A → Prop · Π G : Prop · Exists.⟨u⟩ A P → (Π x : A · P x → G) →
    G
take.⟨u⟩ : Π A : Sort u · Π P : A → Prop · Π x : A · P x → Exists.⟨u⟩ A P
Exists.⟨u⟩ : Π A : Sort u · (A → Prop) → Prop
Not : Prop → Prop
False : Prop
Eq.⟨u⟩ : Π A : Sort u · A → A → Prop
Eq.refl.⟨u⟩ : Π A : Sort u · Π x : A · Eq.⟨u⟩ A x x
```

**Comments.**

**Declared, not built in.** These constants are names in the signature, not term formers. Setup
requires Σ to declare each of them at the type printed here, at every universe level in scope
(Appendix C), and the library must ensure that the four rule constants belong to Σ₀ (Appendix C,
Scope notes). So an assembled term stays inside the host's term language (Appendix D, Term), and
the verifier checks it as it checks any term. The conclusions of Chapter 5 show where each
constant occurs, and no rule uses Not or False.

## 3.7 Books and modules

*Not yet mechanized.* The metatheory's abstract syntax ends at a proof. A book also has headings,
statements, definitions, structures and citations between its results, and none of these has an
abstract syntax in the metatheory. Chapter 7 defines them on the concrete syntax of Chapter 2. It
also says how a book's results become the signature Σ of Chapter 5, and how a theorem's statement
gives its proof's goal and starting context.

[^fact-names]: Known nonconformance: Arta Lean's manuscript reader does not tell a fact's name from
    a value's. So it refuses `Let v ∈ V` after a fact named claim_v, and a fact named n beside wₙ.
