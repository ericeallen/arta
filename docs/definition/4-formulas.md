# 4 Static semantics of formulas

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. This chapter is not yet mechanized. The metatheory does not define how a formula is
read: it takes the reader as a parameter and assumes one contract of it, H6. The clauses quoted
in [Chapter 4, §4.2](#42-what-h6-promises) are printed from the private metatheory at commit 59b079d45, as Appendices C and
D print them, with line breaks added; the rest of the chapter is written by hand. How the reader
parses a formula, and which notation rows, precedences and instances it applies, are not yet
part of this Definition.*

A sentence writes formulas, and the rules of Chapter 5 work with host terms. Reading connects the
two. Every written formula reaches a derivation through a reading premise (Figure 5.1), which
records the answer of one function, the reader, and nothing else about how the formula was read.
*The Definition of Standard ML* gives the static semantics of its phrases by inference rules. For
Arta's formulas this edition gives a contract instead: it fixes what every reading must satisfy,
not which reading a formula has. This chapter states that contract, H6, says what rests on it, and
lists what it leaves out.

## 4.1 Reading

The reading judgment

```text
Σ; U; Γ ⊢ read[mode](input, E) = e
```

says that reading input in the given mode, in the context Γ, at the expected type E, yields the
host term e. E is some A, when the reading must have type A, or none. The three rules of Figure
5.1 define the judgment. A supplied input reads as itself when the checker types it, at A when E
is some A. A written input s reads as e when its parse tree is admissible in the mode and the
reader answers e:

```text
read(Σ; U; L.reader; L.names; Γ; s, E) = some e
```

The reader takes the signature, the universe context, the language's reader state, the names open
at the input, the context, the text and the expected type, and it returns a term or nothing. The
reader state carries the library's elaboration state, and the metatheory leaves its type abstract,
as it does the type of the open names. Two things follow from the reader's being a function. A
text has at most one reading in a given context at a given expected type, although it may read
otherwise elsewhere: `0` can read as a natural number at ℕ and as a vector at a vector space's
carrier. And a formula that the reader cannot read gives no reading premise, so no rule that reads
it applies.

Every reading premise of Chapter 5 has one of two modes. Stated mode reads what a sentence
asserts, and raw mode reads the terms of a justification:

| Rule | Input | Mode | Expected type |
|---|---|---|---|
| Have, Show, Suffices, Suppose | the claim | stated | Prop |
| Let | the domain | stated | none |
| Choose | the domain, then the property in Γ, x : A | stated | none, then Prop |
| Take | the witness | stated | the domain that the goal exposes |
| LetDef | the definiens | stated | none |
| Cases | each parameter | stated | its type, at the earlier parameters' readings |
| J-Term | the term | raw | the obligation's formula |
| A-Term, A-ComponentTerm | the argument or component | raw | its domain or field type |
| J-Closer | each bracketed input | raw | none |

The readings of Cases and J-Closer are premises of the instances those rules name, CasesInstance
and CloserInstance (Appendix D).

## 4.2 What H6 promises

H6 is the part of the host contract (Appendix C) that concerns reading. Its clauses belong to the
source judgments, the checker's typing and conversion, so the typing they speak of is the
checker's. The source judgments supply the reader, two clauses about it, and the stated check:

```text
ReaderState   Type
OpenNames   Type
read   Signature → Nat → ReaderState → OpenNames → Telescope → String → Option Term → Option Term
H6_expected   ∀ (Σ : Signature) (U : Nat) (L : ReaderState) (N : OpenNames) (Γ : Telescope) (s :
    String) (A e : Term), read(Σ; U; L; N; Γ; s, some A) = some e → Σ; U; Γ ⊢ e : A
H6_infer   ∀ (Σ : Signature) (U : Nat) (L : ReaderState) (N : OpenNames) (Γ : Telescope) (s :
    String) (e : Term), read(Σ; U; L; N; Γ; s, none) = some e → ∃ (A : Term), Σ; U; Γ ⊢ e : A
statedTree   Signature → OpenNames → Telescope → String → Prop
```

The full contract, FullJudgments, adds a clause on proof arguments:

```text
nonInstanceProofArgument   Term → Term → Term → Prop
H6_proofArgument   ∀ (Σ : Signature) (N : OpenNames) (Γ : Telescope) (s : String) (U : Nat) (L :
    ReaderState) (expected : Option Term) (e p P : Term), statedTree(Σ; N; Γ; s) → read(Σ; U; L; N;
    Γ; s, expected) = some e → nonInstanceProofArgument e p P → ∃ (h : Name), p = h ∧ (∃ entry ∈ Γ,
    entry.name = h ∧ entry.type = P ∧ entry.value = none ∧ (Σ; U; Γ ⊢ P : Prop) ∧ h free in e)
```

The language supplies the raw check and one obligation that relates it to statedTree:

```text
-- The language supplies the raw parse-tree test on a written input.
raw : Signature → Telescope → String → Prop
-- Every stated parse tree is also raw.
stated_raw : ∀ (Σ : Signature) (Γ : Telescope) (s : String), statedTree(Σ; names; Γ; s) → raw(Σ;
    Γ; s)
```

For a written input s read in a context Γ, the clauses promise three things: (*i*) a reading at an
expected type A has type A (H6_expected); (*ii*) a reading with no expected type has some type
(H6_infer); and (*iii*), in the full contract, a proof argument of a stated reading outside
instance-implicit positions is a fact of Γ, whose formula is exactly the argument's type, and it
occurs free in the reading (H6_proofArgument).[^proof-arguments]

Clause (*iii*) concerns operations that take a proof. If the reading of x / y takes a proof of
y ≠ 0, as an operation defined only for a nonzero divisor would, the clause requires that proof
to be a fact of Γ stating exactly y ≠ 0, so the meaning of a stated formula never rests on a
proof the context lacks. In a well-formed signature, Sound carries the checker's typing to the
verifier. From there the theorem H6_wf adds that a successful reading has a well-formed context
and that its expected type, if it has one, has a sort (Appendix C, Reading and setup).

**Admissibility.** Rd-written also requires the text's parse tree to be admissible, by statedTree
in stated mode and by raw in raw mode. The source judgments supply statedTree, the language
supplies raw, and the language must ensure that every stated tree is raw. Appendix C describes
what the two checks are for: raw admits only declared node kinds and identifiers that are bound in
the input, local to Γ, or resolved through the open names to a constant of Σ that is not an
eliminator, and stated further excludes facts, results and references. Neither admits an
identifier that begins with `_root_.`.[^admissible] The metatheory defines neither check; both are
parameters of the model.

**What rests on H6.** Of these clauses, the proofs of Chapter 9 use only H6_expected, through every
reading at an expected type. A reading at no expected type is typed instead by a premise of its
own rule: typeDomain in Let and Choose, and typed in LetDef. The exception is the bracketed
readings of a closer call, whose only role is to fix what the closer may use, so no proof needs
their types. No theorem of Chapter 9 depends on H6_infer, H6_proofArgument, statedTree, raw or
stated_raw.

## 4.3 What H6 does not promise

H6 is silent on everything else about a reading. In particular it does not promise:

1. **Fidelity:** that the reading is the one the author meant. A formula read with an unintended
   coercion, instance or grouping still meets H6 if it has the expected type. Statement fidelity
   lies outside every rule of this Definition, and Chapter 8 says what `arta check` leaves to a
   person.
2. **Unambiguity:** that a text a person could read two ways is refused. The reader returns one
   reading or none, and H6 does not say how it chose among the parses and instances the text
   admits.[^ambiguity]
3. **Notation:** which notation rows, precedences and coercions apply. The reader state is opaque
   to the metatheory, so H6 constrains the reader's answers, whatever rows produced them.
4. **Completeness:** that a formula a person can read has a reading. A reader that refuses more
   meets H6 as well, and a sentence whose formula it refuses has no derivation.
5. **A particular type:** H6_infer gives a reading with no expected type some type, not the type an
   author has in mind, and a rule that needs that type states it as a premise.
6. **Instance arguments:** H6_proofArgument says nothing of instance-implicit arguments. Appendix C
   requires the reader to resolve them from the instances the library offers, and the reader
   enforces that clause separately; the metatheory does not state it.
7. **Raw proofs:** H6_proofArgument covers stated readings only. A raw reading may contain any
   proof the checker types. Whether it uses the facts its sentence cites is a question for the
   reason (Figure 5.2), decided by credit, not by the reader.
8. **The parse-tree checks:** what statedTree and raw admit. Appendix C states their purpose in
   prose, but the metatheory leaves both as parameters.

Only the first limit is beyond any contract on the reader, since fidelity compares a formal object
with a person's understanding; Chapter 8 returns to it. The others are limits of this edition. A
stronger contract, or a reader defined by rules, would remove them, and the rules of Chapter 5
consult the reader only through Figure 5.1.

## 4.4 Notation rows

A library or a book gives the reader its notation as rows: table entries, each pairing a pattern
with the term it stands for, which the reader interprets as data and never runs. Appendix B
tabulates the rows of the almanac's chunks, generated from the almanac. In the model the rows
belong to the reader state, which H6 leaves abstract, so this edition fixes neither what a row may
declare nor how the reader combines rows, precedences and instances to read a formula. Those rules
are not yet mechanized. Until they are, a book's notation means what the reader makes of it,
constrained only by the contract of [Chapter 4, §4.2](#42-what-h6-promises).

[^proof-arguments]: Known nonconformance: Arta Lean's book reader can supply such a proof itself.
    With the chunk `Functions`, for i : Fin n, it accepts
    `(Arta.Almanac.Functions.Fin.cast (i := i) : Fin n) = i`, which takes a proof of n = n, though
    no fact states that.

[^admissible]: Known nonconformance: Arta Lean's book reader accepts a fact or a result in the term
    of a local definition, in a witness of `Take`, in the domain of a `Let` and in the property of a
    `Choose`. The manuscript reader refuses all four. The book reader also binds a name that nothing
    declares when a claim begins with If: in `If y < 3, then y ≤ 2`, y stands for every natural
    number. It also binds such a name in a statement whose conclusion has parts, if the project's
    lakefile turns on Lean's option `autoImplicit`. In a justification it accepts an eliminator, as
    in `:= Eq.rec rfl ‹a = b›`. In a term and in a claim it accepts a name that begins with
    `_root_.`. The manuscript reader accepts there the recursor or `casesOn` of a type of the
    theorem's interface, such as `Nat.casesOn`, unless the interface declares it for the reader's
    own inductions.

[^ambiguity]: The engine's reader refuses a formula that has two complete readings and asks for
    parentheses. This edition does not yet require that refusal, so here the Definition is weaker
    than the engine.
