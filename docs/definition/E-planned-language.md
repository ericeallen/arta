# Appendix E The planned language

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-FileCopyrightText: 2024 Sheldon Axler
SPDX-License-Identifier: CC-BY-4.0 AND CC-BY-NC-4.0
-->

*Not normative. This appendix records the plans for extending the language as of December 2026.
The [roadmap](../../ROADMAP.md) gives the current release scope. An item leaves this appendix
when a chapter defines it.*

The Definition publishes after version 0.3.0. Its chapters define more than the early releases
accept. [Chapter 6, §6.6](6-derived-forms.md#66-reasons) defines reasons that were planned for
version 0.5.0 if ready. The chapter's footnotes say where the engine does not yet accept a form.
This appendix lists what the chapters do not yet define: the rest of version 0.4.0's notation, and
what later releases bring.

## E.1 Version 0.4.0: book notation, part 1

The reader takes a book's notation in four ways, and the transcribed books are rewritten in it.
These change the reader and the almanac's notation rows, and Chapter 4 and Appendix B take them in
when they land:

| Written before | Written from 0.4.0 |
|---|---|
| `Let m ∈ ℕ and v : Fin m → V.` | `Let v₁, …, vₘ be vectors in V`. Lists are indexed from 1, as the book indexes them. |
| `![U, W] is a direct sum` | `[U, W] is a direct sum` |
| `![![1, 3], ![2, 5], ![7, 9]]` | the matrix written by rows, on three lines, as below |
| `polynomials (F := K)`, `LinearMap (F := F) W V`, `T - μ • I (V := V)` | `𝒫(K)`, `ℒ(W, V)`, `T - μ • I` |

```text
ℳ(T) = [1 3
        2 5
        7 9]
```

The `Let` sentence in the first row ends with a period because it is quoted from a text written when
statement sentences did ([Chapter 2, §2.3](2-concrete-syntax.md#23-where-a-sentence-begins-and-ends)).

A heading may also use a bounded product ∏. The statement page prints how the heading was read and
every definition it rests on, and a heading whose reading needs a definition outside the books is
refused. The choice of ⟪u, v⟫, as the almanac writes it, or ⟨u, v⟩ remains open for this release.
A check of a statement against a reference statement, `--reference`, is planned for 0.4.0 or 0.4.1.

## E.2 Version 0.5.0: book notation, part 2

**Juxtaposition.** Products are written by juxtaposition, as a book writes λv, 2x and ST. A book
declares what writing two things side by side means:

| Written before | Written from 0.5.0 |
|---|---|
| `S (T v)` | `S T v` |
| `(S ⋅ T) u = S (T u)` | `(S T) u = S (T u)` |
| `T v = μ • v` | `T v = μ v` |
| `v + v = 2 • v` | `v + v = 2 v` |
| `(a ⋅ b) • T = a • (b • T)` | `(a b) T = a (b T)` |

An application takes its arguments first, so `Re z ^ 2` means (Re z)², and the page shows the
parentheses. It shows every sign that the author typed: as itself, as its symbol, or as a place
(raised, lowered, or above or below a sign), as `^` shows as the raised exponent. A juxtaposition
that two of a book's declarations would read differently is refused.

**Books as data.** A book defines its own notions in its own formulation, and the engine has no
particular book or library built in. What the engine at private commit e739a5fbb knows of Axler's
book, such as the three nouns of Appendix B's footnote, moves into that book's pinned data.

**Sentence forms, if ready.** The roadmap plans two groups of sentence forms for 0.5.0 if they are
ready, and otherwise for 0.6.0: reasons given by recall, restatement, inspection and definition;
and inline links, aims and proof endings. Chapter 6 already defines the reasons by recall,
restatement and inspection ([Chapter 6, §6.6](6-derived-forms.md#66-reasons)), the aims `We need to
show` and `To prove that` ([Chapter 6, §6.13](6-derived-forms.md#613-parts-and-frames)) and the
endings of [Chapter 6, §6.5](6-derived-forms.md#65-endings). Of the forms it does not define
([Chapter 6, §6.14](6-derived-forms.md#614-forms-not-defined-here)), these groups bring:

- the reason `By definition`;
- naming an intermediate link of a chain, and a link's `since ψ`;
- a claim's `, taking x = t`, and a consequence after a claim, as in `S, which implies that q`;
- the part ending `q, proving that (a) implies (b)`; and
- the frame `It remains to show`.

## E.3 Version 0.6.0: complete

**Sentence forms.** The remaining sentence forms that the roadmap plans:

- grouped binders, choices and witnesses: other binder predicates in `Let`, such as `Let U ⊆ V`; an
  untyped `Choose`; and a range after a claim, as in `⟪u, 0⟫ = 0 for every u ∈ U`;
- cases, arithmetic and substitution: operations on inequalities, `Now suppose` as a new case, and
  `Substituting e for x`; and
- definitions by action or by property, stated motives, and proof replay, `Similarly`.

**Words and symbols.** Formulas are written as the book writes them:

| Written before | Written from 0.6.0 |
|---|---|
| `∀ v, v + z = v` | `for all v ∈ V, v + z = v` |
| `∃ w : V, v + w = 0` | `there exists w ∈ V such that v + w = 0` |
| `sum_space ![U, W] = Set.univ` | `U + W = V` |
| `‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖` | `\|⟪u, v⟫\| ≤ ‖u‖ ‖v‖` |
| `if j = k then 1 else 0` | `cases { 1 if j = k; 0 otherwise }` |

The universal `for all v ∈ V,` is read already at e739a5fbb; the existential words are not.

**Books.** The reader parses a book's definitions, and the round trip verifies their Arta text,
which the 0.4.0 statement page prints beside the kernel's form of each definition, labeled
unverified. The earlier Arta books already write a definition as an item with a heading, a preamble
and a defining sentence. This example is adapted from Chapter 5 of Sheldon Axler's *Linear Algebra
Done Right* (2024), as transcribed at commit e739a5fbb, when each statement sentence still ended with
a period:

```text
Definition 5.52 eigenspace (eigenspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Define E(μ, T) = {v : V | T v = μ • v}.
```

Every book is rewritten in the new notation, and a form that will never be admitted is refused by
name.

## E.4 After 0.6.0, and not planned

**For the books that write them, after 0.6.0.** Cases of an expression, `We consider the cases of
e`, also after an unfolding, `Unfolding f, we consider the cases of e`; cases on how a value was
computed, `We consider how f x was computed`; inversion, `We consider how h was derived`; and
simultaneous induction, `We prove the following simultaneously, by induction on h`. Chapter 6
already defines arms shared by every case, `In each case, {p̄}`, and a named case, `Case p, and call
this h` ([Chapter 6, §6.12](6-derived-forms.md#612-cases-and-induction)). Engine support for
these two is deferred until they are needed in proofs about Arta's own semantics.

**Not admitted until a book writes them.** `Without loss of generality, suppose p`, whose block form
is specified; induction along a relation, `We use induction on x along r := j`; and coinduction,
`We use coinduction with R := j`.

**Refused for good.** Modifiers and attributes on a heading, such as `private Theorem`; universe
binders on a heading, such as `Theorem ranked.{u}`; and a name for a proof, `Define h = j`, for
which Arta has a claim with `, and call this h`.

As of December 2026, version 0.7.0 was the target for proofs about the reading relation and for
certificates of a statement's reading checked by a proved checker.

## E.5 Notes on the plan

The release numbers in [Appendix E, §E.2](#e2-version-050-book-notation-part-2) and
[Appendix E, §E.3](#e3-version-060-complete) are targets from the December 2026 plan.
[Appendix E, §E.4](#e4-after-060-and-not-planned) lists forms considered for later. The symbol ∃!,
which the reader at e739a5fbb refuses in a formula, has no release target in that plan.
