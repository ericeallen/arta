# Arta

Arta is a proof expression language designed for Lean 4 in which the proof is the prose. A proof is a sequence of sentences of the kind found in a textbook, each sentence that makes a claim carries a justification, and a checker assembles one proof term from the sentences and has Lean's kernel check it. The words of a sentence that speak about the proof are checked as well: its connective and its citations form its reason, a claim that every cited fact occurs in the term that justifies the sentence.

Author: Eric Allen.

## The prototype and the engine

<!-- BEGIN ARTA STATUS -->
**v0.2.0** · The measured engine has no `arta check` yet. [Engine status](STATUS.md)
<!-- END ARTA STATUS -->

This repository holds two implementations of Arta. The prototype, in `checker/`, reads written proofs: it checks the eleven examples below and new proofs of the same theorems, written in the sentence forms it implements and against the fixed context it gives each theorem, as [its README](checker/README.md#check-a-manuscript) describes. Until a release says otherwise, it is the checker to use. The engine, in `engine/`, will implement Arta in full. Its source is published here as work on it lands, and its milestones are tagged releases on the dates in the [roadmap](ROADMAP.md). It does not yet read written proofs. The [status page](STATUS.md), generated from the engine's regression results at the published commit, says which promised features the engine checks.

| | Prototype | Engine |
| --- | --- | --- |
| Where it lives | [`checker/`](checker/README.md), with `examples/`, `semantics/` and `metatheory/` | [`engine/`](engine/README.md) |
| What it checks | A written proof of one of the eleven theorems, in the sentence forms it implements: that its heading states the theorem, that Lean's kernel accepts the assembled term, and that the sentences, with their reasons, reconstruct it | No written proof yet. The [status page](STATUS.md) lists each promised feature and the release planned for it. |
| How to run it | [Build it and check a proof](checker/README.md) | [Build it](engine/README.md#build) |
| What it trusts | Lean 4.33.0 and its kernel, nine libraries pinned by revision, and its own reader library and correspondence package, as [How the examples were checked](#how-the-examples-were-checked) states | Lean's kernel at the release that `engine/lean-toolchain` pins, the inputs its build pins by digest, and its trusted runtime, as [its README](engine/README.md#what-the-engine-trusts) states |

The prototype stays as v0.1.0 published it unless a release says otherwise, and the status page says when it was last replayed.

## A proof in Arta

Theorem 1.30 of Axler's *Linear Algebra Done Right*, fourth edition, as the checker read it. Each sentence's
justification, a Lean term, is left out here. The [rendered page](examples/zero_smul/rendered.html) shows each
one behind a mark in the margin, and [`proof.arta.lean`](examples/zero_smul/proof.arta.lean) is the full text that
was checked.

```
Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0.
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                = 0 • v + 0 • v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
  Hence 0 = 0 • v, as desired
```

The [eleven examples](examples/README.md) are proofs from a transcription of the book: nine of its numbered results,
Bessel's inequality among them, and two auxiliary results that the transcription proves in the book's setting.

## What is here

- [`examples/`](examples/README.md): the eleven proofs. Each folder holds the original listing, the checked text,
  its rendered page and both checker records.
- [`checker/`](checker/README.md): the prototype checker that checked them. `./arta-check <proof-file>
  <theorem-name>` checks a new proof of any of the eleven theorems. Its README gives build instructions and a second
  proof of Theorem 6.28.
- [`semantics/`](semantics/README.md): *The Core Semantics of Arta*, which states the rules of the core calculus into
  which Arta's sentences elaborate and explains them on a proof of Bessel's inequality. A citation asserts use and excludes nothing; the one upper bound on what a justification uses holds at a call to a declared closer. Its rules, host
  assumptions and grammar are not typeset by hand: they are printed from the Lean definitions in `metatheory/`, and the
  document quotes the printed pages verbatim. The metatheory's build fails if its printed pages ever differ from the
  definitions; where the Lean's representation differs from the document's notation, the pages say how.
- [`metatheory/`](metatheory/README.md): a Lean 4 development that proves two theorems about the calculus: soundness,
  that the term assembled from a derivation has the type of its goal, and the outline theorem, that each sentence and
  obligation of a proof corresponds to a subterm of that term, typed at its claim, with every reason met and every
  closer's term within what its call permits. Both are proved for an abstract typed theory whose properties are
  hypotheses, the host assumptions in the appendix of the semantics document. Some of those assumptions are still
  open, and [the metatheory's README](metatheory/README.md#host-assumptions-still-open) lists them. A paper with the
  exposition of the theorems follows.
- [`engine/`](engine/README.md): the source of the engine that will implement Arta in full, updated at each
  publication. Its README says how to build it and what it trusts.
- [`STATUS.md`](STATUS.md), [`ROADMAP.md`](ROADMAP.md) and [`CHANGELOG.md`](CHANGELOG.md): what the engine checks
  today, generated from its regression results; the planned releases, with their dates and criteria; and what each
  publication changed.

## Coming next: textbook notation

The prototype in this repository reads formulas in the notation of Lean and Mathlib. The engine that will
implement Arta in full reads them with a fixed reader of its own, and its notation follows the textbook more
closely. The forms below are adopted for the engine. The prototype does not read them, and none of them has been
checked. The [roadmap](ROADMAP.md) gives the release planned for each, and the [status page](STATUS.md) says which the
engine checks.

**Products by juxtaposition.** A book can declare that writing two things side by side means scalar
multiplication, multiplication of scalars, or the product of linear maps, as Axler writes λv, 2x and ST:

| Today | In the engine |
| --- | --- |
| `S (T v)` | `S T v` |
| `(S ⋅ T) u = S (T u)` | `(S T) u = S (T u)` |
| `T v = μ • v` | `T v = μ v` |
| `v + v = 2 • v` | `v + v = 2 v` |
| `(a ⋅ b) • T = a • (b • T)` | `(a b) T = a (b T)` |

An application still takes its arguments first, so `Re z ^ 2` keeps its meaning, (Re z)², and the rendered page
shows the parentheses. A juxtaposition that two of the book's declarations would read differently is refused.

**Indices as in the book.** A list is indexed by the range the book uses, from 1 for Axler's lists. The heading
of 2.19, the linear dependence lemma, opens today with

```
Let m ∈ ℕ and v : Fin m → V.
```

and in the engine with

```
Let v₁, …, vₘ be vectors in V.
```

where vₖ is the k-th vector.

**Lists and matrices.** Lists are written in square brackets, so the heading of 1.46 reads
`([U, W] is a direct sum) ↔ U ∩ W = {0}` in place of `(![U, W] is a direct sum) ↔ …`. Matrices are written by rows,
with a column one entry per line. The matrix of Axler's Example 3.32, which in today's notation would be
`![![1, 3], ![2, 5], ![7, 9]]`, becomes

```
ℳ(T) = [1 3
        2 5
        7 9]
```

**Fewer Lean spellings.** Lean's named arguments give way to the book's notation: `polynomials (F := K)` becomes
`𝒫(K)`, `LinearMap (F := F) W V` becomes `ℒ(W, V)`, and `T - μ • I (V := V)` becomes `T - μ I`.

**Words and symbols as in the book.** Quantifiers are written in words with their domains, the absolute value of a
scalar takes single bars, and a case split is written as a brace:

| Today | In the engine |
| --- | --- |
| `∀ v, v + z = v` | `for all v ∈ V, v + z = v` |
| `∃ w : V, v + w = 0` | `there exists w ∈ V such that v + w = 0` |
| `sum_space ![U, W] = Set.univ` | `U + W = V` |
| `‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖` | `\|⟪u, v⟫\| ≤ ‖u‖ ‖v‖` |
| `if j = k then 1 else 0` | `cases { 1 if j = k; 0 otherwise }` |

## How the examples were checked

The examples were checked by that prototype, at commit `f15b2924` of the checker, which implements the rules that the semantics document prints. It is the audited checker with its names changed: its proof records match the audited checker's once names, commit and core-revision identifiers, and measured times are mapped, and a replay of 256,968 altered proofs changed no verdict and no diagnostic. It reads Arta with a fixed reader: a book cannot add syntax, macros or elaborators of its own, and the prototype refuses any proof that relies on them. Check only books whose Lean code you would build, since that code runs during checking as it does under `lake build` and a hostile book can use it to defeat the checks meant to catch mistakes in an honest book. It checks proofs of the eleven indexed theorems against fixed, hash-verified chapters and per-theorem reviewed interfaces, and it refuses headings from anywhere else before reading anything. What it trusts is stated exactly: the Lean 4.33.0 toolchain and its kernel, the nine libraries pinned by revision in its manifest (Mathlib among them), and its own reader library and correspondence package (`artaSemantics` in `checker/correspondence/`) at that commit. A bug in any of these is outside what the checker can detect. Each published `proof.arta.lean` was read as bytes and checked, and Lean's kernel accepted the complete term. An independent check reconstructs the term from the parsed tree and compares it with that declaration, and for each proof a copy with a changed heading and a copy with a changed body were refused. Adversarial testing by two adversaries and a separate audit, run on models from three developers, found no proof that the prototype accepts and the rules refuse. The prototype implements only part of the full sentence language, and it has known limits, each of which only refuses: a heading must divide the theorem's parameters between its opening sentences and its conclusion as the published heading does; `Take x = a` requires the nearest written statement of the goal to bind `x` in the author's text (otherwise write `Take a`); a contradiction cites a local definition as `x_def`, not as "the definition of x"; a completion after a sentence that already ends the proof is refused; and sentence forms outside the prototype are refused with a message naming the form. To check a proof of your own, see [`checker/README.md`](checker/README.md). Each example identifies the implementation revision and includes the original listing, the checked manuscript and both checker records. [Index of the eleven examples](examples/README.md)

## License

Arta is licensed under the [Apache License 2.0](LICENSE), the license Lean itself uses. The prototype and engine include the following third-party material.

- **Axler's proofs.** The examples transcribe proofs from Sheldon Axler, *Linear Algebra Done Right*, fourth edition (Springer, 2024; open-access edition at https://linear.axler.net/), copyright Sheldon Axler, licensed [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt). Nine examples are proofs from the book, translated sentence by sentence into Arta, with Lean justifications in place of tactic scripts; two (`scalar_neg_smul`, `ordered_degrees_independent`) are auxiliary proofs written for the transcription in the book's setting. Axler's text, wherever it appears (in this README, `examples/`, the checker’s corpus and manuscripts, and the Bessel example quoted in `semantics/README.md`), is under CC BY-NC 4.0, so it may not be used commercially; the Lean justifications and the records are under Apache 2.0. No endorsement by Sheldon Axler is implied.
- **Temml.** Each `examples/*/rendered.html` embeds the stylesheet of [Temml](https://temml.org) 0.14.0, copyright (c) 2020 Ron Kok, licensed [MIT](LICENSES/MIT.txt).
- **Engine.** The engine includes excerpts from Lean, Mathlib and the con-agua, con-ron and con-leche checkers under Apache 2.0. The reader's character table includes mappings from the Unicode 16.0.0 database, copyright 2024 Unicode, Inc. [File attributions](REUSE.toml) · [Unicode License v3](LICENSES/Unicode-3.0.txt)
