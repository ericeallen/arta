# Arta

Arta is a proof expression language designed for Lean 4 in which the proof is the prose. A proof is a sequence of sentences of the kind found in a textbook, each sentence that makes a claim carries a justification, and a checker assembles one proof term from the sentences and has Lean's kernel check it. The words of a sentence that speak about the proof are checked as well: its connective and its citations form its reason, a claim that every cited fact occurs in the term that justifies the sentence.

Author: Eric Allen.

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

## Coming next: textbook notation

The prototype in this repository reads formulas in the notation of Lean and Mathlib. The engine that will
implement Arta in full reads them with a fixed reader of its own, and its notation follows the textbook more
closely. The forms below are adopted for the engine. The prototype does not read them, and none of them has been
checked.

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

The examples were checked by that prototype, at commit `f15b2924` of the checker, which implements the rules that the semantics document prints. It is the audited checker with its names changed: its proof records match the audited checker's once names, commit and core-revision identifiers, and measured times are mapped, and a replay of 256,968 altered proofs changed no verdict and no diagnostic. It reads Arta with a fixed reader: a book cannot add syntax, macros or elaborators of its own, and the prototype refuses any proof that relies on them. It checks proofs of the eleven indexed theorems against fixed, hash-verified chapters and per-theorem reviewed interfaces, and it refuses headings from anywhere else before reading anything. What it trusts is stated exactly: the Lean 4.33.0 toolchain and its kernel, the nine libraries pinned by revision in its manifest (Mathlib among them), and its own reader library and correspondence package (`artaSemantics` in `checker/correspondence/`) at that commit. A bug in any of these is outside what the checker can detect. Each published `proof.arta.lean` was read as bytes and checked, and Lean's kernel accepted the complete term. An independent check reconstructs the term from the parsed tree and compares it with that declaration, and for each proof a copy with a changed heading and a copy with a changed body were refused. Adversarial testing by two adversaries and a separate audit, run on models from three developers, found no proof that the prototype accepts and the rules refuse. The prototype implements only part of the full sentence language, and it has known limits, each of which only refuses: a heading must divide the theorem's parameters between its opening sentences and its conclusion as the published heading does; `Take x = a` requires the nearest written statement of the goal to bind `x` in the author's text (otherwise write `Take a`); a contradiction cites a local definition as `x_def`, not as "the definition of x"; a completion after a sentence that already ends the proof is refused; and sentence forms outside the prototype are refused with a message naming the form. To check a proof of your own, see [`checker/README.md`](checker/README.md). Each example identifies the implementation revision and includes the original listing, the checked manuscript and both checker records. [Index of the eleven examples](examples/README.md)

## License

Arta is licensed under the [Apache License 2.0](LICENSE), the license Lean itself uses. Two kinds of third-party material keep their own licenses:

- **Axler's proofs.** The examples transcribe proofs from Sheldon Axler, *Linear Algebra Done Right*, fourth edition (Springer, 2024; open-access edition at https://linear.axler.net/), copyright Sheldon Axler, licensed [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt). Nine examples are proofs from the book, translated sentence by sentence into Arta, with Lean justifications in place of tactic scripts; two (`scalar_neg_smul`, `ordered_degrees_independent`) are auxiliary proofs written for the transcription in the book's setting. Axler's text, wherever it appears (in this README, `examples/`, the checker’s corpus and manuscripts, and the Bessel example quoted in `semantics/README.md`), is under CC BY-NC 4.0, so it may not be used commercially; the Lean justifications and the records are under Apache 2.0. No endorsement by Sheldon Axler is implied.
- **Temml.** Each `examples/*/rendered.html` embeds the stylesheet of [Temml](https://temml.org) 0.14.0, copyright (c) 2020 Ron Kok, licensed [MIT](LICENSES/MIT.txt).

## Disclaimer

This document is being distributed for informational and educational purposes only and is not an offer to sell or the solicitation of an offer to buy any securities or other instruments. The information contained herein is not intended to provide, and should not be relied upon for, investment advice. The views expressed herein are not necessarily the views of Two Sigma Investments, LP or any of its affiliates (collectively, "Two Sigma"). Such views reflect the assumptions of the author(s) of the document and are subject to change without notice. The document may employ data derived from third-party sources. No representation is made by Two Sigma as to the accuracy of such information and the use of such information in no way implies an endorsement of the source of such information or its validity.

The copyrights and/or trademarks in some of the images, logos or other material used herein may be owned by entities other than Two Sigma. If so, such copyrights and/or trademarks are most likely owned by the entity that created the material and are used purely for identification and comment as fair use under international copyright and/or trademark laws. Use of such image, copyright or trademark does not imply any association with such organization (or endorsement of such organization) by Two Sigma, nor vice versa.
