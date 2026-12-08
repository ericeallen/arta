# Roadmap

The engine is published here as it is built, and its milestones are tagged releases about two weeks apart. Each
release below says what it brings and what must hold before it is tagged. The [status page](STATUS.md) says what the
engine checks today.

| Tag | Date | Release | Shipped |
| --- | --- | --- | --- |
| v0.1.0 | 2026-12-04 | The prototype | yes |
| v0.2.0 | 2026-12-09 | The engine in the open | yes |
| v0.3.0 | 2026-12-18 | Engine preview: `arta check` on exported proofs | no |
| v0.4.0 | 2026-12-30 | Written proofs, your own theorems, and book notation, part 1 | no |
| v0.5.0 | 2027-01-12 | Book notation, part 2: products by juxtaposition | no |
| v0.6.0 | 2027-01-26 | Complete | no |

The Shipped column is generated from the repository's tags.

## How the dates are kept

A release is tagged only when its criteria hold, and the criteria are never weakened to meet a date. If a release's
defining item is not ready three working days before its date, a patch release of the previous one (v0.2.1, say)
ships on that date with what has landed, and the release follows once its criteria hold. The defining items are
`arta check` for v0.3.0, the rewritten books for v0.4.0 and juxtaposition for v0.5.0. A date changes only by a
revision of this page, and the status check fails when a date passes with neither its tag nor a new date.

The prototype in `checker/` keeps working as v0.1.0 published it unless a release says otherwise.

## v0.1.0: the prototype

The prototype checker and its eleven examples, with the semantics document and the metatheory.

**Tagged when** the checker builds from a fresh clone, replays the eleven published proofs and the worked proof of
Theorem 6.28, passes its controls, and refuses the published proof of Bessel's inequality with its last citation
changed from 6.24 to 6.12.

## v0.2.0: the engine in the open

The engine's source under `engine/`, with [build instructions](engine/README.md), the status page, this roadmap and
the changelog.

**Tagged when** only the paths listed for export are published, the prototype's files are unchanged, and a scan for
credentials and private references finds nothing. From a fresh clone with no credentials, the engine's libraries build
by the commands in its README, the prototype replays its eleven proofs, and the generated pages (status, changelog,
the README's status line and the Shipped column) are regenerated at the tagged commit and pass their check there.

## v0.3.0: engine preview

`arta check` in export mode. For each of the eleven published theorems, it reads a statement page, requires its
heading to state the registered theorem, and replays an exported proof of that theorem through a kernel checker. It
does not read proof text, so its record says that Arta's rules were not checked. The engine's README says how to
install and run it. The release also publishes the engine's controls, the tests that show each check refusing what it
must refuse.

**Tagged when**, from a fresh clone of the tag with no credentials, with the trusted runtime compiled from source and
its store of compiled modules off, `arta check` accepts an exported proof of each of the eleven theorems. It refuses
a statement page with a changed heading, and an export that proves another theorem. The regression cases for the
preview all pass with none pending, the regression suite records no failed case, and the release notes say exactly
what is checked.

## v0.4.0: written proofs, your own theorems, and book notation, part 1

`arta check` reads written proofs sentence by sentence, starting with the eleven published proofs. You can also state
a theorem of your own, in the vocabulary of the books Arta reads, and check a proof of it: the statement page prints
how the heading was read and every definition it rests on, so you can confirm that the theorem checked is the one you
meant. Formulas take the book's notation in four ways, and the transcribed books are rewritten in it:

| Today | From v0.4.0 |
| --- | --- |
| `Let m ∈ ℕ and v : Fin m → V.` | `Let v₁, …, vₘ be vectors in V.` (2.19; lists are indexed from 1, as the book does) |
| `(![U, W] is a direct sum) ↔ …` | `([U, W] is a direct sum) ↔ …` (1.46) |
| `![![1, 3], ![2, 5], ![7, 9]]` | the matrix of Example 3.32, written by rows, as below |
| `polynomials (F := K)`, `LinearMap (F := F) W V`, `T - μ • I (V := V)` | `𝒫(K)`, `ℒ(W, V)`, `T - μ • I` |

```
ℳ(T) = [1 3
        2 5
        7 9]
```

Headings may also use bounded products (`∏`).

The release also publishes *The Definition of Arta*, the language's specification, as Markdown in this repository. It is
normative: its rules are printed from the mechanized metatheory, and where the engine and the Definition disagree, the
engine is wrong.

**Tagged when** `arta check` accepts each of the eleven published proofs as written, and refuses the proof of Bessel's
inequality with its last citation changed from 6.24 to 6.12. The forms of 2.19, 1.46 and Example 3.32 above are checked
as written. Every rewritten statement and proof elaborates to exactly the term it had before the rewrite, the books
build, and the author has approved a comparison of Chapter 6A before and after the rewrite. From a fresh clone, `arta
check` accepts a written proof of a theorem no book contains, stated in Axler's vocabulary; its statement page prints
the reading and the definitions it rests on, and reading that page back gives the same statement. It refuses a proof of
a different statement, and a heading whose reading needs a definition outside the books. The regression cases for these
features pass. *The Definition of Arta* is published, with its rules printed from the metatheory.

## v0.5.0: book notation, part 2

Products by juxtaposition, as Axler writes λv, 2x and ST. A book declares what writing two things side by side means:

| Today | From v0.5.0 |
| --- | --- |
| `S (T v)` | `S T v` |
| `(S ⋅ T) u = S (T u)` | `(S T) u = S (T u)` |
| `T v = μ • v` | `T v = μ v` |
| `v + v = 2 • v` | `v + v = 2 v` |
| `(a ⋅ b) • T = a • (b • T)` | `(a b) T = a (b T)` |

An application still takes its arguments first, so `Re z ^ 2` means (Re z)², and the rendered page shows the
parentheses. If they are ready, two groups of sentence forms come too: reasons given by recall, restatement,
inspection and definition; and inline links, aims and proof endings. Otherwise they move to v0.6.0.

Books become data. A book defines its own notions, in its own formulation, and the engine has no notion of any
particular book or library built in: what it still knows about Axler's book moves into that book's pinned data.

**Tagged when** each row of the table above is checked as written, the rendered page shows the parentheses for
`Re z ^ 2`, and a juxtaposition that two of a book's declarations would read differently is refused, with a control
that shows it. Three books read with changes to their data only, none to the engine: Axler's, the statement of the
Riemann hypothesis in a Lean project built on Mathlib, and a small book with primitive notions of its own. The
regression cases for these features pass.

## v0.6.0: complete

The remaining sentence forms: grouped binders, choices and witnesses; cases, arithmetic and substitution; definitions
by action or property, stated motives and proof replay. Words and symbols as the book writes them:

| Today | From v0.6.0 |
| --- | --- |
| `∀ v, v + z = v` | `for all v ∈ V, v + z = v` |
| `∃ w : V, v + w = 0` | `there exists w ∈ V such that v + w = 0` |
| `sum_space ![U, W] = Set.univ` | `U + W = V` |
| `‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖` | `\|⟪u, v⟫\| ≤ ‖u‖ ‖v‖` |
| `if j = k then 1 else 0` | `cases { 1 if j = k; 0 otherwise }` |

Every book is rewritten in the new notation.

**Tagged when** every sentence form planned for the engine is accepted, each form that will never be admitted is
refused by name, and the forms planned for later are listed on this page as outside the release. The regression suite
records no failed case, and no pending case except for those forms. The books build in the new notation, and the
status page lists each known limit that remains. The release is called complete only if all of this holds; otherwise
it ships as v0.6.0 without the word, and the status page lists what is still refused.

## What no release claims

The engine's rules assume a set of laws about Lean, the Host laws, whose consistency is unproven. A permanent control
closes each known route to False, and no release claims more.
