# Roadmap

The engine that will implement Arta in full is published here as work on it lands, and its milestones are tagged
releases, no more than about two weeks apart. This page gives each release's date, what it brings and what must hold
before it is tagged. What the engine checks today is on the [status page](STATUS.md), which is generated from the
engine's regression results at the published commit. The [changelog](CHANGELOG.md) lists what each publication
changed.

| Tag | Date | Release | Shipped |
| --- | --- | --- | --- |
| v0.1.0 | 2026-12-04 | The prototype | yes |
| v0.2.0 | 2026-12-09 | The engine in the open | yes |
| v0.3.0 | 2026-12-18 | Engine preview: `arta check` on exported proofs | no |
| v0.4.0 | 2026-12-30 | Written proofs and book notation, part 1 | no |
| v0.5.0 | 2027-01-12 | Book notation, part 2: products by juxtaposition | no |
| v0.6.0 | 2027-01-26 | Complete | no |

The Shipped column is generated from the repository's tags.

## How the dates are kept

A release is tagged only when its criteria below hold, and they are never weakened to meet a date. If a release's
defining item is not ready three working days before its date, a tag still ships on that date: a patch release of the
previous one (v0.2.1, say) with what has landed, followed by the release's own tag once its criteria hold. The defining
items are `arta check` for v0.3.0, the rewritten books for v0.4.0 and juxtaposition for v0.5.0. v0.2.0, the engine's
first release, is the exception. If any required release item lacks either of its two approvals at 12:00 UTC on
December 8, the tag moves from December 9 to December 10 or 11. No review is shortened. A date changes only by a
revision of this page, and the status check fails when a date passes with neither its tag nor a new date.

The prototype in `checker/` stays as v0.1.0 published it unless a release says otherwise. The status page says whether
it has changed and when it was last replayed.

## v0.1.0: the prototype

**What it brings.** The prototype checker and its eleven examples, as first published, with the semantics document and
the metatheory.

**Tagged when.** From a fresh clone, the checker builds, replays the eleven published proofs and the worked proof of
Theorem 6.28, passes its controls, and refuses the published proof of Bessel's inequality with its last citation
changed from 6.24 to 6.12.

## v0.2.0: the engine in the open

**What it brings.** The engine's source under `engine/`, with [instructions for building it](engine/README.md); the
status page; this roadmap; and the changelog.

**Tagged when.** The engine's source passes the checks that every publication passes: only the paths listed for export
are published, the prototype's files are unchanged, and a scan for credentials and private references finds nothing.
From a fresh clone with no credentials, the engine's libraries build under `engine/` by the commands in its README. The
status page, the changelog, the README's status block and the Shipped column above are regenerated at the tagged
commit, and their check passes there. The prototype replays its eleven proofs from the same clone.

## v0.3.0: engine preview

**What it brings.** `arta check` in export mode. For each of the eleven published theorems, it reads a statement page,
requires its heading to state the registered theorem, and checks an exported proof of that theorem by replaying it
through a kernel checker. It does not read proof text, so its record says that Arta's rules were not checked. The
engine's README says how to install and run it. The release also publishes the engine's controls, the tests that show
each of its checks refusing what it must refuse, and attaches *The Definition of Arta*, the language's specification,
as a PDF.

**Tagged when.** From a fresh clone of the tag with no credentials, with the trusted runtime compiled from source and
its store of compiled modules off, `arta check` accepts an exported proof of each of the eleven theorems. It refuses a
statement page with a changed heading, and an export that proves another theorem. The regression cases for the preview
all pass, with none pending, and the engine's regression suite records no failed case. The release notes say exactly
what is checked.

## v0.4.0: written proofs and book notation, part 1

**What it brings.** `arta check` reads written proofs, sentence by sentence, starting with the eleven published proofs.
Formulas take the book's notation for lists indexed from 1, headings with bounded products (`∏`), bracketed lists and
matrices written by rows, and the book's names, with the field and space inferred, in place of Lean's named arguments.
The transcribed books are rewritten in this notation.

**Tagged when.** `arta check` accepts each of the eleven published proofs as written, and refuses the proof of
Bessel's inequality with its last citation changed from 6.24 to 6.12. The forms that the README shows under "Coming
next" for these notations are checked as written: the heading `Let v₁, …, vₘ be vectors in V.` of 2.19, the heading of
1.46 with `[U, W]`, and the matrix of Example 3.32. Every rewritten statement and proof elaborates to exactly the term
it had before the rewrite, and the books build. The author has approved a comparison of Chapter 6A before and after
the rewrite. The regression cases for these features pass, and the README's rows that are now true move out of "Coming
next".

## v0.5.0: book notation, part 2

**What it brings.** Products by juxtaposition, as Axler writes λv, 2x and ST, and the typesetting that shows the
parentheses of `Re z ^ 2`. If they are ready, two groups of sentence forms ride along: reasons given by recall,
restatement, inspection and definition; and inline links, aims and proof endings. Otherwise they move to v0.6.0.

**Tagged when.** Each row of the README's juxtaposition table is checked as written. The rendered page shows the
parentheses for `Re z ^ 2`. A juxtaposition that two of a book's declarations would read differently is refused, and a
control shows it. The regression cases for these features pass.

## v0.6.0: complete

**What it brings.** The remaining sentence forms: grouped binders, choices and witnesses; cases, arithmetic and
substitution; definitions by action or property, stated motives and proof replay. Words and symbols as the book writes
them: quantifiers in words, set equality, absolute values and case splits. Every book rewritten in the new notation.

**Tagged when.** Every sentence form planned for the engine is accepted, each form that will never be admitted is
refused by name, and the forms planned for after the engine are listed on this page as outside the release. The
regression suite records no failed case, and no pending case except for those forms. The books build in the new
notation, and the README's "Coming next" section is gone. The status page lists each known limit that remains. The
release is called complete only if all of this holds. Otherwise it ships as v0.6.0 without the word, and the status
page lists what is still refused.

## What no release claims

The engine's rules assume a set of laws about Lean, the Host laws, whose consistency is unproven. A permanent control
closes each known route to False, and no release claims more.
