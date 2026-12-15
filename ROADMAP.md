# Roadmap

Arta has two tracks, both published here. **Arta Lean** checks by running your file's Lean, so it is for authors you
trust. **The Arta engine** reads the text against a fixed grammar and runs none of the author's code, so it is safe for
strangers' proofs. Their milestones are tagged releases. Each release below says what it brings and, once its plan is
accepted, what must hold before it is tagged. The [status page](STATUS.md) says what the engine checks today.

| Tag | Date | Release | Shipped |
| --- | --- | --- | --- |
| v0.1.0 | 2026-12-04 | Arta Lean | yes |
| v0.2.0 | 2026-12-09 | The engine in the open | yes |
| v0.3.0 | 2026-12-18 | Engine preview: `arta check` on exported proofs | yes |
| v0.3.1 | — | Kernel input cleanup and the Definition | yes |
| v0.4.0 | — | The Arta Lean MVP: your own theorems | yes |
| v0.4.1 | — | Fixes to both tracks | no |
| v0.4.2 | — | Importing Lean results into Arta Lean | no |
| v0.5.0 | — | Hardened Arta Lean, safe for strangers' files | no |
| v0.6.0 | — | The engine reads written proofs | no |
| v0.7.0 | — | Books as data | no |

The Shipped column is generated from the repository's tags. A dash means the release has no date yet.

## How the dates are kept

A release is tagged only when its criteria hold, and the criteria are never weakened to meet a date. A release after
v0.3.0 gets a date only by a revision of this page. From then on, if its criteria do not hold three working days before
its date, a patch release of the previous one ships on that date with what has landed, and the release follows once its
criteria hold. The status check fails when a date passes with neither its tag nor a new date.

Arta Lean, in `checker/`, keeps working as v0.1.0 published it unless a release says otherwise. From v0.4.0, its
command is `arta-lean`, and `./arta-check FILE T` still checks an indexed manuscript.

## v0.1.0: Arta Lean

Arta Lean's checker and its eleven examples, with the semantics document and the metatheory.

**Tagged when** the checker builds from a fresh clone, replays the eleven published proofs and the worked proof of
Theorem 6.28, passes its controls, and refuses the published proof of Bessel's inequality with its last citation changed
from 6.24 to 6.12.

## v0.2.0: the engine in the open

The engine's source under `engine/`, with
[build instructions](https://github.com/ericeallen/arta/blob/v0.2.0/engine/README.md), the status page, this roadmap
and the changelog.

**Tagged when** only the paths listed for export are published, Arta Lean's files are unchanged, and a scan for
credentials and private references finds nothing. From a fresh clone with no credentials, the engine's libraries build
by the commands in its README, Arta Lean replays its eleven proofs, and the generated pages (status, changelog, the
README's status line and the Shipped column) are regenerated at the tagged commit and pass their check there.

## v0.3.0: engine preview

`arta check` in export mode. For each of the eleven published theorems, it reads a statement page, requires its heading
to state the registered theorem exactly, and replays an exported proof of that theorem through `arta-kernel`, whose two
independent checkers each check every declaration. It does not read proof text, so its record says that Arta's rules
were not checked. [The engine's README](engine/README.md#installing-and-running-arta-check) says how to install and run
it, and what it trusts. The release also publishes the engine's controls, the tests that show each check refusing what
it must refuse. [`run_public_controls.sh`](engine/validation/arta-engine/run_public_controls.sh) runs them. The status
page records what the engine's regression suite measured at the published commit.

**Tagged when**, from a fresh clone of the tag with no credentials, with the trusted runtime compiled from source and
its store of compiled modules off, `arta check` accepts an exported proof of each of the eleven theorems. It refuses a
statement page with a changed heading, and an export that proves another theorem. The regression cases for the preview
all pass with none pending, the regression suite records no failed case, and the release notes say exactly what is
checked.

## v0.3.1: kernel input cleanup and the Definition

`arta check` reclaims the temporary inputs left by an interrupted check. The installation guide says where to run
its commands and that checking an exported proof needs no Mathlib build.
[*The Definition of Arta*](docs/definition/1-introduction.md), the language specification, is published here as
Markdown.

## v0.4.0: the Arta Lean MVP

You write a theorem of your own and its proof in Arta, and check the file with Arta Lean's new command, `arta-lean`.
`arta-lean new` writes a starter file. `arta-lean check` warns that it will run the file's code, runs the file's Lean,
and then checks the proof's structure, its citations, the book's scope and its axioms. The eleven published proofs
keep their own check, against the reviewed statement of each theorem, with `arta-lean check FILE --theorem T`. Every
check reports its mode, what its verdict covers and the verdict, as text or as one JSON record. The release ships on
Lean 4.36.0, the newest Lean release that Arta Lean has been ported to, with more of Axler's book in Arta and skills
that help an AI assistant write and check Arta Lean proofs. The Arta edition of the Riemann hypothesis proof follows
in a later release.
The release records every text it publishes, with its bytes and its edition of the language, so that later releases
of the engine read each one the same way or refuse it for a reason stated in advance.

**Tagged when**, from fresh clones on macOS and on Linux, the author-file starter checks as written, and the
indexed-manuscript starter checks once a proof body is written under its `Proof` line. A theorem that no book contains
checks end to end, and is refused when its proof is broken, its book declaration is left out, it cites an unavailable fact or
it adds an axiom. All eleven published proofs check, and a published proof is refused with its heading or its body
changed. The checker's controls pass. The documents and the command's help state both tracks in the same words, and
each check's text and JSON verdicts agree on its mode and scope.

The skills ship in their first version in v0.4.0. A later v0.4 release measures how much they help. That release is
tagged when, on the same tasks, an AI assistant's proofs score measurably better with the skills than without them,
and no worse on any task.

## v0.4.1: fixes to both tracks

The engine gets the fixes deferred in the v0.3.1 release notes, including limits on reader and compiler work,
clearer error messages and corrected instructions for rebuilding con-ron. Arta Lean bounds the memory used by
`arta-lean replay` and states how much it needs in the README. The text record numbers free variables in the
order they first appear.

## v0.4.2: importing Lean results

`arta-lean import` brings a new Lean development into Arta as a book that states its main theorems. Each statement is
checked to have exactly its source theorem's type, and each proof is cited from the compiled development until it is
written in Arta.

## v0.5.0: hardened Arta Lean

Arta Lean becomes safe to run on strangers' files. Before Lean reads a file, Arta Lean parses all of it against a fixed
grammar, Arta's sentence forms and a fixed part of Lean's term language, and refuses every command that runs code or
changes how later text parses. The file is then checked in a bounded, sandboxed process. Its proofs may use only Lean's
three standard axioms, and an independent kernel replays them. A registered theorem's statement is compared with the
registered one, and a theorem you state is printed back for you to confirm. The parts the engine needs as well (the
parser, the statement comparison and kernel replay, the axioms check, and the supervisor that bounds each process) are
built once, for both tracks. Hardened Arta Lean is about as safe as the engine, but it is not the engine: its reading
still depends on Lean, its trusted base for reading is not small, and its checking is not metered.

## v0.6.0: the engine reads written proofs

`arta check` reads written Arta proofs. You state a theorem in the installed book's vocabulary and check a written proof
of it with `arta check STATEMENT --proof PROOF`. The statement page is printed from the same reading of your statement,
so you can confirm that the theorem checked is the one you meant. The engine reads every text that Arta Lean has
published the same way, or refuses it for a reason stated in advance; it never reads one differently.

**Tagged when**, from a fresh clone of the tag with no credentials, with the trusted runtime compiled from source and
its store of compiled modules off, `arta check` accepts a written proof of a theorem that no book contains, stated in
the installed book's vocabulary, and publishes its statement page, which reads back as the same statement. It refuses a
wrong written proof, a proof of another theorem, a written proof that drops a citation, a statement that holds only
because division by zero gives 0, and a name outside the vocabulary. Every v0.3.0 check still passes. A structural
comparison of every text Arta Lean has published finds no sentence that the two tracks read differently, and the release
notes state each limit.

## v0.7.0: books as data

A book defines its own notions, in its own formulation, and the engine has no notion of any particular book or library
built in: what it still knows about Axler's book moves into that book's pinned data.

**Tagged when** three books read with changes to their data only, none to the engine: Axler's, the statement of the
Riemann hypothesis in a Lean project built on Mathlib, and a small book with primitive notions of its own.

## Not yet scheduled

Book notation (lists indexed from 1, bracketed lists and matrices, products by juxtaposition, quantifiers in words) and
the sentence forms that v0.6.0 does not read are not yet scheduled. Earlier versions of this page planned them for
v0.4.0 to v0.6.0.

## What no release claims

The engine's rules assume a set of laws about Lean, the Host laws, whose consistency is unproven. A permanent control
closes each known route to False, and no release claims more.
