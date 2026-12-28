# Roadmap

Arta has two tracks, both published here. **Arta Lean** checks by running your file's Lean, so it is for authors you
trust. **The Arta engine** reads the text against a fixed grammar and runs none of the author's code, so it is safe for
strangers' proofs. Their milestones are tagged releases. Each entry below says what a release brings. Where an entry
says **Tagged when**, the release waits for those conditions. The [status page](STATUS.md) says what the engine checks
today.

| Tag | Date | Release | Shipped |
| --- | --- | --- | --- |
| v0.1.0 | 2026-12-03 | Arta Lean | yes |
| v0.2.0 | 2026-12-06 | The engine in the open | yes |
| v0.3.0 | 2026-12-14 | Engine preview: `arta check` on exported proofs | yes |
| v0.3.1 | 2026-12-14 | Kernel input cleanup and the Definition | yes |
| v0.4.0 | 2026-12-15 | The Arta Lean MVP: your own theorems | yes |
| v0.4.1 | 2026-12-18 | Clearer documentation | yes |
| v0.4.2 | 2026-12-23 | Statements without final periods, and an engine fix | yes |
| v0.4.3 | 2026-12-27 | Rendering your book, and skills for agents | yes |
| v0.4.4 | — | Logic in words, and no case left out | yes |
| v0.5.0 | — | The book reader and its certificate agree with the Definition | no |
| v0.5.1 | — | Both readers agree with the Definition, with one command for books and manuscripts | no |
| v0.5.2 | — | Arta Lean checks a book's own chunks | no |
| v0.5.3 | — | Importing Lean results into Arta Lean | no |
| v0.6.0 | — | The engine reads written proofs | no |
| v0.7.0 | — | Books as data | no |

The Shipped column is generated from the repository's tags. The date of a shipped release is the day it was tagged. A
dash means that this page has no date for the release. The newest release has a dash too, since this page is made before
the tag: its day is added with the next release.

## How the dates are kept

A release is tagged only when its criteria hold, and the criteria are never weakened to meet a date. A release after
v0.3.0 gets a date only by a revision of this page. From then on, if its criteria do not hold three working days before
its date, a patch release of the previous one ships on that date with what has landed, and the release follows once its
criteria hold. The status check fails when a date passes with neither its tag nor a new date.

Arta Lean, in `checker/`, keeps working as v0.1.0 published it unless a release says otherwise. From v0.4.0, its
command is `arta-lean`, and `./arta-check FILE T` still checks an indexed manuscript.

## v0.1.0: Arta Lean

Arta Lean's checker and its examples, with the semantics document and the metatheory.

**Tagged when** the checker builds from a fresh clone, replays every published proof and the worked proof of
Theorem 6.28, passes its controls, and refuses the published proof of Bessel's inequality with its last citation changed
from 6.24 to 6.12.

## v0.2.0: the engine in the open

The engine's source under `engine/`, with
[build instructions](https://github.com/ericeallen/arta/blob/v0.2.0/engine/README.md), the status page, this roadmap
and the changelog.

**Tagged when** only the paths listed for export are published, Arta Lean's files are unchanged, and a scan for
credentials and private references finds nothing. From a fresh clone with no credentials, the engine's libraries build
by the commands in its README, Arta Lean replays every published proof, and the generated pages (status, changelog, the
README's status line and the Shipped column) are regenerated at the tagged commit and pass their check there.

## v0.3.0: engine preview

`arta check` in export mode. For each indexed theorem, it reads a statement page, requires its heading to state the
registered theorem exactly, and replays an exported proof of that theorem through `arta-kernel`, whose two
independent checkers each check every declaration. It does not read proof text, so its record says that Arta's rules
were not checked. [The engine's README](engine/README.md#installing-and-running-arta-check) says how to install and run
it, and what it trusts. The release also publishes the engine's controls, the tests that show each check refusing what
it must refuse. [`run_public_controls.sh`](engine/validation/arta-engine/run_public_controls.sh) runs them. The status
page records what the engine's regression suite measured at the published commit.

**Tagged when**, from a fresh clone of the tag with no credentials, with the trusted runtime compiled from source and
its store of compiled modules off, `arta check` accepts an exported proof of each indexed theorem. It refuses a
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
and then checks the proof's structure, its citations, the book's scope and its axioms. The published proofs keep their
own check, against the reviewed statement of each theorem, with `arta-lean check FILE --theorem T`. Every check reports
its mode, what its verdict covers and the verdict, as text or as one JSON record. The release ships on Lean 4.36.0, the
newest Lean release that Arta Lean has been ported to, with more of Axler's book in Arta and skills that help an AI
assistant write and check Arta Lean proofs. The Arta edition of the Riemann hypothesis proof follows in a later release.
The release records every text it publishes, with its bytes and its edition of the language, so that later releases of
the engine read each one the same way or refuse it for a reason stated in advance.

**Tagged when**, from fresh clones on macOS and on Linux, the author-file starter checks as written, and the
indexed-manuscript starter checks once a proof body is written under its `Proof` line. A theorem that no book contains
checks end to end, and is refused when its proof is broken, its book declaration is left out, it cites an unavailable fact or
it adds an axiom. Every published proof checks, and a published proof is refused with its heading or its body
changed. The checker's controls pass. The documents and the command's help state both tracks in the same words, and
each check's text and JSON verdicts agree on its mode and scope.

The skills ship in their first version in v0.4.0. Measuring how much they help, on tasks run with and without them, is
[work of its own](#not-yet-scheduled) and belongs to no release.

## v0.4.1: clearer documentation

The READMEs, guides and skills are rewritten for a reader checking a theorem of their own, with build requirements
before the commands, step-by-step instructions and the sentence forms, options, closing tactics, verdicts and commands
broken out into lists and tables. User-facing documents and messages no longer count the indexed theorems. The
checker's README documents definitions and worded phrases and notes a known justification issue, and *The Definition of
Arta* records the statement-period transition and the `‹φ›` nonconformance through v0.4.1. What Arta Lean builds and
checks does not change.

## v0.4.2: statements without final periods, and an engine fix

In Arta Lean, statement sentences lose their final period, matching *The Definition of Arta*. `arta-lean check` refuses
a statement sentence that still ends with one, and names its line. To update a book written for v0.4.0 or v0.4.1, delete
only the periods that end statement sentences. Keep decimal points, write a decimal such as `1.` as `1.0`, and check
again until the file passes ([the checker's guide](checker/README.md#updating-a-book-from-v040-v041-or-v042)). The engine still
requires the period on a statement page, and its 11 statement pages keep theirs.

The engine pack is rebuilt, including the fix for an install path that contains an equals sign. Arta Lean bounds the
memory used by `arta-lean replay` and states how much it needs in the README, and the text record numbers free variables
in the order they first appear. The known justification issue is closed in part: Arta Lean refuses the example printed
in v0.4.1's guide, whose hidden step quotes a fact, and still accepts others, such as a step that names a hypothesis,
stands inside arithmetic, or stands in or beside a written type, until v0.5.0. A check of an author file now asks Lean's
kernel itself, so a file can no longer pass with the kernel switched off.

*The Definition of Arta* has footnotes at rules from which Arta Lean differs, among them most of the differences that
audits on December 22, 2026 found.

## v0.4.3: rendering your book, and skills for agents

`arta-lean render` turns a checked book of your own into web pages, or a chapter into a PDF. `arta-lean convert-periods`
removes from an earlier book exactly the statement periods that Arta Lean refuses.

`arta-lean check` checks each command that it reads, names it in the verdict or refuses the file. It gives no verdict on
a file if a module that it imports from its own project has changed since it was built. It refuses a sentence that gives
a name or a sign a second meaning, except for two cases with signs that the guide names, and most refusals say what to
write instead. The guide lists
[what it refuses that v0.4.2 accepts](checker/README.md#updating-a-book-from-v040-v041-or-v042).

A book outside Arta's repository can bring chunks of its own; Arta Lean refuses it unless the reader names them, and
every verdict lists them and says what was not checked about them. A book can also register a proposition-valued instance
of the library it transcribes.

The release also repairs the [Host laws](#what-no-release-claims) and several known issues of v0.4.2. The guide says
[which faults remain](checker/README.md#known-issues).

The skills can be [installed as a plugin](README.md#install-the-skills). It has a third skill, `arta-style`, for choosing
among accepted spellings and making a proof read like its source, beside `arta-lean` and `arta-transcription`, which
now cover a book in its own Lake project, definitions, and predicates in words. Arta Lean itself checks every fenced
example in the skills. Scripts generate reference pages from the built checker, with the vocabulary, the refusals, the
starters and the forms of a manuscript. The skills do not hold these pages yet.

## v0.4.4: logic in words, and no case left out

`arta-lean render` prints logic in words where the reading is clear, as in “m > 0 and n > 0”. A blue line marks
what Arta checked. A book's notation table takes three more forms of key, a constant function (`fun _ ↦ #1`),
a function with the type of its variable (`fun #x : #1 ↦ #2`) and a tuple (`![#1, #2]`).

Arta refuses a proof whose text leaves out a case that the proof needs. If Arta cannot tell whether a step is
missing and finds no other fault, it gives no verdict (`unknown-step`). It also checks the text of a proof that
rests on an open result, taking the result as given. The file still fails the check.

More proofs now need a `Take`. For the goal `∃ k : ℕ, n ≤ k`, a proof that ends with `Then n ≤ n, as desired`
must first say `Take n`. The [guide](checker/README.md#updating-a-book-from-v043) says when the goal's own
letter suffices, what a substitution has to state and how to cite the supposition of a case.
The [edition notice](checker/EDITION-v0.4.4.md) gives two endings that v0.4.3 refused and v0.4.4 accepts.

## v0.5.0: the book reader and its certificate

Arta Lean reads each sentence of a book as *The Definition of Arta* prescribes. The certificate of a proof records
that same reading. The Definition states what a justification may contain, and the book reader enforces that rule.
We bring the published books into agreement with these rules in one revision.

**Tagged when** the conformance suite passes with no allowance for the reader of books or its certificate.

## v0.5.1: both readers and one check command

The reader of manuscripts now agrees with the Definition too. One command checks both books and manuscripts.
An author can mark a definition as taken from a source. Arta prints a list of the words that a reader of the book
must already know. Arta Lean is still for files you trust.

**Tagged when** the conformance suite passes with no allowance for either reader.

## v0.5.2: Arta Lean checks a book's own chunks

Arta Lean itself checks what v0.4.3 asks the reader to inspect in a book's own chunks.

## v0.5.3: importing Lean results

`arta-lean import` brings a new Lean development into Arta as a book that states its main theorems. Each statement is
checked to have exactly its source theorem's type, and each proof is cited from the compiled development until it is
written in Arta.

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

Hardened Arta Lean follows v0.5.0 and has no release number yet.

Arta Lean becomes safe to run on strangers' files. Before Lean reads a file, Arta Lean parses all of it against a fixed
grammar, Arta's sentence forms and a fixed part of Lean's term language, and refuses every command that runs code or
changes how later text parses. The file is then checked in a bounded, sandboxed process. Its proofs may use only Lean's
three standard axioms, and an independent kernel replays them. A registered theorem's statement is compared with the
registered one, and a theorem you state is printed back for you to confirm. The parts the engine needs as well (the
parser, the statement comparison and kernel replay, the axioms check, and the supervisor that bounds each process) are
built once, for both tracks. Hardened Arta Lean is about as safe as the engine, but it is not the engine: its reading
still depends on Lean, its trusted base for reading is not small, and its checking is not metered.

Book notation (lists indexed from 1, bracketed lists and matrices, products by juxtaposition, quantifiers in words) and
the sentence forms that v0.6.0 does not read are not yet scheduled. Earlier versions of this page planned them for
v0.4.0 to v0.6.0.

The measured evaluation of the skills, on tasks run with and without them, follows v0.4.3 as work of its own.

## What no release claims

The engine's rules assume a set of laws about Lean, the Host laws. As published through v0.4.2, these laws contradicted
one another. v0.4.3 repairs them and gives an example that meets them all. No verdict rests on them, because a kernel
checks every accepted proof, and no release claims that Lean has been proved to satisfy them.
