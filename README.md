<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-FileCopyrightText: 2024 Sheldon Axler
SPDX-License-Identifier: Apache-2.0 AND CC-BY-NC-4.0
-->

# Arta

Arta is a proof language for Lean 4 in which the proof is the prose. You write a proof the way a textbook does, one
sentence at a time, and each sentence that makes a claim carries a justification, a Lean term. Arta assembles the
sentences into one proof term, and Lean's kernel checks it. The words that speak about the proof are checked too: when
a sentence says "Hence" or cites a result, the cited facts must occur in the term that justifies it.

Here is Theorem 1.30 of Axler's *Linear Algebra Done Right*, with the justifications left out:

```
Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                = 0 • v + 0 • v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
  Hence 0 = 0 • v, as desired
```

The [rendered page](examples/zero_smul/rendered.html) shows each justification behind a mark in the margin, and
[`proof.arta.lean`](examples/zero_smul/proof.arta.lean) is the full text that was checked. Every sign that the author
typed shows on the page: as itself, as its symbol, or as a place. In `x ^ (n + 1)` the place is a raised one, and in
`∑ n ≤ z, f n` it is the one at the ∑, where the range stands.

## Status

<!-- BEGIN ARTA STATUS -->
**v0.4.4** · The engine provides `arta check`. [Engine status](STATUS.md)
<!-- END ARTA STATUS -->

[The architecture of Arta](ARCHITECTURE.md) shows in five diagrams how Arta is built and what it trusts. The
[roadmap](ROADMAP.md) says what each release brings. The [status page](STATUS.md) says what the engine checks at the
published commit, and the [changelog](CHANGELOG.md) what each release changed.

## Arta Lean and the Arta engine

<!-- BEGIN ARTA TRACKS -->
Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors you trust. The Arta engine
reads the text against a fixed grammar and runs none of the author's code, so it is safe for strangers' proofs.

- **Arta Lean** checks a file of theorems and proofs that you write, with `arta-lean check FILE`. It also checks a
  new proof of an indexed theorem, one whose statement has been reviewed, with `arta-lean check FILE --theorem T`.
  Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust.
- **The Arta engine** checks an exported Lean proof of an indexed theorem against its statement page, with
  `arta check PAGE --theorem T --export FILE`. It checks no other theorems. It does not read written proofs yet.
<!-- END ARTA TRACKS -->

Arta Lean, in `checker/`, is the track to write proofs in today. In this release the engine accepts the exports that
ship with it, and refuses one that you make from this release's corpus
([Known issues](checker/README.md#what-is-refused-or-slow-though-it-is-right)). The engine, in `engine/`, will implement
the whole language and read formulas in the book's own notation. It reads written proofs from v0.6.0, and it will read
every text Arta Lean has published the same way, or refuse it for a reason stated in advance.

## Writing and checking a proof with Arta Lean

You need:

- Git, and on macOS the Xcode command-line tools, or on Linux a C compiler;
- [elan](https://github.com/leanprover/elan), the Lean toolchain manager, which its README says how to install;
- Python 3.10 or later, first on your `PATH` as `python3`. The `python3` that comes with the Xcode tools is 3.9, and
  with it `doctor`, `new`, `theorems`, `render`, `replay` and the check of an indexed manuscript stop at a Python
  error, such as a `SyntaxError`;
- about 14 GiB of free disk, with 3 GiB for the Lean toolchain that elan downloads and up to 10 GiB for the build
  and the archives it downloads;
- 16 GiB of memory on Linux, and more than 16 GB on a Mac, to check a proof from Axler's section 6B, such as the worked
  example, and to run `./arta-lean replay`, which checks three of them. On macOS these took up to 15.7 GiB. So a Mac
  with 16 GB is too small to count on, and we have not tried one. On Linux a container with 16 GiB was enough for both,
  with about 1 GiB left. The build, `doctor` and the two starters passed on Linux with 7.65 GiB.

Clone the repository, whose `main` branch is the latest release, and build Arta Lean:

```sh
git clone https://github.com/ericeallen/arta
cd arta/checker
lake exe cache get
LEAN_NUM_THREADS=2 lake build
./arta-lean doctor
```

If `lake exe cache get` says that it could not unpack some files, run `ulimit -n 8192` in the same shell and repeat the
command. This helped on one Mac, where 953 files had failed. We have not found the cause.

On a Mac with Apple silicon the first build took 19 to 46 minutes, depending on what else was running.
In a Linux container it took 19 to 33 minutes. It builds the checker, what the examples need, and Axler chapters 1–6.
`doctor` reports the Lean toolchain, the free disk space,
whether the build is present and as new as its sources, and whether indexed manuscripts can be checked. After
`git pull`, run both `lake` commands again. With Mathlib and the other packages compiled already, the build took 17
minutes on a Mac. A check does not say that its build is old, but `doctor` does.
[The checker's guide](checker/README.md#build) gives the installation details and the optional book targets.

### A book of your own

```sh
./arta-lean new MyBook.lean
./arta-lean check MyBook.lean
```

`new` writes a small book that checks as it stands: `import ArtaReader`, a namespace, the `arta_book` command, and
one theorem stated and proved in Arta. Replace the theorem with your own, and add more. `check` has Lean run the
file, and then checks every proof's structure, its citations, the book's scope and its axioms.

A file without `arta_book` is a draft. `./arta-lean check MyBook.lean --not-a-book` checks it, and the verdict says
**scope unchecked**.

To read your book in a web browser, make a page of it:

```sh
./arta-lean render MyBook.lean
```

This checks the file again and writes `MyBook.html`. It needs [Node.js](https://nodejs.org) 18.13 or later. The guide
says how to [render a book of several files](checker/README.md#render-your-book).

### A new proof of an indexed theorem

An indexed theorem is one whose statement has been reviewed, so a passing check says that your proof proves that
theorem. `./arta-lean theorems` lists them. Today most come from Axler's book, and the others are auxiliary results
of its transcription.

```sh
./arta-lean new MyProof.arta --theorem zero_smul
```

`new` copies the theorem's published heading and its `Proof` line. Write the proof's sentences below that line, and
then check the file:

```sh
./arta-lean check MyProof.arta --theorem zero_smul
```

`check` compares the heading with the reviewed theorem, has Lean's kernel check the proof, and checks that the
sentences reconstruct it. A file with nothing under `Proof` is refused. [`worked-6.28.arta.lean`](checker/manuscripts/worked-6.28.arta.lean) is a finished one, a second
proof of Theorem 6.28:

```sh
./arta-lean check manuscripts/worked-6.28.arta.lean --theorem orthonormal_length_dim
```

This check needs much memory. Allow up to 15.7 GiB on macOS. On Linux we measured 14.3 GiB. It passed there
with 16 GiB, and with 7.65 GiB it ended `inconclusive`.

These checks need a Git clone. So does `./arta-lean replay`, which checks the published proof of each indexed theorem
again.

### What a check prints

Each check prints its mode, what its verdict covers, the verdict, and each reason, with its line when it has one. A
check never switches from one kind of file to the other. With `--json` it prints one JSON record for a program to
read. A command that fails before it checks anything, as it does before the build, prints no record.

[The checker's guide](checker/README.md) shows both kinds of file, the sentence forms each accepts, the verdicts and
every command.

## Checking an exported proof with the Arta engine

[The engine's README](engine/README.md#installing-and-running-arta-check) says how to install `arta check`, how to
run it on an exported Lean proof of an indexed theorem, and what it trusts.

## What is here

| Path | Contents |
| --- | --- |
| [`examples/`](examples/README.md) | Published proofs, each with its rendered page and the checker's records |
| [`checker/`](checker/README.md) | Arta Lean: the `arta-lean` command, its books and the indexed manuscripts |
| [`plugins/`](plugins/) | Three [skills for agents](#install-the-skills): [writing and checking proofs](plugins/arta/skills/arta-lean/SKILL.md), [transcribing a source](plugins/arta/skills/arta-transcription/SKILL.md) and [style](plugins/arta/skills/arta-style/SKILL.md) |
| [`docs/definition/`](docs/definition/1-introduction.md) | *The Definition of Arta*, the language specification |
| [`semantics/`](semantics/README.md) | *The Core Semantics of Arta*: the rules of the calculus that sentences elaborate into |
| [`metatheory/`](metatheory/README.md) | Lean proofs, for an abstract host, of the calculus's soundness and of the outline theorem, which ties each sentence to its subterm, with an example that meets their hypotheses |
| [`engine/`](engine/README.md) | The Arta engine: its source, with a [reading guide](engine/ArtaEngine/README.md), `arta check` and its controls |

### Install the skills

Three skills teach coding agents to write Arta and to check it with `arta-lean`. They come as one plugin for Claude Code:

```text
/plugin marketplace add ericeallen/arta
/plugin install arta@arta
```

To install the skills without opening a chat, run `claude plugin marketplace add ericeallen/arta` and then
`claude plugin install arta@arta` in a shell.

Agents that read skills from a directory need the three folders under [`plugins/arta/skills/`](plugins/arta/skills/)
instead, each with all its files. The plugin does not bring the checker, so
[build it](#writing-and-checking-a-proof-with-arta-lean) first.

## What a check trusts

Arta Lean trusts Lean 4.36.0 and its kernel, nine libraries pinned by revision (Mathlib among them), and its own
reader and correspondence libraries. A book's Lean code runs during checking, as it does under `lake build`, so check
only files and books whose code you would build. [The checker's guide](checker/README.md#what-a-check-trusts) gives
the details. The Arta engine runs none of the author's code, and
[its README](engine/README.md#what-the-engine-trusts) says what it trusts.

## License

Apache 2.0, the license Lean uses. Axler's text, wherever it appears (in this README and the other documents, the
examples, the checker and some of the engine's files), is [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt), so it may not be
used commercially, and no endorsement by Sheldon Axler is implied. [`REUSE.toml`](REUSE.toml) and
[`checker/REUSE.toml`](checker/REUSE.toml) record which files carry which license.
