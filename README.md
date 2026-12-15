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
  For all v ∈ V, 0 • v = 0.
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                = 0 • v + 0 • v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
  Hence 0 = 0 • v, as desired
```

The [rendered page](examples/zero_smul/rendered.html) shows each justification behind a mark in the margin, and
[`proof.arta.lean`](examples/zero_smul/proof.arta.lean) is the full text that was checked.

## Status

<!-- BEGIN ARTA STATUS -->
**v0.4.0** · The engine provides `arta check`. [Engine status](STATUS.md)
<!-- END ARTA STATUS -->

[The architecture of Arta](ARCHITECTURE.md) shows in five diagrams how Arta is built and what it trusts. The
[roadmap](ROADMAP.md) says what each release brings and what must hold before it is tagged. The
[status page](STATUS.md) says what the engine checks at the published commit, and the [changelog](CHANGELOG.md) what
each release changed.

## Arta Lean and the Arta engine

<!-- BEGIN ARTA TRACKS -->
Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors you trust. The Arta engine
reads the text against a fixed grammar and runs none of the author's code, so it is safe for strangers' proofs.

- **Arta Lean** checks a file of theorems and proofs that you write, with `arta-lean check FILE`, and a new proof of
  one of eleven indexed theorems from Axler, with `arta-lean check FILE --theorem T`. Arta Lean is for cooperative
  authors. Checking an author file runs its Lean code. Use only files you trust.
- **The Arta engine** checks an exported Lean proof of one of the same eleven theorems against its statement page,
  with `arta check PAGE --theorem T --export FILE`. It does not read written proofs yet.
<!-- END ARTA TRACKS -->

Arta Lean, in `checker/`, is the track to write proofs in today. The engine, in `engine/`, will implement the whole
language and read formulas in the book's own notation. It reads written proofs from v0.6.0, and it will read every
text Arta Lean has published the same way, or refuse it for a reason stated in advance.

## Writing and checking a proof with Arta Lean

You need Git, elan (the Lean toolchain manager) and Python 3.10 or later; on macOS, the Xcode command-line tools; and
on Linux, a C compiler. From the root of a clone, build Arta Lean once:

```sh
cd checker
lake exe cache get
LEAN_NUM_THREADS=2 lake build
./arta-lean doctor
```

The default build includes the checker, the eleven examples' dependencies, and Axler chapters 1–6.
[The checker's guide](checker/README.md#build) gives the installation details and links to the optional book targets.
`doctor` reports the Lean toolchain, the free disk space, and whether each kind of check is ready.

Arta Lean checks two kinds of file, and a check never switches from one to the other:

- **An author file** is a book of your own: `import ArtaReader`, a namespace, the `arta_book` command, and theorems
  stated and proved in Arta. `./arta-lean new MyBook.lean` writes a small one to start from, and
  `./arta-lean check MyBook.lean` checks it. Lean runs the file, then Arta Lean checks every proof's structure, its
  citations, the book's scope and its axioms. A file without `arta_book` is a draft: `--not-a-book` checks it, and the
  verdict says **scope unchecked**.
- **An indexed manuscript** is a new proof of one of the eleven indexed theorems. `./arta-lean theorems` lists them.
  `./arta-lean new MyProof.arta --theorem zero_smul` copies the theorem's published heading and its `Proof` line;
  you write the sentences below it, and `./arta-lean check MyProof.arta --theorem zero_smul` checks the heading
  against the reviewed theorem, has Lean's kernel check the proof, and checks that the sentences reconstruct it.
  Indexed manuscripts and `./arta-lean replay`, which rechecks the eleven published proofs, need a Git clone.

Run `./arta-check manuscripts/worked-6.28.arta.lean orthonormal_length_dim` to check a second proof of Theorem 6.28.

Each check prints the mode, what the verdict covers, the verdict and each reason, with its line when it has one. With
`--json` it prints one record instead, for programs; a command that fails before checking, as before the build, prints
none. [The checker's guide](checker/README.md) shows both kinds of file, the sentence forms each accepts, the verdicts
and every command.

## Checking an exported proof with the Arta engine

[The engine's README](engine/README.md#installing-and-running-arta-check) says how to install `arta check` and run it
on an exported Lean proof of one of the eleven theorems, and what it trusts.

## What is here

| Path | Contents |
| --- | --- |
| [`examples/`](examples/README.md) | The eleven proofs, each with its rendered page and checker records |
| [`checker/`](checker/README.md) | Arta Lean: the `arta-lean` command, its books and the indexed manuscripts |
| [`plugins/`](plugins/) | Skills for [writing and checking proofs](plugins/arta/skills/arta-lean/SKILL.md) and [transcribing a source](plugins/arta/skills/arta-transcription/SKILL.md) |
| [`docs/definition/`](docs/definition/1-introduction.md) | *The Definition of Arta*, the language specification |
| [`semantics/`](semantics/README.md) | *The Core Semantics of Arta*: the rules of the calculus that sentences elaborate into |
| [`metatheory/`](metatheory/README.md) | Lean proofs of the calculus's soundness and of the outline theorem, which ties each sentence to its subterm |
| [`engine/`](engine/README.md) | The Arta engine: its source, with a [reading guide](engine/ArtaEngine/README.md), `arta check` and its controls |

## What a check trusts

Arta Lean trusts Lean 4.36.0 and its kernel, nine libraries pinned by revision (Mathlib among them), and its own
reader and correspondence libraries. A book's Lean code runs during checking, as it does under `lake build`, so check
only files and books whose code you would build. [The checker's guide](checker/README.md#what-a-check-trusts) gives
the details. The Arta engine runs none of the author's code, and
[its README](engine/README.md#what-the-engine-trusts) says what it trusts.

## License

Apache 2.0, the license Lean uses. Axler's text, wherever it appears (in this README, the examples, the checker's corpus
and the semantics document), is [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt), so it may not be used commercially, and no
endorsement by Sheldon Axler is implied. [`REUSE.toml`](REUSE.toml) records which files carry which license.
