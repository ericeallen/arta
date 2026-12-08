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
**v0.2.0** · The measured engine has no `arta check` yet. [Engine status](STATUS.md)
<!-- END ARTA STATUS -->

This repository holds two implementations of Arta.

- **The prototype**, in `checker/`, works today. It checks a written proof of any of eleven theorems from Axler,
  nine of the book's numbered results and two lemmas proved in its setting. The [eleven examples](examples/README.md)
  were checked with it.
- **The engine**, in `engine/`, will implement the whole language and read formulas in the book's own notation. Its
  source is published as it lands, and it checks no proofs yet. `arta check` arrives in v0.3.0 on December 18, for
  exported proofs of the same eleven theorems; written proofs follow in v0.4.0.

[The architecture of Arta](ARCHITECTURE.md) shows in five diagrams how the engine is built and what it trusts. The
[roadmap](ROADMAP.md) gives each release's date and what must hold before it is tagged. The
[status page](STATUS.md) says what the engine checks at the published commit, and the [changelog](CHANGELOG.md) what
each release changed.

## Checking a proof

You need Git, elan (the Lean toolchain manager) and Python 3.10 or later; on macOS, the Xcode command-line tools; and
on Linux, a C compiler. From the root of a clone:

```sh
cd checker
lake exe cache get
LEAN_NUM_THREADS=2 lake build
./arta-check manuscripts/worked-6.28.arta.lean orthonormal_length_dim
```

The first build takes about 45 minutes and 9 GiB of disk. The last command checks a second proof of Theorem 6.28.
[The checker's guide](checker/README.md) lists the eleven theorems and the sentence forms the prototype reads.

## What is here

| Path | Contents |
| --- | --- |
| [`examples/`](examples/README.md) | The eleven proofs, each with its rendered page and checker records |
| [`checker/`](checker/README.md) | The prototype checker |
| [`semantics/`](semantics/README.md) | *The Core Semantics of Arta*: the rules of the calculus that sentences elaborate into |
| [`metatheory/`](metatheory/README.md) | Lean proofs of the calculus's soundness and of the outline theorem, which ties each sentence to its subterm |
| [`engine/`](engine/README.md) | The engine's source |

## What a check trusts

The prototype trusts Lean 4.33.0 and its kernel, nine libraries pinned by revision (Mathlib among them), and its own
reader and correspondence libraries. A book's Lean code runs during checking, as it does under `lake build`, so check
proofs only against books whose code you would build. [The checker's guide](checker/README.md#trusted-reader) gives
the details.

## License

Apache 2.0, the license Lean uses. Axler's text, wherever it appears (in this README, the examples, the checker's corpus
and the semantics document), is [CC BY-NC 4.0](LICENSES/CC-BY-NC-4.0.txt), so it may not be used commercially, and no
endorsement by Sheldon Axler is implied. [`REUSE.toml`](REUSE.toml) records which files carry which license.
