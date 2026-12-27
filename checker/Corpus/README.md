# Reading the books

These are Arta Lean books. Checking a book runs its Lean code. Use sources
you trust. The [Arta engine](../../engine/README.md) has its own input
language and checks.

From `checker/`, the [default installation](../README.md#build) builds the
reader and Axler chapters 1–6. The rest of Axler, the separate excerpts and
the research papers each have a Lake target of their own. Build them, then
check a book:

```sh
LEAN_NUM_THREADS=2 lake build --wfail Corpus.Axler
LEAN_NUM_THREADS=2 lake build --wfail Corpus.LinearAlgebraAndSequences
LEAN_NUM_THREADS=2 lake build --wfail Corpus.OpenAIMath
./arta-lean check Corpus/Axler/Ch7B.lean
./arta-lean check Corpus/LinearAlgebraAndSequences/Diagonalizable.lean
./arta-lean check Corpus/OpenAIMath/F049Lemma21.lean
./arta-lean check Corpus/OpenAIMath/F132Main.lean
```

To build one paper and its imports, run `LEAN_NUM_THREADS=2 lake build +Corpus.OpenAIMath.F049`
or `LEAN_NUM_THREADS=2 lake build +Corpus.OpenAIMath.F132`.

Check a file that contains `arta_book`. [F049.lean](OpenAIMath/F049.lean),
for example, only imports the four parts of the paper: each part declares
its own book and gets its own verdict.

The commands above use the default junk-value check, which fails on an
unacknowledged use of a junk value that it knows, such as a division by zero.
It misses others: it accepts `1 / 2 = 0` in `ℕ` without a remark. With
`--junk=report`, the reader lists the uses it finds and lets them pass.

## Linear algebra

[Axler](Axler.lean) collects 35 sections from 1A through 9D. They give the
numbered definitions and results of Sheldon Axler's *Linear Algebra Done
Right*, fourth edition, with proofs. No check compares them with the printed
book. [Where they differ from it](Axler/DIFFERENCES.md) lists what is left
out (twelve numbers, most examples and the exercises), what says something
other than the book, and which proofs take another way.
Each section uses its own imports. After building `Corpus.Axler`, run `./arta-lean dev citations Corpus.Axler`
to check citations across sections. It also checks that no numbered theorem, whether or not it cites anything,
uses a later result, or the library's version of itself or of a later one, as
[Counterparts](Axler/Counterparts.lean) lists them.

In Section 7B the proof about quadratic factors of the minimal polynomial
derives `m + 2 ≤ m` for a natural number. It states the opposite inequality
explicitly and proves it with `omega`. The automatic contradiction in the
Lean 4.33 text failed the scope check because it used a result about rings
outside the book. After building `Corpus.Axler` as above, run
`python3 -m unittest Corpus.test_ch7b` to check both endings on Lean 4.36.
For just this test, `LEAN_NUM_THREADS=2 lake build +Corpus.Axler.Ch7A`
also provides the required imports.

Two shorter readings in [LinearAlgebraAndSequences](LinearAlgebraAndSequences/)
work independently of the long transcription. Start with
[vector spaces](LinearAlgebraAndSequences/VectorSpace.lean) (most of 1.20–1.34),
then read [the equivalent conditions for diagonalizability](LinearAlgebraAndSequences/Diagonalizable.lean)
(5.55). The latter cites earlier results, including the basis criterion.

The Axler files and these two excerpts adapt the [August 16, 2026 edition](https://linear.axler.net/).
They restate its definitions and results in Arta Lean and add Lean
justifications. Their proofs follow the book's, except where
[that list](Axler/DIFFERENCES.md) says otherwise.
They are copyright 2024 Sheldon Axler and 2026 Eric Allen,
licensed as a whole under [CC BY-NC 4.0](../../LICENSES/CC-BY-NC-4.0.txt).
No endorsement by Sheldon Axler is implied.

## Research papers

* [F049](OpenAIMath/F049.lean), *An explicit noncoordinate polynomial with
  affine three-space zero fibre*, follows the paper's lifting argument
  from the unit ideal through the obstruction using the Jacobian.
  Lemmas 3.1 and 3.3 are the paper's equations (3.1) and (3.3).
  [Appendix A](OpenAIMath/F049AppendixA.lean) checks the explicit inverse maps.
* [F132](OpenAIMath/F132.lean), *A superquadratic separation between
  sensitivity and block sensitivity*, has six files for the paper's four
  sections. They state and prove the paper's eight numbered results. The
  results do not cite one another as in the paper: each rests on the
  [supporting proofs](OpenAIMath/F132Support/), which take the paper's steps.
  Lemma 2.1 counts tables of labels, where the paper draws labels at random.
  The second half of Theorem 1.1 speaks of every regular tournament and every
  good labeling, where the paper speaks of its construction. For the comparison
  sequences in Section 4, start with the separate
  [excerpt](LinearAlgebraAndSequences/ComparisonSequences.lean).

The files under `OpenAIMath/` and the comparison sequences excerpt are
modified versions of the papers and their accompanying proofs. Each file
identifies the source revision. Statements are restated in Arta Lean and
Lean proof steps appear as justifications. The original authors retain
copyright in the source material. Eric Allen holds copyright in the 2026
changes. See the [copyright assignments](../REUSE.toml) and the
[Apache License, Version 2.0](../../LICENSE).
No endorsement by OpenAI is implied.
