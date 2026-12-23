# Examples

These are the published proofs: proofs written in Arta and checked by Arta Lean using the rules in [*The Core Semantics of Arta*](../semantics/README.md). Two theorems about the calculus are proved in the [Lean metatheory](../metatheory/README.md). Most are proofs from Axler, *Linear Algebra Done Right*, fourth edition, including Bessel's inequality (6.26). The two exceptions, `scalar_neg_smul` and `ordered_degrees_independent`, are auxiliary results from the transcription, written in the book's setting.

- [`zero_smul`](zero_smul/README.md): Theorem 1.30, the number 0 times a vector.
- [`scalar_neg_smul`](scalar_neg_smul/README.md): `(-a) • x = -(a • x)`; the listing gives no theorem number.
- [`linear_map_zero`](linear_map_zero/README.md): Theorem 3.10, linear maps take 0 to 0.
- [`ordered_degrees_independent`](ordered_degrees_independent/README.md): functions of degrees 0 to n are linearly independent; the listing gives no theorem number.
- [`pythagoras`](pythagoras/README.md): Theorem 6.12, the Pythagorean theorem.
- [`norm_basic`](norm_basic/README.md): Theorem 6.9, basic properties of the norm.
- [`orthogonality_zero`](orthogonality_zero/README.md): Theorem 6.11, orthogonality and zero.
- [`parallelogram`](parallelogram/README.md): Theorem 6.21, the parallelogram equality.
- [`orthonormal_linIndep`](orthonormal_linIndep/README.md): Theorem 6.25, orthonormal lists are linearly independent.
- [`bessel_6_26`](bessel_6_26/README.md): Bessel's inequality, numbered 6.26 in the listing.
- [`orthonormal_length_dim`](orthonormal_length_dim/README.md): Theorem 6.28, orthonormal lists of the right length are orthonormal bases.

## What each folder holds

Each folder contains the original listing (`original.lean`), the checked manuscript (`proof.arta.lean`) and its rendering (`rendered.html`). The README lists every changed justification and the outcome of each control. `checker-record.txt` gives the derivation and `checker-record.json` records the verdicts. `source-map.tsv` identifies the sentence for each proof node. `closers.txt` lists the closers, their theories, and the eliminators.

The examples `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras` and `bessel_6_26` have the parser's detailed record, and a JSON comparison with an earlier hand-built tree. The others have the compact record and JSON of the driver that checked them. Both describe the tree parsed from the published bytes.

To trace a sentence, find its line in `original.lean`, look up that number under `before_line` in `source-map.tsv`, and find the row's integer path in the judgment list of `checker-record.txt`. The skeleton names the same child edges by role. `root` is `#[]`, and each child appends its zero-based index.

## How they were checked

Arta Lean checked every example at commit `d19c46b7e7d2f3825cde1cb9a915d212dd34405d`, and accepted each one. For each example:

- The Arta Lean manuscript parser read `proof.arta.lean` as bytes and produced its core proof. Every formula and justification that the file writes is read from its slice of the file, and `checker-record.txt` shows what the elaboration adds. The files hold 15,360 bytes in all.
- The heading's name and statement were checked against the theorem in the imported interface.
- The checker checked the tree, and Lean's kernel accepted the complete closed term as a theorem.
- An independent check reread the tree, and compared the type and value it reconstructed, structurally up to bound names, with that accepted declaration.
- A surface check confirmed that each sentence's citations and its `Hence` are used where the sentence says.

The parser reads a bounded fragment of the language, the theorem and proof forms that these examples use, and it reads a theorem with its heading, not a whole book.

[*The Core Semantics of Arta*](../semantics/README.md) gives the rules for the ten proof constructs under their printed names, each checked by its one rule. The core has no construct for proof by contradiction. `ordered_degrees_independent`, the one example that argues by contradiction, was checked with each of its suppositions for a contradiction elaborated, as that document prescribes, into a `suffices` step that cites the library's classical result `of_not_not`, followed by a plain `suppose`.

Written-reading records supply only universe-level vectors, one per constant occurrence, including repeated occurrences. The checker completed native reading with its defaults, instances, coercions and postponed syntax before applying vectors to residual universe levels; already fixed levels had to agree after normalization. It computed the shared levels of existential rules, definition equations and constructors from their carrier or exposed type. The independent artifact check refused missing or unused records. These checks establish these derivations, not a proof of general completeness.

Altered copies of the files were refused. For each example, these two copies were refused:

- a copy with its proof changed in one place: a formula, so that a sentence no longer states its goal, or a citation, so that it names a result outside the proof's signature or one the justification does not use;
- a copy with a conclusion of its heading negated.

For Bessel's inequality, a copy whose chain leads with a citation that the chain does not use was refused as well. Each example's README names its altered copies and the checker's messages.

Across the examples, 39 justifications were rewritten, and no prose, formula, binder, citation or chain operator was edited. The source maps cover the 144 proof-judgment nodes of the core proofs.

## Scope of the check

The Arta Lean manuscript parser and checker cover the fragment that these proofs use. The checker relies on the formula reader, on the libraries listed below and on the closer theories in each folder's `closers.txt`. A closer may search the environment. The checker confines the term it returns to the permitted declarations.

## Trusted reader

The Lean 4.36.0 toolchain and its kernel (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib and the eight other libraries below supply the host for reading formulas. The release's own Arta library supplies its sentence elaborators, the Almanac and the correspondence package (`artaSemantics` in `checker/correspondence/`) at the checked commit `d19c46b7e7d2f3825cde1cb9a915d212dd34405d`. The Arta checker verifies each derivation against this reader. A defect in the reader's elaborators, notation, instances or initialization code can change how a formula reads.

From `checker/`, run `./arta-lean check FILE --theorem T` to check a new proof; see [`../checker/README.md`](../checker/README.md) for build instructions, the per-theorem reviewed interfaces, and Arta Lean's sentence and closer rules. The checker takes the theorem and its interface from the committed index and verifies the corpus sources and their compiled imports before reading the proof. The names in `Corpus.Axler` are `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras`, `norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep`, `bessel`, `orthonormal_length_dim`.

The worked example gives a second proof of Theorem 6.28. From `checker/`, run `./arta-lean check manuscripts/worked-6.28.arta.lean --theorem orthonormal_length_dim`.

| Library | Pinned revision |
| --- | --- |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` |
