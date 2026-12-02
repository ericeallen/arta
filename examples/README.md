# Examples

Eleven proofs written in Arta, each checked by a prototype checker of the core calculus whose rules [*The Core Semantics of Arta*](../semantics/README.md) states. Two theorems about the calculus are proved in the [Lean metatheory](../metatheory/README.md). Nine examples are proofs from Axler, *Linear Algebra Done Right*, fourth edition, including Bessel's inequality (6.26). The other two are auxiliary results from the transcription, written in the book's setting.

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

The six examples `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras` and `bessel_6_26` have the parser's detailed record and JSON comparison with an earlier hand-built tree. The other five have the admission driver's compact record and JSON. Both describe the tree parsed from the published bytes. To trace a sentence, look up its line in `source-map.tsv` and find that integer path in the judgment list of `checker-record.txt`. The skeleton names the same child edges by role. `root` is `#[]`, and each child appends its zero-based index.

## How they were checked

The prototype checker in this release checked all eleven examples at commit `f15b2924fdb42d4de024513773ae0dbc8152c559`. This tested prototype targets the rules that [*The Core Semantics of Arta*](../semantics/README.md) prints: the ten proof constructs under their printed names, each checked by its one rule. The core has no construct for proof by contradiction; `ordered_degrees_independent`, the one example that argues by contradiction, was checked with each of its suppositions for a contradiction elaborated, as that document prescribes, into a `suffices` step that cites the library's classical result `of_not_not`, followed by a plain `suppose`. Written-reading records supply only universe-level vectors, one per constant occurrence, including repeated occurrences. The checker completed native reading with its defaults, instances, coercions and postponed syntax before applying vectors to residual universe levels; already fixed levels had to agree after normalization. It computed the shared levels of existential rules, definition equations and constructors from their carrier or exposed type. The independent artifact check refused missing or unused records. These checks establish these derivations, not a proof of general completeness. A prototype parser in the same repository read each `proof.arta.lean` as bytes, 15,387 bytes in all, and produced its core proof: every formula and justification that the file writes is read from its slice of the file, and what the elaboration adds is shown in each `checker-record.txt`. The parser reads a bounded fragment of the language, the theorem and proof forms that these examples use, and it reads a theorem with its heading, not a whole book. For each example the heading's name and statement were checked against the theorem in the imported interface, the checker checked the tree, and Lean's kernel accepted the complete closed term as a theorem. An independent check reread the tree and compared the type and value it reconstructed, structurally up to bound names, with that accepted declaration, and a surface check confirmed that each sentence's citations and its `Hence` are used where the sentence says. Every example was accepted.

Altered copies of the files were refused: for each example, a copy with its proof changed in one place (a formula, so that a sentence no longer states its goal, or a citation, so that it names a result outside the proof's signature or one the justification does not use) and a copy with a conclusion of its heading negated. For Bessel's inequality, a copy whose chain leads with a citation that the chain does not use was refused as well. Each example's README names its altered copies and the checker's messages.

Across the eleven examples, 39 justifications were rewritten and no prose, formula, binder, citation or chain operator was edited. The source maps cover the 144 proof-judgment nodes of the eleven core proofs.

## Scope of the check

The release supplies the prototype parser and checker. They cover the fragment used by the eleven proofs. The checker relies on the formula reader and on the declarations and closer theories listed below. A closer may search the environment. The checker confines the term it returns to the permitted declarations.

## Trusted reader

The Lean 4.33.0 toolchain and its kernel (commit `d8b18978322de05a8f3dba51ef03cf5461676c17`), Mathlib and the eight other libraries below supply the host for reading formulas. The release's own Arta library supplies its sentence elaborators, the Almanac and the correspondence package (`artaSemantics` in `checker/correspondence/`) at the checked commit `f15b2924fdb42d4de024513773ae0dbc8152c559`. The Arta checker verifies each derivation against this reader. A defect in the reader's elaborators, notation, instances or initialization code can change how a formula reads.

From `checker/`, run `./arta-check <proof-file> <theorem-name>` to check a new proof; see [`../checker/README.md`](../checker/README.md) for build instructions, the per-theorem reviewed interfaces, and the prototype's sentence and closer rules. The checker takes the theorem and its interface from the committed index and verifies the corpus sources and their compiled imports before reading the proof. The names in `Corpus.Axler` are `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras`, `norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep`, `bessel`, `orthonormal_length_dim`.

The worked example gives a second proof of Theorem 6.28. From `checker/`, run `./arta-check manuscripts/worked-6.28.arta.lean Corpus.Axler.orthonormal_length_dim`.

| Library | Pinned revision |
| --- | --- |
| mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` |
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` |
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` |
