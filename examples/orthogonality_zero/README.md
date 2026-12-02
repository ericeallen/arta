# orthogonality_zero: orthogonality and zero

[original.lean](original.lean), [proof.arta.lean](proof.arta.lean), [rendered.html](rendered.html), [checker-record.txt](checker-record.txt), [checker-record.json](checker-record.json), [closers.txt](closers.txt), [source-map.tsv](source-map.tsv)

Open [rendered.html](rendered.html) in a web browser to read the proof.

## The proof

Theorem 6.11 of Axler, *Linear Algebra Done Right*, fourth edition, orthogonality and zero: (a) `0` is orthogonal to every `v : V`, and (b) `v` is orthogonal to `v` if and only if `v = 0`. The proof has a part for each, headed `Proof of (a)` and `Proof of (b)`; the first cites 6.6.

`original.lean` is the listing exactly as it was written. None of its justifications holds a tactic script, so `proof.arta.lean`, the text that was checked, is the same file, byte for byte. `rendered.html` shows `proof.arta.lean` as a reader would see it, with each justification behind a mark in the margin that shows it.

## What was checked, and by what

The prototype checker in this release checked the proof at commit `f15b2924fdb42d4de024513773ae0dbc8152c559`. It implements the rules in [*The Core Semantics of Arta*](../../semantics/README.md), including the ten proof constructs under their printed names, each checked by its one rule, with no construct for proof by contradiction. Written-reading records supply only universe-level vectors, one per constant occurrence, including repeated occurrences. The checker completed native reading with its defaults, instances, coercions and postponed syntax before applying vectors to residual universe levels; already fixed levels had to agree after normalization. The checker compared each written term with its own constant vectors. Its expected type could depend on earlier arguments and their records. It computed the shared levels of existential rules, definition equations and constructors from their carrier or exposed type. The independent artifact check refused missing or unused records. These checks establish this derivation, not a proof of general completeness.

A prototype parser in the same repository read `proof.arta.lean` as bytes, all 381 of them, and produced the core proof from them: every formula and justification that the file writes is read from its slice of the file, and what the elaboration adds, such as the links that close a chain, `False` as the goal at a contradiction, or the cited step of a proof by contradiction, is shown in `checker-record.txt`. The parser reads a bounded fragment of the language, the theorem and proof forms that these examples use, and refuses the forms it does not cover. It reads a theorem with its heading, not a whole book. The heading's name and statement were checked against the theorem in the imported interface. The checker then checked the tree, and Lean's kernel accepted the complete closed term as a theorem. An independent check reread the tree, found no leaf records to consume and compared the type and value it reconstructed, structurally up to bound names, with that accepted declaration, and a surface check confirmed that each sentence's citations and its `Hence` are used where the sentence says. The run made 3,860 kernel calls.

Two altered copies of the file were refused. In the first, the last sentence of the proof of (b) (line 11 of `proof.arta.lean`) reads `By inner_definite, v is orthogonal to v ↔ v ≠ 0, as desired` in place of `By inner_definite, v is orthogonal to v ↔ v = 0, as desired`; the checker refused it with `Show states a different goal`. In the second, part (a) of the heading's conclusion is negated; the checker refused it because the parsed heading differs from the theorem's statement in the imported interface.

`checker-record.txt` is the readable derivation of the parsed tree that was checked: every proof node with its rule and its written arguments, the line of each sentence in the library file from which the listing was taken, every successful judgment with its telescope and goal, the instance arguments that reading inserted, the consumed rule constant universe records and written source strings with constant-occurrence universe vectors, under a header that identifies the checked commit `f15b2924fdb42d4de024513773ae0dbc8152c559` and gives the kernel's verdict and number of calls. The records for `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras` and `bessel_6_26` give display summaries for judgments. This record includes the complete closed artifact and the universe vectors in every witness.

`checker-record.json` is the run's record for this proof, written by the checker and copied byte for byte. It records that the file was parsed (`parsed`), that its heading matched (`headingChecked`), that the kernel accepted the term (`kernelChecked`), that the independent check and the surface check passed (`coreChecked`, `surfaceChecked`), and that the altered copies were refused (`mutationRejected`, `headingMutationRejected`), with the checker's messages. Its field `checkedSource` holds the exact text that was checked, which is `proof.arta.lean`. Unlike the records of `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras` and `bessel_6_26`, it holds no comparison with a tree written by hand.

`source-map.tsv` maps each of the core proof's 5 proof-judgment nodes (the root, and the node that begins each continuation, part, arm and block) to its sentence, by the line of that sentence in `original.lean` (column `before_line`). It is a guide for the reader, not an input to the check. An obligation or justification node has no row of its own in the map: it belongs to the sentence of the nearest proof-judgment node above it. `proof.arta.lean` has the same sentences; where a justification of several lines became one line, the later line numbers differ.

The proof makes no closer call. `closers.txt` lists the nine library closers, which were declared with fixed theories before the check; the list is the same for every example. The file also lists the eliminators that the check's interface declares, `Arta.Rule.cases`, `Or.elim`, `Nat.recAux`, `Nat.rec`, `Nat.strongRecOn`, with their cases and argument positions. This proof does not use the three induction principles among them. The closer `rw [rules, proof]` may rewrite the goal or the final bracketed proof and then close by exact.

## How proof.arta.lean differs from original.lean

They do not differ: `proof.arta.lean` is `original.lean`, byte for byte, since none of its justifications holds a tactic script.

## Scope of the check

The checker reads one theorem in the published fragment. Its trusted inputs include the imported declarations, notation, instances and closer theories. The kernel checks the resulting proof term. The HTML rendering is provided for reading.

## Trusted reader

The Lean 4.33.0 toolchain and its kernel (commit `d8b18978322de05a8f3dba51ef03cf5461676c17`), Mathlib and the eight other libraries below supply the host for reading formulas. The release's own Arta library supplies its sentence elaborators, the Almanac and the correspondence package (`artaSemantics` in `checker/correspondence/`) at the checked commit `f15b2924fdb42d4de024513773ae0dbc8152c559`. The Arta checker verifies each derivation against this reader. A defect in the reader's elaborators, notation, instances or initialization code can change how a formula reads.

From `checker/`, run `./arta-check <proof-file> <theorem-name>` to check a new proof; see [`../../checker/README.md`](../../checker/README.md) for build instructions, the per-theorem reviewed interfaces, and the prototype's sentence and closer rules. The checker takes the theorem and its interface from the committed index and verifies the corpus sources and their compiled imports before reading the proof. The names in `Corpus.Axler` are `zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras`, `norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep`, `bessel`, `orthonormal_length_dim`.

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
