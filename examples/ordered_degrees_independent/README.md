# ordered_degrees_independent: functions of degrees 0 to n are linearly independent

[original.lean](original.lean), [proof.arta.lean](proof.arta.lean), [rendered.html](rendered.html), [checker-record.txt](checker-record.txt), [checker-record.json](checker-record.json), [closers.txt](closers.txt), [source-map.tsv](source-map.tsv)

Open [rendered.html](rendered.html) in a web browser to read the proof.

## The proof

An auxiliary result from a transcription of Axler, *Linear Algebra Done Right*, fourth edition, written in the book's setting: if `v : Fin (n + 1) → (F → F)` and each `v i` has degree `i.val`, then `v` is linearly independent. The book does not state it; the proof of its 4.9 uses it for polynomials.

`original.lean` is the listing exactly as it was written, with tactic scripts in some of its justifications. `proof.arta.lean` is the text that was checked: the same listing with those justifications rewritten, and nothing else changed. `rendered.html` shows `proof.arta.lean` as a reader would see it, with each justification behind a mark in the margin that shows it.

## What was checked, and by what

The prototype checker in this release checked the proof at commit `f15b2924fdb42d4de024513773ae0dbc8152c559`. It implements the rules in [*The Core Semantics of Arta*](../../semantics/README.md), including the ten proof constructs under their printed names, each checked by its one rule, with no construct for proof by contradiction. Written-reading records supply only universe-level vectors, one per constant occurrence, including repeated occurrences. The checker completed native reading with its defaults, instances, coercions and postponed syntax before applying vectors to residual universe levels; already fixed levels had to agree after normalization. The checker compared each written term with its own constant vectors. Its expected type could depend on earlier arguments and their records. It computed the shared levels of existential rules, definition equations and constructors from their carrier or exposed type. The independent artifact check refused missing or unused records. These checks establish this derivation, not a proof of general completeness. This proof argues by contradiction twice, at lines 77 and 102 of `proof.arta.lean`. As that document prescribes, each supposition for a contradiction, at a goal `c i = 0`, became a `suffices` step to the double negation of the goal, citing the library's classical result `of_not_not`, followed by a plain `suppose` of `c i ≠ 0`; the surface check confirmed that the goal after each supposition is `False` and that each supposition is used.

A prototype parser in the same repository read `proof.arta.lean` as bytes, all 5,331 of them, and produced the core proof from them: every formula and justification that the file writes is read from its slice of the file, and what the elaboration adds, such as the links that close a chain, `False` as the goal at a contradiction, or the cited step of a proof by contradiction, is shown in `checker-record.txt`. The parser reads a bounded fragment of the language, the theorem and proof forms that these examples use, and refuses the forms it does not cover. It reads a theorem with its heading, not a whole book. The heading's name and statement were checked against the theorem in the imported interface. The checker then checked the tree, and Lean's kernel accepted the complete closed term as a theorem. An independent check reread the tree, consumed its 8 leaf records and compared the type and value it reconstructed, structurally up to bound names, with that accepted declaration, and a surface check confirmed that each sentence's citations and its `Hence` are used where the sentence says. The run made 99,597 kernel calls.

Two altered copies of the file were refused. In the first, the first citation `By padFinite_value` (line 14 of `proof.arta.lean`) reads `By padFinite_zero`; the checker refused it with `cited result or definition does not occur: Arta.Almanac.FiniteSets.padFinite_zero`. In the second, the conclusion of the heading is negated; the checker refused it because the parsed heading differs from the theorem's statement in the imported interface.

`checker-record.txt` is the readable derivation of the parsed tree that was checked: every proof node with its rule, telescope, goal and reason, every recorded witness, every closer call and its closer-witness type checks, the consumed rule constant universe records and written source strings with constant-occurrence universe vectors, with the input file's digest and a header that gives the kernel's verdict and its number of calls. It was written by the prototype at commit `f15b2924fdb42d4de024513773ae0dbc8152c559` and copied byte for byte.

`checker-record.json` is the run's record for this proof, written by the checker and copied byte for byte. It records that the file was parsed (`parsed`), that its heading matched (`headingChecked`), that the kernel accepted the term (`kernelChecked`), that the independent check and the surface check passed (`coreChecked`, `surfaceChecked`), and that the altered copies were refused, with the checker's messages. Its fields `structurallyEqual` and `differences` compare the parsed tree with the tree that an earlier check of this proof used, which was written by hand and has since been carried over to the current core's constructs: the two differ literally in 305 places, of kinds such as generated fact names, `this` or a quoted formula where the earlier tree had a chosen label, whitespace and parentheses, and how tuples and chains are represented, and the double negation of each goal argued by contradiction, which the parser supplies and the earlier tree writes as text. The earlier tree plays no part in this check.

`source-map.tsv` maps each of the core proof's 61 proof-judgment nodes (the root, and the node that begins each continuation, part, arm and block) to its sentence, by the line of that sentence in `original.lean` (column `before_line`). It is a guide for the reader, not an input to the check. An obligation or justification node has no row of its own in the map: it belongs to the sentence of the nearest proof-judgment node above it. `proof.arta.lean` has the same sentences; where a justification of several lines became one line, the later line numbers differ.

Each closer call in the proof names one of nine library closers, which were declared with fixed theories before the check. `closers.txt` lists them and their theories; the list is the same for every example. The file also lists the eliminators that the check's interface declares, `Arta.Rule.cases`, `Or.elim`, with their cases and argument positions. The closer `rw [rules, proof]` may rewrite the goal or the final bracketed proof and then close by exact.

## How proof.arta.lean differs from original.lean

In justifications only. In nine justifications the tactic script, or the term containing one, is replaced by a closer call or a term. No prose, formula, binder, citation or chain operator was edited. The changes, with leading spaces removed (`-` is `original.lean`, `+` is `proof.arta.lean`):

1. The justification at line 17 of `original.lean`, after the line `Hence a i ≠ 0`:

   ```
   - := by rw [this]; exact ‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.1
   + := rw [this, ‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.1]
   ```

2. The justification at line 22 of `original.lean`, after the line `By padFinite_zero, a j = 0`:

   ```
   - := padFinite_zero (a := b) (i := j) (by omega)
   + := padFinite_zero (a := b) (i := j) (Nat.succ_le_of_lt this)
   ```

3. The justification at lines 26 to 28 of `original.lean`, after the line `By sum_padFinite, v i z = ∑ j, a j ⋅ z ^ j.val`:

   ```
   - := by
   - rw [‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.2 z]
   - exact (sum_padFinite (a := b) (n := n + 1) (f := fun k ↦ z ^ k) (by omega)).symm
   + := rw [‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.2 z, (sum_padFinite (a := b) (n := n + 1) (f := fun k ↦ z ^ k) (Nat.succ_le_of_lt i.isLt)).symm]
   ```

4. The justification at lines 51 to 52 of `original.lean`, after the line `Then c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val`:

   ```
   - := by rw [(‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧
   - ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› i).2.2 z]
   + := rw [(‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧ ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› i).2.2 z]
   ```

5. The justification at line 54 of `original.lean`, after the line `By sum_equal, (∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val) = 0`:

   ```
   - := by rw [← sum_equal (S := Finset.univ) (fun i _ ↦ this i)]; exact ‹(∑ i, c i ⋅ v i z) = 0›
   + := rw [(sum_equal (S := Finset.univ) (fun i _ ↦ this i)).symm, ‹(∑ i, c i ⋅ v i z) = 0›]
   ```

6. The justification at line 77 of `original.lean`, after the line `Then c i ⋅ A i k = 0`:

   ```
   - := by rw [this]; ring
   + := simp only [this, MulZeroClass.mul_zero (c i)]
   ```

7. The justification at line 84 of `original.lean`, after the line `We have i.val = k.val`:

   ```
   - := by omega
   + := omega [‹¬ i.val < k.val›, this]
   ```

8. The justification at line 89 of `original.lean`, after the line `Then c i ⋅ A i k = 0`:

   ```
   - := by rw [this]; ring
   + := simp only [this, MulZeroClass.zero_mul (A i k)]
   ```

9. The justification at line 93 of `original.lean`, after the line `We have c k ⋅ A k k = 0`:

   ```
   - := by rw [← this]; exact ‹∀ j, d j = 0› k
   + := rw [this.symm, ‹∀ j, d j = 0› k]
   ```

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
