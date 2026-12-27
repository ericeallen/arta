# The core calculus of Arta

The Lean definitions specify how an Arta proof assembles a host term. Four pages present the calculus directly from those definitions.

- The [abstract syntax](generated/syntax.md) gives the ten proof constructs, their justifications and the types of the constants that the rules use.
- The [inference rules](generated/rules.md) give the premises and conclusion of each rule and the written and supplied routes for reading an input.
- The [auxiliary definitions](generated/definitions.md) give reason satisfaction, declaration validity, telescopes, the records used by the larger rules and the equations that assemble their terms.
- The [host assumptions](generated/host.md) give the typing, equality and reading contracts, followed by the signature requirements.

**Soundness (T1⁺)** says that the assembled term has the expected type. [Soundness clauses](Arta/Soundness.lean#L145)

**The outline theorem (T2)** locates the typed subterm for each sentence and obligation, establishes that the recorded reasons are met, and bounds the dependencies of each closer call. [T2 statement](Arta/Metatheory.lean#L31) · [The three conclusions](Arta/Outline.lean#L85)

Both theorems are proved in Lean for an abstract host. No verdict rests on them: Lean's kernel checks every accepted theorem. The scope notes state the host assumptions and explain which universe instances the library registers, what it checks about equations and core constants, and why the checker must validate every equation mark at the root. [Theorem guide](GUIDE.md) · [Scope of the metatheory](METATHEORY-LIMITS.md)

*The Definition of Arta* prints its rules from a later version of this calculus, which is not published yet. The two differ: here a cited fact need only occur in the term, and in the Definition some occurrences do not count.

The default build checks a [host](ArtaHostTest/Model.lean) and [applies both theorems](ArtaHostTest/Witness.lean) to a proof with Suppose, Have and Cases. The host checks scope alone. It shows that the hypotheses can hold together. Whether Lean meets them is open. A [regression test](ArtaHostTest/hypotheses_contradictory.lean) checks that the old proof of a contradiction fails at the step that puts a mark on a definition.

## Checking proofs

<!-- BEGIN ARTA TRACKS -->
Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors you trust. The Arta engine
reads the text against a fixed grammar and runs none of the author's code, so it is safe for strangers' proofs.

- **Arta Lean** checks a file of theorems and proofs that you write, with `arta-lean check FILE`. It also checks a
  new proof of an indexed theorem, one whose statement has been reviewed, with `arta-lean check FILE --theorem T`.
  Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust.
- **The Arta engine** checks an exported Lean proof of an indexed theorem against its statement page, with
  `arta check PAGE --theorem T --export FILE`. It checks no other theorems. It does not read written proofs yet.

[How to use each track](../README.md#arta-lean-and-the-arta-engine)
<!-- END ARTA TRACKS -->

## Reading the Lean

Read the host terms and binding operations first, then the host contracts, the syntax of Arta and the derivation rules. In the rules, `Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)` witnesses that proof `p` checks against goal `G` and produces term `e`. Lean uses `Sg` for the signature Σ and `U` for the number of universe parameters of the item. The other turnstiles distinguish an obligation, a justification, an argument and a tuple component. [Term](Arta/Term.lean) · [Host](Arta/Host.lean) · [Syntax](Arta/Syntax.lean) · [Rules](Arta/Rules.lean)

## Building and regenerating

With Python 3, `tar`, `patch` and the pinned Lean toolchain installed, run the default build from this directory.

```sh
lake build
```

Lake compiles the library and regressions with warnings as errors. It then compares the result with a reference copy of the calculus as it stood before its definitions were rewritten for readability. The comparison checks direct imports, each declaration’s home module, definition bodies, binder visibility, theorem statements and axiom dependencies, and each change must appear in the reviewed list with its reason. The historical comparison accounts for changes to names, notation, branch records and the Cases premise implied by option alignment. Lean verifies the record and premise round trips. [Reviewed changes](comparison/changes.tsv) · [Representation changes](comparison/transport.py) · [Round trips](comparison/RecordIso.lean)

The second reference is the calculus with the repaired universe scope. The build extracts that archive, applies the host field changes and the corresponding proofs about equation marks, and checks the type, definition body where applicable, and axiom dependencies of every listed declaration. Both reference packages use fresh sources on each run and can reuse their compiled artifacts. [Host field changes](comparison/host-fields.patch) · [Comparison](comparison/Compare.lean)

Every default build runs `checkGenerated`, even with warm caches. It regenerates all four pages in a temporary directory, and compares the Markdown filenames under `generated/` and every byte of each page. Both printer targets also scan this metatheory package for local filesystem paths and private references: its sources, its generated pages, and the Lean sources in its two archives. In a Git checkout the scan reads the files that Git tracks, so a file of your own may lie beside them. In an unpacked copy it reads every file of the folder. An explicit `lake build Arta` checks only the library. A document that quotes these pages supplies its own link definitions and checks its copies separately. [Release check](scripts/check_release_paths.py)

To update the pages after editing a declaration or its documentation, run both commands.

```sh
lake build printRules
lake build
```

The printer opens constructor types and structure fields in Lean's environment. It uses their bound names in the figures and executes the definitions of the builtin types. [Printer](scripts/Print.lean)

Metacircularity is a future goal. The aim is to write the proofs of T1⁺ and T2 in Arta and check them with Arta's own engine.

## Host assumptions still open

The soundness and outline theorems are proved for an abstract typed theory whose properties are hypotheses, the host assumptions in the appendix of the semantics document. Among the unresolved assumptions are strengthening, X3 (Conjecture 10 of M. Carneiro, "Lean4Lean: Verifying a Typechecker for Lean, in Lean", TYPES 2025, LIPIcs 384, https://doi.org/10.4230/LIPIcs.TYPES.2025.2; Conjecture 2.10 of its arXiv preprint 2403.14064), H4b, which rests on unique typing (Conjecture 7 of the same paper), parts of generation, X2, and the assumptions X4 and X5.
