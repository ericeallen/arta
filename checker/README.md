# Checking a proof with Arta

Arta reads a manuscript for one of the eleven theorems in this release. It checks that the heading states the indexed theorem, asks Lean's kernel to accept the closed proof, then checks that the written sentences and their justifications reconstruct that proof.

## Build

Install Git, elan (the Lean toolchain manager), and Python 3.10 or later. On macOS, install the Xcode command-line tools. On Linux, install a C compiler and the usual build tools. Clone the release repository with Git. From the root of the clone, run

```sh
cd checker
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

Elan selects Lean from `lean-toolchain`. Lake fetches the versions recorded in `lake-manifest.json`. The cache supplies Mathlib's compiled modules. The build command uses two Lean threads to limit memory use. It also builds `ArtaReader`'s module command-line tool (`lake exe arta --help`); to check standalone theorem manuscripts, use `./arta-check` below rather than `lake exe arta`. If macOS reports “Too many open files” while unpacking the cache, run `ulimit -n 4096` in the same shell and repeat `lake exe cache get`.

On Apple silicon with two Lean threads, a clean installation downloaded and unpacked 8,690 cache files in 1 minute 24 seconds. The first `lake build` took 45 minutes 59 seconds. The checker and correspondence `.lake` directories together occupied 9.1 GiB, including the dependency checkouts. The downloaded archives used another 0.42 GiB before removal. Elan installs the Lean toolchain separately.

## Check a manuscript

The worked example gives a second proof of Axler's Theorem 6.28. Run

```sh
./arta-check manuscripts/worked-6.28.arta.lean Corpus.Axler.orthonormal_length_dim
```

The checker reports the theorem it selected and prints

```text
Checking the manuscript against the reviewed interface for Corpus.Axler.orthonormal_length_dim.
…
Accepted Corpus.Axler.orthonormal_length_dim. The heading, kernel, independent artifact and surface checks passed.
```

Start your manuscript with the matching `Theorem` heading and its `Proof` block, omitting `import` and `namespace` commands. The checker reads the heading in the declaring chapter’s standing context, then checks the proof under that theorem’s fixed reviewed interface (`ArtaCore/Input/Manifest.lean` and `ArtaCore/Input/Frozen.lean`), not the full chapter: only declarations in the closure of that theorem’s reviewed seeds (with declared eliminators in `closers.txt` and, for the five admission examples, `interfaceSeeds` in `checker-record.json`) are in scope, and the target theorem and its library counterparts are excluded. Unqualified `re` and `im` (`RCLike.re`, `RCLike.im`) are opened only for `norm_basic`, `orthogonality_zero`, and `orthonormal_length_dim`. Native recursors of types in the reviewed signature (including `Nat.rec`) are available for induction, whereas `Nat.recAux` and `Nat.strongRecOn` (needed for `We proceed by strong induction on …` and `We proceed by induction on the size …`) are declared only in the five admission interfaces (`norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep`, `orthonormal_length_dim`), where they are eliminators and cannot appear inside justification terms. [Published proof of 6.28](manuscripts/orthonormal_length_dim/proof.arta.lean)

Beyond the core rules in [*The Core Semantics of Arta*](../semantics/README.md), a manuscript must follow the prototype’s surface, spelling, and occurrence rules:

- **Heading division.** Keep the published heading’s division of parameters between its opening `Let`/`Suppose` sentences and its conclusion; moving a quantifier across that boundary can make the heading check refuse an equivalent statement, and declaration modifiers or explicit universe binders on headings are outside the prototype.
- **Justifications and the nine library closers.** Tactic blocks (`by …`) are forbidden. A justification is a Lean term, a tuple `⟨…⟩`, or one of the nine declared closers: `rw [e₁, …]` (at least one entry; write `h.symm` rather than `← h`, and an optional final proof rewrites or closes by `exact`), `simp only [e₁, …]` (`only` and brackets required, `[]` allowed), `ring` (no facts), `linarith` or `linarith [e₁, …]`, `nlinarith` or `nlinarith [e₁, …]`, `omega` (no facts), `norm_num` or `norm_num [e₁, …]`, `absurd [p, q]` (two proofs), and `trans [p₁, p₂, …]` (at least two proofs). Any closer argument list must be written as a single bracketed list `[...]`.
- **Canonical spellings and formula restrictions.** Both prose formulas and justifications must use Arta’s single spelling per operator: `→`, `↔`, `≤`, `≥`, `∧`, `∨`, `∀`, `∃`, `fun x ↦ …`, and `⋅` (`\cdot`) for multiplication; ASCII variants (`->`, `<->`, `<=`, `>=`, `/\`, `\/`, `forall`, `exists`, `=>`), `λ`, `*`, `$`, `<|`, `|>`, `|>.`, `·`/`.` sections, Boolean operators in propositional positions, and `Type`/`Type*`/`Sort`/`Sort*` are refused, as are pattern-matching lambdas, destructuring binders, predicate existentials (`∃ P`), `∑` filters, and default binder values. Stated formulas additionally forbid `this`, `‹…›` quotations, local fact or library result names, declared eliminators, prefix applications of infix operators, non-native instance overrides, and `True`, `False`, or propositional `⊤`/`⊥` in any authored proposition subformula or propositional binder/choice domain (they remain allowed in data values such as `Let P = ¬ False`).
- **Named witnesses (`Take`).** Write `Take x = a` only when the nearest written statement of the current goal binds `x` at its exposed `∃` or `∃!` in the text you wrote. The theorem heading supplies initial binder names, which carry through `Let`, `Suppose`, `First suppose` / `Conversely, suppose`, and labeled parts (`Proof of (a)`, `Proof of existence`); a `Proof that φ` heading, `It suffices to show φ`, or `We claim that φ` replaces them with the names written in `φ`, and `Choose x …` supplies `x` on its existence obligation. If the existential comes from unfolding a defined predicate, uses `_`, or is built by elaboration (as in `Exists (Iff (b := p))`), no written binder is visible and the checker refuses `Take x = a` with ``Take has no visible existential binder here; write `Take a` ``; if the visible binder is `y ≠ x`, it refuses with `Take names x, but the existential binder is y`. After weak-head reduction, `Take` also requires the existential’s predicate to be a syntactic lambda.
- **Citations, names, normalized occurrence, and chains.** Every explicitly named fact (`and call this h`, `which we call h`) must be cited in at least one sentence; using `h` only inside `:= …` is refused. Chosen names may not shadow an in-scope name or use `this`, `ih`, `ih<x>` for an in-scope variable `<x>`, Lean internal names, or citation keywords. After β/ζ-reduction and pruning unused non-remark claims, every cited item, contradiction supposition, case binder, and at least one hypothesis of each natural-number induction must still occur; `Hence`/`Thus`/`Therefore`/`So` must use a fact established since the latest standalone `Let` variable; and citing `this` past `Let x = …` or `Define x = …` requires the sentence’s stated formulas to mention `x`. To cite a local definition of `x` in a contradiction, write `This contradicts x_def` (`This contradicts the definition of x` is currently refused). Omit any completion sentence after a sentence that already ends the proof explicitly. In multi-step calculation chains, write the first relation infix and align every continuation relation to the column of that first operator; keep source files in NFC UTF-8 without bidirectional or invisible control characters.
- **Supported sentence fragment.** The prototype covers single-group `Let` (`Let x : τ`, `Let x ∈ D`, goal-typed `Let x`, and definitions `Let x = t` / `Define x = t`), `Suppose` (implication, `Suppose not`, `Suppose, for a contradiction, that φ`, and paired `First suppose` / `Conversely, suppose`), claims and aligned chains, `We claim that`, interior claim `Remark:`, `It suffices to show`, single-witness `Choose` (over a type or `Set α`) and single-index pointwise choice (without an explicit prefix domain), single-witness `Take` (without a justification), `Adding t to both sides` of an equation, binary propositional case splits, multipart proofs, and induction (whose `such that` conditions must already be local facts or conjuncts). Other surface forms — such as `Because`/`Since`, `, taking …`, `, which implies …`, `since` or `for every` on chain links, naming intermediate chain links, multi-witness `Choose` or `Take`, multi-group proof `Let`, constructor `We consider the cases of` on data variables, non-claim `Remark:`, and bare completion in multipart proofs — are refused with a message naming the form.

To check your own proof, supply its file path and the qualified or short theorem name from `Corpus.Axler` (`zero_smul`, `scalar_neg_smul`, `linear_map_zero`, `ordered_degrees_independent`, `pythagoras`, `norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep`, `bessel`, `orthonormal_length_dim`; note that the `bessel_6_26` folder’s theorem name is `bessel`, or `Corpus.Axler.bessel`). To replay the eleven published manuscripts and their changed-heading and changed-body controls, run `./arta-check`. A successful replay prints a `Checked` line for each manuscript. [Theorem index](ArtaCore/Examples/release-theorems.tsv)

Run `./check-controls` to exercise the core rules, sentence reader, heading checks and public commands.

The checker reads its corpus list and theorem index from the committed repository, so editing those files in a working copy changes nothing. A copy without Git metadata fails when it tries to read the committed inputs. Changing the selected toolchain, the dependency manifest, or a listed chapter makes the startup check refuse the installation. Build and run the checker at the same location, since the compiled reader records the checkout that supplied its sources.

## Reproduce the bundles

The HTML renderer also needs Node.js and npm. For Python 3.10, install `tomli` in the Python environment used to run the renderer. From `checker/`, run

```sh
npm ci --prefix scripts/render/mathml
python3 ArtaCore/Examples/replay_bundles.py .cache/examples
```

Open `.cache/examples/README.md` to browse the results. Each replay needs a fresh or empty output directory. Each example contains its original listing, the checked proof, the HTML rendering, the source map, the list of closers, two checker records, and a README. The text and JSON records identify the local implementation revision.

In the five admission records, `coreRevision` is `"1.0"`, the version of the calculus printed in *The Core Semantics of Arta*. The separate `recordCommit` field identifies the checker that produced the record.

## Package layout

`ArtaCore/` implements the core calculus described in the release semantics and formalized in its metatheory. `ArtaReader/` contains the surface-language reader and its Almanac. Its correspondence proofs live in the separate Lean package `artaSemantics` under `correspondence/`. [Core semantics](../semantics/README.md) · [Metatheory](../metatheory/README.md)

## Trusted reader

Written formulas are read by Lean core and the nine pinned libraries Mathlib, Batteries, Aesop, Qq, ProofWidgets, Plausible, LeanSearchClient, importGraph and Cli. The release also supplies the Arta library, including the Almanac, and the reader’s correspondence package (`artaSemantics` in `checker/correspondence/`). The startup check authenticates 25 corpus modules and their compiled imports. [Dependency pins](lake-manifest.json) · [Corpus manifest](ArtaCore/Input/release-corpus.tsv)

## License

The checker code, the authored Lean justifications and the generated records are licensed under Apache-2.0. The corpus chapters and nine of the manuscripts transcribe Sheldon Axler's *Linear Algebra Done Right*, fourth edition (2024). His text is licensed under CC BY-NC 4.0. No endorsement by Sheldon Axler is implied. The proofs of `scalar_neg_smul` and `ordered_degrees_independent` are auxiliary proofs written for this transcription. Each HTML rendering embeds Temml's MIT-licensed stylesheet. The npm installation supplies its copyright and permission notice. [Axler's book](https://linear.axler.net/) · [License assignments](REUSE.toml) · [License texts](../LICENSES/) · [Temml license in the release](../LICENSES/MIT.txt)
