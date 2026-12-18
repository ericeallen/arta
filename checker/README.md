# Arta Lean

Arta Lean checks proofs written in Arta. Its command is `arta-lean`, and this directory is its Lean package.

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

## Build

You need:

- Git, and on macOS the Xcode command-line tools, or on Linux a C compiler and the usual build tools;
- [elan](https://github.com/leanprover/elan), the Lean toolchain manager. Its README says how to install it;
- Python 3.10 or later, first on your `PATH` as `python3`. The `python3` that comes with the Xcode command-line tools
  is 3.9. With it, `./arta-lean` stops at once with `SyntaxError: invalid syntax`, so install a newer Python and put
  it ahead of `/usr/bin` on your `PATH`;
- about 13 GiB of free disk: 3 GiB for the Lean 4.36.0 toolchain, which elan downloads the first time `lake` runs,
  and 9.4 GiB for the build and the archives it downloads. The first build took 13 minutes on Apple silicon; the
  table below gives the measurements.

Clone the repository with Git. Its `main` branch is the latest release, and each release is also a tag.

```sh
git clone https://github.com/ericeallen/arta
cd arta/checker
lake exe cache get
LEAN_NUM_THREADS=2 lake build
./arta-lean doctor
```

1. Elan selects Lean from `lean-toolchain`, and Lake fetches the versions recorded in `lake-manifest.json`.
2. `lake exe cache get` downloads Mathlib's compiled modules. If macOS reports “Too many open files” while it unpacks
   them, run `ulimit -n 8192` in the same shell and repeat `lake exe cache get`.
3. `LEAN_NUM_THREADS=2 lake build` uses two Lean threads. By default it builds `arta-lean`, what the examples need, and Axler chapters
   1–6. The [book targets](Corpus/README.md) build the later chapters, the separate excerpts and the research papers.
4. `./arta-lean doctor` prints the Lean toolchain the package requires, the free disk space, the versions of `lake`
   and `lean`, and whether the built package is present. It then says whether indexed manuscripts and the replay are
   ready, which needs a Git clone.

`./arta-lean` also runs Lean with two threads, and it accepts paths relative to the directory you run it from.
`./arta-lean --help` lists every command and option, and `./arta-lean check --help` describes one command.

| Clean default installation | What it built | First `lake build` | Installed `.lake` directories |
| --- | --- | ---: | ---: |
| Lean 4.36 | `arta-lean`, the manuscript checker, and Axler chapters 1–6 (32 corpus modules) | 13 min 21 s | 8.97 GiB |
| Published Lean 4.33 release | `arta`, the manuscript checker, and 25 indexed Axler corpus modules | 45 min 59 s | 9.1 GiB |

Both measurements used Apple silicon and two Lean threads. The disk figures include dependency checkouts in the
checker and correspondence `.lake` directories. Elan keeps the Lean toolchain outside the clone, and it takes another
3.0 GiB.

- **Lean 4.36.** The run began with a fresh clone and an empty cache. Before the first build, fetching the
  dependencies and downloading and unpacking 9,117 cache files took 49 seconds. The archives occupied another
  0.45 GiB.
- **Published Lean 4.33.** The installation used older dependency versions. It reported 1 min 24 s for 8,690 cache
  files and 0.42 GiB of archives.

## Two kinds of file

Arta Lean checks two kinds of file. You choose the kind when you check, and a check never falls back from one to the
other.

| | An author file | An indexed manuscript |
| --- | --- | --- |
| What you write | A book of your own theorems and their proofs | A new proof of an indexed theorem |
| Start it with | `./arta-lean new FILE` | `./arta-lean new FILE --theorem T` |
| Check it with | `./arta-lean check FILE` | `./arta-lean check FILE --theorem T` |
| The file holds | `import ArtaReader`, a namespace, `arta_book`, theorems and proofs | The theorem's heading, `Proof`, and the proof's sentences: no imports or namespace |
| Justifications | Citing terms, or `by` with citations and one closing tactic | Terms, tuples, or one of nine closers written without `by` |
| What runs | Lean runs the whole file, then Arta Lean checks it | Arta Lean reads the file as data, and Lean checks the proof it builds |
| A pass covers | The file's theorems, the book's scope and its axioms | The selected theorem alone |
| Needs Git | No | Yes |

An author file states what it proves, so its pass makes no claim that it proves an indexed theorem. An indexed
manuscript is checked against the theorem's reviewed heading and interface, so its pass does make that claim.

## Author files

`./arta-lean new MyBook.lean` writes this book, which checks as it stands:

```lean
import ArtaReader

namespace FirstBook

arta_book

Theorem reflexive
  Let n ∈ Nat.
  Then n = n.
Proof
  Then n = n, as desired
    := rfl

end FirstBook
```

Rename the namespace, state your theorems in Arta, and prove them. Then run

```sh
./arta-lean check MyBook.lean
```

Arta Lean first prints its warning on stderr, because the check runs the file's Lean code. It then prints the mode,
what the verdict covers, and the verdict, naming the file by its full path:

```text
Arta Lean · author file · book
/home/you/MyBook.lean: accepted — 1 sentence justified, proofs correspond to their text, standard axioms only
```

A check of a book passes when Lean accepts the file and all of the following hold:

- every sentence that needs a justification has one, on its own line after `:=`, indented more deeply than its
  sentence;
- every chain's relations are aligned as a displayed equation;
- every theorem's proof corresponds to its text: a sentence that says “Hence” or cites a result uses what it says it
  uses;
- the text writes each symbol in its one spelling: `→`, `≤`, `∧`, `∀`, `fun x ↦ …`, `⋅` for multiplication, and so on;
- every declaration depends only on Lean's standard axioms and on the results the book cites;
- each declaration uses only what the book's imports provide. A book imports `ArtaReader`, other books and the
  Almanac's chunks under `ArtaReader.Almanac`, never Mathlib directly.

The check refuses a file with nothing to check. When it refuses, it prints each reason with its line, and
`./arta-lean explain FILE` summarizes the rules. Each of these typical refusals comes from one change to the starter or
to [`fixtures/Forms.lean`](fixtures/Forms.lean):

| Change | Reason |
| --- | --- |
| `:= rfl` becomes `:= True.intro` | `line 12: Type mismatch` |
| `Then n = n,` becomes `By missing, n = n,` | ``line 11: no result or hypothesis is named `missing` `` |
| `:=` moved onto the sentence's line | ``line 11: `:=` does not begin its own line`` |
| `axiom extra : False` added | `line 7: FirstBook.extra depends on nonstandard axioms` |
| `∧` written `/\` | ``line 33: `/\` is refused: Arta text writes each symbol one way`` |
| An import of `Mathlib.Data.Nat.Notation` | ``line 6: this book imports `Mathlib.Data.Nat.Notation`, which is neither a ArtaReader book nor a chunk`` |
| `arta_book` removed | ``line 1: this file is missing a book declaration: declare `arta_book` in its namespace, or check it with `--not-a-book`, which labels the draft scope unchecked`` |

### Drafts

A file without `arta_book` is not a book. `./arta-lean check FILE --not-a-book` checks it anyway, and its verdict says
**scope unchecked**, in the text and in the JSON record. A draft can never pass as a book.
[`fixtures/Draft.lean`](fixtures/Draft.lean) is the starter without its book declaration.

### Sources and cited results

A book that transcribes a source names it: `arta_book source Examples transcribing Init.Data.List`. A result that the
book cites without proving it carries its citation in its heading and has no proof, as
`Theorem identity (cited: Basics, Theorem 1)` does in [`fixtures/Forms.lean`](fixtures/Forms.lean). A passing check
lists every cited result its declarations rest on. A cited result that is given a proof is refused.

### Justifications

A justification in an author file is Lean that cites; the reasoning belongs in the text. Known issue: in v0.4.0 and
v0.4.1 a justification can hide a proof step inside the receiver of a data projection, for example
`use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq ‹p›))).1)`, and the check reports one sentence justified.

A justification takes one of these forms:

- a term that applies a result to stated facts and values, such as `identity n` or `(‹a = b›).symm`;
- stated facts assembled with `⟨…⟩`;
- a result's arguments passed with `fun`;
- `by`, followed by citation steps (`rw [h]`, `simp [h]`, `exact t`, `unfold f`) and at most one closing tactic, in
  Lean's own syntax, as in `by linarith [h]`.

What a closing tactic needs depends on the tactic:

| Closing tactic | What it needs |
| --- | --- |
| `simp`, `simp_all`, `assumption`, `decide` | Nothing more: they are not procedures. |
| `omega`, `linarith`, `nlinarith`, `positivity`, `ring`, `norm_num` | The Almanac chunk that declares the procedure, which the refusal names. For example, `by omega` needs `import ArtaReader.Almanac.IntegerArithmetic`. |
| `gcongr`, `field_simp` | A draft checked with `--not-a-book`. They are procedures too, but no shipped Almanac chunk declares them, so a book refuses them and the refusal can name no chunk. In a book, cite the results the step uses instead. |

Structural tactics and terms are refused, such as `cases`, `induction`, `by_cases`, `have`, `calc`, `intro`,
`constructor`, `refine`, `match` and `if`. Write the split, the induction or the intermediate fact as a sentence of its
own.

### Sentence forms

Author files accept every sentence form that indexed manuscripts accept ([below](#indexed-manuscripts)), and these as
well:

- `Because` and `Since`;
- `, which implies that`;
- `Take` with several witnesses and a justification;
- `We consider the cases of n`, with a case for each constructor;
- `Similarly`;
- justifications written as tactic blocks (`:= by …`).

The two kinds of file spell tactics and closers differently, so a tactic or closer justification moved from one to the
other must be rewritten; plain term justifications, such as `:= this` or a lemma application, work in both. An author
file writes Lean's tactic inside `by`, as in `:= by omega`. An indexed manuscript writes its closer without `by`, as in
`:= omega [h]`.

[`fixtures/Forms.lean`](fixtures/Forms.lean) shows each of these sentence forms,
[`Corpus/Axler/Ch1B.lean`](Corpus/Axler/Ch1B.lean) (line 107) shows tactic blocks, and `./arta-lean vocabulary` lists
the sentence forms and reserved words. `Without loss of generality` needs Mathlib's tactic, so
[`fixtures/Wlog.lean`](fixtures/Wlog.lean) is a draft. The Arta engine is not committed to forms that only author
files accept.

### Definitions and phrases

An author file can define a notion and then use it in words. The definition's last sentence gives the phrase and what
it means. This is Definition 3.69 of [`Corpus/Axler/Ch3D.lean`](Corpus/Axler/Ch3D.lean):

```lean
Definition 3.69 Isomorphism (isomorphism)
  Let V be a vector space over F.
  Let W be a vector space over F.
  Let T be a linear map from V to W.
  T is an isomorphism iff T is invertible.
```

The heading is `Definition`, an optional number, a Lean name, and an optional title in parentheses. `Let` sentences
introduce what the phrase is about, and `Suppose` in a phrase `Definition` takes typeclass hypotheses only. The
defining sentence joins the phrase to its meaning with `iff` or `if and only if`; a bare `if` is refused. A definition
written inside a namespace is in force inside that namespace.

Once defined, the phrase is a formula like any other:

- in a statement: `Then T is an isomorphism.`
- in a proof: `Suppose T is an isomorphism`, `Choose T ∈ LinearMap V W such that T is an isomorphism`, and
  `By 3.63, T is an isomorphism, as desired`;
- in a justification, as a reference to the stated fact: `‹T is an isomorphism›`.

Its negation needs no definition: write `T is not an isomorphism`.

**Nouns and plurals.** A phrase of the form `x is a N` or `x is an N` also makes `N` a noun that `Let` can use, in
the singular and the plural, as in `Let a and b be bases.` A plural that only adds `s` needs nothing. Give any other
plural in the definition, as one word:

```lean
  v is a basis (plural bases) iff
    v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤.
```

**A phrase for something Lean already defines.** An attribute gives a phrase to an existing class or constant:

```lean
attribute [local phrase "M is a commutative monoid"] CommMonoid
```

After it, `Let M be a commutative monoid.` and `Suppose M is a commutative monoid.` are statement sentences; `Suppose`
needs `M` introduced first, whereas `Let` introduces `M` itself. Four rules apply:

- the constant must already be in scope, from `ArtaReader`, another book or an Almanac chunk. A book cannot import
  Mathlib directly;
- each hole in the pattern must match the constant's parameter name (`M` here, the parameter of `CommMonoid`);
- the attribute line cannot come directly before a `Theorem` or `Definition` heading, because Lean would read the
  heading's words as more names. Put a Lean command or a docstring between them;
- the attribute gives the singular noun only. It declares no plural.

With `--prose-strict`, a sentence whose text writes the Lean predicate where a phrase exists is an error: write
`T is an isomorphism`, not `Isomorphism T`. Indexed manuscripts do not accept `Definition`.

### Options

- `--prose-strict` turns the five prose findings into errors; otherwise they are warnings. The five are a visible
  `False`, a closing with no reason, a statement's proof name in the text, a raw predicate where a phrase applies, and
  a `By definition` that hides a hypothesis.
- `--junk=report` lists each use of a junk value, such as division by zero, instead of failing on it.

Neither option applies to indexed manuscripts. If a file switches a check off with `set_option arta.…`, or waives one
with an attribute, it passes only with opt-outs, and the verdict names each one with its line.

### A larger book

A larger book, Axler's chapters 1 to 6 in Arta, is in [`Corpus/Axler/`](Corpus/Axler/). Its sections use tactic blocks
in their justifications, which indexed manuscripts refuse.

In a book module that supplies indexed headings, put `set_option genCtorIdx false in` immediately before an
`inductive` declaration. Without it, Lean attaches replacement code to the constructors, and the reader of indexed
headings refuses that code.

This release documents books of one file, which import `ArtaReader`, its Almanac chunks and the books in this package.
Books of several files of your own follow in a later release.

## Indexed manuscripts

An indexed manuscript is a new proof of an indexed theorem, one whose statement has been reviewed. Checking one needs
a Git clone.

1. Choose a theorem. `./arta-lean theorems` lists the indexed theorems, each with a short description:

   ```text
   Indexed targets for --theorem. Citable names depend on each reviewed interface.
   Corpus.Axler.zero_smul  Theorem 1.30, the number 0 times a vector.
   Corpus.Axler.scalar_neg_smul  `(-a) • x = -(a • x)`; the listing gives no theorem number.
   …
   ```

   `--theorem` takes the short or the qualified name. The theorem `bessel` is published as the example `bessel_6_26`.
   [Theorem index](ArtaCore/Examples/release-theorems.tsv)

2. Write the heading. `./arta-lean new MyProof.arta --theorem zero_smul` copies the published heading and its `Proof`
   line:

   ```text
   Theorem 1.30 zero_smul (the number 0 times a vector)
     For all v ∈ V, 0 • v = 0.
   Proof
   ```

3. Write the proof's sentences below `Proof`, indented.

4. Check it:

   ```sh
   ./arta-lean check MyProof.arta --theorem zero_smul
   ```

The worked example gives a second proof of Axler's Theorem 6.28:

```sh
./arta-lean check manuscripts/worked-6.28.arta.lean --theorem orthonormal_length_dim
```

```text
Arta Lean · indexed manuscript · selected theorem only
Corpus.Axler.orthonormal_length_dim: accepted — The heading, kernel, independent artifact and surface checks passed.
```

[Published proof of 6.28](manuscripts/orthonormal_length_dim/proof.arta.lean)

### What the proof may use

The check reads the heading in the standing context of the chapter that declares the theorem. It then checks the proof
under that theorem's fixed reviewed interface (`ArtaCore/Input/Manifest.lean` and `ArtaCore/Input/Frozen.lean`), not
under the full chapter:

- Only declarations in the closure of the theorem's reviewed seeds are in scope, together with the eliminators declared
  in `closers.txt` and, for `norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep` and
  `orthonormal_length_dim`, the `interfaceSeeds` in the example's `checker-record.json`.
- The target theorem and its library counterparts are excluded.
- Unqualified `re` and `im` (`RCLike.re`, `RCLike.im`) are opened only for `norm_basic`, `orthogonality_zero` and
  `orthonormal_length_dim`.
- Native recursors of types in the reviewed signature, `Nat.rec` among them, are available for induction.
- `Nat.recAux` and `Nat.strongRecOn` are declared only in the interfaces of `norm_basic`, `orthogonality_zero`,
  `parallelogram`, `orthonormal_linIndep` and `orthonormal_length_dim`. `We proceed by strong induction on …` and
  `We proceed by induction on the size …` need them. There they are eliminators, and they cannot appear inside
  justification terms.

### The rules a manuscript follows

Beyond the core rules in [*The Core Semantics of Arta*](../semantics/README.md), a manuscript follows these rules of
surface, spelling and occurrence.

**Heading division.** Keep the published heading's division of parameters between its opening `Let` and `Suppose`
sentences and its conclusion. Moving a quantifier across that boundary can make the heading check refuse an
equivalent statement. Declaration modifiers and explicit universe binders on headings are not supported.

**Justifications and the nine library closers.** Tactic blocks (`by …`) are forbidden, and none of an author file's
tactics is accepted. A justification is a Lean term, a tuple `⟨…⟩`, or one of the nine declared closers. A closer is
written bare or followed by exactly one bracketed list of terms, with no tactic syntax inside the brackets:

- `rw [e₁, …]` takes at least one entry. It rewrites the goal by the entries and closes it by reflexivity, or rewrites
  by all but the last and closes with the last as a proof. Write `h.symm` rather than `← h`.
- `simp only [e₁, …]` needs both `only` and the brackets; `[]` is allowed.
- `ring` takes no facts.
- `linarith`, `nlinarith` and `norm_num` are written bare or with `[e₁, …]`, and use only the facts or lemmas listed.
- `omega` is written bare or with `[e₁, …]`, as in `omega [‹¬ i.val < k.val›, this]` in the
  [published proof of `ordered_degrees_independent`](manuscripts/ordered_degrees_independent/proof.arta.lean).
- `absurd [p, q]` takes exactly two proofs: `p` of a proposition and `q` of its negation.
- `trans [p₁, p₂, …]` takes at least two proofs and chains them by transitivity.

**Spellings.** Both prose formulas and justifications use Arta's single spelling for each operator: `→`, `↔`, `≤`,
`≥`, `∧`, `∨`, `∀`, `∃`, `fun x ↦ …`, and `⋅` (`\cdot`) for multiplication. These are refused:

- the ASCII variants `->`, `<->`, `<=`, `>=`, `/\`, `\/`, `forall`, `exists` and `=>`;
- `λ`, `*`, `$`, `<|`, `|>`, `|>.`, and `·` or `.` sections;
- Boolean operators in propositional positions;
- `Type`, `Type*`, `Sort` and `Sort*`;
- pattern-matching lambdas, destructuring binders, predicate existentials (`∃ P`), `∑` filters and default binder
  values.

**Stated formulas.** A stated formula also may not contain:

- `this`, `‹…›` quotations, or the name of a local fact or a library result;
- declared eliminators;
- prefix applications of infix operators;
- non-native instance overrides;
- `True`, `False`, or a propositional `⊤` or `⊥`, in any subformula of a proposition you write or in a propositional
  binder or choice domain. They remain allowed in data values, such as `Let P = ¬ False`.

**Named witnesses (`Take`).** Write `Take x = a` only when the nearest written statement of the current goal binds `x`
at its exposed `∃` or `∃!` in the text you wrote.

- The theorem heading supplies the first binder names. They carry through `Let`, `Suppose`, `First suppose` and
  `Conversely, suppose`, and labeled parts (`Proof of (a)`, `Proof of existence`).
- A `Proof that φ` heading, `It suffices to show φ` or `We claim that φ` replaces them with the names written in `φ`.
- `Choose x …` supplies `x` on its existence obligation.
- If the existential comes from unfolding a defined predicate, uses `_`, or is built by elaboration (as in
  `Exists (Iff (b := p))`), no written binder is visible. The checker then refuses `Take x = a` with
  ``Take has no visible existential binder here; write `Take a` ``.
- If the visible binder is `y ≠ x`, it refuses with `Take names x, but the existential binder is y`.
- After weak-head reduction, `Take` also requires the existential's predicate to be a syntactic lambda.

**Citations and names.**

- Cite every fact you name (with `and call this h` or `which we call h`) in at least one sentence. Using `h` only
  inside `:= …` is refused.
- A chosen name may not shadow a name in scope. It may not be `this`, `ih`, `ih<x>` for a variable `<x>` in scope, a
  Lean internal name, or a citation keyword.
- `Hence`, `Thus`, `Therefore` and `So` must use a fact established since the latest standalone `Let` variable.
- Citing `this` past `Let x = …` or `Define x = …` requires the sentence's stated formulas to mention `x`.
- To cite a local definition of `x` in a contradiction, write `This contradicts x_def`.
  `This contradicts the definition of x` is currently refused.

**Occurrence.** After β- and ζ-reduction, and after unused claims that are not remarks are pruned, each of these must
still occur: every cited item, every contradiction supposition, every case binder, and at least one hypothesis of each
natural-number induction.

**Endings, chains and source files.**

- Omit any completion sentence after a sentence that already ends the proof explicitly.
- In a calculation chain of several steps, write the first relation infix, and align every continuation relation to the
  column of that first operator.
- Keep source files in NFC UTF-8, without bidirectional or invisible control characters.

**Supported sentences.** Indexed manuscripts accept these forms:

- single-group `Let`: `Let x : τ`, `Let x ∈ D`, and goal-typed `Let x`;
- definitions with an inferred type (`Let x = t` or `Define x = t`) or an explicit type (`Let x : τ = t` or
  `Define x : τ = t`);
- `Suppose`: implication, `Suppose not`, `Suppose, for a contradiction, that φ`, and paired `First suppose` and
  `Conversely, suppose`;
- claims and aligned chains, `We claim that`, and an interior claim `Remark:`;
- `It suffices to show`;
- single-witness `Choose`, over a type or `Set α`, and single-index pointwise choice without an explicit prefix domain;
- single-witness `Take`, without a justification;
- `Adding t to both sides` of an equation;
- binary propositional case splits;
- multipart proofs;
- induction, whose `such that` conditions must already be local facts or conjuncts.

Other surface forms are refused with a message that names the form. Among them are `Because` and `Since`,
`, taking …`, `, which implies …`, `since` or `for every` on chain links, naming intermediate chain links, multi-witness
`Choose` or `Take`, multi-group proof `Let`, constructor `We consider the cases of` on data variables, a `Remark:` that
is not a claim, and bare completion in multipart proofs.

### Refusals, the replay and the controls

A manuscript that writes `import` or `namespace`, cites its own theorem, or uses a tactic block is refused at the stage
that finds it, and the verdict names the stage.

`./arta-lean replay` checks every published proof again, with its changed-heading and changed-body controls, and prints
a `Checked` line for each manuscript. The earlier command, `./arta-check FILE T`, still checks one manuscript, and
`./arta-check` with no arguments runs the same replay. `./check-controls` exercises the core rules, the sentence
reader, the heading checks and the public commands.

The indexed manuscripts read their corpus list and theorem index from the committed repository, so editing those files
in a working copy changes nothing. A copy without Git metadata fails when it tries to read the committed inputs;
author files need no Git metadata. Changing the selected toolchain, the dependency manifest or a listed chapter makes
the startup check refuse the installation. Build and run the checker at the same location, because the compiled reader
records the checkout that supplied its sources.

The [Arta Lean v0.4.0 edition notice](EDITION-v0.4.0.md) describes the rules for bare proof endings and typed
definitions.

## Verdicts

Every check that runs ends in one of four verdicts, each with its exit status:

| Verdict | Exit | Meaning |
| --- | --- | --- |
| `accepted` | 0 | Every check of the selected mode passed, with the scope the verdict states |
| `defective` | 1 | The file has an error, reported with its line when the error has one |
| `unsupported` | 2 | The file uses a form or a target this release does not check, such as an unknown theorem |
| `inconclusive` | 3 | The check could not complete. The record gives the reason, such as a resource limit or an unavailable checker. |

A check that reaches Lean's heartbeat limit reports `inconclusive` (exit 3) in either mode. Its JSON record reports
scope `no verdict`, a failed `heartbeat-limit` stage, and a reason with code `heartbeat-limit`. The reason's span
reports the source location when one is available.

Some failures come before any check, and they print no verdict and no record. A command-line error, such as an unknown
option, exits 2 with the usage on stderr. `./arta-lean` exits 3 with a message on stderr when Lake or the built checker
is missing.

With `--json`, a check prints one JSON object on stdout instead of the text above, and warnings stay on stderr. Its
fields are:

- `schemaVersion` (1), `track` (`arta-lean`) and `trust` (`cooperative`);
- `mode`: `F` for an author file, `M` for an indexed manuscript;
- `scope`, `target`, `stages` and `qualifications`;
- `reasons`, each with `code`, `message` and `span`. A `span` gives `line` and `endLine`, one-based and inclusive, or is
  `null` when the reason has no location;
- `status` and `summary`.

[The release guide](scripts/README.md#check-records) describes each field. A program should read the record and the
exit status, never the text. It must expect no record at all after a failure that comes before the check, and treat a
missing record as a failure, never as a pass.

## Commands

| Command | What it does |
| --- | --- |
| `check FILE [--not-a-book] [--prose-strict] [--junk=report\|fail] [--json]` | Check an author file |
| `check FILE --theorem T [--json]` | Check an indexed manuscript |
| `new FILE [--theorem T]` | Write a starter, never over an existing file |
| `theorems [BOOK]` | List the indexed theorems that `--theorem` accepts |
| `vocabulary` | Print the sentence forms and reserved words |
| `explain FILE [--theorem T \| --not-a-book]` | Summarize the rules for the file's mode, then check it |
| `replay` | Check every published proof again, with its controls |
| `doctor` | Diagnose the toolchain, the build, disk space and Git |
| `dev COMMAND` | Tools for working on books and on Arta Lean itself; `./arta-lean dev --help` lists them |

## Reproduce the bundles

The HTML renderer also needs Node.js and npm. With Python 3.10, also install `tomli` in the Python environment that
runs the renderer. From `checker/`, run

```sh
npm ci --prefix scripts/render/mathml
python3 ArtaCore/Examples/replay_bundles.py .cache/examples
```

Each replay needs a fresh or empty output directory. Open `.cache/examples/README.md` to browse the results. Each
example contains its original listing, the checked proof, the HTML rendering, the source map, the list of closers, two
checker records and a README. The text and JSON records identify the local implementation revision.

In the records of `norm_basic`, `orthogonality_zero`, `parallelogram`, `orthonormal_linIndep` and
`orthonormal_length_dim`, `coreRevision` is `"1.0"`, the version of the calculus printed in *The Core Semantics of
Arta*. The separate `recordCommit` field identifies the checker that produced the record.

## Package layout

- `ArtaCore/` implements the core calculus that the release semantics describes and its metatheory formalizes, and
  checks indexed manuscripts.
- `ArtaReader/` contains the surface-language reader that checks author files, and its Almanac. The reader's
  correspondence proofs live in the separate Lean package `artaSemantics`, under `correspondence/`.
- `starters/` holds the files `new` writes, and `fixtures/` the published examples of each mode.

[Core semantics](../semantics/README.md) · [Metatheory](../metatheory/README.md) · [Release guide](scripts/README.md)

## What a check trusts

Lean 4.36.0, its kernel and nine pinned libraries supply the trusted reader for written formulas. The pinned libraries
are Mathlib, Batteries, Aesop, Qq, ProofWidgets, Plausible, LeanSearchClient, importGraph and Cli. The release also
supplies the Arta library, including the Almanac, and the reader's correspondence package (`artaSemantics` in
`checker/correspondence/`). The startup check authenticates 25 corpus modules and their compiled imports.
[Dependency pins](lake-manifest.json) · [Corpus manifest](ArtaCore/Input/release-corpus.tsv)

An author file's Lean code runs during its check, as it would under `lake build`, and so does the code of every book it
imports. That is why Arta Lean is for cooperative authors: a file can run any program Lean can, and nothing it prints
is evidence. An indexed manuscript is read as data, but its check still runs the corpus's Lean. Check only files and
books whose code you would build. The Arta engine runs none of the author's code.

## License

The checker code, the authored Lean justifications and the generated records are licensed under Apache-2.0. The corpus
chapters and the published proofs transcribe Sheldon Axler's *Linear Algebra Done Right*, fourth edition (2024),
except the proofs of `scalar_neg_smul` and `ordered_degrees_independent`, which are auxiliary proofs written for this
transcription. His text is licensed under CC BY-NC 4.0. No endorsement by Sheldon Axler is implied. Each HTML
rendering embeds Temml's MIT-licensed stylesheet, and the npm installation supplies its copyright and permission
notice. [Axler's book](https://linear.axler.net/) · [License assignments](REUSE.toml) ·
[License texts](../LICENSES/) · [Temml license in the release](../LICENSES/MIT.txt)
