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
  is 3.9. With it, `doctor`, `new`, `theorems`, `replay` and the check of an indexed manuscript stop with
  `SyntaxError: invalid syntax`, so install a newer Python and put it ahead of `/usr/bin` on your `PATH`;
- about 13 GiB of free disk: 3 GiB for the Lean 4.36.0 toolchain, which elan downloads the first time `lake` runs,
  and 9.4 GiB for the build and the archives it downloads. The first build took 13 minutes on Apple silicon; the
  table below gives the measurements;
- 16 GiB of memory to check a proof from Axler's section 6B, such as the worked example, and to run
  `./arta-lean replay`, which checks three of them. The build, `doctor` and the two starters passed on Linux with 7.65
  GiB.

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

After `git pull`, run both `lake` commands again. A check of an author file uses Arta Lean as it was last built, and
does not say that its source is newer.

`./arta-lean` also runs Lean with two threads, and it accepts paths relative to the directory you run it from. If that
directory lies in a Lake project, the check runs in that project. So run it in `checker/`, outside any project, or in a
project that requires `arta` ([below](#a-larger-book)). In any other project it refuses a sound file
([Known issues](#known-issues)).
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
  Let n ∈ Nat
  Then n = n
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

A check of a book passes when Lean accepts the commands and declarations of the file and the book keeps the reader's
rules. It covers that one file, without the linters that Lean runs at the end of a module, so build a book's project
with `lake build` too ([Known issues](#known-issues)). These are the main rules:

- every sentence that needs a justification has one, on its own line after `:=`, indented more deeply than its
  sentence;
- every chain's relations are aligned as a displayed equation;
- every theorem's proof corresponds to its text: a sentence that says “Hence” or cites a result uses what it says it
  uses;
- the text writes each symbol in its one spelling: `→`, `≤`, `∧`, `∀`, `fun x ↦ …`, `⋅` for multiplication, and so on;
- every declaration depends only on Lean's standard axioms and on the results the book cites;
- Lean's kernel accepts every declaration the file adds (`kernel` in the JSON record of a refusal), except `unsafe`
  declarations, which no theorem can use, and `partial` definitions, whose bodies none can use. The check asks the
  kernel itself, since Lean code can add a declaration that the kernel never saw;
- each declaration uses only what the book's imports provide. A book imports `ArtaReader`, other books and the
  Almanac's chunks under `ArtaReader.Almanac`, never Mathlib directly;
- the book holds no result proved in Lean instead of Arta, such as a `theorem`, and no command that changes what
  existing notation means, such as `notation`, `macro` or a local instance of `Add`;
- no statement or definition rests on a junk value that the check knows, such as a division by zero, unless the text
  acknowledges it ([`--junk`](#options));
- in a namespace with `arta_counterparts` declarations in scope, the check enforces numbered order for numbered proofs
  other than those marked `@[transcribes]`. If the book has several chapters, declare the counterparts in a file that
  every chapter imports, and keep the numbered results in one namespace.

The check refuses a file that holds only imports, scopes and options. It accepts a book with no declarations, and the
verdict then says `no declarations; commands checked`. It refuses a file whose module name in its Lake package is also
the name of a module that it imports, directly or through another import (`ambiguous-module` in the JSON record). When
it refuses, it prints each reason with its line, and `./arta-lean explain FILE` summarizes the rules. Each of these
typical refusals comes from one change to the starter or to [`fixtures/Forms.lean`](fixtures/Forms.lean):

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

A justification in an author file is Lean that cites; the reasoning belongs in the text. The check does not yet find
every proof step that a justification hides ([Known issues](#known-issues)).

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

Author files accept most of the sentence forms that indexed manuscripts accept ([below](#indexed-manuscripts)). They
refuse these, among others:

- `Take x = a`: write `Take a`;
- a name on a chain's first link;
- a reason before `We claim that`, `we consider the cases` or `This completes the proof`;
- a plain `Suppose` of the goal's negation: write `Suppose for a contradiction that …`;
- in a split into propositions, `Case` headings in another order than the sentence states them.

They accept these as well:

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
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  T is an isomorphism iff T is invertible
```

The heading is `Definition`, an optional number, a Lean name, and an optional title in parentheses. `Let` sentences
introduce what the phrase is about, and `Suppose` in a phrase `Definition` takes typeclass hypotheses only. The
defining sentence joins the phrase to its meaning with `iff` or `if and only if`; a bare `if` is refused. A definition
written inside a namespace is in force inside that namespace.

Once defined, the phrase is a formula like any other:

- in a statement: `Then T is an isomorphism`;
- in a proof: `Suppose T is an isomorphism`, `Choose T ∈ LinearMap V W such that T is an isomorphism`, and
  `By 3.63, T is an isomorphism, as desired`;
- in a justification, as a reference to the stated fact: `‹T is an isomorphism›`.

Its negation needs no definition: write `T is not an isomorphism`.

**Nouns and plurals.** A phrase of the form `x is a N` or `x is an N` also makes `N` a noun that `Let` can use, in
the singular and the plural, as in `Let a and b be bases`. A plural that only adds `s` needs nothing. Give any other
plural in the definition, as one word:

```lean
  v is a basis (plural bases) iff
    v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤
```

**A phrase for something Lean already defines.** An attribute gives a phrase to an existing class or constant:

```lean
attribute [local phrase "M is a commutative monoid"] CommMonoid
```

After it, `Let M be a commutative monoid` and `Suppose M is a commutative monoid` are statement sentences; `Suppose`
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
- `--junk=report` lists each use of a junk value that the check knows, such as division by zero, instead of failing on
  it. The check knows a fixed list of operations and misses others: it accepts `1 / 2 = 0` in `ℕ` without a remark.

Neither option applies to indexed manuscripts. If a file switches a check off with `set_option arta.…`, or waives one
with an attribute, it passes only with opt-outs, and the verdict names each one with its line, except in
[a few places](#what-a-passing-check-does-not-tell-you). The same goes for an `arta.…` option that a project's lakefile
sets for the whole package, and the verdict then says that the lakefile sets it. An option that cannot let a refused file pass, such as one that writes a trace, is no opt-out.
`arta.collectFailures`, which turns failures into warnings so that one build lists them all, has no effect on a check.

While Lean's option `debug.skipKernelTC` is on, Lean adds declarations without asking its kernel, so Arta Lean refuses
every theorem, definition or other declaration that stands under it, in a build as in a check. Remove the option from
the file or the lakefile. If you set it because the kernel ran out of time, split the step. A build does not ask the
kernel again, so it can miss the option where Lean code sets it inside a proof. A check does ask, and refuses the proof.

### A larger book

A larger book, Axler's chapters 1 to 9 in Arta, is in [`Corpus/Axler/`](Corpus/Axler/). Its sections use tactic blocks
in their justifications, which indexed manuscripts refuse.

In a book module that supplies indexed headings, put `set_option genCtorIdx false in` immediately before an
`inductive` declaration. Without it, Lean attaches replacement code to the constructors, and the reader of indexed
headings refuses that code.

**A book of several files in its own Lake project.** Give the project the same `lean-toolchain` as `checker/`, a `lakefile.toml` that requires the checker package, as below, and a root file `MyBook.lean` that imports the chapters, one line each, such as `import MyBook.Chapter1`.

```toml
packagesDir = "/path/to/arta/checker/.lake/packages"
name = "myBook"
defaultTargets = ["MyBook"]
allowNonModules = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
pp.unicode.fun = true
weak.linter.mathlibStandardSet = false

[[require]]
name = "arta"
path = "/path/to/arta/checker"

[[lean_lib]]
name = "MyBook"
```

Declare each chapter with `arta_book` in its namespace; chunks live only under `ArtaReader.Almanac` in the checker package. From the book's root directory, run `lake build` to build the book's modules (in a writable `checker/` clone, Lake also builds any shipped `ArtaReader.Almanac.*` chunks the book imports on demand; against a read-only `checker/`, build the needed chunks there first with `lake build ArtaReader.Almanac.<Chunk>`). The `packagesDir` line lets the book use the packages that `checker/` has already built. Without it, the first build compiles a second Mathlib, which took 20 minutes and 7.7 GiB in our test on macOS. If your project has a `lake-manifest.json` from an older release of Arta, delete that file before you build; `lake build` writes a new one. With the old one, Lake would keep using the packages in the project's own folder, or move those of `checker/` back to that release's. Then check each chapter from the book's directory with `/path/to/arta/checker/arta-lean check MyBook/Chapter2.lean`, or from the book root with `lake exe arta-lean check MyBook/Chapter2.lean`: either way, Lake keeps your workspace so chapters resolve their imports from your project as well as from `ArtaReader` and the shipped Almanac. Check the chapters, not `MyBook.lean`: `check` refuses a file that holds only imports. To clean the project, name it: `lake clean myBook`. `lake clean` alone also deletes what `checker/` has built, its Mathlib included; `lake exe cache get` and `lake build` in `checker/` bring it back.

### Updating a v0.4.0 or v0.4.1 book

From v0.4.2, statement sentences end by layout, without a final period. Delete the periods by hand; a command that
removes them is planned for v0.4.3. **Delete only the periods that end statement sentences.** Keep decimal points, and
write a decimal such as `1.` as `1.0`: the check can name the point of such a decimal
([Known issues](#what-is-refused-or-slow-though-it-is-right)).

On a file that still has statement periods, `./arta-lean check` exits `1` (`defective`). A typical message is:

```text
line 8: Delete the final period. A sentence ends by layout.
```

One run does not report every period in the file. Inside a multi-sentence declaration, the check reports one period and
leaves the remaining sentences for later runs: on v0.4.1 `starters/First.lean` (2 periods), one run reports 1 of 2
(line 8). On a longer chapter, v0.4.1 `Corpus/Axler/Ch2A.lean` (106 periods), one run reports 39 of 106 (starting at
line 24), skips a `Throughout` directive during error recovery, and adds 1 follow-on error at line 223 (unknown
namespace `Deferred`) because the failed declaration before it was not elaborated. Delete the sentence periods that it
reports, and run `./arta-lean check` again until the file is `accepted`.

The Arta engine still requires the period on a statement page, and its 11 statement pages keep theirs. Leave those pages
as they are.

v0.4.2 also refuses three kinds of justification that v0.4.0 and v0.4.1 accept. No chapter in this repository has one.

| Refused now | Example | Write instead |
| --- | --- | --- |
| A fact proved in the same proof and applied inside a pair | `And.left ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩` | A sentence that states `1 = 1`, and then `‹1 = 1›` in the pair |
| A fact quoted with `‹ ›` inside data whose type Lean finds only later | `use_plift s (id (PLift.up ‹r›))` | The fact's name, as in `use_plift s (id (PLift.up hr))` |
| A step inside a value of which `.1` takes a part, if the value quotes a fact | `use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq ‹p›))).1)` | Sentences that state `q` and `r`, and then the name of the last in place of the step |

Start each command on a line of its own. In one rare case, a command joined to the end of the line before it is dropped
without a word ([Known issues](#known-issues)).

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
     For all v ∈ V, 0 • v = 0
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

This check needs much memory. On macOS the most that we measured was 14.5 GiB, and on Linux 13.0 GiB. It passed there
with 16 GiB, and with 7.65 GiB it ended `inconclusive` ([Known issues](#known-issues)).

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
  `parallelogram`, `orthonormal_linIndep` and `orthonormal_length_dim`. `We use strong induction on …` and
  `We use induction on the size of …` need `Nat.strongRecOn`. There both are eliminators, and they cannot appear
  inside justification terms.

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
`≥`, `∧`, `∨`, `∀`, `∃`, `fun x ↦ …`, and `⋅` (U+22C5) for multiplication. Copy `⋅` from this page. Lean's extension
for VS Code has no key for it: `\cdot` types `·` (U+00B7), which Arta refuses, and the key `\*` that the check suggests
needs an extension that is not published. These are refused:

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

- Cite every fact you name (with `, and call this h`) in at least one sentence. Using `h` only inside `:= …` is
  refused.
- A chosen name may not shadow a name in scope. It may not be `this`, `ih`, `ih<x>` for a variable `<x>` in scope, a
  Lean internal name, or a citation keyword.
- `Hence`, `Thus`, `Therefore` and `So` must use a fact established since the latest standalone `Let` variable.
- Citing `this` past `Let x = …` or `Define x = …` requires the sentence's stated formulas to mention `x`.
- To cite a local definition of `x` in a contradiction, write `This contradicts x_def`.
  `This contradicts the definition of x` is currently refused.

**Occurrence.** After β- and ζ-reduction, and after unused claims and remarks are pruned, each of these must still
occur: every cited item, every contradiction supposition, every case binder, and at least one hypothesis of each
natural-number induction. So a claim that only an unused `Remark:` uses counts as unused itself, and is refused.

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

`./arta-lean replay` rechecks the published proof of each indexed theorem, one at a time, with its changed-heading and
changed-body controls, and prints a `Checked` line for each manuscript. It does not recheck the chapters of the books.
Measured shortly before v0.4.2 on macOS (Apple silicon), the replay took
1,393.73 s and peaked at 14.45 GiB of simultaneous physical memory across its process tree (up to six `lean` processes
during a section 6B proof) and 5.36 GiB maximum resident set size for a single process (`/usr/bin/time -l`). A replay
that has not finished after 70 minutes stops with `The release operation reached its time limit.` If a replay is
interrupted (Ctrl-C, a signal or a timeout), processes it started, among them `lean`, `python3`, `arta-lean` and `git`,
can be left running; end them before starting another replay. The earlier command, `./arta-check FILE T`, still checks
one manuscript, and `./arta-check` with no arguments runs the same replay. Set `ARTA_BASELINE_CHECKER` to the path of a
built v0.4.0 `checker/arta-lean` binary and run `./check-controls` to exercise the core rules, the sentence reader, the
justification guard, the heading checks and the public commands.

The indexed manuscripts read their corpus list and theorem index from the committed repository, so editing those files
in a working copy changes nothing. A copy without Git metadata fails when it tries to read the committed inputs;
author files need no Git metadata. Changing the selected toolchain, the dependency manifest or a listed chapter makes
the startup check refuse the installation. Build and run the checker at the same location, because the compiled reader
records the checkout that supplied its sources.

The [Arta Lean v0.4.0 edition notice](EDITION-v0.4.0.md) describes the rules for bare proof endings and typed
definitions. The [v0.4.2 edition notice](EDITION-v0.4.2.md) describes the end of the statement sentence's final period.

## Verdicts

Every check that runs ends in one of four verdicts, each with its exit status:

| Verdict | Exit | Meaning |
| --- | --- | --- |
| `accepted` | 0 | Every check of the selected mode passed, with the scope the verdict states |
| `defective` | 1 | The file has an error, reported with its line when the error has one. An author file that uses a form this release lacks gets this verdict too, and so can a manuscript, as one that writes `Clearly` does. |
| `unsupported` | 2 | `--theorem` names an unknown theorem, or a manuscript uses a form that the check recognizes as outside its grammar |
| `inconclusive` | 3 | The check could not complete. The record gives the reason, such as a resource limit or an unavailable checker. An indexed check that runs out of memory can say `defective` instead ([Known issues](#known-issues)). |

A check that reaches Lean's heartbeat limit reports `inconclusive` (exit 3) in either mode. Its JSON record reports
scope `no verdict`, a failed `heartbeat-limit` stage, and a reason with code `heartbeat-limit`. The reason's span
reports the source location when one is available. When the check asks Lean's kernel about an author file, it sets the
kernel a limit of its own for each declaration, and no option changes it: split a step that reaches it.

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

## Known issues

These faults of v0.4.2 are known. Lean's kernel still checks every theorem that a check accepts. What can go wrong is
that a sentence means something else than you meant, that a verdict leaves something out, or that a right text is
refused. Arta Lean's rules for a text differ in places from
[*The Definition of Arta*](../docs/definition/1-introduction.md). Footnotes there that begin “Known nonconformance”
record most of the differences found so far, and v0.4.3 records the rest.

### Write it so that it means what you mean

Arta Lean accepts these texts without a warning, and reads them differently from many readers. v0.4.1 reads them the
same way, except for the two rows marked as new. The repair is planned for v0.4.3.

| You write | Arta reads | Write instead |
| --- | --- | --- |
| `1 / 2` in an exponent, as in `(2 : ℝ) ^ (1 / 2)`; before `•`, as in `(1 / 2) • x`; or in a sum's terms, as in `1 / 1 + ⋯ + 1 / 3` | A quotient of whole numbers, rounded down. So `1 / 2` is 0, even when x is a real number. Between integers, −7/2 is −4. In `x + 1 / 2`, with x real, nothing is rounded. | `(1 / 2 : ℝ)`; in a sum, `(1 / 1 : ℝ) + ⋯ + (1 / 3 : ℝ)` |
| `x + ⋯ + n ⋅ x` | All whole numbers from x to n ⋅ x. For x = 2 and n = 3 the sum is 2 + 3 + 4 + 5 + 6 = 20. | `1 ⋅ x + ⋯ + n ⋅ x`, which is x + 2 ⋅ x + ⋯ + n ⋅ x: 12 for x = 2 and n = 3 |
| `∑ i, x i + y i` | (∑ i, x i) + y i, because a sum ends at the next +. Where i already has a meaning, this is accepted, with that i at the end. | `∑ i, (x i + y i)` |
| Arithmetic in `Fin n`, the whole numbers below n | It wraps around: `∑ i : Fin 4, i = 2` is accepted, and for the last i, `i + 1` is 0. | `(i : ℕ)`, as in `∑ i : Fin 4, (i : ℕ)` |
| `t ∈ [0, 1]` | t is 0 or 1, because the brackets write a list. | `t ∈ Set.Icc (0 : ℝ) 1` |
| `Let y`, `Let ε > 0` or `Let ε ∈ Set.Ioo 0 1`, where no set of numbers is named | A type that the page does not show, often ℕ. After `Let ε > 0` and `Suppose ε < 1` everything follows, since no natural number lies between 0 and 1. And `Let x be real` makes x a complex number. | `Let ε ∈ ℝ`, then `Suppose ε > 0` |
| `Let x ∈ ℝ, x > 0`, or `Let x ∈ ℝ and x > 0` | Two letters named x. The second is a natural number, and everything after it is about that one, so `Then x ≥ 1` is accepted. | `Let x ∈ ℝ`, then `Suppose x > 0` |
| `Suppose 0 < a, b < 1` | 0 < a and b < 1, not that both lie between 0 and 1. A theorem that you cite with such a line can claim more than its source does. | `Suppose 0 < a and a < 1`, then `Suppose 0 < b and b < 1` |
| `Let aₙ ∈ ℝ` | One number, not a sequence. A letter below the line is only part of a name, and `for all n` does not touch it. | `Let a : ℕ → ℝ`, and `a n` |
| `Suppose if a > 0, then b > 0 and b < 5` | Two suppositions: `if a > 0, then b > 0`, and `b < 5`. The word `and` ends `∃ k` too, so a k after it is an earlier k. | `∧` for one supposition, or two sentences |
| `for all x and y ∈ S`, or `Choose x and y ∈ S` | Only y is in S. | `for all x, y ∈ S`, or `Choose x, y ∈ S` |
| `Suppose S, T ⊆ U` | S has an element, and T ⊆ U. | `Suppose S ⊆ U and T ⊆ U` |
| `Suppose for all n, a < f n, a < 5, and b = 2` | For all n and all a below f n, a < 5; and b = 2. | `for all n : ℕ, a < f n`, and a sentence for each of the others |
| `for all n : ℕ, n = 0 iff (a) p, and (b) q` | The quantifier ends before `iff`: every n is 0 if and only if p and q hold. | `for all n : ℕ, (n = 0 ↔ p ∧ q)` |
| `∀ n, A ↔ B ↔ C`, or in a claim a next line that begins with `↔` | After ∀ or ∃, a second ↔ is read outside the quantifier: (∀ n, A ↔ B) ↔ C. So is one that begins the next line of a claim, even the first: (∀ n, A) ↔ B. A false claim about n can then be accepted, also in a theorem's statement. | `∀ n, (A ↔ B) ∧ (B ↔ C)`; for one equivalence `∀ n, (A ↔ B)` on one line |
| `In each case, …` after `We consider the cases of n = 0` | Arta leaves out a case that it can settle by itself, so the sentence speaks of the other case alone. | `We consider the cases n = 0 and n ≠ 0` |
| A letter that already has a meaning, as in `for every y such that y > 0` after `Let y ∈ ℕ`, or `S(3)` after a definition of `S(n)` | The earlier y or S. | A new letter |
| `Applying (fun y ↦ y ⋅ x) to both sides of h` | Arta's own variable is named x and takes the place of yours: from a = b you get a ⋅ a = b ⋅ b. | A letter other than x |
| `N(q)` after `open scoped Arta.Almanac.PrimeWeights` (new in v0.4.2) | The number of Dirichlet characters modulo q, even where your text has a function N. | Another letter for your function |
| `x ⋅ y` for vectors, or `f⁻¹` and `f < g` for functions | Entry by entry: x ⋅ y is a vector and f⁻¹ takes the value 1 / f(t) at t. `f < g` allows f(t) = g(t) for some t. | The values themselves, as in `x i ⋅ y i`; for f(t) < g(t) at every t, `∀ t, f t < g t` |
| `f is monotone` | f is nondecreasing. | For a decreasing f, the inequality itself |
| `A is an algebra over R` | A commutative algebra. | Arta has no word yet for one that need not be commutative. Write `Let A be a ring`, and state how R acts on it, law by law. |
| `u has sum s` | The series converges absolutely. | `(fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) converges to s` |
| `n is a positive modulus` (new in v0.4.2) | n is not 0. That is right for a natural number, but in ℤ it holds of −3 too. | `n > 0` |

Start each command on a line of its own. A book can register a wording for `Throughout, we apply …` with
`arta_application`. If a longer registered wording goes on with a whole command, and you join that command to the end of
the wrapped line before it, v0.4.2 can take the longer wording and drop the command without a word. No shipped book
registers such a pair. `KNOWN_WRONG_READINGS` in
[`ArtaReader/StatementPeriodControls.lean`](ArtaReader/StatementPeriodControls.lean) lists the 28 layouts found.

### What a passing check does not tell you

- **A check that is switched off.** Through v0.4.2, a file can pass with a check switched off that its verdict does not
  name. The verdict names each check that the file switches off with Lean's own `set_option arta.…`, written as a
  command, around a term or in a tactic proof. It does not name one that is switched off with `set_option` inside a
  `sym` or `grind` block or with Mathlib's `sudo set_option`, nor, in a draft, one switched off by an imported macro or
  by Lean code of its own. Before you rely on a verdict, look for these in the file, and for a draft also in the files
  that it imports. A later release will fix this.
- **A build that is out of date.** A check reads each imported chapter, and Arta Lean itself, as last built, and does
  not say when a source is newer. Run `lake build` after you edit a chapter that others import, and build again after
  `git pull`. Check a chapter from its own project: from inside another one, it is read against that project's modules.
  v0.4.1 also reads imports as last built. The fix is planned for v0.4.3.
- **A chapter that was built and never checked.** A verdict is about one file. `lake build` can build a chapter that
  `check` refuses, such as one that changes what `≤` means above its `arta_book` line, and a chapter that imports it
  can then be accepted with a text that is false as you read it. Check every chapter of a book, not only the last.
  v0.4.1 has this too. The fix is planned for v0.4.3.
- **A step inside a justification.** A justification can hide a proof step that belongs in the text, and the check
  reports one sentence justified. v0.4.2 refuses the example that v0.4.1's guide printed,
  `use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq ‹p›))).1)`, which quotes its fact. It still accepts
  others, among them a step that names the fact, as in `(hqr (hpq hp))`; one inside arithmetic, as in
  `Classical.choose (hex (hqr (hpq ‹p›))) + 1`; and one in or beside a written type, as in
  `({Classical.choose (hex (hqr (hpq ‹p›)))} : Set Nat)`. A proof written in Lean above the `arta_book` line is refused
  if it is called `theorem`, but accepted if it is called `def` or `abbrev`. v0.4.1 has this too. State each step as a
  sentence of its own. The fix is planned for v0.5.0.
- **Where a proof came from.** A book may not use data that holds a proof from a library outside its scope. The check
  misses some of it: when the library marks the data's type irreducible, when the proof lies in a pair inside a pair (a
  triple is enough) or in a similar nesting, when the data brings its own type with it, and when a part of the data is
  a proposition only at one universe level. A lemma of the book can then use the library's theorem without citing it.
  A theorem can also be taken from a library's data where no proof shows in the data's type, and a book that transcribes
  a library may use that library's data in any proof. Lean still checks the proof; what is missed is where it came
  from. If a proof uses a library's data, look up how the library defines it, and cite each result that the proof takes
  from it. v0.4.0 and v0.4.1 have this too. A later release will fix this.
  [The Definition, Chapter 7](../docs/definition/7-books-and-modules.md), lists the cases.
  Numbered order does not look into the book's own definitions: a `def` that holds the library's version of a result
  hides it from the check. v0.4.1 has this too.
- **A second meaning for a sign.** A book may not change what `+` means on ℕ, but the check misses some ways to do it:
  `abbrev Count := Nat` with `instance : Add Count`; `@[instance] def`; the same for numerals, casts and open sets; and
  a product defined for every set, as in `Define x ⋅ y = x`. Look for such lines in a book before you trust its
  formulas. v0.4.1 has this too. The fix is planned for v0.4.3.
- **A second meaning for a library's name.** A book can give a name of the library's a meaning of its own, and the check
  then takes the book's meaning in two places where the page does not show it. In `Let A ⊆ ℕ`, Arta writes the type of A
  with the name `Set`. So after `abbrev Set (_ : Type) : Type := Unit`, the theorem that any two sets of natural numbers
  are equal passes. The conditions in the table of junk values use such names too. So if a book defines its own
  `Summable` to say that the partial sums converge, `∑' n, u n` passes for every series that converges, though Lean's
  value is 0 if it does not converge absolutely. Choose another name for your own notion. v0.4.1 has this too. The fix
  is planned for v0.4.3.
- **A fact noted in a statement.** A statement can give a fact with its reason, as in `By one_is_two, (2 : ℕ) = 1`. If
  an imported book left that reason unproved, the check still counts the sentence as justified; in a proof it refuses
  the same citation. So cite such a result in the proof, and check the imported book too. v0.4.1 has this too. The fix
  is planned for v0.4.3.
- **Lean code under `where`.** A book holds no result proved in Lean, but a helper proved in Lean under `where`, after
  the proof of a theorem, is accepted and not named. With `check FILE --theorem T`, a `where` block after a proof in
  parts is not read at all; the theorem itself is checked in full. Write a helper as an Arta lemma of its own, before the
  theorem. v0.4.1 has this too. The fix is planned for v0.4.3.
- **A condition that only Lean states.** A `variable` line above a theorem can say more than the theorem's text:
  `variable (i : Fin k)` gives i < k. Such a line can also assume what is false: `variable [Fintype ℕ]` says that ℕ is
  finite, and then every theorem with a sum over ℕ in its statement can be proved. Write `Let i : Fin k` in the theorem.
  v0.4.1 has this too.
- **A value that Mathlib assigns.** The check for junk values knows a fixed list of operations and says nothing of the
  others. ζ(1), for example, is a value that Mathlib assigns at the pole of the zeta function, so suppose `s ≠ 1` where
  your text means ζ(s). v0.4.1 has this too.
- **Module linters.** Lean runs some linters once, after a file's last command. Arta Lean does not run them, so `check`
  can accept a file that Lean itself rejects because such a linter raised an error. The linters of this kind in the
  pinned Mathlib and ImportGraph only warn. Build the book with `lake build` too, which runs them.
- **A file checked from another package.** Check a file from the package that builds it. From a project that requires
  that package, the check does not know the file's library, and so accepts a book that transcribes its own library,
  which `lake build` refuses. The same can happen to a file below a linked directory that is checked by its real path,
  and to one file that two libraries build under two names.
- **An option changed inside a file.** Through v0.4.2, Arta Lean's book reader decides once for a file which classes of
  a registered pattern carry proofs, under the Lean options in force at the first declaration it judges. If a book
  changes `backward.whnf.reducibleClassField` later in the file, the check can admit an instance that it should refuse,
  or refuse one that it should admit. Keep that option the same throughout a file.
- **What the Arta engine's statement page says.** When your heading differs from the printed one, the page says that
  “the kernel checked the reworded statement equal to the registered theorem”. The engine's reader compares the two; the
  kernel never sees the page. The engine does not refuse a changed label of a part: the page shows
  `(for some norms only)` where the source has `(a)`. And the page shows no reading of the statement, though the
  Definition says that it does. v0.4.0 and v0.4.1 have this too.
- **A part's heading with a `with` clause.** In a heading such as
  `Proof that (ℝ, with the openness open_set s = IsOpen s, is a topological space)`, the check reads the clause from the
  wrong place in the file. So it refuses a right heading, with `this heading names no part of the obligation`. And if
  another clause stands at that place, it accepts a heading that says something else than its part proves. The theorem's
  statement is read correctly. Give the property a name with a definition, and put that name in the heading. v0.4.0 and
  v0.4.1 have this too. The fix is planned for v0.4.3.
- **A structure given by its operations.** In a book, the check accepts a sentence which says that a set with given
  operations is a structure, as in
  `U, with the additive identity, addition and scalar multiplication of V, is a vector space over F`. The clause may
  define what it names, as in `ℝ, with the openness open_set s = IsOpen s, is a topological space`. The Definition does
  not have this form yet, and in an indexed manuscript the check refuses it.

### What is refused or slow though it is right

- **Running `arta-lean` from another Lean project** (new in v0.4.2). What `arta-lean` does depends on the Lean project
  around the directory you run it from. In a project that does not require `arta`, `import ArtaReader` fails and a sound
  file is refused, `doctor` reports that project's toolchain, and `--help` and `new` load its lakefile, which runs its
  code and may fetch its packages. Run it from `checker/` or from your own book's project.
- **A large formula with shared parts.** When the checker compares two readings of a formula it walks the formula as a
  tree. On one large formula whose subterms are heavily shared, that comparison alone took 2,233,825 heartbeats on this
  release's checker; the checker allows a result 200,000. Whether a whole book is refused for this reason was not
  measured on this release. We know no way around this yet. The fix is planned for v0.4.3.
- **A proof with many reasons of the same kind.** The check looks for a derivation of each proof and stops after 200,000
  attempts. If it has found none by then, it calls a right proof `defective`, as if the text had an error. The message
  then says `stopped at the row bound` or, for the evident facts below,
  `the context gives no instance or field stating 0 < 2`. A wrong proof can get these messages too, so look first at the
  other messages. Every proof of the books here passes. We know three kinds of text that do not:
  - Several sentences in one claim or case that begin `Because f = (fun _ : ℕ ↦ 0), …`, if the proof goes on after that
    claim or case. How many it takes depends on the rest of the proof; four can be enough. The cause is the variable
    without a name. Write one, as in `fun k : ℕ ↦ 0`, or give the fact a label and cite it, as in `By hf, f 1 = 0`. The
    notations `{k + k | k : ℕ}` and `⋃ i ∈ I, A i` contain such a variable too; there, use the label.
  - Forty sentences that begin with an evident fact that the proof has not stated, as in `Because 0 < 2, …`. Write
    `Note 0 < 2` before them.
  - Several sentences in one claim or case that begin `Because f (n + 1) = 0, …` after `Define m = n + 1`, if the proof
    goes on after that claim or case. Here too, four can be enough. The check reads n + 1 as m there, and does not see
    at once that the proof has stated the fact. Write the name, as in `Because f m = 0, …`, or give the fact a label and
    cite it, as in `By hf, …`.

  The fix is planned for v0.4.3. v0.4.1 has this too.
- **`linarith`, `nlinarith` and `norm_num` in an indexed manuscript.** These closers find a proof, and the check then
  often refuses it, because the proof uses a lemma or an instance that Arta's list for the closer lacks. It calls the
  text `defective`, as if it had an error, and the message says `constant outside signature`. In our tests `linarith`
  and `nlinarith` failed on every claim about natural numbers and on every equality, and `norm_num` failed on most
  claims. Use `omega` for natural numbers, and `ring` for an equality that holds by algebra alone. `omega` fails in the
  same way on some claims, in our tests on those with `↔`, `%`, `/` or `∣`. It sees a fact in its brackets only if the
  proof has stated it, so state a library's fact in a sentence first and write `omega [this]`. v0.4.1 has this too.
- **A leftover period before a continuation line.** It is refused at its own line, but with Lean's message for a
  misplaced `·` or for field notation in place of “Delete the final period”. Delete the period all the same.
- **A decimal with nothing after its point,** such as `1.`. Write `1.0`. On one line, `:= f 1. x` is refused with “Put
  the next sentence on a new line”. If a formula split over two lines has a leftover period, the message may name the
  point of such a decimal, and deleting that point changes the number's type.
- **An indexed check that runs out of memory.** If the system stops a helper process of the check, the verdict is
  `inconclusive`, or `defective` as if the manuscript had an error, depending on when the process stopped. The message
  says `exited with code 137`, `resource vanished (error code: 32, broken pipe)` or `heading reader has been closed`.
  The manuscript is not at fault. Free some memory and check again.
- **An export of your own, in the Arta engine.** `arta check --export` accepts the solutions that ship with the engine.
  It refuses an export that you make from this release's corpus, even of the registered proof itself, and that refusal
  says nothing about your proof. The registered statements were made with Mathlib v4.36.0-rc1, and the corpus uses
  Mathlib v4.36.0, where some definitions beneath ℝ have changed. The engine also wants every record of its own export
  for that theorem, even those that your proof does not use, and it refuses a new lemma whose name begins with
  `Corpus.Axler`. There is no supported way around this yet. v0.4.0 and v0.4.1 have this too.
- **A statement page that you write yourself, in the Arta engine.** Start from the page that ships with the theorem. The
  engine turns away some pages that the Definition allows, such as one with `Let u, v: V`, with a tab after `Suppose`,
  with a part labeled `(ii)`, or with a byte order mark. v0.4.0 and v0.4.1 have this too.

## Commands

| Command | What it does |
| --- | --- |
| `check FILE [--not-a-book] [--prose-strict] [--junk=report\|fail] [--json]` | Check an author file |
| `check FILE --theorem T [--json]` | Check an indexed manuscript |
| `new FILE [--theorem T]` | Write a starter, never over an existing file |
| `theorems [BOOK]` | List the indexed theorems that `--theorem` accepts |
| `vocabulary` | Print the sentence forms and reserved words |
| `explain FILE [--theorem T \| --not-a-book]` | Summarize the rules for the file's mode, then check it |
| `replay` | Check the published proof of each indexed theorem again, with its controls |
| `doctor` | Diagnose the toolchain, the build, disk space and Git |
| `dev COMMAND` | Tools for working on books and on Arta Lean itself; `./arta-lean dev --help` lists them |

## Reproduce the bundles

The HTML renderer also needs Node.js and npm. With Python 3.10, also install `tomli` in the Python environment that
runs the renderer or `./check-controls`. From `checker/`, run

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

A verdict on an author file is about that file alone. The check cannot see how the modules it imports were built, so
each book or chunk that it imports needs a check of its own. It reads each of them as it was last built: after you edit
a chapter, run `lake build` before you check the chapters that import it.

## License

The checker code, the authored Lean justifications and the generated records are licensed under Apache-2.0. The corpus
chapters and the published proofs transcribe Sheldon Axler's *Linear Algebra Done Right*, fourth edition (2024),
except the proofs of `scalar_neg_smul` and `ordered_degrees_independent`, which are auxiliary proofs written for this
transcription. His text is licensed under CC BY-NC 4.0. No endorsement by Sheldon Axler is implied. Each HTML
rendering embeds Temml's MIT-licensed stylesheet, and the npm installation supplies its copyright and permission
notice. [Axler's book](https://linear.axler.net/) · [License assignments](REUSE.toml) ·
[License texts](../LICENSES/) · [Temml license in the release](../LICENSES/MIT.txt)
