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
  is 3.9. With it, `doctor`, `new`, `theorems`, `render`, `replay` and the check of an indexed manuscript stop with
  a Python error, such as `SyntaxError: invalid syntax`, so install a newer Python and put it ahead of `/usr/bin`
  on your `PATH`;
- about 14 GiB of free disk, with 3 GiB for the Lean 4.36.0 toolchain, which elan downloads the first time `lake` runs,
  and up to 10 GiB for the build and the archives it downloads. On a Mac with Apple silicon the first build took
  19 to 46 minutes, depending on what else was running. In a Linux container it took 19 to 33 minutes.
  With Mathlib and the other packages compiled already, as after an update, a
  build took 17 minutes on a Mac. The table below has v0.4.0's time on a quiet Mac;
- 16 GiB of memory on Linux, and more than 16 GB on a Mac, to check a proof from Axler's section 6B, such as the worked
  example, and to run `./arta-lean replay`, which checks three of them. On macOS these took up to 15.7 GiB. So a Mac
  with 16 GB is too small to count on, and we have not tried one. On Linux a container with 16 GiB was enough for both,
  with about 1 GiB left. The build, `doctor` and the two starters passed on Linux with 7.65 GiB.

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
   and `lean`, and whether the built package is present and as new as the sources. It then says whether indexed
   manuscripts and the replay are ready, which needs a Git clone.

After `git pull`, run both `lake` commands again. Until then a check of an author file can say that its imports are out
of date ([Verdicts](#verdicts)), and `./arta-lean doctor` says that the build is older than the sources.

`./arta-lean` also runs Lean with two threads, and it accepts paths relative to the directory you run it from. You can
run it from any directory. `check FILE` works in the Lake project that holds the file, which must require `arta`
([below](#a-larger-book)), or in `checker/` if no project holds it. `--help`, `new`, `doctor` and `theorems` read no
project.
`./arta-lean --help` lists every command and option, and `./arta-lean check --help` describes one command.

| Clean default installation | What it built | First `lake build` | Installed `.lake` directories |
| --- | --- | ---: | ---: |
| Lean 4.36 | `arta-lean`, the manuscript checker, and Axler chapters 1–6 (32 corpus modules) | 13 min 21 s | 9.07 GiB |
| Published Lean 4.33 release | `arta`, the manuscript checker, and 25 indexed Axler corpus modules | 45 min 59 s | 9.1 GiB |

Both measurements used Apple silicon and two Lean threads. The disk figures include dependency checkouts in the
checker and correspondence `.lake` directories. Elan keeps the Lean toolchain outside the clone, and it takes another
3.0 GiB.

- **Lean 4.36.** The run began with a fresh clone and an empty cache. Before the first build, fetching the dependencies
  and downloading and unpacking 9,117 cache files took 49 seconds. The archives occupied another 0.45 GiB. The times are
  v0.4.0's, on a quiet Mac, and the disk figures v0.4.3's.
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
  Then n = n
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
rules. The check reads each command, and checks it, names it in the verdict or refuses the file. There is one rare
exception: on a wrapped line, a longer registered wording of `Throughout` can absorb the next command
([known issue](#write-it-so-that-it-means-what-you-mean)). A check covers that one file and not the chapters that it
imports, so check each of those too ([Known issues](#known-issues)). These are the main rules:

- every sentence that needs a justification has one, on its own line after `:=`, indented more deeply than its
  sentence;
- every chain's relations are aligned as a displayed equation;
- every theorem's proof corresponds to its text: a sentence that says “Hence” or cites a result uses what it says it
  uses. But `omega` reads every fact in scope, and can count one as used that the claim does not need;
- the text writes each symbol in its one spelling: `→`, `≤`, `∧`, `∀`, `fun x ↦ …`, `⋅` for multiplication, and so on;
- every declaration depends only on Lean's standard axioms and on the results the book cites;
- Lean's kernel accepts every declaration the file adds (`kernel` in the JSON record of a refusal), except `unsafe`
  declarations, which no theorem can use, and `partial` definitions, whose bodies none can use. The check asks the
  kernel itself, since Lean code can add a declaration that the kernel never saw;
- each declaration uses only what the book's imports provide. A book imports `ArtaReader`, other books and the
  Almanac's chunks under `ArtaReader.Almanac`, never Mathlib directly;
- the book holds no result proved in Lean instead of Arta, such as a `theorem`;
- what already has a meaning gets no second one: no command may give a sign another meaning at a type where it has
  one, no formula may use a sign in another meaning than its first there, no text may name a function or a number S if
  it also writes a notation such as `S(3)`, and a book's Lean setup may hold only the commands, attributes and options
  that the check lists. A second meaning that differs only in Lean's universe still passes, and so does the second `+`
  of a field that is also supposed to be an algebra ([Known issues](#known-issues));
- no statement or definition rests on a junk value that the check knows, such as a division by zero, unless the text
  [acknowledges it](#values-outside-an-operations-domain). Two parts of a text that supply each other's condition can
  still hide one ([Known issues](#known-issues));
- in a namespace with `arta_counterparts` declarations in scope, the check enforces numbered order for the proofs of
  numbered theorems, except those marked `@[transcribes]`. It does not enforce it for the proof of a numbered
  definition ([Known issues](#known-issues)). If the book has several chapters, declare the counterparts in a file that
  every chapter imports, and keep the numbered results in one namespace.

So `+` keeps its meaning on ℕ and on every abbreviation of ℕ. An `instance` in the setup may give `+` a meaning on a
type of the book's own, and a definition in a sentence may give a sign its first meaning on any type. Where two chapters
each give `+` a meaning on one type, a book that imports both may use neither. On functions, sequences, pairs and tables
only the signs of a vector space, = and ≤ have a meaning already, so a book may define a product `A ⋅ B` of tables.
After a definition of `S(n)`, the letter S is free in every text that does not write `S(3)`. A number r may stand beside
`r(h, x, y)`, which nobody takes for a product. The check asks Lean whether a sign has a meaning already. A formula does
not show which cast it takes, so a second one from one type to another is refused where a command gives it, and one for
every type of a class has to be from or to a type of your own. What two casts in a row come to is not checked. Where
Lean stops at a limit before it can tell, the verdict is `inconclusive`, and the file may raise that limit.

A book or a draft may set only `maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats`,
`synthInstance.checkSynthOrder`, `genCtorIdx`, and the options of `linter`, `pp`, `trace`, `profiler`, `diagnostics` and
`arta`. With any other, Lean could read a formula in another way. It may not set `maxRecDepth` or
`synthInstance.maxHeartbeats` below Lean's default, and no formula may set an option. The lists are `setupCommands`,
`setupAttributes` and `setupOptions` in [`ArtaReader/Setup.lean`](ArtaReader/Setup.lean).

The check refuses a file that holds only imports, scopes and options, even beside an `arta_book`. It accepts a book that
declares nothing but has another command, such as an `export`, and a chunk that holds only its imports. The verdict then
says `no declarations; commands checked`. The check refuses a file whose module name in its Lake package is also
the name of a module that it imports, directly or through another import (`ambiguous-module` in the JSON record). It
refuses an import that spells a module's name otherwise than the disk spells the name of its source file, as
`import Shop.Leaf` for `Shop/leaf.lean` (`misspelled-import`): a Mac's disk opens the file all the same, and Linux's
does not.

When the check refuses, it prints each reason with its line. Each of these typical refusals comes from one change to the
starter or to [`fixtures/Forms.lean`](fixtures/Forms.lean):

| Change | Reason |
| --- | --- |
| `:= rfl` becomes `:= True.intro` | `line 12: Type mismatch` |
| `Then n = n` below `Proof` becomes `By missing, n = n` | ``line 11: no result or hypothesis is named `missing` `` |
| `:=` moved onto the sentence's line | ``line 11: `:=` does not begin its own line`` |
| `axiom extra : False` added | `line 7: FirstBook.extra depends on nonstandard axioms` |
| `∧` written `/\` | ``line 33: `/\` is refused: Arta text writes each symbol one way`` |
| An import of `Mathlib.Data.Nat.Notation` | ``line 6: this book imports `Mathlib.Data.Nat.Notation`, which is neither an ArtaReader book nor a chunk`` |
| `arta_book` removed | ``line 1: this file is missing a book declaration: declare `arta_book` in its namespace, or check it with `--not-a-book`, which labels the draft scope unchecked`` |

### Drafts

A file without `arta_book` is not a book. `./arta-lean check FILE --not-a-book` checks it anyway, and its verdict says
**scope unchecked**, in the text and in the JSON record. A draft can never pass as a book.
[`fixtures/Draft.lean`](fixtures/Draft.lean) is the starter without its book declaration. In a draft too, nothing
gets a second meaning: the check refuses an `instance` that changes `+` on ℕ, a formula whose `+` had another meaning
before, and a `notation`, a `macro` or an attribute that changes how formulas are read.

A proof that holds `sorry` is open. No file passes while a proof in it is open or rests on an open result, of the same
file or of an imported one. But the check reads the text of a proof that only rests on open results, with their
statements taken as given, so you can repair the text before those results are proved. The message names the open
results with their files, and says whether that text has a fault. The check cannot read the text of a proof that uses a
definition or an instance whose value is computed with a `sorry`, and then it says so.

### Numbers, and what a chunk brings

`import ArtaReader` brings Lean's logic, `Nat` and little else. With this import alone, `Let x ∈ ℝ` is refused, and Lean
says only that it does not know the identifier `ℝ`. Everything else comes from the Almanac's *chunks*, which are the
files under [`ArtaReader/Almanac/`](ArtaReader/Almanac/). A chunk brings notation, words and results, and also the
chunks that it imports itself.

| To work with | Add |
| --- | --- |
| `ℕ` and Lean's results on it, such as `Nat.add_comm` | `import ArtaReader.Almanac.LeanLibrary.Nat` |
| `ℕ` and `ℤ`, with divisibility | `import ArtaReader.Almanac.Naturals` |
| `ℝ` and `ℚ`, and all that `Naturals` brings | `import ArtaReader.Almanac.Reals` |
| `ℂ`, and all that `Reals` brings | `import ArtaReader.Almanac.Complex` |
| `Throughout, let F be ℝ or ℂ` | `import ArtaReader.Almanac.RealOrComplex`, and below the imports the line `open scoped Arta.Almanac.RealOrComplex` |

Some words and signs of a chunk are read only after such an `open scoped` line. If a phrase of the chunk
`ArtaReader.Almanac.X` is refused although the book imports the chunk, add `open scoped Arta.Almanac.X`. In Arta Lean,
`open scoped` can also activate scoped instances, where
[the Definition, §7.1](../docs/definition/7-books-and-modules.md#71-books-chapters-and-items), speaks of notation alone.

### Sources and cited results

A book that transcribes a source names it: `arta_book source Examples transcribing Init.Data.List`. A result that the
book cites without proving it carries its citation in its heading and has no proof, as
`Theorem identity (cited: Basics, Theorem 1)` does in [`fixtures/Forms.lean`](fixtures/Forms.lean). A passing check
lists every cited result its declarations rest on. A cited result that is given a proof is refused.

### Justifications

A justification in an author file is Lean that cites; the reasoning belongs in the text. The check does not yet find
every proof step that a justification hides ([Known issues](#known-issues)).

A justification takes one of these forms:

- a term that applies a result to stated facts and values, such as `identity n` or `(‹a = b›).symm`. Leave out a
  variable of the result's own `Let` if one of its facts or a later variable mentions it: Lean finds it. So
  `subspace_neg` in [`Corpus/Axler/Ch1C.lean`](Corpus/Axler/Ch1C.lean), which has `Let U ⊆ V`,
  `Suppose U is a subspace of V` and `Let u ∈ U`, is cited with its two facts alone, as
  `subspace_neg ‹Subspace U› ‹w ∈ U›`;
- stated facts assembled with `⟨…⟩`;
- a result's arguments passed with `fun`;
- `by`, followed by citation steps (`rw [h]`, `simp [h]`, `exact t`, `unfold f`) and at most one closing tactic, in
  Lean's own syntax, as in `by linarith [h]`.

What a closing tactic needs depends on the tactic:

| Closing tactic | What it needs |
| --- | --- |
| `simp`, `simp_all`, `assumption`, `decide` | Nothing more: they are not procedures. |
| `omega`, `linarith`, `nlinarith`, `positivity`, `ring`, `norm_num` | The chunk that declares it, and a chunk for its numbers, as shown below. |
| `gcongr`, `field_simp` | A draft checked with `--not-a-book`. They are procedures too, but no shipped Almanac chunk declares them, so a book refuses them and the refusal can name no chunk. In a book, cite the results the step uses instead. |

The chunk `ArtaReader.Almanac.Calculation` brings all six procedures. A book on numbers imports three chunks:

```lean
import ArtaReader
import ArtaReader.Almanac.Calculation
import ArtaReader.Almanac.LeanLibrary.Nat
import ArtaReader.Almanac.Reals
```

Then `omega` works on ℕ and ℤ, the other five work on ℝ, and `linarith`, `nlinarith`, `ring` and `norm_num` work on ℕ
and ℤ too. There `positivity` proves some claims and is refused for others, such as `0 ≤ n ^ 2 + 1`. Write
`Nat.zero_le _` on ℕ, and `by nlinarith` on ℤ. A book on whole numbers can import `Naturals` in place of `Reals`.
`norm_num` is then refused for a comparison in ℕ, such as `2 < 3`, and `by omega` proves it.

Where a statement supposes an ordered field K, `linarith` on K needs the chunk `Naturals` as well: it alone registers a
result that such a proof uses.

To allow fewer procedures, import in place of `Calculation` only the chunk that declares the one you need:
`IntegerArithmetic` declares `omega`, and `RingIdentities` declares `ring` and `norm_num`. `OrderedArithmetic` declares
`linarith`, `nlinarith` and `positivity`, imports `RingIdentities`, and is needed where `norm_num` proves a comparison.
If the declaring chunk is missing, only the refusal of `omega` names it. For the other five, Lean says `unknown tactic`.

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
- no `Take` for a witness that the claim already names: where the statement or a claim writes the goal
  `there exists k ∈ ℕ such that φ k`, and the statement or a sentence has introduced k, `Then φ k, as desired` closes
  it. Everywhere else write `Take k` first, as where a definition says that k exists.
  [The table](#updating-a-book-from-v043) has an example of each such place;
- `We consider the cases of n`, with a case for each constructor;
- `Similarly`;
- justifications written as tactic blocks (`:= by …`).

**Cases.** A split into claims names each of them, and gives on the next line the reason why one of them holds. A claim
and its negation need no reason: write `We consider the cases n = 0 and n ≠ 0`. The negation stands second, after `and`
without a comma, and the page shows that it is one. It strikes through the sign of a relation, as in `a ≠ b` or `a ∉ S`,
and it says `is not` of a notion. Any other negation it says in words, such as `it is not the case that p`,
`neither p nor q` or `there is no n such that …`, or writes as `¬ p` in a formula that keeps its signs. Without a
reason, each case also settles every `if n = 0`, and a case that this proves is left out of the text.

If one of two such cases takes a single sentence, a book often announces nothing. Write `If x = 0, then …`, and then
`Now suppose x ≠ 0` with `:= by inspection` on the next line and the rest of the proof indented below it. There
`by inspection` has Arta Lean find the short proof that the first sentence settles the case x = 0.

**Names.** No sentence binds a name in scope again, in a statement, after `Throughout` or in a proof. A step's label is
a name as well, so after `Let A be a set` no step is labeled `(A)`. The rule holds for a variable of a `Throughout` in
every proof up to the `end` of its section, also where the statement does not use it, and for a name that a `Definition`
of the same file defines, as `c` in `Define c = 5`. A quantifier, a sum or a function inside a formula may reuse the
letter of an earlier variable, within the limits of
[the Definition, §3.2](../docs/definition/3-abstract-syntax.md#32-proofs): after `Let n ∈ ℕ`, `∃ n : ℕ, n > 2` speaks of
a new n. It cannot reuse the name of a definition that depends on a variable of a `Throughout`. To say more about a
variable, write `Let x ∈ ℝ be such that x > 0`, or `Suppose x > 0` as a sentence of its own. And a bound is read before
its variable is bound, so in `Let x ∈ S` the set S cannot speak of x.

The two kinds of file spell tactics and closers differently, so a tactic or closer justification moved from one to the
other must be rewritten; plain term justifications, such as `:= this` or a lemma application, work in both. An author
file writes Lean's tactic inside `by`, as in `:= by omega`. An indexed manuscript writes its closer without `by`, as in
`:= omega [h]`.

[`fixtures/Forms.lean`](fixtures/Forms.lean) shows each of these sentence forms,
[`Corpus/Axler/Ch1B.lean`](Corpus/Axler/Ch1B.lean) (line 107) shows tactic blocks. `Without loss of generality` needs
Mathlib's tactic, so [`fixtures/Wlog.lean`](fixtures/Wlog.lean) is a draft. The Arta engine is not committed to forms
that only author files accept.

`./arta-lean vocabulary` prints every sentence form with a description, the reserved words, and the spellings that Arta
Lean refuses, such as `->` for `→`. The descriptions come from the reader's source code, so they also use names from
there that no document explains.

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

The heading is `Definition`, an optional number, a Lean name, and an optional title in parentheses. The number has one
point, as in `1.2` or `1.10`, and may have the letter of a part, as in `1.2(a)`. A whole number such as `1` is refused,
and so is `1.1.1`. The same holds for the number of a `Theorem`. `Let` sentences
introduce what the phrase is about, and `Suppose` in a phrase `Definition` takes typeclass hypotheses only. The
defining sentence joins the phrase to its meaning with `iff` or `if and only if`; a bare `if` is refused. A definition
written inside a namespace is in force inside that namespace.

Once defined, the phrase is a formula like any other:

- in a statement: `Then T is an isomorphism`;
- in a proof: `Suppose T is an isomorphism`, `Choose T ∈ LinearMap V W such that T is an isomorphism`, and
  `By 3.63, T is an isomorphism, as desired`;
- in a justification, as a reference to the stated fact: `‹T is an isomorphism›`.

Its negation needs no definition: write `T is not an isomorphism`.

A subject that is more than a name stands in parentheses, as in `(n + n) is twice a number` and
`(U k) is a subspace of V`. Without them the check refuses the phrase, and says where to put them.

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

### Values outside an operation's domain

In Lean every operation has a value for every argument: x / 0 is 0, and 2 - 3 is 0 in ℕ. Such a *junk value* says nothing
about mathematics. So the check refuses a statement or a definition with an operation whose argument may lie outside its
domain, such as `1 / (x - 2)` where nothing says that x ≠ 2. It finds simple conditions by itself: after `Suppose x > 3`
it accepts `1 / (x - 2)`. Otherwise, repair the text in the first of these ways that fits:

1. **State the condition.** Add `Suppose x - 2 ≠ 0` to the statement.
2. **Prove the condition.** If it holds but the check does not see it, prove it before, in a theorem marked
   `@[junk_condition]`. After this one, the check accepts `1 / (x ^ 2 + x + 1)`:

   ```lean
   open Arta.Almanac.Reals

   @[junk_condition]
   Theorem denominator_nonzero
     Let x ∈ ℝ
     Then x ^ 2 + x + 1 ≠ 0
   Proof
     We have 0 < x ^ 2 + x + 1
       := by nlinarith [real_square_nonnegative (x + 1 / 2)]
     Hence x ^ 2 + x + 1 ≠ 0
       := positive_nonzero this
   ```

   State the condition as the text has it. To apply such a theorem, the check unfolds only definitions that are marked
   `[reducible]` or `[instance_reducible]`, as an `abbrev` and an instance are. An ordinary `Definition` stays folded.
   The exception is a theorem for the domain that a book gives an application, such as "q is a polynomial" for q(T): it
   may need a definition unfolded.

3. **Name the convention.** If your source uses the value on purpose, say so in the statement, as in
   `Then, under total real division, x / 0 = 0`. The chunks give each convention its name, on a line that begins with
   `register_junk_convention`. In `Naturals` it is `truncated natural subtraction`, and `Reals` has six, among them
   `total real division` and `total square root at a negative argument`. A sentence of a proof cannot name one.
4. **Waive the check.** Write `@[junk_ok "why"]` on the line above the heading, or `junk_ok "why" (x / 0)` in place of
   `x / 0`. The first form covers the statement and the proof, the second only the place where it stands. So take the
   first if a sentence of the proof repeats the formula. The verdict lists every waiver. A
   [rendered page](#render-your-book) names the first form under its title and above the theorem. It shows the second
   only where it stands, in the formula.

### Style

The check accepts many wordings that no book would print. Among accepted wordings, choose by these rules:

- Cite a result by its number. If it has none, state the fact that gives the step, as in `Because n ≠ 0, 0 < n`, and
  leave the result's Lean name to the justification.
- End a proof with `, as desired` where your source does, and where the last sentence is not the goal in the goal's own
  words.
- Write `Clearly` only where your source does and the check accepts it.
- Announce two cases p and not p only if each of them takes more than one sentence.
- Name the definition that a step unfolds, as in `By the definition of double, double 3 = 3 + 3`.

If you transcribe a source that uses one of the accepted wordings, keep the source's.
[A rubric](../plugins/arta/skills/arta-style/references/rubric.md) has the whole list, as questions by which to grade a
text.

### Options

- `--prose-strict` turns the five prose findings into errors; otherwise they are warnings. The five are a visible
  `False`, a closing with no reason, a statement's proof name in the text, a raw predicate where a phrase applies, and
  a `By definition` that hides a hypothesis.
- `--junk=report` lists each use of a junk value that the check knows, such as division by zero, instead of failing on
  it. The check knows a fixed list of operations and misses others: it accepts `1 / 2 = 0` in `ℕ` without a remark.

Neither option applies to indexed manuscripts. If a file switches a check off, with `set_option arta.…` or in any other
way, or waives one with an attribute, it passes only with opt-outs, and the verdict names each one with its line. The
same goes for an `arta.…` option that a project's lakefile sets for the whole package, and the verdict then says that
the lakefile sets it. An option that cannot let a refused file pass, such as one that writes a trace, is no opt-out.
The verdict also lists each name that an `open … renaming` gives, with its line: after `open Nat renaming succ → pred`,
the text writes `pred` for `Nat.succ`. The file passes all the same.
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

Give your library a name that no package it requires uses for one. `Corpus` is taken, by the checker's own examples. With
that name `lake build` and `check` still find your files, but `lake env lean` looks for them in the checker's `Corpus`, and
fails.

Keep both `autoImplicit` lines. With `true` there, the check accepts a statement in parts that uses a name it never
declares, such as r in `(b) p ∨ r`, where q was meant. Lean adds “for every r”. The verdict does not say so, and a page
shows r as if the text had introduced it. With `false`, the check refuses the statement and names r. The fix is planned
for v0.5.0.

Declare each chapter with `arta_book` in its namespace. The shipped chunks are under `ArtaReader.Almanac` in the checker package, and a project can have [chunks of its own](#chunks-of-your-own-project). From the book's root directory, run `lake build` to build the book's modules (in a writable `checker/` clone, Lake also builds any shipped `ArtaReader.Almanac.*` chunks the book imports on demand; against a read-only `checker/`, build the needed chunks there first with `lake build ArtaReader.Almanac.<Chunk>`). The `packagesDir` line lets the book use the packages that `checker/` has already built. Without it, the first build compiles a second Mathlib, which took 20 minutes and 7.7 GiB in our test on macOS. The first `lake build` of a new project also runs a step of Mathlib's own, which calls `lake exe cache get` to download Mathlib's compiled modules, and the build stops if that fails. If you have them already, or no network, run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build` that first time. If your project has a `lake-manifest.json` from an older release of Arta, delete that file before you build; `lake build` writes a new one. With the old one, Lake would keep using the packages in the project's own folder, or move those of `checker/` back to that release's. Then check each chapter with `/path/to/arta/checker/arta-lean check MyBook/Chapter2.lean`, or from the book root with `lake exe arta-lean check MyBook/Chapter2.lean`: either way, the check works in your project, so chapters resolve their imports from it as well as from `ArtaReader` and the shipped Almanac. After you edit a chapter, run `lake build` before you check the chapters that import it: until then the check gives no verdict on them ([Verdicts](#verdicts)). Check the chapters, not `MyBook.lean`: `check` refuses a file that holds only imports. Once the chapters pass, check the book as a whole with [`dev citations`](#the-citations-and-order-of-a-book). To clean the project, name it: `lake clean myBook`. `lake clean` alone also deletes what `checker/` has built, its Mathlib included; `lake exe cache get` and `lake build` in `checker/` bring it back.

### Chunks of your own project

A book cannot import Mathlib. If no shipped chunk has a result that the book needs, its project can have a chunk of its
own, an *external chunk*: a Lean module that says `arta_chunk external` in its namespace and proves what the book will
cite.

```lean
import ArtaReader.Libraries
import Mathlib.Algebra.Ring.Parity

namespace MyBook.Chunks.Parity

arta_chunk external

theorem even_mul_succ (n : Nat) : 2 ∣ n * (n + 1) := Nat.two_dvd_mul_add_one n

end MyBook.Chunks.Parity
```

A chapter then writes `import MyBook.Chunks.Parity` and justifies a sentence with
`MyBook.Chunks.Parity.even_mul_succ n`. **A book that imports such a chunk is accepted only if you consent to the chunk,
and then on its author's word.**

**Consent.** `check`, `explain`, `render` and `dev scope` refuse a book for each external chunk that it imports, directly
or through another module, even if it uses nothing of the chunk:

```text
this book imports external chunk `MyBook.Chunks.Parity`, which is not trusted: pass `--trust-chunks <prefix>` only if you have inspected `MyBook.Chunks.Parity` and its imports
```

`--trust-chunks MyBook.Chunks` consents to every external chunk whose name begins with `MyBook.Chunks`. A prefix counts
whole words, so `MyBook.Chunk` consents to none of them. Put a comma between two prefixes. A prefix that matches no chunk
of the book changes nothing, and the check does not mention it.

**What the verdict then covers.** Its scope is `book (external chunks)`, not `book`. It names each chunk, and its
summary ends with `1 external chunk trusted (chunk internals unchecked)`. Three things about the chunks and their
imports are not checked:

- which results they use. If the book transcribes a library, a chunk can rest on the library's proof of the very result,
  or of a later one;
- their Lean setup, such as an `include` that gives a theorem a hypothesis which its text does not show;
- which rules they give to automation. One `attribute [simp]` in a chunk can let `by simp` close a step that the book
  could not close without it.

The check still finds every axiom and every `sorry` behind what the book uses. If the book declares counterparts, the
check follows its order through the chunks' theorems, but not into their definitions or into the other modules that they
import. It lists the chunk theorems that each result uses, but not chunk data that holds a proof. A later release will
check the chunks themselves. Until then, read each chunk and its imports before you consent.

**Books that are built.** `arta-lean dev scope MyBook.Chapter1 MyBook.Chapter2` judges the scope of each book by itself,
and nothing else: it finds no axiom and no `sorry`, so use `check` for those. For a book that passes with your consent,
it prints the chunks and what was not checked on standard error. `--assume M` judges each book as if it imported M too,
and a refusal then says that the book `imports or assumes external chunk` M. `dev certify` asks for the same consent as
`check`, and its last line on standard error counts the chunks that it takes on trust. `dev citations` asks for no
consent, and does not say that a chunk is unchecked.

**What consent does not allow.** These are refused with any `--trust-chunks`:

- a shipped chunk that is not the installation's own (`forged-chunk` in the JSON record). A check looks for `ArtaReader`
  modules in the installation, so it does not find an `ArtaReader.Almanac.Mine` in your project;
- an external chunk whose name begins with the same word as a library that the book transcribes (`overlapping-chunk`).
  `Source.Chunks.Copy` is one for a book that says `arta_book transcribing Source`, or that marks a result
  `@[transcribes Source.right_zero]`. Name the chunk under your own library;
- a proof such as `Source.box.property`, which takes a theorem out of the data of a library that the book transcribes,
  except in a result marked `@[transcribes]`. A chunk's `arta_plumbing "…" sources Source.box` does not change this.

**Writing one.** A library in your project's lakefile must contain the chunk's file: the library `MyBook` above contains
`MyBook/Chunks/Parity.lean`. If none does, the chunk cannot be checked by itself, and the refusal says so. The chunk's
name may not begin with a word that Lean, Mathlib or Arta Lean uses, such as `Std`, `Mathlib` or `ArtaReader`. With
`arta_plumbing`, a chunk can also let its books use a library's instances and data without citing them: it registers
each by name, in one of the forms that [`ScopeRegistry.lean`](ArtaReader/ScopeRegistry.lean) gives. The commands
`arta_theory` and `register_junk_convention` are for Arta Lean's own chunks only.

`arta-lean check MyBook/Chunks/Parity.lean` checks a chunk by itself and needs no consent. The scope is then
`external chunk, scope unchecked`: Lean accepts the chunk, and it has no `sorry` and no axiom beyond Lean's three. That
is no verdict on a book.

### Render your book

`render` makes web pages of chapters that `check` accepts. It needs Node.js 18.13 or later (<https://nodejs.org>), which
sets the formulas. `./arta-lean doctor` says whether it is there.

For a page of one chapter, run this from the book's directory:

```sh
/path/to/arta/checker/arta-lean render MyBook/Chapter2.lean
```

`render` checks the chapter as `check` does, and writes the page `Chapter2.html` in the current directory. Any web
browser opens it. If `check` refuses the chapter, there is no page: `render` gives the same reasons and the same exit
status.

For the whole book, give the file that imports its chapters:

```sh
/path/to/arta/checker/arta-lean render MyBook.lean
```

This writes the directory `MyBook-html`. Its front page, `index.html`, lists the chapters in the order of their
imports, and each has a page. Where a chapter cites a result of another one, the citation is a link. `render` checks one
chapter after the other, and says when each check starts and ends. If a chapter is refused, or if a file changes before
the pages are done, it writes nothing. So run `lake build` first: a chapter that imports one which has changed since it
was built gets no verdict ([Verdicts](#verdicts)).

The top of each page says what was checked, what is only cited, and what is taken as given. A thin blue line at the left
marks the text that was checked. On a draft the line is gray, since nothing there was checked. No comment is checked,
not even one that stands inside a sentence, beside the line. There it is set in gray italics, and in a PDF in small
sans-serif type.

- **The book's own file holds only imports and plain comments,** `/- … -/`. With text in `/-! … -/`, such as a title,
  it is taken for a chapter. Put a title or an introduction in a chapter of its own, such as `MyBook/Preface.lean`, and
  import that one first.
- **A chapter of a book may hold text alone,** in `/-! … -/`. Its page then says that nothing in it was checked. For a
  page of that chapter by itself, add `--draft`, since `check` refuses a file of text alone.
- **A formula in a comment stands between backticks.** With a TeX command in it, such as `` `\sqrt{2} > 1` ``, it is read
  as TeX. Without one, such as `` `n + 0 = n` ``, it is read as the chapter's own formulas are, and shown as code if it
  is none. If some TeX cannot be set, `render` names each such formula with its chapter and line, and writes nothing.
- **A program may read the formulas of a page.** The element of each formula has two attributes: `title` is the formula
  as the chapter has it, and `data-tex` is the TeX that it was set by.
- **A license header does not show.** A comment such as `/- Copyright … -/` above the imports stays off the page.
- **Some files get no page,** and `render` names them: a file that holds only imports and plain comments, and a chapter
  that another chapter imports but the book does not.

| Option | What it does |
| --- | --- |
| `-o OUT` | Give the page or the directory another name. `render` never replaces anything: if the name exists, it stops before the first check. |
| `--only RESULT` | Show only this result of a chapter, by its number or its Lean name. Repeat the option for more results. |
| `--draft` | Leave the checks out, to see sooner how a text looks. Each page then says that nothing on it was checked. |
| `--pdf` | Make a PDF of one chapter instead. This needs LuaLaTeX from a full TeX Live or MacTeX. We tried 2026 and Debian 13's, whose packages are `texlive-luatex`, `texlive-latex-extra`, `texlive-fonts-extra` and `fonts-dejavu-extra`. Without LuaLaTeX, you can print the web page from a recent browser. |
| `--trust-chunks PFX[,PFX…]` | As in `check`: accept the book's own chunks (`arta_chunk external`) whose names begin with `PFX`. Give it only for chunks that you have inspected. The pages name them, and say what was not checked about them. |

`check` also warns about some chapters that it accepts. `render` does not show these warnings.

A page printed from Chrome 131, Safari 18.4, Firefox 143 or a later version shows every proof in full. An older browser
leaves the proofs of claims folded. We tried Chrome 159 and the engine of a current Safari, not Firefox.

### Updating a book from v0.4.3

First build Arta Lean again, and then your book. A check gives no verdict on a chapter while a module that it imports is
not built from its present source ([Verdicts](#verdicts)).

v0.4.4 refuses three kinds of text that v0.4.3 accepted:

- Before some sentences that close a goal such as `there exists k ∈ ℕ such that n ≤ k`, it asks for the `Take` that
  v0.4.3 did without. `check` and `lake build` name each place, and the `Take` to write.
- One reason can give several equations of a substitution, and say more than they do. In v0.4.3 a later step could use the
  rest without a word in the text. Now the text has to state it, or the reason of that step fails.
- In a list of three or more cases, a later case could cite by the name `h` that one of the cases that are left holds.
  No sentence gives that name, so `By h` is refused now.

| Refused now | Example | Write instead |
| --- | --- | --- |
| A witness with another name than the goal gives it | `Then n ≤ n, as desired` | `Take n` before the sentence. `Then n ≤ k, as desired` needs none, if the statement or a sentence has introduced k. |
| A witness that only a definition asks for | `Then n = 2 ⋅ k, as desired`, where the goal is `n is twice a number` | `Take k` before the sentence |
| A witness that is asked for by a term that the text takes, or substitutes for a variable | `Then m ≤ k, as desired` after `Take (fun n : ℕ ↦ ∃ k : ℕ, n ≤ k)`, for the goal `there exists P ∈ ℕ → Prop such that P m` | `Take k` before the sentence |
| A witness that a branch of an `if` or a `match` asks for | `Then n ≤ k, as desired` in `Case m = 0`, for the goal `if m = 0 then (∃ k : ℕ, n ≤ k) else True` | `Take k` before the sentence |
| A witness that the premise of a supposition asks for | `Then m ≤ k, as desired`, where the text supposes `(∀ m : ℕ, ∃ k : ℕ, m ≤ k) → 0 = n` and proves that premise without stating it | `Take k` before the sentence. A claim that states the premise, `We claim that ∀ m : ℕ, ∃ k : ℕ, m ≤ k`, needs none. |
| A witness that only a case gives, by its pattern, by a premise or by its rule | `Then k + 1 = k + 1, as desired` in `Case k + 1`, for the goal `there exists k ∈ ℕ such that n = k + 1` | `Take k` before the sentence |
| A witness that the proof binds again | `Then k ⋅ 0 = 0, as desired` in `Case i + 1` of `We use induction on n, for every k`, for the goal `∃ k : ℕ, k ⋅ 0 = 0`. The same holds after `Without loss of generality`, and in the cases of an n of which the type or the value of k speaks. | `Take k` before the sentence |
| A witness in a proof that `Similarly` repeats for another one | `Then a ≤ k, as desired` in the proof that `∃ k : ℕ, a ≤ k`, before `Similarly, ∃ k : ℕ, b ≤ k` | `Take k` before the sentence, or say what the repeated proof puts for k: `Similarly with b, l for a, k, ∃ k : ℕ, b ≤ k` |
| What else the reason of a substitution says | `Then 0 + 0 + k ≤ 7, as desired := by omega` after `Substituting 0 for m and 0 for n := smallness ‹Small m n k›`, where `smallness` says that m = 0, n = 0 and k ≤ 5 | `Then k ≤ 5 := (smallness ‹Small 0 0 k›).2.2` before the sentence |
| That one of the cases that are left holds, cited as `h` | `By this and h, ((n = 1 ∨ n = 2) ∧ n < 3) ∨ n = 0, as desired := Or.inl ⟨h, this⟩` in `Case n = 1`, where the cases are `n = 0 and n = 1 and n = 2` | A reason that uses the case's own supposition: `Then ((n = 1 ∨ n = 2) ∧ n < 3) ∨ n = 0, as desired := Or.inl ⟨Or.inl ‹n = 1›, this⟩` |

A book that comes from an earlier version needs the next section too.

### Updating a book from v0.4.0, v0.4.1 or v0.4.2

First build Arta Lean again. Until then a check of an author file gives no verdict and `render` makes no page. Both name
a wrong cause, such as `no Lean or Lake installation found`; `./arta-lean doctor` names the right one.

```sh
cd /path/to/arta/checker
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

If your book has [a Lake project of its own](#a-larger-book), set aside its old `lake-manifest.json`, keep
`autoImplicit` and `relaxedAutoImplicit` at `false` in its lakefile, and run `lake build` there. Then check each chapter
that contains Arta, but not the root file, which holds only imports.

A check now gives no verdict (`inconclusive`, exit 3) if a module that the file imports from your project, or from a
package that the project requires by `path`, is not built from its present source. Run the `lake build` command that it
prints, and check again. Of a package that Lake fetches with Git, such as Mathlib, the check compares only the revision
([Verdicts](#verdicts)).

From v0.4.2, statement sentences end by layout, without a final period. `convert-periods` takes the periods out:

```sh
./arta-lean convert-periods MyProject MyProject-converted          # says what it would do, and writes nothing
./arta-lean convert-periods --apply MyProject MyProject-converted  # writes the new directory MyProject-converted
./arta-lean check MyProject-converted/MyBook/Chapter1.lean
```

Give it the book's one file, or the directory that has all its Lean files, such as `MyBook.lean` and `MyBook/`. It reads
each file after those it imports, since these can declare its notation. The book stays as it is. The converted files go
to a new directory, and Lake's files and all others you copy yourself. **Converting runs the book's Lean code, also
without `--apply`. Use only files you trust.**

**It deletes the points that the reader refuses as periods, and changes nothing else.** The point after a number, as in
`Suppose n = 2.`, was the period if it ended the sentence, and it goes. Any other number such as `1.` stops the
conversion, since only you know whether you mean `1.0`: write that and start again. The conversion also stops, with
exit 1, at anything else that it cannot read. It then says where, and writes nothing.

**It is no check.** Some commands can be read and still fail, for a reason that has nothing to do with periods, such as
those in the tables below. The conversion lists them, leaves them as they are and exits 0. `check` refuses the book until
you repair them.

| Exit | Meaning |
| --- | --- |
| 0 | The conversion is complete. It may have listed faults. |
| 1 | The book cannot be converted as it is |
| 2 | The command line is wrong, or `--theorem` names an unknown theorem |
| 3 | The conversion could not be carried out, as when the new directory exists |

It refuses some books whole: one with a file whose name cannot be a module's, one with a symbolic link, and one that
imports an installed module which itself imports a module that the book has too.

For an [indexed manuscript](#indexed-manuscripts),
`./arta-lean convert-periods --apply --theorem T MyProof.arta converted` converts the heading and leaves the proof as it
is, finished or not. Without `--apply` it writes nothing here either.

To delete the periods by hand, delete only those that end statement sentences. Keep decimal points, and write a decimal
such as `1.` as `1.0`.

On a file that still has statement periods, `./arta-lean check` exits `1` (`defective`). A typical message is:

```text
line 8: Delete the final period. A sentence ends by layout.
```

After a number, as in `Suppose n = 2.`, it says `Delete the point, or write 2.0.`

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

v0.4.3 also refuses sentences in which a name has two meanings, or seems to have one that it lacks. v0.4.0 to v0.4.2
accept them. The shipped books and chunks had 39 such places, and the reader had read each of them as its author meant.

| Refused now | What it said | Write instead |
| --- | --- | --- |
| `Let x ∈ ℝ, x > 0`, or `Let x ∈ ℝ and x > 0` | It bound a second x, a natural number. | `Let x ∈ ℝ be such that x > 0` |
| `Choose a such that m = 2 ⋅ a`, then `Choose a such that n = 2 ⋅ a` | The second a hid the first, so that m = n seemed to follow. | Another letter for the second. A name given by `, and call this h` is used once too. |
| `Case succ k` after `Let k ∈ ℕ`, in an induction on another variable | The case's k hid the first. | Another letter in the case |
| `Define S : ℕ → ℕ by S x = 2 ⋅ x` after `Let x ∈ ℕ` | The x of the definition hid the first. | Another letter in the definition |
| `∀ k : ℕ, (∀ k : ℕ, p k) → q k` | It bound k inside the scope of k. | Another letter for the inner one |
| `Throughout, let n ∈ ℤ` after `Throughout, let n ∈ ℕ` | It ended the first n and all that was said of it. | Another letter, or a section of its own for each |
| `Let n ∈ ℕ` in a theorem after `Throughout, let n ∈ ℕ` | It bound a second n, of which the standing assumptions say nothing. | Nothing: n is there already. For another number, another letter |
| `Let N ∈ {j : ℕ \| j < N}`, or `Choose N ≥ N such that N = 6` | The bound spoke of the N that it bounds. | The bound in terms of names that stand before it |
| `for all n ∈ ℕ, aₙ ≤ C` after `Let aₙ ∈ ℝ`, or the same with `a_n` | aₙ is one number, and n does not change it. | `a : ℕ → ℝ` and `a n` |
| `∑ i, x i + y i` after `Let i ∈ Fin 5` | The sum ends before `+`, so the last i was the earlier one. | `∑ i, (x i + y i)`, or another letter for the sum |

And v0.4.3 refuses these, which v0.4.2 accepts:

| Refused now | Example | Write instead |
| --- | --- | --- |
| A conclusion that names nothing of its claim's range, or of what the `If` before it binds | `We have 1 ≤ f x ∧ f x ≤ M for every x ∈ S`, or `If x ∈ S, then 1 ≤ f x ∧ f x ≤ M`, and then `so 1 ≤ M`: S may be empty | A sentence of its own, as in `For every x ∈ S, 1 ≤ M` or `If x ∈ S, then 1 ≤ M` |
| A split that names one case of two | `We consider the cases of n = 0` | Both cases, as in `We consider the cases n = 0 and n ≠ 0`. The refusal prints the words for your formula. |
| In a proof, a name from a `Throughout`, though the statement does not use it | `Let n ∈ ℕ`, after `Throughout, let n ∈ ℕ` | Another letter, or an `end` of the section before the theorem |
| A name that the file has defined | `Let c ∈ ℕ`, after a `Definition` with `Define c = 5` | Another letter |
| A variable S in a text that writes `S(3)` | `Let S : ℕ → ℕ`, after a definition of `S(n)` | Another letter for the variable |
| The letter n for a value that the text does not name, beside a name such as aₙ | `We use strong induction on x + 0`, then `We consider the cases n = 0 and 0 < n`, after `Let x, aₙ ∈ ℕ` | m, as the value is called there, or a name of your own, as in `We use strong induction on k = x + 0` |
| A number that two results in open scope have | `By 1.2` | The name of the one you mean, as in `By Book.Num1.first` |
| A number that ends in a point | `(1. : ℝ)` | `(1 : ℝ)` or `(1.0 : ℝ)` |
| An operation whose condition a theorem marked `@[junk_condition]` proves in other words, which are the same only by an ordinary definition that [stays folded](#values-outside-an-operations-domain) | `1 / shifted x`, after `Define shifted x = x ^ 2 + 1` and the theorem `x ^ 2 + 1 ≠ 0` | The theorem in the text's words, `shifted x ≠ 0` |
| The same junk value in two places, if the text waives the check in one of them only | `Then junk_ok "why" (x / 0) = 0` in the statement, and `Then x / 0 = 0, as desired` in the proof | `@[junk_ok "why"]` above the heading, which [covers both](#values-outside-an-operations-domain) |
| A division by what may be 0, in a type of your own whose 0 comes from an instance of very many parts | `x / x`, where v0.4.2 found no 0 and so asked for nothing | `Suppose x ≠ 0` in the statement |
| A second meaning for a sign | `instance : Add Count` after `abbrev Count := ℕ` | A type of your own, as `structure Count`, or another symbol |
| `a - b` on a field that you also suppose to be an algebra, by the Almanac's words | `Throughout, let K be a field`, then `Throughout, suppose K is an algebra over R` | `Throughout, let K be a set` in place of the first, or words of your own ([known issues](#known-issues)) |
| In a book, an `instance` for another name of a library's type, or `local` at an instance of your own. Both rules exempt `SizeOf` and classes such as `Decidable` and `Fintype`. | `instance : Mul Pair := …` after `abbrev Pair := ℕ × ℕ`, or `attribute [local instance 2000] addCount` | A type of your own, as `structure Pair`, or a sentence, as `Define p ⋅ q = (p.1 ⋅ q.1, p.2 ⋅ q.2)`. In the second, leave out `local`. |
| A cast for every type of a class, in a draft too | `instance {α : Type} [Sized α] : CoeTC α ℕ := …` | A cast from or to a type of your own, as `instance : Coe Count ℕ := …` |
| In a draft, another priority for an instance of the library | `attribute [instance 100] instAddNat` | Nothing. In a book, v0.4.2 refused it already. |
| An option that is not on the check's list, in a draft too | `set_option autoImplicit false` | Nothing. The project's lakefile may still [set it](#a-larger-book). |
| `maxRecDepth` or `synthInstance.maxHeartbeats` below Lean's default, in a draft too | `set_option maxRecDepth 400`, where the default is 512 | The default, or a higher number |
| An option inside a formula, in a draft too | `(set_option maxHeartbeats 300000 in a + b) = b + a` | The option on a line of its own, before the theorem |
| In a book, a command or an attribute that is not on the check's lists | `#print axioms t`, `deriving instance DecidableEq for Count` or `@[irreducible]` | Nothing. In place of the second, end the declaration of `Count` with a line `deriving DecidableEq`. A [draft](#drafts) may have all three. |
| A result proved in Lean above `arta_book` | `theorem helper : (0 : ℕ) = 0 := rfl` | A `Theorem` in the book, or a [chunk of your own](#chunks-of-your-own-project) that holds it |
| Lean code after a proof, under `where`, `termination_by` or `decreasing_by` | `where helper : ℕ := 0`, or `termination_by 0` | A `Definition` or a `def` before the theorem. In place of the other two, nothing. |
| A result outside the book's namespace, a book that nothing closes, or an empty one | A `Theorem` after `end MyBook`, or a file without that line | The theorem inside the namespace, and `end MyBook` after the last one |
| An import whose capital letters are not those of the file's name, though a Mac's disk opens the file | `import Shop.Leaf` for `Shop/leaf.lean` | `import Shop.leaf` |
| A character that a page does not show, in a comment or in a theorem's title | The soft hyphen U+00AD, as a text copied from a web page can have it | Nothing. The refusal names the character and its line. |
| In an indexed manuscript, a heading of another kind, number or title than the published one, or with one convention more | `Theorem 1.31 zero_smul` or `Conjecture 1.30 zero_smul`, for Theorem 1.30 | The heading that `./arta-lean new MyProof.arta --theorem zero_smul` writes |

Three faults of v0.4.2 could make `check` accept a text that it should not have, or give a theorem another type than its
text:

- It could accept a text although a search of Lean's had reached its limit, as in the search for a zero to divide by, or
  for the set that a name stands for. Such a check now ends `inconclusive` if the verdict still needs the missing
  answer.
- Lean skips an instance of very many parts without a word. So v0.4.2 could miss that `x / x` needs `x ≠ 0`. It could
  also add a premise to a theorem: where every number is marked, by such an instance, `Let x be a marked number` still
  made the theorem suppose that x is marked. Check again each division, and each theorem that uses a noun of your own.
- A noun whose class every value satisfies, or a function given by `Define … by`, could get another type than the
  text's, with no message: `{n : ℤ // n ≤ 5}` was read as `{n : ℕ // n ≤ 5}`, a type defined as ℕ was read as ℕ with
  its order, and a noun over `Prop` as one over every sort.

`Define … by` now takes a right definition over a type such as `{n : ℤ // n ≤ 5}`, which v0.4.2 refused. A type that
Lean cannot write back is an error that names the type.

Start each command on a line of its own. In one rare case, a command joined to the end of a wrapped `Throughout` is
dropped without a word ([known issue](#write-it-so-that-it-means-what-you-mean)).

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

This check needs much memory. Allow up to 15.7 GiB on macOS. On Linux we measured 14.3 GiB. It passed there
with 16 GiB, and with 7.65 GiB it ended `inconclusive`. Linux ends a process when no memory is left. The reason can then
say of a process that it “ended with status 137, possibly signal 9”.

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

- single-group `Let`: `Let x : τ`, `Let x ∈ D`, and goal-typed `Let x`, each with `be such that φ` after it or not;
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
It needs `shasum`, which some Linux images lack, and looks for it before the first proof. On macOS (Apple M5 Max),
v0.4.4's replay took 2,020 seconds, about 34 minutes. We measured up to 15.65 GiB of physical memory across its
processes. Other Lean work and a Linux build ran alongside it. On the same Mac, in a Debian 13 container with
16 GiB and no swap, the replay took 1,873 seconds, about 31 minutes. The container used up to 14.36 GiB of
anonymous memory. The Mac ran the frozen corpus and conformance tests during part of that replay. A replay that has not
finished after 70 minutes stops with `The release operation reached its time limit.` That limit, Ctrl-C, `kill` and a
closed terminal end every process that the replay started, and under `nohup` it goes on when the terminal closes. After
`kill -9` or Ctrl-\ some can be left running, among them `lean`, `python3`, `arta-lean` and `git`; end them before
starting another replay. The earlier command, `./arta-check FILE T`, still checks one manuscript, and `./arta-check`
with no arguments runs the same replay. Set `ARTA_BASELINE_CHECKER` to the path of a built v0.4.0 `checker/arta-lean`
binary and run `./check-controls` to exercise the core rules, the sentence reader, the justification guard, the heading
checks and the public commands.

The indexed manuscripts read their corpus list and theorem index from the committed repository, so editing those files
in a working copy changes nothing. A copy without Git metadata fails when it tries to read the committed inputs;
author files need no Git metadata. Changing the selected toolchain, the dependency manifest or a listed chapter makes
the startup check refuse the installation.

Build and run the checker in the same place, because the compiled checker records where its sources were. After you move
or copy a clone whose `checker/` is built, the check of an indexed manuscript stops there with a message such as
`unrecognized origin of Aesop`, and so does the replay. `lake build` alone does not help, since Lake sees no change. Run
`lake clean arta` and then `lake build`, which builds Arta Lean again and leaves Mathlib as it is.

The [Arta Lean v0.4.0 edition notice](EDITION-v0.4.0.md) describes the rules for bare proof endings and typed
definitions. The [v0.4.2 edition notice](EDITION-v0.4.2.md) describes the end of the statement sentence's final period,
the [v0.4.3 edition notice](EDITION-v0.4.3.md) the texts that it refuses or accepts since, and the
[v0.4.4 edition notice](EDITION-v0.4.4.md) when a sentence that closes a goal needs a `Take`.

## Verdicts

Every check that runs ends in one of four verdicts, each with its exit status:

| Verdict | Exit | Meaning |
| --- | --- | --- |
| `accepted` | 0 | Every check of the selected mode passed, with the scope the verdict states |
| `defective` | 1 | The file has an error, reported with its line when the error has one. An author file that uses a form this release lacks gets this verdict too. |
| `unsupported` | 2 | `--theorem` names an unknown theorem, or a manuscript uses a form that this release does not read, such as `Clearly`. The message names the form. |
| `inconclusive` | 3 | The check could not complete. The record gives the reason, such as a resource limit, a step of a proof that the checker does not know, an import that has changed since it was built, or an unavailable checker. Such a verdict says nothing against the file. |

A check that reaches Lean's heartbeat limit reports `inconclusive` (exit 3) in either mode. Its JSON record reports
scope `no verdict`, a failed `heartbeat-limit` stage, and a reason with code `heartbeat-limit`. The reason's span
reports the source location when one is available. What the check found in the commands before the one that reached the
limit still counts: with an error there, the verdict is `defective`. What it finds after that command says nothing,
because what the command would have declared is missing. When the check asks Lean's kernel about an author file, it sets
the kernel a limit of its own for each declaration, and no option changes it: split a step that reaches it.

Two questions of the check have a limit of their own: whether two formulas are the same by definition
(`arta.comparisonHeartbeats`), and whether a fact in scope gives the condition that an operation such as `a / b` needs
(`arta.junkValueHeartbeats`, for each way to prove it). Where such a limit comes before an answer, the check has seen no
error, so the verdict is `inconclusive` here too, and the reason names the option that raises the limit. With
`--junk=report`, which lists junk values and refuses none, the second limit still has this effect where the statement
cites a convention, as in `Then, under total real division, …`: the check refuses a convention that covers no junk
value, in either mode.

The check compares the proof that Lean made of a text with the text, and refuses a proof with a case that the text
leaves out. The proof can also have a step that the checker does not know. It then cannot tell whether the text leaves
something out. If the check finds no defect elsewhere in the file, the verdict is `inconclusive`, and a reason with code
`unknown-step` shows the step. If it finds one, the verdict is `defective`, and its reasons name that defect but not the
step. Such a step is a limit of Arta Lean. If it is not
[the one that we know](#what-is-refused-or-slow-though-it-is-right), a case of a value that begins with
`Without loss of generality`, please report the text and the message.

A check reads the modules that a file imports as Lake last built them. So it first asks Lake whether each of them that
belongs to the file's project, or to a package that the project requires by `path`, is built from its present source.
If one is not, the check reports `inconclusive` (exit 3) with scope `no verdict` and a reason with code
`stale-imports`. The reason names the modules that have changed or were never built, and gives the `lake build` command
to run. The check builds nothing itself. To Lake a comment is a change, and a new date on the file is not. The same
code reports a project that does not require `arta`, one that requires another copy of the checker, and one whose
packages are not those that its `lake-manifest.json` names.

Some failures come before any check, and they print no verdict and no record. A command-line error, such as an unknown
option, exits 2 with the usage on stderr. `./arta-lean` exits 3 with a message on stderr when Lake or the built checker
is missing.

With `--json`, a check prints one JSON object on stdout instead of the text above. Warnings stay on stderr, and what the
file's own Lean code prints goes there too. The fields of the object are:

- `schemaVersion` (1), `track` (`arta-lean`) and `trust` (`cooperative`);
- `mode`: `F` for an author file, `M` for an indexed manuscript;
- `scope`, `target`, `stages` and `qualifications`;
- `optOuts`: the checks that the file switches off or waives, each with its `text` and `span`. There is one for each
  `arta.…` option that a check read with a value other than its default, unless the option
  [cannot let a refused file pass](#options), and one for each part that gives up the strict prose rules. An option that
  no check of the file read is not among them. There is one also for each waiver by an attribute, such as
  `@[junk_ok "…"]`. Where the lakefile sets the option, `span` is `null`. An empty list says that there is none. `null`
  says that the check cannot tell, because it stopped or left some of the text unread, as after a syntax error or
  `#exit`;
- `standings`: what the theorems of an accepted author file rest on besides their own proofs, or `null` for any other
  check. A theorem that rests on nothing else has no entry;
- `externalChunks`, for an author file: the [external chunks](#chunks-of-your-own-project) that it imports, directly or
  not. `null` says that the check ended before it could list them, as after an import that does not load. An accepted
  book that has any gives five more fields. `externalChunkChecking` is `consent-only`. `externalChunkWarning` and
  `externalChunkBoundary` say in words what was not checked, and where the checks stopped. `externalChunkChecksStopped`
  and `externalChunkChecksRun` list the checks that stopped at the chunks and those that went on;
- `reasons`, each with `code`, `message` and `span`. A `span` gives `line` and `endLine`, one-based and inclusive, or is
  `null` when the reason has no location. `./arta-lean dev reasons` lists every code with its meaning;
- `status` and `summary`.

[The release guide](scripts/README.md#check-records) describes each field. A program should read the record and the
exit status, never the text. It must expect no record at all after a failure that comes before the check, and treat a
missing record as a failure, never as a pass.

## Known issues

These faults of v0.4.4 are known. Lean's kernel still checks every theorem that a check accepts. What can go wrong is
that a sentence means something else than you meant, that a verdict leaves something out, or that a right text is
refused. Arta Lean's rules for a text differ in places from
[*The Definition of Arta*](../docs/definition/1-introduction.md). Footnotes there that begin “Known nonconformance”
record nearly all the differences found so far.

### Write it so that it means what you mean

Arta Lean accepts these texts without a warning, and reads them differently from many readers. v0.4.2 reads them the
same way, and so does v0.4.1, except for the two rows marked as new. A later release will repair them.

| You write | Arta reads | Write instead |
| --- | --- | --- |
| `1 / 2` in an exponent, as in `(2 : ℝ) ^ (1 / 2)`; before `•`, as in `(1 / 2) • x`; or in a sum's terms, as in `1 / 1 + ⋯ + 1 / 3` | A quotient of whole numbers, rounded down. So `1 / 2` is 0, even when x is a real number. Between integers, −7/2 is −4. In `x + 1 / 2`, with x real, nothing is rounded. | `(1 / 2 : ℝ)`; in a sum, `(1 / 1 : ℝ) + ⋯ + (1 / 3 : ℝ)` |
| `x + ⋯ + n ⋅ x` | All whole numbers from x to n ⋅ x. For x = 2 and n = 3 the sum is 2 + 3 + 4 + 5 + 6 = 20. | `1 ⋅ x + ⋯ + n ⋅ x`, which is x + 2 ⋅ x + ⋯ + n ⋅ x: 12 for x = 2 and n = 3 |
| Arithmetic in `Fin n`, the whole numbers below n | It wraps around: `∑ i : Fin 4, i = 2` is accepted, and for the last i, `i + 1` is 0. | `(i : ℕ)`, as in `∑ i : Fin 4, (i : ℕ)` |
| `t ∈ [0, 1]` | t is 0 or 1, because the brackets write a list. | `t ∈ Set.Icc (0 : ℝ) 1` |
| `Let y`, `Let ε > 0` or `Let ε ∈ Set.Ioo 0 1`, where no set of numbers is named | A type that the page does not show, often ℕ. After `Let ε > 0` and `Suppose ε < 1` everything follows, since no natural number lies between 0 and 1. And `Let x be real` makes x a complex number. | `Let ε ∈ ℝ`, then `Suppose ε > 0` |
| `Suppose 0 < a, b < 1` | 0 < a and b < 1, not that both lie between 0 and 1. A theorem that you cite with such a line can claim more than its source does. | `Suppose 0 < a and a < 1`, then `Suppose 0 < b and b < 1` |
| `Suppose if a > 0, then b > 0 and b < 5` | Two suppositions: `if a > 0, then b > 0`, and `b < 5`. The word `and` ends `∃ k` too, so a k after it is an earlier k. | `∧` for one supposition, or two sentences |
| `for all x and y ∈ S`, or `Choose x and y ∈ S` | Only y is in S. | `for all x, y ∈ S`, or `Choose x, y ∈ S` |
| `Suppose S, T ⊆ U` | S has an element, and T ⊆ U. | `Suppose S ⊆ U and T ⊆ U` |
| `Suppose for all n, a < 3, a < 5, and b = 2` | For all n and all a below 3, a < 5; and b = 2. | `for all n : ℕ, a < 3`, and a sentence for each of the others |
| `for all n : ℕ, n = 0 iff (a) p, and (b) q` | The quantifier ends before `iff`: every n is 0 if and only if p and q hold. | `for all n : ℕ, (n = 0 ↔ p ∧ q)` |
| `∀ n, A ↔ B ↔ C`, or in a claim a next line that begins with `↔` | After ∀ or ∃, a second ↔ is read outside the quantifier: (∀ n, A ↔ B) ↔ C. So is one that begins the next line of a claim, even the first: (∀ n, A) ↔ B. A false claim about n can then be accepted, also in a theorem's statement. | `∀ n, (A ↔ B) ∧ (B ↔ C)`; for one equivalence `∀ n, (A ↔ B)` on one line |
| `In each case, …` after `We consider the cases n = 0 and n ≠ 0` without a reason (in v0.4.2, after `We consider the cases of n = 0`) | Arta leaves out a case that it can settle by itself, so the sentence speaks of the other case alone. | The same sentence with its reason, `:= Classical.em (n = 0)` |
| `S(3)` after a definition of `S(n)`, where your book later defines a function S in Lean | The defined `S(n)`, not that function. | Another letter for your function |
| `N(q)` after `open scoped Arta.Almanac.PrimeWeights` (new in v0.4.2) | The number of Dirichlet characters modulo q, even where your book defines a function N. | Another letter for your function |
| `x ⋅ y` for vectors, or `f⁻¹` and `f < g` for functions | Entry by entry: x ⋅ y is a vector and f⁻¹ takes the value 1 / f(t) at t. `f < g` allows f(t) = g(t) for some t. | The values themselves, as in `x i ⋅ y i`; for f(t) < g(t) at every t, `∀ t, f t < g t` |
| `f is monotone` | f is nondecreasing. | For a decreasing f, the inequality itself |
| `A is an algebra over R` | A commutative algebra. | Arta has no word yet for one that need not be commutative. Write `Let A be a ring`, and state how R acts on it, law by law. |
| `u has sum s` | The series converges absolutely. | `(fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) converges to s` |
| `n is a positive modulus` (new in v0.4.2) | n is not 0. That is right for a natural number, but in ℤ it holds of −3 too. | `n > 0` |

Start each command on a line of its own. A book can register a wording for `Throughout, we apply …` with
`arta_application`. If a longer registered wording goes on with a whole command, and you join that command to the end of
the wrapped line before it, Arta Lean can take the longer wording and drop the command without a word. No shipped book
registers such a pair, and v0.4.2 has this fault too. `KNOWN_WRONG_READINGS` in
[`ArtaReader/StatementPeriodControls.lean`](ArtaReader/StatementPeriodControls.lean) lists the 28 layouts found.

### What a passing check does not tell you

- **A checker that is out of date.** A check compares the modules that a file imports with their sources
  ([Verdicts](#verdicts)). It does not compare the `arta-lean` command with its own. So run `lake build` in `checker/`
  after `git pull`. Nor does it compare the sources of a package that Lake fetches with Git, such as Mathlib: it
  compares the package's commit with `lake-manifest.json`. And if you compile a file yourself that no library of the
  project declares, Lake does not know its source, and an import of it is read as you compiled it.
- **A chapter that was never checked.** A verdict is about one file. It names the books that the file imports, and it
  does not check them again. `lake build` stops at an `arta_book` line if `check` would refuse the Lean above it, such as
  a new meaning for `≤`. But it can still build a chapter that `check` refuses for another reason, such as a proof that
  does not follow its text. An editor shows what `lake build` finds, so a file without an error in the editor can still
  be refused. Check every chapter of a book, not only the last.
- **A step inside a justification.** A justification can hide a proof step that belongs in the text, and the check
  reports one sentence justified. v0.4.2 refuses the example that v0.4.1's guide printed,
  `use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq ‹p›))).1)`, which quotes its fact. It still accepts
  others, among them a step that names the fact, as in `(hqr (hpq hp))`; one inside arithmetic, as in
  `Classical.choose (hex (hqr (hpq ‹p›))) + 1`; and one in or beside a written type, as in
  `({Classical.choose (hex (hqr (hpq ‹p›)))} : Set Nat)`. v0.4.1 has this too. State each step as a sentence of its
  own. The fix is planned for v0.5.0.
- **A proof from elsewhere.** `arta-lean check` makes each proof from the text itself. For a proof from elsewhere, the
  two checks that compare a proof with its text do not always notice that it takes another value for a name that a case
  introduces or restates, for `this`, or for a variable whose type has a second reading. The theorem is true all the
  same.
- **Where a proof came from.** A book may not use data that holds a proof from a library outside its scope. The check
  misses some of it: when the library marks the data's type irreducible, when the proof lies in a pair inside a pair (a
  triple is enough) or in a similar nesting, when the data brings its own type with it, and when a part of the data is
  a proposition only at one universe level. A lemma of the book can then use the library's theorem without citing it.
  A theorem can also be taken from a library's data where no proof shows in the data's type, and a book that transcribes
  a library may use that library's data in any proof. Lean still checks the proof; what is missed is where it came
  from. If a proof uses a library's data, look up how the library defines it, and cite each result that the proof takes
  from it. v0.4.0, v0.4.1 and v0.4.2 have this too. A later release will fix this.
  [The Definition, Chapter 7](../docs/definition/7-books-and-modules.md), lists the cases.
  Numbered order does not look into the book's own definitions: a `def` that holds the library's version of a result
  hides it from the check. A `def` can also hold a result that the book proves in Lean, as
  `def packed : {n : ℕ // ∀ m : ℕ, n + m = m}` does, and a proof may cite it as `packed.2 m`. The verdict says that
  `packed` holds a Lean proof. It does not say which step uses `packed.2 m`. v0.4.1 and v0.4.2 have both of these too.
- **The proof in a numbered definition.** A definition such as `Define grown a n to be the unique m ∈ ℕ such that …`
  has a `Proof of existence and uniqueness`. The check does not hold it to the numbered order, so it may use the
  library's version of a result that the book numbers later. The same proof of a numbered theorem is refused. Compare
  such a proof with your source yourself. v0.4.2 has this too.
- **A fact noted in a statement.** A statement can give a fact with its reason, as in `By one_is_two, (2 : ℕ) = 1`. If
  an imported book left that reason unproved, the check still counts the sentence as justified; in a proof it refuses
  the same citation. So cite such a result in the proof, and check the imported book too. v0.4.1 and v0.4.2 have this
  too. The fix is planned for v0.5.0.
- **A condition that only Lean states.** A `variable` line above a theorem can say more than the theorem's text:
  `variable (i : Fin k)` gives i < k. Such a line can also assume what is false: `variable [Fintype ℕ]` says that ℕ is
  finite, and then every theorem with a sum over ℕ in its statement can be proved. Write `Let i : Fin k` in the theorem.
  v0.4.1 and v0.4.2 have this too.
- **A mistyped name in a rule.** In a definition by rules, a name that nothing declares stands for every value. With m
  typed for n in `(step) if n is greedy, then (m + 2) is greedy`, every number from 2 on is greedy. The check accepts
  this and names no m, and a page shows m as if the text had introduced it. So look in each rule for a letter that
  neither the first line of the definition nor the rule's own `if` has. v0.4.2 has this too. The fix is planned for
  v0.5.0.
- **Two parts that supply each other's condition.** For `x - 1` in ℕ, the check for junk values asks that 1 ≤ x. To
  decide that, it takes the other side of an `∧` as true, the other side of an `∨` as false, and your other suppositions
  as true, and it does not ask whether these hold only by a junk value themselves. So two parts can supply each other's
  condition, and neither is reported. For x ∈ ℕ with x ≤ 2, the check accepts `x - 1 = 0 ∨ x - 2 = 0`, which at x = 0
  holds only because 0 - 1 and 0 - 2 are 0 in ℕ. It refuses each side by itself. Where two parts both subtract in ℕ or
  both divide, state the condition separately, as in `Suppose x ≥ 1`. v0.4.2 has this too. The fix is planned for
  v0.5.0.
- **A value that Mathlib assigns.** The check for junk values knows a fixed list of operations and says nothing of the
  others. ζ(1), for example, is a value that Mathlib assigns at the pole of the zeta function, so suppose `s ≠ 1` where
  your text means ζ(s). v0.4.1 and v0.4.2 have this too.
- **A convention at a type that it does not fit.** A [convention](#values-outside-an-operations-domain) that is
  registered without a type, such as `total field inversion`, covers its operation at every type, even where its
  equation is false. So the check accepts a draft that says `Under total field inversion, (0 : ℝ≥0∞)⁻¹ = ⊤`, and the
  verdict names the convention 0⁻¹ = 0. But ℝ≥0∞ is no field, and there 0⁻¹ is ⊤. The theorem is true all the same. For
  such a type, write `@[junk_ok "why"]` above the heading. The conventions for inversion in ℝ and in ℚ cover that type
  alone. v0.4.2 has this too. The fix is planned for v0.5.0.
- **A file that two libraries build.** If two libraries of a project build one file under two names, the check knows it
  by one of them. So it can accept a book that transcribes the library of the other name, which `lake build` refuses.
- **A sign with two readings.** Where a sign has two readings and Lean stops at one of its own limits before it has
  tried the first, the second is taken, and the verdict does not say so. No file may lower these limits. A package can,
  in its lakefile, and the verdict names only the `arta` options that a package sets. The fix is planned for v0.5.0.
- **A phrase over two fields.** Where V is a vector space over F and over K, `U is a subspace` speaks of the field that
  came last, and the verdict does not say so. In one statement, give a space one field of scalars.
- **A sign with two meanings that differ only in the universe.** The check refuses a second meaning of a sign at a type
  where it has one. But it misses a second one that differs from the first only in Lean's universe, which is the level
  of the type. So a book can give `+` two meanings on its own trays:

  ```lean
  instance {T : Type} [Tray T] : Add T := ⟨fun a _ ↦ a⟩
  instance {T : Type*} [Tray T] : Add T := ⟨fun _ b ↦ b⟩
  ```

  The check accepts a theorem after the first line that says `a + b = a`, and one after the second that says
  `a + b = b`. Each is true of its own `+`, but the page shows one sign. Give a class of the book each sign once, with
  `Type*`: the check then refuses a second one. v0.4.2 has this too. The fix is planned for v0.5.0.
- **A field that is also an algebra.** With the Almanac's words, `Throughout, let K be a field` and then
  `Throughout, suppose K is an algebra over R` give K two rings, the field's and the algebra's own. The check refuses a
  formula with `a - b` on K, with a message that begins `- already has a meaning on K`. v0.4.2 accepts it. A book that
  uses only `+` on K is accepted, and nothing says that there are two rings. If K need not be a field, write
  `Throughout, let K be a set` in place of the first sentence. If it must be one, use Mathlib's `Field` and `Algebra`,
  through words of a [chunk of your own](#chunks-of-your-own-project). The chunk imports the Almanac's `Field` and
  `Algebra`, which register Mathlib's instances, and the book opens only the chunk's own words, so K has one ring. State
  each fact of Mathlib that the book needs as a theorem of the chunk. A phrase uses the letters of the definition that
  it is for, and `CommRing` calls its ring α:

  ```lean
  import ArtaReader
  import ArtaReader.Almanac.Algebra
  import ArtaReader.Almanac.Field

  namespace MyBook.Words

  arta_chunk external

  attribute [scoped phrase "α is a commutative ring"] CommRing
  attribute [scoped phrase "K is a field"] Field
  abbrev IsAlgebraOver (K R : Type*) [CommRing R] [Field K] := Algebra R K
  attribute [scoped phrase "K is an algebra over R"] IsAlgebraOver
  theorem sub_is_add_neg {K : Type*} [Field K] (a b : K) : a - b = a + -b := sub_eq_add_neg a b

  end MyBook.Words
  ```
- **What the Arta engine's statement page says.** When your heading differs from the printed one, the page says that
  “the kernel checked the reworded statement equal to the registered theorem”. The engine's reader compares the two; the
  kernel never sees the page. The engine does not refuse a changed label of a part: the page shows
  `(for some norms only)` where the source has `(a)`. And the page shows no reading of the statement, though the
  Definition says that it does. v0.4.0, v0.4.1 and v0.4.2 have this too.
- **A structure given by its operations.** In a book, the check accepts a sentence which says that a set with given
  operations is a structure, as in
  `U, with the additive identity, addition and scalar multiplication of V, is a vector space over F`. The clause may
  define what it names, as in `ℝ, with the openness open_set s = IsOpen s, is a topological space`. The Definition does
  not have this form yet, and in an indexed manuscript the check refuses it.

### When a notation table drops parentheses

Where two rows of a notation table print the signs, a page can show A ∪ (B ∖ C) as A ∪ B ∖ C. Read from the left,
that would remove C from A too. In ℕ, a page can show 1 + (1 − 2) as 1 + 1 − 2. The first is 1 and the second is 0.
Where the order is in doubt, look at the source. To make it clear on the page, write the parentheses into the
row itself, for example `(#1 \setminus #2)`. These formulas keep their parentheses when printed in Lean's own signs.

### Reading a page on a phone

A long formula with words in it can be wider than the screen. At 390 pixels we had to scroll sideways on three
of the 11 example pages.

### What is refused or slow though it is right

- **`for all` inside a claim.** After ∧, ↔ or ¬ a claim refuses `for all`, `for every` and `for each`, as in
  `Then P 0 ∧ for all n ∈ ℕ, P n`. It also refuses them at its beginning, as in `Then for all n ∈ ℕ, n = n`, if the book
  opens a chunk that has a sign beginning with `for`, such as `DirichletZeros`. The message is one of Lean's own, such as
  `expected forbidden token`. Put parentheses around that part: `Then P 0 ∧ (for all n ∈ ℕ, P n)`. v0.4.2 has this too.
- **A contradiction drawn inside an `If`.** For the goal n ≠ 5, the sentence `If n = 5, then f n = 5, a contradiction` is
  refused, with a message that ends `no row reads a claim under binders against a closes`. Write
  `Suppose for a contradiction that n = 5`, and then `Then f n = 5, a contradiction`. v0.4.2 has this too. The fix is
  planned for v0.5.0.
- **A reason at the end of a sentence.** `Then 0 < n + 2, as desired, since 0 < 2` is refused if no sentence has stated
  0 < 2 before, with a message that says `no derivation`. Put the reason first: `Because 0 < 2, 0 < n + 2, as desired`.
  v0.4.2 has this too.
- **A citation that the justification does not use.** If a sentence cites a result, as in `By identity, n = n`, and its
  justification is `rfl`, the check can end `inconclusive` with an internal error, where it should say that the citation is
  not used. Leave out the citation, or justify the sentence by the result. v0.4.2 has this too.
- **A short name that Mathlib has too.** Some results of the Almanac have the short name of a result of Mathlib, as
  `map_zero` does. The check then ends `inconclusive` at `By map_zero, T 0 = 0`, with an internal error that says
  `ambiguous term`. Write the full name, as in `By Arta.Almanac.LinearMap.map_zero, T 0 = 0`. v0.4.2 has this too.
- **A fact named h in a list of cases.** Where a sentence lists three or more cases, every case but the first hides a
  fact that you named h. A reason that uses it is refused, with a message such as
  `The argument h has type n = 1 ∨ n = 2`. Give the fact another name. v0.4.2 has this too.
- **One reason for several substitutions.** `Substituting f 2 for f 1, y for x, and w for z` is refused if a cited
  result is its one reason, and if it replaces an expression, such as f 1, before two variables. The message ends
  `no row reads a substitute of several pairs`. State first what the result says, as in
  `Then f 1 = f 2 ∧ x = y ∧ z = w`, and then substitute without a reason. Or replace the variables first. v0.4.3 has
  this too.
- **A strong induction at the beginning of a case.** In a case of a number, a list or another value,
  `We use strong induction on k = m + n` is refused as the first sentence, with a message that ends
  `no row reads a split.induction against a under`. Put it under a claim, as in `We claim that 0 < f (m + n)`. A strong
  induction on a variable is accepted there. v0.4.3 has this too.
- **`Without loss of generality` at the beginning of a case.** In a case of a number, a list or another value, the check
  does not know it as the first sentence. The verdict is then `inconclusive`, with the reason `unknown-step`. Write it
  before the cases, or under a claim. v0.4.3 calls such a text `defective`.
- **One sentence for several cases.** After `We consider the cases of n`, a sentence under `In each case,` or under
  `In the cases zero and succ i,` is refused if it writes a value that one of these cases has, such as 0, [] or true, as
  in `Then 0 ≤ n, as desired`. Under `In each case,` it is refused too if the number is called n, because the case of a
  successor has an n of its own. The message says `source formula differs from the emitted term`. Write a case for each,
  `Case 0` and `Case i + 1`. v0.4.3 has this too.
- **A strong induction inside another.** After `We use strong induction on m` and then `We use strong induction on n`,
  `ih` still means the first hypothesis, if that speaks of n too. The message is Lean's `Type mismatch`, or
  `the proof does not use the induction hypothesis`. Write the first sentence as
  `We use strong induction on m, for every n`: after the second one, `ih` then means the second hypothesis. v0.4.3 has
  this too.
- **The cases of a value that cannot exist.** `We consider the cases of x`, for an x ∈ Empty, is refused, with a message
  that says `the proof applies no eliminator with cases`. Write `Then f x = 0, as desired`, with the reason `x.elim`.
  v0.4.3 has this too.
- **Building a chapter.** For our Axler chapters `lake build` takes about two to three times as long as in v0.4.2. That
  changes no verdict, and our times of `arta-lean check` show no such rise: 39 files of Axler took 3,303 s together, and
  3,692 s in v0.4.2, though not at the same load. To build the 32 modules of chapters 1 to 6 took 714 s in all on a Mac,
  in place of 410 s. In a Linux container it took 1,095 s, in place of 350 s, and section 6C alone took 4.8 times as
  long. Arta Lean's own modules took about as long as before. These times are v0.4.3's. The cause is not known yet. The
  fix is planned for v0.5.0.
- **A proof with hundreds of reasons of the same kind.** The check stops after 200,000 steps. The verdict is then
  `inconclusive`, and the message names the theorem and the limit. That took 400 sentences that begin with a fact the
  proof has not stated, such as `Because 0 < 2, …`, or 800 whose reason has a variable without a name, such as
  `Because f = (fun _ : ℕ ↦ 0), …`; state the fact before them with `Note 0 < 2`, or name the variable.
- **A claim of more than 120 sentences.** About 130 sentences in a row, whatever their reasons, reach Lean's recursion
  depth, and about 200 evident facts in one proof, in claims of 100 sentences, reach its limit of heartbeats. The
  verdict is then `inconclusive`. Several shorter claims pass. Or raise the limit that the message names, `maxRecDepth`.
  Where it names `arta.evidentHeartbeats`, that option does not help: raise `maxHeartbeats`.
- **A recursion that needs a proof that it ends.** `check` accepts no `Proof of termination`. So it refuses Euclid's
  algorithm, `Define g by g m 0 = m, g m (n + 1) = g (n + 1) (m % (n + 1))`, with that proof or without it. Define the
  function by a recursion in which each call takes a part of its argument, as `f (n + 1)` by `f n`. v0.4.2 has this too.
- **`norm_num` on a decimal.** A book's check refuses `by norm_num` as the reason for `(0.5 : ℝ) = 1 / 2`, because the
  proof uses parts of Mathlib that no shipped chunk provides. Write a fraction, as in `(1 : ℝ) / 2 + 1 / 2 = 1`. v0.4.2 has
  this too.
- **`linarith`, `nlinarith` and `norm_num` in an indexed manuscript.** These closers find a proof, and the check then
  often refuses it, because the proof uses a lemma or an instance that Arta's list for the closer lacks. It calls the
  text `defective`, as if it had an error, and the message says `constant outside signature`. In our tests `linarith`
  and `nlinarith` failed on every claim about natural numbers and on every equality, and `norm_num` failed on most
  claims. Use `omega` for natural numbers, and `ring` for an equality that holds by algebra alone. `omega` fails in the
  same way on some claims, in our tests on those with `↔`, `%`, `/` or `∣`. It sees a fact in its brackets only if the
  proof has stated it, so state a library's fact in a sentence first and write `omega [this]`. v0.4.1 and v0.4.2 have
  this too.
- **A leftover period before a continuation line.** It is refused at its own line, and most often with “Delete the final
  period”. Before a next line that begins with a word such as `and`, inside brackets, and in the last step of a chain,
  the message is another, such as `unexpected input before the end of the sentence`. Delete the period all the same.
- **An export of your own, in the Arta engine.** `arta check --export` accepts the solutions that ship with the engine.
  It refuses an export that you make from this release's corpus, even of the registered proof itself, and that refusal
  says nothing about your proof. The registered statements were made with Mathlib v4.36.0-rc1, and the corpus uses
  Mathlib v4.36.0, where some definitions beneath ℝ have changed. The engine also wants every record of its own export
  for that theorem, even those that your proof does not use, and it refuses a new lemma whose name begins with
  `Corpus.Axler`. There is no supported way around this yet. v0.4.0, v0.4.1 and v0.4.2 have this too.
- **A statement page that you write yourself, in the Arta engine.** Start from the page that ships with the theorem. The
  engine turns away some pages that the Definition allows, such as one with `Let u, v: V`, with a tab after `Suppose`,
  with a part labeled `(ii)`, or with a byte order mark. v0.4.0, v0.4.1 and v0.4.2 have this too.

## Commands

| Command | What it does |
| --- | --- |
| `check FILE [--not-a-book] [--prose-strict] [--junk=report\|fail] [--trust-chunks PFX[,PFX…]] [--json]` | Check an author file |
| `check FILE --theorem T [--json]` | Check an indexed manuscript |
| `render FILE [-o OUT] [--only RESULT] [--draft] [--pdf] [--trust-chunks PFX[,PFX…]]` | Check a chapter, or each chapter of a book, and [make web pages of it](#render-your-book) |
| `new FILE [--theorem T]` | Write a starter, never over an existing file |
| `theorems [BOOK]` | List the indexed theorems that `--theorem` accepts |
| `convert-periods [--apply] [--theorem T] SRC OUT` | Take the statement periods out of [a v0.4.0 or v0.4.1 book](#updating-a-book-from-v040-v041-or-v042) |
| `vocabulary` | Print every [sentence form](#sentence-forms), the reserved words and the refused spellings |
| `explain FILE [--theorem T \| [--not-a-book] [--trust-chunks PFX[,PFX…]]]` | Say in a few sentences what a file of this kind needs, then check it |
| `replay` | Check the published proof of each indexed theorem again, with its controls |
| `doctor` | Diagnose the toolchain, the build, disk space and Git |
| `dev COMMAND` | Tools for working on books, such as [`dev certify`](#the-certificates-of-a-file) and [`dev citations`](#the-citations-and-order-of-a-book), and on Arta Lean itself; `./arta-lean dev --help` lists them |

Where a command takes the name of a theorem, a module or a book, a name that selects nothing is an error.

### The certificates of a file

For each proof of an author file, `check` builds a certificate: a derivation, by the rules of Arta's semantics, that
the text corresponds to the Lean proof. A checker proved sound in Lean then checks it.
`arta-lean dev certify [--json] [--explain THEOREM] FILE` shows this work, one proof at a time: `checked` with its
steps and claims, or the stage that refused it and why. `--explain THEOREM` adds each step of that theorem's proof and
the rules tried for it. It asks everything that `check` asks, takes the same options, `--not-a-book` for a draft among
them, and exits as `check` does ([Verdicts](#verdicts)). It passes no file that `check` does not accept. It prints each
of `check`'s reasons on standard error.

A file that has no Arta proof passes if `check` accepts it, with no certificate. An `example` with an Arta proof is
refused, because Lean discards the proof before it can be certified. Give it a name.

With `--json`, stdout has one JSON object on each line. What the file's own Lean code prints goes to stderr, with the
errors. Each proof that was judged gives one object of `kind` `theorem`, as soon as it is judged. A cited result has no
proof, so it gives none. The last object has `kind` `summary`, and its `status` is the verdict of `check`:

| `kind` | Other fields |
| --- | --- |
| `theorem` | `file`, `name`, `stage`, `why`, `validator`, `validator_mismatches`, `steps`, `identifications`, `open_results`, `conventions`, `reached_conventions`, `pipeline_complete` |
| `summary` | `schema` (2), `file`, `status`, `proofs`, `error_count`, `stages`, `pipeline_complete` |

`stage` is `checked`, `relative` or the stage that refused the proof, and `why` gives the reason. `relative` is for a
proof that rests on open results, those that hold a `sorry`: its text passed every stage, with their statements taken as
given. It has no certificate, so the command exits 1. `open_results` lists the open results behind a proof, first the
theorem itself if its own proof holds a `sorry`. Each has its `name` and its `module`, which is `null` for one of the
file itself. The list is `null` where the check cannot say which they are: the search for them reached a limit, or the
proof was not read. `validator` is the reader's own verdict on how the proof follows its text: `accepted`, `refused` or
`unknown`. A `theorem` object also has fields about the search for its certificate, which can change in any release.

If the run is cut short, the objects already written stay and no summary follows. A crash of Lean does this, and so does
code in the file that ends the process, which can even exit 0. So a program should accept the output only if the command
exits 0, the last object is a summary, its `status` is `accepted` and its `proofs` is the number of objects before it.

### The citations and order of a book

`check` reads one file. It cannot see that no later chapter proves a result that this one cites from the book itself, or
that a later chapter names the library's version of a result that this one already uses. After `lake build`,
`arta-lean dev citations ROOT [PREFIX]` reads the whole book: every module that `ROOT` imports whose name begins with
`PREFIX`, or with `ROOT` if you give no `PREFIX`. From the book's project, run

```sh
/path/to/arta/checker/arta-lean dev citations MyBook
```

It exits 0 if all of the following hold. Otherwise it exits 1, with a line on stderr for each fault:

- some module has a name that begins with `PREFIX`, so a mistyped name does not pass;
- the book proves each result that it cites from itself, with a sentence `Theorem 4.8 of MySource is proved by …`;
- no proof that such a sentence gives for a cited result, of the book or of another work, rests on that result, on a
  citation of the book that is not proved, or on an axiom beyond Lean's standard three;
- Lean's instance search agrees about what each theorem still rests on;
- each name in an `arta_counterparts` list of a book with numbered results is that of something the book imports;
- if the book names the library's versions of its results with `arta_counterparts`, no numbered theorem uses a later
  result of the book, another one of the same number, or the library's version of itself or of a later one. Every
  numbered theorem is judged, whether or not it cites anything, except one marked `@[transcribes …]`. So a book can fail
  here although all its citations are proved.

A citation is of the book itself if its source is the key that the book declares, as in `arta_book source MySource`. A
book that declares no key cites only other works, so none of its citations needs a proof. The report says when that is
so.

The report on stdout lists the book's citations of itself and of other works, and what each theorem rests on. It is for
people, and its wording can change. A program should read the exit status; there is no `--json`. Of the citations,
`dev citations` judges only those that a heading makes with `(cited: …)`. It does not replace `check`, which each file
still needs.

## Reproduce the bundles

The HTML renderer also needs Node.js (>= 18.13.0); Temml 0.14.0 is vendored, so no `npm` install is required.
With Python 3.10, `tomli` is needed only when selecting a custom notation table with `--table`. From `checker/`, run

```sh
python3 ArtaCore/Examples/replay_bundles.py .cache/examples
```

Each replay needs a fresh or empty output directory. Open `.cache/examples/README.md` to browse the results. Each
example contains its original listing, the checked proof, the HTML rendering, the source map, the list of closers, two
checker records and a README. The text and JSON records identify the local implementation revision.

With `--table TABLE`, `scripts/arta_render.py` typesets the formulas by a notation table of your own, which gives a Lean
term its TeX. The head of [`scripts/render/notation.toml`](scripts/render/notation.toml) says how to write one. The
renderer adds the parentheses that the levels of the signs call for: a row `'#1 \cdot #2'` sets a + b in parentheses
and f x without. Signs such as + and ⊔, or ⋅ and ⊗, share a level, and the page does not show which of the two holds more
tightly. So a term beside another sign of its level gets parentheses too, as in c + (x ⊔ u), (a ⋅ b) ⊗ c and
A × (B ∩ C). There are [exceptions](#when-a-notation-table-drops-parentheses), including + beside −. A quotient
after ⋅ or after a minus in front keeps its parentheses: in ℕ, 2 ⋅ (1 / 2) is 0 and 2 ⋅ 1 / 2 is 1. In v0.4.3 a row had
to write these itself, and one that does may stay as it is.
A key can be nearly any formula, also one with a book's own words, as in `image(#1, #2)`. The renderer checks the syntax
of each row, refuses a table with a faulty one, and names each such row with its line. A row is faulty too if its
template leaves out an argument of its key. Where the text gives the variable of a function its type, the key does too,
as in `fun #x : #1 ↦ #2`. Give a command its argument in braces, `\sqrt{#1}`: without them TeX takes only the first
letter of what the hole holds, and the renderer does not refuse such a row. For `--latex` and `--pdf`, a row may use only
commands that set mathematics, and the renderer names each row that uses another, such as `\input`: LuaLaTeX could read a
file by it. Write a sign that it may not name as itself.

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
imports and of its project's `lakefile.lean`. That is why Arta Lean is for cooperative authors: a file can run any
program Lean can, and nothing it prints is evidence. An indexed manuscript is read as data, but its check still runs the
corpus's Lean. Check only files and books whose code you would build. The Arta engine runs none of the author's code.

A verdict on an author file is about that file alone. The check cannot see how the modules it imports were built, so
each book or chunk that it imports needs a check of its own. It reads each of them as it was last built, and gives no
verdict if its source has changed since ([Verdicts](#verdicts)).

A book that imports chunks of its own project is accepted only with your consent, and on their author's word
([Chunks of your own project](#chunks-of-your-own-project)).

## License

The checker code, the authored Lean justifications and the generated records are licensed under Apache-2.0. The corpus
chapters and the published proofs transcribe Sheldon Axler's *Linear Algebra Done Right*, fourth edition (2024),
except the proofs of `scalar_neg_smul` and `ordered_degrees_independent`, which are auxiliary proofs written for this
transcription. His text is licensed under CC BY-NC 4.0. No endorsement by Sheldon Axler is implied. Each HTML
rendering embeds Temml's MIT-licensed stylesheet; the vendored copy in
`scripts/render/mathml/vendor/temml/` supplies its copyright and permission notice.
[Axler's book](https://linear.axler.net/) · [License assignments](REUSE.toml) ·
[License texts](../LICENSES/) · [Vendored Temml license](scripts/render/mathml/vendor/temml/LICENSE)
