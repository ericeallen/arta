# Trusted Arta runtime

Build from the engine root: the top-level `engine/` directory in the public repository, or the root
of the development repository. The standalone Lake package has no package dependencies.

```sh
engine/gate.py lake -d engine/runtime build --wfail ArtaEngine
```

The public launcher looks for arta-lean-gate on PATH. To select a gate explicitly,
set `ARTA_LEAN_GATE` to its executable path. An unusable selection stops the build.
An installed gate sets its own admission order. On a host without a gate, the launcher takes
the exclusive build lock and allows one Lean worker. A later arrival can overtake a waiter.
After four hours of contention, the waiter exits with an error. Nested calls share the slot
through their recorded process group and its kernel start time. The host needs Python and a C compiler.
The wrapper and its guardian hold the same lock until the command and its group finish.
If both supervisors are killed, the next launcher checks the recorded start time and
reaps surviving work before admission. This covers commands that stay in their process
group, including Lean and Lake. A program that starts a new session owns that session's
cleanup. The default and corpus suites use the same launcher.

The trusted build allows 30 minutes for each Lean compilation, native link or Lean audit,
two minutes for a toolchain, dependency, symbol or Git query, and five minutes to compile
the C launcher. At a deadline the supervisor stops the tool's process group and fails the build.

Put engine modules under `ArtaEngine/`. The `ArtaReader` Lake library compiles the native
reader's existing sources under `engine/reader/`. Lake lists its roots. The gate compares them with the pure modules
derived from the reader's effect table and import graph. A module and all its reader imports must be free of I/O. Both
builds check the same reader source, resolved-import and native I/O rules.

Lake passes both libraries' module sets to
`trustedRuntime`, which checks source tokens and resolves direct imports with Lean on a
private search path. Each local olean comes from the source copy that passed the scan.
The host-table inspector lives in the root package's `ArtaAdmission` target.

`INPUTS` in `build.py` declares the gate's checkout files and source trees. The
build checks that each exists and that its imported Python modules come from
the declared files. Both the runtime and Core seal controls build private
copies from this declaration, including the Linux link pins on every host.

The gate links the trusted objects the public command imports and audits their link map, dynamic
libraries and native initializer symbols against an input-free program compiled in the same build.
It writes the initializer set and its SHA-256 under `.cache/arta-runtime/`. The executable is the
public command, `ArtaEngine/Main.lean`, linked as `.cache/arta-runtime/arta` with `launch.c`, which
fixes the environment and re-executes the command before Lean starts. A trusted module the command
does not import is compiled and audited module by module but not linked: both platforms' linkers
would drop its code, and on Linux lld's map would then omit it. Beside it the build writes
`reader-build.json`: the executable's digest, which the command compares with itself before it
checks anything, and the revision, with whether any declared input differed from it
(`modifiedSources`).

## Checking an exported proof

`arta check` checks a proof of one of the theorems the preview registers: the eleven published
theorems from Axler's *Linear Algebra Done Right*, which `book.json` lists.

```text
arta check STATEMENT [--theorem NAME] [--require-unconditional] --export FILE
```

A user submits two files: `STATEMENT`, a statement page whose heading states the theorem, and
`FILE`, a Lean export of its proof. `--theorem` names the theorem. Everything else the check reads
belongs to the installation. This preview checks exported proofs only. It refuses `--proof` before
it opens any input, and it reads no proof text.

### Installing the book

The command reads each registered theorem's files from `.cache/public-check-book`. A release
carries them as an asset, `arta-v0.3.1-public-check-book.tar.xz`. It includes, for each theorem, the files
`book.json` pins, and four that the command does not read: a sample statement page
(`statement.arta`) and exported proof (`solution.ndjson`) to check, the page's context without its
theorem (`context.arta`), and the theorem's name (`target.txt`). The release's `SHA256SUMS` lists
the asset's SHA-256 with those of the release's other files. From the engine root:

```sh
release=https://github.com/ericeallen/arta/releases/download/v0.3.1
asset=arta-v0.3.1-public-check-book.tar.xz
mkdir -p .cache/release-asset .cache/public-check-book
(cd .cache/release-asset &&
  curl -fL --fail-early -O "$release/$asset" -O "$release/SHA256SUMS" &&
  shasum -a 256 -c --ignore-missing SHA256SUMS) &&
  tar -xJf ".cache/release-asset/$asset" -C .cache/public-check-book
```

`--ignore-missing` skips the release's other files, which this step does not download. If a
download fails or the asset's digest differs, the step stops before it unpacks anything. Unpacked,
the book takes about 1.2 GiB. Each time it runs, the command checks `book.json` against a digest
compiled into it and every pinned file against `book.json`, so a changed or missing file gives no
verdict at the installation stage. Without the asset, a checkout can stage the book from its own
files, as the [staging instructions](../../validation/arta-engine/modules/parallelogram/README.md)
show, but then only `parallelogram` can be checked: the other ten theorems' challenges are in the
asset, not in the repository.

### Running it

With the runtime built, the [kernel installed](../kernel/README.md) and the book in place, run the
command from a directory where it can write its output. Here `root` is the absolute path to the
engine root.

Each check owns a private run directory under `${TMPDIR:-/tmp}/arta-check-UID`. At startup it reclaims
abandoned runs in that directory. Use a local temporary directory whose path other users cannot
replace. The launcher refuses an existing `arta-check-UID` directory that is a symbolic link, is owned
by another user or is open to group or others. The directories above it need only search permission.

If the statement is not a regular file, `arta check` leaves it unopened and gives
no verdict at statement input (exit 2). It refuses regular statement files larger
than 65,536 bytes (64 KiB) at the same stage (exit 1), before the reader sees any text.
Even within this limit, checking a crafted statement has no proven time bound.
Run `arta check` under a timeout when the statement is untrusted.

```sh
entry="$root/.cache/public-check-book/parallelogram"
"$root/.cache/arta-runtime/arta" check "$entry/statement.arta" \
  --theorem Corpus.Axler.parallelogram --export "$entry/solution.ndjson"
```

The command prints one line, a JSON record ([schema](final-record.schema.json)), and exits with
the status of its verdict: 0 for accepted, 1 for refused and 2 for no verdict, which means the
command could not decide. From the kernel stage on, it keeps the export it replays in a new
`arta-solution-…` directory. When the kernel accepts, it also writes the statement page's two
editions, `statement.html` and `statement.txt`, in a new `arta-page-…` directory.

### What it checks

The record names the stage a check stopped in. The stages run in this order:

1. **installation**: the executable's digest equals the one its build recorded
   (`reader-build.json`), each kernel tool's equals the one in the kernel's `installed.json`, and the
   book's files match `book.json`, as above.
2. **statement input**: the command reads the statement page.
3. **statement shaping**: the reader reads the page against the registered signatures and notation
   rows.
4. **target**: the command selects the theorem to check, and refuses one that is not registered.
5. **challenge**: the page's title and its complete canonical interface must equal the registered
   ones, the interface byte for byte. A page that differs in either is refused. A page that imports
   or assumes anything gives no verdict.
6. **installation**: the command reads the registered challenge, the reference export that the proof
   is checked against.
7. **statement display**: the command renders the statement for the two editions.
8. **proof input**: the command reads the export.
9. **kernel**: `arta-kernel` replays the export against the registered headings and challenge. Two
   independent checkers check every declaration. Only the pinned foundation's three axioms
   (propositional extensionality, choice and quotient soundness; `engine/kernel/foundation.txt`)
   are admitted, and an export that uses `sorryAx`,
   `Lean.trustCompiler` or native reduction (`Lean.reduceBool`, `Lean.reduceNat` and their
   axioms) is refused.
10. **statement page**: the command reads each edition back and checks it against the registered
    statement before it publishes them.
11. **unconditional replay**: with `--require-unconditional`, an acceptance that rests on a hole is
    refused.

The record reports the Arta rules as not checked, because an export has no proof text.

### Where verdicts come from

`ArtaEngine/Check/Verdict.lean` defines the three verdicts, their words and their exit statuses,
and only the code that prints the record sets the exit status. The driver
(`ArtaEngine/Check/Driver.lean`) names the stages and assigns one class itself: an I/O error in a
stage gives no verdict in that stage. Every other class is assigned where the failure is found:

- **The installation** (`profile` in `ArtaEngine/Main.lean`, and `load` in
  `ArtaEngine/Check/Book.lean`): every failure gives no verdict.
- **The statement's reading** (`admission` in `Driver.lean`): the shaper reports a refusal or no
  verdict, and `admission` keeps its class. The reader inside it refuses whenever it fails, except
  when its work allowance runs out, which gives no verdict. So a form the reader does not support,
  or a fault inside it, is refused where it should give no verdict. This errs only toward refusal,
  and the eleven registered statements read without meeting it.
- **The book** (`Book.lean`): a page that is not UTF-8, that names an unregistered theorem, or
  whose title or interface differs from the registered one is refused. A page with assumptions, a
  page that the registered contexts read with different failures, and a statement the command
  cannot display give no verdict.
- **The kernel**, as its [README](../kernel/README.md) says: a malformed or forbidden export and a
  disagreement between checkers are refused, and a failed trusted input or an incomplete check
  gives no verdict.
- **The statement page** (`ArtaEngine/StatementPage/Publish.lean`): the editions are the command's
  own output, so a failure to check or write them gives no verdict.

### Known limits

- Export mode checks the mathematics only, never a proof's sentences or citations.
- The interface comparison is exact. A heading that states the registered theorem with a bound
  variable renamed (`u` to `w`, say) is refused at the challenge stage.
- The command has no overall deadline. `arta-kernel` stops each external checker after 300
  seconds, but only part of the reader's work is charged to its allowance, so nothing bounds how
  long the reader spends on a statement page.
- The reader reads a formula's binders in near-linear time only when one `∀` introduces them all.
  Nested binders, and many references to bound variables, still take time that grows faster than
  linear, in the reader's elaboration rather than in its binder checks. For k variables, as the best
  of three runs of the reader, each in a fresh process, on a loaded Apple silicon Mac:

  | k | `∀ x₁ … xₖ : ℕ, x₁ = x₁` | `∀ x₁ : ℕ, … ∀ xₖ : ℕ, x₁ = x₁` | `∀ x₁ … xₖ : ℕ, x₁ = x₁ ∧ … ∧ xₖ = xₖ` |
  | ---: | ---: | ---: | ---: |
  | 160 | 0.022 s | 0.033 s | 0.031 s |
  | 640 | 0.046 s | 0.146 s | 0.200 s |
  | 1,280 | 0.062 s | 0.312 s | 0.867 s |
  | 2,560 | 0.155 s | 1.54 s | |

  The reader service that measured these takes requests of at most 64 KiB, which the last formula
  exceeds at 2,560.
- Admitting a notation row of a book takes time exponential in the number of pieces (words, symbols
  and operands) in the row's pattern. The command admits only the registered rows, which have at
  most five pieces each (`u is orthogonal to v`, say), so a submitted page cannot reach this.
- The seal audit certifies the product of `engine/runtime/build.py` and nothing broader.

## Reused objects and parallel compilation

The checks above run on every build, but a module's compiled outputs (its oleans, IR and object)
come from a content-keyed store, `~/.cache/arta-runtime-objects`, when nothing its compilers read
has changed. `engine/runtime/objects.py` defines the key: the invoked compiler's Lean commit, its
toolchain prefix (which the objects contain) and the platform; the exact `lean` and `leanc`
argument lists and environment, encoded so that the private build directory, which is new for
every build, drops out and no text can spell a path, with PATH fixed to `os.defpath` and without the
gate's slot, which the compilers never read, so that the builds of every slot share one store
(`build.compiler_environment`); the source bytes; and the output digest of every local module in
the import closure. So a one-byte edit misses for that module, and a module whose import's outputs changed
compiles again although its own source did not. Only a module whose source SourceAudit passed in
the same build, at that path and with those bytes, is kept or reused: these are all of a
compilation's inputs only where no code runs while it compiles, and SourceAudit is the check that
confines a trusted module to declarative commands. The probe programs the build writes compile
every time. The store keeps no result that names the private
build directory, which the key leaves out. An entry appears by one rename after its files are on
the drive. Every read of an entry checks each of its files against its manifest, and an entry that
fails the check, as one torn by a crash could, is removed and its module compiled again; the store
keeps the compilers' messages and prints them again. Storing is an optimization: a module whose
objects cannot be stored, on a full disk say, stays compiled, and the build says so. Each build
that opens the store, even one that then fails, prunes it to 3 GiB of entries, removing the least
recently used but never one that build used or one a running build is reading, so the entries one
build uses, staging less than a day old, and what a killed build stored until the next build ends
can each take it past 3 GiB. It deletes nothing but the directories it made in its own
`.incoming`, following no link. Each build compiles in its own directory under
`.cache/arta-runtime`, which it removes when it ends; the next build of the checkout removes one
that a killed build left. `ARTA_RUNTIME_OBJECTS` names another directory for the store, or `off`
for none; the object controls use an empty one.

The store trusts the user account, as ccache and Bazel's local disk cache do: whoever can write it
can as well rewrite the toolchain, the checkout or the checker binaries, so an entry planted there
is outside its threat model. It promises that no accident gives a stale answer, which content
keying provides, and two controls back that promise. A warm build must answer exactly as a cold
one: `validation/arta-engine/runtime/object_controls.py` builds an unchanged checkout, and one
with a type error, each with the store and with it off (`ARTA_RUNTIME_OBJECTS=off`), and requires
the same exit status and output; a fresh rebuild must find every module's outputs, byte for byte,
in the store. And every outward verdict (the release, a published example, the conformance record)
is confirmed by a cold build with `ARTA_RUNTIME_OBJECTS=off`.

`ARTA_RUNTIME_FRESH=1` compiles every module and refuses any stored output that differs from the
fresh one; the sealed controls' first build runs this way (`ArtaEngine/Core/controls/check.sh`).
`validation/arta-engine/runtime/object_controls.py` checks reuse, the one-byte miss, the rebuild of
importers and warm against cold through the real build, and `engine/runtime/test_objects.py` checks the store
with a stand-in compiler. Where the store cannot be written, every module
compiles.

`ARTA_RUNTIME_REUSE_RECORD` names a file to which the build appends the name of each module it
takes from the store, as it reports the module, so a build that fails later still lists the
modules it reused before. The sealed differential's recordings
(`validation/arta-engine/runtime/sealed_differential.py`) take reuse from this file, never from the
output, whose progress lines a compiler message can quote.

Independent modules compile concurrently, at most `LEAN_NUM_THREADS` at a time, the number of Lean
processes the gate gives a slot; the build reads it and sets no gate variable. Modules are still
reported, checked and linked in one topological order, and a failed build reports what a serial one
would: every module up to the first failure in that order, then the failure.
