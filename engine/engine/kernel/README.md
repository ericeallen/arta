# Kernel verdict on an inert proof

`arta-kernel` checks whether a solution export proves the headings supplied by the
reader. The reader owns the heading list and the reference export. The proof author
supplies only the solution. The reference may contain a proof hole at each requested
theorem. A definition heading supplies its complete value. The upstream reader must
include the pinned host foundation and the three permitted axioms in the reference.
The installation independently exports those 45 roots and their dependencies from
the pinned Lean distribution. Its 469 declaration records contain 590 constants
and have a committed SHA-256. The
installer verifies the bytes and runs con-agua on them. The driver hashes the
installed bytes again before parsing them.

The command takes three regular files for a bare export and can take a fourth for
a rule checker's proof inventory. It needs no network or build at check time.

```sh
.cache/arta-kernel/bin/arta-kernel HEADINGS.json CHALLENGE.ndjson SOLUTION.ndjson
.cache/arta-kernel/bin/arta-kernel HEADINGS.json CHALLENGE.ndjson SOLUTION.ndjson INVENTORY.ndjson
```

An external proof is the default (`--export`). The caller selects `--helper` for
the engine helper's own output. Both accept `--host HOST.ndjson` after the mode.
The reader binds a larger admitted host or Almanac by supplying its complete
export and a `{"hostSha256":"…"}` row. Without that row the installed foundation
is the host. The chapter challenge and inventory always contribute their own
records. A host digest and its file must be supplied together.

The heading list is nonempty. Each row gives one kind and one exact Lean name.
String and natural-number components preserve identities that dotted spelling loses.
For example, the list for the Ch6A control is

```json
[{"theorem": ["Corpus", "Axler", "inner_definite"]}]
```

A definition row uses `"definition"` in place of `"theorem"`. Supply the same
pinned Lean 4.36.0-rc1 export format (3.1.0) for both exports. The driver takes
one private snapshot of each input and supplies those bytes to every stage.

For proof text, the rule checker supplies its assembled theorem and the
identities of its lifted sentence justifications. For example, the only sentence
in Ch6A's proof of `inner_definite` gives this row.

```json
[{"theorem":["Corpus","Axler","inner_definite"],
  "sentences":[{"leaf":["Corpus","Axler","inner_definite","sentence1"]}]}]
```

Each lifted theorem keeps the full local context, including unused binders.
A `{"rule":NAME}` entry requires a theorem with the exact inventoried type and
proof, including calls to its children. A `{"leaf":NAME}` entry admits a safe
theorem at the declared type when the inventory supplies a proof hole. A
plain name in the sentence list is the original spelling for a leaf. The
heading itself has a fixed assembly that must reach every listed sentence.
The same statement challenge serves bare proofs and proofs with a separate
inventory. Every record in that inventory must preserve the challenge, and the
solution must preserve every inventory record. This includes proof-local
definitions, instances and domain obligations.

The reader can assign a witness its private names and its permitted constants.

```json
{"slot":["Book","witness"],"auxPrefix":["Book","_aux",1],"constants":[["True"],["True","intro"]]}
```

A helper auxiliary must be a theorem strictly below the assigned numeric slot
prefix, reachable from that witness and owned by that slot. Only the witness and
the slot's other helpers may use it, so Arta refuses unused and cross-slot
helpers and a library declaration that uses one. A contradiction's witness of
`False`, named by the slot's witness with `_false` appended, follows the same
rules as a helper. In helper mode every additional
declaration must have that authorization. An external proof can also bring
fresh safe library declarations outside reserved namespaces, including unused
lemmas. A component that begins with an underscore marks a generated name, and
the reader refuses authors one. Within the book's root namespaces such a name is
reserved for the reader's records and the slots' own records. A slot's walk enters
its helpers and the library declarations its bound admits. The bound includes
the references in each of them, including types, bodies and inductive blocks.
Neither the witness nor anything its walk enters refers to the heading of the
witness's own assembly or to its other sentences. A reader can reserve
additional structured namespace prefixes with `{"reserve":NAME}`. Each collision
with a challenge, inventory or host name must match its authorized record.

| Standard output | Normal exit | What completed |
| --- | ---: | --- |
| `accepted` | 0 | Con-agua accepted the whole solution, the selected verified cross-check accepted, and Arta verified every reference record and designated assembly. |
| `refused` | 1 | A verified checker identified an invalid declaration or a positively unsupported construct, the codec refused the submitted data, or Arta found a different record or a forbidden axiom. |
| `no verdict` | 2 | A required stage could not complete. The diagnostic identifies the stage, resource limit, interruption, or incomplete response. |

Require the exact output line including its newline together with the matching
exit status. A missing or truncated record gives the caller no verdict. Stderr
contains checker timings, the reason for a refusal or missing verdict, and the
verified declaration count on a successful cross-check. `--timeout-ms N` before the filenames
sets a positive deadline for each external checker. The default is five minutes.

## What runs

1. The driver scans the private snapshots as inert data. Its in-process comparator checks the format, complete
   inductive units, orphan expression cells, projection owners and declaration
   safety. It reads the installed foundation under the build's pin. A postulate is
   admitted only as the foundation's own record or as one of the reader's authorized
   holes. It compares all challenge records with the inventory
   and all expected records with the solution. Trusted-input errors give exit 2.
   A malformed or forbidden solution gives exit 1 before kernel checking.
   Both the solution and the negative-probe path draw on a work allowance sized from
   their input bytes. Exhaustion gives exit 2. A runtime panic terminates the driver.
2. Con-agua checks every solution declaration. The designated cross-check runs
   with `--verified --jobs=1` on the same bytes. The ordinary profile uses
   con-ron. The alternative profile uses con-leche. Arta matches each checker's
   exact protocol and compares the verified count with its independent count of
   declaration records. A complete inductive block counts once.
3. Acceptance requires both checks and the record comparison. Definitions fix
   their values, safety and hint kinds. Regular hint heights may vary. Inductives
   fix their membership, constructors and recursor rules. Ordinary theorems and
   rule nodes fix their types and values. Only designated witnesses can vary.
   The original three-file interface also accepts a proved bare heading as a
   statement target. Expressions are compared structurally up to consistent
   renaming of bound variables and universe parameters, with let-dependency
   flags and projection owners preserved. The decoder checks the fields of every
   format 3.1.0 record, including unused cells. Export expressions with the
   exporter's metadata flag off. Any wire `mdata` cell is inadmissible. A checker disagreement yields
   refusal. An unrecognized response or incomplete check gives no verdict.
   A theorem's name is its sequence of string and numeric components throughout the
   comparison. This includes components containing dots or Lean quotation marks.

### Checker revisions and trust

The replay verdict of record uses con-agua `fa516c1d` and its vendored con-ron
`de06320f` and con-leche `600d3b58`. The latter two build from pristine source
with their respective pinned compilers. [Con-agua's upstream pins](https://github.com/leanprover/con-agua/blob/fa516c1d5fa4cddb01c9e8e2e56d88a1461864bb/vendor/UPSTREAM)

The modular tier uses con-leche `62ca1fd2` and its Lean 4.35.0 compiler. Its
theorems justify the label **accepted (modular), pending replay**. Publication
takes the replay verdict. A disagreement is reported with both revisions and
replay decides the result. [Modular theorems](https://github.com/leanprover/con-leche/blob/62ca1fd2dc083d446ba06c981b82ad0f469ff6bd/ConLeche/MainTheorem.lean)

On Linux the driver reads the submitted bytes in its own process. It runs each
external checker inside bubblewrap with a private network, PID namespace and
temporary directory. The installed tools and input snapshots are read-only. On
Linux/arm64 the pinned x86-64 con-agua runs through QEMU. macOS runs the tools
natively, using Rosetta on Apple silicon for con-agua. Each starts through
`arta-exec` ([exec.c](exec.c)), a separate program outside the audited link, which
gives it the driver's fixed variables as its whole environment.
Linux requires bubblewrap and returns no verdict if it cannot establish confinement.

### Linux sandbox manifest

| Mount | Access and purpose |
| --- | --- |
| `/usr`, `/bin`, `/lib`, `/lib64` (where present) | Read-only system tools and loader. |
| `/etc/alternatives` | Read-only Debian alternatives for system tool links. This is the sole host mount under `/etc`. |
| `/lean`, `/engine`, `/inputs` | Read-only toolchain, engine installation and snapshotted input files. |
| `/proc`, `/dev`, `/tmp` | Private process view, devices and temporary storage. The home directory is `/tmp/home`. |

## Build and test

Run from the repository root in the separate `engine/kernel` package. It builds
one Arta executable, `arta-kernel`, and on macOS the C program `arta-exec`. The
link audit checks the executable's objects, archives and dynamic dependencies
against the combined driver and comparator allowlist.
The comparator loads each export as a Core source and compares pairs of arena
cells. The allowlist excludes the term materializer and the distribution export
parser. The build checks the compiler revision, direct Lean imports, source
exclusions, con-agua's executable digest, and the comparison objects' imported
symbols. It lists the driver's native Lean ABI symbols and system imports in
`obj/kernel-native-symbols.txt`.

On Linux the audit reads lld's input column. Each nonproject object or archive
must match its absolute installation path and SHA-256 in the table for the
host architecture. The tables come from the two Lean distribution archives
pinned in the [judge Dockerfile](../../validation/arta-engine/step0b/Dockerfile).

```bash
export PATH="$HOME/.elan/bin:$PATH"
# Stage the built, pinned con-agua checker for this host.
mkdir -p .cache/arta-kernel/bin
install -m 755 "$CON_AGUA_BUILD/checker" .cache/arta-kernel/bin/con-agua
# Paths to Lean 4.35.0 and Rust nightly-2026-09-17, respectively.
engine/gate.py lake -d engine/kernel env python3 engine/kernel/build_checkers.py \
  --lean-root "$LEAN_435_ROOT" --rust-root "$RUST_NIGHTLY_ROOT"
engine/gate.py lake -d engine/kernel env bash engine/kernel/build.sh
engine/gate.py lake -d engine/kernel env bash \
  validation/arta-engine/kernel/run.sh --chapter .cache/step0b/native-macos
```

The default is this checkout's staged or previously installed `.cache/arta-kernel/bin/con-agua`.
The Linux judge also supplies `/opt/con-agua/checker`. An explicit `CON_AGUA` selects
the built executable directly. The installer verifies its digest before use. The macOS
build command takes the upstream snapshot and an output directory. [Con-agua build](../../REPORT-step0.md#repeating-the-measurements)

Set `ARTA_CROSS_CHECK=con-leche` at build time on a
designated installation. The installed package consists of `.cache/arta-kernel/bin/`,
its sibling `cross-check` file and its `toolchain` link to the pinned Lean release.
Protect these and the reference inputs as part of the trusted installation.

The suite exercises real checker, comparison, process and primitive controls.
The validation programs that need a separate physical record count use the
arena reader in [WireCount.lean](../../validation/arta-engine/kernel/WireCount.lean).
The `--chapter` directory must contain `chapter-a.ndjson`, `match.ndjson` and
`mismatch.ndjson` from E-C. The focused suite also runs without the chapter.
For measurements, source pins and the offline Linux reproduction, see the
[kernel validation notes](../../validation/arta-engine/kernel/evidence.md).
