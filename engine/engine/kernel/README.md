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

The words and statuses are `ArtaEngine.Check.Verdict`'s, the engine's one
definition of them, which `arta-checked-rows` also prints and reads.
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
gives it the driver's fixed variables as its whole environment. On macOS and
Linux alike, `arta check` starts `arta-kernel` itself through `arta-exec`, with
four variables as its whole environment.
Linux requires bubblewrap and returns no verdict if it cannot establish confinement.

### Linux sandbox manifest

| Mount | Access and purpose |
| --- | --- |
| `/usr`, `/bin`, `/lib`, `/lib64` (where present) | Read-only system tools and loader. |
| `/etc/alternatives` | Read-only Debian alternatives for system tool links. This is the sole host mount under `/etc`. |
| `/lean`, `/engine`, `/inputs` | Read-only toolchain, engine installation and snapshotted input files. |
| `/proc`, `/dev`, `/tmp` | Private process view, devices and temporary storage. The home directory is `/tmp/home`. |

## Build and test

Run from the engine root (the top-level `engine/` directory in the public
repository, or the root of the development repository) in the separate
`engine/kernel` package. It builds
the Arta executable `arta-kernel` and the C launcher `arta-exec`. The regression runner also uses the
launcher to record and recover checker groups on both platforms. The link audit checks the executable's objects, archives and dynamic dependencies
against the combined driver and comparator allowlist.
The comparator loads each export as a Core source and compares pairs of arena
cells. The allowlist excludes the term materializer and the distribution export
parser. The build checks the compiler revision, direct Lean imports, source
exclusions, con-agua's executable digest, the cross-checkers' digests against
the builds committed for the platform (`BINARIES` in `build_checkers.py`), and
the comparison objects' imported symbols. It lists the driver's native Lean ABI symbols and system imports in
`obj/kernel-native-symbols.txt`.

One build of a checkout runs at a time: a second is refused while the first holds
`.cache/arta-kernel/build.lock`. A build installs into `.cache/arta-kernel/stage` and publishes
at its end, removing `installed.json` first and writing it last, so that a build stopped part way
leaves either a whole installation or one the public command refuses for want of `installed.json`.

On Linux the audit reads lld's input column. Each nonproject object or archive
must match its absolute installation path and SHA-256 in the table for the
host architecture. The tables come from the two Lean distribution archives
pinned in the [judge Dockerfile](../../validation/arta-engine/step0b/Dockerfile).

### The three checkers

The kernel runs three checkers it does not build itself: con-agua `fa516c1d`,
con-ron `de06320f` and con-leche `600d3b58`. Each builds from its upstream
source with pinned toolchains. `build.sh` accepts only a con-agua executable
whose SHA-256 [`check_link.py`](check_link.py) lists for the host, and
[`build_checkers.py`](build_checkers.py) checks each source archive's SHA-256
and each compiler's revision before it builds con-ron and con-leche.

**con-agua on macOS.** [`build-agua-macos.sh`](../../validation/arta-engine/step0/build-agua-macos.sh)
assembles con-agua's published x86-64 machine code and links it with the
upstream C harness into a Mach-O program. From the archive of the pinned
revision its output is byte for byte the executable `check_link.py` lists,
SHA-256 `635bb930487d2e24258242b4023cd32a624ddebcdd8384572e00eeea77eb9ba9`,
with these tools:

- LLVM 22.1.8 for `clang`, `lld`, `llvm-nm` and `llvm-objcopy`: the official
  archive `LLVM-22.1.8-macOS-ARM64.tar.xz` (SHA-256
  `f260f4f7c0d430828a81ae8a3826a1d63fc0963ec2459489308cc23b1f7eab4f`), or
  Homebrew's `llvm@22` with any LLD that has the ELF driver (LLD 21.1.2 and
  23.1.1 give the same output);
- Command Line Tools for Xcode 16.2, or Xcode 16.2, which ship macOS SDK 15.2
  and `ld` 1115.7.3. Apple offers both at
  <https://developer.apple.com/download/all/> to anyone with an Apple ID. The
  Command Line Tools install into `/Library/Developer/CommandLineTools`,
  replacing any other version there. An Xcode 16.2 kept at its own path and
  named by `DEVELOPER_DIR` should serve as well, but that route is untested.
  With either selected, `xcrun --show-sdk-version` prints 15.2.

The upstream machine code comes out the same with any of these, but the Mach-O
wrapper records the SDK version, the minimum macOS version (taken from the SDK
when `MACOSX_DEPLOYMENT_TARGET` is unset), the SDK's libSystem version and the
linker's version. So another SDK, deployment target or linker gives a different
executable, which `build.sh` refuses: leave `MACOSX_DEPLOYMENT_TARGET` and
`SDKROOT` unset. The program is x86-64, so Apple silicon runs it under Rosetta
(`softwareupdate --install-rosetta`).

**con-ron and con-leche.** `build_checkers.py` downloads each pinned source
archive from GitHub, checks its SHA-256, builds con-leche with Lean 4.35.0 and
con-ron with Rust nightly-2026-09-17 (Cargo fetches the crates its lock file
pins from crates.io), and installs both in `.cache/arta-kernel/verified/` with a
`checkers.json` of their digests. `--archives DIR` (by default
`.cache/arta-kernel/downloads`) keeps the archives and Cargo's home, so a
rebuild needs no network. Any installation of the pinned compilers will do,
since `build_checkers.py` checks Lean's and rustc's commits. rustup's
`nightly-2026-09-17` consists of the official `rustc`, `rust-std` and `cargo`
archives at <https://static.rust-lang.org/dist/2026-09-17/>, which each
archive's `install.sh --prefix=DIR` also installs.

From the engine root on macOS, with elan, rustup and Command Line Tools for
Xcode 16.2 installed:

```bash
export PATH="$HOME/.elan/bin:$PATH"
agua=fa516c1d5fa4cddb01c9e8e2e56d88a1461864bb
mkdir -p .cache/con-agua/src
curl -fLsS -o .cache/con-agua/source.tar.gz https://codeload.github.com/leanprover/con-agua/tar.gz/$agua
echo "2587f44d08828a94159a37f82d2e2e4bfa251126cda57e7259adaeeaf2f2508b  .cache/con-agua/source.tar.gz" |
  shasum -a 256 -c -
tar -xzf .cache/con-agua/source.tar.gz --strip-components=1 -C .cache/con-agua/src
llvm=LLVM-22.1.8-macOS-ARM64
curl -fLsS -o .cache/con-agua/$llvm.tar.xz \
  https://github.com/llvm/llvm-project/releases/download/llvmorg-22.1.8/$llvm.tar.xz
echo "f260f4f7c0d430828a81ae8a3826a1d63fc0963ec2459489308cc23b1f7eab4f  .cache/con-agua/$llvm.tar.xz" |
  shasum -a 256 -c -
tar -xJf .cache/con-agua/$llvm.tar.xz -C .cache/con-agua $llvm/bin/clang $llvm/bin/clang-22 \
  $llvm/bin/lld $llvm/bin/llvm-nm $llvm/bin/llvm-objcopy $llvm/lib/clang/22/include
export DEVELOPER_DIR=/Library/Developer/CommandLineTools  # Command Line Tools for Xcode 16.2
env -u MACOSX_DEPLOYMENT_TARGET -u SDKROOT bash validation/arta-engine/step0/build-agua-macos.sh \
  .cache/con-agua/src .cache/con-agua/build .cache/con-agua/$llvm/bin .cache/con-agua/$llvm/bin/lld
mkdir -p .cache/arta-kernel/bin
install -m 755 .cache/con-agua/build/checker .cache/arta-kernel/bin/con-agua
elan toolchain install leanprover/lean4:v4.35.0
rustup toolchain install nightly-2026-09-17 --profile minimal
engine/gate.py lake -d engine/kernel env python3 engine/kernel/build_checkers.py \
  --lean-root "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0" \
  --rust-root "$(rustup run nightly-2026-09-17 rustc --print sysroot)"
engine/gate.py lake -d engine/kernel env bash engine/kernel/build.sh
```

`build.sh` uses the engine root's staged or previously installed
`.cache/arta-kernel/bin/con-agua`; an explicit `CON_AGUA` names another
executable. It verifies the digest before use.

**con-agua on Linux.** The `con-agua` target of the
[judge Dockerfile](../../validation/arta-engine/step0b/Dockerfile) builds the
executable `check_link.py` lists for Linux, SHA-256
`f428ddff9ee9b09a24d49460d39aeb9e4bb8496adde2c45a74263dbc4e06551f`: con-agua's
machine code and C harness linked statically with musl 1.2.5 into an x86-64
program. Everything it uses is pinned: Debian 13's `trixie-slim` image by
digest, clang 19.1.7, LLD 19.1.7 and musl 1.2.5 at their versions in
snapshot.debian.org's archive of `20261123T000000Z`, and the source archive by
SHA-256. Every intermediate file is named, and `SOURCE_DATE_EPOCH` is the
revision's commit time. The stage always runs as linux/amd64, so every host runs
the same programs on the same inputs: an x86-64 host natively, Docker Desktop
on Apple silicon under emulation, and an arm64 Linux host once QEMU is
registered for amd64 executables. Builds with Docker Desktop on Apple silicon
give the digest above. From the engine root, with Docker's default builder,
BuildKit:

```bash
docker build --target con-agua --output type=local,dest=.cache/con-agua/linux \
  - < validation/arta-engine/step0b/Dockerfile
```

The build names the executable `checker`, as upstream's Makefile does, and
writes beside it `musl-copyright`, the license statement of the musl linked into
it. On a Linux host, install it for `build.sh`, which on arm64 runs it with
`qemu-x86_64`:

```bash
mkdir -p .cache/arta-kernel/bin
install -m 755 .cache/con-agua/linux/checker .cache/arta-kernel/bin/con-agua
```

On macOS these two lines would replace the macOS executable, which `build.sh`
needs there.

**Linux.** The rest of the Linux build is not tested in this release. It runs in
the image the judge Dockerfile defines. It installs Lean 4.36.0-rc1 and 4.35.0
at the paths the link tables and `build_checkers.py --linux-offline` name, with
clang 19, bubblewrap, and QEMU on arm64, and it copies the con-agua above to
`/opt/con-agua/checker`, the default `build.sh` uses there. Run the image as a
privileged container, since bubblewrap nests namespaces. Inside it,
`--linux-offline` builds con-ron and con-leche without a network from what
`--archives` holds: the host's three Rust archives from the 2026-09-17 nightly,
which [`rust-linux.sha256`](rust-linux.sha256) pins, the two source archives,
and Cargo's `registry/cache` and `registry/index` from an online build.

**The release's executables.** A release that rebuilds the engine attaches
the checker executables, with their SHA-256 in its `SHA256SUMS`. v0.4.2 is
the latest that does.
They are `con-agua-macos-x86_64` and `con-agua-linux-x86_64`, which are executables `check_link.py` lists, and
`con-ron-macos-arm64`, `con-leche-macos-arm64` and their
`checkers-macos-arm64.json`, the publisher's `build_checkers.py` build for
Apple silicon of the pinned sources. Beside them, also in `SHA256SUMS`, is
what the licenses of their code require. `THIRD-PARTY-NOTICES.txt` lists, for
each executable, every body of code linked into it, with its version, its
license, the attached files holding that license's text, and where its source
is; the texts are the `LICENSE-*.txt` files. Among them are
`LICENSE-Apache-2.0.txt`, the license of the three checkers' sources, and
`LICENSE-musl.txt`, the statement of the musl linked into
`con-agua-linux-x86_64`. `con-leche-macos-arm64` links GMP statically, which
the release distributes under the GNU LGPL v3, so the release also attaches
`con-leche-macos-arm64-relink.tar.xz` (con-leche's object files and the link
step that made them into con-leche, with which you can relink it with a
modified GMP; its `README.txt` says how), `gmp-6.3.0.tar.xz` (GMP's unmodified
source), and `lean-4.35.0-darwin_aarch64.tar.zst` (the Lean toolchain archive
the relink step uses). The executables are a convenience in
place of the builds above. `build.sh` checks the digest of each: con-agua's
against `check_link.py`, those of con-ron and con-leche against
`build_checkers.py`. A rebuild with the toolchains above reproduces all three
byte for byte. If you do not rebuild them, you trust the release's publisher
that the executables come from those sources. From the engine root, with the
downloaded files in `$ASSETS`:

```bash
(cd "$ASSETS" && shasum -a 256 -c SHA256SUMS --ignore-missing)
mkdir -p .cache/arta-kernel/bin .cache/arta-kernel/verified
install -m 755 "$ASSETS/con-agua-macos-x86_64" .cache/arta-kernel/bin/con-agua
install -m 755 "$ASSETS/con-ron-macos-arm64" .cache/arta-kernel/verified/con-ron
install -m 755 "$ASSETS/con-leche-macos-arm64" .cache/arta-kernel/verified/con-leche
install -m 644 "$ASSETS/checkers-macos-arm64.json" .cache/arta-kernel/verified/checkers.json
engine/gate.py lake -d engine/kernel env bash engine/kernel/build.sh
```

A browser marks what it downloads with the `com.apple.quarantine` attribute,
which `install` keeps and which stops macOS from running the executable; after
checking `SHA256SUMS`, remove it with `xattr -d com.apple.quarantine` on each
installed file. `curl` does not set it. On Linux, install only
`con-agua-linux-x86_64` as `.cache/arta-kernel/bin/con-agua` and build con-ron
and con-leche as above.

### The installation and its tests

Set `ARTA_CROSS_CHECK=con-leche` at build time on a
designated installation. The installed package consists of `.cache/arta-kernel/bin/`,
its sibling `cross-check` file, `installed.json` (the SHA-256 of each installed tool, which the
public command checks before it runs one) and its `toolchain` link to the pinned Lean release.
Protect these and the reference inputs as part of the trusted installation.

```bash
engine/gate.py lake -d engine/kernel env bash \
  validation/arta-engine/kernel/run.sh --chapter .cache/step0b/native-macos
```

The suite exercises real checker, comparison, process and primitive controls.
The validation programs that need a separate physical record count use the
arena reader in [WireCount.lean](../../validation/arta-engine/kernel/WireCount.lean).
The `--chapter` directory must contain `chapter-a.ndjson`, `match.ndjson` and
`mismatch.ndjson` from E-C. The focused suite also runs without the chapter.
