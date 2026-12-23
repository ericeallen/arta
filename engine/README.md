# The Arta engine

The engine will implement the whole of Arta. This directory is a snapshot of its source at the published commit: a
Lean 4 project separate from [Arta Lean](../checker/README.md), with its own Lean toolchain. Its command, `arta check`,
checks an exported proof of an indexed theorem, and of no other theorem;
[below](#installing-and-running-arta-check) is how to install and run it. The [status page](../STATUS.md) says what it
checks at each release.

## Build

You need Git, elan, Python 3.11 or later and a C compiler: on macOS the Xcode command-line tools, on Linux the usual
build tools. On macOS, check that `python3` on your PATH is not the Xcode tools' older one. The build is tested on
macOS on Apple silicon, not yet on Linux. From the root of a clone:

```sh
cd engine
lake exe cache get
engine/gate.py lake build --wfail ArtaEngine ArtaAdmission ArtaHelper
```

Name the three libraries: the default targets include code this snapshot leaves out. A successful build ends with
`Build completed successfully`. On a machine set up only as above, `engine/gate.py` runs one build at a time, with one
Lean worker. On a machine with a Lean build gate of its own, it hands the build to that gate instead, and the gate's
rules apply.

The trusted runtime keeps a store of the modules it has compiled, in `~/.cache`. It reuses a module's compiled outputs
when all of these are unchanged:

- the module's source and compiled imports;
- the compiler commands and environment;
- the Lean revision and toolchain path;
- the operating system's name and architecture.

Other inputs, such as an operating-system update, don't invalidate the store. After each successful build it prunes the store to about 3 GiB, though entries the build used,
and staging less than a day old, can take it past that. To compile each trusted module from source, as a release is
checked, set `ARTA_RUNTIME_OBJECTS=off`; Lake's own build outputs and Mathlib's cache stay in use.

## Installing and running `arta check`

`arta check` takes a statement page and an exported proof, and replays the proof against the registered statement. It
runs from three things under this directory's `.cache/`: the kernel that replays proofs, the trusted runtime, and the
book of registered statements. Installing them doesn't need the build above: the kernel and the runtime are separate
Lake packages with no dependencies, so `arta check` needs neither Mathlib nor the three libraries. Besides the
prerequisites listed for the build, installing them needs:

- Lean 4.35.0 and Rust nightly-2026-09-17, which build the kernel's cross-checkers, con-ron and con-leche, from their
  pinned sources. The build checks each toolchain's revision.
- con-agua, the kernel's main checker, built from upstream revision `fa516c1d`. The kernel's build accepts only an
  executable whose SHA-256 `engine/kernel/check_link.py` lists, and
  [the kernel's README](engine/kernel/README.md#the-three-checkers) shows how to rebuild each one byte for byte: for
  macOS with LLVM 22.1.8 and Command Line Tools for Xcode 16.2, and for Linux with Docker. On macOS it is an x86-64
  program, so Apple silicon needs Rosetta (`softwareupdate --install-rosetta`).
- On Linux, bubblewrap: the kernel runs each checker inside it, and gives no verdict without it.
- curl, and about 1.3 GiB of disk for the book and its download.

From this directory, set three variables:

- `CON_AGUA_BUILD`: the directory that holds the built con-agua `checker`;
- `LEAN_435_ROOT`: the Lean 4.35.0 installation, with elan `~/.elan/toolchains/leanprover--lean4---v4.35.0`;
- `RUST_NIGHTLY_ROOT`: the Rust nightly installation, with rustup `~/.rustup/toolchains/nightly-2026-09-17-` followed
  by the host's platform.

Then run:

```sh
mkdir -p .cache/arta-kernel/bin
install -m 755 "$CON_AGUA_BUILD/checker" .cache/arta-kernel/bin/con-agua
engine/gate.py lake -d engine/kernel env python3 engine/kernel/build_checkers.py \
  --lean-root "$LEAN_435_ROOT" --rust-root "$RUST_NIGHTLY_ROOT"
engine/gate.py lake -d engine/kernel env bash engine/kernel/build.sh
engine/gate.py lake -d engine/runtime build --wfail ArtaEngine
```

The first four commands install the kernel under `.cache/arta-kernel/` ([its README](engine/kernel/README.md)). Instead
of building the checkers, you can install the executables the release attaches (on Linux and Intel macOS, con-agua
alone), checked against its `SHA256SUMS`, as the kernel's README shows: the kernel's build checks the digest of each of
the three. The last command builds the trusted runtime as `.cache/arta-runtime/arta`
([its README](engine/runtime/README.md)). Then unpack the book from the release's asset and check a proof, as the
runtime's README shows in [Installing the book](engine/runtime/README.md#installing-the-book) and
[Running it](engine/runtime/README.md#running-it). That README also says what a check's record and exit status mean,
exactly what the command checks, and its known limits.

## What is here

Paths are relative to this directory; it has an `engine/` directory of its own.

| Path | Contents |
| --- | --- |
| [`ArtaEngine/`](ArtaEngine/) | The engine's Lean source: the [sealed core](ArtaEngine/Core/README.md), the sentence rules, books and chapters, closers, and `arta check` (`Main.lean` and `Check/`) |
| `engine/reader/` | The fixed reader of Arta's syntax |
| [`engine/almanac/`](engine/almanac/README.md) | Tables that say which arguments of a name the book supplies and which are inferred |
| [`engine/runtime/`](engine/runtime/README.md) | The build of the trusted runtime and its module store, and what `arta check` checks |
| [`engine/kernel/`](engine/kernel/README.md) | `arta-kernel`, which checks an exported proof against the headings the reader supplies |
| [`engine/closer/`](engine/closer/) | The confined [worker](engine/closer/worker/README.md) that runs a closer's proof search |
| [`engine/modules/`](engine/modules/README.md) | The checker that checks a book chapter by chapter |
| `engine/definition/` | The printers that typeset *The Definition of Arta* from the engine's definitions |
| `ArtaHelper/` | The worker's handlers for the nine library closers, such as `ring` and `linarith` |
| `ArtaOffline/` | `ArtaAdmission`, which inspects a compiled module offline to produce the reader's tables |
| `publication/`, `scripts/public_status.py` | The regression results this release publishes, and the generator of the status page |

The READMEs inside the snapshot were written for the development repository. Their "repository root" is this
directory. The snapshot leaves out the files they name under `tests/` and some of those under `validation/`, though it
includes the checker build recipes.

## What the engine trusts

The trusted runtime is the engine's checking code: the Lean modules under `ArtaEngine/` and the reader under
`engine/reader/`. Its build refuses any module whose parsed source uses a word on a fixed list (among them `#eval`,
`initialize`, `macro`, `extern`, `unsafe`, `axiom` and `sorry`) or that imports outside a short list. It compiles the
modules that pass (a copy that changes after the check is compiled without being checked again) and links the ones
`arta check` imports into the command, `arta`; it audits the others module by module without linking them. From the
command's link map and libraries, the build checks that it links only those modules, Lean's own libraries and the
system's, and that it has the same startup symbols as a program that imports none of the engine's modules.

The sealed core admits only inputs whose digests the build pins. One is the host: the declarations of the Lean library
that books are read against. Lean's kernel, at the release `lean-toolchain` names, checks the type of each host
declaration as it enters, the value of each safe definition, and each inductive type. Theorem proofs and opaque values
are trusted on their pin and never enter, safe axioms enter as the host declares them, and a declaration marked unsafe
or partial is refused. Programs that only propose proofs, such as the closer worker, are untrusted: everything they
return is checked again.

`arta check` trusts its installation: the runtime, the kernel with its checkers, and the book. The digests it checks
them against (the runtime's `reader-build.json`, the kernel's `installed.json` and the book's `book.json`) guard
against accident, not tampering: whoever can write the installation can rewrite them too. It also
trusts the toolchains that built it, which it identifies by version without verifying them, and the exporter that
wrote the registered exports, which it relies on to include every dependency. It trusts neither the statement page nor
the export it is given. The reader parses the page itself, so nothing in the page runs; the kernel and its checkers
read the export as data; and the replay admits no axiom beyond the foundation's `propext`, `Classical.choice` and
`Quot.sound`, and refuses `sorryAx`.

The rules assume a set of laws about Lean, the Host laws. As published, these laws contradict one another; the repair is
planned for v0.4.3. No verdict of `arta check` rests on them, because its kernels check every accepted proof.
