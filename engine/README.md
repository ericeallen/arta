# The Arta engine

This directory holds the source of the engine that will implement Arta in full, as a snapshot taken at the published
commit. It is a Lean 4 project of its own, separate from the prototype in [`checker/`](../checker/README.md), and it
pins a newer Lean release. The [status page](../STATUS.md) says which promised features the engine checks today, as
its regression suite measured them at that commit. The [roadmap](../ROADMAP.md) says what comes next and when.

Checking a proof with the engine starts with v0.3.0, the engine preview, when this file will say how to install and
run `arta check`. Until a release says otherwise, the prototype in `checker/` is the checker to use.

## Build

Install Git, elan (the Lean toolchain manager) and Python 3.11 or later. On macOS, install the Xcode command-line
tools, and make sure that `python3` on your PATH is 3.11 or later, since the Xcode tools install an older one. On
Linux, install a C compiler and the usual build tools. The build is checked on macOS on Apple silicon; it is not yet
checked on Linux. From the root of the clone, run

```sh
cd engine
lake exe cache get
engine/gate.py lake build --wfail ArtaEngine ArtaAdmission ArtaHelper
```

Elan selects Lean from `lean-toolchain`. Lake fetches the nine packages at the revisions that `lake-manifest.json`
records, and the cache supplies Mathlib's compiled modules. On a machine set up only as above, `engine/gate.py` runs
the build under a lock that admits one build at a time, with one Lean worker. Before starting a new build, the launcher
waits for the lock and then stops any process group that an interrupted build recorded. On a machine that has a Lean
build gate of its own installed, `engine/gate.py` hands the build to that gate instead, and the gate's own rules apply.
Name the three libraries as above: the project's default targets include code that this snapshot does not contain. A
successful build ends with `Build completed successfully`.

The trusted runtime's build keeps a store of the modules it has compiled, and it reuses a module's compiled outputs
from the store when the module's source and compiled imports, the compiler commands and environment, the Lean revision
and toolchain path, and the operating system's name and architecture are all unchanged. Other inputs, such as an
operating-system update, don't invalidate the store. To have it compile each of its modules from source, as a release
is checked, turn the store off with `ARTA_RUNTIME_OBJECTS=off`. Lake's own build outputs and Mathlib's downloaded cache
are separate, and this setting leaves them in use:

```sh
ARTA_RUNTIME_OBJECTS=off engine/gate.py lake build --wfail ArtaEngine ArtaAdmission ArtaHelper
```

Outside the clone, besides Mathlib's cache, the build writes to the `.cache` directory of your home directory: the lock
above; a directory in which `engine/gate.py` records the running build and keeps a small helper that it compiles with
`cc`; and the trusted runtime's store, which is pruned after each successful build to about 3 GiB of
stored entries; entries the build used, along with staging less than a day old, can take it past that.

## What is here

Each file keeps its place in the engine's development tree, which has a directory named `engine/` of its own. The paths
below are relative to this directory, so `engine/reader/` is `engine/engine/reader/` in the clone. The table lists the
main parts.

| Path | What it holds |
| --- | --- |
| [`ArtaEngine/`](ArtaEngine/) | The engine's Lean source: the [sealed core](ArtaEngine/Core/README.md), the rules of Arta's sentences, the reading of books and their chapters, and the dispatch and verification of closers |
| `engine/reader/` | The fixed reader of Arta's syntax |
| [`engine/runtime/`](engine/runtime/README.md) | The trusted runtime's build and its store of compiled modules |
| [`engine/kernel/`](engine/kernel/README.md) | `arta-kernel`, which checks an exported proof against the headings that the reader supplies |
| [`engine/closer/`](engine/closer/) | The confined [worker](engine/closer/worker/README.md) that runs a closer's proof search |
| [`engine/modules/`](engine/modules/README.md) | The modular checker, which checks a book chapter by chapter |
| [`engine/almanac/`](engine/almanac/README.md) | The tables that tell the reader which arguments of a name the book supplies and which it infers |
| `engine/definition/` | Printers that typeset parts of *The Definition of Arta* from the engine's own definitions |
| `engine/gate.py` | The launcher for Lean builds that [Build](#build) describes |
| `ArtaHelper/` | The worker's handlers for the nine library closers, such as `ring` and `linarith` |
| `ArtaOffline/` | The `ArtaAdmission` library, which inspects a compiled host module offline to produce the reader's tables |
| `lean-toolchain`, `lake-manifest.json`, `lakefile.lean` | The Lean release, the pinned packages and the build configuration |
| `semantics/lakefile.lean` | The declaration of a package that the build configuration requires. Its sources are not part of this snapshot. |
| `publication/`, `scripts/public_status.py` | The regression results that this release publishes, and the program that generates the status page from them |

The READMEs inside this snapshot were written for the engine's development repository. Where they say "the repository
root", they mean this directory, and their commands and links that name `validation/`, `tests/` or `REPORT-step0.md`
refer to files that this snapshot does not include. In v0.2.0 the only supported build is the one above. Building
`arta-kernel` and the other programs that `arta check` needs is documented from v0.3.0, the release that brings the
command.

## What the engine trusts

The engine's checking code is its trusted runtime: the Lean modules under `ArtaEngine/` and the fixed reader under
`engine/reader/`. Its Lake package has no package dependencies. Mathlib and the other pinned packages are used outside
it. Its build, `engine/runtime/build.py`, checks each module's parsed source for words on a fixed list, among them
`#eval`, `initialize`, `macro`, `extern`, `unsafe`, `axiom` and `sorry`. This check skips literal text, comments and
docstrings and examines expressions inside interpolated strings. If it finds a listed word, the build refuses the module.
It also restricts each module's imports to a short list. It then compiles the copies that passed (a copy that changes
after the check is compiled without being checked again) and links them into `runtime-probe`, a program that imports
every module and does nothing else, which the build leaves in `.cache/arta-runtime/`. From the probe's link map and
dynamic libraries, it checks that the probe links only those modules, Lean's own libraries and the system's. The build
also compiles a program that imports none of the engine's modules. The probe and that program must have the same set
of selected startup symbol names.

The sealed core installs only inputs whose digests the build pins. One of them is the host: the declarations of the
Lean library that books are read against, exported from the pinned toolchain and packages. Lean's kernel, at the
release that `lean-toolchain` names, checks the type of each host declaration as it enters, the value of each safe
definition, and each inductive type with its constructors and recursors. The rest of the host is trusted on its pin:
theorem proofs and opaque values never enter, and safe axioms enter as the host declares them. A declaration marked
unsafe or partial is refused. Programs that only propose proofs, such as the closer worker, are untrusted: everything
they return is checked again outside them.

The engine's rules assume a set of laws about Lean, the Host laws, whose consistency is unproven. A permanent control
closes each known route to False.

When `arta check` arrives, this section will say exactly what its verdicts rest on.
