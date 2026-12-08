# The Arta engine

The engine will implement the whole of Arta. This directory is a snapshot of its source at the published commit, a
Lean 4 project separate from the [prototype](../checker/README.md), on a newer Lean release. It checks no proofs yet:
`arta check` arrives in v0.3.0, and this page will then say how to install and run it. The
[status page](../STATUS.md) says what it checks at each release.

## Build

You need Git, elan and Python 3.11 or later (on macOS, check that `python3` on your PATH is not the Xcode tools' older
one), and a C compiler: on macOS the Xcode command-line tools, on Linux the usual build tools. The build is tested on
macOS on Apple silicon, not yet on Linux. From the
root of a clone:

```sh
cd engine
lake exe cache get
engine/gate.py lake build --wfail ArtaEngine ArtaAdmission ArtaHelper
```

Name the three libraries: the default targets include code this snapshot leaves out. A successful build ends with
`Build completed successfully`. On a machine set up only as above, `engine/gate.py` runs one build at a time, with one
Lean worker. On a machine with a Lean build gate of its own, it hands the build to that gate instead, and the gate's
rules apply.

The trusted runtime keeps a store of the modules it has compiled, in `~/.cache`, and reuses a module's compiled outputs
when its source and compiled imports, the compiler commands and environment, the Lean revision and toolchain path, and
the operating system's name and architecture are all unchanged. Other inputs, such as an operating-system update, don't
invalidate the store. After each successful build it prunes the store to about 3 GiB, though entries the build used,
and staging less than a day old, can take it past that. To compile each trusted module from source, as a release is
checked, set `ARTA_RUNTIME_OBJECTS=off`; Lake's own build outputs and Mathlib's cache stay in use.

## What is here

To read the source, start with the [reading guide](ArtaEngine/README.md): what each part does, and the order to read it in.

Paths are relative to this directory; it has an `engine/` directory of its own.

| Path | Contents |
| --- | --- |
| [`ArtaEngine/`](ArtaEngine/) | The engine's Lean source: the [sealed core](ArtaEngine/Core/README.md), the sentence rules, books and chapters, and closers |
| `engine/reader/` | The fixed reader of Arta's syntax |
| [`engine/almanac/`](engine/almanac/README.md) | Tables that say which arguments of a name the book supplies and which are inferred |
| [`engine/runtime/`](engine/runtime/README.md) | The build of the trusted runtime and its module store |
| [`engine/kernel/`](engine/kernel/README.md) | `arta-kernel`, which checks an exported proof against the headings the reader supplies |
| [`engine/closer/`](engine/closer/) | The confined [worker](engine/closer/worker/README.md) that runs a closer's proof search |
| [`engine/modules/`](engine/modules/README.md) | The checker that checks a book chapter by chapter |
| `engine/definition/` | The printers that typeset *The Definition of Arta* from the engine's definitions |
| `ArtaHelper/` | The worker's handlers for the nine library closers, such as `ring` and `linarith` |
| `ArtaOffline/` | `ArtaAdmission`, which inspects a compiled module offline to produce the reader's tables |
| `publication/`, `scripts/public_status.py` | The regression results this release publishes, and the generator of the status page |

The READMEs inside the snapshot were written for the development repository. Their "repository root" is this
directory, and their references to `validation/`, `tests/` and `REPORT-step0.md` name files the snapshot leaves out.

## What the engine trusts

The trusted runtime is the engine's checking code: the Lean modules under `ArtaEngine/` and the reader under
`engine/reader/`. Its build refuses any module whose parsed source uses a word on a fixed list (among them `#eval`,
`initialize`, `macro`, `extern`, `unsafe`, `axiom` and `sorry`) or that imports outside a short list. It compiles the
modules that pass (a copy that changes after the check is compiled without being checked again) and links them into
`runtime-probe`, a program that imports every module and does nothing else. From the probe's link map and libraries,
the build checks that it links only those modules, Lean's own libraries and the system's, and that it has the same
startup symbols as a program that imports none of the engine's modules.

The sealed core admits only inputs whose digests the build pins. One is the host: the declarations of the Lean library
that books are read against. Lean's kernel, at the release `lean-toolchain` names, checks the type of each host
declaration as it enters, the value of each safe definition, and each inductive type. Theorem proofs and opaque values
are trusted on their pin and never enter, safe axioms enter as the host declares them, and a declaration marked unsafe
or partial is refused. Programs that only propose proofs, such as the closer worker, are untrusted: everything they
return is checked again.

The rules assume a set of laws about Lean, the Host laws, whose consistency is unproven. A permanent control closes
each known route to False.
