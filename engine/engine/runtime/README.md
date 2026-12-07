# Trusted Arta runtime

Build from the repository root. The standalone Lake package has no package dependencies.

```sh
engine/gate.py lake -d engine/runtime build --wfail ArtaEngine
```

The public launcher looks for arta-lean-gate on PATH. To select a gate explicitly,
set `ARTA_LEAN_GATE` to its executable path. An unusable selection stops the build.
On a host without a gate, the launcher takes the existing exclusive build lock for the run.
It allows one Lean worker, waits up to four hours for a competing build and recovers the
process group of an interrupted run. The host needs Python and a C compiler.
The wrapper and its guardian hold the same lock until the command and its group finish.
If both supervisors are killed, the next launcher checks the recorded start time and
reaps surviving work before admission. This covers commands that stay in their process
group, including Lean and Lake. A program that starts a new session owns that session's
cleanup. The default and corpus suites use the same launcher.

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

The gate links all trusted objects and audits their link map, dynamic libraries and native
initializer symbols against an input-free program compiled in the same build. It writes
the initializer set and its SHA-256 under `.cache/arta-runtime/`. The current executable
initializes every included module. A public entry point in `ArtaEngine/Main.lean` will take its
place and produce `.cache/arta-runtime/arta` through the same link audit.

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
build directory, which the key leaves out. Every read of an entry checks each of its files
against its manifest; the store keeps the compilers' messages and prints them again. It holds at
most 3 GiB, removing the least recently used entries, never one a running build has used or is
reading, and it deletes nothing but the directories it made in its own `.incoming`, following no
link. `ARTA_RUNTIME_OBJECTS` names another directory for it, or `off` for none; the object controls
use an empty one.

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
