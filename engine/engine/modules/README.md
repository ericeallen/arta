# Modular checker

The Arta installation runs its modular jobs in a native worker compiled with con-leche
`62ca1fd2` and Lean 4.35.0. Stage the pinned Lean installation at
`.cache/arta-modules/toolchain` or set `ARTA_MODULAR_TOOLCHAIN` to its root.
From the repository root, run

```sh
engine/gate.py lake -d engine/kernel env bash engine/modules/build.sh --controls
```

In the public repository this command fails partway through the controls: it tries to
compile `validation/arta-engine/modules/AxiomControls.lean`, which the public repository
does not include, and stops before the remaining controls run. The build and the controls
that run before it pass.

The worker consumes one positional JSON request on standard input. A development
lists chapters in dependency order, starting with the foundation. Each chapter
supplies its direct import indices, ordered pairs of earlier owner and exported
record position, its own UTF-8 wire stream, and its exported structured names.
Every name is read by the book manifest's decoder
(`ArtaEngine/Modules/StructuredName.lean`), which refuses an empty name and an empty
component as malformed input.
Only an earlier owner's actual presentation can supply an imported record.
A provider request supplies the challenge and solution streams, each one's
independent wire count, and the designated theorem names. A replacement request checks
the original development, checks the changed owner's jobs, and re-establishes the import
and read premises for all chapters. It reuses a dependent's own jobs only when its original
input bytes, decoded declarations and checked context are identical. Its response lists
the positions at which it ran fresh own-record jobs.

Completion of a development establishes con-leche's `LocalOk` at every position.
The correspondence proof is in `ArtaEngineSoundness/Modular.lean`.
`ArtaEngineSoundness/Models.lean` applies the pinned modular model theorem to
those premises. In any set theory admitted by the checker, every checked
chapter has a model that agrees with its owners on imports. A completed
provider's two verified folds also give a model for its challenge. These
results concern the records in the jobs. The book judgment additionally
requires source shaping, binding the graph to that source and checking the link.

Chapter interface version 3 records the names and visibility of source
parameters. Repeated uses of the same unresolved citation contribute one entry.
Regenerate version-2 import pins from the registered chapter sources.

The build pins the axioms of all four correspondence theorems. It checks the
worker's parsed sources for forbidden tokens and imports, and checks the linked
executable for proof-library symbols. The pinned checker's
`ConLeche.Driver.Reach` imports `ConLeche.Verify.Cached.DeclNames`. The link
check allows the eleven verification modules that this import brings with it.

A negative agreement probe checks its formation prefix first. The worker then
checks the single inventoried theorem and confirms a type mismatch at that
theorem. The replay worker checks the corresponding extension with con-agua.
Neither a failure elsewhere nor a successful reflexivity proof establishes the
requested mismatch.
