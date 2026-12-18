# The sealed core

Part 1 of the [Arta engine reading guide](../README.md). The core defines the engine's sealed
representations of terms, verdicts, sources, export arenas, kernel queries and citation credit,
together with the build-time ownership audit that keeps those representations sealed.

## Reading order inside `Core/`

Read [Term.lean](Term.lean) first (its overview also introduces the Lean notation used throughout
the engine), then work through the supporting modules in order:

1. [Term.lean](Term.lean): intrinsically scoped terms (`Tm`), layers, substitution, rebasing,
   equality, weak-head reduction, goals and contexts.
2. [Types.lean](Types.lean): three-way verdicts (`Result`), fuel-metered `Work`, typed positions
   (`At`), universe levels, frozen interfaces (`Frozen`) and `FormulaOrigin`.
3. [Digest.lean](Digest.lean): pure-Lean FIPS 180-4 SHA-256.
4. [Source.lean](Source.lean): author texts (`Source`), byte-exact records (`Artifact`), SHA-256
   pins (`Pin`), slices and bounded file loading.
5. [Arena.lean](Arena.lean): canonical NDJSON export parser and DAG arena with precomputed tree
   weights and depths.
6. [Codec.lean](Codec.lean): arena decoding, hash-consed encoding, hint-free interface hashing,
   arena-backed reductions and closer request framing.
7. [Compare.lean](Compare.lean): memoized DAG record comparison and reference collection.
8. [Interface.lean](Interface.lean): frozen `Header` construction, calling conventions, foundation
   admission and host exports.
9. [Extension.lean](Extension.lean): purpose-indexed naming sites and form-indexed extension
   capabilities.
10. [KernelQuery.lean](KernelQuery.lean): type inference, function types, sort extraction and
    conversion through per-task disposable kernel probes.
11. [Adapter.lean](Adapter.lean): the sole bridge to Lean's kernel environment, checking host
    installations, extensions, candidate witnesses and `ViewPrefix` repairs.
12. [Take.lean](Take.lean): existential introduction (`Take`) on Core's public API.
13. [Credit.lean](Credit.lean): normalization-by-evaluation citation credit checker.
14. [Ownership.lean.in](Ownership.lean.in): build-time audit enforcing the Core API, sealed types
    and permitted kernel call sites.

## Core invariants and measurements

`checkTake` resolves the optional name against the original written goal, exposes the existential,
and reads the stated witness at its domain. The continuation receives a `Goal` at the predicate
instantiated with that witness. Its source advances to the next ordinal in the written group,
or to the body at its original path. The assembled `Arta.Rule.take` keeps the exposed predicate, including its own lambda
domain. Opening a product or specializing a constructor transports the origins of its operands as well. See [Take.lean](Take.lean).

`Kernel.install` takes a `HostExport` and a `Foundation`. Each is read from an `Artifact` whose
digest equals a `Pin`. The kernel's startup compiles the build's pin record in, and so does the
offline admission library (`ArtaOffline/`), which only validation calls, for an installation's
foundation (`AdmittedAxioms.load`). An `Artifact` holds a file's bytes exactly, so a pin admits
one byte string: the same
export saved with a byte-order mark or with CR LF line endings is refused. The kernel checks every
statement, every definition and every inductive unit of the host as it enters. The rest of the
host is trusted on its pin, and that trust is a premise of everything this kernel accepts. Theorem
proofs and opaque values never enter the environment. Each safe axiom of the host enters as the
export states it, because `Kernel.install` records whether its record matches the foundation's
but installs it either way; an unsafe one is refused. `Foundation.admits` is the kernel's test of
admission: it decides which postulates an export's interface admits, and the kernel comparator
applies it to the records of a challenge and a solution. Each postulate's header in that interface
records the result, so a client holding the interface can read it. Offline admission compares axiom
records with its own test. No generated member can take a name the foundation declares, so the
declarations the toolchain kernel finds by name are always the host's.
[Pin controls](controls/Pins.lean.in)

A chapter installs its initial interface once. `Kernel.extend` checks each new declaration
against the preceding prefix. It returns the extended kernel and an inclusion that carries terms
and telescopes into that prefix. A later slot can unfold an earlier index definition.
See [Adapter.lean](Adapter.lean) and the range control (`validation/arta-engine/range-lists/IncrementalDeclarations.lean`).

The projection's equation site identifies a book definition and its equation ordinal.
`Kernel.extend` obtains the definition's value from the checked environment, constructs
the whole-value equation and its reflexivity proof, and checks the theorem before extending
the interface. The initial shaping pass rejects real equation names. The worker's bodyless
equation symbol has its own name. See [the reference comparisons](../../validation/arta-engine/helper/EquationControls.lean).

A closer-result site takes its name from the reader's `RecordSite`. For a direct proof,
`ExtensionBatch.checkedParent` carries the checked witness in the slot's universe frame.
For a contradiction, `ExtensionBatch.checkedContradiction` supplies the retained context,
goal and closed refutation. `Kernel.extend` checks the `_false` theorem before building its
parent by elimination. If the chapter names its universes differently from the worker,
the adapter compiles the original shared rows in the chapter's frame. [Closer-result controls](controls/CloserResults.lean.in)

A written heading takes its name from the lexicon-checked identifier in the chapter namespace.
The declaration proposal records the original source slice and its position in the book. The
adapter checks that a theorem header states a proposition. For a definition it checks the type
and value and makes the value available to later headings. Written definitions use Lean's
`.abbrev` unfolding hint. The native compiler gives ordinary definitions a `.regular` hint,
which can affect the order and cost of unfolding. The reader reports a duplicate as
`heading already declared: <name> at bytes [<start>,<stop>)`. A kernel rejection gives the
engine fault `kernel rejected written heading <name> at bytes [<start>,<stop>)`.
Only the range reader can name a generated range site. The chapter shaper holds the
written-heading operation, and the closer builds auxiliary sites at verification.
Heading controls (`validation/arta-engine/modules/InstalledHeadings.lean`)

The closer decodes its reply in a restricted signature. `Frozen.withSlotAux` gives the reply's
auxiliary ordinals their wire arities there. At verification each reached auxiliary becomes a
private theorem through `Kernel.extend`, binding the owner's universes before its own. The codec
retains nonterm declaration metadata as JSON and compares theorem bodies on the expression arena.

The arena reader accepts rows up to 65,536 bytes with at most 16 nested JSON containers. Decimal
numerals have at most 256 written digits and exponents have magnitude at most 256. Export and
heading names have a total size limit of 2,048. Each component contributes one plus its UTF-8
byte length for a string or its decimal digit count for a number. Before expanding
a term, the decoder checks its tree weight against the caller's limit and its combined term and
level depth against `Codec.depthLimit`. Crossing any of these limits exhausts the computation.
The definition records the deepest Ch6A value, the stack cost per level and the measured
headroom for beta reduction and rebasing. See [Codec.depthLimit](Codec.lean).

The trusted build checks every public declaration from a module under `ArtaEngine/Core` against
`declaredApi`, whatever its namespace. The list names each Core module and gives the owner and
permitted clients of each export, including Lean's generated declarations. The build also reserves
the `ArtaEngine.Core` namespace for those exports. See [Ownership.lean.in](Ownership.lean.in).

The source and compiled audits share a registry of sealed types, their owning modules and their
permitted friends. Adding a type there also covers its compiler-generated constructors, eliminators,
matchers and private projections. A friend of one type can import its owner's private interface.
The compiled check still enforces the friends listed for each individual type. Adding a friend
changes the Core API and requires the same review. See [the registry](../../engine/runtime/ArtaSealRegistry.lean).

Rules compare terms with `Tm.sameKernel`. Hint-sensitive equality is restricted to the owner
and registered friends of `Tm`. The public term hash strips wire hints.
The codec's private term and record writers preserve the hints for the helper. `Wire.request`
calls `Codec.encodeRequest`, which seals the complete frame in `Codec.Encoded`.
The helper pipe reads that frame when writing it to the launcher's stdin.

`ViewPrefix.start` takes the checked host. `add` hands one worker record to `Kernel.extend`,
the one way a declaration enters an installed kernel. Each of its names is reserved there, so a
view cannot shadow a name of its prefix or take one that the toolchain kernel finds by name. Its
book headers come from the same cells used for kernel insertion. `addFamily` lets a builder
refer to the fresh names of a recursive family. Its constructors, recursors and computation
rules must match what the kernel generates before the new prefix becomes available.

`ViewPrefix.installChapter` forms and installs the ordered entries on one shaping
allowance. The sealed prefix retains each entry's dependencies and the numbered rows
that the adapter checked. A slot selects its dependency closure in installation order.
The pipe writes the cached bytes of each selected block. Within a slot, independently numbered
operands can also share the bytes of identical rows from their closed telescopes.
The request frame's limit (`Frame.requestLimit`) counts every transmitted occurrence.

`ViewPrefix.form` accepts a closed term of that prefix and pairs of book symbols and their
whole-value equations in reverse declaration order. If the term checks, it returns the original
term. A typing mismatch can require an explicit `Eq.mp` or `Eq.mpr`, with `congrArg` for an
occurrence inside a type. The kernel checks the repaired result before Core reads it back.
The caller pays for expression and universe occurrences and for each query's local context.
`Kernel.query` checks a temporary declaration under the adapter's heartbeat and recursion
limits. The toolchain kernel counts its steps per thread, so each query runs as its own task and
the limits are that query's own. [Budget control](controls/KernelBudget.lean.in) A fresh local type lets the adapter read the inferred type or the weak-head function
type from the kernel's typed mismatch at that local. Checking a product obtains a sort, and
checking the identity function at the proposed domain and codomain tests their conversion.
Every limit gives an unavailable result. Both the real kernel and the view can check a
closed candidate. Only a submitted typing error yields a refusal.
See [Adapter.lean](Adapter.lean) and the [prefix controls](controls/ViewPrefix.lean.in).

When decoding a helper witness, the codec shares a binder-free cell within its current
telescope. Entering a binder starts a new cache. Every lookup costs a unit, including a
hit. Binder-containing cells keep their occurrence-derived identities. The arena still
bounds the expanded size and depth before decoding. The adapter can compile the scoped
term and its native expression in the same traversal, validate it at the closed claim
and discard the cache with that reply.

On engine revision `c859b3ca7`, 90 of 2,048 presentations needed a repair during preparation
of the 39 frozen sites. These were 89 equation headers and the second bracket operand at one
Bessel 6.26 site. All 39 target statements passed the first check. The 32-unit Ch6A helper
fixture needed two repairs in 46 presentations, for the equation headers of `RealOrComplex.rclike`
and `scalarVectorSpace`. Both counts take one observation at the first kernel check of each
ordinary `form` call, counting repeated headers in each request. The separate compaction pass
does not make that trial.

Installing Ch6A’s 32 book units and their view costs 246,157,366 work units after the
host is installed. Together, host and view require exactly 268,037,066 units. The worker sees 49 entries, including 17 checked defining equations.
The 39 frozen Ch6B sites share one installation of 79 book units, which produces
107 worker entries for 840,023,729 work units. Preparing a slot and judging its reply
costs 21,018–261,896 units against the quarter-slot ceiling of 262,144. The largest
emitted request is 629,484 bytes and the largest completed reply is 47,376 bytes.
The per-site measurements (`validation/arta-engine/closer-launcher/evidence/chapter-view-work.tsv`)
include both byte counts and both charges. The replay driver (`validation/arta-engine/closer-launcher/check-chapter-view.sh`)
also checks the combined host and view allowance on Ch6A.
The native kernel gave the same result for all 59,308 queries at half its heartbeat and
recursion limits. Kernel measurements (`validation/arta-engine/closer-launcher/kernel-margin/README.md`)

The runtime and the modular worker compile the registry with their respective pinned Lean versions.
The runtime supplies each file's Lake module name to [the source audit](../../engine/runtime/SourceAudit.lean).
The worker supplies file paths and the prefixes of proof modules it must never import.
The audit treats each worker file as an outside client and checks both import rules on the same
parsed header, before reading the file's commands.

| Class | What the pilot enforces | What the next consumer must supply |
| --- | --- | --- |
| 1. Provenance | A named Take resolves against the witness token of the current written ∃ or ∃! binder and checks its identity against the claim. The one-layer view hides wire hints. | The reader must connect each written key to its source node and tag existential groups. |
| 2. Printed text | `Source.receive` constructs each source, for a stream and for `Source.load`'s file. It drops a byte-order mark at byte 0 and the carriage return of each CR LF pair, refuses any other mark or carriage return at its byte, and hashes the bytes it keeps, so receiving them again changes nothing. It keeps where each dropped byte was: `Source.fileOffset` names a kept offset by its byte of the file as saved, and a span in a message is printed through it. A record enters by `Artifact.receive`, which keeps and hashes every byte, and only an `Artifact` is compared with a `Pin`. `Source.drive` runs the work on one allowance. The trusted build checks each operation's ownership. | The page and reader must receive their displayed bytes through `Source.receive`, delete their own handling of the mark and of line endings, and name their spans through `Source.fileOffset`. |
| 3. Bounded work | Term operations share one remaining balance. The decoder weighs each edge of a shared subtree before materialization. The theorem comparator memoizes pairs of arena cells. The trusted build checks access to private representations and eliminators. | The reader port must charge scanning, tokens, copying and intermediate reductions, including trusted signatures. The closer keeps its separate credit evaluator. |
| 4. One encoding | The codec checks backward references and preserves wire hints. A term's interface hash strips those hints, uses fresh numbering and includes the separately supplied calling convention. | The module shaper must use this term encoding when assembling full interface records. |
| 5. One view | A term carries its interface, universe arity and binder identities. A telescope checks formation at the preceding prefix and supplies each local's role. Closing a binder reuses its body. | The native declaration adapter inside Core is the sole production builder of `Formation`. The pilot supplies fixtures for its judgments and for permitted delta bodies. |
| 6. Shared modules | The pilot re-encodes every record in the frozen Ch6A export and compares the bytes. | Downstream digest owners must coordinate changes to their other inputs when they adopt the codec. |

Run `bash ArtaEngine/Core/controls/check.sh` at the repository root for the budget, provenance,
hash, Ch6A and trusted-build controls. The repository suite runs with `bash tests/run.sh`.
That suite is not part of the public repository, whose `engine/tests/` holds only `steps.sh`.

Take needs one-layer matching, reduction, substitution and application. Its proof reads in premise
order and uses the public term operations.
