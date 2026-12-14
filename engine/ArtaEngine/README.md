# Reading the Arta engine

The engine checks a mathematical proof written as textbook sentences. It is built like a compiler whose target is
Lean. A *reader* parses and elaborates formulas into typed terms. *Sentence rules* check each sentence and assemble
the proof into one Lean term. Independent *kernels* check that term. Two things make it more than a compiler. The
engine never runs a book's code, so notation arrives as data. And every proof search it delegates comes back as a
witness it checks again.

![The engine's pipeline. Statement and proof text enters the reader, whose typed core terms go to the sentence rules, whose one closed Lean term goes to the kernel check, which gives the verdict. Book notation enters the reader as data. The sentence rules send closer requests to an untrusted, sandboxed worker and recheck its witnesses. The reader and rules sit on the sealed core, inside the trusted runtime. The kernel check is a separate program, built apart from the trusted runtime, that has two independent kernels check the same bytes.](reading-guide.svg)

This guide gives each component in a paragraph, says which few files carry its idea, and suggests routes through
them. Nearly every file opens with an overview that says what it does and the decisions it makes, so read those first;
the guide is for choosing what to open. A reader who does not know Lean can start with the short list of Lean
notation at the top of [Core/Term.lean](Core/Term.lean); each later file explains any new notation it uses.

## The components

### The sealed core: what a term is, and what a check may return

[`Core/`](Core/README.md) defines the data every other part works on, and guards it. The central type is a term
whose type says what it may refer to. `Tm I u s` names the interface `I` of global declarations, the number of
universe parameters `u`, and the scope `s` of binders around it. An out-of-scope variable or a reference to an
unknown constant therefore cannot be written. The core's computations run in `Work`, whose fuel every term
operation spends on each node it builds or takes apart, and they return one of three outcomes: *ok*, *refused* (the
input is wrong) or *unavailable* (the engine ran out or failed). That keeps a resource limit from ever looking like a false proof. The core is also the only code that may
talk to Lean's kernel.

**Read:** [Term.lean](Core/Term.lean), then [Types.lean](Core/Types.lean). Next [Arena.lean](Core/Arena.lean) and
[Codec.lean](Core/Codec.lean), which turn Lean's export format into terms, and [Adapter.lean](Core/Adapter.lean),
the one door into the kernel. **Skip at first:** Digest, KernelQuery, Extension and Take, and
[Credit.lean](Core/Credit.lean), which makes sense only after the closers.

### The reader: from text to typed terms

The reader ([`../engine/reader/ArtaReader/`](../engine/reader/ArtaReader/)) is the front end, and the largest part.
Parsing is the small half: [Tokens.lean](../engine/reader/ArtaReader/Tokens.lean) lexes, recording the spacing around each
token, because textbook notation uses it. [Parser.lean](../engine/reader/ArtaReader/Parser.lean) then does precedence
climbing that tries every reading and refuses the formula if more than one survives. The larger half is elaboration,
in [Elaborate.lean](../engine/reader/ArtaReader/Elaborate.lean). It resolves names, inserts implicit arguments,
decides what `+` and `0` mean in context, and adds the coercions a textbook leaves unwritten. Three pieces support
it:

- **Typing.** [Term.lean](../engine/reader/ArtaReader/Term.lean) is the reader's own typing contexts and name
  resolution. Don't confuse it with `Core/Term.lean`.
- **Fixed algebra.** [World.lean](../engine/reader/ArtaReader/World.lean) holds the built-in algebra: scalars,
  vector spaces, norms. Some of its names come from Axler's book, not from a book's data.
- **Book notation.** A book's notation arrives as rows of data ([BookInput.lean](../engine/reader/ArtaReader/BookInput.lean)),
  which [Notation.lean](../engine/reader/ArtaReader/Notation.lean) turns into tables the parser consults.

**Read:** Tokens, Parser, Elaborate, in that order. Then World, to see how an operator finds its meaning.
**Skip at first:**
- *Instance resolution:* [Resolve.lean](../engine/reader/ArtaReader/Resolve.lean) and the files it ties together
  (Key, MatchRow, Canonical, RowAdmission). It picks one canonical instance where Lean would run a search.
- *Indexed notation:* the `Range*` and `Patterns` files, for `x₁, …, xₙ` and indexed sums.

### The sentence rules: the core calculus as code

[`Rules/`](Rules/) checks proof sentences. [Clauses.lean](Rules/Clauses.lean) lists Arta's 21 rules as data: each
rule is the ordered list of its premises, the same rules the metatheory states in `metatheory/Arta/Rules.lean`.
[Derivation.lean](Rules/Derivation.lean) interprets those lists. Its result, a `Derivation`, has private
constructors, so the only way to hold one is to have checked it. Each rule ends by assembling its part of the
proof term.

**Read:** Clauses, then Derivation from `evalRule`. Read them beside the metatheory's rule table. Then choose a
sentence form and follow it: [Claims.lean](Rules/Claims.lean) for `Note` and `Suffices`,
[Cases.lean](Rules/Cases.lean) for case splits, [Frames.lean](Rules/Frames.lean) for how `Let` and `Choose` bind
names. [Reason.lean](Rules/Reason.lean) checks the facts a sentence cites, and [Closer.lean](Rules/Closer.lean)
hands a step to a closer.

### The closers: delegating proof search and checking what comes back

A sentence can be justified by a tactic such as `ring` or `linarith`. Those tactics live in Mathlib, which the
trusted engine never loads, so a closer call crosses a process boundary:
- **Out:** the trusted side computes the smallest view of the goal and the facts the call may use, and sends it as
  a bounded message.
- **In the worker:** a sandboxed worker runs the tactic and replies with a candidate proof.
- **Back:** the trusted side decodes the candidate under a budget and has the kernel check it. It then confirms
  that the proof really used every fact the author cited.

**Read:** [Closer/Dispatch.lean](Closer/Dispatch.lean), under a hundred lines, tells the whole story. Then
[Restriction.lean](Closer/Restriction.lean), for what a closer may see, and [Verify.lean](Closer/Verify.lean), for
what is checked on return. Finish with [Core/Credit.lean](Core/Credit.lean), for the citation check. The untrusted
side is [`../ArtaHelper/Search.lean`](../ArtaHelper/Search.lean) (the tactic handlers) and
[`../engine/closer/sandbox/`](../engine/closer/sandbox/) (the Linux sandbox and its seven-call system filter).
**Skip at first:** the `Helper*` files and [`HelperProjection/`](HelperProjection/), which show book definitions to
the worker without their bodies. The `Wire` and `Frame` files are the message format.

### Books and chapters: what a statement page is checked against

[`Modules/`](Modules/) reads a chapter's headings, in order, into a validated chapter shape. It then encodes each
heading canonically, independent of layout and proofs, and that encoding is what registering a theorem pins.

**Read:** [SourceScan.lean](Modules/SourceScan.lean), then [SourceShape.lean](Modules/SourceShape.lean) (each
heading is read from its own position), then [ChapterShape.lean](Modules/ChapterShape.lean), whose hidden constructor
is where every chapter invariant is checked once. Last is [Interface.lean](Modules/Interface.lean).
**Skip at first:** the multi-chapter files (Manifest, DependencyOrder, Replacement and Requirements) and
[`../engine/modules/`](../engine/modules/README.md), the chapter-by-chapter checker. The `arta check` command uses
neither.

### The kernel check: the final judge

[Kernel/Comparator.lean](Kernel/Comparator.lean) works in two phases:
- **First** it validates the engine's own reference: the statement, the pinned Lean foundation, and the holes the
  proof must fill.
- **Then** it checks the submitted proof export against that reference: each declaration is allowed, no forbidden
  axiom appears, and the assembled theorem really uses every sentence.

The kernel driver, [`../engine/kernel/`](../engine/kernel/README.md), then has two independent kernels check the same
bytes. Read the Comparator's overview, then `prepare` and `run`.

### The trusted runtime: why the trust claims hold

[`../engine/runtime/`](../engine/runtime/README.md) builds the core, rules and reader, and on every build it checks
the source. [SourceAudit.lean](../engine/runtime/SourceAudit.lean) refuses macros, `unsafe`, `extern`
and axioms. [ArtaSealRegistry.lean](../engine/runtime/ArtaSealRegistry.lean) controls who may open a sealed type.
[TraversalAudit.lean](../engine/runtime/TraversalAudit.lean) reads the compiled code of the core, rules and reader, and
[traversals.py](../engine/runtime/traversals.py) requires each walk over Lean's expressions it finds there to have a
reviewed bound, or an open finding that names the task that is to bound it. And
[`Core/Ownership.lean.in`](Core/Ownership.lean.in) controls which modules may use which parts of the core API. Read
[build.py](../engine/runtime/build.py) top-down when you want to know what "trusted" rests on.

### Everything else

- **Small shared modules:** InputLimits, InputName, GeneratedName and Structural, at the top of this directory, hold
  size limits and name generators that several components use.
- **The almanac and its admission:** [`../engine/almanac/`](../engine/almanac/README.md) and
  [`../ArtaOffline/`](../ArtaOffline/) record which arguments of each library name a book supplies and which the
  reader infers.
- **The Definition printers:** [`../engine/definition/`](../engine/definition/) print parts of *The Definition of
  Arta* from the code.
- **The build gate:** [`../engine/gate.py`](../engine/gate.py) runs each Lean build through the host's Lean gate,
  or, where none is installed, one at a time under a lock.

## Routes through the code

**A first pass, in an afternoon.** Read the overviews and skim the main definitions of these files, in order:
- the representation and the budget: Core/Term, Core/Types;
- the calculus: Rules/Clauses, Rules/Derivation (`evalRule`);
- the front end: reader Parser, Elaborate;
- delegation: Closer/Dispatch;
- the final judge: Kernel/Comparator.

That is each stage of the pipeline once.

**The trust route.** To judge whether a false proof could be accepted, read what each guarantee rests on:
- **Terms and budgets:** Core/Types and the three outcomes.
- **The kernel door:** Core/Adapter.
- **The build audits:** engine/runtime/build.py and SourceAudit.
- **Rechecking closer results:** Closer/Verify and Core/Credit.
- **The final judge:** Kernel/Comparator.

**The reader route.** Most of the code, and most of the open trust questions, are in the reader. Follow one formula
through it:
1. Tokens and Parser, to the parsed tree.
2. Elaborate, to a typed term.
3. World or Resolve, to see how an operator such as `•` found its meaning.

**The rules route.** Read the metatheory's rules (metatheory/Arta/Rules.lean) beside Rules/Clauses, one rule at a
time; the correspondence between the two is the point.

The `arta check` command ties these together. [Main.lean](Main.lean) is the executable, and its driver,
[Check/Driver.lean](Check/Driver.lean), is the natural last file of the first pass.
