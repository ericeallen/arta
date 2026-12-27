<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: Apache-2.0
-->

# Conformance: the reading record

Arta has three readers of written proofs: Arta Lean's indexed-manuscript check (M), its author-file check (F), and the Arta engine. A conformance case is a text with the reading the Definition gives it. Each reader's adapter reports how that reader read the text as a **reading record**, and the comparator decides whether the readings agree, field by field. A verdict, a printed page or a count is never evidence of a reading.

This directory owns the record language, `arta-reading/1`, the comparator and the cases. [`conformance/record.py`](conformance/record.py) is the single authority for the language: its data definitions and their codecs parse and render every record, and its docstrings say what each field means. This page summarizes it for adapter authors.

## What a record states

A record states one side's check of one theorem of one case:

- **who and how:** `side` (`artaLean` or `engine`), `invocation` (`indexed`, `book`, `draft`, `proofText` or `export`, with F's effective `junk` and `proseStrict`, which every other invocation leaves `null`), `pin` (SHA-256 of the side's pin file), `case`, `theorem`, and the `inputs`. Each input has a `role` (`manuscript`, `source`, `page`, `registration`, `proof`, `export`), its `path`, the adapter's own `sha256` of the bytes it staged, and `observed`, the digest the reader itself reports having read, or `null` when it reports none. An adapter never fills in a digest no process observed;
- **what happened:** located `diagnostics` (`stage`, which is `null` where the reader names none, as Arta Lean's reasons do; `code`; `span`; `spanSource`). A located diagnostic gives `spanSource` as `native` or `observer`. An unlocated one gives `null` for both the span and its source. The outcome and stages are derived from `native` by `read_arta_lean_native` and `read_engine_native` in [`conformance/record.py`](conformance/record.py), and exposed as `record.outcome` and `record.stages`. Each stage is `completed`, `stopped`, `unchecked` (deliberately not checked, as a draft's scope) or `unreached`;
- **how it read:** the `statement` and the `proof`;
- **the side's own fields:** `native`, never `null`: the side's own record exactly as its executable printed it (`record`), with its exit status (`exitCode`), for the same staged bytes. The record is recognized whole, and anything it does not say is an adapter error that keeps the record from parsing.
  - **Arta Lean** (`check --json`, schema version 1) keeps its `scope`, `qualifications`, `optOuts` and `standings` there. Its `status` gives the outcome, and its exit status must be that outcome's (0 to 3). Its `stages` object gives the stages, in the order Arta Lean runs them, which is known here because its JSON sorts the keys: M runs `selection`, `parse`, `heading`, `interface` (named only when it fails or the check could not start), `produce`, `kernel`, `independent core check` and `surface check`; F runs `frontend`, `validation` and `scope`. `passed` is `completed` and `failed` is `stopped`. After F's frontend, validation and scope each report their own result, so both may stop, and either may stop while the other completes.
  - **The engine** (v0.3.0 final record): an accepted verdict exits 0, names no stage, and must show the kernel's replay accepted and both pages published; its stages are `kernel` and `statement page`, completed. A refusal exits 1 and a no-verdict exits 2, each stopped in the one stage it names. A refusal is `defective`. A no-verdict is `inconclusive` unless `ENGINE_CAUSES` in `record.py` names its cause: a known unsupported cause, such as the unavailable standing noun at statement shaping, is `unsupported`. A known cause fixes the diagnostic code the record must carry at that stage, since the engine states its cause only as text; an unlisted stop carries the fallback stage code (`engine-<stage>` with spaces replaced by hyphens), also owned by `read_engine_native` in `record.py`. A new known cause is one entry in `ENGINE_CAUSES`.
- **engine observation evidence:** `native.engine` comes from the untouched executable. The required `observerEvidence` field contains the instrumented executable's final `record`, process `exitCode`, and `inputDigests`. This object maps the staged operand roles to their SHA-256 digests. It contains `page` and either `export` or `proof`, according to the invocation, even if the reader stopped before reading those bytes. Both runs must agree on verdict, stage, derived outcome and cause code, target, installation (after `arguments`, modulo `reader` and `readerObservedSha256`), and which operands they read. Every digest they report must match the staged digest for its role. Each shared input's `observed` is the untouched run's digest or `null` if that run reported none. Arta Lean records give `observerEvidence: null`.

### The proof: one node per core sentence

The proof is the derivation of the Definition's Chapter 5, in continuation order. Each node is **one core sentence**, labeled with the authored sentence it comes from (`span`) and the Chapter 6 row that produced it (`form`: `{"section": "6.7", "row": 1}`, `{"core": "have^arg"}`, or `{"extension": NAME}` for an author-file form outside the Definition). One authored sentence may give several nodes: 6.7's operation gives a hidden Have for the derived fact and a Have for the claim. A chain's composing Show carries the chain's span.

| Field | Meaning |
|---|---|
| `headSpan` | the required half-open UTF-8 byte range owned by this slot of the authored sentence, excluding its child bodies |
| `expansionIndex` | the required nonnegative integer giving the node's original zero-based position in its row's expansion within this body. The adapter preserves it when siblings are absent. In the 6.7 operation, the hidden Have is 0 and the claim's Have is 1, even if either is the only one present |
| `rule` | the core rule: `have^arg`, `have^restate`, `have^remark`, `show`, `suffices`, `let`, `suppose`, `choose`, `take`, `letDef`, `split`, `cases`; `null` only for an extension form |
| `goalIn` | the goal the node starts from. The resulting goal is not a field: it is the next node's `goalIn`, or closed after the last node of a body |
| `readings` | each written input the node reads, with its span, mode (`stated` or `raw`), expected type, the reader's answer and its `scope` (Figure 5.1, Rd-written) |
| `introduces` | binders, in order: `id`, `name` (`null` when hidden), `kind` (`variable`, `fact`, `definition`), `type`, `value` (definitions only), `equationFor`, `visibility` (`explicit`, `implicit`, `instance`), `reachableByName` |
| `witness` | Take's term, and `null` for every other rule |
| `references` | each written reference (`this`, a label, `‹φ›`, a number, the induction hypothesis, the equation above) with its span and its resolved target |
| `obligation` | Have, Show, Suffices and Choose carry one (Cases may): the justification's span, the `formula` it proves, the `reason` (`hence`, cited `facts`, cited local `definitions` by binder ID, cited global `results`), the `justification` (`term`, `application`, `tuple`, `{"closer": NAME}`, `{"supplied": TERM}`, `{"block": CHILD}`, `{"tactic": SPAN}`), the credits the form `required`, and what the assembled term `uses` |
| `children` | a block, Split's parts or Cases' arms, each with its own `introduces` and required `bodySpan` for the authored region assigned to that body |

### Authored coverage

Both spans come from the syntax tree before proof traversal. Arta Lean uses parser positions. The instrumented engine uses its parse-stage observation. The parser fixes the full regions and their boundaries even when a traversal omits an observation. Within an enclosed region, interstitial whitespace and comments belong to the preceding authored portion. Use the syntax tree to assign part and case labels and block delimiters to their child regions and the adjacent coverage slots within them. A generated slot with no authored bytes has a zero-width head at its source boundary.

| Rule or form | Authored portions |
|---|---|
| Let, Suppose, Take, LetDef | The head owns the sentence. |
| Have in any mode, Show, Suffices, Choose | The head owns the written claim, reasons and inline justification assigned to the slot. A block justification assigns its nested proof to the block child's `bodySpan`. |
| Split, Cases | The setup belongs to the head. Each part or arm has its own `bodySpan`, whose proof covers that part or arm. The core rule may list arms in constructor order. |
| An operation in 6.7 | The hidden Have at slot 0 owns the operation through its lead into the claim. The claim at slot 1 owns the rest, with any nested proof assigned to its child. Both slots keep the same originating `span`. |
| A symmetry ending in 6.3 | Suffices owns the written claim. Show owns its justification. |
| A chain in 6.4 | The enclosing Have or Show owns the written lead. Its block's `bodySpan` runs from the first link through the last, including their justifications. For *n* links, the block has Have-argument slots 0 through *n* − 1, one per link, and the composing Show at slot *n*. That Show has the chain's `span` and an empty head at `bodySpan.end`. |

The record parser checks that heads and child regions stay within their originating sentence and cover an enclosed region exactly once. It checks each child body independently and requires the composing Show even though it owns no bytes. The case's `proofRegion` supplies the independent outer bounds for comparison. The originating `span` can be shared by expansion siblings. Their authored contributions still cover disjoint bytes.

Expansion indices must increase strictly among siblings with the same originating span and form. Binders get identities chosen by the adapter, unique across the record. The comparator renames them by position. A block inherits the scope at its parent sentence's entry. A part or arm also adds its own private binders. The parent adds its own introductions to the continuation after its children.

Arm-local shadowing (Definition §6.1, Renaming) is represented lexically rather than by clearing `reachableByName` on an enclosing binder. Each binder is emitted once at its introduction site, and `reachableByName` records whether it is reachable by `name` in that introducing scope. When an arm reuses an outer name (such as `Case n + 1` under `Let n ∈ ℕ`, or `Case q, and call this h` under an outer fact `h`), the arm emits its own binder in `introduces` with a distinct `id` and the same `name`. Inside that arm's `body`, lexical lookup by name (`names_in_scope` in `record.py`) reaches only the innermost binder with that name; the parser refuses any local `label` reference targeting a shadowed, hidden, or unreachable binder, while `this`, `‹φ›` (`formula`), and already-elaborated terms may still target the outer binder by `id`. Outside that arm—in the enclosing scope and in sibling arms that do not reuse the name—name lookup reaches the outer binder as before.

Each written input starts from the scope at its point of reading. Its `scope` has a `witness` and a list of private `binders`, both required. At most one reading may name the Choose witness, which is the first variable introduced by that sentence. That reading is the property in stated mode at Prop. The domain and obligation use the preceding scope. Reading-local variables, such as pointwise indices, follow the witness in the reading's scope and are visible in its expected type and answer. Ordinary readings have `{"witness": null, "binders": []}`.

### Terms

Terms are the Definition's host terms (Appendix D, Term), so no reader's internal syntax enters the language:

```text
{"bound": 0}                      a variable bound inside the term (de Bruijn index)
{"local": "h3"}                   a binder of the record, by identity
{"const": "Eq", "levels": [L…]}   a constant at a universe instance
{"sort": L}
{"app": [HEAD, ARG…]}             spine form: HEAD is never an application
{"pi": [A, B]}  {"lam": [A, B]}  {"let": [A, V, B]}
{"nat": "0"}  {"str": "…"}        host literals, which D's Term lacks
```

An argument at an implicit position of its head's type is wrapped `{"imp": T}`, one at an instance-implicit position `{"inst": T}`; an explicit argument is bare. Levels are `"zero"`, `{"succ": L}`, `{"max": [L, L]}`, `{"imax": [L, L]}` and `{"param": N}`, the declaration's Nth universe parameter. An adapter writes a projection as its projection function applied, and erases metadata.

## Comparing readings

The Definition records each reader's answer for a written input and leaves the answer to the host (Chapter 4; Appendix C, contract H6). So two hosts may elaborate the same text to terms that differ only in what elaboration chooses, such as an instance path. The comparator compares terms in an **erased view**: instance arguments and universe levels are set aside, everything else is compared exactly. Every other field is compared exactly, after binder identities are renamed by position. The comparator reports every difference, in one pass.

An expected reading is written from the Definition, independently of any reader. Its terms are patterns whose leaves may name a written input (`the reading at span S`), which the comparator takes from the observed record's `readings`, so a case states what the rules decide and leaves the reader's answer for each written formula to be compared across readers.

## Cases and pins

[`cases/index.json`](cases/index.json) (`arta-cases/1`) lists the folders of the cases. Each folder has the `id` of its case. The runner refuses to start when a listed case is absent, when the folder holds a case that the list does not name, or when an allowance names a case that is not listed. So a run cannot pass with one case fewer. Add a new case to the list.

A case ([`conformance/cases.py`](conformance/cases.py), `arta-case/1`) names its Definition edition and clause, the book, theorem, imports and standing scope, the authored text with its SHA-256, and one **run** per side and invocation: the `invocation`, on the engine its `pageForm` (`bookEntryHeading`, `authoredPage` or `earlyProofRejection`; required there and absent on Arta Lean), and the expected `outcome`, `stages` (named as the side names them) and located `diagnostics`. Its `expected` reading is either written from the Definition, in the record's shape with term patterns, or, for a frozen corpus text no case reads independently, `{"frozenReference": PATH}`.

Every case names the edition the checker ships: `DEFINITION_COMMIT` in [`scripts/frozen_corpus.py`](../scripts/frozen_corpus.py), which the runner reads too, and the `languageEdition` of [`frozen-corpus-manifest.json`](../frozen-corpus-manifest.json). When either changes, change the cases with it; `tests/test_run.py` fails until they agree. A pin names the same edition, with the commit abbreviated as the cases abbreviate it.

### The one difference between the two texts

The engine requires a period at the end of each statement sentence, and Arta Lean refuses it: see the note `[^period]` in the Definition's [§2.3](../../docs/definition/2-concrete-syntax.md#23-where-a-sentence-begins-and-ends). No single text suits both, so a case that runs both sides has two. `text` names Arta Lean's manuscript, and `statement.arta.txt` beside `case.json` is the engine's page, with its periods. The two must differ only in those periods: the suite removes them from the page with the repository's own migrator (`scripts/migrate_repo_periods.py`) and refuses the case unless the result is exactly the manuscript's heading ([`conformance/periods.py`](conformance/periods.py)). A case for one side has one text.

Every span in a case is an offset into `text`. The runner moves the spans of an engine record from the page into `text` before it compares them.

The required Boolean `sharedContext` enables cross-reader comparison when the runs share the theorem and the statement, whose two texts differ only as above. A case does not record the interface of an indexed theorem: its hash covers every source of the checker, and `frozen-corpus-manifest.json` has it.

[`zero_smul-statement`](cases/zero_smul-statement/case.json) keeps the Theorem 1.30 manuscript verbatim. Arta Lean accepts it. The v0.3.0 engine stops at statement shaping, exit 2, because its shaper requires a conclusion headed by `Then`. The contract reports `unsupported-heading-conclusion` at authored bytes `[55,83)` from the observer. The untouched occurrence remains `null`. The engine's proof-reading release tracks support for leading word formulas such as `For all`, which D §7.2 allows. [`zero_smul-published-statement`](cases/zero_smul-published-statement/case.json) uses the engine's accepted `Then for all` heading in its pinned book-entry context. [`parallelogram-statement`](cases/parallelogram-statement/case.json) is the first paired case where both readers accept the statement, each in its own text.

A pin (`arta-pin/2`) fixes the source commit, Definition edition, record schema, Lean toolchain, the SHA-256 digest of the book data (`bookDataSha256`), each executable's role, absolute path, and SHA-256, and `adapterFiles` (absolute paths and SHA-256 digests of the adapter's non-executable sources and assets). The runner compares each of them. An Arta Lean pin gives the absolute `checkerDirectory` and pins `artaLean` at `.lake/build/bin/arta-lean` inside it, along with `adapter` (and `adapterFiles: []` or any helper files). Its digests are those of three files in that directory: `lake-manifest.json` (`lakeManifestSha256`), `frozen-corpus-manifest.json` (`bookDataSha256`) and `ArtaCore/Examples/release-theorems.tsv` (`signatureSha256`). An engine pin gives `null` for `checkerDirectory`, `lakeManifestSha256` and `signatureSha256`, since the engine reports nothing that they could be compared with. Its `bookDataSha256` is the engine's own `bookManifestSha256`, and the tag of its `leanToolchain` begins the `executionProfile` that the engine reports. It pins `engine`, `engineReader`, and `adapter`, and pins `engine_adapter.py`, `engine_observation.py`, and `engine-v030-book.json` in `adapterFiles`. Engine native records require an installation object after the arguments stage, including accepted records.

Invoke the adapter as `ADAPTER --case CASE.json --run INDEX --pin PIN.json --work DIR --out RECORD.json`. The adapter stages its inputs under `DIR` and reports each `inputs[*].path` relative to `DIR`. Exit 0 means the record was written. Any other exit or a record that fails to parse makes the run Inconclusive.

## Running the cases

Footnote verification parses Definition chapters with the pinned `markdown-it-py` and
`mdit-py-plugins` packages listed in [`requirements.txt`](requirements.txt). Run the runner and
checks through `uv run --no-project --with-requirements requirements.txt …` (add `--offline` when
the packages are already cached), or install [`requirements.txt`](requirements.txt) into a virtual
environment with `python3 -m pip install -r requirements.txt`.

From this directory, use:

```sh
uv run --no-project --with-requirements requirements.txt python3 -m conformance.run --pair PAIR.json --cases cases --release RELEASE
```

The pair file has schema `arta-pair/1` and includes `comparatorCommit` (the checked-out commit),
`pins` (pin files relative to the pair file), `allowances` (an array), and `renamedConstants`
(a map from frozen-reference names to observed names for erased comparisons across pins).
Use `[]` and `{}` for an empty array and map.

The runner checks the pinned executables, the authored and staged input digests, and the Arta Lean
checkout, including its compiled modules and shared libraries against Lake's traces. It independently
replays the untouched checker on the staged inputs. Each case emits one JSON result to stdout.
The run qualifies only when every selected case passes or matches a live allowance exactly.
Every allowance carries a Definition `footnote` naming the recorded nonconformance (for example
`7-books-and-modules.md[^clauses]`), resolved at pair load against the Definition chapter and
footnote definition for the pinned edition (using `docs/definition/` or `--definition DIR`), and
expires at a semantic release (`expires`), never a date.
Repeated differences each count toward the match. Every selected run must supply each reading
the case expects, including when the reader stops early.
`--mode` selects `M`, `F`, `proofText`, or `export`. `--keep` retains the staged files under
`checker/.cache/arta-conformance`.

On a shared qualification host, launch the runner and the compiled-file control through the host's
Lean scheduler.

## The worked example

[`fixtures/zero_smul/record.json`](fixtures/zero_smul/record.json) is M's reading of Theorem 1.30, `zero_smul`, as a record. [`fixtures/zero_smul/build.py`](fixtures/zero_smul/build.py) builds it from the complete closed terms in `examples/zero_smul/checker-record.txt`, so its terms are the ones Arta Lean's check produced. The builder transcribes the authored coverage from the manuscript bytes, argument positions from each head's declaration, and global entries of `uses` from the justification citations. `python3 -m fixtures.zero_smul.build --check` confirms the committed file is current.

[`binder-info.json`](fixtures/zero_smul/binder-info.json) records the argument positions captured from Lean's `getConstInfo` and `forallTelescope` after importing `ArtaCore.Examples.ExtensionRun`. The capture maps `BinderInfo.default` to explicit, `instImplicit` to instance, and both remaining variants to implicit. The fixture test checks every application against the captured declarations.

The operation in A11 derives the hidden fact `d` by `congrArg` (D §6.7). The following claim expands to `By d` and still has a continuation, so it is `have^restate` with `d` required (D §6.3).

## Native fixtures

[`fixtures/native`](fixtures/native) holds native records from real runs, and the tests parse a record around every one. [`capture.py`](fixtures/native/capture.py) lists the author files and indexed manuscripts captured in `artaLean.ndjson`. It restores the `.lean.txt` test data to the original `.lean` names in a scratch directory. The ordered-degrees manuscript has a Choose whose property names its witness inside a nested proof block. The first line of the file records the checker commit and executable digest, and each run records its command, exit status, input digest and stdout digest.

`engine.ndjson` records the installed v0.3.0 engine's reader revision and digest on its first line. Each row records the command and exit status. A path rewrite is described in `rewritten`, with the same replacements applied to `argv` and the record. The `original` field records the digest of the original capture entry, record (sorted keys, compact JSON) and each replaced string. The three statement pilot runs also record `stdoutSha256` for the exact stdout bytes before the rewrite and `pageSha256` for the submitted page.

## Checking

From this directory:

```sh
uv run --no-project --with-requirements requirements.txt python3 -m unittest discover -s tests -t .
uv run --no-project --with-requirements requirements.txt --with mypy mypy --strict --explicit-package-bases conformance fixtures tests
uv run --no-project --with-requirements requirements.txt python3 -m tests.check_artifacts
```

The last command builds two versions of a small book and
confirms that swapping only its compiled file makes the runner Inconclusive.
