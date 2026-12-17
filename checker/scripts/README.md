# Reproducing the Arta Lean release

This guide is for checking a release candidate. Work in a clean Git checkout of the candidate, and build
[Arta Lean](../README.md) from its published sources. Use only inputs you trust: checking a book runs its Lean code.
The [Arta engine](../../engine/README.md) has its own installation and checks.

You need the dependencies in [the Arta Lean build instructions](../README.md#build), and the private release policy
file, outside the checkout. From `checker/`, set `scan_policy` to the policy file's absolute path and run

```sh
lake build --wfail
./check-controls
./arta-lean doctor
python3 -m scripts.tracks
python3 -m unittest scripts.test_modes scripts.test_command scripts.test_tracks
python3 -m unittest scripts.test_release_tools scripts.test_frozen_corpus
python3 -m scripts.corpus_manifest --check
npm ci --prefix scripts/render/mathml
python3 -m scripts.compare_bundles --policy "$scan_policy"
python3 -m scripts.check_licenses
python3 -m scripts.public_scan --arta-lean --policy "$scan_policy"
```

**The two-track check** (`scripts.tracks`) renders the root README's two-track block from the segments that
`scripts/tracks.py` holds. It compares the README and every copy with the rendering byte for byte, and checks the
block's commands and warning against `./arta-lean --help`, so it runs after the build. To change the block, edit
`BLOCK` in `scripts/tracks.py` and run `python3 -m scripts.tracks --write`.

**The module inventory** (`scripts.corpus_manifest`) keeps the selection and order committed in
`ArtaCore/Input/release-corpus.tsv`. After rebuilding changed chapters or dependencies, omit `--check` to print a
candidate inventory. Review the diff, and rebuild after changing the file, because Lean embeds it at compile time.

**The bundle check** (`scripts.compare_bundles`) replays the published proofs with their changed-heading and
changed-body controls. It regenerates the examples with release-relative links and compares all 89 files with
`../examples/`. Only implementation revisions and the five measured runtimes may differ. To generate a new set, follow
[the Arta Lean bundle instructions](../README.md#reproduce-the-bundles) and add `--for-release` to the replay command.

**The license check** (`scripts.check_licenses`) runs REUSE, installed or through uv, on the repository, and checks
the individual SPDX assignments.

**The Arta Lean scan** (`scripts.public_scan --arta-lean`) checks paths, text and the contents of the comparison
archives in `checker/`, `examples/`, `semantics/` and `metatheory/`. Omit `--arta-lean` to scan all tracked files,
including the engine and root documents. Review any matches before distribution.

### The policy file

The scan and the bundle comparison read the same policy format, in UTF-8.

- **The expression.** Both commands skip blank lines and lines whose first non-whitespace character is `#`. They join
  the remaining lines without separators into one case-insensitive regular expression. Both reject an empty
  expression, the `(?x)` verbose flag, and patterns that match the empty string. A missing policy fails both commands
  with `no policy`.
- **Exemptions.** To exempt a content line, start a policy line at column one with `# exact-line: ` and follow it with
  the full line to exempt. Both commands compare bytes after trimming trailing ASCII whitespace from the policy entry
  and from the scanned line. Each path, and each content line that is not exempt, still goes through the regular
  expression. Empty entries and line separators within entries are invalid.
- **Byte-order mark.** An initial byte-order mark is allowed only in a policy without exemptions.
- **Output.** On success, each command reports the SHA-256 of the original policy bytes, including comments and
  directives.

## Checking the two modes

Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust. The Arta
engine reads a fixed grammar without running author code. For an indexed theorem, use
`arta check PAGE --theorem T --export FILE`.

**An author file.** From `checker/`, run

```sh
./arta-lean new First.lean
./arta-lean check First.lean
```

`new` writes a complete book, and `check` checks it. This needs the installed imports and no Git lookup.

**A draft.** `./arta-lean check fixtures/Draft.lean --not-a-book` reports **scope unchecked**. A draft cannot establish
book scope. The WLOG example, `fixtures/Wlog.lean`, is also a draft, because it imports a Mathlib tactic directly.
Author-file extensions, such as nested tactics, are no evidence that the Arta engine supports a proof.

In a Lean 4.36 book module that supplies indexed headings, put `set_option genCtorIdx false in` immediately before an
`inductive` declaration. This keeps Lean from attaching an executable replacement for the constructor index,
which the reader of indexed headings refuses.

**An indexed manuscript.** Use a Git checkout.

1. Run `./arta-lean new MyProof.arta --theorem zero_smul`.
2. After the heading and `Proof` that it supplies, add the body from `manuscripts/zero_smul/proof.arta.lean`.
3. Run `./arta-lean check MyProof.arta --theorem zero_smul`. The verdict covers the selected theorem alone.

The release replay also requires Git. `./arta-lean replay` checks every published proof again, with its
changed-heading and changed-body controls.

### Check records

Use `check --json` for programs. A check emits one JSON object on stdout.
Warnings go to stderr. Require a record and a matching exit status.
A command-line error (exit 2) or a missing build (exit 3) prints no record:
treat a missing record as a failure, never as a pass.

| Field | Meaning |
| --- | --- |
| `schemaVersion`, `track`, `trust` | `1`, `arta-lean`, `cooperative` |
| `mode`, `target` | `M` and the indexed theorem, or `F` and the file path |
| `scope` | What the verdict covers, including `scope unchecked` for a draft |
| `stages` | Stage names mapped to `passed`, `failed`, `unchecked` or `unreached`. A resource failure also names its limit as a failed stage. |
| `qualifications` | Lines reporting premises, conventions, opt-outs and junk findings |
| `reasons` | Diagnostics with `code`, `message` and `span`. Lines `line` through `endLine` are one-based and inclusive. A null span supplies no location evidence. |
| `status` | `accepted` (0), `defective` (1), `unsupported` (2) or `inconclusive` (3) |
| `summary` | Human-readable detail |

## Freezing the texts at integration

Use `scripts.frozen_corpus` after combining the books, starters and fixtures.
It uses the Git file list and reads the installed bytes. Run it in a clean
candidate checkout. It does not need compiled books.

The theorem index selects the published proofs. The worked 6.28 example and all Lean files under `Corpus/` are
included automatically. The bundle check covers the copies and original listings in `../examples/`.

Track the remaining published inputs in `checker/published-texts.tsv`.
Each row contains four tab-separated fields in this order.

| Field | Meaning |
| --- | --- |
| Role | `starter`, `fixture`, or `book` for additional book modules outside `Corpus/` |
| Mode | `M` for indexed manuscripts, `F` for author files and books |
| Target | Fully qualified registered theorem for M, `-` for F |
| Path | Tracked `.lean` or `.arta` file relative to `checker/` |

Use one row per file. Include both starters and fixtures in each mode,
including negative examples. Store generated starter snapshots under
`starters/` and published controls under `fixtures/`. The tool refuses an
unlisted text in either directory, an unlisted manuscript with an `.arta` or
`.arta.lean` suffix, or an unlisted book with an `arta_book` command.

Set `edition` to the ID in the [edition notice](../EDITION-v0.4.0.md). Regeneration reads the
`editionChange` record from the existing manifest. The record names the
baseline commit and supplies source digests and a reason for every changed
published text and the corpus inventory. Add a file entry with
`previousSha256: null` and its current digest for each newly published text.
The tool measures both inventories before accepting or regenerating the manifest.

```sh
mkdir -p .cache &&
  python3 -m scripts.frozen_corpus --edition "$edition" > .cache/manifest.json &&
  mv .cache/manifest.json frozen-corpus-manifest.json
python3 -m scripts.frozen_corpus --edition "$edition" --check
```

The JSON object has `schemaVersion` 1, the `editionChange` record and an
`entries` array. Each entry
pins the source bytes, Definition revision, edition, toolchain
and Lake manifest. The standing context is identified by the exact source
of the declaring chapter and the target for M, or by the author's whole
module for F. Imports are direct, in source order, one per line. For M,
the tool follows the manuscript driver, the heading workers selected by
`startModule` and their transitive `ArtaCore` imports. The interface hash
covers the selected theorem, module, example key, embedded files, both
lakefiles and all tracked Lean sources in the local libraries they load.
This includes modules a plugin can initialize outside the import graph.
An edit to an unused module can therefore require a recheck. No compiled
artifacts enter the hash.

Indexed sources must agree with the compiled corpus inventory before
freezing. Verification regenerates every entry and compares the complete
file, including the set of paths.
