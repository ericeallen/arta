# Reproducing the Arta Lean release

Work in a clean Git checkout of the candidate. Build [Arta Lean](../README.md)
from its published sources. Only use inputs you trust. Checking a book runs its
Lean code. The [Arta engine](../../engine/README.md) has its own installation and checks.

From `checker/`, with the dependencies in the Arta Lean build instructions installed,
set `scan_policy` to the absolute path of the private release policy file outside the checkout and run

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

The two-track check renders the root README's two-track block from the
segments `scripts/tracks.py` holds, and compares the README and every copy
with the rendering byte for byte. It also checks the block's commands and
warning against `./arta-lean --help`, so it runs after the build. To change
the block, edit `BLOCK` in `scripts/tracks.py` and run
`python3 -m scripts.tracks --write`.

The module inventory keeps the selection and order committed in
`ArtaCore/Input/release-corpus.tsv`. After rebuilding changed chapters or
dependencies, omit `--check` to print a candidate inventory. Review the diff
and rebuild after changing the file. Lean embeds it at compile time.

The bundle check replays the manuscripts and their altered headings and bodies.
It regenerates the examples with release-relative links and compares all 89
files with `../examples/`. Only implementation revisions and the five measured
runtimes may differ. To generate a new set, follow the Arta Lean bundle
instructions and add `--for-release` to the replay command.

The license check runs REUSE (installed or via uv) on the repository and
checks the individual SPDX assignments. The Arta Lean scan checks paths,
text and the contents of the comparison archives in `checker/`, `examples/`,
`semantics/` and `metatheory/`. Omit `--arta-lean` to scan all tracked files,
including the engine and root documents. Review any matches before distribution.

The scan and bundle comparison read the same UTF-8 policy format. To form
the case-insensitive regular expression, both commands skip blank lines and
lines whose first non-whitespace character is `#`, then join the remaining
lines without separators. Both reject an empty expression, the `(?x)` verbose
flag and patterns that match the empty string. A missing policy fails both
commands with `no policy`.

To exempt a content line, start a policy line at column one with
`# exact-line: ` and follow it with the full line to exempt. Both commands
compare bytes after trimming trailing ASCII whitespace from the policy entry
and the scanned line. Each path and each other content line still
goes through the regular expression. Empty entries and line separators
within entries are invalid. An initial byte-order mark is allowed only in
a policy without exemptions. On success, each command reports the SHA-256
of the original policy bytes, including comments and directives.

## Checking the two modes

Arta Lean is for cooperative authors. Checking an author file runs its Lean code.
Use only files you trust. The Arta engine reads a fixed grammar without running
author code. For supported statements, use `arta check PAGE --theorem T --export FILE`.

From `checker/`, `./arta-lean new First.lean` writes a complete book.
Run `./arta-lean check First.lean` to check it. This needs the installed
imports and no Git lookup. The explicit draft command
`./arta-lean check fixtures/Draft.lean --not-a-book` reports **scope unchecked**.
A draft cannot establish book scope. The WLOG example is also a draft. It
imports a Mathlib tactic directly. Author-file extensions such as nested
tactics do not establish that the Arta engine supports a proof.

In a Lean 4.36 book module that supplies indexed headings, put
`set_option genCtorIdx false in` immediately before an `inductive`
declaration. This keeps Lean from attaching a constructor-index executable
replacement, which the indexed heading reader refuses.

For an indexed manuscript, use a Git checkout. Run
`./arta-lean new MyProof.arta --theorem zero_smul`, add the body from
`manuscripts/zero_smul/proof.arta.lean` after the supplied heading and
`Proof`, then run `./arta-lean check MyProof.arta --theorem zero_smul`.
The verdict covers the selected theorem alone. The release replay also
requires Git. Run `./arta-lean replay` to check all eleven examples and
their mutations.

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

The theorem index selects the eleven manuscripts. The worked 6.28 example
and all Lean files under `Corpus/` are included automatically. The bundle
check covers the copies and original listings in `../examples/`.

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
