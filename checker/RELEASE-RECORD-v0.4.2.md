<!-- SPDX-FileCopyrightText: 2026 Eric Allen -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Arta Lean v0.4.2 release record

Arta Lean v0.4.2 uses the Definition at `70caea691` and Lean 4.36.0 with the Mathlib
revision in `lake-manifest.json`. The edition notice records the change to `[^period]`.

| Definition note | Control | v0.4.0 and v0.4.1 verdict | Arta Lean v0.4.2 result |
| --- | --- | --- | --- |
| `[^period]` | A lemma whose statement sentences end with periods | Accepted | Refused at the first period of each statement: “Delete the final period. A sentence ends by layout.” |
| `[^period]` | The same lemma with those periods deleted and its proof unchanged | Refused: “expected '.', which ends each sentence of a statement” | Accepted |
| `[^period]` | The justification guard: 311 cases, each checked in the dotted spelling by v0.4.0 and in the period-free spelling by v0.4.2, with byte-identical proofs | — | 291 verdicts equal, 18 approved stricter refusals and 2 approved timeout fixes; no case refused for a period |

Run the language controls with `./check-controls`. Its default tier also fails
if a shipped Arta source keeps a statement period (`scripts/test_no_statement_periods.py`).

## The conversion

| Inputs | Periods removed | Private commit |
| --- | ---: | --- |
| The 199 Arta sources: books, library chapters, manuscripts, starters and fixtures | 10,834 | a947bb0 |
| The text embedded in 27 indexed-reading controls | 458 | 203ba4c |
| `ArtaReader/Certify/ResourceControls.lean` and `scripts/test_riemann_gaps.py` | 62 | b13d622 |

Only `.` bytes were removed. A second pass checked the 199 sources as they
stood before the conversion with v0.4.2's reader: every byte it named as a
final period, 3,213 in the 174 sources it checks in place and all 59 in the
23 manuscript fragments, is one the conversion removed, and it named no
other byte. Each of the 110 frozen texts the conversion changed differs from
its v0.4.1 bytes only by removed periods, and the conversion changed the corpus
inventory only in the source hashes of the 20 changed chapters. The release also
changes 25 closure hashes there, because the reader has a new module,
`ArtaReader.SkippedKernel`.
[Frozen corpus manifest](frozen-corpus-manifest.json)

The built corpus was compared with v0.4.1's, over the 164 corpus and
Almanac modules both contain (v0.4.2 adds six Riemann chunks). Both have 6,307 declarations, and
they agree on each one's module, visibility, kind, universe parameters and
type once macro hygiene names are erased. Those names carry a hash of the
module's bytes and a counter, so removing a period renames them. The 1,107
definition values have equal structural hashes, and the 182 credit records
(sources, labels, citations, equations and discharges) are equal.

The engine is not part of this change: its 11 statement pages keep their
periods, as its reader requires.

[Edition notice](EDITION-v0.4.2.md) · [Period controls](ArtaReader/StatementPeriodControls.lean) · [Release tooling](scripts/README.md)
