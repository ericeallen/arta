<!-- SPDX-FileCopyrightText: 2026 Eric Allen -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Arta Lean v0.4.3 release record

Arta Lean v0.4.3 uses the Definition at `0f7c0f972` and Lean 4.36.0 with the Mathlib
revision in `lake-manifest.json`. The edition notice says what changes for an author.

| Definition | What changes | Controls |
| --- | --- | --- |
| §2.1, Characters, and §7.1, Books, chapters and items | Each command that `check` reads is checked, named in the verdict or refused | [`test_whole_file.py`](scripts/test_whole_file.py), [`test_rule_books.py`](scripts/test_rule_books.py) |
| §3.2, Fresh names and Bounds | A name in scope is not bound again, and a bound does not see the name that it bounds | [`NameControls.lean`](ArtaReader/NameControls.lean) |
| §2.2, Tokens | `1.` is refused | [`StatementPeriodControls.lean`](ArtaReader/StatementPeriodControls.lean) |
| Chapter 7, `[^definitions]` | A sign keeps its meaning, and a book's Lean setup holds only what the check lists | [`MeaningControls.lean`](ArtaReader/MeaningControls.lean), [`test_setup.py`](scripts/test_setup.py) |
| Chapter 7, `[^numbers]` | A citation by a number that two results have is refused | [`test_setup.py`](scripts/test_setup.py) |
| §7.4, External chunks | A book may import chunks of its own project, with the reader's consent | [`test_external_chunks.py`](scripts/test_external_chunks.py) |
| §6.12, Cases | A split on a claim names both cases, the claim and its negation, and needs no reason | [`CaseWordingControls.lean`](ArtaReader/CaseWordingControls.lean) |
| §6.12, Induction | Beside a value aₙ, strong induction on an expression without a name calls its value m | [`NameControls.lean`](ArtaReader/NameControls.lean) |
| Chapter 6, `[^further-forms]` | A conclusion after a range or an `If` names something that the range or the `If` binds | [`NameControls.lean`](ArtaReader/NameControls.lean) |
| None: a limit of Lean's | When Lean reports that a search stopped at a limit, the check does not read that as “no”. If that leaves a question open that the verdict needs, the check ends `inconclusive`; another proof can still settle the question. Lean also skips an instance of very many parts without a report, and the check now asks for it | [`LimitControls.lean`](ArtaReader/LimitControls.lean), [`JunkValueControls.lean`](ArtaReader/JunkValueControls.lean), [`test_caught_errors.py`](scripts/test_caught_errors.py) |
| None: the conditions that a theorem supplies | A theorem marked `@[junk_condition]` supplies a condition that it states in the text's words, up to definitions marked `[reducible]` or `[instance_reducible]`, as an `abbrev` and an instance are. Only one for the domain of an application may need a definition unfolded | [`JunkValueControls.lean`](ArtaReader/JunkValueControls.lean) |
| None: the types that the reader writes | A noun, or a function given by `Define … by`, has the type that the text gives it, though Lean prints that type like another one | [`ReadBackControls.lean`](ArtaReader/ReadBackControls.lean) |
| Appendix C | The laws assumed of Lean no longer contradict one another: an example meets them all | [`Model.lean`](../metatheory/ArtaHostTest/Model.lean) has the example, [`Witness.lean`](../metatheory/ArtaHostTest/Witness.lean) applies both theorems to it, and [`hypotheses_contradictory.lean`](../metatheory/ArtaHostTest/hypotheses_contradictory.lean) tests that the old contradiction fails |
| None: a new command | `arta-lean convert-periods` deletes the periods that ended the sentences of a statement before v0.4.2, and changes nothing else in a file | [`test_period_conversion.py`](scripts/test_period_conversion.py), [`PeriodConversionControls.lean`](ArtaReader/PeriodConversionControls.lean) |
| None: a new command | `arta-lean render` makes web pages of a chapter or a book that `check` accepts. For a book, it checks the chapters in turn and marks a page of prose alone as unchecked. An operation that a `with` clause defines stands on the page as one formula | [`test_render_command.py`](scripts/test_render_command.py), [`test_render_document.py`](scripts/test_render_document.py) |
| None: the renderer's notation tables | The renderer checks the syntax of each row, refuses a table with a faulty one, and adds the parentheses that the levels of the signs call for. A key can be nearly any formula | [`test_render_document.py`](scripts/test_render_document.py) |

Run them with `./check-controls`, but those of Appendix C with the build of
[`metatheory/`](../metatheory/README.md), and those of `render` as
[Release tooling](scripts/README.md) says.

Of the published texts, 49 differ from v0.4.2's. Most of them now name both cases of a
split, change a remark, or change a letter that had two meanings. The [frozen corpus
manifest](frozen-corpus-manifest.json) gives the reason for each. The earlier texts are kept
unchanged at the tag `v0.4.2` (a329b8e).

[Edition notice](EDITION-v0.4.3.md) · [Release tooling](scripts/README.md)
