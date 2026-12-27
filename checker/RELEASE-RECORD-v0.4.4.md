<!-- SPDX-FileCopyrightText: 2026 Eric Allen -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Arta Lean v0.4.4 release record

Arta Lean v0.4.4 uses the Definition at `ce2dbe66d` and Lean 4.36.0 with the Mathlib
revision in `lake-manifest.json`. The edition notice says what changes for an author.

| Definition | What changes | Controls |
| --- | --- | --- |
| §6.5, Endings | A witness needs no `Take` if the goal names it by a letter that the text has introduced, with the exceptions in the [edition notice](EDITION-v0.4.4.md). Any other witness needs one. `lake build` and the editor say so too | [`WitnessControls.lean`](ArtaReader/WitnessControls.lean), [`TakeLinterControls.lean`](ArtaReader/TakeLinterControls.lean) |
| §6.12, Cases | A proof with a case that its text leaves out is refused. A proof with any other step that the check does not know gets no verdict, for the new reason `unknown-step`, unless the check finds a defect elsewhere in the file | [`CaseControls.lean`](ArtaReader/CaseControls.lean) |
| None: `Substituting`, which §6.14 leaves undefined | What the reason says beside its equations is no fact for the steps after it, unless the text states it | [`CaseControls.lean`](ArtaReader/CaseControls.lean) |
| None: a proof that rests on an open result | The certified check reads its text, with the statement of the open result taken as given. The file is refused as before, and the message names the open results | [`AdmissionControls.lean`](ArtaReader/Certify/AdmissionControls.lean), [`test_open_results.py`](scripts/test_open_results.py) |
| None: the pages of `arta-lean render` | Logic stands in words, such as “and”, “if … then” and “for every”, wherever the words can be read in one way only. Any other formula keeps its signs | [`test_render_document.py`](scripts/test_render_document.py) |
| None: the pages of `arta-lean render` | A line at the left marks the text that was checked. The element of each formula has the formula as the chapter writes it, in `title`, and the TeX that it was set by, in `data-tex` | [`test_render_document.py`](scripts/test_render_document.py) |
| None: the pages of `arta-lean render` | The page says what Arta checked, and what Lean checked | [`test_render_p3a_site.py`](scripts/test_render_p3a_site.py) |
| None: the renderer's notation tables | A key can be a constant function, `fun _ ↦ #1`, a function with the type of its variable, `fun #x : #1 ↦ #2`, or a list, `![#1, #2]` | [`test_render_document.py`](scripts/test_render_document.py) |
| None: the renderer's notation tables | A term beside another sign of its level takes parentheses, as in c + (x ⊔ u). For print, a row may use only commands that set mathematics | [`test_render_document.py`](scripts/test_render_document.py) |
| None: `arta-lean render` | `--pdf` works with a TeX Live from before 2026. Where a check ends without a verdict, the command says so, and not that the chapter was refused | [`test_render_document.py`](scripts/test_render_document.py), [`test_render_command.py`](scripts/test_render_command.py) |
| None: a process of a check that ends and says nothing | The reason can name the process and its status, as in “ended with status 137, possibly signal 9” | [`test_command.py`](scripts/test_command.py) |

Run them with `./check-controls`, but those of `render` as [Release tooling](scripts/README.md) says. That page also has
`scripts.right_texts`, which tries the check of §6.12 on some 13,000 right texts.

Of the published texts, three differ from v0.4.3's. The [frozen corpus manifest](frozen-corpus-manifest.json)
gives the reason for each.

[Edition notice](EDITION-v0.4.4.md) · [Release tooling](scripts/README.md)
