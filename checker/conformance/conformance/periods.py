# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""The one stated difference between the two tools' texts: a statement sentence's final period.

The engine requires the period and Arta Lean refuses it (the Definition's note
2-concrete-syntax.md[^period]). So a case that runs both sides has two texts: the
engine's page, kept beside case.json, and Arta Lean's manuscript, which the case names.
The manuscript's heading must be the page without exactly the periods that the
repository's own migrator removes. Every span in a case is an offset into the text the
case names, and an engine reading's spans are moved into it before they are compared.
"""
from __future__ import annotations

import re
import sys
from bisect import bisect_left
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

from conformance.cases import Case
from conformance.codec import JSON, Refusal, list_of
from conformance.record import DIAGNOSTIC, SPAN, STATEMENT, Record, Span

sys.path.append(str(Path(__file__).resolve().parents[2]))  # checker/, which holds `scripts`

from scripts import migrate_repo_periods
from scripts.period_rewriter import ConflictError

ENGINE_PAGE: Final = "statement.arta.txt"
PROOF_START: Final = re.compile(rb"^Proof(?:[ \t]+of[^\r\n]*)?[ \t]*\r?$", re.MULTILINE)


@dataclass(frozen=True)
class CaseTexts:
    """What each side reads. They are the same bytes, with nothing removed, unless both sides run."""
    authored: bytes           # the text the case names
    engine_page: bytes        # the text the engine's page is made from
    removed: tuple[int, ...]  # the offsets in engine_page of the periods `authored` lacks, ascending

    def in_authored_text(self, offset: int) -> int:
        """The place in `authored` of an offset in `engine_page`."""
        return offset - bisect_left(self.removed, offset)

    def record_in_authored_text(self, record: Record) -> Record:
        """An engine record with its page's spans moved into `authored`."""
        def moved(value: JSON) -> JSON:
            if isinstance(value, dict):
                if value.keys() == {"start", "end"}:
                    span = SPAN.parse(value, "span")
                    return SPAN.render(Span(self.in_authored_text(span.start),
                                            self.in_authored_text(span.end)))
                return {key: moved(inner) for key, inner in value.items()}
            return [moved(inner) for inner in value] if isinstance(value, list) else value

        diagnostics = list_of(DIAGNOSTIC)
        return replace(
            record,
            statement=(STATEMENT.parse(moved(STATEMENT.render(record.statement)), "$.statement")
                       if record.statement is not None else None),
            diagnostics=diagnostics.parse(moved(diagnostics.render(record.diagnostics)), "$.diagnostics"))


def case_texts(case: Case, case_file: Path, authored: bytes) -> CaseTexts:
    """Both sides' texts for a case, given the bytes it names. Refuse a pair that differs otherwise."""
    if len({run.side for run in case.runs}) == 1:
        return CaseTexts(authored, authored, ())
    try:
        page = case_file.with_name(ENGINE_PAGE).read_bytes()
    except OSError as error:
        raise Refusal(ENGINE_PAGE, f"a case for both sides keeps the engine's page: {error}") from error
    try:
        plan = migrate_repo_periods.plan_engine_heading_page(page, file=ENGINE_PAGE)
    except ConflictError as error:
        raise Refusal(ENGINE_PAGE, str(error)) from error
    heading = plan.rewritten_bytes
    if not plan.edits or not authored.startswith(heading) or PROOF_START.match(authored, len(heading)) is None:
        raise Refusal(ENGINE_PAGE, f"without its statement periods, the page is not the heading of {case.text}")
    return CaseTexts(authored, page, tuple(edit.dot_offset for edit in plan.edits))
