# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Case decisions and exact, expiring allowances."""
from __future__ import annotations

import json
import re
from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from enum import Enum
from itertools import combinations
from pathlib import Path, PurePosixPath
from typing import Final

from markdown_it import MarkdownIt
from mdit_py_plugins.footnote import footnote_plugin

from conformance.cases import Case, ExpectedReading, FrozenReference, Run
from conformance.codec import (
    IDENT, NAME, SHA256, JSON, Codec, Refusal, enum_of, erase, list_of, parse_string, pattern, struct)
from conformance.compare import DIFFERENCE, Difference, Relation, compare, covers
from conformance.record import (
    DIAGNOSTIC, INVOCATION, STAGE, InputRole, Invocation, InvocationKind, Native, Outcome, Record, Side)


@dataclass(frozen=True, order=True)
class Release:
    major: int
    minor: int
    patch: int
    stable: bool
    pre_release: tuple[tuple[int, int, str], ...]


_VERSION: Final = re.compile(
    r"v?(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)"
    r"(?:-([0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*))?(?:\+[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?")


def _parse_release(value: JSON, path: str) -> Release:
    found = _VERSION.fullmatch(parse_string(value, path))
    if found is None:
        raise Refusal(path, "expected a semantic version")
    major, minor, patch, pre_release = found.groups()
    parts = () if pre_release is None else tuple(pre_release.split("."))
    identifiers: list[tuple[int, int, str]] = []
    for part in parts:
        if part.isdecimal():
            if len(part) > 1 and part[0] == "0":
                raise Refusal(path, "a numeric prerelease identifier has no leading zero")
            identifiers.append((0, int(part), ""))
        else:
            identifiers.append((1, 0, part))
    return Release(int(major), int(minor), int(patch), not identifiers, tuple(identifiers))


def _render_release(release: Release) -> JSON:
    version = f"{release.major}.{release.minor}.{release.patch}"
    if release.stable:
        return version
    identifiers = ".".join(text if is_text else str(number) for is_text, number, text in release.pre_release)
    return f"{version}-{identifiers}"


RELEASE: Final[Codec[Release]] = Codec(_parse_release, _render_release)
_FOOTNOTE_PARTS: Final = re.compile(r"([0-9A-Za-z._-]+\.md)\[\^([0-9A-Za-z_-]+)\]")
FOOTNOTE: Final[Codec[str]] = pattern(
    _FOOTNOTE_PARTS.pattern,
    "a Definition footnote such as 7-books-and-modules.md[^clauses]",
)
_MARKDOWN: Final = MarkdownIt("commonmark").use(footnote_plugin, inline=False, move_to_end=False)


def parse_footnote(footnote: str, path: str) -> tuple[str, str]:
    found = _FOOTNOTE_PARTS.fullmatch(footnote)
    if found is None:
        raise Refusal(path, "expected a Definition footnote such as 7-books-and-modules.md[^clauses]")
    chapter, label = found.groups()
    if PurePosixPath(chapter).name != chapter or chapter in (".", ".."):
        raise Refusal(path, f"invalid Definition chapter name {chapter!r}")
    return chapter, label


def defined_footnotes(chapter_text: str) -> frozenset[str]:
    """Return every Markdown footnote label defined by parsed footnote definition tokens."""
    labels: set[str] = set()
    for token in _MARKDOWN.parse(chapter_text):
        if token.type == "footnote_reference_open":
            label = token.meta.get("label")
            if isinstance(label, str):
                labels.add(label)
    return frozenset(labels)


def resolve_footnote_text(footnote: str, chapter_text: str, path: str) -> None:
    """Verify that chapter_text defines the footnote label named by footnote."""
    chapter, label = parse_footnote(footnote, path)
    if label not in defined_footnotes(chapter_text):
        raise Refusal(path, f"Definition chapter {chapter!r} does not define footnote [^{label}]")


def resolve_footnote(footnote: str, definition_dir: Path, path: str) -> None:
    """Verify that a Definition chapter exists in definition_dir and defines the footnote label."""
    chapter, _ = parse_footnote(footnote, path)
    root = definition_dir.resolve()
    try:
        entries = {entry.name for entry in definition_dir.iterdir()}
    except OSError as error:
        raise Refusal(path, f"cannot read Definition directory {definition_dir}: {error}") from error
    chapter_path = definition_dir / chapter
    if (chapter not in entries or chapter_path.is_symlink() or not chapter_path.is_file()
            or chapter_path.resolve().parent != root):
        raise Refusal(path, f"Definition chapter {chapter!r} not found in {definition_dir}")
    try:
        text = chapter_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise Refusal(path, f"cannot read Definition chapter {chapter!r}: {error}") from error
    resolve_footnote_text(footnote, text, path)


@dataclass(frozen=True)
class Allowance:
    case: str
    side: Side
    invocation: Invocation
    pin: str
    differences: tuple[Difference, ...]
    footnote: str
    owner: str
    expires: Release


ALLOWANCE: Final[Codec[Allowance]] = struct(
    Allowance, case=erase(IDENT), side=erase(enum_of(Side)), invocation=erase(INVOCATION),
    pin=erase(SHA256), differences=erase(list_of(DIFFERENCE)), footnote=erase(FOOTNOTE),
    owner=erase(NAME), expires=erase(RELEASE))

type RunKey = tuple[Side, InvocationKind]


def run_key(run: Run) -> RunKey:
    return run.side, run.invocation.kind


@dataclass(frozen=True)
class Inconclusive:
    cause: str
    evidence: Observed | None = None


@dataclass(frozen=True)
class Observed:
    record: Record
    untouched: Native
    input_sha256: Mapping[InputRole, str]
    native_differences: tuple[Difference, ...]


type Observation = Observed | Inconclusive


class Decision(Enum):
    PASS = "pass"
    RED = "red"
    ALLOWED = "allowed"
    INCONCLUSIVE = "inconclusive"


@dataclass(frozen=True)
class RunResult:
    run: Run
    decision: Decision
    differences: tuple[Difference, ...] = ()
    cause: str | None = None
    allowance: Allowance | None = None


@dataclass(frozen=True)
class CaseResult:
    case: str
    runs: tuple[RunResult, ...]

    @property
    def decision(self) -> Decision:
        decisions = {run.decision for run in self.runs}
        return next(decision for decision in
                    (Decision.INCONCLUSIVE, Decision.RED, Decision.ALLOWED, Decision.PASS)
                    if decision in decisions)


def _difference_counts(differences: Sequence[Difference]) -> Counter[str]:
    return Counter(json.dumps(DIFFERENCE.render(difference), sort_keys=True, ensure_ascii=False)
                   for difference in differences)


def parse_allowances(value: JSON, path: str) -> tuple[Allowance, ...]:
    allowances = list_of(ALLOWANCE).parse(value, path)
    seen: set[tuple[str, Side, InvocationKind]] = set()
    for index, allowance in enumerate(allowances):
        key = (allowance.case, allowance.side, allowance.invocation.kind)
        if key in seen:
            raise Refusal(f"{path}[{index}]", "one allowance per case and run")
        if not allowance.differences:
            raise Refusal(f"{path}[{index}].differences", "expected a nonempty list of differences")
        seen.add(key)
    return allowances


def _run_differences(case: Case, run: Run, record: Record, text: bytes, reference: Record | None,
                     aliases: Mapping[str, str]) -> tuple[Difference, ...]:
    differences: list[Difference] = []
    for field, want, got in (
        ("outcome", run.outcome.value, record.outcome.value),
        ("stages", list_of(STAGE).render(run.stages), list_of(STAGE).render(record.stages)),
        ("diagnostics", list_of(DIAGNOSTIC).render(run.diagnostics),
         list_of(DIAGNOSTIC).render(record.diagnostics)),
    ):
        if want != got:
            differences.append(Difference("$", field, None, want, got))
    reading: ExpectedReading | Record
    if isinstance(case.expected, FrozenReference):
        assert reference is not None
        reading = reference
    else:
        reading = case.expected
    relation = Relation.EXACT if isinstance(reading, Record) and reading.pin == record.pin else Relation.ERASED
    port_renames = aliases if isinstance(reading, Record) and relation is Relation.ERASED else None
    differences.extend(compare(record, reading, relation, renamed_constants=port_renames))
    if record.outcome is Outcome.ACCEPTED or run.last_good_prefix is not None:
        differences.extend(covers(record, case, text, last_good_prefix=run.last_good_prefix))
    return tuple(differences)


def _decision(case: Case, run: Run, record: Record, differences: tuple[Difference, ...],
              allowances: Sequence[Allowance], release: Release) -> RunResult:
    allowance = next((entry for entry in allowances if entry.case == case.id and entry.side is run.side
                      and entry.invocation.kind is run.invocation.kind), None)
    if allowance is None:
        return RunResult(run, Decision.RED if differences else Decision.PASS, differences)
    if allowance.pin != record.pin or allowance.invocation != run.invocation:
        return RunResult(run, Decision.RED, differences, "allowance pin or invocation changed")
    if release >= allowance.expires:
        return RunResult(run, Decision.RED, differences, "allowance expired")
    if not differences:
        return RunResult(run, Decision.RED, cause="unexpected pass of a run with an allowance")
    if _difference_counts(differences) != _difference_counts(allowance.differences):
        return RunResult(run, Decision.RED, differences, "allowance differences changed")
    return RunResult(run, Decision.ALLOWED, differences, allowance=allowance)


def judge(case: Case, observations: Mapping[RunKey, Observation], allowances: Sequence[Allowance],
          release: Release, *, text: bytes, reference: Record | None = None,
          renamed_constants: Mapping[str, str] | None = None) -> CaseResult:
    """Judge observed runs of one case. The runner supplies independently verified observations."""
    aliases = renamed_constants or {}
    records: dict[RunKey, Record] = {}
    differences: dict[RunKey, tuple[Difference, ...]] = {}
    results: dict[RunKey, RunResult] = {}
    for run in case.runs:
        key = run_key(run)
        observed = observations.get(key, Inconclusive("required observation missing"))
        if isinstance(observed, Inconclusive):
            results[key] = RunResult(run, Decision.INCONCLUSIVE, cause=observed.cause)
            continue
        record = observed.record
        if record.outcome is Outcome.INCONCLUSIVE:
            results[key] = RunResult(run, Decision.INCONCLUSIVE, cause="reader reported inconclusive")
            continue
        if isinstance(case.expected, FrozenReference) and (
                reference is None or (reference.side is record.side
                                      and (reference.pin, reference.invocation) != (record.pin, run.invocation))):
            results[key] = RunResult(run, Decision.INCONCLUSIVE,
                                     cause="frozen reference missing, mispinned, or for a different invocation")
            continue
        records[key] = record
        differences[key] = _run_differences(case, run, record, text, reference, aliases)

    if case.shared_context:
        accepted = [key for key, record in records.items() if record.outcome is Outcome.ACCEPTED]
        for first, second in combinations(accepted, 2):
            left, right = records[first], records[second]
            relation = Relation.EXACT if left.pin == right.pin else Relation.ERASED
            # A statement-only case can pair an export with a complete manuscript.
            if case.proof_region is None:
                left, right = replace(left, proof=None), replace(right, proof=None)
            differences[second] += compare(right, left, relation)

    for run in case.runs:
        key = run_key(run)
        if key in records:
            results[key] = _decision(case, run, records[key], differences[key], allowances, release)
    return CaseResult(case.id, tuple(results[run_key(run)] for run in case.runs))
