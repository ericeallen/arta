# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Cases and pins: what each side is asked to read, and what each side is.

A case is one authored text with the reading the Definition gives it and the
outcome each side must reach. It names everything an adapter needs, so no
adapter guesses from a path or from text: the theorem, its book and context,
and for each side the invocation and, on the engine, the page form. It never
names an executable; the pin does.

A pin fixes one side's installation: source commit, Definition edition, record
schema, toolchain, book data and each executable with its digest, and for Arta Lean
its dependency manifest and signatures too. The runner compares every field with the
installation: with the files before it runs anything, and with what the engine reports
of itself, its toolchain and its book data, in each run.

Expected readings are written from the Definition, independently of any reader,
in the record's own shape (`record.STATEMENT`, `record.SENTENCE`). A term in an
expected reading may instead be a pattern: `{"read": SPAN}` stands for the observed
reader's answer for the written input at SPAN, which the Definition leaves to the
host (Chapter 4, contract H6), and `{"any": null}` for a term the case does not
constrain. The comparator substitutes both from the observed record.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from pathlib import PurePosixPath
from typing import Final

from conformance.codec import (
    BOOL, IDENT, JSON, NAME, RELATIVE_PATH, SHA256, STRING, Codec, FormatError, Refusal,
    enum_of, erase, fields_of, list_of, optional, parse_json, pattern, struct, tagged)
from conformance.record import (
    ARTA_LEAN_STAGES, DIAGNOSTIC, ENGINE_STAGES, INVOCATION, PROOF_PATTERN, SPAN, STAGE,
    STATEMENT_PATTERN, Diagnostic, Invocation, Mode, Outcome, PatternLeaf, Sentence, Side, Span,
    Stage, Statement, check_invocation)

CASE_SCHEMA: Final = "arta-case/1"
CASE_LIST: Final = "index.json"           # beside the cases: the folders that hold them
CASE_LIST_SCHEMA: Final = "arta-cases/1"
PIN_SCHEMA: Final = "arta-pin/2"


class PageForm(Enum):
    """What the engine adapter submits as the statement page."""
    BOOK_ENTRY_HEADING = "bookEntryHeading"        # the heading, in the pinned book entry's context
    AUTHORED_PAGE = "authoredPage"                 # the case's text is a complete page
    EARLY_PROOF_REJECTION = "earlyProofRejection"  # `--proof`, which v0.3.0 refuses at arguments


@dataclass(frozen=True)
class Edition:
    definition_commit: str
    language_edition: str


@dataclass(frozen=True)
class Run:
    """One side's expected run of the case."""
    side: Side
    invocation: Invocation
    page_form: PageForm | None     # required on the engine side, absent on Arta Lean
    outcome: Outcome
    stages: tuple[Stage, ...]
    diagnostics: tuple[Diagnostic, ...]
    last_good_prefix: Span | None  # a negative case's text up to the point of failure


@dataclass(frozen=True)
class ExpectedReading:
    """The Definition's reading, as patterns (validated here, resolved by the comparator).

    `statement` or `proof` is null when the case does not compare that part: a statement
    case leaves the proof to the cases that read it."""
    statement: Statement[PatternLeaf] | None
    proof: tuple[Sentence[PatternLeaf], ...] | None


@dataclass(frozen=True)
class FrozenReference:
    """The recorded reading of a frozen corpus text, for texts no case reads independently."""
    path: str


type Expected = ExpectedReading | FrozenReference


@dataclass(frozen=True)
class Case:
    schema: str
    id: str
    edition: Edition
    clause: str                 # the Definition clause the case tests, e.g. "6.7 side condition 2"
    book: str
    theorem: str
    imports: tuple[str, ...]
    standing_scope: str
    text: str                   # the authored UTF-8 text, relative to the checker directory;
                                # periods.py has the engine's page of a case for both sides
    text_sha256: str            # the bytes the case was written for; the runner checks them
    proof_region: Span | None
    counterexample: str | None  # the recorded counterexample the case starts from
    shared_context: bool        # the runs share the authored statement and theorem
    runs: tuple[Run, ...]
    expected: Expected


class ExecutableRole(Enum):
    ARTA_LEAN = "artaLean"          # the built arta-lean binary
    ENGINE = "engine"               # the untouched arta executable
    ENGINE_READER = "engineReader"  # the engine track's instrumented reader
    ADAPTER = "adapter"             # the side's adapter, which writes the record


@dataclass(frozen=True)
class Executable:
    role: ExecutableRole
    path: str      # absolute, on the qualifying host
    sha256: str


@dataclass(frozen=True)
class PinnedFile:
    path: str      # absolute, on the qualifying host
    sha256: str


@dataclass(frozen=True)
class Pin:
    schema: str
    side: Side
    source_commit: str
    edition: Edition
    record_schema: str
    lean_toolchain: str
    lake_manifest_sha256: str | None  # lake-manifest.json, on the Arta Lean side only
    book_data_sha256: str             # frozen-corpus-manifest.json, or the engine's book manifest
    signature_sha256: str | None      # release-theorems.tsv, on the Arta Lean side only
    checker_directory: str | None     # absolute checker directory on the Arta Lean side only
    executables: tuple[Executable, ...]
    adapter_files: tuple[PinnedFile, ...]


REQUIRED_EXECUTABLES: Final = {
    Side.ARTA_LEAN: frozenset({ExecutableRole.ARTA_LEAN, ExecutableRole.ADAPTER}),
    Side.ENGINE: frozenset({ExecutableRole.ENGINE, ExecutableRole.ENGINE_READER,
                            ExecutableRole.ADAPTER}),
}

REQUIRED_ADAPTER_FILES: Final = {
    Side.ARTA_LEAN: frozenset(),
    Side.ENGINE: frozenset({"engine_adapter.py", "engine_observation.py", "engine-v030-book.json"}),
}

COMMIT: Final = pattern(r"[0-9a-f]{7,40}", "a commit id")
ABSOLUTE_PATH: Final = pattern(r"/[^\x00]*", "an absolute path")

EDITION: Final[Codec[Edition]] = struct(
    Edition, definition_commit=erase(COMMIT), language_edition=erase(NAME))
RUN: Final[Codec[Run]] = struct(
    Run, side=erase(enum_of(Side)), invocation=erase(INVOCATION),
    page_form=erase(optional(enum_of(PageForm))), outcome=erase(enum_of(Outcome)),
    stages=erase(list_of(STAGE)), diagnostics=erase(list_of(DIAGNOSTIC)),
    last_good_prefix=erase(optional(SPAN)))

READING_PATTERN: Final[Codec[ExpectedReading]] = struct(
    ExpectedReading, statement=erase(optional(STATEMENT_PATTERN)), proof=erase(optional(PROOF_PATTERN)))


def _parse_expected(value: JSON, path: str) -> Expected:
    tag, payload = tagged(value, path)
    match tag:
        case "frozenReference":
            return FrozenReference(RELATIVE_PATH.parse(payload, f"{path}.frozenReference"))
        case "reading":
            return READING_PATTERN.parse(payload, f"{path}.reading")
    raise Refusal(path, f"unknown expectation {tag!r}")


def _render_expected(expected: Expected) -> JSON:
    match expected:
        case FrozenReference(path):
            return {"frozenReference": path}
        case ExpectedReading():
            return {"reading": READING_PATTERN.render(expected)}


EXPECTED: Final[Codec[Expected]] = Codec(_parse_expected, _render_expected)
CASE: Final[Codec[Case]] = struct(
    Case, schema=erase(STRING), id=erase(IDENT), edition=erase(EDITION), clause=erase(NAME),
    book=erase(NAME), theorem=erase(NAME), imports=erase(list_of(NAME)),
    standing_scope=erase(STRING), text=erase(RELATIVE_PATH),
    text_sha256=erase(SHA256), proof_region=erase(optional(SPAN)),
    counterexample=erase(optional(STRING)), shared_context=erase(BOOL),
    runs=erase(list_of(RUN)), expected=erase(EXPECTED))
EXECUTABLE: Final[Codec[Executable]] = struct(
    Executable, role=erase(enum_of(ExecutableRole)), path=erase(ABSOLUTE_PATH),
    sha256=erase(SHA256))
PINNED_FILE: Final[Codec[PinnedFile]] = struct(
    PinnedFile, path=erase(ABSOLUTE_PATH), sha256=erase(SHA256))
PIN: Final[Codec[Pin]] = struct(
    Pin, schema=erase(STRING), side=erase(enum_of(Side)), source_commit=erase(COMMIT),
    edition=erase(EDITION), record_schema=erase(NAME), lean_toolchain=erase(NAME),
    lake_manifest_sha256=erase(optional(SHA256)), book_data_sha256=erase(SHA256),
    signature_sha256=erase(optional(SHA256)),
    checker_directory=erase(optional(ABSOLUTE_PATH)), executables=erase(list_of(EXECUTABLE)),
    adapter_files=erase(list_of(PINNED_FILE)))


def _check_case(case: Case) -> None:
    if case.schema != CASE_SCHEMA:
        raise Refusal("$.schema", f"expected {CASE_SCHEMA!r}, found {case.schema!r}")
    if not case.runs:
        raise Refusal("$.runs", "a case runs at least one side")
    if case.shared_context and len(case.runs) < 2:
        raise Refusal("$.sharedContext", "a shared context requires at least two runs")
    seen: set[tuple[Side, str]] = set()
    for index, run in enumerate(case.runs):
        here = f"$.runs[{index}]"
        check_invocation(run.invocation, run.side, f"{here}.invocation")
        mode = run.invocation.mode
        if (run.page_form is None) != (run.side is not Side.ENGINE):
            raise Refusal(f"{here}.pageForm", "an engine run, and only it, names its page form")
        if run.outcome in (Outcome.DEFECTIVE, Outcome.UNSUPPORTED) and not run.diagnostics:
            raise Refusal(f"{here}.diagnostics", "a negative run names its diagnostic")
        names = ARTA_LEAN_STAGES[mode.value] if mode in (Mode.M, Mode.F) else ENGINE_STAGES
        for stage_index, stage in enumerate(run.stages):
            if stage.name not in names:
                raise Refusal(f"{here}.stages[{stage_index}].name",
                              f"{run.side.value} in {mode.value} reports no stage {stage.name!r}")
        key = (run.side, run.invocation.kind.value)
        if key in seen:
            raise Refusal(here, "a case runs each side and invocation once")
        seen.add(key)


def _check_pin(pin: Pin) -> None:
    if pin.schema != PIN_SCHEMA:
        raise Refusal("$.schema", f"expected {PIN_SCHEMA!r}, found {pin.schema!r}")
    for key, value, what in (
            ("lakeManifestSha256", pin.lake_manifest_sha256, "dependency manifest"),
            ("signatureSha256", pin.signature_sha256, "signatures"),
            ("checkerDirectory", pin.checker_directory, "checker directory")):
        if (value is not None) != (pin.side is Side.ARTA_LEAN):
            raise Refusal(f"$.{key}", f"an Arta Lean pin, and only it, names its {what}")
    roles = [executable.role for executable in pin.executables]
    if len(set(roles)) != len(roles):
        raise Refusal("$.executables", "each executable role appears once")
    if set(roles) != REQUIRED_EXECUTABLES[pin.side]:
        wanted = sorted(role.value for role in REQUIRED_EXECUTABLES[pin.side])
        raise Refusal("$.executables", f"the {pin.side.value} side pins exactly {wanted}")
    if pin.checker_directory is not None:
        index = roles.index(ExecutableRole.ARTA_LEAN)
        binary = PurePosixPath(pin.checker_directory) / ".lake/build/bin/arta-lean"
        if PurePosixPath(pin.executables[index].path) != binary:
            raise Refusal(f"$.executables[{index}].path", "expected the built binary under checkerDirectory")
    adapter_paths = [item.path for item in pin.adapter_files]
    if len(set(adapter_paths)) != len(adapter_paths):
        raise Refusal("$.adapterFiles", "each adapter file appears once")
    adapter_names = {PurePosixPath(path).name for path in adapter_paths}
    missing_adapter_files = sorted(REQUIRED_ADAPTER_FILES[pin.side] - adapter_names)
    if missing_adapter_files:
        raise Refusal("$.adapterFiles",
                      f"the {pin.side.value} side pins adapter files {missing_adapter_files}")


def parse_case(raw: bytes) -> Case | FormatError:
    try:
        case = CASE.parse(parse_json(raw), "$")
        _check_case(case)
        return case
    except Refusal as refusal:
        return refusal.error


def parse_case_list(raw: bytes) -> tuple[str, ...] | FormatError:
    """The folders that hold a case each, sorted."""
    try:
        document = fields_of(parse_json(raw), "$", ("schema", "cases"))
        if document["schema"] != CASE_LIST_SCHEMA:
            raise Refusal("$.schema", f"expected {CASE_LIST_SCHEMA!r}, found {document['schema']!r}")
        names = list_of(IDENT).parse(document["cases"], "$.cases")
        if not names or len(set(names)) != len(names):
            raise Refusal("$.cases", "expected at least one case, and each of them once")
        return tuple(sorted(names))
    except Refusal as refusal:
        return refusal.error


def parse_pin(raw: bytes) -> Pin | FormatError:
    try:
        pin = PIN.parse(parse_json(raw), "$")
        _check_pin(pin)
        return pin
    except Refusal as refusal:
        return refusal.error
