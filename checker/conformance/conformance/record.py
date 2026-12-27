# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""The reading record: how one reader read one case, sentence by sentence.

This module is the single authority for the record language `arta-reading/1`.
Every type below has exactly one codec, used both to parse and to render, so
the parser and the writer cannot disagree. `parse_record` is the only way a
record enters the comparator: it recognizes the whole document before anything
acts on it, refuses unknown and missing fields, and checks the invariants that
make two records comparable (unique binder identities, no reference to a binder
that has not been introduced, side and mode that belong together).

Terms follow the host syntax of the Definition (Appendix D, Term) so that no
reader's internal representation enters the language. Locals are referred to
by binder identity, never by name; the comparator renames identities to tree
positions, so the identities an adapter chooses are not observable.
"""
from __future__ import annotations

import copy
import json
from collections import ChainMap
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from enum import Enum
from itertools import groupby
from types import MappingProxyType
from typing import Final, Never, cast

from conformance.codec import (
    BOOL, IDENT, INT, JSON, JSON_OBJECT, NAME, NAT, RELATIVE_PATH, SHA256, STRING, Codec, FormatError, Refusal,
    describe, enum_of, erase, fields_of, list_of, optional, pair, parse_json, parse_nat,
    parse_string, pattern, struct, tagged)

SCHEMA: Final = "arta-reading/1"



# ---------------------------------------------------------------------------
# Data definitions

@dataclass(frozen=True)
class LevelZero:
    pass


@dataclass(frozen=True)
class LevelSucc:
    of: Level


@dataclass(frozen=True)
class LevelMax:
    left: Level
    right: Level


@dataclass(frozen=True)
class LevelIMax:
    left: Level
    right: Level


@dataclass(frozen=True)
class LevelParam:
    """The universe parameter at this position of the item's declaration."""
    index: int


type Level = LevelZero | LevelSucc | LevelMax | LevelIMax | LevelParam


@dataclass(frozen=True)
class Bound:
    """A variable bound inside the term, counted outward from zero (de Bruijn index)."""
    index: int


@dataclass(frozen=True)
class Local:
    """A local entry of the reading, by binder identity."""
    binder: str


@dataclass(frozen=True)
class Const:
    name: str
    levels: tuple[Level, ...]


@dataclass(frozen=True)
class Sort:
    level: Level


@dataclass(frozen=True)
class Implicit[P: PatternLeaf = Never]:
    """An argument at an implicit position of its head's type."""
    term: TermTree[P]


@dataclass(frozen=True)
class Instance[P: PatternLeaf = Never]:
    """An argument at an instance-implicit position of its head's type."""
    term: TermTree[P]


type Arg[P: PatternLeaf = Never] = TermTree[P] | Implicit[P] | Instance[P]


@dataclass(frozen=True)
class App[P: PatternLeaf = Never]:
    """An application in spine form: the head is never itself an application.

    Each argument says the kind of position it fills in the head's type, so that
    the comparison can set aside what a host's elaboration chooses (instance paths)
    while keeping what the text decides."""
    head: TermTree[P]
    args: tuple[Arg[P], ...]


@dataclass(frozen=True)
class Pi[P: PatternLeaf = Never]:
    domain: TermTree[P]
    body: TermTree[P]


@dataclass(frozen=True)
class Lam[P: PatternLeaf = Never]:
    domain: TermTree[P]
    body: TermTree[P]


@dataclass(frozen=True)
class LetIn[P: PatternLeaf = Never]:
    type: TermTree[P]
    value: TermTree[P]
    body: TermTree[P]


@dataclass(frozen=True)
class NatLit:
    """A host natural-number literal (Lean `Expr.lit`); D's Term has none."""
    value: int


@dataclass(frozen=True)
class StrLit:
    value: str


type TermTree[P: PatternLeaf] = Bound | Local | Const | Sort | App[P] | Pi[P] | Lam[P] | LetIn[P] | NatLit | StrLit | P
type Term = TermTree[Never]


@dataclass(frozen=True)
class Span:
    """UTF-8 byte offsets [start, end) in the authored text the side read (see periods.py)."""
    start: int
    end: int


@dataclass(frozen=True)
class Read:
    """The observed answer to the written input at this span."""
    span: Span


@dataclass(frozen=True)
class AnyTerm:
    """An unconstrained term in an expected reading."""


type PatternLeaf = Read | AnyTerm
type TermPattern = TermTree[PatternLeaf]


@dataclass(frozen=True)
class LocalTarget:
    binder: str


@dataclass(frozen=True)
class GlobalTarget:
    name: str


type Target = LocalTarget | GlobalTarget


class BinderKind(Enum):
    VARIABLE = "variable"
    FACT = "fact"
    DEFINITION = "definition"


class Visibility(Enum):
    EXPLICIT = "explicit"
    IMPLICIT = "implicit"
    INSTANCE = "instance"


@dataclass(frozen=True)
class Binder[P: PatternLeaf = Never]:
    id: str
    name: str | None          # the name later text may write; None when hidden
    kind: BinderKind
    type: TermTree[P]
    value: TermTree[P] | None  # the definiens, for a definition
    equation_for: str | None  # the definition whose equation this fact is
    visibility: Visibility
    # Reachable by `name` in its introducing scope. Arm-local shadowing is represented
    # lexically by the arm's `introduces` (same `name`, distinct `id`), not by clearing
    # this flag on an enclosing binder (D 6.1, Renaming).
    reachable_by_name: bool


class ReferenceKind(Enum):
    THIS = "this"
    LABEL = "label"
    FORMULA = "formula"
    NUMBER = "number"
    INDUCTION_HYPOTHESIS = "inductionHypothesis"
    EQUATION_ABOVE = "equationAbove"


@dataclass(frozen=True)
class Reference:
    span: Span
    kind: ReferenceKind
    target: Target


@dataclass(frozen=True)
class Reason:
    hence: bool
    facts: tuple[str, ...]        # binder identities of the local facts the reason names
    definitions: tuple[str, ...]  # binder identities of the local definitions it names
    results: tuple[str, ...]      # global results and data constants the reason names


@dataclass(frozen=True)
class TermJustification:
    pass


@dataclass(frozen=True)
class ApplicationJustification:
    pass


@dataclass(frozen=True)
class TupleJustification:
    pass


@dataclass(frozen=True)
class CloserJustification:
    name: str


@dataclass(frozen=True)
class SuppliedJustification[P: PatternLeaf = Never]:
    """A host term the translation computes (D's ⌈e⌉), such as congrArg f k in 6.7."""
    term: TermTree[P]


@dataclass(frozen=True)
class BlockJustification:
    """The block is the sentence's child at this index, which must be a block."""
    child: int


@dataclass(frozen=True)
class TacticJustification:
    """An author file's `by` block, outside the Definition; its tactic text is at `span`."""
    span: Span


type Justification[P: PatternLeaf = Never] = (TermJustification | ApplicationJustification | TupleJustification
                      | CloserJustification | SuppliedJustification[P] | BlockJustification
                      | TacticJustification)


@dataclass(frozen=True)
class Obligation[P: PatternLeaf = Never]:
    span: Span                    # the written justification, or the chain link
    formula: TermTree[P]          # the expected type ψ
    reason: Reason
    justification: Justification[P]
    required: tuple[Target, ...]  # credits the form requires
    # Reader-computed credit includes all local facts used by the assembled term.
    # Global results need credit from both that term and a citation or written input
    # in the obligation's span, including the body of a block.
    uses: tuple[Target, ...]


class CoreRule(Enum):
    """D's ten core sentence forms, with Have's three modes kept apart."""
    HAVE_ARG = "have^arg"
    HAVE_RESTATE = "have^restate"
    HAVE_REMARK = "have^remark"
    SHOW = "show"
    SUFFICES = "suffices"
    LET = "let"
    SUPPOSE = "suppose"
    CHOOSE = "choose"
    TAKE = "take"
    LET_DEF = "letDef"
    SPLIT = "split"
    CASES = "cases"


@dataclass(frozen=True)
class DerivedForm:
    """A row of a table in the Definition's Chapter 6, e.g. section "6.7", row 1."""
    section: str
    row: int


@dataclass(frozen=True)
class CoreForm:
    rule: CoreRule


@dataclass(frozen=True)
class ExtensionForm:
    """An Arta Lean author-file form outside the Definition, declared by name."""
    name: str


type Form = DerivedForm | CoreForm | ExtensionForm


class ReadingMode(Enum):
    STATED = "stated"
    RAW = "raw"


@dataclass(frozen=True)
class ReadingScope[P: PatternLeaf = Never]:
    """Additions to the scope of a written input.

    A Choose property can see the continuation's witness. Reading-only binders
    (such as pointwise indices) follow it and are private to this reading.
    """
    witness: str | None
    binders: tuple[Binder[P], ...]


@dataclass(frozen=True)
class Reading[P: PatternLeaf = Never]:
    """The reader's answer for one written input (D Figure 5.1, Rd-written).

    D records this answer and does not say what it must be (Chapter 4, contract H6).
    Every other term in a record is the reader's assembly from these answers by the
    rules, which is what an expected reading states."""
    span: Span
    mode: ReadingMode
    expected: TermTree[P] | None   # E: the expected type, or None
    term: TermTree[P]
    scope: ReadingScope[P]


class ChildKind(Enum):
    ARM = "arm"
    PART = "part"
    BLOCK = "block"


@dataclass(frozen=True)
class Child[P: PatternLeaf = Never]:
    """A block, a part of Split or an arm of Cases. An arm binds its fields and hypotheses."""
    kind: ChildKind
    name: str | None
    introduces: tuple[Binder[P], ...]
    body_span: Span                   # the authored region assigned to this body before the walk
    body: tuple[Sentence[P], ...]


@dataclass(frozen=True)
class Sentence[P: PatternLeaf = Never]:
    """One core sentence of the derivation (D Chapter 5), in continuation order.

    `span` is the authored sentence it comes from and `form` the Chapter 6 row that
    produced it; one authored sentence may produce several core sentences (6.7 gives
    two). `expansion_index` is the node's original zero-based position in its
    row's expansion within this body. `head_span` is the authored region assigned to
    this slot before the walk, excluding its child bodies. The generated composing
    Show has the chain's `span` and an empty `head_span` at the end of the chain body.
    """
    span: Span
    head_span: Span
    form: Form
    expansion_index: int
    rule: CoreRule | None             # None only for an extension form with no core equivalent
    goal_in: TermTree[P]
    readings: tuple[Reading[P], ...]  # written inputs this core sentence reads, in text order
    introduces: tuple[Binder[P], ...]
    witness: TermTree[P] | None       # Take's term; None for every other rule
    references: tuple[Reference, ...]
    obligation: Obligation[P] | None
    children: tuple[Child[P], ...]


@dataclass(frozen=True)
class Statement[P: PatternLeaf = Never]:
    span: Span
    readings: tuple[Reading[P], ...]
    binders: tuple[Binder[P], ...]
    conclusion: TermTree[P]


class StageStatus(Enum):
    COMPLETED = "completed"
    STOPPED = "stopped"
    UNREACHED = "unreached"
    UNCHECKED = "unchecked"   # deliberately not checked, such as a draft's scope


@dataclass(frozen=True)
class Stage:
    name: str  # the reader's native stage name
    status: StageStatus


class SpanSource(Enum):
    NATIVE = "native"
    OBSERVER = "observer"


@dataclass(frozen=True)
class Diagnostic:
    stage: str | None  # the stage the reader names, when it names one; Arta Lean's reasons do not
    code: str
    span: Span | None
    span_source: SpanSource | None


class Outcome(Enum):
    ACCEPTED = "accepted"
    DEFECTIVE = "defective"
    UNSUPPORTED = "unsupported"
    INCONCLUSIVE = "inconclusive"


class Side(Enum):
    ARTA_LEAN = "artaLean"
    ENGINE = "engine"


class Mode(Enum):
    M = "M"
    F = "F"
    PROOF_TEXT = "proofText"
    EXPORT = "export"


class InvocationKind(Enum):
    """How the side was invoked: the closed set of its command line's check modes."""
    INDEXED = "indexed"        # arta-lean check FILE --theorem T
    BOOK = "book"              # arta-lean check FILE
    DRAFT = "draft"            # arta-lean check FILE --not-a-book
    PROOF_TEXT = "proofText"   # arta check PAGE --theorem T --proof TEXT
    EXPORT = "export"          # arta check PAGE --theorem T --export FILE


MODE_OF_INVOCATION: Final[Mapping[InvocationKind, Mode]] = {
    InvocationKind.INDEXED: Mode.M, InvocationKind.BOOK: Mode.F, InvocationKind.DRAFT: Mode.F,
    InvocationKind.PROOF_TEXT: Mode.PROOF_TEXT, InvocationKind.EXPORT: Mode.EXPORT,
}

SIDE_OF_MODE: Final[Mapping[Mode, Side]] = {
    Mode.M: Side.ARTA_LEAN, Mode.F: Side.ARTA_LEAN,
    Mode.PROOF_TEXT: Side.ENGINE, Mode.EXPORT: Side.ENGINE,
}


class Junk(Enum):
    REPORT = "report"
    FAIL = "fail"


@dataclass(frozen=True)
class Invocation:
    """The effective options, never left to a default: F records its junk mode and
    prose strictness, which every other mode leaves null."""
    kind: InvocationKind
    junk: Junk | None
    prose_strict: bool | None

    @property
    def mode(self) -> Mode:
        return MODE_OF_INVOCATION[self.kind]


def check_invocation(invocation: Invocation, side: Side, path: str) -> None:
    """Check that an invocation belongs to its side and states its effective options."""
    mode = invocation.mode
    if SIDE_OF_MODE[mode] is not side:
        raise Refusal(f"{path}.kind", f"{side.value} has no {invocation.kind.value} invocation")
    author = mode is Mode.F
    if (invocation.junk is None) == author or (invocation.prose_strict is None) == author:
        raise Refusal(path, "an author-file check, and only it, states junk and proseStrict")


class InputRole(Enum):
    MANUSCRIPT = "manuscript"      # M: the heading and proof text
    SOURCE = "source"              # F: the author file
    PAGE = "page"                  # engine: the statement page
    REGISTRATION = "registration"  # engine: the pinned book registration
    PROOF = "proof"                # engine: proof text
    EXPORT = "export"              # engine: the kernel export


_ENGINE_OPERANDS: Final = {
    InvocationKind.EXPORT: (InputRole.PAGE, InputRole.EXPORT),
    InvocationKind.PROOF_TEXT: (InputRole.PAGE, InputRole.PROOF),
}
_ENGINE_INPUT_KIND: Final = {
    "statement": InputRole.PAGE, "export": InputRole.EXPORT, "proof text": InputRole.PROOF,
}


@dataclass(frozen=True)
class Input:
    """One input as staged for the side. `sha256` is the adapter's own digest of the staged
    bytes; `observed` is the digest the reader itself reports having read, or None when it
    reports none. A digest a process did not observe is never filled in."""
    role: InputRole
    path: str
    sha256: str
    observed: str | None


@dataclass(frozen=True)
class EngineNative:
    """The untouched executable's run on the same staged bytes: its final record exactly as it
    printed it (Definition 8.3), and its exit status. Build one with `read_engine_native`,
    which derives the shared outcome and stages from the record, and the diagnostic code of
    the cause when it is a known one."""
    record: dict[str, JSON]
    exit_code: int
    outcome: Outcome
    stages: tuple[Stage, ...]
    cause_code: str | None
    observed_inputs: Mapping[InputRole, str | None]


@dataclass(frozen=True)
class ArtaLeanNative:
    """Arta Lean's `check --json` record exactly as it printed it, with its exit status; its
    scope and qualifications stay here beside the shared reading. Build one with
    `read_arta_lean_native`, which derives the shared outcome and stages from the record."""
    record: dict[str, JSON]
    exit_code: int
    outcome: Outcome
    stages: tuple[Stage, ...]


type Native = EngineNative | ArtaLeanNative


@dataclass(frozen=True)
class ObserverEvidence:
    """The instrumented engine's final record, exit status, and staged operand digests."""
    run: EngineNative
    input_digests: Mapping[InputRole, str]


@dataclass(frozen=True)
class Record:
    schema: str
    side: Side
    invocation: Invocation
    pin: str
    case: str
    theorem: str          # the selected theorem; F gives one record per theorem
    inputs: tuple[Input, ...]
    diagnostics: tuple[Diagnostic, ...]
    statement: Statement | None
    proof: tuple[Sentence, ...] | None
    native: Native
    observer_evidence: ObserverEvidence | None

    # An adapter never states the outcome or stages: they are what the side's own record says.
    @property
    def outcome(self) -> Outcome:
        return self.native.outcome

    @property
    def stages(self) -> tuple[Stage, ...]:
        return self.native.stages


# ---------------------------------------------------------------------------
# Native records: each side's own record, read once, with the shared outcome and stages it
# states. These are the only place a native record's meaning is decided.

# Arta Lean's stage names in the order it runs them (ArtaMain.lean, ArtaCli.lean). Its JSON
# object sorts its keys, so the order is known here, not read. An indexed check names its
# interface stage only when the interface failed or the check could not start.
ARTA_LEAN_STAGES: Final[Mapping[str, tuple[str, ...]]] = {
    "M": ("selection", "parse", "heading", "interface", "produce", "kernel",
          "independent core check", "surface check"),
    "F": ("frontend", "validation", "scope"),
}
_ARTA_LEAN_OPTIONAL_STAGES: Final = frozenset({"interface"})
_ARTA_LEAN_STATUS: Final[Mapping[str, StageStatus]] = {
    "passed": StageStatus.COMPLETED, "failed": StageStatus.STOPPED,
    "unreached": StageStatus.UNREACHED, "unchecked": StageStatus.UNCHECKED,
}
_ARTA_LEAN_EXIT: Final[Mapping[Outcome, int]] = {
    Outcome.ACCEPTED: 0, Outcome.DEFECTIVE: 1, Outcome.UNSUPPORTED: 2, Outcome.INCONCLUSIVE: 3,
}
_ARTA_LEAN_KEYS: Final = ("schemaVersion", "track", "trust", "mode", "scope", "target", "stages",
                          "qualifications", "reasons", "status", "summary")
# An author file's record from v0.4.3 on adds the external chunks it imports (null when the check
# ended before listing them). A book that has any says so in its scope, and an accepted one has the
# whole disclosure: a refused one has none, since the checks it names may not have run. Older
# records have none of these fields, and the schema version is the same.
_EXTERNAL_CHUNKS_KEY: Final = "externalChunks"
_BOOK_SCOPE: Final = "book"
_EXTERNAL_CHUNKS_SCOPE: Final = "book (external chunks)"
# What the records of each mode can say of their scope: whether an indexed check found its target, and
# what an author file is. A check that reached no verdict says so in either mode.
_ARTA_LEAN_SCOPES: Final[Mapping[str, frozenset[str]]] = {
    "M": frozenset({"selected theorem only", "no target selected", "no verdict"}),
    "F": frozenset({_BOOK_SCOPE, _EXTERNAL_CHUNKS_SCOPE, "chunk, scope unchecked",
                    "external chunk, scope unchecked", "scope unchecked", "no verdict"}),
}
_EXTERNAL_DISCLOSURE: Final[Mapping[str, Codec[object]]] = {
    "externalChunkChecking": erase(STRING), "externalChunkWarning": erase(STRING),
    "externalChunkBoundary": erase(STRING), "externalChunkChecksStopped": erase(list_of(STRING)),
    "externalChunkChecksRun": erase(list_of(STRING)),
}
_REASON_KEYS: Final = ("code", "message", "span")


@dataclass(frozen=True)
class NativeSpan:
    line: int
    end_line: int


@dataclass(frozen=True)
class OptOut:
    """A check that the file switches off or waives, in its words, or that its project does."""
    text: str
    span: NativeSpan | None


@dataclass(frozen=True)
class CitedResult:
    name: str
    source: str
    item: str
    notion: bool


@dataclass(frozen=True)
class ProvedCitation:
    cited: CitedResult
    proved_by: str


@dataclass(frozen=True)
class Standing:
    """What one theorem of an accepted author file rests on besides its own proof."""
    declaration: str
    cited: tuple[CitedResult, ...]
    conjectures: tuple[str, ...]
    conjectures_within: tuple[str, ...]
    proved_citations: tuple[ProvedCitation, ...]
    chunk_theorems: tuple[str, ...]
    external_chunk_theorems: tuple[str, ...]


_CITED_RESULT: Final = struct(CitedResult, name=erase(STRING), source=erase(STRING), item=erase(STRING),
                              notion=erase(BOOL))
# Fields that schema version 1 gained. A record has all of them or, if an older checker wrote it,
# none. A check that stopped before it could tell gives null.
_ARTA_LEAN_ADDED: Final[Mapping[str, Codec[object]]] = {
    "optOuts": erase(optional(list_of(struct(
        OptOut, text=erase(STRING),
        span=erase(optional(struct(NativeSpan, line=erase(NAT), end_line=erase(NAT)))))))),
    "standings": erase(optional(list_of(struct(
        Standing, declaration=erase(STRING), cited=erase(list_of(_CITED_RESULT)),
        conjectures=erase(list_of(STRING)), conjectures_within=erase(list_of(STRING)),
        proved_citations=erase(list_of(struct(ProvedCitation, cited=erase(_CITED_RESULT),
                                              proved_by=erase(STRING)))),
        chunk_theorems=erase(list_of(STRING)), external_chunk_theorems=erase(list_of(STRING)))))),
}


def _native_string(record: Mapping[str, JSON], key: str, path: str) -> str:
    value = record.get(key)
    if not isinstance(value, str):
        raise Refusal(f"{path}.{key}", f"expected a string, found {describe(value)}")
    return value


def read_arta_lean_native(record: dict[str, JSON], exit_code: int, path: str = "$") -> ArtaLeanNative:
    """Recognize Arta Lean's `check --json` record (schema version 1) whole, and derive the
    outcome and stages it states. Validation and scope report their own results after the
    frontend, so both may fail."""
    path = f"{path}.record"
    of_author_file = record.get("mode") == "F"
    rests_on_chunks = of_author_file and record.get("scope") == _EXTERNAL_CHUNKS_SCOPE
    lists_chunks = rests_on_chunks or (of_author_file and _EXTERNAL_CHUNKS_KEY in record)
    discloses = rests_on_chunks and record.get("status") == Outcome.ACCEPTED.value
    added = _ARTA_LEAN_ADDED if any(key in record for key in _ARTA_LEAN_ADDED) else {}
    fields_of(record, path, (*_ARTA_LEAN_KEYS, *added, *((_EXTERNAL_CHUNKS_KEY,) if lists_chunks else ()),
                             *(_EXTERNAL_DISCLOSURE if discloses else ())))
    for key, codec in added.items():
        codec.parse(record[key], f"{path}.{key}")
    if record["schemaVersion"] != 1 or record["track"] != "arta-lean":
        raise Refusal(path, "expected Arta Lean's schema version 1 record")
    for key in ("trust", "scope", "target", "summary"):
        _native_string(record, key, path)
    mode = _native_string(record, "mode", path)
    if mode not in ARTA_LEAN_STAGES:
        raise Refusal(f"{path}.mode", f"unknown mode {mode!r}")
    if record["scope"] not in _ARTA_LEAN_SCOPES[mode]:
        raise Refusal(f"{path}.scope", f"mode {mode} has no scope {record['scope']!r}")
    list_of(STRING).parse(record["qualifications"], f"{path}.qualifications")
    if lists_chunks and record[_EXTERNAL_CHUNKS_KEY] is not None:
        list_of(STRING).parse(record[_EXTERNAL_CHUNKS_KEY], f"{path}.{_EXTERNAL_CHUNKS_KEY}")
    if rests_on_chunks and not record[_EXTERNAL_CHUNKS_KEY]:
        raise Refusal(f"{path}.{_EXTERNAL_CHUNKS_KEY}",
                      "a book that rests on external chunks names no external chunk")
    if record["scope"] == _BOOK_SCOPE and record.get(_EXTERNAL_CHUNKS_KEY):
        raise Refusal(f"{path}.scope", "the book imports external chunks, and its scope does not say so")
    if discloses:
        for key, codec in _EXTERNAL_DISCLOSURE.items():
            codec.parse(record[key], f"{path}.{key}")
    reasons = record["reasons"]
    if not isinstance(reasons, list):
        raise Refusal(f"{path}.reasons", f"expected an array, found {describe(reasons)}")
    for index, reason in enumerate(reasons):
        here = f"{path}.reasons[{index}]"
        fields_of(reason, here, _REASON_KEYS)
        _native_string(cast(dict[str, JSON], reason), "code", here)
        _native_string(cast(dict[str, JSON], reason), "message", here)
        span = cast(dict[str, JSON], reason)["span"]
        if span is not None:
            fields_of(span, f"{here}.span", ("line", "endLine"))
            NAT.parse(cast(dict[str, JSON], span)["line"], f"{here}.span.line")
            NAT.parse(cast(dict[str, JSON], span)["endLine"], f"{here}.span.endLine")
    status = _native_string(record, "status", path)
    outcome = next((o for o in Outcome if o.value == status), None)
    if outcome is None:
        raise Refusal(f"{path}.status", f"unknown status {status!r}")
    if exit_code != _ARTA_LEAN_EXIT[outcome]:
        raise Refusal(f"{path}.status", f"a {status} check exits {_ARTA_LEAN_EXIT[outcome]}, not {exit_code}")
    stages = record["stages"]
    if not isinstance(stages, dict):
        raise Refusal(f"{path}.stages", f"expected an object, found {describe(stages)}")
    order = ARTA_LEAN_STAGES[mode]
    unknown = sorted(set(stages) - set(order))
    if unknown:
        raise Refusal(f"{path}.stages", f"{mode} has no stage {unknown[0]!r}")
    missing = [name for name in order if name not in stages and name not in _ARTA_LEAN_OPTIONAL_STAGES]
    if missing:
        raise Refusal(f"{path}.stages", f"missing stage {missing[0]!r}")
    shared = []
    for name in (name for name in order if name in stages):
        status_text = stages[name]
        if not isinstance(status_text, str) or status_text not in _ARTA_LEAN_STATUS:
            raise Refusal(f"{path}.stages.{name}", f"unknown stage status {describe(status_text)}")
        shared.append(Stage(name, _ARTA_LEAN_STATUS[status_text]))
    return ArtaLeanNative(record, exit_code, outcome, tuple(shared))


# The engine's v0.3.0 final record (engine/runtime/final-record.schema.json): its required
# fields, its stage names, and the exit status of each verdict.
_ENGINE_KEYS: Final = frozenset({
    "verdict", "exitCode", "stage", "cause", "occurrence", "target", "requestedTier",
    "achievedTier", "statementBook", "assumedImports", "conjectures", "holes", "inputs",
    "challengeObservedSha256", "solution_export", "kernel", "Arta rules", "pages", "installation",
})
ENGINE_STAGES: Final = frozenset({
    "arguments", "installation", "statement input", "statement shaping", "target", "challenge",
    "statement display", "proof input", "proof text", "kernel", "statement page",
    "unconditional replay", "driver",
})
_ENGINE_ACCEPTED: Final = frozenset({
    "accepted", "accepted, relative to these holes", "accepted (statement book)",
    "accepted (modular), pending replay",
})
# An accepted record names no stage; what it shows completed is the kernel's replay and the
# statement page's publication.
_ENGINE_ACCEPTED_STAGES: Final = (Stage("kernel", StageStatus.COMPLETED),
                                  Stage("statement page", StageStatus.COMPLETED))
_ENGINE_AFTER_PROOF_READ: Final = frozenset({
    None, "proof text", "kernel", "statement page", "unconditional replay",
})
_ENGINE_AFTER_PAGE_READ: Final = _ENGINE_AFTER_PROOF_READ | {
    "statement shaping", "target", "challenge", "statement display", "proof input",
}


@dataclass(frozen=True)
class EngineCause:
    """A known cause of a v0.3.0 refusal or no verdict, which its record states only as text.
    A no verdict with a known unsupported cause is Unsupported; every other no verdict is
    Inconclusive, and a refusal stays Defective (the plan's section 2.3 outcome table)."""
    verdict: str
    stage: str
    cause_prefix: str
    outcome: Outcome
    code: str


_OBSERVER_HEADING_CAUSE: Final = "unsupported-heading-conclusion"
ENGINE_CAUSES: Final = (
    EngineCause("no verdict", "statement shaping", "unavailable standing noun: ",
                Outcome.UNSUPPORTED, "unavailable-standing-noun"),
    EngineCause("no verdict", "statement shaping", "heading requires a supported conclusion",
                Outcome.UNSUPPORTED, _OBSERVER_HEADING_CAUSE),
    EngineCause("refused", "statement shaping", "no leading row for ",
                Outcome.DEFECTIVE, "malformed-formula"),
)
KNOWN_ENGINE_CODES: Final = frozenset(cause.code for cause in ENGINE_CAUSES)


def engine_stage_code(stage: str) -> str:
    """Fallback wire diagnostic code owned by the contract for stops outside ENGINE_CAUSES."""
    return "engine-" + stage.replace(" ", "-")


def _read_engine_inputs(value: JSON, stage: str | None, path: str, *, selected_target: bool
                       ) -> Mapping[InputRole, str | None]:
    """Decode the two native operand slots and validate any supporting file evidence."""
    if not isinstance(value, list):
        raise Refusal(path, "expected a list of native inputs")
    if len(value) < 2:
        raise Refusal(path, "expected statement and export or proof text slots")
    observed: dict[InputRole, str | None] = {}
    for index, item in enumerate(value):
        here = f"{path}[{index}]"
        if item is None and index < 2:
            continue
        fields = fields_of(item, here, ("file", "kind", "observedSha256"))
        STRING.parse(fields["file"], f"{here}.file")
        kind = STRING.parse(fields["kind"], f"{here}.kind")
        digest = optional(SHA256).parse(fields["observedSha256"], f"{here}.observedSha256")
        role = _ENGINE_INPUT_KIND.get(kind)
        if index == 0 and role is not InputRole.PAGE:
            raise Refusal(f"{here}.kind", "expected a statement input")
        if index == 1 and role not in (InputRole.EXPORT, InputRole.PROOF):
            raise Refusal(f"{here}.kind", "expected an export or proof text input")
        if index > 1:
            if role is not None or digest is None:
                raise Refusal(here, "expected a supporting file with an observed digest")
        elif role is not None:
            observed[role] = digest
    # Installation can also fail while loading the selected target's challenge.
    if (stage in _ENGINE_AFTER_PAGE_READ or selected_target) and observed.get(InputRole.PAGE) is None:
        raise Refusal(f"{path}[0]", "a run past statement input requires an observed page digest")
    if stage in _ENGINE_AFTER_PROOF_READ:
        if len(observed) != 2:
            raise Refusal(f"{path}[1]", "a run past proof input requires an export or proof text input")
        operand = next(role for role in observed if role is not InputRole.PAGE)
        if observed[operand] is None:
            raise Refusal(f"{path}[1]", f"a run past proof input requires an observed {operand.value} digest")
    return MappingProxyType(observed)


def read_engine_native(record: dict[str, JSON], exit_code: int, path: str = "$") -> EngineNative:
    """Recognize the engine's final record and derive the outcome and stages it states: a
    refusal or no verdict stops in its one named stage, and an acceptance has replayed the
    kernel and published its pages. A refusal is Defective, a no verdict is Inconclusive
    unless ENGINE_CAUSES names its cause, and a known cause gives its diagnostic code."""
    path = f"{path}.record"
    missing = sorted(_ENGINE_KEYS - set(record))
    if missing:
        raise Refusal(path, f"missing field {missing[0]!r}")
    verdict = _native_string(record, "verdict", path)
    if INT.parse(record["exitCode"], f"{path}.exitCode") != exit_code:
        raise Refusal(f"{path}.exitCode", f"differs from the process's exit status {exit_code}")
    if verdict in _ENGINE_ACCEPTED:
        outcome, expected_exit = Outcome.ACCEPTED, 0
    elif verdict == "refused":
        outcome, expected_exit = Outcome.DEFECTIVE, 1
    elif verdict == "no verdict":
        outcome, expected_exit = Outcome.INCONCLUSIVE, 2
    else:
        raise Refusal(f"{path}.verdict", f"unknown verdict {verdict!r}")
    if exit_code != expected_exit:
        raise Refusal(f"{path}.exitCode", f"{verdict!r} exits {expected_exit}, not {exit_code}")
    stage = record["stage"]
    if outcome is Outcome.ACCEPTED:
        if stage is not None:
            raise Refusal(f"{path}.stage", "an accepted record names no stage")
    elif not isinstance(stage, str) or stage not in ENGINE_STAGES:
        raise Refusal(f"{path}.stage", f"a {verdict} record names one of the engine's stages")
    if stage != "arguments" and not isinstance(record["installation"], dict):
        raise Refusal(f"{path}.installation", "an installation object is required after arguments")
    target = optional(STRING).parse(record["target"], f"{path}.target")
    observed = _read_engine_inputs(record["inputs"], stage, f"{path}.inputs", selected_target=target is not None)
    if stage is None:
        if record["kernel"] != "accepted" or not isinstance(record["pages"], dict):
            raise Refusal(path, "an accepted record has replayed the kernel and published its pages")
        return EngineNative(record, exit_code, outcome, _ENGINE_ACCEPTED_STAGES, None, observed)
    cause = record["cause"]
    known = [entry for entry in ENGINE_CAUSES if entry.verdict == verdict and entry.stage == stage
             and isinstance(cause, str) and cause.startswith(entry.cause_prefix)]
    code = known[0].code if known else engine_stage_code(stage)
    if known:
        outcome = known[0].outcome
    return EngineNative(record, exit_code, outcome, (Stage(stage, StageStatus.STOPPED),), code, observed)


# ---------------------------------------------------------------------------
# Codecs: one per type, for both directions.
def _parse_level(value: JSON, path: str) -> Level:
    if value == "zero":
        return LevelZero()
    tag, payload = tagged(value, path)
    inner = f"{path}.{tag}"
    match tag:
        case "succ":
            return LevelSucc(_parse_level(payload, inner))
        case "max" | "imax":
            left, right = pair(payload, inner, 2)
            parts = (_parse_level(left, f"{inner}[0]"), _parse_level(right, f"{inner}[1]"))
            return LevelMax(*parts) if tag == "max" else LevelIMax(*parts)
        case "param":
            return LevelParam(parse_nat(payload, inner))
    raise Refusal(path, f"unknown level variant {tag!r}")


def _render_level(level: Level) -> JSON:
    match level:
        case LevelZero():
            return "zero"
        case LevelSucc(of):
            return {"succ": _render_level(of)}
        case LevelMax(left, right):
            return {"max": [_render_level(left), _render_level(right)]}
        case LevelIMax(left, right):
            return {"imax": [_render_level(left), _render_level(right)]}
        case LevelParam(index):
            return {"param": index}


LEVEL: Final[Codec[Level]] = Codec(_parse_level, _render_level)


def _parse_term[P: PatternLeaf](value: JSON, path: str,
                   parse_leaf: Callable[[str, JSON, str, str], P]) -> TermTree[P]:
    if isinstance(value, dict) and "const" in value:
        document = fields_of(value, path, ["const", "levels"])
        return Const(NAME.parse(document["const"], f"{path}.const"),
                     list_of(LEVEL).parse(document["levels"], f"{path}.levels"))
    tag, payload = tagged(value, path)
    inner = f"{path}.{tag}"
    match tag:
        case "bound":
            return Bound(parse_nat(payload, inner))
        case "local":
            return Local(IDENT.parse(payload, inner))
        case "sort":
            return Sort(_parse_level(payload, inner))
        case "app":
            if not isinstance(payload, list) or len(payload) < 2:
                raise Refusal(inner, "expected a head and at least one argument")
            head = _parse_term(payload[0], f"{inner}[0]", parse_leaf)
            if isinstance(head, App):
                raise Refusal(f"{inner}[0]", "the head of an application is never an application")
            return App(head, tuple(_parse_arg(argument, f"{inner}[{index}]", parse_leaf)
                                   for index, argument in enumerate(payload[1:], start=1)))
        case "pi" | "lam":
            domain, body = pair(payload, inner, 2)
            parts = (_parse_term(domain, f"{inner}[0]", parse_leaf),
                     _parse_term(body, f"{inner}[1]", parse_leaf))
            return Pi(*parts) if tag == "pi" else Lam(*parts)
        case "let":
            type_, value_, body = pair(payload, inner, 3)
            return LetIn(_parse_term(type_, f"{inner}[0]", parse_leaf),
                         _parse_term(value_, f"{inner}[1]", parse_leaf),
                         _parse_term(body, f"{inner}[2]", parse_leaf))
        case "nat":
            digits = pattern(r"0|[1-9][0-9]*", "a decimal numeral").parse(payload, inner)
            return NatLit(int(digits))
        case "str":
            return StrLit(parse_string(payload, inner))
    return parse_leaf(tag, payload, path, inner)


def _parse_arg[P: PatternLeaf](value: JSON, path: str,
                  parse_leaf: Callable[[str, JSON, str, str], P]) -> Arg[P]:
    if isinstance(value, dict) and len(value) == 1 and ("imp" in value or "inst" in value):
        ((tag, payload),) = value.items()
        inner = _parse_term(payload, f"{path}.{tag}", parse_leaf)
        return Implicit(inner) if tag == "imp" else Instance(inner)
    return _parse_term(value, path, parse_leaf)


def _render_arg[P: PatternLeaf](arg: Arg[P], render_leaf: Callable[[P], JSON]) -> JSON:
    match arg:
        case Implicit(term):
            return {"imp": _render_term(term, render_leaf)}
        case Instance(term):
            return {"inst": _render_term(term, render_leaf)}
        case _:
            return _render_term(arg, render_leaf)


def _render_term[P: PatternLeaf](term: TermTree[P], render_leaf: Callable[[P], JSON]) -> JSON:
    match term:
        case Bound(index):
            return {"bound": index}
        case Local(binder):
            return {"local": binder}
        case Const(name, levels):
            return {"const": name, "levels": [_render_level(level) for level in levels]}
        case Sort(level):
            return {"sort": _render_level(level)}
        case App(head, args):
            return {"app": [_render_term(head, render_leaf),
                            *(_render_arg(argument, render_leaf) for argument in args)]}
        case Pi(domain, body):
            return {"pi": [_render_term(domain, render_leaf), _render_term(body, render_leaf)]}
        case Lam(domain, body):
            return {"lam": [_render_term(domain, render_leaf), _render_term(body, render_leaf)]}
        case LetIn(type_, value, body):
            return {"let": [_render_term(type_, render_leaf), _render_term(value, render_leaf),
                            _render_term(body, render_leaf)]}
        case NatLit(value):
            return {"nat": str(value)}
        case StrLit(value):
            return {"str": value}
        case _:
            return render_leaf(term)


def _unknown_term(tag: str, payload: JSON, path: str, inner: str) -> Never:
    raise Refusal(path, f"unknown term variant {tag!r}")


def _no_leaf(leaf: Never) -> JSON:
    raise AssertionError("a reader's term contains an expectation")


def _parse_pattern(tag: str, payload: JSON, path: str, inner: str) -> PatternLeaf:
    match tag:
        case "read":
            return Read(SPAN.parse(payload, inner))
        case "any":
            if payload is not None:
                raise Refusal(inner, "expected null")
            return AnyTerm()
    return _unknown_term(tag, payload, path, inner)


def _render_pattern(leaf: PatternLeaf) -> JSON:
    match leaf:
        case Read(span):
            return {"read": SPAN.render(span)}
        case AnyTerm():
            return {"any": None}


TERM: Final[Codec[Term]] = Codec(lambda value, path: _parse_term(value, path, _unknown_term),
                               lambda term: _render_term(term, _no_leaf))
TERM_PATTERN: Final[Codec[TermPattern]] = Codec(
    lambda value, path: _parse_term(value, path, _parse_pattern),
    lambda term: _render_term(term, _render_pattern))


def _parse_span(value: JSON, path: str) -> Span:
    document = fields_of(value, path, ["start", "end"])
    start = parse_nat(document["start"], f"{path}.start")
    end = parse_nat(document["end"], f"{path}.end")
    if end < start:
        raise Refusal(path, "a span ends before it starts")
    return Span(start, end)


SPAN: Final[Codec[Span]] = Codec(_parse_span, lambda span: {"start": span.start, "end": span.end})


def _parse_target(value: JSON, path: str) -> Target:
    tag, payload = tagged(value, path)
    match tag:
        case "local":
            return LocalTarget(IDENT.parse(payload, f"{path}.local"))
        case "global":
            return GlobalTarget(NAME.parse(payload, f"{path}.global"))
    raise Refusal(path, f"unknown target variant {tag!r}")


def _render_target(target: Target) -> JSON:
    match target:
        case LocalTarget(binder):
            return {"local": binder}
        case GlobalTarget(name):
            return {"global": name}


TARGET: Final[Codec[Target]] = Codec(_parse_target, _render_target)

_SIMPLE_JUSTIFICATIONS: Final[Mapping[str, Justification]] = {
    "term": TermJustification(), "application": ApplicationJustification(),
    "tuple": TupleJustification(),
}


def _parse_justification[P: PatternLeaf](value: JSON, path: str,
                            term: Codec[TermTree[P]]) -> Justification[P]:
    if isinstance(value, str) and value in _SIMPLE_JUSTIFICATIONS:
        return _SIMPLE_JUSTIFICATIONS[value]
    tag, payload = tagged(value, path)
    match tag:
        case "closer":
            return CloserJustification(NAME.parse(payload, f"{path}.closer"))
        case "supplied":
            return SuppliedJustification(term.parse(payload, f"{path}.supplied"))
        case "block":
            return BlockJustification(parse_nat(payload, f"{path}.block"))
        case "tactic":
            return TacticJustification(_parse_span(payload, f"{path}.tactic"))
    raise Refusal(path, f"unknown justification {tag!r}")


def _render_justification[P: PatternLeaf](justification: Justification[P], term_codec: Codec[TermTree[P]]) -> JSON:
    match justification:
        case TermJustification():
            return "term"
        case ApplicationJustification():
            return "application"
        case TupleJustification():
            return "tuple"
        case CloserJustification(name):
            return {"closer": name}
        case SuppliedJustification(term):
            return {"supplied": term_codec.render(term)}
        case BlockJustification(child):
            return {"block": child}
        case TacticJustification(span):
            return {"tactic": {"start": span.start, "end": span.end}}


def _parse_form(value: JSON, path: str) -> Form:
    if isinstance(value, dict) and "section" in value:
        document = fields_of(value, path, ["section", "row"])
        section = pattern(r"[1-9][0-9]*\.[1-9][0-9]*", "a Chapter 6 section such as 6.7").parse(
            document["section"], f"{path}.section")
        row = parse_nat(document["row"], f"{path}.row")
        if row == 0:
            raise Refusal(f"{path}.row", "rows are counted from 1")
        return DerivedForm(section, row)
    tag, payload = tagged(value, path)
    match tag:
        case "core":
            return CoreForm(enum_of(CoreRule).parse(payload, f"{path}.core"))
        case "extension":
            return ExtensionForm(NAME.parse(payload, f"{path}.extension"))
    raise Refusal(path, f"unknown form variant {tag!r}")


def _render_form(form: Form) -> JSON:
    match form:
        case DerivedForm(section, row):
            return {"section": section, "row": row}
        case CoreForm(rule):
            return {"core": rule.value}
        case ExtensionForm(name):
            return {"extension": name}


FORM: Final[Codec[Form]] = Codec(_parse_form, _render_form)


REFERENCE: Final[Codec[Reference]] = struct(
    Reference, span=erase(SPAN), kind=erase(enum_of(ReferenceKind)), target=erase(TARGET))
REASON: Final[Codec[Reason]] = struct(
    Reason, hence=erase(BOOL), facts=erase(list_of(IDENT)), definitions=erase(list_of(IDENT)),
    results=erase(list_of(NAME)))


def _reading_codecs[P: PatternLeaf](term: Codec[TermTree[P]]) -> tuple[
        Codec[Statement[P]], Codec[Sentence[P]], Codec[tuple[Sentence[P], ...]], Codec[Child[P]]]:
    """Use the same record grammar for observed terms and expected term patterns."""
    binder: Codec[Binder[P]] = struct(
        Binder, id=erase(IDENT), name=erase(optional(NAME)), kind=erase(enum_of(BinderKind)),
        type=erase(term), value=erase(optional(term)), equation_for=erase(optional(IDENT)),
        visibility=erase(enum_of(Visibility)), reachable_by_name=erase(BOOL))
    binders = list_of(binder)
    reading_scope: Codec[ReadingScope[P]] = struct(
        ReadingScope, witness=erase(optional(IDENT)), binders=erase(binders))
    reading: Codec[Reading[P]] = struct(
        Reading, span=erase(SPAN), mode=erase(enum_of(ReadingMode)),
        expected=erase(optional(term)), term=erase(term), scope=erase(reading_scope))
    readings = list_of(reading)
    justification: Codec[Justification[P]] = Codec(
        lambda value, path: _parse_justification(value, path, term),
        lambda value: _render_justification(value, term))
    obligation: Codec[Obligation[P]] = struct(
        Obligation, span=erase(SPAN), formula=erase(term), reason=erase(REASON),
        justification=erase(justification), required=erase(list_of(TARGET)),
        uses=erase(list_of(TARGET)))

    def parse_body(value: JSON, path: str) -> tuple[Sentence[P], ...]:
        body = body_codec.parse(value, path)
        last_index: dict[tuple[Span, Form], int] = {}
        for index, sentence in enumerate(body):
            key = (sentence.span, sentence.form)
            if sentence.expansion_index <= last_index.get(key, -1):
                raise Refusal(f"{path}[{index}].expansionIndex",
                              "expansion indices must be strictly increasing for the same span and form")
            last_index[key] = sentence.expansion_index
        return body

    proof_body = Codec(parse_body, lambda body: body_codec.render(body))
    child: Codec[Child[P]] = struct(
        Child, kind=erase(enum_of(ChildKind)), name=erase(optional(NAME)),
        introduces=erase(binders), body_span=erase(SPAN), body=erase(proof_body))
    sentence: Codec[Sentence[P]] = struct(
        Sentence, span=erase(SPAN), head_span=erase(SPAN), form=erase(FORM), expansion_index=erase(NAT),
        rule=erase(optional(enum_of(CoreRule))), goal_in=erase(term), readings=erase(readings),
        introduces=erase(binders), witness=erase(optional(term)), references=erase(list_of(REFERENCE)),
        obligation=erase(optional(obligation)), children=erase(list_of(child)))
    body_codec = list_of(sentence)
    statement: Codec[Statement[P]] = struct(
        Statement, span=erase(SPAN), readings=erase(readings),
        binders=erase(binders), conclusion=erase(term))
    return statement, sentence, proof_body, child


STATEMENT, SENTENCE, PROOF_BODY, CHILD = _reading_codecs(TERM)
_PATTERN_CODECS: Final[tuple[Codec[Statement[PatternLeaf]], Codec[Sentence[PatternLeaf]],
                             Codec[tuple[Sentence[PatternLeaf], ...]], Codec[Child[PatternLeaf]]]
                       ] = _reading_codecs(TERM_PATTERN)
STATEMENT_PATTERN, SENTENCE_PATTERN, PROOF_PATTERN, CHILD_PATTERN = _PATTERN_CODECS
STAGE: Final[Codec[Stage]] = struct(Stage, name=erase(NAME), status=erase(enum_of(StageStatus)))
_DIAGNOSTIC: Final[Codec[Diagnostic]] = struct(
    Diagnostic, stage=erase(optional(NAME)), code=erase(NAME), span=erase(optional(SPAN)),
    span_source=erase(optional(enum_of(SpanSource))))


def _parse_diagnostic(value: JSON, path: str) -> Diagnostic:
    diagnostic = _DIAGNOSTIC.parse(value, path)
    if (diagnostic.span is None) != (diagnostic.span_source is None):
        raise Refusal(f"{path}.spanSource", "a span and its source must be given together")
    return diagnostic


DIAGNOSTIC: Final[Codec[Diagnostic]] = Codec(_parse_diagnostic, _DIAGNOSTIC.render)
INPUT: Final[Codec[Input]] = struct(
    Input, role=erase(enum_of(InputRole)), path=erase(RELATIVE_PATH), sha256=erase(SHA256),
    observed=erase(optional(SHA256)))
def _parse_native(value: JSON, path: str) -> Native:
    tag, payload = tagged(value, path)
    inner = f"{path}.{tag}"
    if tag not in ("engine", "artaLean"):
        raise Refusal(path, f"unknown native variant {tag!r}")
    payload = fields_of(payload, inner, ("record", "exitCode"))
    record = JSON_OBJECT.parse(payload["record"], f"{inner}.record")
    exit_code = INT.parse(payload["exitCode"], f"{inner}.exitCode")
    if tag == "engine":
        return read_engine_native(record, exit_code, inner)
    return read_arta_lean_native(record, exit_code, inner)


def _render_native(native: Native) -> JSON:
    tag = "engine" if isinstance(native, EngineNative) else "artaLean"
    return {tag: {"record": copy.deepcopy(native.record), "exitCode": native.exit_code}}


def _parse_observer_evidence(value: JSON, path: str) -> ObserverEvidence:
    fields = fields_of(value, path, ("record", "exitCode", "inputDigests"))
    native = JSON_OBJECT.parse(fields["record"], f"{path}.record")
    exit_code = INT.parse(fields["exitCode"], f"{path}.exitCode")
    digest_path = f"{path}.inputDigests"
    digests = {
        enum_of(InputRole).parse(key, digest_path): SHA256.parse(digest, f"{digest_path}.{key}")
        for key, digest in JSON_OBJECT.parse(fields["inputDigests"], digest_path).items()
    }
    return ObserverEvidence(read_engine_native(native, exit_code, path), MappingProxyType(digests))


def _render_observer_evidence(evidence: ObserverEvidence) -> JSON:
    return {"record": JSON_OBJECT.render(evidence.run.record), "exitCode": evidence.run.exit_code,
            "inputDigests": {role.value: digest for role, digest in evidence.input_digests.items()}}


OBSERVER_EVIDENCE: Final = Codec(_parse_observer_evidence, _render_observer_evidence)
NATIVE: Final[Codec[Native]] = Codec(_parse_native, _render_native)
INVOCATION: Final[Codec[Invocation]] = struct(
    Invocation, kind=erase(enum_of(InvocationKind)), junk=erase(optional(enum_of(Junk))),
    prose_strict=erase(optional(BOOL)))
RECORD: Final[Codec[Record]] = struct(
    Record, schema=erase(STRING), side=erase(enum_of(Side)), invocation=erase(INVOCATION),
    pin=erase(SHA256), case=erase(IDENT), theorem=erase(NAME), inputs=erase(list_of(INPUT)),
    diagnostics=erase(list_of(DIAGNOSTIC)), statement=erase(optional(STATEMENT)),
    proof=erase(optional(PROOF_BODY)), native=erase(NATIVE),
    observer_evidence=erase(optional(OBSERVER_EVIDENCE)))


# ---------------------------------------------------------------------------
# Whole-record invariants

def sentences[P: PatternLeaf](body: Sequence[Sentence[P]], path: str = "$.proof"
                             ) -> Iterator[tuple[str, Sentence[P]]]:
    """Every sentence in pre-order, with its JSON path."""
    for index, sentence in enumerate(body):
        here = f"{path}[{index}]"
        yield here, sentence
        for child_index, child in enumerate(sentence.children):
            yield from sentences(child.body, f"{here}.children[{child_index}].body")


def unwrap(arg: Arg) -> Term:
    """The term an argument supplies, whatever its position."""
    return arg.term if isinstance(arg, (Implicit, Instance)) else arg


def _term_locals(term: Term, depth: int, path: str) -> Iterator[str]:
    """The binder identities a term refers to; refuses a dangling de Bruijn index."""
    stack: list[tuple[Term, int]] = [(term, depth)]
    while stack:
        current, under = stack.pop()
        match current:
            case Bound(index):
                if index >= under:
                    raise Refusal(path, f"bound variable {index} escapes its {under} binders")
            case Local(binder):
                yield binder
            case Const() | Sort() | NatLit() | StrLit():
                pass
            case App(head, args):
                stack.append((head, under))
                stack.extend((unwrap(argument), under) for argument in args)
            case Pi(domain, body) | Lam(domain, body):
                stack.extend([(domain, under), (body, under + 1)])
            case LetIn(type_, value, body):
                stack.extend([(type_, under), (value, under), (body, under + 1)])


@dataclass(frozen=True)
class _Scope:
    """Lexically visible binders and the identities allocated anywhere in the record."""

    kinds: ChainMap[str, BinderKind]
    by_name: ChainMap[str, str | None]
    reachable_name: ChainMap[str, str | None]
    seen: set[str]

    def child(self) -> _Scope:
        return _Scope(self.kinds.new_child(), self.by_name.new_child(),
                      self.reachable_name.new_child(), self.seen)

    def require(self, binder: str, path: str, kind: BinderKind | None = None) -> None:
        found = self.kinds.get(binder)
        if found is None:
            raise Refusal(path, f"refers to binder {binder!r} before it is introduced")
        if kind is not None and kind is not found:
            raise Refusal(path, f"binder {binder!r} is not a {kind.value}")

    def require_label(self, binder: str, path: str) -> None:
        self.require(binder, path)
        name = self.reachable_name.get(binder)
        if name is None:
            raise Refusal(path, f"label reference targets binder {binder!r} that is not reachable by name")
        if self.by_name.get(name) != binder:
            raise Refusal(path, f"binder {binder!r} is shadowed by name {name!r} in this scope")

    def term(self, term: Term, path: str) -> None:
        for binder in _term_locals(term, 0, path):
            self.require(binder, path)

    def target(self, target: Target, path: str) -> None:
        if isinstance(target, LocalTarget):
            self.require(target.binder, path)

    def bind_name(self, binder: Binder) -> None:
        if binder.name is not None:
            self.by_name[binder.name] = binder.id if binder.reachable_by_name else None
            self.reachable_name[binder.id] = binder.name if binder.reachable_by_name else None
        else:
            self.reachable_name[binder.id] = None

    def visible_names(self) -> dict[str, str]:
        return {name: bid for name, bid in self.by_name.items() if bid is not None}

    def introduce(self, binder: Binder, path: str) -> None:
        if binder.id in self.seen:
            raise Refusal(f"{path}.id", f"binder {binder.id!r} is introduced twice")
        self.term(binder.type, f"{path}.type")
        if (binder.value is None) != (binder.kind is not BinderKind.DEFINITION):
            raise Refusal(f"{path}.value", "a definition, and only a definition, has a value")
        if binder.value is not None:
            self.term(binder.value, f"{path}.value")
        if binder.equation_for is not None:
            if binder.kind is not BinderKind.FACT:
                raise Refusal(f"{path}.equationFor", "only a fact is a definition's equation")
            if self.kinds.get(binder.equation_for) is not BinderKind.DEFINITION:
                raise Refusal(f"{path}.equationFor", "names no earlier definition")
        self.kinds[binder.id] = binder.kind
        self.bind_name(binder)
        self.seen.add(binder.id)


def _initial_scope(record: Record, *, check: bool) -> _Scope:
    scope = _Scope(ChainMap(), ChainMap(), ChainMap(), set())
    if record.statement is not None:
        for index, binder in enumerate(record.statement.binders):
            if check:
                scope.introduce(binder, f"$.statement.binders[{index}]")
            else:
                scope.bind_name(binder)
        if check:
            _check_readings(scope, "$.statement.readings", record.statement.readings)
            scope.term(record.statement.conclusion, "$.statement.conclusion")
    return scope


def names_in_scope(record: Record) -> dict[str, dict[str, str]]:
    """Map each sentence path (as yielded by `sentences`) to the lexical name-to-binder-ID
    lookup active at that sentence's entry.

    Uses the same `_Scope` name update and scope traversal as `parse_record`. An arm or
    inner introduction with the same `name` shadows any enclosing binder of that name only
    within its lexical scope (D §6.1, Renaming); leaving a child restores the enclosing
    mapping. Binders with `name is None` or `reachable_by_name is False` are not reachable
    by name.
    """
    result: dict[str, dict[str, str]] = {}
    scope = _initial_scope(record, check=False)
    if record.proof is not None:
        _walk_scoped_body(
            scope, record.proof, "$.proof", check=False,
            on_sentence=lambda here, active, _sentence: result.__setitem__(here, active.visible_names()),
        )
    return result


_WITH_OBLIGATION: Final = frozenset({CoreRule.HAVE_ARG, CoreRule.HAVE_RESTATE, CoreRule.HAVE_REMARK,
                                     CoreRule.SHOW, CoreRule.SUFFICES, CoreRule.CHOOSE})
_WITHOUT_OBLIGATION: Final = frozenset({CoreRule.LET, CoreRule.SUPPOSE, CoreRule.TAKE,
                                        CoreRule.LET_DEF, CoreRule.SPLIT})
_CHILD_KINDS: Final[Mapping[CoreRule, ChildKind]] = {CoreRule.SPLIT: ChildKind.PART,
                                                      CoreRule.CASES: ChildKind.ARM}


def _check_obligation(scope: _Scope, path: str, obligation: Obligation,
                      children: Sequence[Child]) -> None:
    scope.term(obligation.formula, f"{path}.formula")
    for field, kind, citations in (
        ("facts", BinderKind.FACT, obligation.reason.facts),
        ("definitions", BinderKind.DEFINITION, obligation.reason.definitions),
    ):
        for index, binder in enumerate(citations):
            scope.require(binder, f"{path}.reason.{field}[{index}]", kind)
    for name, targets in (("required", obligation.required), ("uses", obligation.uses)):
        for index, target in enumerate(targets):
            scope.target(target, f"{path}.{name}[{index}]")
    match obligation.justification:
        case SuppliedJustification(term):
            scope.term(term, f"{path}.justification.supplied")
        case BlockJustification(child):
            if child >= len(children) or children[child].kind is not ChildKind.BLOCK:
                raise Refusal(f"{path}.justification", f"child {child} is not a block of this sentence")
        case _:
            pass


def _check_readings(scope: _Scope, path: str, readings: Sequence[Reading],
                    choose_witness: str | None = None) -> None:
    witness_seen = False
    for index, reading in enumerate(readings):
        here = f"{path}[{index}]"
        inside = scope.child()
        if reading.scope.witness is not None:
            # A Choose domain has no expected type. Its property reads at Prop.
            if (reading.scope.witness != choose_witness or reading.mode is not ReadingMode.STATED
                    or reading.expected != Sort(LevelZero())):
                raise Refusal(f"{here}.scope.witness", "only a Choose property can see its witness")
            if witness_seen:
                raise Refusal(f"{here}.scope.witness", "at most one Choose reading can see its witness")
            witness_seen = True
            inside.kinds[reading.scope.witness] = BinderKind.VARIABLE
        for binder_index, binder in enumerate(reading.scope.binders):
            binder_path = f"{here}.scope.binders[{binder_index}]"
            if binder.kind is not BinderKind.VARIABLE:
                raise Refusal(f"{binder_path}.kind", "a reading-local binder is a variable")
            inside.introduce(binder, binder_path)
        if reading.expected is not None:
            inside.term(reading.expected, f"{here}.expected")
        inside.term(reading.term, f"{here}.term")


def authored_regions(body: Sequence[Sentence]) -> Iterator[Span]:
    """The portions owned at this level, before descending into children."""
    for sentence in body:
        yield sentence.head_span
        for child in sentence.children:
            yield child.body_span


def _check_regions(path: str, regions: Iterator[Span], within: Span | None) -> None:
    """Check disjoint regions, tiling the enclosing bytes when supplied."""
    end = within.start if within is not None else 0
    # Cases can lower arms in constructor order, which need not be source order.
    for region in sorted(regions, key=lambda span: (span.start, span.end)):
        if within is not None and not within.start <= region.start <= region.end <= within.end:
            raise Refusal(path, f"authored region [{region.start},{region.end}) lies outside its enclosing span")
        if region.start < end:
            raise Refusal(path, f"authored regions overlap at byte {region.start}")
        if region.start == region.end:
            continue
        if within is not None and region.start != end:
            raise Refusal(path, f"uncovered authored region [{end},{region.start})")
        end = region.end
    if within is not None and end != within.end:
        raise Refusal(path, f"uncovered authored region [{end},{within.end})")


def _check_chain(path: str, sentence: Sentence, child: Child) -> None:
    """D §6.4 gives one Have per link and a final Show with no authored bytes of its own."""
    if not child.body or child.body[-1].rule is not CoreRule.SHOW:
        raise Refusal(path, "a chain body ends with its composing Show")
    *links, composing = child.body
    if len(links) < 2:
        raise Refusal(path, "uncovered chain: a composing Show has at least two authored links")
    for index, link in enumerate(links):
        if (link.form != sentence.form or link.expansion_index != index
                or link.rule is not CoreRule.HAVE_ARG or link.head_span.start == link.head_span.end):
            raise Refusal(f"{path}[{index}]", "a chain link is its original authored Have slot")
    end = child.body_span.end
    if (composing.form != sentence.form or composing.expansion_index != len(links)
            or composing.span != sentence.span or composing.head_span != Span(end, end)
            or composing.children):
        raise Refusal(f"{path}[{len(links)}]", "invalid composing Show slot")


def _check_sentence(scope: _Scope, path: str, sentence: Sentence) -> None:
    # All owned regions must lie inside the originating sentence. Expansion siblings
    # can share that envelope, but their individual contributions must be disjoint.
    for region in authored_regions((sentence,)):
        if not sentence.span.start <= region.start <= region.end <= sentence.span.end:
            raise Refusal(path, "an authored region lies outside the sentence span")
    scope.term(sentence.goal_in, f"{path}.goalIn")
    if (sentence.rule is None) != isinstance(sentence.form, ExtensionForm):
        raise Refusal(f"{path}.rule", "only an extension form may have no core rule")
    choose_witness = None
    if sentence.rule is CoreRule.CHOOSE and sentence.introduces:
        first = sentence.introduces[0]
        if first.kind is BinderKind.VARIABLE:
            choose_witness = first.id
    _check_readings(scope, f"{path}.readings", sentence.readings, choose_witness)
    if sentence.rule in _WITH_OBLIGATION and sentence.obligation is None:
        raise Refusal(f"{path}.obligation", f"{sentence.rule.value} carries an obligation")
    if sentence.rule in _WITHOUT_OBLIGATION and sentence.obligation is not None:
        raise Refusal(f"{path}.obligation", f"{sentence.rule.value} carries no obligation")
    if sentence.rule is not None and (sentence.witness is None) != (sentence.rule is not CoreRule.TAKE):
        raise Refusal(f"{path}.witness", "Take, and only Take, has a witness")
    if sentence.witness is not None:
        scope.term(sentence.witness, f"{path}.witness")
    for index, reference in enumerate(sentence.references):
        ref_path = f"{path}.references[{index}].target"
        if reference.kind is ReferenceKind.LABEL and isinstance(reference.target, LocalTarget):
            scope.require_label(reference.target.binder, ref_path)
        else:
            scope.target(reference.target, ref_path)
    if sentence.obligation is not None:
        _check_obligation(scope, f"{path}.obligation", sentence.obligation, sentence.children)
    rule = sentence.rule
    for index, child in enumerate(sentence.children):
        if rule is None:
            continue
        expected = _CHILD_KINDS.get(rule, ChildKind.BLOCK)
        if child.kind is not expected:
            raise Refusal(f"{path}.children[{index}].kind",
                           f"{rule.value} has {expected.value} children")


def _walk_scoped_body(
    scope: _Scope,
    body: Sequence[Sentence],
    path: str,
    *,
    check: bool,
    within: Span | None = None,
    in_chain: bool = False,
    on_sentence: Callable[[str, _Scope, Sentence], None] | None = None,
) -> None:
    if check:
        _check_regions(path, authored_regions(body), within)
        for (span, _), nodes in groupby(body, key=lambda node: (node.span, node.form)):
            expansion = tuple(nodes)
            if any(node.children or node.rule in _CHILD_KINDS for node in expansion):
                _check_regions(path, authored_regions(expansion), span)
    for index, sentence in enumerate(body):
        here = f"{path}[{index}]"
        if check:
            _check_sentence(scope, here, sentence)
        if on_sentence is not None:
            on_sentence(here, scope, sentence)
        for child_index, child in enumerate(sentence.children):
            child_path = f"{here}.children[{child_index}]"
            if check:
                if child.body_span.start == child.body_span.end:
                    raise Refusal(f"{child_path}.bodySpan", "a child body has no empty authored region")
                if child.kind is ChildKind.BLOCK and child.introduces:
                    raise Refusal(f"{child_path}.introduces", "a block child introduces no binders")
            inside = scope.child()
            for binder_index, binder in enumerate(child.introduces):
                if check:
                    inside.introduce(binder, f"{child_path}.introduces[{binder_index}]")
                else:
                    inside.bind_name(binder)
            body_path = f"{child_path}.body"
            chain_body = (not in_chain and isinstance(sentence.form, DerivedForm)
                          and sentence.form.section == "6.4" and child.kind is ChildKind.BLOCK)
            _walk_scoped_body(inside, child.body, body_path, check=check,
                              within=child.body_span, in_chain=chain_body,
                              on_sentence=on_sentence)
            if check and chain_body:
                _check_chain(body_path, sentence, child)
        for binder_index, binder in enumerate(sentence.introduces):
            if check:
                scope.introduce(binder, f"{here}.introduces[{binder_index}]")
            else:
                scope.bind_name(binder)


def _check_body(scope: _Scope, body: Sequence[Sentence], path: str, within: Span | None = None,
                *, in_chain: bool = False) -> None:
    _walk_scoped_body(scope, body, path, check=True, within=within, in_chain=in_chain)


def check_engine_input_digests(native: EngineNative, staged: Mapping[InputRole, str], path: str) -> None:
    """Bind the native process's observed operand digests to independently staged bytes."""
    for role, digest in native.observed_inputs.items():
        if role not in staged:
            raise Refusal(path, f"unexpected native {role.value} operand")
        if digest is not None and digest != staged[role]:
            raise Refusal(path, f"the observed {role.value} digest differs from the staged digest")


def _json_equal(left: object, right: object) -> bool:
    """Compare two decoded JSON values, preserving object keys and value types."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict) and isinstance(right, dict):
        return left.keys() == right.keys() and all(_json_equal(left[k], right[k]) for k in left)
    if isinstance(left, list) and isinstance(right, list):
        return len(left) == len(right) and all(_json_equal(a, b) for a, b in zip(left, right))
    return left == right


def _check_observer(native: EngineNative, observer: ObserverEvidence | None,
                    inputs: tuple[Input, ...], kind: InvocationKind) -> None:
    if observer is None:
        raise Refusal("$.observerEvidence", "an engine record requires an observer run")
    operands = _ENGINE_OPERANDS[kind]
    staged = {item.role: item.sha256 for item in inputs}
    if set(staged) != set(operands) or len(staged) != len(inputs):
        raise Refusal("$.inputs", f"{kind.value} requires one staged {operands[0].value} and {operands[1].value}")
    path = "$.observerEvidence.inputDigests"
    if observer.input_digests.keys() != staged.keys():
        raise Refusal(path, "expected a digest for every staged role")
    for role, digest in staged.items():
        if observer.input_digests[role] != digest:
            raise Refusal(f"{path}.{role.value}", f"differs from the staged {role.value} digest")
    observer_record = "$.observerEvidence.record"
    for field in ("verdict", "stage", "target"):
        if native.record[field] != observer.run.record[field]:
            raise Refusal(f"{observer_record}.{field}", "differs from the untouched run")
    if native.outcome is not observer.run.outcome:
        raise Refusal(f"{observer_record}.outcome", "derived outcome differs from the untouched run")
    if native.cause_code != observer.run.cause_code:
        raise Refusal(f"{observer_record}.cause", "derived cause code differs from the untouched run")
    if native.record["stage"] != "arguments":
        native_install = native.record["installation"]
        observer_install = observer.run.record["installation"]
        assert isinstance(native_install, dict) and isinstance(observer_install, dict)
        ignored = {"reader", "readerObservedSha256"}
        differing = sorted(
            key for key in (native_install.keys() | observer_install.keys()) - ignored
            if key not in native_install or key not in observer_install
            or not _json_equal(native_install[key], observer_install[key])
        )
        if differing:
            raise Refusal(f"{observer_record}.installation",
                          f"differs from the untouched run ({', '.join(differing)})")
    check_engine_input_digests(native, staged, "$.native.engine.record.inputs")
    check_engine_input_digests(observer.run, staged, f"{observer_record}.inputs")
    for index, item in enumerate(inputs):
        observed = native.observed_inputs.get(item.role)
        if item.observed != observed:
            raise Refusal(f"$.inputs[{index}].observed", "differs from the untouched run")
        if observer.run.observed_inputs.get(item.role) != observed:
            raise Refusal(f"{observer_record}.inputs", "observed digests differ from the untouched run")


def _check_record(record: Record) -> None:
    if record.schema != SCHEMA:
        raise Refusal("$.schema", f"expected {SCHEMA!r}, found {record.schema!r}")
    check_invocation(record.invocation, record.side, "$.invocation")
    mode = record.invocation.mode
    native_side = Side.ENGINE if isinstance(record.native, EngineNative) else Side.ARTA_LEAN
    if native_side is not record.side:
        raise Refusal("$.native", f"the {record.side.value} side carries its own native fields")
    if isinstance(record.native, ArtaLeanNative):
        if record.observer_evidence is not None or any(
                d.span_source is SpanSource.OBSERVER for d in record.diagnostics):
            raise Refusal("$.observerEvidence", "only the engine uses an observer")
        native = record.native.record
        if native["mode"] != mode.value:
            raise Refusal("$.native.artaLean.record.mode",
                          f"an {mode.value} invocation reported mode {native['mode']!r}")
        if mode is Mode.M and native["target"] != record.theorem:
            raise Refusal("$.native.artaLean.record.target", "an indexed check's target is the theorem")
    else:
        _check_observer(record.native, record.observer_evidence, record.inputs, record.invocation.kind)
        if record.outcome is Outcome.ACCEPTED and record.native.record["target"] != record.theorem:
            raise Refusal("$.native.engine.record.target", "the accepted target must be the case theorem")
        if record.native.cause_code is not None:
            stage, code = record.native.stages[0].name, record.native.cause_code
            diagnoses = [d for d in record.diagnostics if d.stage == stage and d.code == code]
            if not diagnoses:
                raise Refusal("$.diagnostics", f"the engine's stop is diagnosed as {code} at {stage}")
            if code == _OBSERVER_HEADING_CAUSE and not any(
                    d.span_source is SpanSource.OBSERVER for d in diagnoses):
                raise Refusal("$.diagnostics", f"{code} requires an observer span")
    if record.outcome in (Outcome.DEFECTIVE, Outcome.UNSUPPORTED) and not record.diagnostics:
        raise Refusal("$.diagnostics", f"a {record.outcome.value} outcome names its diagnostic")
    scope = _initial_scope(record, check=True)
    if record.proof is not None:
        _check_body(scope, record.proof, "$.proof")


def parse_record(raw: bytes) -> Record | FormatError:
    """Recognize a whole record, or say where it first fails to be one."""
    try:
        record = RECORD.parse(parse_json(raw), "$")
        _check_record(record)
        return record
    except Refusal as refusal:
        return refusal.error


def render_record(record: Record) -> bytes:
    """The canonical bytes of a record: sorted keys, no insignificant space, UTF-8."""
    return (json.dumps(RECORD.render(record), ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")
