# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Compare the derivations of two readings, including authored proof coverage."""
from __future__ import annotations

import re
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from difflib import SequenceMatcher
from enum import Enum
from typing import Final

from conformance.cases import Case, ExpectedReading
from conformance.codec import JSON, JSON_VALUE, STRING, Codec, erase, optional, struct
from conformance.record import (
    CHILD_PATTERN, SPAN, SENTENCE_PATTERN, STATEMENT_PATTERN, TERM, App, Arg, Binder, Child, Const,
    CoreForm, CoreRule, DerivedForm, ExtensionForm, Form, GlobalTarget, Implicit, Instance, Lam,
    LetIn, Local, LocalTarget, Obligation, PatternLeaf, Pi, Reading, Record, Sentence, Span,
    Statement, SuppliedJustification, Target, TermTree, authored_regions, sentences)


class Relation(Enum):
    EXACT = "exact"
    ERASED = "erased"


@dataclass(frozen=True)
class Difference:
    path: str
    field: str
    span: Span | None
    expected: JSON
    observed: JSON


DIFFERENCE: Codec[Difference] = struct(
    Difference, path=erase(STRING), field=erase(STRING), span=erase(optional(SPAN)),
    expected=erase(JSON_VALUE), observed=erase(JSON_VALUE))

type NodeKey = tuple[Span, Form, int, CoreRule | None]


def _node_key(node: Sentence[PatternLeaf], same_text: bool) -> NodeKey:
    span = node.span if same_text else Span(0, 0)
    return span, node.form, node.expansion_index, node.rule


def _site(key: NodeKey) -> str:
    span, form, index, rule = key
    match form:
        case DerivedForm(section, row):
            label = f"row:{section}:{row}"
        case CoreForm(core):
            label = f"core:{core.name}"
        case ExtensionForm(name):
            label = "extension:" + name.encode().hex()
    return f"{span.start}:{span.end}:{label}:{index}:{rule.name if rule is not None else 'extension'}"


def _binder_sites(statement: Statement[PatternLeaf] | None, proof: Sequence[Sentence[PatternLeaf]],
                  same_text: bool) -> dict[str, str]:
    names: dict[str, str] = {}

    def add(binders: Sequence[Binder[PatternLeaf]], path: str) -> None:
        for index, binder in enumerate(binders):
            names[binder.id] = f"{path}:{index}"

    def reading_sites(readings: Sequence[Reading[PatternLeaf]], path: str) -> None:
        for index, reading in enumerate(readings):
            add(reading.scope.binders, f"{path}.reading:{index}")

    def body_sites(body: Sequence[Sentence[PatternLeaf]], path: str) -> None:
        for index, node in enumerate(body):
            site = f"{path}.{_site(_node_key(node, True)) if same_text else index}"
            add(node.introduces, site)
            reading_sites(node.readings, site)
            for child_index, child in enumerate(node.children):
                child_site = f"{site}.child:{child_index}"
                add(child.introduces, child_site)
                body_sites(child.body, child_site)

    if statement is not None:
        add(statement.binders, "statement")
        reading_sites(statement.readings, "statement")
    body_sites(proof, "proof")
    return names


class _Canonical:
    """Rewrite names at their introduction sites and choose the term relation."""

    def __init__(self, ids: Mapping[str, str], relation: Relation, names: Mapping[str, str]) -> None:
        self.ids = ids
        self.relation = relation
        self.names = names

    def id(self, name: str) -> str:
        # An expected pattern with a dangling id must never match a canonical site.
        return self.ids.get(name, f"unbound:{name}")

    def term[P: PatternLeaf](self, term: TermTree[P]) -> TermTree[P]:
        match term:
            case Local(binder):
                return Local(self.id(binder))
            case Const(name, levels):
                return Const(self.names.get(name, name), levels if self.relation is Relation.EXACT else ())
            case App(head, args):
                head = self.term(head)
                kept = tuple(self.arg(arg) for arg in args
                             if self.relation is Relation.EXACT or not isinstance(arg, Instance))
                return App(head, kept) if kept else head
            case Pi(domain, body):
                return Pi(self.term(domain), self.term(body))
            case Lam(domain, body):
                return Lam(self.term(domain), self.term(body))
            case LetIn(type_, value, body):
                return LetIn(self.term(type_), self.term(value), self.term(body))
            case _:
                return term

    def arg[P: PatternLeaf](self, arg: Arg[P]) -> Arg[P]:
        if isinstance(arg, (Implicit, Instance)):
            return replace(arg, term=self.term(arg.term))
        return self.term(arg)

    def optional_term[P: PatternLeaf](self, term: TermTree[P] | None) -> TermTree[P] | None:
        return self.term(term) if term is not None else None

    def target(self, target: Target) -> Target:
        match target:
            case LocalTarget(binder):
                return LocalTarget(self.id(binder))
            case GlobalTarget(name):
                return GlobalTarget(self.names.get(name, name))

    def binder[P: PatternLeaf](self, binder: Binder[P]) -> Binder[P]:
        return replace(binder, id=self.id(binder.id), type=self.term(binder.type),
                       value=self.optional_term(binder.value),
                       equation_for=self.id(binder.equation_for) if binder.equation_for is not None else None)

    def reading[P: PatternLeaf](self, reading: Reading[P]) -> Reading[P]:
        scope = reading.scope
        return replace(reading, expected=self.optional_term(reading.expected), term=self.term(reading.term),
                       scope=replace(scope, witness=self.id(scope.witness) if scope.witness is not None else None,
                                     binders=tuple(self.binder(binder) for binder in scope.binders)))

    def obligation[P: PatternLeaf](self, obligation: Obligation[P]) -> Obligation[P]:
        reason = obligation.reason
        justification = obligation.justification
        if isinstance(justification, SuppliedJustification):
            justification = replace(justification, term=self.term(justification.term))
        return replace(obligation, formula=self.term(obligation.formula), justification=justification,
                       reason=replace(reason, facts=tuple(map(self.id, reason.facts)),
                                      definitions=tuple(map(self.id, reason.definitions)),
                                      results=tuple(self.names.get(name, name) for name in reason.results)),
                       required=self.targets(obligation.required), uses=self.targets(obligation.uses))

    def targets(self, targets: Sequence[Target]) -> tuple[Target, ...]:
        return tuple(sorted(map(self.target, targets), key=_target_key))

    def child[P: PatternLeaf](self, child: Child[P]) -> Child[P]:
        return replace(child, introduces=tuple(map(self.binder, child.introduces)),
                       body=tuple(map(self.sentence, child.body)))

    def sentence[P: PatternLeaf](self, node: Sentence[P]) -> Sentence[P]:
        return replace(node, goal_in=self.term(node.goal_in), readings=tuple(map(self.reading, node.readings)),
                       introduces=tuple(map(self.binder, node.introduces)), witness=self.optional_term(node.witness),
                       references=tuple(replace(ref, target=self.target(ref.target)) for ref in node.references),
                       obligation=self.obligation(node.obligation) if node.obligation is not None else None,
                       children=tuple(map(self.child, node.children)))

    def statement[P: PatternLeaf](self, statement: Statement[P]) -> Statement[P]:
        return replace(statement, conclusion=self.term(statement.conclusion),
                       binders=tuple(map(self.binder, statement.binders)), readings=tuple(map(self.reading, statement.readings)))


def _target_key(target: Target) -> tuple[str, str]:
    match target:
        case LocalTarget(binder):
            return "local", binder
        case GlobalTarget(name):
            return "global", name


def canonical(record: Record) -> Record:
    """Use positional binder identities, keeping the original authored names."""
    rename = _Canonical(_binder_sites(record.statement, record.proof or (), True), Relation.EXACT, {})
    return replace(record,
                   statement=rename.statement(record.statement) if record.statement is not None else None,
                   proof=tuple(map(rename.sentence, record.proof)) if record.proof is not None else None)


def _normalized[P: PatternLeaf](statement: Statement[P] | None, proof: tuple[Sentence[P], ...] | None,
                               relation: Relation, same_text: bool, names: Mapping[str, str]
                               ) -> tuple[Statement[P] | None, tuple[Sentence[P], ...] | None]:
    rewrite = _Canonical(_binder_sites(statement, proof or (), same_text), relation, names)
    return (rewrite.statement(statement) if statement is not None else None,
            tuple(map(rewrite.sentence, proof)) if proof is not None else None)


def _object(value: JSON) -> dict[str, JSON]:
    assert isinstance(value, dict)
    return value


def _index_readings(readings: Iterable[Reading]) -> dict[Span, list[JSON]]:
    by_span: dict[Span, list[JSON]] = {}
    for reading in readings:
        by_span.setdefault(reading.span, []).append(TERM.render(reading.term))
    return by_span


class _Comparison:
    def __init__(self, readings: Mapping[Span, list[JSON]], same_text: bool) -> None:
        self.readings = readings
        self.same_text = same_text
        self.differences: list[Difference] = []

    def field(self, path: str, field: str, expected: JSON, observed: JSON, span: Span,
              local: Mapping[Span, list[JSON]]) -> None:
        here = f"{path}.{field}" if field else path
        if (isinstance(expected, dict) and expected.keys() == {"any"}
                and isinstance(observed, dict) and observed.keys() not in ({"imp"}, {"inst"})):
            return
        if isinstance(expected, dict) and expected.keys() == {"read"}:
            where = SPAN.parse(expected["read"], here)
            answers = local.get(where, self.readings.get(where, []))
            if len(answers) != 1:
                self.differences.append(Difference(path, field, where, expected, {"readings": len(answers)}))
                return
            expected = answers[0]
        if isinstance(expected, dict) and isinstance(observed, dict) and expected.keys() == observed.keys():
            if "span" in observed:
                span = SPAN.parse(observed["span"], here)
            for key, value in expected.items():
                if not self.same_text and key in {"span", "tactic"}:
                    continue
                self.field(here, key, value, observed[key], span, local)
        elif isinstance(expected, list) and isinstance(observed, list) and len(expected) == len(observed):
            for index, (want, got) in enumerate(zip(expected, observed, strict=True)):
                self.field(f"{here}[{index}]", "", want, got, span, local)
        elif expected != observed or type(expected) is not type(observed):
            self.differences.append(Difference(path, field, span, expected, observed))

    def fields(self, path: str, want: dict[str, JSON], got: dict[str, JSON], span: Span,
               readings: Sequence[Reading], separate: frozenset[str] = frozenset()) -> None:
        local = _index_readings(readings)
        for key, value in want.items():
            if key in separate or (not self.same_text and key in {"span", "headSpan", "bodySpan"}):
                continue
            self.field(path, key, value, got[key], span, local)

    def body(self, path: str, want: Sequence[Sentence[PatternLeaf]], got: Sequence[Sentence]) -> None:
        # Keys are unique for one authored text, even when a sibling was dropped.
        matcher = SequenceMatcher(None, [_node_key(node, self.same_text) for node in want],
                                  [_node_key(node, self.same_text) for node in got], autojunk=False)
        for opcode, start_w, end_w, start_g, end_g in matcher.get_opcodes():
            if opcode == "equal":
                for index, other in zip(range(start_w, end_w), range(start_g, end_g), strict=True):
                    self.sentence(f"{path}[{index}]", want[index], got[other])
                continue
            for index in range(start_w, end_w):
                node = want[index]
                self.differences.append(Difference(f"{path}[{index}]", "missing", node.span,
                                                   SENTENCE_PATTERN.render(node), None))
            for index in range(start_g, end_g):
                node = got[index]
                self.differences.append(Difference(f"{path}[{index}]", "surplus", node.span,
                                                   None, SENTENCE_PATTERN.render(node)))

    def sentence(self, path: str, want: Sentence[PatternLeaf], got: Sentence) -> None:
        expected = _object(SENTENCE_PATTERN.render(replace(want, children=())))
        observed = _object(SENTENCE_PATTERN.render(replace(got, children=())))
        self.fields(path, expected, observed, got.span, got.readings, frozenset({"children"}))
        for index, (child, other) in enumerate(zip(want.children, got.children)):
            here = f"{path}.children[{index}]"
            fields_w = _object(CHILD_PATTERN.render(replace(child, body=())))
            fields_g = _object(CHILD_PATTERN.render(replace(other, body=())))
            self.fields(here, fields_w, fields_g, other.body_span, got.readings, frozenset({"body"}))
            self.body(f"{here}.body", child.body, other.body)
        if len(want.children) != len(got.children):
            index = min(len(want.children), len(got.children))
            self.differences.append(Difference(path, "children", got.span,
                                               [CHILD_PATTERN.render(child) for child in want.children[index:]],
                                               [CHILD_PATTERN.render(child) for child in got.children[index:]]))


def _reading_inputs(statement: Statement | None, proof: Sequence[Sentence]) -> Iterator[Reading]:
    if statement is not None:
        yield from statement.readings
    for _, node in sentences(proof):
        yield from node.readings


def compare(observed: Record, expected: Record | ExpectedReading, relation: Relation,
            *, same_text: bool = True, renamed_constants: Mapping[str, str] | None = None) -> tuple[Difference, ...]:
    """Report every difference in the aligned statement and proof fields."""
    got_s, got_p = _normalized(observed.statement, observed.proof, relation, same_text, {})
    reference = isinstance(expected, Record)
    want_s, want_p = _normalized(expected.statement, expected.proof, relation, same_text, renamed_constants or {})
    check = _Comparison(_index_readings(_reading_inputs(got_s, got_p or ())), same_text)
    if want_s is not None and got_s is not None:
        check.fields("$.statement", _object(STATEMENT_PATTERN.render(want_s)),
                     _object(STATEMENT_PATTERN.render(got_s)), got_s.span, got_s.readings)
    elif want_s is not None or (reference and got_s is not None):
        check.differences.append(Difference("$", "statement", None,
                                            STATEMENT_PATTERN.render(want_s) if want_s else None,
                                            STATEMENT_PATTERN.render(got_s) if got_s else None))
    if want_p is not None:
        if got_p is None and not want_p:
            check.differences.append(Difference("$", "proof", None, [], None))
        check.body("$.proof", want_p, got_p or ())
    elif reference and got_p is not None:
        if not got_p:
            check.differences.append(Difference("$", "proof", None, None, []))
        check.body("$.proof", (), got_p)
    return tuple(check.differences)


_TRIVIA: Final = re.compile(rb"[ \t\r\n]+|--[^\n]*")
_BLOCK_DELIMITER: Final = re.compile(rb"/-|-/")


def _only_trivia(gap: bytes) -> bool:
    """Recognize a complete gap at authored boundaries.

    The publication scanner also lexes literals and accepts unfinished comments
    for editor previews. Here the whole slice must be whitespace or comments.
    """
    offset = 0
    while offset < len(gap):
        trivia = _TRIVIA.match(gap, offset)
        if trivia is not None:
            offset = trivia.end()
            continue
        if not gap.startswith(b"/-", offset):
            return False
        depth = 1
        for delimiter in _BLOCK_DELIMITER.finditer(gap, offset + 2):
            depth += 1 if delimiter.group() == b"/-" else -1
            if depth == 0:
                offset = delimiter.end()
                break
        else:
            return False
    return True


def covers(record: Record, case: Case, text: bytes, *,
           last_good_prefix: Span | None = None) -> tuple[Difference, ...]:
    """Check the authored proof interval against the observed regions.

    The record parser has already checked every enclosed body, including
    generated chain slots. The case supplies the independent outer interval.
    """
    if case.proof_region is None:
        return ()
    region = case.proof_region
    end = region.end
    if last_good_prefix is not None:
        end = min(end, last_good_prefix.end)
    limit = Span(region.start, max(region.start, end))
    if limit.end > len(text):
        return (Difference("$.proof", "coverage", limit, "authored source bytes", None),)
    if record.proof is None and limit.start < limit.end:
        return (Difference("$.proof", "coverage", limit, "proof reading", None),)
    differences: list[Difference] = []
    cursor = limit.start
    for owned in sorted(set(authored_regions(record.proof or ())), key=lambda span: (span.start, span.end)):
        if owned.start < region.start or owned.end > region.end:
            differences.append(Difference("$.proof", "coverage", owned, SPAN.render(region), SPAN.render(owned)))
        start = min(limit.end, max(owned.start, limit.start))
        if cursor < start and not _only_trivia(text[cursor:start]):
            differences.append(Difference("$.proof", "coverage", Span(cursor, start), "authored sentence", None))
        cursor = max(cursor, min(owned.end, limit.end))
    if cursor < limit.end and not _only_trivia(text[cursor:limit.end]):
        differences.append(Difference("$.proof", "coverage", Span(cursor, limit.end), "authored sentence", None))
    return tuple(differences)
