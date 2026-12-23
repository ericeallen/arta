# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Translate the test reader's statement observation into the conformance language."""

from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
import os
from pathlib import Path
import stat
from typing import Final

from conformance.codec import JSON, NAT, SHA256, STRING, Refusal, fields_of, list_of, optional, parse_json
from conformance.record import (
    App, Arg, Binder, BinderKind, Bound, Const, Implicit, Instance, Lam, LetIn, Level,
    LevelIMax, LevelMax, LevelParam, LevelSucc, LevelZero, Local, NatLit, Pi, Reading,
    ReadingMode, ReadingScope, Sort, Span, Statement, StrLit, Term, Visibility,
)

SINK: Final = "observation.json"


@dataclass(frozen=True)
class AuthoredCopy:
    """The original file's prefix copied verbatim into the submitted page."""

    offset: int
    text: bytes

    def span(self, value: JSON, path: str) -> Span:
        obj = fields_of(value, path, ("startByte", "endByte"))
        start = NAT.parse(obj["startByte"], f"{path}.startByte") - self.offset
        end = NAT.parse(obj["endByte"], f"{path}.endByte") - self.offset
        if not 0 <= start < end <= len(self.text):
            raise Refusal(path, "observation is outside the copied authored bytes")
        if any(i < len(self.text) and self.text[i] & 0xc0 == 0x80 for i in (start, end)):
            raise Refusal(path, "observation splits a UTF-8 character")
        return Span(start, end)


def _parts(value: JSON, path: str) -> tuple[str | int, ...]:
    if not isinstance(value, list):
        raise Refusal(path, "expected a Lean name")
    return tuple(
        STRING.parse(part, path) if isinstance(part, str) else NAT.parse(part, path)
        for part in value
    )


def _name(value: JSON, path: str) -> str | None:
    parts = _parts(value, path)
    return ".".join(map(str, parts)) if parts else None


def _visibility(value: JSON, path: str) -> Visibility:
    spelling = STRING.parse(value, path)
    try:
        return Visibility.IMPLICIT if spelling == "strictImplicit" else Visibility(spelling)
    except ValueError:
        raise Refusal(path, "unknown binder visibility") from None


def _level(value: JSON, universes: Mapping[tuple[str | int, ...], int], path: str) -> Level:
    match value:
        case ["zero"]:
            return LevelZero()
        case ["succ", u]:
            return LevelSucc(_level(u, universes, path))
        case ["max", u, v]:
            return LevelMax(_level(u, universes, path), _level(v, universes, path))
        case ["imax", u, v]:
            return LevelIMax(_level(u, universes, path), _level(v, universes, path))
        case ["param", name]:
            index = universes.get(_parts(name, path))
            if index is not None:
                return LevelParam(index)
    raise Refusal(path, "unknown or undeclared observation universe")


@dataclass(frozen=True)
class Graph:
    """The reader's bottom-up term graph. Every edge points to an earlier node."""

    root: int
    nodes: tuple[JSON, ...]
    path: str

    @classmethod
    def parse(cls, value: JSON, path: str) -> Graph:
        obj = fields_of(value, path, ("root", "nodes"))
        nodes = obj["nodes"]
        root = NAT.parse(obj["root"], f"{path}.root")
        if not isinstance(nodes, list) or root != len(nodes) - 1:
            raise Refusal(path, "expected a bottom-up graph ending at its root")
        return cls(root, tuple(nodes), path)

    def edge(self, value: JSON, parent: int) -> int:
        child = NAT.parse(value, f"{self.path}.nodes[{parent}]")
        if child >= parent:
            raise Refusal(f"{self.path}.nodes[{parent}]", "term edge must point to an earlier node")
        return child

    def term(self, index: int, universes: Mapping[tuple[str | int, ...], int],
             slots: Mapping[int, str], local_count: int, outer: tuple[str, ...] = ()) -> Term:
        """Open outer telescope variables while keeping internal de Bruijn variables."""

        @cache
        def decode(node: int, depth: int) -> Term:
            path = f"{self.path}.nodes[{node}]"

            def child(value: JSON, extra_depth: int = 0) -> Term:
                return decode(self.edge(value, node), depth + extra_depth)

            match self.nodes[node]:
                case ["const", parts, levels] if isinstance(levels, list):
                    constant = _name(parts, path)
                    if constant is None:
                        raise Refusal(path, "a constant has a name")
                    return Const(constant, tuple(_level(level, universes, path) for level in levels))
                case ["sort", level]:
                    return Sort(_level(level, universes, path))
                case ["local", ordinal]:
                    number = NAT.parse(ordinal, path)
                    if number >= local_count or number not in slots:
                        raise Refusal(path, "local is outside the reading or its retained telescope")
                    return Local(slots[number])
                case ["bvar", ordinal]:
                    number = NAT.parse(ordinal, path)
                    if number < depth:
                        return Bound(number)
                    if number - depth < len(outer):
                        return Local(outer[-1 - (number - depth)])
                    raise Refusal(path, "unbound observation variable")
                case ["nat", value]:
                    return NatLit(NAT.parse(value, path))
                case ["string", value]:
                    return StrLit(STRING.parse(value, path))
                case ["app", head_node, arg_node, visibility]:
                    head = child(head_node)
                    term = child(arg_node)
                    arg: Arg = term
                    match _visibility(visibility, path):
                        case Visibility.IMPLICIT:
                            arg = Implicit(term)
                        case Visibility.INSTANCE:
                            arg = Instance(term)
                    if isinstance(head, App):
                        return App(head.head, (*head.args, arg))
                    return App(head, (arg,))
                case ["forall" | "lam" as tag, name, visibility, dom, body]:
                    _parts(name, path)
                    _visibility(visibility, path)
                    domain, result = child(dom), child(body, 1)
                    return Pi(domain, result) if tag == "forall" else Lam(domain, result)
                case ["let", name, type_node, value, body, bool()]:
                    _parts(name, path)
                    return LetIn(child(type_node), child(value), child(body, 1))
                case _:
                    raise Refusal(path, "unsupported observation term node")

        return decode(index, 0)


@dataclass(frozen=True)
class Observation:
    diagnosis: Span | None
    statement: Statement | None


def _statement(value: JSON, authored: AuthoredCopy, theorem: str, path: str) -> Statement:
    obj = fields_of(value, path, ("name", "span", "universes", "retainedLocals", "domains",
                                  "closed", "readings"))
    if STRING.parse(obj["name"], f"{path}.name") != theorem:
        raise Refusal(f"{path}.name", "observation names a different declaration")
    span = authored.span(obj["span"], f"{path}.span")
    raw_levels = obj["universes"]
    if not isinstance(raw_levels, list):
        raise Refusal(f"{path}.universes", "expected an ordered list of universe parameters")
    universes = {_parts(name, f"{path}.universes"): i for i, name in enumerate(raw_levels)}
    if len(universes) != len(raw_levels) or () in universes:
        raise Refusal(f"{path}.universes", "universe parameter names must be distinct and nonempty")

    retained = list_of(NAT).parse(obj["retainedLocals"], f"{path}.retainedLocals")
    domains = list_of(optional(NAT)).parse(obj["domains"], f"{path}.domains")
    if retained != tuple(sorted(set(retained))) or any(i >= len(domains) for i in retained):
        raise Refusal(f"{path}.retainedLocals", "expected distinct source-local slots in telescope order")
    identities = tuple(f"h{i}" for i in range(len(retained)))
    slots = dict(zip(retained, identities, strict=True))

    raw_readings = obj["readings"]
    if not isinstance(raw_readings, list) or not raw_readings:
        raise Refusal(f"{path}.readings", "a heading must include its conclusion reading")
    readings: list[Reading] = []
    for i, raw in enumerate(raw_readings):
        here = f"{path}.readings[{i}]"
        fields = fields_of(raw, here, ("span", "localCount", "expected", "term"))
        site = authored.span(fields["span"], f"{here}.span")
        if not span.start <= site.start < site.end <= span.end:
            raise Refusal(here, "written formula is outside the observed heading")
        count = NAT.parse(fields["localCount"], f"{here}.localCount")
        if count > len(domains):
            raise Refusal(f"{here}.localCount", "formula has more locals than its declaration")
        graph = Graph.parse(fields["term"], f"{here}.term")
        term = graph.term(graph.root, universes, slots, count)
        expected = None
        if fields["expected"] is not None:
            graph = Graph.parse(fields["expected"], f"{here}.expected")
            expected = graph.term(graph.root, universes, slots, count)
        readings.append(Reading(site, ReadingMode.STATED, expected, term, ReadingScope(None, ())))

    closed = Graph.parse(obj["closed"], f"{path}.closed")
    node = closed.root
    binders: list[Binder] = []
    for position, slot in enumerate(retained):
        here = f"{closed.path}.nodes[{node}]"
        match closed.nodes[node]:
            case ["forall", name, visibility, domain, body]:
                type_ = closed.term(closed.edge(domain, node), universes, {}, 0, identities[:position])
                reading = domains[slot]
                if reading is not None and reading >= len(readings) - 1:
                    raise Refusal(f"{path}.domains", "binder domain does not name a written domain reading")
                fact = reading is not None and readings[reading].expected == Sort(LevelZero())
                binders.append(Binder(identities[position], _name(name, here),
                                      BinderKind.FACT if fact else BinderKind.VARIABLE, type_,
                                      None, None, _visibility(visibility, here), True))
                node = closed.edge(body, node)
            case _:
                raise Refusal(here, "retention map exceeds the closed telescope")
    conclusion = closed.term(node, universes, {}, 0, identities)
    return Statement(span, tuple(readings), tuple(binders), conclusion)


def read_observation(cwd: Path, page_digest: str, authored: AuthoredCopy, theorem: str) -> Observation:
    """Recognize the sink even when the native stage does not require an observation."""
    path = cwd / SINK
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except FileNotFoundError:
        return Observation(None, None)
    try:
        if not stat.S_ISREG(os.fstat(descriptor).st_mode):
            raise Refusal(str(path), "expected a regular observation file")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            try:
                raw = parse_json(stream.read())
            except Refusal as refusal:
                raise Refusal(str(path), refusal.error.message) from refusal
    finally:
        os.close(descriptor)
    here = str(path)
    obj = fields_of(raw, here, ("pageSha256", "diagnosis", "heading"))
    if SHA256.parse(obj["pageSha256"], f"{here}.pageSha256") != page_digest:
        raise Refusal(here, "observation page digest differs from the staged page")
    match obj["diagnosis"], obj["heading"]:
        case None, heading if heading is not None:
            return Observation(None, _statement(heading, authored, theorem, f"{here}.heading"))
        case diagnosis, None if diagnosis is not None:
            return Observation(authored.span(diagnosis, f"{here}.diagnosis"), None)
        case _:
            raise Refusal(here, "expected one diagnosis or heading observation")
