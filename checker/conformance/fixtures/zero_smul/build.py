# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Build the worked example for Theorem 1.30 (zero_smul) from Arta Lean's published record.

The terms come from the complete closed types that `examples/zero_smul/checker-record.txt`
publishes for the three leaf witnesses. This script parses them, opens their telescopes,
finds each subterm the proof states by its notation, and assembles the reading record
the indexed (M) check gives the manuscript. Written justification terms use the checked
raw readings. Argument positions (implicit, instance) come from the pinned declarations
captured in binder-info.json.

Run from checker/conformance: python3 -m fixtures.zero_smul.build [--check]
"""
from __future__ import annotations

import argparse
import hashlib
import re
import sys
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Final

from conformance.codec import JSON_OBJECT, enum_of, list_of, parse_json
from conformance.record import (
    App, Binder, BinderKind, BlockJustification, Bound, ChildKind, Child,
    CloserJustification, Const, CoreRule, DerivedForm, Implicit, Input, Instance, Invocation,
    InvocationKind, InputRole, LevelParam, LevelSucc, LevelZero, Level, Local, LocalTarget, GlobalTarget,
    NatLit, Obligation, Pi, Lam, Reading, ReadingMode, ReadingScope, Reason, Record, Reference,
    ReferenceKind, SCHEMA, Sentence, Side, Sort, Span, Statement,
    SuppliedJustification, Target, Term, TermJustification, Visibility, Arg, parse_record,
    read_arta_lean_native, render_record)
from fixtures.native import captured_run

HERE: Final = Path(__file__).resolve().parent
CHECKER: Final = HERE.parents[2]
REPOSITORY: Final = CHECKER.parent
MANUSCRIPT: Final = "manuscripts/zero_smul/proof.arta.lean"
DUMP: Final = REPOSITORY / "examples/zero_smul/checker-record.txt"
OUTPUT: Final = HERE / "record.json"
EMPTY_SCOPE: Final = ReadingScope(None, ())

def declaration_binders() -> Mapping[str, tuple[Visibility, ...]]:
    path = HERE / "binder-info.json"
    capture = JSON_OBJECT.parse(parse_json(path.read_bytes()), "$")
    declarations = JSON_OBJECT.parse(capture["declarations"], "$.declarations")
    positions = list_of(enum_of(Visibility))
    return {name: positions.parse(value, f"$.declarations.{name}")
            for name, value in declarations.items()}


DECLARATION_BINDERS: Final = declaration_binders()

# ---------------------------------------------------------------------------
# Lean `repr` of Expr, as the record prints it


@dataclass(frozen=True)
class LBvar:
    index: int


@dataclass(frozen=True)
class LConst:
    name: str
    levels: tuple[Level, ...]


@dataclass(frozen=True)
class LApp:
    fn: LExpr
    arg: LExpr


@dataclass(frozen=True)
class LBinder:
    lam: bool
    name: str
    domain: LExpr
    body: LExpr
    info: str


@dataclass(frozen=True)
class LSort:
    level: Level


@dataclass(frozen=True)
class LNat:
    value: int


type LExpr = LBvar | LConst | LApp | LBinder | LSort | LNat

TOKEN: Final = re.compile(r"\s*(\(|\)|\[|\]|,|`[^\s()\[\],]+|[A-Za-z_][A-Za-z0-9_.]*|\d+)")


def tokens(text: str) -> list[str]:
    found: list[str] = []
    position = 0
    while position < len(text):
        if text[position:].strip() == "":
            break
        match = TOKEN.match(text, position)
        if match is None:
            raise ValueError(f"cannot read {text[position:position + 40]!r}")
        found.append(match.group(1))
        position = match.end()
    return found


class Reader:
    def __init__(self, text: str) -> None:
        self.items = tokens(text)
        self.at = 0

    def take(self, expected: str | None = None) -> str:
        item = self.items[self.at]
        if expected is not None and item != expected:
            raise ValueError(f"expected {expected}, found {item} at token {self.at}")
        self.at += 1
        return item

    def level(self) -> Level:
        if self.items[self.at] == "(":
            self.take("(")
            value = self.level()
            self.take(")")
            return value
        head = self.take()
        match head:
            case "Lean.Level.zero":
                return LevelZero()
            case "Lean.Level.succ":
                return LevelSucc(self.level())
            case "Lean.Level.param":
                name = self.take()
                if name != "`u_1":
                    raise ValueError(f"unexpected universe parameter {name}")
                return LevelParam(0)
        raise ValueError(f"unexpected level {head}")

    def name(self) -> str:
        if self.items[self.at] != "(":
            return self.take()[1:]
        self.take("(")
        self.take("Lean.Name.mkNum")
        prefix = self.take()[1:]
        number = self.take()
        self.take(")")
        return f"{prefix}.{number}"

    def expr(self) -> LExpr:
        if self.items[self.at] == "(":
            self.take("(")
            value = self.expr()
            self.take(")")
            return value
        head = self.take()
        match head:
            case "Lean.Expr.bvar":
                return LBvar(int(self.take()))
            case "Lean.Expr.const":
                name = self.take()[1:]
                self.take("[")
                levels: list[Level] = []
                while self.items[self.at] != "]":
                    levels.append(self.level())
                    if self.items[self.at] == ",":
                        self.take(",")
                self.take("]")
                return LConst(name, tuple(levels))
            case "Lean.Expr.app":
                return LApp(self.expr(), self.expr())
            case "Lean.Expr.forallE" | "Lean.Expr.lam":
                name = self.name()
                domain, body = self.expr(), self.expr()
                self.take("(")
                info = self.take().removeprefix("Lean.BinderInfo.")
                self.take(")")
                return LBinder(head == "Lean.Expr.lam", name, domain, body, info)
            case "Lean.Expr.sort":
                return LSort(self.level())
            case "Lean.Expr.lit":
                self.take("(")
                self.take("Lean.Literal.natVal")
                literal = int(self.take())
                self.take(")")
                return LNat(literal)
        raise ValueError(f"unexpected expression {head}")


def closed_types(dump: str) -> list[LExpr]:
    blocks = re.findall(r"^Closed type \(Expr\): (.*?)(?=^\S)", dump, re.M | re.S)
    found: list[LExpr] = []
    for block in blocks:
        reader = Reader(block)
        found.append(reader.expr())
        if reader.at != len(reader.items):
            raise ValueError("trailing tokens after a closed type")
    return found

# ---------------------------------------------------------------------------
# Conversion to the record's terms, opening the telescope as locals


def spine(expr: LExpr) -> tuple[LExpr, list[LExpr]]:
    arguments: list[LExpr] = []
    while isinstance(expr, LApp):
        arguments.append(expr.arg)
        expr = expr.fn
    return expr, arguments[::-1]


def apply(head: Term, arguments: tuple[Term, ...]) -> Term:
    positions = DECLARATION_BINDERS[head.name] if isinstance(head, Const) else ()
    args: list[Arg] = []
    for index, argument in enumerate(arguments):
        kind = positions[index] if index < len(positions) else Visibility.EXPLICIT
        match kind:
            case Visibility.IMPLICIT:
                args.append(Implicit(argument))
            case Visibility.INSTANCE:
                args.append(Instance(argument))
            case Visibility.EXPLICIT:
                args.append(argument)
    return App(head, tuple(args))


def convert(expr: LExpr, outer: list[str], depth: int = 0) -> Term:
    """`outer` holds the binder ids of the opened telescope, innermost first."""
    match expr:
        case LBvar(index):
            return Bound(index) if index < depth else Local(outer[index - depth])
        case LConst(name, levels):
            return Const(name, levels)
        case LSort(level):
            return Sort(level)
        case LNat(value):
            return NatLit(value)
        case LBinder(lam, _, domain, body, _):
            parts = (convert(domain, outer, depth), convert(body, outer, depth + 1))
            return Lam(*parts) if lam else Pi(*parts)
        case LApp():
            head, arguments = spine(expr)
            return apply(convert(head, outer, depth),
                         tuple(convert(argument, outer, depth) for argument in arguments))


def open_telescope(expr: LExpr, ids: Mapping[str, str]) -> tuple[list[tuple[str, str, Term]], Term]:
    """The leading binders as (id, binder info, type) and the body, with locals opened."""
    opened: list[str] = []
    entries: list[tuple[str, str, Term]] = []
    while isinstance(expr, LBinder) and not expr.lam and expr.name in ids:
        identity = ids[expr.name]
        entries.append((identity, expr.info, convert(expr.domain, opened[::-1])))
        opened.append(identity)
        expr = expr.body
    return entries, convert(expr, opened[::-1])


def subterms(term: Term) -> Iterator[Term]:
    yield term
    match term:
        case App(head, args):
            yield from subterms(head)
            for argument in args:
                yield from subterms(argument.term if isinstance(argument, (Implicit, Instance)) else argument)
        case Pi(domain, body) | Lam(domain, body):
            yield from subterms(domain)
            yield from subterms(body)
        case _:
            pass


INFIX: Final = {"HSMul.hSMul": "•", "HAdd.hAdd": "+", "Eq": "="}


def show(term: Term) -> str:
    """Notation for looking subterms up: the explicit arguments of the infix heads."""
    match term:
        case Local(binder):
            return binder
        case App(Const(name, _), args):
            explicit = [argument for argument in args if not isinstance(argument, (Implicit, Instance))]
            if name in INFIX:
                left, right = explicit
                return f"({show(left)} {INFIX[name]} {show(right)})"
            if name == "Corpus.Axler.RealOrComplex.carrier":
                return f"{show(explicit[0])}.carrier"
            if name == "Neg.neg":
                return f"-{show(explicit[0])}"
            if name == "OfNat.ofNat":
                (value,) = explicit
                type_ = args[0]
                assert isinstance(type_, Implicit)
                return f"{show(value)}:{show(type_.term)}"
            return f"{name}({', '.join(show(argument) for argument in explicit)})"
        case App(head, args):
            return f"{show(head)}{len(args)}"
        case NatLit(value):
            return str(value)
        case Const(name, _):
            return name
        case _:
            return type(term).__name__


def catalog(terms: list[Term]) -> dict[str, list[Term]]:
    """Distinct subterms by notation; a lookup must find exactly one."""
    found: dict[str, list[Term]] = {}
    for root in terms:
        for term in subterms(root):
            same = found.setdefault(show(term), [])
            if term not in same:
                same.append(term)
    return found

# ---------------------------------------------------------------------------
# The record


def span_of(text: bytes, needle: str, after: int = 0) -> Span:
    encoded = needle.encode()
    start = text.index(encoded, after)
    return Span(start, start + len(encoded))


def raw_reading(span: Span, term: Term, expected: Term | None = None) -> Reading:
    return Reading(span, ReadingMode.RAW, expected, term, EMPTY_SCOPE)


def build() -> Record:
    text = (CHECKER / MANUSCRIPT).read_bytes()
    dump = DUMP.read_text()
    ids = {"F": "F", "V": "V", "standing1": "VF", "v": "v", "artaParsed.4": "h4"}
    roots = closed_types(dump)
    opened = [open_telescope(root, ids) for root in roots]
    standing, _ = opened[0]
    terms = catalog([body for _, body in opened]
                    + [type_ for entries, _ in opened for _, _, type_ in entries])

    def find(key: str) -> Term:
        candidates = terms.get(key, [])
        if len(candidates) != 1:
            near = sorted(name for name in terms if "•" in name)[:20]
            raise KeyError(f"{len(candidates)} subterms print as {key}; for example {near}")
        return candidates[0]

    zero_f, zero_v = find("0:F.carrier"), find("0:V")
    zv = find("(0:F.carrier • v)")
    sum_zv = find("((0:F.carrier • v) + (0:F.carrier • v))")
    neg_zv = find("-(0:F.carrier • v)")
    left_d = find("((0:F.carrier • v) + -(0:F.carrier • v))")
    right_d = find("(((0:F.carrier • v) + (0:F.carrier • v)) + -(0:F.carrier • v))")
    eq_d = find(f"({show(left_d)} = {show(right_d)})")
    link_1 = find("((0:F.carrier • v) = ((0:F.carrier + 0:F.carrier) • v))")
    sum_scalar = find("((0:F.carrier + 0:F.carrier) • v)")
    eq_head = link_1
    assert isinstance(eq_head, App) and isinstance(eq_head.head, Const)
    eq_v = eq_head.head

    def equation(left: Term, right: Term) -> Term:
        assert isinstance(eq_head, App)
        return App(eq_v, (eq_head.args[0], left, right))

    smul_head = zv
    assert isinstance(smul_head, App)

    def smul(scalar: Term, vector: Term) -> Term:
        assert isinstance(smul_head, App)
        return App(smul_head.head, (*smul_head.args[:4], scalar, vector))

    add_head = sum_zv
    assert isinstance(add_head, App)

    def lam_add_neg(term: Term) -> Term:
        """λ x · x + -(0 • v), the function 6.7's `Adding (-(0 • v)) to both sides` applies."""
        assert isinstance(add_head, App)
        return Lam(Local("V"), App(add_head.head, (*add_head.args[:4], Bound(0), term)))

    carrier = apply(Const("Corpus.Axler.RealOrComplex.carrier", ()), (Local("F"),))
    rclike = apply(Const("Corpus.Axler.RealOrComplex.rclike", ()), (Local("F"),))
    scalar_level = (LevelZero(),)
    field = apply(Const("Arta.Almanac.RealOrComplex.scalar_field", scalar_level), (carrier, rclike))
    # M's checked heading resolves scalar zero through ScalarField.toZero.
    field_zero = apply(Const("Arta.Almanac.Field.ScalarField.toZero", scalar_level), (carrier, field))
    heading_zero_instance = apply(Const("Zero.toOfNat0", scalar_level), (carrier, field_zero))
    heading_zero = apply(Const("OfNat.ofNat", scalar_level), (carrier, NatLit(0), heading_zero_instance))
    goal_all = Pi(Local("V"), equation(smul(heading_zero, Bound(0)), zero_v))
    goal_v = equation(smul(heading_zero, Local("v")), zero_v)
    link_2 = equation(sum_scalar, sum_zv)
    chain = equation(zv, sum_zv)
    claim = equation(zero_v, zv)
    sort_prop = Sort(LevelZero())

    def binder(identity: str, name: str | None, kind: BinderKind, type_: Term,
               visibility: Visibility = Visibility.EXPLICIT) -> Binder:
        return Binder(identity, name, kind, type_, None, None, visibility, True)

    info = {"implicit": Visibility.IMPLICIT, "instImplicit": Visibility.INSTANCE,
            "default": Visibility.EXPLICIT}
    statement_binders = tuple(
        Binder(identity, {"VF": None}.get(identity, identity), BinderKind.VARIABLE, type_, None, None,
               info[binder_info], True)
        for identity, binder_info, type_ in standing if identity in ("F", "V", "VF"))

    heading = span_of(text, "For all v ∈ V, 0 • v = 0")
    statement = Statement(
        span=Span(0, heading.end),
        readings=(Reading(heading, ReadingMode.STATED, sort_prop, goal_all, EMPTY_SCOPE),),
        binders=statement_binders, conclusion=goal_all)

    let_sentence = span_of(text, "Let v ∈ V")
    chain_sentence = Span(span_of(text, "We have").start,
                          span_of(text, "VectorSpace.distributivity_over_scalars 0 0 v").end)
    link_1_text = span_of(text, "0 • v = (0 + 0) • v", chain_sentence.start)
    link_1_just = span_of(text, "rw [ScalarField.additive_identity (0 : F)]")
    link_1_operand = span_of(text, "ScalarField.additive_identity (0 : F)", link_1_just.start)
    link_2_text = span_of(text, "= 0 • v + 0 • v", link_1_just.end)
    link_2_just = span_of(text, "VectorSpace.distributivity_over_scalars 0 0 v")
    # The written lead, links and their justifications are present before lowering.
    # Assign the inter-link trivia to the first link, as for a parsed body.
    chain_head = Span(chain_sentence.start, link_1_text.start)
    chain_body = Span(link_1_text.start, chain_sentence.end)
    link_1_span = Span(link_1_text.start, link_2_text.start)
    link_2_span = Span(link_2_text.start, chain_body.end)
    chain_end = Span(chain_body.end, chain_body.end)
    operation = Span(span_of(text, "Adding").start, span_of(text, ":= this").end)
    operand = span_of(text, "(-(0 • v))", operation.start)
    equation_above = span_of(text, "the equation above", operation.start)
    operated = span_of(text, "0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)")
    operation_head = Span(operation.start, operated.start)
    operation_claim = Span(operated.start, operation.end)
    this_ref = span_of(text, "this", span_of(text, ":= this").start)
    hence = Span(span_of(text, "Hence").start, len(text.rstrip(b"\n")))
    hence_claim = span_of(text, "0 = 0 • v", hence.start)
    hence_just = Span(span_of(text, "rw [inverse_equation").start, len(text.rstrip(b"\n")))
    hence_proof_start = span_of(text, ":= rw [inverse_equation").start
    hence_head = Span(hence.start, hence_proof_start)
    hence_proof = Span(hence_proof_start, hence.end)
    inverse_text = "inverse_equation (F := F) (V := V)"
    first_inverse = span_of(text, inverse_text, hence_just.start)
    assoc = span_of(text, "VectorSpace.associativity (F := F) (V := V)", first_inverse.end)
    second_inverse = span_of(text, inverse_text, assoc.end)
    vector_identity = span_of(text, "VectorSpace.additive_identity (F := F) (V := V)", second_inverse.end)
    hence_this = span_of(text, "this", vector_identity.end)

    plain = Reason(False, (), (), ())
    additive_identity = GlobalTarget("Arta.Almanac.Field.ScalarField.additive_identity")
    distributivity = GlobalTarget("Corpus.Axler.VectorSpace.distributivity_over_scalars")
    inverse = GlobalTarget("Corpus.Axler.inverse_equation")
    associativity = GlobalTarget("Corpus.Axler.VectorSpace.associativity")
    vector_additive_identity = GlobalTarget("Corpus.Axler.VectorSpace.additive_identity")
    final_fact = LocalTarget("h4")
    rewrites: tuple[Target, ...] = (inverse, associativity, vector_additive_identity, final_fact)

    vector_level = (LevelParam(0),)
    space_args = (Local("V"), Local("F"), Local("VF"))
    scalar_identity_term = apply(Const(additive_identity.name, scalar_level), (carrier, field, zero_f))
    distributivity_term = apply(Const(distributivity.name, vector_level), (*space_args, zero_f, zero_f, Local("v")))
    inverse_term = apply(Const(inverse.name, vector_level), (Local("F"), Local("V"), Local("VF")))
    # D's CloserInstance reads each bracket operand in order, including repeats.
    final_readings = (
        raw_reading(first_inverse, inverse_term),
        raw_reading(assoc, apply(Const(associativity.name, vector_level), space_args)),
        raw_reading(second_inverse, inverse_term),
        raw_reading(vector_identity, apply(Const(vector_additive_identity.name, vector_level), space_args)),
        raw_reading(hence_this, Local(final_fact.binder)),
    )

    links = (
        Sentence(link_1_span, link_1_span, DerivedForm("6.4", 1), 0, CoreRule.HAVE_ARG, chain,
                 (Reading(link_1_text, ReadingMode.STATED, sort_prop, link_1, EMPTY_SCOPE),
                  raw_reading(link_1_operand, scalar_identity_term)),
                 (binder("h1", None, BinderKind.FACT, link_1),), None, (),
                 Obligation(link_1_just, link_1, plain, CloserJustification("rw"), (),
                            (additive_identity,)), ()),
        Sentence(link_2_span, link_2_span, DerivedForm("6.4", 1), 1, CoreRule.HAVE_ARG, chain,
                 (Reading(link_2_text, ReadingMode.STATED, sort_prop, link_2, EMPTY_SCOPE),
                  raw_reading(link_2_just, distributivity_term, link_2)),
                 (binder("h2", None, BinderKind.FACT, link_2),), None, (),
                 # D 6.2 routes an application without a closer to J-Term.
                 Obligation(link_2_just, link_2, plain, TermJustification(), (),
                            (distributivity,)), ()),
        Sentence(chain_sentence, chain_end, DerivedForm("6.4", 1), 2, CoreRule.SHOW, chain, (), (), None, (),
                 Obligation(chain_sentence, chain, Reason(False, ("h1", "h2"), (), ()),
                            CloserJustification("trans"), (LocalTarget("h1"), LocalTarget("h2")),
                            (LocalTarget("h1"), LocalTarget("h2"))), ()),
    )
    proof = (
        Sentence(let_sentence, let_sentence, DerivedForm("6.8", 3), 0, CoreRule.LET, goal_all,
                 (Reading(span_of(text, "V", let_sentence.start + len("Let v ∈ ")),
                          ReadingMode.STATED, None, Local("V"), EMPTY_SCOPE),),
                 (binder("v", "v", BinderKind.VARIABLE, Local("V")),), None, (), None, ()),
        Sentence(chain_sentence, chain_head, DerivedForm("6.4", 1), 0, CoreRule.HAVE_RESTATE, goal_v, (),
                 (binder("h3", None, BinderKind.FACT, chain),), None, (),
                 Obligation(chain_sentence, chain, plain, BlockJustification(0), (),
                            (additive_identity, distributivity)),
                 (Child(ChildKind.BLOCK, None, (), chain_body, links),)),
        Sentence(operation, operation_head, DerivedForm("6.7", 1), 0, CoreRule.HAVE_ARG, goal_v,
                 (Reading(operand, ReadingMode.STATED, None, neg_zv, EMPTY_SCOPE),),
                 (binder("d", None, BinderKind.FACT, eq_d),), None,
                 (Reference(equation_above, ReferenceKind.EQUATION_ABOVE, LocalTarget("h3")),),
                 Obligation(operation, eq_d, plain,
                            SuppliedJustification(App(Const("congrArg", (LevelSucc(LevelParam(0)),
                                                                         LevelSucc(LevelParam(0)))),
                                                      (Implicit(Local("V")), Implicit(Local("V")),
                                                       Implicit(zv), Implicit(sum_zv),
                                                       lam_add_neg(neg_zv), Local("h3")))),
                            (), (LocalTarget("h3"),)), ()),
        # D 6.7 expands the claim to "By d", and the continuation selects 6.3 row 1.
        Sentence(operation, operation_claim, DerivedForm("6.7", 1), 1, CoreRule.HAVE_RESTATE, goal_v,
                 (Reading(operated, ReadingMode.STATED, sort_prop, eq_d, EMPTY_SCOPE),
                  raw_reading(this_ref, Local("d"), eq_d)),
                 (binder("h4", None, BinderKind.FACT, eq_d),), None,
                 (Reference(this_ref, ReferenceKind.THIS, LocalTarget("d")),),
                 Obligation(this_ref, eq_d, Reason(False, ("d",), (), ()), TermJustification(),
                            (LocalTarget("d"),), (LocalTarget("d"),)), ()),
        Sentence(hence, hence_head, DerivedForm("6.3", 2), 0, CoreRule.SUFFICES, goal_v,
                 (Reading(hence_claim, ReadingMode.STATED, sort_prop, claim, EMPTY_SCOPE),), (), None, (),
                 Obligation(hence, Pi(claim, goal_v), plain,
                            SuppliedJustification(apply(Const("Eq.symm", (LevelSucc(LevelParam(0)),)),
                                                        (Local("V"), zero_v, zv))),
                            (), ()), ()),
        Sentence(hence, hence_proof, DerivedForm("6.3", 2), 1, CoreRule.SHOW, claim, final_readings, (), None,
                 (Reference(hence_this, ReferenceKind.THIS, final_fact),),
                 Obligation(hence_just, claim, Reason(True, (), (), ()), CloserJustification("rw"),
                            (final_fact,), rewrites), ()),
    )
    digest = hashlib.sha256(text).hexdigest()
    native = captured_run("artaLean", "indexed accepted")
    return Record(
        schema=SCHEMA, side=Side.ARTA_LEAN,
        invocation=Invocation(InvocationKind.INDEXED, None, None),
        pin="0" * 64, case="m-zero_smul", theorem="Corpus.Axler.zero_smul",
        inputs=(Input(InputRole.MANUSCRIPT, MANUSCRIPT, digest, None),),
        diagnostics=(), statement=statement, proof=proof,
        native=read_arta_lean_native(native.record, native.exit), observer_evidence=None)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the committed fixture")
    arguments = parser.parse_args()
    rendered = render_record(build())
    parsed = parse_record(rendered)
    if not isinstance(parsed, Record):
        print(f"the built record does not parse: {parsed}", file=sys.stderr)
        return 1
    if arguments.check:
        if OUTPUT.read_bytes() != rendered:
            print(f"{OUTPUT} is stale; rebuild it", file=sys.stderr)
            return 1
        return 0
    temporary = OUTPUT.with_suffix(".json.tmp")
    temporary.write_bytes(rendered)
    temporary.replace(OUTPUT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
