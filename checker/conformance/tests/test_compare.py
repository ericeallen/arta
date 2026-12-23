# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Comparator controls through the record and case boundaries."""
from __future__ import annotations

import random
import unittest
from collections.abc import Mapping
from dataclasses import replace

from conformance.cases import Case, ExpectedReading, parse_case
from conformance.codec import JSON
from conformance.compare import Relation, canonical, compare, covers
from conformance.record import (
    STATEMENT, STATEMENT_PATTERN, AnyTerm, App, Const, Implicit, Instance, LevelParam, LevelSucc,
    LevelZero, LocalTarget, NatLit, PatternLeaf, Read, ReadingMode, Record, Sort, Span, parse_record,
    render_record)
from tests.test_cases import ROOT, SAMPLE
from tests.test_record import FIXTURE, at, encode, fixture, put


def record(raw: bytes | None = None) -> Record:
    result = parse_record(FIXTURE.read_bytes() if raw is None else raw)
    assert isinstance(result, Record), result
    return result


def case() -> Case:
    result = parse_case(SAMPLE.read_bytes())
    assert isinstance(result, Case), result
    return result


def _rename(value: JSON, names: Mapping[str, str]) -> JSON:
    if isinstance(value, dict):
        return {key: inner if key == "name" else _rename(inner, names) for key, inner in value.items()}
    if isinstance(value, list):
        return [_rename(item, names) for item in value]
    if isinstance(value, str):
        return names.get(value, value)
    return value


class Comparison(unittest.TestCase):
    def test_term_wildcard_does_not_match_an_argument_wrapper(self) -> None:
        original = record()
        assert original.statement is not None
        head = Const("f", ())
        statement_pattern = STATEMENT_PATTERN.parse(STATEMENT.render(original.statement), "$")
        pattern = replace(statement_pattern, conclusion=App[PatternLeaf](head, (AnyTerm(),)))
        for relation in Relation:
            for arg, expected in ((NatLit(1), True), (Implicit(NatLit(1)), False),
                                  (Instance(NatLit(1)), False)):
                with self.subTest(relation=relation, arg=arg):
                    statement = replace(original.statement, conclusion=App(head, (arg,)))
                    differences = compare(replace(original, statement=statement),
                                          ExpectedReading(pattern, None), relation)
                    self.assertEqual(not differences, expected)
        for want, actual in ((Implicit[PatternLeaf](AnyTerm()), Implicit(NatLit(1))),
                             (Instance[PatternLeaf](AnyTerm()), Instance(NatLit(1)))):
            pattern = replace(statement_pattern, conclusion=App[PatternLeaf](head, (want,)))
            statement = replace(original.statement, conclusion=App(head, (actual,)))
            self.assertEqual(compare(replace(original, statement=statement),
                                     ExpectedReading(pattern, None), Relation.EXACT), ())

    def test_reflexive_and_invariant_under_bijective_renaming(self) -> None:
        original = record()
        self.assertEqual(canonical(canonical(original)), canonical(original))
        ids = ["F", "V", "VF", "v", "h1", "h2", "h3", "d", "h4"]
        generator = random.Random(609)
        for index in range(32):
            permutation = generator.sample(ids, len(ids))
            names = {old: f"fresh{index}_{new}" for old, new in zip(ids, permutation, strict=True)}
            renamed = record(encode(_rename(fixture(), names)))
            self.assertEqual(canonical(renamed), canonical(original))
            for relation in Relation:
                self.assertEqual(compare(renamed, original, relation), ())

    def test_expansion_siblings_align_after_either_is_dropped(self) -> None:
        original_doc = fixture()
        # The slot matters even when two nodes at the same authored span have
        # the same rule. The two nodes in 1.30 use different rules.
        put(original_doc, ("proof", 3, "rule"), "have^arg")
        original = record(encode(original_doc))
        assert original.proof is not None
        for index, binder, target_node, replacement, count in ((2, "d", 3, "h3", 6), (3, "h4", 5, "d", 5)):
            for relation in Relation:
                with self.subTest(node=index, relation=relation):
                    doc = fixture()
                    put(doc, ("proof", 3, "rule"), "have^arg")
                    proof = at(doc, "proof")
                    assert isinstance(proof, list)
                    proof[target_node] = _rename(proof[target_node], {binder: replacement})
                    proof.pop(index)
                    differences = compare(record(encode(doc)), original, relation)
                    self.assertEqual([(d.path, d.field) for d in differences if d.field == "missing"],
                                     [(f"$.proof[{index}]", "missing")])
                    self.assertEqual({d.path.split(".")[2].split("[")[0] for d in differences[1:]
                                      if d.path.startswith(f"$.proof[{target_node}].")},
                                     {"readings", "references", "obligation"})
                    self.assertEqual(len(differences), count, differences)

    def test_single_field_changes_stay_local(self) -> None:
        original = record()
        assert original.proof is not None
        for index, node in enumerate(original.proof):
            for goal in (Sort(LevelZero()), NatLit(index)):
                changed = original.proof[:index] + (replace(node, goal_in=goal),) + original.proof[index + 1:]
                (difference,) = compare(replace(original, proof=changed), original, Relation.EXACT)
                self.assertEqual((difference.path, difference.field, difference.span),
                                 (f"$.proof[{index}]", "goalIn", node.span))

    def test_expectation_omitting_a_raw_reading_is_flagged(self) -> None:
        observed = record()
        assert observed.proof is not None
        final = observed.proof[-1]
        (reference,) = final.references
        readings = tuple(reading for reading in final.readings
                         if (reading.span, reading.mode) != (reference.span, ReadingMode.RAW))
        expected = ExpectedReading(observed.statement,
                                   (*observed.proof[:-1], replace(final, readings=readings)))
        for relation in Relation:
            with self.subTest(relation=relation):
                self.assertEqual([(d.path, d.field) for d in compare(observed, expected, relation)],
                                 [("$.proof[5]", "readings")])

    def test_expectation_omitting_a_required_closer_credit_is_flagged(self) -> None:
        observed = record()
        assert observed.proof is not None
        final = observed.proof[-1]
        obligation = final.obligation
        assert obligation is not None
        required = tuple(target for target in obligation.required if target != LocalTarget("h4"))
        changed = replace(final, obligation=replace(obligation, required=required))
        expected = ExpectedReading(observed.statement, (*observed.proof[:-1], changed))
        for relation in Relation:
            with self.subTest(relation=relation):
                self.assertEqual([(d.path, d.field) for d in compare(observed, expected, relation)],
                                 [("$.proof[5].obligation", "required")])

    def test_native_result_uses_are_flagged(self) -> None:
        # M's d527d4b capture, with its local IDs spelled as in the expectation.
        scalar_identity = "Arta.Almanac.Field.ScalarField.additive_identity"
        distributivity = "Corpus.Axler.VectorSpace.distributivity_over_scalars"
        scalars = "Corpus.Axler.VectorSpace.scalars"
        doc = fixture()
        native_uses: tuple[tuple[tuple[str | int, ...], tuple[str, ...], tuple[str, ...]], ...] = (
            (("proof", 1), (),
             ("congrArg", "ArtaCore.Rule.note", scalar_identity, distributivity, "Eq.refl", scalars)),
            (("proof", 1, "children", 0, "body", 0), (), ("congrArg", scalar_identity, "Eq.refl", scalars)),
            (("proof", 1, "children", 0, "body", 1), (), (distributivity,)),
            (("proof", 1, "children", 0, "body", 2), ("h1", "h2"), (scalars,)),
            (("proof", 2), ("h3",), ("congrArg", scalars)),
            (("proof", 3), ("d",), ()),
            (("proof", 4), (), (scalars, "Eq.symm")),
            (("proof", 5), ("h4",),
             ("Corpus.Axler.VectorSpace.associativity", "Corpus.Axler.VectorSpace.additive_identity",
              "congrArg", "Corpus.Axler.inverse_equation", scalars)),
        )
        for path, locals_, globals_ in native_uses:
            uses: list[JSON] = [{"local": name} for name in locals_]
            uses.extend({"global": name} for name in globals_)
            put(doc, (*path, "obligation", "uses"), uses)
        observed, expected = record(encode(doc)), record()
        for relation in Relation:
            with self.subTest(relation=relation):
                self.assertEqual([(d.path, d.field) for d in compare(observed, expected, relation)], [
                    ("$.proof[1].obligation", "uses"),
                    ("$.proof[1].children[0].body[0].obligation", "uses"),
                    ("$.proof[1].children[0].body[2].obligation", "uses"),
                    ("$.proof[2].obligation", "uses"),
                    ("$.proof[4].obligation", "uses"),
                    ("$.proof[5].obligation", "uses"),
                ])

    def test_erasure_ignores_only_instance_arguments_and_levels_of_constants(self) -> None:
        base = record()
        statement = base.statement
        assert statement is not None
        generator = random.Random(616)
        for _ in range(32):
            literal = NatLit(generator.randrange(100))
            original = App(Const("f", (LevelZero(),)), (Implicit(literal), literal))
            other = App(Const("f", (LevelParam(0),)), (Implicit(literal), Instance(Const("inst", ())), literal))
            want = replace(base, statement=replace(statement, conclusion=original))
            got = replace(base, statement=replace(statement, conclusion=other))
            self.assertEqual(compare(got, want, Relation.ERASED), ())
            self.assertTrue(compare(got, want, Relation.EXACT))
            for changed in (
                App(Const("g", ()), (Implicit(literal), literal)),
                App(Const("f", ()), (Implicit(NatLit(literal.value + 1)), literal)),
                App(Const("f", ()), (Implicit(literal), NatLit(literal.value + 1))),
                App(Const("f", ()), (Implicit(literal), App(Const("coe", ()), (literal,)))),
            ):
                got = replace(base, statement=replace(statement, conclusion=changed))
                self.assertTrue(compare(got, want, Relation.ERASED))
        prop = replace(base, statement=replace(statement, conclusion=Sort(LevelZero())))
        type_ = replace(base, statement=replace(statement, conclusion=Sort(LevelSucc(LevelZero()))))
        self.assertTrue(compare(type_, prop, Relation.ERASED))

    def test_pattern_uses_observed_reading_and_refuses_unresolved_span(self) -> None:
        base = record()
        expected = case().expected
        assert isinstance(expected, ExpectedReading) and base.statement is not None
        self.assertEqual(compare(base, expected, Relation.ERASED), ())
        changed = replace(base, statement=replace(base.statement, conclusion=Const("Other", ())))
        self.assertTrue(compare(changed, expected, Relation.ERASED))
        assert expected.statement is not None
        read_again = replace(expected.statement.readings[0], span=Span(56, 84))
        missing = replace(expected, statement=replace(expected.statement,
                                                      readings=(read_again,),
                                                      conclusion=Read(Span(56, 84))))
        differences = compare(base, missing, Relation.ERASED)
        self.assertIn({"readings": 0}, [d.observed for d in differences])

    def test_valid_scoped_records_round_trip_after_canonicalization(self) -> None:
        normalized = canonical(record())
        self.assertEqual(parse_record(render_record(normalized)), normalized)

    def test_coverage_detects_a_missing_authored_sentence(self) -> None:
        base = record()
        assert base.proof is not None
        text = (ROOT.parent / case().text).read_bytes()
        region = Span(base.proof[0].span.start, base.proof[-1].span.end)
        control = replace(case(), proof_region=region)
        self.assertEqual(covers(base, control, text), ())
        changed = replace(base, proof=base.proof[1:])
        (difference,) = covers(changed, control, text)
        self.assertEqual(difference.span, Span(region.start, base.proof[1].span.start))
        prefix = Span(0, base.proof[1].span.start)
        self.assertEqual(covers(base, control, text, last_good_prefix=prefix), ())
        self.assertNotEqual(covers(changed, control, text, last_good_prefix=prefix), ())

    def test_comments_in_outer_gap_must_close(self) -> None:
        base = record()
        assert base.proof is not None
        span = base.proof[0].span
        for gap in (b" -- note\n /- /- nested -/ -/ ", b" /- unclosed "):
            with self.subTest(gap=gap):
                control = replace(case(), proof_region=Span(0, span.end))
                text = gap.rjust(span.start, b" ") + b"written".ljust(span.end - span.start, b" ")
                result = covers(replace(base, proof=base.proof[:1]), control, text)
                self.assertEqual(bool(result), b"unclosed" in gap)
