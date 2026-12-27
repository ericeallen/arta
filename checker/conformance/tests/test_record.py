# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""The record language: the worked example, every refusal, and generated round trips."""
from __future__ import annotations

import copy
import hashlib
import json
import random
import sys
import tempfile
import unittest
from collections import Counter
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Final
from unittest.mock import patch

import conformance.record as record_mod
from conformance.codec import JSON, FormatError
from fixtures.native import Capture, captured_run, captures
from fixtures.native.capture import CHECKER, SCRATCH, restore_inputs
from conformance.record import (
    TERM, App, Bound, Const, Implicit, Instance, Lam, LetIn, LevelIMax, LevelMax, LevelParam,
    LevelSucc, LevelZero, Level, Local, NatLit, Outcome, Pi, Record, Sort, StrLit, Term,
    ENGINE_CAUSES, names_in_scope, parse_record, read_engine_native, render_record)
from ArtaCore.processes import run  # fixtures.native.capture puts checker/ on the path

FIXTURE: Final = Path(__file__).resolve().parents[1] / "fixtures/zero_smul/record.json"


def fixture() -> dict[str, JSON]:
    value = json.loads(FIXTURE.read_bytes())
    assert isinstance(value, dict)
    return value


def encode(value: JSON) -> bytes:
    return json.dumps(value, ensure_ascii=False).encode()


def refusal(document: JSON) -> FormatError:
    result = parse_record(encode(document))
    assert isinstance(result, FormatError), "the document was accepted"
    return result


class WorkedExample(unittest.TestCase):
    def test_argument_wrappers_match_pinned_declarations(self) -> None:
        snapshot = json.loads(FIXTURE.with_name("binder-info.json").read_bytes())
        declarations = snapshot["declarations"]
        mismatches: Counter[tuple[str, int, str, str]] = Counter()
        root = fixture()
        for field in ("statement", "proof"):
            reading = root[field]
            for path in paths(reading):
                if path[-1] != "app":
                    continue
                application = at(reading, *path)
                assert isinstance(application, list)
                head, *arguments = application
                assert isinstance(head, dict)
                name = head.get("const")
                assert isinstance(name, str)
                positions = declarations[name]
                for index, argument in enumerate(arguments):
                    assert isinstance(argument, dict)
                    actual = ("implicit" if "imp" in argument else
                              "instance" if "inst" in argument else "explicit")
                    expected = positions[index] if index < len(positions) else "explicit"
                    if actual != expected:
                        mismatches[(name, index, actual, expected)] += 1
        self.assertFalse(mismatches, f"{sum(mismatches.values())} BinderInfo mismatches: {mismatches}")

    def test_fixture_parses_and_renders_to_the_same_bytes(self) -> None:
        raw = FIXTURE.read_bytes()
        record = parse_record(raw)
        self.assertIsInstance(record, Record, record)
        assert isinstance(record, Record)
        self.assertEqual(render_record(record), raw)

    def test_authored_chain_regions_match_the_manuscript(self) -> None:
        record = parse_record(FIXTURE.read_bytes())
        assert isinstance(record, Record) and record.proof is not None
        text = (CHECKER / record.inputs[0].path).read_bytes()
        chain = record.proof[1]
        (block,) = chain.children
        first, second, composing = block.body
        self.assertEqual(text[chain.head_span.start:chain.head_span.end], b"We have ")
        links = text[block.body_span.start:block.body_span.end]
        self.assertEqual(links, text[first.head_span.start:second.head_span.end])
        self.assertTrue(links.decode().startswith("0 • v = (0 + 0) • v"))
        self.assertTrue(links.endswith(b"VectorSpace.distributivity_over_scalars 0 0 v"))
        self.assertEqual(composing.head_span.start, block.body_span.end)
        self.assertEqual(composing.head_span.end, block.body_span.end)

    def test_a11_reference_targets_the_hidden_operation_fact(self) -> None:
        record = parse_record(FIXTURE.read_bytes())
        assert isinstance(record, Record) and record.proof is not None
        operation, claim = record.proof[2], record.proof[3]
        self.assertEqual(operation.span, claim.span)
        (derived,) = operation.introduces
        self.assertIsNone(derived.name)
        (reference,) = claim.references
        self.assertEqual(reference.kind.value, "this")
        self.assertEqual(getattr(reference.target, "binder"), derived.id)

    def test_a11_claim_restates_and_requires_the_hidden_operation_fact(self) -> None:
        claim = at(fixture(), "proof", 3)
        self.assertEqual(at(claim, "rule"), "have^restate")
        self.assertEqual(at(claim, "obligation", "reason", "facts"), ["d"])
        self.assertEqual(at(claim, "obligation", "required"), [{"local": "d"}])


def mutated(change: Callable[[dict[str, JSON]], object]) -> dict[str, JSON]:
    document = fixture()
    change(document)
    return document


def at(document: JSON, *path: str | int) -> JSON:
    for step in path:
        if isinstance(step, str):
            assert isinstance(document, dict)
            document = document[step]
        else:
            assert isinstance(document, list)
            document = document[step]
    return document


def put(document: JSON, path: tuple[str | int, ...], value: JSON) -> None:
    parent = at(document, *path[:-1])
    if isinstance(parent, dict):
        assert isinstance(path[-1], str)
        parent[path[-1]] = value
    else:
        assert isinstance(parent, list) and isinstance(path[-1], int)
        parent[path[-1]] = value


class RefusalCase(unittest.TestCase):
    def assertRefused(self, document: JSON, path: str, words: str) -> None:
        error = refusal(document)
        self.assertEqual(error.path, path, error)
        self.assertIn(words, error.message)


class ExpansionIndices(RefusalCase):
    def test_every_node_requires_its_expansion_index(self) -> None:
        for path, location in (
            (("proof", 3), "$.proof[3]"),
            (("proof", 1, "children", 0, "body", 0), "$.proof[1].children[0].body[0]"),
        ):
            with self.subTest(location=location):
                document = fixture()
                node = at(document, *path)
                assert isinstance(node, dict)
                node.pop("expansionIndex", None)
                self.assertRefused(document, location, "missing field 'expansionIndex'")

    def test_expansion_index_is_a_natural_number(self) -> None:
        for value in (-1, None, True, 1.0, "1"):
            with self.subTest(value=value):
                self.assertRefused(
                    mutated(lambda d: put(d, ("proof", 3, "expansionIndex"), value)),
                    "$.proof[3].expansionIndex", "expected a natural number")

    def test_expansion_indices_increase_between_siblings(self) -> None:
        generator = random.Random(617)
        pairs = [(0, 1)]
        for _ in range(32):
            start = generator.randrange(1000)
            pairs.append((start, start + generator.randrange(1, 1000)))
        for first, second in pairs:
            document = fixture()
            put(document, ("proof", 2, "expansionIndex"), first)
            put(document, ("proof", 3, "expansionIndex"), second)
            self.assertIsInstance(parse_record(encode(document)), Record)
            for invalid in ((first, first), (second, first)):
                with self.subTest(indices=invalid):
                    put(document, ("proof", 2, "expansionIndex"), invalid[0])
                    put(document, ("proof", 3, "expansionIndex"), invalid[1])
                    self.assertRefused(document, "$.proof[3].expansionIndex", "strictly increasing")

    def test_operation_siblings_keep_their_indices_when_one_is_absent(self) -> None:
        for index, binder in enumerate(("d", "h4")):
            with self.subTest(binder=binder):
                document = fixture()
                proof = at(document, "proof")
                assert isinstance(proof, list)
                proof[2:] = [proof[2 + index]]
                if binder == "h4":
                    # Keep the record scoped after removing d so the index can be read.
                    put(proof[2], ("readings", 1, "term"), {"local": "h3"})
                    put(proof[2], ("references", 0, "target"), {"local": "h3"})
                    put(proof[2], ("obligation", "reason", "facts"), ["h3"])
                    put(proof[2], ("obligation", "required"), [{"local": "h3"}])
                    put(proof[2], ("obligation", "uses"), [{"local": "h3"}])
                record = parse_record(encode(document))
                assert isinstance(record, Record), record
                node = at(json.loads(render_record(record)), "proof", 2)
                assert isinstance(node, dict)
                self.assertEqual(at(node, "introduces", 0, "id"), binder)
                self.assertEqual(node.get("expansionIndex"), index)


class Scopes(RefusalCase):
    def test_reading_local_binders_are_variables(self) -> None:
        document = fixture()
        binder = at(document, "proof", 2, "introduces", 0)
        assert isinstance(binder, dict)
        put(document, ("proof", 0, "readings", 0, "scope", "binders"),
            [{**binder, "id": "reading_fact", "type": {"sort": "zero"}}])
        self.assertRefused(document, "$.proof[0].readings[0].scope.binders[0].kind", "variable")

    def test_choose_property_reads_under_its_witness_and_an_index(self) -> None:
        document = fixture()
        proof = at(document, "proof")
        assert isinstance(proof, list)
        choice = copy.deepcopy(proof[2])
        assert isinstance(choice, dict)
        operand = at(choice, "readings", 0)
        assert isinstance(operand, dict)
        domain = copy.deepcopy(operand)
        domain.update(term={"local": "i"})
        index: dict[str, JSON] = {"id": "i", "name": "i", "kind": "variable",
                                  "type": {"const": "Nat", "levels": []}, "value": None,
                                  "equationFor": None, "visibility": "explicit", "reachableByName": True}
        domain["scope"] = {"witness": None, "binders": [index]}
        prop: JSON = {"sort": "zero"}
        operand.update(expected=prop, term={"app": [{"local": "x"}, {"local": "j"}]},
                       scope={"witness": "x", "binders": [{**index, "id": "j"}]})
        witness: dict[str, JSON] = {**index, "id": "x", "name": "x",
                                    "type": {"pi": [index["type"], prop]}}
        choice.update(rule="choose", form={"section": "6.11", "row": 5},
                      readings=[domain, operand], introduces=[witness], references=[])
        proof[2:] = [choice]
        result = parse_record(encode(document))
        self.assertIsInstance(result, Record, result)
        assert isinstance(result, Record)
        self.assertEqual(parse_record(render_record(result)), result)

        without_index = copy.deepcopy(document)
        put(without_index, ("proof", 2, "readings", 1, "term"), {"local": "i"})
        self.assertRefused(without_index, "$.proof[2].readings[1].term", "before it is introduced")
        in_domain = copy.deepcopy(document)
        put(in_domain, ("proof", 2, "readings", 0, "scope", "witness"), "x")
        self.assertRefused(in_domain, "$.proof[2].readings[0].scope.witness", "property")
        in_obligation = copy.deepcopy(document)
        put(in_obligation, ("proof", 2, "obligation", "formula"), {"local": "x"})
        self.assertRefused(in_obligation, "$.proof[2].obligation.formula", "before it is introduced")

        two_properties = copy.deepcopy(document)
        readings = at(two_properties, "proof", 2, "readings")
        assert isinstance(readings, list)
        readings.append({**operand, "term": {"local": "x"},
                         "scope": {"witness": "x", "binders": []}})
        self.assertRefused(two_properties, "$.proof[2].readings[2].scope.witness", "at most one")

    def test_block_cannot_introduce_its_own_binder(self) -> None:
        document = fixture()
        binder = at(document, "proof", 0, "introduces", 0)
        assert isinstance(binder, dict)
        block = ("proof", 1, "children", 0)
        put(document, (*block, "introduces"), [{**binder, "id": "private"}])
        put(document, (*block, "body", 0, "goalIn"), {"local": "private"})
        self.assertRefused(document, "$.proof[1].children[0].introduces", "block")

    def test_block_fact_does_not_escape(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 2, "goalIn"), {"local": "h1"})),
            "$.proof[2].goalIn", "before it is introduced")

    def test_block_cannot_use_the_fact_it_is_proving(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 1, "children", 0, "body", 0, "goalIn"), {"local": "h3"})),
            "$.proof[1].children[0].body[0].goalIn", "before it is introduced")

    def test_block_identity_cannot_be_reused_in_continuation(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 2, "introduces", 0, "id"), "h1")),
            "$.proof[2].introduces[0].id", "introduced twice")
        # Changing the enclosing fact reuses an ID from the preceding child.
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 1, "introduces", 0, "id"), "h1")),
            "$.proof[1].introduces[0].id", "introduced twice")

    def test_reason_cites_local_definitions_by_identity_and_kind(self) -> None:
        document = fixture()
        first = at(document, "proof", 0)
        assert isinstance(first, dict)
        first.update(rule="letDef", form={"core": "letDef"})
        definition = at(first, "introduces", 0)
        assert isinstance(definition, dict)
        definition.update(kind="definition", value={"local": "V"})
        reason = ("proof", 1, "obligation", "reason")
        put(document, reason, {"hence": False, "facts": [], "definitions": ["v"], "results": []})
        parsed = parse_record(encode(document))
        self.assertIsInstance(parsed, Record, parsed)
        assert isinstance(parsed, Record)
        self.assertEqual(parse_record(render_record(parsed)), parsed)
        wrong_kind = copy.deepcopy(document)
        put(wrong_kind, (*reason, "facts"), ["v"])
        self.assertRefused(wrong_kind, "$.proof[1].obligation.reason.facts[0]", "is not a fact")
        put(document, (*reason, "definitions"), ["V"])
        self.assertRefused(document, "$.proof[1].obligation.reason.definitions[0]", "is not a definition")

    @staticmethod
    def _cases_shadowing_document() -> dict[str, JSON]:
        document = fixture()
        nat: JSON = {"const": "Nat", "levels": []}
        prop: JSON = {"sort": "zero"}

        def binder(bid: str, name: str | None, kind: str = "variable", *,
                   reachable: bool = True) -> dict[str, JSON]:
            return {"id": bid, "name": name, "kind": kind, "type": prop if kind == "fact" else nat,
                    "value": None, "equationFor": None, "visibility": "explicit",
                    "reachableByName": reachable}

        def show_node(start: int, end: int, refs: list[JSON],
                      fact_id: str) -> dict[str, JSON]:
            span: JSON = {"start": start, "end": end}
            return {
                "span": span, "headSpan": span, "form": {"section": "6.3", "row": 3},
                "expansionIndex": 0, "rule": "show", "goalIn": prop, "readings": [],
                "introduces": [], "witness": None, "references": refs, "children": [],
                "obligation": {
                    "span": span, "formula": prop,
                    "reason": {"hence": False, "facts": [fact_id], "definitions": [], "results": []},
                    "justification": {"supplied": {"local": fact_id}},
                    "required": [{"local": fact_id}], "uses": [{"local": fact_id}],
                },
            }

        statement_binders = at(document, "statement", "binders")
        assert isinstance(statement_binders, list)
        statement_binders.extend([binder("n0", "n"), binder("h0", "h", "fact")])
        arm0: dict[str, JSON] = {
            "kind": "arm", "name": "inl", "bodySpan": {"start": 150, "end": 400},
            "introduces": [binder("n1", "n"), binder("h1", "h", "fact")],
            "body": [show_node(150, 400, [
                {"span": {"start": 150, "end": 151}, "kind": "label", "target": {"local": "h1"}},
                {"span": {"start": 152, "end": 155}, "kind": "formula", "target": {"local": "h0"}},
                {"span": {"start": 156, "end": 160}, "kind": "this", "target": {"local": "h0"}},
            ], "h1")],
        }
        arm1: dict[str, JSON] = {
            "kind": "arm", "name": "inr", "bodySpan": {"start": 400, "end": 662},
            "introduces": [binder("h2", None, "fact")],
            "body": [show_node(400, 662, [
                {"span": {"start": 400, "end": 401}, "kind": "label", "target": {"local": "h0"}},
                {"span": {"start": 402, "end": 406}, "kind": "this", "target": {"local": "h2"}},
            ], "h0")],
        }
        cases_node: dict[str, JSON] = {
            "span": {"start": 93, "end": 662}, "headSpan": {"start": 93, "end": 150},
            "form": {"section": "6.12", "row": 1}, "expansionIndex": 0, "rule": "cases",
            "goalIn": prop, "readings": [], "introduces": [], "witness": None,
            "references": [], "obligation": None, "children": [arm0, arm1],
        }
        document["proof"] = [cases_node]
        return document

    def test_shadowed_label_reference_is_refused(self) -> None:
        base = self._cases_shadowing_document()
        parsed = parse_record(encode(base))
        self.assertIsInstance(parsed, Record, parsed)

        # Inside arm 0 (which reuses "h"), a label reference targeting shadowed outer h0 is refused,
        # while formula/this references to h0 (present in base) remain valid (D §6.1).
        shadowed = copy.deepcopy(base)
        put(shadowed, ("proof", 0, "children", 0, "body", 0, "references", 0, "target"), {"local": "h0"})
        self.assertRefused(shadowed, "$.proof[0].children[0].body[0].references[0].target",
                           "shadowed by name 'h'")

        # A label reference targeting a hidden (name=None) binder is refused.
        hidden = copy.deepcopy(base)
        put(hidden, ("proof", 0, "children", 1, "body", 0, "references", 0, "target"), {"local": "h2"})
        self.assertRefused(hidden, "$.proof[0].children[1].body[0].references[0].target",
                           "not reachable by name")

        # A label reference targeting a binder with reachableByName=False is refused.
        unreachable = copy.deepcopy(base)
        put(unreachable, ("statement", "binders", 4, "reachableByName"), False)
        self.assertRefused(unreachable, "$.proof[0].children[1].body[0].references[0].target",
                           "not reachable by name")

    def test_arm_shadowing_lexical_name_lookup(self) -> None:
        base = self._cases_shadowing_document()
        record = parse_record(encode(base))
        self.assertIsInstance(record, Record, record)
        assert isinstance(record, Record)
        scopes = names_in_scope(record)
        # Before entering arms, lookup reaches the outer binders.
        self.assertEqual(scopes["$.proof[0]"]["n"], "n0")
        self.assertEqual(scopes["$.proof[0]"]["h"], "h0")
        # Inside arm 0, lookup reaches ONLY the arm's shadowing binders.
        self.assertEqual(scopes["$.proof[0].children[0].body[0]"]["n"], "n1")
        self.assertEqual(scopes["$.proof[0].children[0].body[0]"]["h"], "h1")
        # Inside sibling arm 1, outer binders remain reachable by name.
        self.assertEqual(scopes["$.proof[0].children[1].body[0]"]["n"], "n0")
        self.assertEqual(scopes["$.proof[0].children[1].body[0]"]["h"], "h0")
        # Hidden binder h2 has no name entry.
        self.assertNotIn("h2", scopes["$.proof[0].children[1].body[0]"].values())

        # Shadowing inside a child block does not leak into the continuation after the block.
        doc = fixture()
        stmt_binders = at(doc, "statement", "binders")
        assert isinstance(stmt_binders, list)
        stmt_binders.append({"id": "h0", "name": "h", "kind": "fact", "type": {"sort": "zero"},
                             "value": None, "equationFor": None, "visibility": "explicit",
                             "reachableByName": True})
        put(doc, ("proof", 1, "children", 0, "body", 0, "introduces", 0, "name"), "h")
        block_record = parse_record(encode(doc))
        self.assertIsInstance(block_record, Record, block_record)
        assert isinstance(block_record, Record)
        block_scopes = names_in_scope(block_record)
        self.assertEqual(block_scopes["$.proof[1].children[0].body[0]"]["h"], "h0")
        self.assertEqual(block_scopes["$.proof[1].children[0].body[1]"]["h"], "h1")
        self.assertEqual(block_scopes["$.proof[2]"]["h"], "h0")

    def test_names_in_scope_shares_parser_scope_traversal(self) -> None:
        base = self._cases_shadowing_document()
        record = parse_record(encode(base))
        self.assertIsInstance(record, Record, record)
        assert isinstance(record, Record)

        child_calls: list[record_mod._Scope] = []
        original_child = record_mod._Scope.child

        def spy_child(scope: record_mod._Scope) -> record_mod._Scope:
            child_calls.append(scope)
            return original_child(scope)

        with patch.object(record_mod._Scope, "child", spy_child):
            scopes = names_in_scope(record)

        # names_in_scope must share _Scope's child traversal with parse_record (2 arms here).
        self.assertEqual(len(child_calls), 2)
        self.assertEqual(scopes["$.proof[0].children[0].body[0]"]["h"], "h1")
        self.assertEqual(scopes["$.proof[0].children[1].body[0]"]["h"], "h0")

        # Verify parser label acceptance matches names_in_scope at both arms for all known binders.
        for arm_index in (0, 1):
            arm_path = f"$.proof[0].children[{arm_index}].body[0]"
            reachable_ids = set(scopes[arm_path].values())
            for binder_id in ("n0", "h0", "n1", "h1", "h2"):
                candidate = copy.deepcopy(base)
                put(candidate, ("proof", 0, "children", arm_index, "body", 0, "references", 0, "target"),
                    {"local": binder_id})
                parsed = parse_record(encode(candidate))
                if binder_id in reachable_ids:
                    self.assertIsInstance(parsed, Record, (arm_path, binder_id, parsed))
                else:
                    self.assertIsInstance(parsed, FormatError, (arm_path, binder_id))


class AuthoredCoverage(RefusalCase):
    def test_authored_spans_are_required(self) -> None:
        for path, location, field in (
            (("proof", 1), "$.proof[1]", "headSpan"),
            (("proof", 1, "children", 0), "$.proof[1].children[0]", "bodySpan"),
        ):
            with self.subTest(field=field):
                document = fixture()
                node = at(document, *path)
                assert isinstance(node, dict)
                del node[field]
                self.assertRefused(document, location, f"missing field '{field}'")

    def test_emptied_child_body_is_refused(self) -> None:
        document = fixture()
        put(document, ("proof", 1, "children", 0, "body"), [])
        self.assertRefused(document, "$.proof[1].children[0].body", "uncovered")

    def test_dropped_composing_show_is_refused(self) -> None:
        document = fixture()
        body = at(document, "proof", 1, "children", 0, "body")
        assert isinstance(body, list)
        body.pop()
        self.assertRefused(document, "$.proof[1].children[0].body", "composing Show")

    def test_contradiction_chain_also_requires_composing_show(self) -> None:
        document = fixture()
        put(document, ("proof", 1, "rule"), "have^arg")
        self.assertIsInstance(parse_record(encode(document)), Record)
        body = at(document, "proof", 1, "children", 0, "body")
        assert isinstance(body, list)
        body.pop()
        self.assertRefused(document, "$.proof[1].children[0].body", "composing Show")

    def test_zero_width_child_is_refused(self) -> None:
        document = fixture()
        node = at(document, "proof", 1)
        assert isinstance(node, dict)
        span = node["span"]
        assert isinstance(span, dict)
        end = span["end"]
        node.update(form={"core": "have^restate"}, headSpan=span)
        put(node, ("children", 0, "bodySpan"), {"start": end, "end": end})
        put(node, ("children", 0, "body"), [])
        self.assertRefused(document, "$.proof[1].children[0].bodySpan", "empty")

    def test_zero_width_head_must_not_be_inside_another_slot(self) -> None:
        document = fixture()
        span = at(document, "proof", 3, "headSpan")
        assert isinstance(span, dict) and isinstance(start := span["start"], int)
        put(document, ("proof", 2, "headSpan"), {"start": start + 1, "end": start + 1})
        self.assertRefused(document, "$.proof", "overlap")

    def test_dropped_first_child_sentence_is_refused(self) -> None:
        document = fixture()
        body = at(document, "proof", 1, "children", 0, "body")
        assert isinstance(body, list)
        body.pop(0)
        # Keep the surviving Show scoped so only the loss of authored coverage is tested.
        put(body[1], ("obligation", "reason", "facts"), ["h2"])
        put(body[1], ("obligation", "required"), [{"local": "h2"}])
        put(body[1], ("obligation", "uses"), [{"local": "h2"}])
        self.assertRefused(document, "$.proof[1].children[0].body", "uncovered")

    def test_composing_show_cannot_claim_authored_bytes(self) -> None:
        document = fixture()
        body = ("proof", 1, "children", 0, "body")
        put(document, (*body, 2, "headSpan"), at(document, *body, 1, "headSpan"))
        self.assertRefused(document, "$.proof[1].children[0].body", "overlap")

    def test_chain_link_keeps_its_original_slot(self) -> None:
        document = fixture()
        put(document, ("proof", 1, "children", 0, "body", 1, "expansionIndex"), 0)
        self.assertRefused(document, "$.proof[1].children[0].body[1]", "original authored Have slot")

    def test_gap_between_links_is_refused(self) -> None:
        document = fixture()
        head = at(document, "proof", 1, "children", 0, "body", 1, "headSpan")
        assert isinstance(head, dict) and isinstance(start := head["start"], int)
        head["start"] = start + 1
        self.assertRefused(document, "$.proof[1].children[0].body", "uncovered")

    def test_dropped_first_arm_leaves_a_gap_even_with_constructor_order(self) -> None:
        document = fixture()
        cases = at(document, "proof", 1)
        proof = at(document, "proof")
        assert isinstance(cases, dict) and isinstance(proof, list)
        body = at(cases, "children", 0, "body")
        assert isinstance(body, list)
        # Model two single-sentence arms with the later written arm lowered first.
        arms: list[JSON] = []
        for name, step in zip(("inr", "inl"), body[:2], strict=True):
            assert isinstance(step, dict)
            arms.append({"kind": "arm", "name": name, "introduces": [],
                         "bodySpan": step["span"], "body": [step]})
        cases.update(rule="cases", form={"core": "cases"}, introduces=[], obligation=None,
                     children=arms[::-1])
        del proof[2:]
        self.assertIsInstance(parse_record(encode(document)), Record)
        cases["children"] = [arms[1]]
        self.assertRefused(document, "$.proof", "uncovered")


class Refusals(RefusalCase):
    def test_missing_field(self) -> None:
        self.assertRefused(mutated(lambda d: d.pop("theorem")), "$", "missing field 'theorem'")

    def test_unknown_field(self) -> None:
        self.assertRefused(mutated(lambda d: d.update(extra=1)), "$", "unknown field 'extra'")

    def test_duplicate_key(self) -> None:
        raw = FIXTURE.read_bytes().replace(b'{"case":', b'{"case":"x","case":', 1)
        result = parse_record(raw)
        assert isinstance(result, FormatError)
        self.assertIn("duplicate key 'case'", result.message)

    def test_not_json_constants(self) -> None:
        result = parse_record(b'{"schema": NaN}')
        assert isinstance(result, FormatError)
        self.assertIn("NaN is not JSON", result.message)

    def test_not_utf8(self) -> None:
        result = parse_record(b'\xff')
        assert isinstance(result, FormatError)
        self.assertIn("not UTF-8", result.message)

    def test_schema(self) -> None:
        self.assertRefused(mutated(lambda d: d.update(schema="arta-reading/2")), "$.schema", "expected")

    def test_digest(self) -> None:
        self.assertRefused(mutated(lambda d: d.update(pin="ABC")), "$.pin", "SHA-256")

    def test_path_escape(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("inputs", 0, "path"), "../x")),
                           "$.inputs[0].path", "relative path")

    def test_engine_invocation_on_the_arta_lean_side(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("invocation", "kind"), "export")),
                           "$.invocation.kind", "no export invocation")

    def test_author_file_states_its_options(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("invocation", "kind"), "book")),
                           "$.invocation", "junk and proseStrict")

    def test_indexed_check_states_no_author_options(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("invocation", "junk"), "fail")),
                           "$.invocation", "junk and proseStrict")

    def test_native_belongs_to_the_side(self) -> None:
        refusal = captured_run("engine", "proof option")
        engine: JSON = {"engine": {"record": copy.deepcopy(refusal.record), "exitCode": refusal.exit}}
        self.assertRefused(mutated(lambda d: d.update(native=engine)), "$.native", "own native")

    def test_adapter_states_no_outcome(self) -> None:
        """The outcome and stages are the side's own record's, so a record cannot restate them."""
        self.assertRefused(mutated(lambda d: d.update(outcome="accepted")), "$", "unknown field")
        self.assertRefused(mutated(lambda d: d.update(stages=[])), "$", "unknown field")

    def test_native_mode_is_the_invocations(self) -> None:
        document = wrap_capture("artaLean", captured_run("artaLean", "book accepted"))
        document.update(invocation={"kind": "indexed", "junk": None, "proseStrict": None})
        self.assertRefused(document, "$.native.artaLean.record.mode", "reported mode")

    def test_native_target_is_the_theorem(self) -> None:
        self.assertRefused(mutated(lambda d: d.update(theorem="Corpus.Axler.other")),
                           "$.native.artaLean.record.target", "theorem")

    def test_native_exit_status_follows_its_status(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("native", "artaLean", "exitCode"), 1)),
                           "$.native.artaLean.record.status", "exits 0")

    def test_native_stage_names_are_the_modes(self) -> None:
        def change(document: dict[str, JSON]) -> None:
            stages = at(document, "native", "artaLean", "record", "stages")
            assert isinstance(stages, dict)
            stages["manuscript"] = stages.pop("heading")
        self.assertRefused(mutated(change), "$.native.artaLean.record.stages", "no stage 'manuscript'")

    def test_opt_outs_and_standings_are_read_whole(self) -> None:
        """Version 1 gained both fields together. An older record has neither, as the captures of
        older checkers do, and a check that stopped gives each as null."""
        cited: dict[str, JSON] = {"name": "Cited.Basics.theorem_1", "source": "Basics",
                                  "item": "Theorem 1", "notion": False}
        standing: dict[str, JSON] = {
            "declaration": "Forms.use_identity", "cited": [cited], "conjectures": ["Forms.guess"],
            "conjecturesWithin": ["Forms.other"],
            "provedCitations": [{"cited": cited, "provedBy": "Forms.proof"}],
            "chunkTheorems": [], "externalChunkTheorems": []}
        opt_out: dict[str, JSON] = {"text": 'set_option arta.types "off"', "span": None}

        def with_fields(**fields: JSON) -> dict[str, JSON]:
            document = wrap_capture("artaLean", captured_run("artaLean", "book accepted"))
            record = at(document, "native", "artaLean", "record")
            assert isinstance(record, dict)
            for name in ("optOuts", "standings"):
                record.pop(name, None)
            record.update(fields)
            return document

        complete: list[dict[str, JSON]] = [
            {}, {"optOuts": None, "standings": None}, {"optOuts": [], "standings": []},
            {"optOuts": [opt_out, {**opt_out, "span": {"line": 3, "endLine": 3}}],
             "standings": [standing]}]
        for fields in complete:
            with self.subTest(fields=fields):
                self.assertIsInstance(parse_record(encode(with_fields(**fields))), Record)
        here = "$.native.artaLean.record"
        refused: list[tuple[JSON, JSON, str, str]] = [
            (["off"], [], ".optOuts[0]", "expected an object"),
            ([{"text": "off"}], [], ".optOuts[0]", "missing field 'span'"),
            ([{**opt_out, "span": {"line": -1, "endLine": 3}}], [], ".optOuts[0].span.line", "natural"),
            ([], [{**standing, "conjectures": None}], ".standings[0].conjectures", "expected a list"),
            ([], [{**standing, "cited": [{**cited, "notion": "no"}]}],
             ".standings[0].cited[0].notion", "expected a boolean"),
            ([], [{**standing, "proved": []}], ".standings[0]", "unknown field 'proved'"),
        ]
        for opt_outs, standings, path, words in refused:
            with self.subTest(path=path):
                self.assertRefused(with_fields(optOuts=opt_outs, standings=standings), here + path, words)
        self.assertRefused(with_fields(optOuts=[]), here, "missing field 'standings'")

    def test_defective_names_a_diagnostic(self) -> None:
        def change(document: dict[str, JSON]) -> None:
            put(document, ("native", "artaLean", "record", "status"), "defective")
            put(document, ("native", "artaLean", "exitCode"), 1)
        self.assertRefused(mutated(change), "$.diagnostics", "names its diagnostic")

    def test_reference_before_introduction(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 0, "goalIn"), {"local": "h4"})),
            "$.proof[0].goalIn", "before it is introduced")

    def test_binder_introduced_twice(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 3, "introduces", 0, "id"), "d")),
            "$.proof[3].introduces[0].id", "introduced twice")

    def test_bound_variable_escapes(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 0, "goalIn"), {"bound": 0})),
            "$.proof[0].goalIn", "escapes")

    def test_application_head_is_never_an_application(self) -> None:
        nested: JSON = {"app": [{"app": [{"const": "f", "levels": []}, {"nat": "1"}]}, {"nat": "2"}]}
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 0, "goalIn"), nested)),
            "$.proof[0].goalIn.app[0]", "never an application")

    def test_numeral_is_decimal(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 0, "goalIn"), {"nat": "007"})),
            "$.proof[0].goalIn.nat", "decimal numeral")

    def test_let_carries_no_obligation(self) -> None:
        def change(document: dict[str, JSON]) -> None:
            put(document, ("proof", 0, "obligation"), at(document, "proof", 1, "obligation"))
        self.assertRefused(mutated(change), "$.proof[0].obligation", "carries no obligation")

    def test_have_carries_an_obligation(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("proof", 1, "obligation"), None)),
                           "$.proof[1].obligation", "carries an obligation")

    def test_block_justification_names_a_block_child(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 1, "obligation", "justification"), {"block": 1})),
            "$.proof[1].obligation.justification", "not a block")

    def test_only_take_has_a_witness(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("proof", 0, "witness"), {"nat": "0"})),
                           "$.proof[0].witness", "Take")

    def test_only_an_extension_form_lacks_a_rule(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("proof", 0, "rule"), None)),
                           "$.proof[0].rule", "extension form")

    def test_definition_has_a_value(self) -> None:
        self.assertRefused(
            mutated(lambda d: put(d, ("proof", 0, "introduces", 0, "kind"), "definition")),
            "$.proof[0].introduces[0].value", "only a definition")

    def test_span_order(self) -> None:
        self.assertRefused(mutated(lambda d: put(d, ("proof", 0, "span"), {"start": 5, "end": 4})),
                           "$.proof[0].span", "ends before")


def wrap_capture(side: str, entry: Capture) -> dict[str, JSON]:
    """A record around a captured native run, with the invocation its command line gives.
    The worked example supplies the other fields; only M of zero_smul keeps its reading."""
    argv = entry.argv
    document = fixture()
    if side == "artaLean":
        indexed = "--theorem" in argv
        theorem = argv[argv.index("--theorem") + 1] if indexed else "FirstBook.reflexive"
        junk = "report" if "--junk=report" in argv else "fail"
        invocation: JSON = ({"kind": "indexed", "junk": None, "proseStrict": None} if indexed else
                            {"kind": "draft" if "--not-a-book" in argv else "book", "junk": junk,
                             "proseStrict": "--prose-strict" in argv})
        reasons = entry.record["reasons"]
        assert isinstance(reasons, list)
        diagnostics: list[JSON] = [{"stage": None, "code": reason["code"], "span": None}
                                   for reason in reasons if isinstance(reason, dict)]
    else:
        theorem = argv[argv.index("--theorem") + 1]
        invocation = {"kind": "export" if "--export" in argv else "proofText",
                      "junk": None, "proseStrict": None}
        stage = entry.record["stage"]
        code = read_engine_native(entry.record, entry.exit).cause_code or "cause"
        diagnostics = [] if stage is None else [{
            "stage": stage, "code": code,
            "span": {"start": 55, "end": 83} if entry.name == "zero_smul verbatim" else None,
        }]
    document.update(side=side, invocation=invocation, theorem=theorem, diagnostics=diagnostics,
                    native={side: {"record": copy.deepcopy(entry.record), "exitCode": entry.exit}})
    for diagnostic in diagnostics:
        assert isinstance(diagnostic, dict)
        diagnostic["spanSource"] = "observer" if diagnostic["span"] is not None else None
    document["observerEvidence"] = None
    if side == "engine":
        inputs = entry.record["inputs"]
        assert isinstance(inputs, list)
        roles = ("page", "export" if "--export" in argv else "proof")
        staged: list[JSON] = []
        digests: dict[str, JSON] = {}
        for role, native_input in zip(roles, inputs[:2], strict=True):
            observed = native_input["observedSha256"] if isinstance(native_input, dict) else None
            digest = observed or "a" * 64
            staged.append({"role": role, "path": role, "sha256": digest, "observed": observed})
            digests[role] = digest
        document["inputs"] = staged
        # Only the untouched output is captured. Echo it here as synthetic observer evidence
        # to exercise the paired envelope without claiming a second process ran.
        document["observerEvidence"] = {"record": copy.deepcopy(entry.record),
                                        "exitCode": entry.exit, "inputDigests": digests}
    if theorem != "Corpus.Axler.zero_smul" or side != "artaLean":
        document.update(statement=None, proof=None)
    return document


NATIVE_STATUS: Final = {"passed": "completed", "failed": "stopped", "unreached": "unreached",
                        "unchecked": "unchecked"}


class NativeCaptures(unittest.TestCase):
    """Every native record captured from a real run parses, with the outcome its exit states."""

    def test_frozen_corpus_refuses_a_native_book_with_a_lean_suffix(self) -> None:
        # The corpus reads tracked paths. Supply the restored name to the same
        # freeze operation without changing the checkout or its Git index.
        check = run(
            [sys.executable, "-c", """
from pathlib import Path
from scripts.frozen_corpus import freeze, sources

book = Path("conformance/fixtures/native/inputs/book.lean")
freeze({**sources(Path.cwd()), book.as_posix(): book.with_suffix(".lean.txt").read_bytes()}, "test")
"""],
            cwd=CHECKER, capture_output=True, text=True,
        )
        self.assertEqual(check.returncode, 1, check.stdout + check.stderr)
        self.assertTrue(check.stderr.rstrip().endswith(
            "ValueError: unregistered text: conformance/fixtures/native/inputs/book.lean"
        ), check.stderr)

    def test_arta_lean_input_digests_match_restored_bytes(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            scratch = Path(directory)
            restore_inputs(scratch)
            restored = set(scratch.iterdir())
            used = set()
            for entry in captures("artaLean"):
                with self.subTest(entry.name):
                    submitted = Path(entry.argv[2])
                    if submitted.is_relative_to(SCRATCH):
                        path = scratch / submitted.relative_to(SCRATCH)
                        used.add(path)
                    else:
                        path = CHECKER / submitted
                    self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), entry.input_sha256)
            self.assertEqual(restored, used)

    def test_arta_lean_captures(self) -> None:
        exits = {0: "accepted", 1: "defective", 2: "unsupported", 3: "inconclusive"}
        found = captures("artaLean")
        self.assertGreaterEqual(len(found), 8)
        for entry in found:
            with self.subTest(entry.name):
                record = parse_record(encode(wrap_capture("artaLean", entry)))
                assert isinstance(record, Record), record
                self.assertEqual(record.outcome.value, exits[entry.exit])
                native = entry.record["stages"]
                assert isinstance(native, dict)
                self.assertEqual({stage.name: stage.status.value for stage in record.stages},
                                 {name: NATIVE_STATUS[str(status)] for name, status in native.items()})

    def read_with(self, name: str, fields: dict[str, JSON]) -> Record | FormatError:
        """Read a captured Arta Lean record in which `fields` take the place of what was captured. They
        give all that it says of external chunks; the captured runs name none."""
        document = wrap_capture("artaLean", captured_run("artaLean", name))
        native = at(document, "native", "artaLean", "record")
        assert isinstance(native, dict)
        native.pop("externalChunks", None)
        native.update(fields)
        return parse_record(encode(document))

    def test_author_record_states_its_external_chunks(self) -> None:
        # The fields v0.4.3 adds to an author file's record. An accepted book that rests on external
        # chunks, which its scope says, has the whole disclosure, and no other record has any of it: a
        # refused book's checks may not have run.
        disclosure: dict[str, JSON] = {
            "externalChunkChecking": "consent-only", "externalChunkWarning": "w",
            "externalChunkBoundary": "b", "externalChunkChecksStopped": ["chunk-setup"],
            "externalChunkChecksRun": ["chunk-theorem-reporting"]}
        chunks: dict[str, JSON] = {"externalChunks": ["MyBook.Chunks.A"]}
        consented: dict[str, JSON] = {"scope": "book (external chunks)"}

        defective = "validation failed, scope passed"
        accepted: tuple[tuple[str, dict[str, JSON]], ...] = (
            ("book accepted", {}), ("book accepted", {"externalChunks": []}),
            ("book accepted", {"externalChunks": None}),
            ("book accepted", {"scope": "external chunk, scope unchecked", **chunks}),
            ("book accepted", {"scope": "scope unchecked", **chunks}),
            ("book accepted", {**consented, **chunks, **disclosure}),
            (defective, {"externalChunks": []}), (defective, {**consented, **chunks}))
        for name, fields in accepted:
            with self.subTest(accepted=sorted(fields), run=name):
                self.assertIsInstance(self.read_with(name, fields), Record)
        partial = {key: value for key, value in disclosure.items() if key != "externalChunkWarning"}
        refused: tuple[tuple[str, dict[str, JSON], str], ...] = (
            ("book accepted", {"externalChunks": [], **disclosure}, "unknown field"),
            ("book accepted", disclosure, "unknown field"),
            ("book accepted", chunks, "its scope does not say so"),
            ("book accepted", {"scope": "external chunk, scope unchecked", **chunks, **disclosure},
             "unknown field"),
            (defective, {**consented, **chunks, **disclosure}, "unknown field"),
            (defective, {**consented, **chunks, "externalChunkChecking": "consent-only"},
             "unknown field"),
            (defective, {**consented, "externalChunks": []}, "names no external chunk"),
            # A book that says it rests on external chunks names them and discloses them whole.
            ("book accepted", consented, "missing field 'externalChunks'"),
            ("book accepted", {**consented, **chunks}, "missing field 'externalChunkChecking'"),
            ("book accepted", {**consented, "externalChunks": [], **disclosure},
             "names no external chunk"),
            ("book accepted", {**consented, "externalChunks": None, **disclosure},
             "names no external chunk"),
            ("book accepted", {**consented, **chunks, **partial},
             "missing field 'externalChunkWarning'"),
            ("book accepted", {"externalChunks": "MyBook.Chunks.A"}, "expected"),
            ("indexed accepted", {"externalChunks": []}, "unknown field"),
            ("indexed accepted", {**consented, **chunks, **disclosure}, "unknown field"))
        for name, fields, words in refused:
            with self.subTest(refused=sorted(fields), run=name):
                error = self.read_with(name, fields)
                assert isinstance(error, FormatError), "the record was accepted"
                self.assertIn(words, error.message)

    def test_a_scope_belongs_to_the_mode_of_its_record(self) -> None:
        # An indexed theorem's scope says whether its target was found, and an author file's says what
        # the file is. Neither mode writes the other's words.
        indexed = ("selected theorem only", "no target selected", "no verdict")
        author = ("book", "book (external chunks)", "chunk, scope unchecked",
                  "external chunk, scope unchecked", "scope unchecked", "no verdict")
        for name, own, other in (("indexed accepted", indexed, author), ("book accepted", author, indexed)):
            for scope in (*own, *other, "everything checked"):
                # A book that rests on external chunks also names them, which the test above covers.
                if scope in own and scope != "book (external chunks)":
                    with self.subTest(accepted=scope, run=name):
                        self.assertIsInstance(self.read_with(name, {"scope": scope}), Record)
                elif scope not in own:
                    with self.subTest(refused=scope, run=name):
                        error = self.read_with(name, {"scope": scope})
                        assert isinstance(error, FormatError), "the record was accepted"
                        self.assertEqual(error.path, "$.native.artaLean.record.scope")

    def test_validation_and_scope_fail_independently(self) -> None:
        entry = captured_run("artaLean", "validation failed, scope passed")
        record = parse_record(encode(wrap_capture("artaLean", entry)))
        assert isinstance(record, Record), record
        self.assertEqual([(stage.name, stage.status.value) for stage in record.stages],
                         [("frontend", "completed"), ("validation", "stopped"), ("scope", "completed")])

    def test_indexed_stages_in_running_order(self) -> None:
        entry = captured_run("artaLean", "indexed accepted")
        record = parse_record(encode(wrap_capture("artaLean", entry)))
        assert isinstance(record, Record), record
        self.assertEqual([stage.name for stage in record.stages],
                         ["selection", "parse", "heading", "produce", "kernel",
                          "independent core check", "surface check"])

    def test_indexed_choose_and_nested_block_capture_is_accepted(self) -> None:
        entry = captured_run("artaLean", "indexed choose in block")
        record = parse_record(encode(wrap_capture("artaLean", entry)))
        assert isinstance(record, Record), record
        self.assertIs(record.outcome, Outcome.ACCEPTED)
        self.assertEqual(record.theorem, "Corpus.Axler.ordered_degrees_independent")

    def test_engine_captures(self) -> None:
        outcomes = {"registered": "accepted", "unavailable noun": "unsupported",
                    "proof option": "defective", "malformed": "defective",
                    "malformed shifted": "defective", "zero_smul verbatim": "unsupported",
                    "zero_smul published": "accepted", "parallelogram paired": "accepted"}
        self.assertEqual({entry.name for entry in captures("engine")}, set(outcomes))
        for entry in captures("engine"):
            with self.subTest(entry.name):
                record = parse_record(encode(wrap_capture("engine", entry)))
                assert isinstance(record, Record), record
                self.assertEqual(record.outcome.value, outcomes[entry.name])
                stage = entry.record["stage"]
                expected = ([("kernel", "completed"), ("statement page", "completed")] if stage is None
                            else [(stage, "stopped")])
                self.assertEqual([(s.name, s.status.value) for s in record.stages], expected)


def engine_refusal() -> dict[str, JSON]:
    return wrap_capture("engine", captured_run("engine", "proof option"))


def engine_accepted() -> dict[str, JSON]:
    return wrap_capture("engine", captured_run("engine", "registered"))


class EngineRecord(RefusalCase):
    def test_observer_envelope_round_trips_separately_from_native(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))
        put(document, ("observerEvidence", "record", "inputs", 0, "file"), "observer/page.arta")
        record = parse_record(encode(document))
        assert isinstance(record, Record), record
        self.assertIs(record.outcome, Outcome.UNSUPPORTED)
        self.assertIsNone(record.native.record["occurrence"])
        self.assertEqual(json.loads(render_record(record)), document)

    def test_engine_requires_the_observer_run(self) -> None:
        document = engine_refusal()
        del document["observerEvidence"]
        self.assertRefused(document, "$", "missing field 'observerEvidence'")

    def test_null_observer_does_not_count_as_a_run(self) -> None:
        document = engine_refusal()
        document["observerEvidence"] = None
        self.assertRefused(document, "$.observerEvidence", "requires an observer run")

    def test_engine_requires_the_untouched_run(self) -> None:
        document = engine_refusal()
        del document["native"]
        self.assertRefused(document, "$", "missing field 'native'")

    def test_observer_requires_its_native_record(self) -> None:
        document = engine_refusal()
        evidence = at(document, "observerEvidence")
        assert isinstance(evidence, dict)
        del evidence["record"]
        self.assertRefused(document, "$.observerEvidence", "missing field 'record'")

    def test_observer_requires_its_input_digest(self) -> None:
        document = engine_refusal()
        evidence = at(document, "observerEvidence")
        assert isinstance(evidence, dict)
        del evidence["inputDigests"]
        self.assertRefused(document, "$.observerEvidence", "missing field 'inputDigests'")

    def test_observer_digests_must_match_all_staged_roles(self) -> None:
        for name, role in (("malformed", "page"), ("malformed", "export"), ("proof option", "proof")):
            with self.subTest(role=role):
                document = wrap_capture("engine", captured_run("engine", name))
                digests = at(document, "observerEvidence", "inputDigests")
                assert isinstance(digests, dict)
                digests[role] = "b" * 64
                self.assertRefused(document, f"$.observerEvidence.inputDigests.{role}", f"staged {role}")
                del digests[role]
                self.assertRefused(document, "$.observerEvidence.inputDigests", "every staged role")

    def test_observer_must_agree_on_verdict(self) -> None:
        document = engine_refusal()
        put(document, ("observerEvidence", "record", "verdict"), "no verdict")
        put(document, ("observerEvidence", "record", "exitCode"), 2)
        put(document, ("observerEvidence", "exitCode"), 2)
        self.assertRefused(document, "$.observerEvidence.record.verdict", "untouched run")

    def test_observer_must_agree_on_stage(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "malformed"))
        put(document, ("observerEvidence", "record", "stage"), "statement input")
        self.assertRefused(document, "$.observerEvidence.record.stage", "untouched run")

    def test_observer_span_requires_provenance(self) -> None:
        document = engine_refusal()
        put(document, ("diagnostics", 0, "span"), {"start": 55, "end": 83})
        self.assertRefused(document, "$.diagnostics[0].spanSource", "span and its source")

    def test_observer_page_digest_cannot_conflict_with_the_reported_digest(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "malformed"))
        put(document, ("observerEvidence", "record", "inputs", 0, "observedSha256"), "b" * 64)
        self.assertRefused(document, "$.observerEvidence.record.inputs", "observed page")

    def test_native_secondary_digest_is_bound_in_both_runs(self) -> None:
        for operand, kind, invocation in (("export", "export", "export"),
                                          ("proof", "proof text", "proofText")):
            for envelope in (("native", "engine"), ("observerEvidence",)):
                with self.subTest(operand=operand, envelope=envelope):
                    document = engine_accepted()
                    put(document, ("invocation", "kind"), invocation)
                    put(document, ("inputs", 1, "role"), operand)
                    if operand == "proof":
                        digests = at(document, "observerEvidence", "inputDigests")
                        assert isinstance(digests, dict)
                        digests["proof"] = digests.pop("export")
                    for peer in (("native", "engine"), ("observerEvidence",)):
                        put(document, (*peer, "record", "inputs", 1, "kind"), kind)
                    self.assertIsInstance(parse_record(encode(document)), Record)
                    put(document, (*envelope, "record", "inputs", 1, "observedSha256"), "f" * 64)
                    self.assertIn(f"observed {operand} digest", refusal(document).message)

    def test_record_cannot_invent_an_observation_for_an_unread_operand(self) -> None:
        document = engine_refusal()
        put(document, ("inputs", 1, "observed"), at(document, "inputs", 1, "sha256"))
        self.assertRefused(document, "$.inputs[1].observed", "untouched run")

    def test_early_runs_must_agree_on_which_operands_were_read(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "malformed"))
        put(document, ("observerEvidence", "record", "inputs", 1, "observedSha256"),
            at(document, "inputs", 1, "sha256"))
        self.assertRefused(document, "$.observerEvidence.record.inputs", "untouched run")

    def test_observer_must_agree_on_derived_outcome_and_cause_code(self) -> None:
        for cause, field in (("IO error in observer hook", "outcome"),
                             ("unavailable standing noun: foo", "cause")):
            with self.subTest(cause=cause):
                document = wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))
                put(document, ("observerEvidence", "record", "cause"), cause)
                self.assertRefused(document, f"$.observerEvidence.record.{field}", "untouched run")

    def test_observer_target_must_match_the_untouched_run(self) -> None:
        document = engine_accepted()
        put(document, ("observerEvidence", "record", "target"), "Corpus.Axler.other")
        self.assertRefused(document, "$.observerEvidence.record.target", "untouched run")

    def test_accepted_engine_target_must_be_the_case_theorem(self) -> None:
        document = engine_accepted()
        put(document, ("theorem",), "Corpus.Axler.other")
        self.assertRefused(document, "$.native.engine.record.target", "case theorem")

    def test_observer_native_inputs_are_parsed(self) -> None:
        controls: tuple[tuple[tuple[str | int, ...], JSON, str], ...] = (
            ((), "not a list", "expected a list"),
            ((), [None, None], "observed page digest"),
            ((0, "kind"), "other", "statement"),
            ((0, "file"), 42, "expected a string"),
            ((0, "observedSha256"), "not sha256", "SHA-256 digest"),
            ((0, "observedSha256"), None, "observed page digest"),
            ((1, "observedSha256"), None, "observed export digest"),
        )
        for path, value, reason in controls:
            with self.subTest(path=path, value=value):
                document = engine_accepted()
                put(document, ("observerEvidence", "record", "inputs", *path), value)
                self.assertIn(reason, refusal(document).message)

    def test_untouched_native_page_digest_is_checked(self) -> None:
        document = engine_accepted()
        put(document, ("native", "engine", "record", "inputs", 0, "observedSha256"), "f" * 64)
        self.assertIn("observed page digest", refusal(document).message)

    def test_installation_failure_after_target_selection_requires_a_page_digest(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "malformed"))
        for envelope in (("native", "engine"), ("observerEvidence",)):
            put(document, (*envelope, "record", "stage"), "installation")
            put(document, (*envelope, "record", "target"), document["theorem"])
            put(document, (*envelope, "record", "inputs", 0, "observedSha256"), None)
        put(document, ("inputs", 0, "observed"), None)
        self.assertIn("requires an observed page digest", refusal(document).message)

    def test_staged_roles_are_required_and_unique(self) -> None:
        for roles in (("export",), ("page", "page"), ("page",), ("page", "proof")):
            with self.subTest(roles=roles):
                document = engine_accepted()
                staged = document["inputs"]
                assert isinstance(staged, list)
                document["inputs"] = staged[:len(roles)]
                for index, role in enumerate(roles):
                    put(document, ("inputs", index, "role"), role)
                self.assertRefused(document, "$.inputs", "requires one staged page and export")

    def test_arta_lean_cannot_claim_observer_evidence(self) -> None:
        document = fixture()
        document["observerEvidence"] = engine_refusal()["observerEvidence"]
        self.assertIn("only the engine uses an observer", refusal(document).message)
        document = wrap_capture("artaLean", captured_run("artaLean", "validation failed, scope passed"))
        put(document, ("diagnostics", 0, "spanSource"), "observer")
        put(document, ("diagnostics", 0, "span"), {"start": 0, "end": 1})
        self.assertIn("only the engine uses an observer", refusal(document).message)

    def test_unlocated_diagnostic_cannot_claim_provenance(self) -> None:
        document = engine_refusal()
        put(document, ("diagnostics", 0, "spanSource"), "observer")
        self.assertRefused(document, "$.diagnostics[0].spanSource", "span and its source")

    def test_observer_exit_code_is_required_and_matches_its_record(self) -> None:
        document = engine_refusal()
        evidence = at(document, "observerEvidence")
        assert isinstance(evidence, dict)
        evidence["exitCode"] = 2
        self.assertRefused(document, "$.observerEvidence.record.exitCode", "differs")
        del evidence["exitCode"]
        self.assertRefused(document, "$.observerEvidence", "missing field 'exitCode'")

    def test_observer_native_exit_code_must_be_an_integer(self) -> None:
        document = engine_refusal()
        put(document, ("observerEvidence", "record", "exitCode"), True)
        self.assertRefused(document, "$.observerEvidence.record.exitCode", "expected an integer")

    def test_null_observer_input_digests_are_refused(self) -> None:
        document = engine_refusal()
        put(document, ("observerEvidence", "inputDigests"), None)
        self.assertIsInstance(parse_record(encode(document)), FormatError)

    def test_unsupported_heading_must_have_a_located_diagnostic(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))
        put(document, ("diagnostics", 0, "span"), None)
        put(document, ("diagnostics", 0, "spanSource"), None)
        self.assertRefused(document, "$.diagnostics", "observer span")

    def test_unsupported_heading_span_comes_from_observer(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))
        put(document, ("diagnostics", 0, "spanSource"), "native")
        self.assertRefused(document, "$.diagnostics", "observer span")

    def test_every_known_cause_has_a_captured_run(self) -> None:
        codes = {read_engine_native(entry.record, entry.exit).cause_code for entry in captures("engine")}
        self.assertLessEqual({cause.code for cause in ENGINE_CAUSES}, codes)

    def test_known_cause_names_its_code(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "unavailable noun"))
        put(document, ("diagnostics", 0, "code"), "cause")
        self.assertRefused(document, "$.diagnostics", "unavailable-standing-noun")

    def test_unlisted_stop_uses_contract_stage_code(self) -> None:
        entry = captured_run("engine", "proof option")
        native = read_engine_native(entry.record, entry.exit)
        self.assertEqual(native.cause_code, "engine-arguments")
        document = engine_refusal()
        put(document, ("diagnostics", 0, "code"), "wrong-code")
        self.assertRefused(document, "$.diagnostics", "engine-arguments")

    def test_observer_installation_must_match_modulo_reader(self) -> None:
        document = wrap_capture("engine", captured_run("engine", "parallelogram paired"))
        put(document, ("observerEvidence", "record", "installation", "readerObservedSha256"), "b" * 64)
        put(document, ("observerEvidence", "record", "installation", "reader"), {"revision": "1234567"})
        self.assertIsInstance(parse_record(encode(document)), Record)

        put(document, ("observerEvidence", "record", "installation", "bookManifestSha256"), "f" * 64)
        self.assertRefused(document, "$.observerEvidence.record.installation", "differs")

    def test_observer_installation_preserves_keys_and_json_types(self) -> None:
        # Observer-only key with null value must not be conflated with absence.
        extra_null = wrap_capture("engine", captured_run("engine", "parallelogram paired"))
        put(extra_null, ("observerEvidence", "record", "installation", "extra"), None)
        self.assertRefused(extra_null, "$.observerEvidence.record.installation", "extra")

        # Native-only key with null value must also be refused.
        native_null = wrap_capture("engine", captured_run("engine", "parallelogram paired"))
        put(native_null, ("native", "engine", "record", "installation", "extra"), None)
        self.assertRefused(native_null, "$.observerEvidence.record.installation", "extra")

        # JSON false and 0 have distinct types and must not compare equal.
        bool_vs_int = wrap_capture("engine", captured_run("engine", "parallelogram paired"))
        native_install = at(bool_vs_int, "native", "engine", "record", "installation")
        assert isinstance(native_install, dict)
        self.assertIs(native_install.get("emulation"), False)
        put(bool_vs_int, ("observerEvidence", "record", "installation", "emulation"), 0)
        self.assertRefused(bool_vs_int, "$.observerEvidence.record.installation", "emulation")

        # Nested objects/lists must preserve keys and JSON types as well.
        nested_type = wrap_capture("engine", captured_run("engine", "parallelogram paired"))
        put(nested_type, ("native", "engine", "record", "installation", "nested"), {"flag": False})
        put(nested_type, ("observerEvidence", "record", "installation", "nested"), {"flag": 0})
        self.assertRefused(nested_type, "$.observerEvidence.record.installation", "nested")

    def test_unknown_no_verdict_is_inconclusive(self) -> None:
        entry = captured_run("engine", "unavailable noun")
        record = copy.deepcopy(entry.record)
        record["cause"] = "kernel check interrupted"
        self.assertIs(read_engine_native(record, entry.exit).outcome, Outcome.INCONCLUSIVE)

    def test_exit_status_matches_the_record(self) -> None:
        document = engine_refusal()
        put(document, ("native", "engine", "exitCode"), 2)
        self.assertRefused(document, "$.native.engine.record.exitCode", "differs")

    def test_verdict_has_its_own_exit_status(self) -> None:
        document = engine_refusal()
        put(document, ("native", "engine", "exitCode"), 2)
        put(document, ("native", "engine", "record", "exitCode"), 2)
        self.assertRefused(document, "$.native.engine.record.exitCode", "exits 1")

    def test_refusal_names_an_engine_stage(self) -> None:
        document = engine_refusal()
        put(document, ("native", "engine", "record", "stage"), "manuscript")
        self.assertRefused(document, "$.native.engine.record.stage", "engine's stages")

    def test_acceptance_names_no_stage(self) -> None:
        document = engine_accepted()
        put(document, ("native", "engine", "record", "stage"), "kernel")
        self.assertRefused(document, "$.native.engine.record.stage", "names no stage")

    def test_acceptance_needs_replay_and_publication(self) -> None:
        document = engine_accepted()
        put(document, ("native", "engine", "record", "pages"), None)
        self.assertRefused(document, "$.native.engine.record", "published its pages")

    def test_engine_run_after_arguments_needs_installation_evidence(self) -> None:
        for name in ("registered", "unavailable noun"):
            for invalid in (None, "installation"):
                with self.subTest(run=name, installation=invalid):
                    document = wrap_capture("engine", captured_run("engine", name))
                    put(document, ("native", "engine", "record", "installation"), invalid)
                    self.assertRefused(document, "$.native.engine.record.installation",
                                       "installation object")

    def test_missing_engine_field(self) -> None:
        document = engine_refusal()
        record = at(document, "native", "engine", "record")
        assert isinstance(record, dict)
        del record["installation"]
        self.assertRefused(document, "$.native.engine.record", "'installation'")


def paths(document: JSON, prefix: tuple[str | int, ...] = ()) -> Iterator[tuple[str | int, ...]]:
    """Every object field in the document."""
    if isinstance(document, dict):
        for key, value in document.items():
            yield (*prefix, key)
            yield from paths(value, (*prefix, key))
    elif isinstance(document, list):
        for index, value in enumerate(document):
            yield from paths(value, (*prefix, index))


class GeneratedProperties(unittest.TestCase):
    def test_deleting_any_field_is_refused(self) -> None:
        """No field has a default: removing any one, anywhere, is a parse error."""
        original = fixture()
        candidates = [path for path in paths(original)
                      # Variant keys of one-key objects ({"local": ...}) are tags, not fields.
                      if isinstance(at(original, *path[:-1]), dict)
                      and len(at(original, *path[:-1])) > 1]  # type: ignore[arg-type]
        generator = random.Random(1830)
        for path in generator.sample(candidates, min(400, len(candidates))):
            document = copy.deepcopy(original)
            parent = at(document, *path[:-1])
            assert isinstance(parent, dict) and isinstance(path[-1], str)
            del parent[path[-1]]
            with self.subTest(path=path):
                self.assertIsInstance(parse_record(encode(document)), FormatError)

    def test_terms_round_trip(self) -> None:
        generator = random.Random(130)
        for _ in range(500):
            term = random_term(generator, depth=0, binders=0)
            rendered = TERM.render(term)
            self.assertEqual(TERM.parse(json.loads(json.dumps(rendered)), "$"), term)


def random_level(generator: random.Random, depth: int) -> Level:
    choice = generator.randrange(5 if depth < 3 else 2)
    match choice:
        case 0:
            return LevelZero()
        case 1:
            return LevelParam(generator.randrange(3))
        case 2:
            return LevelSucc(random_level(generator, depth + 1))
        case 3:
            return LevelMax(random_level(generator, depth + 1), random_level(generator, depth + 1))
        case _:
            return LevelIMax(random_level(generator, depth + 1), random_level(generator, depth + 1))


def random_term(generator: random.Random, depth: int, binders: int) -> Term:
    leaves: list[Callable[[], Term]] = [
        lambda: Local(generator.choice(["x", "h.1", "v"])),
        lambda: Const(generator.choice(["Eq", "HAdd.hAdd", "«weird name»", "ℝ"]),
                      tuple(random_level(generator, 0) for _ in range(generator.randrange(3)))),
        lambda: Sort(random_level(generator, 0)),
        lambda: NatLit(generator.choice([0, 1, 2 ** 80])),
        lambda: StrLit(generator.choice(["", "a\"b", "∀\n"])),
    ]
    if binders:
        leaves.append(lambda: Bound(generator.randrange(binders)))
    if depth >= 4 or generator.random() < 0.3:
        return generator.choice(leaves)()
    match generator.randrange(4):
        case 0:
            head = random_term(generator, 4, binders)
            while isinstance(head, App):
                head = random_term(generator, 4, binders)
            args = tuple(wrap(generator, random_term(generator, depth + 1, binders))
                         for _ in range(generator.randrange(1, 4)))
            return App(head, args)
        case 1:
            return Pi(random_term(generator, depth + 1, binders),
                      random_term(generator, depth + 1, binders + 1))
        case 2:
            return Lam(random_term(generator, depth + 1, binders),
                       random_term(generator, depth + 1, binders + 1))
        case _:
            return LetIn(random_term(generator, depth + 1, binders),
                         random_term(generator, depth + 1, binders),
                         random_term(generator, depth + 1, binders + 1))


def wrap(generator: random.Random, term: Term) -> Term | Implicit | Instance:
    choice = generator.randrange(3)
    return term if choice == 0 else Implicit(term) if choice == 1 else Instance(term)


if __name__ == "__main__":
    unittest.main()
