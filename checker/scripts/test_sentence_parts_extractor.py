"""Tests for `ArtaReader.Certify.SentenceParts`.

Verifies:
1. Syntactic walk only (no slot elaboration, no certification).
2. Refused sentences (unread, unsupported, Core gap, Token problem, Lean tactic, nested)
   come back refused with their exact byte extent, without guessing or breaking siblings.
3. All 26 proof-sentence forms with no instance in the 40 shipped books first compared, using
   literal expected strings from each form's documentation (`sentence_parts_fixtures.py`).
4. All 7 form families where `Certify/Tokens.lean` hides mathematics in `.phrase`/`.hole`/`.dropped`.
5. Zero overlap between phrase/dropped spans and extracted math (formula/binder) spans.
6. Zero refused sentences on shipped `starters/First.lean` and `Corpus/Axler/Ch5E.lean`.
"""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from typing import Final, cast

from ArtaCore.processes import run
from scripts.sentence_parts_fixtures import (
    TOKEN_HIDDEN_7_FIXTURES,
    UNSHIPPED_26_FIXTURES,
    UNSHIPPED_26_FORMS,
    SentenceExpectation,
)

CHECKER_DIR: Final = Path(__file__).resolve().parents[1]
PROBE_LEAN: Final = CHECKER_DIR / "scripts" / "sentence_parts_probe.lean"
STARTER_FIRST: Final = CHECKER_DIR / "starters" / "First.lean"
CH5E: Final = CHECKER_DIR / "Corpus" / "Axler" / "Ch5E.lean"

JsonObj = dict[str, object]


def _as_obj(v: object, label: str = "value") -> JsonObj:
    if not isinstance(v, dict):
        raise AssertionError(f"expected JSON object for {label}, got {type(v).__name__}")
    return cast(JsonObj, v)


def _as_list(v: object, label: str = "value") -> list[object]:
    if not isinstance(v, list):
        raise AssertionError(f"expected JSON list for {label}, got {type(v).__name__}")
    return cast(list[object], v)


def _as_int(v: object, label: str = "value") -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise AssertionError(f"expected int for {label}, got {v!r}")
    return v


def _as_str(v: object, label: str = "value") -> str:
    if not isinstance(v, str):
        raise AssertionError(f"expected str for {label}, got {v!r}")
    return v


def _as_bool(v: object, label: str = "value") -> bool:
    if not isinstance(v, bool):
        raise AssertionError(f"expected bool for {label}, got {v!r}")
    return v


def _run_probe(files: list[Path], *, parse_only: bool) -> list[JsonObj]:
    cmd = ["lake", "env", "lean", "--run", str(PROBE_LEAN)]
    if parse_only:
        cmd.append("--parse-only")
    cmd.extend(str(p) for p in files)
    proc = run(
        cmd,
        cwd=CHECKER_DIR,
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"sentence_parts_probe failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    raw_items = _as_list(json.loads(proc.stdout), "probe output")
    return [_as_obj(item, "file result") for item in raw_items]


def _render_parse_only_bundle(fixtures: tuple[SentenceExpectation, ...]) -> str:
    chunks = [
        "import ArtaReader",
        "",
        "namespace SentencePartsFixtures",
        "",
    ]
    for fx in fixtures:
        chunks.append(f"Theorem fx_{fx.case_id}")
        chunks.append("  True")
        chunks.append("Proof")
        for line in fx.source_lines:
            chunks.append(f"  {line}")
        for line in fx.trailing_lines:
            chunks.append(f"  {line}")
        chunks.append("")
    chunks.append("end SentencePartsFixtures")
    chunks.append("")
    return "\n".join(chunks)


def _overlaps(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] < b[1] and b[0] < a[1]


def _assert_disjoint_phrases_and_math(tc: unittest.TestCase, sent: JsonObj, label: str) -> None:
    math_spans: list[tuple[int, int, str]] = []
    for f in _as_list(sent["formulas"], "formulas"):
        fo = _as_obj(f)
        lo, hi = _as_int(fo["start"]), _as_int(fo["stop"])
        if lo < hi:
            math_spans.append((lo, hi, f"formula:{_as_str(fo['text'])}"))
    for b in _as_list(sent["binders"], "binders"):
        bo = _as_obj(b)
        lo, hi = _as_int(bo["start"]), _as_int(bo["stop"])
        if lo < hi:
            math_spans.append((lo, hi, f"binder:{_as_str(bo['text'])}"))

    for p in _as_list(sent["phrases"], "phrases"):
        po = _as_obj(p)
        p_kind = _as_str(po["kind"])
        p_text = _as_str(po["text"])
        for sp_raw in _as_list(po["spans"], "phrase spans"):
            sp = _as_list(sp_raw)
            plo, phi = _as_int(sp[0]), _as_int(sp[1])
            if plo >= phi:
                continue
            for mlo, mhi, mdesc in math_spans:
                tc.assertFalse(
                    _overlaps((plo, phi), (mlo, mhi)),
                    f"{label}: phrase ({p_kind} {p_text!r} [{plo},{phi})) overlaps {mdesc} [{mlo},{mhi})",
                )
    for child in _as_list(sent["children"], "children"):
        co = _as_obj(child)
        if _as_str(co["status"]) == "ok":
            _assert_disjoint_phrases_and_math(tc, co, f"{label}/child")


def _assert_expectation(tc: unittest.TestCase, sent: JsonObj, fx: SentenceExpectation) -> None:
    label = f"{fx.case_id} ({fx.form}, {fx.doc_ref})"
    tc.assertEqual(_as_str(sent["status"]), "ok", f"{label}: refused: {sent}")
    tc.assertEqual(_as_str(sent["form"]), fx.form, f"{label}: wrong form")
    tc.assertEqual(_as_bool(sent["frameOnly"]), fx.frame_only, f"{label}: frameOnly mismatch")
    tc.assertEqual(
        _as_bool(sent["hasNestedBlock"]),
        fx.has_nested_block,
        f"{label}: hasNestedBlock mismatch",
    )

    inner_forms = [_as_str(x) for x in _as_list(sent["innerForms"], "innerForms")]
    for expected_inner in fx.expected_inner_forms:
        tc.assertIn(expected_inner, inner_forms, f"{label}: missing inner form {expected_inner!r} in {inner_forms}")

    ext = _as_list(sent["extent"], "extent")
    tc.assertLess(_as_int(ext[0]), _as_int(ext[1]), f"{label}: empty extent")

    formulas = [_as_obj(f) for f in _as_list(sent["formulas"], "formulas")]
    for fo in formulas:
        tc.assertTrue(_as_bool(fo["hasSyntax"]), f"{label}: formula missing live Syntax: {fo}")
    got_formulas = [(_as_str(f["text"]), _as_str(f["role"])) for f in formulas]
    tc.assertEqual(
        got_formulas,
        list(fx.expected_formulas),
        f"{label}: formulas mismatch\n  got:      {got_formulas}\n  expected: {list(fx.expected_formulas)}",
    )
    got_formula_texts = [t for t, _ in got_formulas]
    for bad in fx.forbidden_formulas:
        tc.assertNotIn(bad, got_formula_texts, f"{label}: forbidden formula {bad!r} in {got_formula_texts}")

    binders = [_as_obj(b) for b in _as_list(sent["binders"], "binders")]
    for bo in binders:
        tc.assertTrue(_as_bool(bo["hasSyntax"]), f"{label}: binder missing live Syntax: {bo}")
    got_binders = [_as_str(b["text"]) for b in binders]
    tc.assertEqual(
        got_binders,
        list(fx.expected_binders),
        f"{label}: binders mismatch\n  got:      {got_binders}\n  expected: {list(fx.expected_binders)}",
    )

    citations = [_as_obj(c) for c in _as_list(sent["citations"], "citations")]
    got_citations = [_as_str(c["text"]) for c in citations]
    for expected_cit in fx.expected_citations:
        tc.assertIn(expected_cit, got_citations, f"{label}: missing citation {expected_cit!r} in {got_citations}")

    phrases = [_as_obj(p) for p in _as_list(sent["phrases"], "phrases")]
    phrase_texts = [_as_str(p["text"]) for p in phrases]
    phrase_pieces = [
        _as_str(piece)
        for p in phrases
        for piece in _as_list(p["pieces"], "phrase pieces")
    ]
    all_phrase_tokens = set(phrase_texts) | set(phrase_pieces)
    for expected_phrase in fx.expected_phrases:
        tc.assertIn(
            expected_phrase,
            all_phrase_tokens,
            f"{label}: missing expected phrase {expected_phrase!r}\n"
            f"  phrase texts:  {phrase_texts}\n"
            f"  phrase pieces: {phrase_pieces}",
        )

    children = [_as_obj(c) for c in _as_list(sent["children"], "children")]
    tc.assertEqual(len(children), fx.expected_child_count, f"{label}: child count mismatch")
    for ch in children:
        tc.assertEqual(_as_str(ch["status"]), "ok", f"{label}: child refused: {ch}")

    _assert_disjoint_phrases_and_math(tc, sent, label)


class TestSentencePartsExtractor(unittest.TestCase):
    """Tests for `ArtaReader.Certify.SentenceParts`."""

    def test_fixture_catalog_covers_all_26_unshipped_forms(self) -> None:
        covered: set[str] = set()
        for fx in UNSHIPPED_26_FIXTURES:
            covered.add(fx.form)
            covered.update(fx.expected_inner_forms)
        missing = [form for form in UNSHIPPED_26_FORMS if form not in covered]
        self.assertEqual(missing, [], f"Missing fixtures for unshipped forms: {missing}")

    def test_syntactic_walk_without_elaboration(self) -> None:
        """Syntactic walk succeeds on ill-typed/undefined formulas without elaborating slots."""
        src = (
            "import ArtaReader\n\n"
            "namespace SyntacticOnly\n\n"
            "Theorem unelaborable_formula\n"
            "  True\n"
            "Proof\n"
            "  Suppose for a contradiction that nonexistent_symbol_xyz + 1 = definitely_unbound\n"
            "  Let u ∈ imaginary_carrier_abc\n"
            "  Then nonexistent_symbol_xyz = definitely_unbound := bogus_proof_term\n\n"
            "end SyntacticOnly\n"
        )
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "SyntacticOnly.lean"
            path.write_text(src, encoding="utf-8")
            results = _run_probe([path], parse_only=True)
        self.assertEqual(len(results), 1)
        proofs = [_as_obj(p) for p in _as_list(results[0]["proofs"])]
        self.assertEqual(len(proofs), 1)
        sents = [_as_obj(s) for s in _as_list(proofs[0]["sentences"])]
        self.assertEqual(len(sents), 3)

        # The formula is the actual proposition, never `"that"`.
        s0 = sents[0]
        self.assertEqual(_as_str(s0["status"]), "ok")
        self.assertEqual(_as_str(s0["form"]), "Arta.supposeContradiction")
        f0 = [(_as_str(_as_obj(f)["text"]), _as_str(_as_obj(f)["role"])) for f in _as_list(s0["formulas"])]
        self.assertEqual(f0, [("nonexistent_symbol_xyz + 1 = definitely_unbound", "statement")])
        self.assertTrue(_as_bool(_as_obj(_as_list(s0["formulas"])[0])["hasCoreSlot"]))

        s1 = sents[1]
        self.assertEqual(_as_str(s1["status"]), "ok")
        self.assertEqual(_as_str(s1["form"]), "Arta.letSentence")
        self.assertEqual([_as_str(_as_obj(b)["text"]) for b in _as_list(s1["binders"])], ["u"])
        self.assertEqual(
            [(_as_str(_as_obj(f)["text"]), _as_str(_as_obj(f)["role"])) for f in _as_list(s1["formulas"])],
            [("imaginary_carrier_abc", "value")],
        )

        s2 = sents[2]
        self.assertEqual(_as_str(s2["status"]), "ok")
        self.assertEqual(
            [(_as_str(_as_obj(f)["text"]), _as_str(_as_obj(f)["role"])) for f in _as_list(s2["formulas"])],
            [
                ("nonexistent_symbol_xyz = definitely_unbound", "statement"),
                ("bogus_proof_term", "justification"),
            ],
        )

    def test_refused_sentences_return_extent_without_guessing(self) -> None:
        """Refused sentences (tactic, Core gap, Token problem, nested) come back refused with exact extent."""
        src = (
            "import ArtaReader\n\n"
            "namespace RefusalFixture\n\n"
            "Theorem tactic_between_arta_sentences\n"
            "  True\n"
            "Proof\n"
            "  Suppose p\n"
            "  simp\n"
            "  Then 0 = 0 := rfl\n\n"
            "Theorem core_gaps\n"
            "  True\n"
            "Proof\n"
            "  It suffices to show that p using h\n"
            "  Similarly, b = b := rfl\n"
            "  Then 0 = 0 := rfl\n\n"
            "Theorem token_problem_and_undeclared_label\n"
            "  True\n"
            "Proof\n"
            "  (closed under addition) First suppose p\n"
            "  Then 0 = 0 := rfl\n\n"
            "Theorem nested_refusal_preserves_parent_and_siblings\n"
            "  True\n"
            "Proof\n"
            "  We claim that p\n"
            "    Suppose q\n"
            "    simp\n"
            "    Then 0 = 0 := rfl\n\n"
            "set_option arta.collectFailures true\n\n"
            "Theorem unread_sentence_refusal\n"
            "  True\n"
            "Proof\n"
            "  Suppose p\n"
            "  We consider nonsense here\n\n"
            "end RefusalFixture\n"
        )
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "RefusalFixture.lean"
            path.write_text(src, encoding="utf-8")
            results = _run_probe([path], parse_only=True)
        proofs = {_as_str(_as_obj(p)["name"]): _as_obj(p) for p in _as_list(results[0]["proofs"])}

        # 1. Ordinary Lean tactic `simp` between valid Arta sentences
        p1_sents = [_as_obj(s) for s in _as_list(proofs["tactic_between_arta_sentences"]["sentences"])]
        self.assertEqual([_as_str(s["status"]) for s in p1_sents], ["ok", "refused", "ok"])
        simp_ref = p1_sents[1]
        self.assertEqual(_as_str(simp_ref["text"]), "simp")
        simp_ext = _as_list(simp_ref["extent"])
        self.assertEqual(src[_as_int(simp_ext[0]):_as_int(simp_ext[1])], "simp")
        self.assertTrue(_as_str(simp_ref["why"]))

        # 2. Core gaps: citation without justification, and replay with justification
        p2_sents = [_as_obj(s) for s in _as_list(proofs["core_gaps"]["sentences"])]
        self.assertEqual([_as_str(s["status"]) for s in p2_sents], ["refused", "refused", "ok"])
        self.assertEqual(_as_str(p2_sents[0]["reason"]), "coreGap")
        self.assertEqual(_as_str(p2_sents[0]["text"]), "It suffices to show that p using h")
        self.assertEqual(_as_str(p2_sents[1]["reason"]), "coreGap")
        self.assertEqual(_as_str(p2_sents[1]["text"]), "Similarly, b = b := rfl")

        # 3. Undeclared multi-word label in parse-only mode -> refused with exact extent
        p3_sents = [_as_obj(s) for s in _as_list(proofs["token_problem_and_undeclared_label"]["sentences"])]
        self.assertEqual([_as_str(s["status"]) for s in p3_sents], ["refused", "ok"])
        self.assertEqual(_as_str(p3_sents[0]["text"]), "(closed under addition) First suppose p")

        # 4. Nested refusal inside `We claim` preserves enclosing sentence & siblings
        p4_sents = [_as_obj(s) for s in _as_list(proofs["nested_refusal_preserves_parent_and_siblings"]["sentences"])]
        self.assertEqual(len(p4_sents), 1)
        claim = p4_sents[0]
        self.assertEqual(_as_str(claim["status"]), "ok")
        self.assertEqual(_as_str(claim["form"]), "Arta.weClaim")
        children = [_as_obj(c) for c in _as_list(claim["children"])]
        self.assertEqual([_as_str(c["status"]) for c in children], ["ok", "refused", "ok"])
        self.assertEqual(_as_str(children[1]["text"]), "simp")

        # 5. Unparseable sentence -> refused, with the extent of what was read. A tool reads every file
        #    with the collecting of failures off, so the option gives no `Arta.unreadSentence`.
        p5_sents = [_as_obj(s) for s in _as_list(proofs["unread_sentence_refusal"]["sentences"])]
        self.assertEqual([_as_str(s["status"]) for s in p5_sents], ["ok", "refused"])
        self.assertEqual(_as_str(p5_sents[1]["form"]), "Arta.computationSentence")
        self.assertEqual(_as_str(p5_sents[1]["text"]), "We consider")
        self.assertTrue(_as_str(p5_sents[1]["why"]))
        u_ext = _as_list(p5_sents[1]["extent"])
        self.assertEqual(src[_as_int(u_ext[0]):_as_int(u_ext[1])], "We consider")

    def test_26_unshipped_forms_fixtures(self) -> None:
        """All 26 forms with no shipped instance match literal documented parts."""
        parse_only_fxs = tuple(fx for fx in UNSHIPPED_26_FIXTURES if not fx.needs_elab)
        elab_fxs = tuple(fx for fx in UNSHIPPED_26_FIXTURES if fx.needs_elab)

        with tempfile.TemporaryDirectory() as td:
            bundle_path = Path(td) / "Unshipped26.lean"
            bundle_path.write_text(_render_parse_only_bundle(parse_only_fxs), encoding="utf-8")
            results = _run_probe([bundle_path], parse_only=True)
            proofs = {_as_str(_as_obj(p)["name"]): _as_obj(p) for p in _as_list(results[0]["proofs"])}

            for fx in parse_only_fxs:
                with self.subTest(case_id=fx.case_id, form=fx.form):
                    proof_name = f"fx_{fx.case_id}"
                    self.assertIn(proof_name, proofs, f"missing proof block for {fx.case_id}")
                    sents = [_as_obj(s) for s in _as_list(proofs[proof_name]["sentences"])]
                    self.assertGreaterEqual(len(sents), 1, f"no sentences extracted for {fx.case_id}")
                    _assert_expectation(self, sents[0], fx)

            for fx in elab_fxs:
                with self.subTest(case_id=fx.case_id, form=fx.form):
                    self.assertIsNotNone(fx.theorem_source)
                    assert fx.theorem_source is not None
                    p = Path(td) / f"{fx.case_id}.lean"
                    p.write_text(fx.theorem_source, encoding="utf-8")
                    elab_res = _run_probe([p], parse_only=False)
                    self.assertEqual(_as_int(elab_res[0]["errors"]), 0, f"{fx.case_id}: elab errors")
                    elab_proofs = [_as_obj(pr) for pr in _as_list(elab_res[0]["proofs"])]
                    self.assertEqual(len(elab_proofs), 1)
                    sents = [_as_obj(s) for s in _as_list(elab_proofs[0]["sentences"])]
                    _assert_expectation(self, sents[0], fx)

    def test_7_token_hidden_math_forms_fixtures(self) -> None:
        """All 7 form families where Tokens.lean hides mathematics extract every math slot cleanly."""
        with tempfile.TemporaryDirectory() as td:
            bundle_path = Path(td) / "Hidden7.lean"
            bundle_path.write_text(_render_parse_only_bundle(TOKEN_HIDDEN_7_FIXTURES), encoding="utf-8")
            results = _run_probe([bundle_path], parse_only=True)
            proofs = {_as_str(_as_obj(p)["name"]): _as_obj(p) for p in _as_list(results[0]["proofs"])}

            for fx in TOKEN_HIDDEN_7_FIXTURES:
                with self.subTest(case_id=fx.case_id, form=fx.form):
                    proof_name = f"fx_{fx.case_id}"
                    self.assertIn(proof_name, proofs, f"missing proof block for {fx.case_id}")
                    sents = [_as_obj(s) for s in _as_list(proofs[proof_name]["sentences"])]
                    self.assertGreaterEqual(len(sents), 1)
                    _assert_expectation(self, sents[0], fx)

    def test_unique_witness_role_from_its_own_binding(self) -> None:
        """The witness's `∈ T` is a value whatever binders the predicate holds."""
        predicates = ("y = a", "for all z : Nat, y = a")
        src = "\n".join(
            ["import ArtaReader", "", "namespace UniqueRole", ""]
            + [
                line
                for i, pred in enumerate(predicates)
                for line in (
                    f"Theorem fx_{i}",
                    "  True",
                    "Proof",
                    f"  Define x to be the unique y ∈ T such that {pred} := j",
                    "",
                )
            ]
            + ["end UniqueRole", ""]
        )
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "UniqueRole.lean"
            path.write_text(src, encoding="utf-8")
            results = _run_probe([path], parse_only=True)
            self.assertEqual(_as_int(results[0]["errors"]), 0)
            proofs = [_as_obj(p) for p in _as_list(results[0]["proofs"])]
            self.assertEqual(len(proofs), len(predicates))
            for proof, pred in zip(proofs, predicates):
                with self.subTest(predicate=pred):
                    sent = _as_obj(_as_list(proof["sentences"])[0])
                    roles = [
                        (_as_str(fo["text"]), _as_str(fo["role"]))
                        for f in _as_list(sent["formulas"])
                        for fo in [_as_obj(f)]
                        if _as_str(fo["origin"]) == "uniqueType"
                    ]
                    self.assertEqual(roles, [("T", "value")])

    def test_shipped_first_and_ch5e_zero_refusals(self) -> None:
        """Shipped `starters/First.lean` and `Corpus/Axler/Ch5E.lean` extract with zero refusals."""
        results = (
            _run_probe([STARTER_FIRST], parse_only=False)
            + _run_probe([CH5E], parse_only=False)
        )
        self.assertEqual(len(results), 2)

        def walk(sent: JsonObj, file_label: str, counts: dict[str, int]) -> None:
            status = _as_str(sent["status"])
            if status != "ok":
                counts["refused"] += 1
                self.fail(f"{file_label}: unexpected refusal: {sent}")
            counts["ok"] += 1
            form = _as_str(sent["form"])
            formulas = [_as_obj(f) for f in _as_list(sent["formulas"])]
            texts = [_as_str(f["text"]) for f in formulas]
            if form == "Arta.supposeContradiction":
                counts["supposeContradiction"] += 1
                self.assertNotIn("that", texts, f"{file_label}: the word `that` read as a formula: {sent}")
                self.assertTrue(
                    any(_as_str(f["role"]) == "statement" for f in formulas),
                    f"{file_label}: missing statement formula on supposeContradiction: {sent}",
                )
            if form == "Arta.supposeSentence" and _as_str(sent["text"]).strip() == "Suppose not":
                counts["supposeNot"] += 1
                self.assertEqual(texts, [], f"{file_label}: Suppose not emitted formula: {texts}")
            _assert_disjoint_phrases_and_math(self, sent, f"{file_label}:{form}")
            for ch in _as_list(sent["children"]):
                walk(_as_obj(ch), file_label, counts)

        counts = {"ok": 0, "refused": 0, "supposeContradiction": 0, "supposeNot": 0}
        for res in results:
            label = _as_str(res["file"])
            for pr in _as_list(res["proofs"]):
                for sent in _as_list(_as_obj(pr)["sentences"]):
                    walk(_as_obj(sent), label, counts)

        self.assertGreater(counts["ok"], 150)
        self.assertEqual(counts["refused"], 0)
        self.assertGreaterEqual(counts["supposeContradiction"], 1)


if __name__ == "__main__":
    unittest.main()
