"""Unittest entry point for the independent RenderDocument comparison test."""
from __future__ import annotations

import copy
import json
import tempfile
import unittest
from pathlib import Path
from typing import cast

from scripts.compare_render_document import (
    CHECKER_DIR,
    PROBE_LEAN,
    TOOL,
    ComparisonSummary,
    JsonObj,
    _run_cmd,
    compare_doc_with_probe,
    compare_one_file,
    format_summary,
)


class TestRenderDocumentComparison(unittest.TestCase):
    """Independent comparison of the document against `dev justifications`, `AuthorReading` root test, and `Certify.{Core,Tokens}`."""

    def test_exact_span_and_phrase_join_rejection(self) -> None:
        """Exact tree-node span matching fails on containment-only trees and on joins swallowing a reader phrase."""
        src = "Let a, b ∈ Nat"
        raw = src.encode("utf-8")
        let_lo, let_hi = 0, len(b"Let")
        a_lo = raw.index(b"a")
        a_hi = a_lo + 1
        comma_lo = raw.index(b",")
        comma_hi = comma_lo + 1
        b_lo = raw.index(b"b")
        b_hi = b_lo + 1
        mem_bytes = "∈".encode("utf-8")
        mem_lo = raw.index(mem_bytes)
        mem_hi = mem_lo + len(mem_bytes)
        nat_lo = raw.index(b"Nat")
        nat_hi = nat_lo + len(b"Nat")

        probe: JsonObj = {
            "knownForms": ["Arta.letSentence"],
            "coreRefusals": [],
            "justifications": [],
            "discharges": [],
            "proseSpans": [[let_lo, let_hi]],
            "binderSpans": [[a_lo, a_hi], [b_lo, b_hi]],
            "localFVarSpans": [],
            "sentences": [
                {
                    "form": "Arta.letSentence",
                    "start": 0,
                    "stop": len(raw),
                    "slots": [
                        {
                            "start": nat_lo,
                            "stop": nat_hi,
                            "role": "value",
                            "exact": True,
                            "pureLabel": False,
                            "terms": [[nat_lo, nat_hi]],
                            "binders": [],
                            "words": [],
                            "skipped": [],
                        }
                    ],
                    "citations": [],
                }
            ],
        }

        def _make_doc(inline_items: list[JsonObj]) -> JsonObj:
            return {
                "elements": [
                    {
                        "kind": "result",
                        "span": {"start": 0, "end": len(raw)},
                        "parts": [
                            {
                                "kind": "proofStep",
                                "span": {"start": 0, "end": len(raw)},
                                "inline": inline_items,
                                "justification": None,
                                "children": [],
                            }
                        ],
                    }
                ]
            }

        clean_tree: JsonObj = {
            "kind": "node",
            "nodeKind": "infix",
            "op": "∈",
            "prec": 50,
            "span": {"start": a_lo, "end": nat_hi},
            "children": [
                {
                    "kind": "node",
                    "nodeKind": "group",
                    "op": None,
                    "prec": None,
                    "span": {"start": a_lo, "end": b_hi},
                    "children": [
                        {"kind": "ident", "span": {"start": a_lo, "end": a_hi}, "name": "a", "quoted": False, "inTactic": False},
                        {"kind": "symbol", "span": {"start": comma_lo, "end": comma_hi}, "role": "separator", "prec": None},
                        {"kind": "whitespace", "span": {"start": comma_hi, "end": b_lo}},
                        {"kind": "ident", "span": {"start": b_lo, "end": b_hi}, "name": "b", "quoted": False, "inTactic": False},
                    ],
                },
                {"kind": "whitespace", "span": {"start": b_hi, "end": mem_lo}},
                {"kind": "symbol", "span": {"start": mem_lo, "end": mem_hi}, "role": "infixRel", "prec": 50},
                {"kind": "whitespace", "span": {"start": mem_hi, "end": nat_lo}},
                {"kind": "ident", "span": {"start": nat_lo, "end": nat_hi}, "name": "Nat", "quoted": False, "inTactic": False},
            ],
        }
        clean_doc = _make_doc(
            [
                {"kind": "prose", "span": {"start": let_lo, "end": let_hi}},
                {"kind": "whitespace", "span": {"start": let_hi, "end": a_lo}},
                {"kind": "formula", "span": {"start": a_lo, "end": nat_hi}, "role": "binder", "display": None, "tree": clean_tree},
            ]
        )

        # 1. Clean joined formula passes and reports joined_formulas == 1.
        s_clean = ComparisonSummary()
        compare_doc_with_probe("synthetic.lean", raw, clean_doc, probe, s_clean)
        st_clean = s_clean.by_form["Arta.letSentence"]
        self.assertEqual(st_clean.disagree, 0, format_summary(s_clean))
        self.assertEqual(st_clean.formula_missing, 0)
        self.assertEqual(st_clean.binder_missing, 0)
        self.assertEqual(st_clean.prose_as_formula, 0)
        self.assertEqual(st_clean.joined_formulas, 1)
        self.assertIn("joined=1", format_summary(s_clean))

        # 2. Containment without exact child nodes fails (would have passed under old `_contains`).
        opaque_tree: JsonObj = {
            "kind": "symbol",
            "span": {"start": a_lo, "end": nat_hi},
            "role": "other",
            "prec": None,
        }
        opaque_doc = _make_doc(
            [
                {"kind": "prose", "span": {"start": let_lo, "end": let_hi}},
                {"kind": "whitespace", "span": {"start": let_hi, "end": a_lo}},
                {"kind": "formula", "span": {"start": a_lo, "end": nat_hi}, "role": "binder", "display": None, "tree": opaque_tree},
            ]
        )
        s_opaque = ComparisonSummary()
        compare_doc_with_probe("synthetic.lean", raw, opaque_doc, probe, s_opaque)
        st_opaque = s_opaque.by_form["Arta.letSentence"]
        self.assertEqual(st_opaque.disagree, 1, "containment-only node must fail exact span match")
        self.assertEqual(st_opaque.formula_missing, 1)
        self.assertEqual(st_opaque.binder_missing, 2)

        # 3. Join that includes a word the reader called a phrase (`Let`) fails even when exact child nodes exist.
        phrase_join_tree: JsonObj = {
            "kind": "node",
            "nodeKind": "group",
            "op": None,
            "prec": None,
            "span": {"start": let_lo, "end": nat_hi},
            "children": [
                {"kind": "symbol", "span": {"start": let_lo, "end": let_hi}, "role": "keyword", "prec": None},
                {"kind": "whitespace", "span": {"start": let_hi, "end": a_lo}},
                copy.deepcopy(clean_tree),
            ],
        }
        phrase_join_doc = _make_doc(
            [
                {"kind": "formula", "span": {"start": let_lo, "end": nat_hi}, "role": "binder", "display": None, "tree": phrase_join_tree},
            ]
        )
        s_phrase = ComparisonSummary()
        compare_doc_with_probe("synthetic.lean", raw, phrase_join_doc, probe, s_phrase)
        st_phrase = s_phrase.by_form["Arta.letSentence"]
        self.assertEqual(st_phrase.disagree, 1, "join swallowing reader phrase word must fail comparison")
        self.assertGreaterEqual(st_phrase.prose_as_formula, 1)
        self.assertEqual(st_phrase.formula_missing, 1)
        self.assertEqual(st_phrase.binder_missing, 2)

    def test_live_phrase_join_rejected_by_comparison(self) -> None:
        """Mutating a real rendered proof document to include a reader phrase word in a join fails comparison."""
        src = (
            "import ArtaReader\n\n"
            "namespace JoinCompareTest\n\n"
            "arta_book\n\n"
            "Theorem join_demo\n"
            "  ∀ x y : Nat, x + y = x + y\n"
            "Proof\n"
            "  Let a, b ∈ Nat\n"
            "  Then a + b = a + b, as desired\n"
            "    := rfl\n\n"
            "end JoinCompareTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "JoinCompareTest.lean"
            path.write_bytes(raw)
            rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)])
            self.assertEqual(rnd.returncode, 0, rnd.stderr + rnd.stdout)
            env_obj = cast(JsonObj, json.loads(rnd.stdout))
            self.assertEqual(env_obj.get("kind"), "checked")
            doc = cast(JsonObj, env_obj["document"])

            probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)])
            self.assertEqual(probe_proc.returncode, 0, probe_proc.stderr + probe_proc.stdout)
            probe = cast(JsonObj, json.loads(probe_proc.stdout))

            # Clean comparison passes and reports the joined `a, b ∈ Nat` formula.
            s_ok = ComparisonSummary()
            compare_doc_with_probe("JoinCompareTest.lean", raw, doc, probe, s_ok)
            self.assertEqual(s_ok.by_form["Arta.letSentence"].disagree, 0, format_summary(s_ok))
            self.assertEqual(s_ok.by_form["Arta.letSentence"].joined_formulas, 1, format_summary(s_ok))

            # Mutate `Let a, b ∈ Nat` so the formula swallows `"Let"` (a reader phrase).
            mutated = copy.deepcopy(doc)
            let_start = raw.index(b"Let a, b")
            let_end = let_start + len(b"Let")
            swallowed = False
            for el in cast(list[JsonObj], mutated["elements"]):
                if el.get("kind") != "result":
                    continue
                for part in cast(list[JsonObj], el["parts"]):
                    if part.get("kind") != "proofStep":
                        continue
                    inlines = cast(list[JsonObj], part["inline"])
                    for inl in inlines:
                        if inl.get("kind") == "formula" and inl.get("role") == "binder":
                            sp = cast(dict[str, int], inl["span"])
                            if sp["start"] > let_end and raw[let_start : sp["end"]].startswith(b"Let a, b"):
                                old_tree = copy.deepcopy(cast(JsonObj, inl["tree"]))
                                sp["start"] = let_start
                                inl["tree"] = {
                                    "kind": "node",
                                    "nodeKind": "group",
                                    "op": None,
                                    "prec": None,
                                    "span": {"start": let_start, "end": sp["end"]},
                                    "children": [
                                        {"kind": "symbol", "span": {"start": let_start, "end": let_end}, "role": "keyword", "prec": None},
                                        {"kind": "whitespace", "span": {"start": let_end, "end": cast(dict[str, int], old_tree["span"])["start"]}},
                                        old_tree,
                                    ],
                                }
                                swallowed = True
            self.assertTrue(swallowed, "failed to locate joined binder formula in live rendered document")

            s_bad = ComparisonSummary()
            compare_doc_with_probe("JoinCompareTest.lean", raw, mutated, probe, s_bad)
            st_bad = s_bad.by_form["Arta.letSentence"]
            self.assertGreater(st_bad.disagree, 0, "live phrase-swallowing join must fail comparison")
            self.assertGreater(st_bad.prose_as_formula, 0, format_summary(s_bad))

    def test_retained_part_of_a_slot_disagrees(self) -> None:
        """A document keeping only part of a reader slot disagrees.

        Ch5E line 37 keeps `S` of `S commutes with T` (a phrase: each positioned term must match),
        and line 164 keeps `A` of `A is diagonal ∧ B is diagonal` (an ordinary term: its exact node must
        exist). Each mutation must give exactly one more disagreement than the unmutated document."""
        path = CHECKER_DIR / "Corpus" / "Axler" / "Ch5E.lean"
        raw = path.read_bytes()
        rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)])
        self.assertEqual(rnd.returncode, 0, rnd.stderr)
        doc = cast(JsonObj, cast(JsonObj, json.loads(rnd.stdout))["document"])
        probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)])
        self.assertEqual(probe_proc.returncode, 0, probe_proc.stderr)
        probe = cast(JsonObj, json.loads(probe_proc.stdout))

        def _disagreements(d: JsonObj) -> dict[str, int]:
            summary = ComparisonSummary()
            compare_doc_with_probe("Corpus/Axler/Ch5E.lean", raw, d, probe, summary)
            return {k: v.disagree for k, v in summary.by_form.items()}

        def _replace_formula(d: JsonObj, span: tuple[int, int], new_items: list[JsonObj]) -> bool:
            replaced = False

            def walk(node: object) -> None:
                nonlocal replaced
                if isinstance(node, dict):
                    obj = cast(JsonObj, node)
                    inl = obj.get("inline")
                    if isinstance(inl, list):
                        items = cast(list[JsonObj], inl)
                        for i, item in enumerate(items):
                            sp = item.get("span")
                            if item.get("kind") == "formula" and isinstance(sp, dict):
                                spd = cast(dict[str, int], sp)
                                if (spd["start"], spd["end"]) == span:
                                    items[i : i + 1] = new_items
                                    replaced = True
                                    break
                    for v in obj.values():
                        walk(v)
                elif isinstance(node, list):
                    for v in cast(list[object], node):
                        walk(v)

            walk(d)
            return replaced

        def _ident(lo: int, hi: int, name: str) -> JsonObj:
            return {"kind": "ident", "span": {"start": lo, "end": hi}, "name": name, "quoted": False, "inTactic": False}

        base = _disagreements(doc)

        s37 = raw.index("First suppose S commutes with T".encode("utf-8")) + len(b"First suppose ")
        t37 = s37 + len(b"S commutes with ")
        commutes = copy.deepcopy(doc)
        self.assertTrue(_replace_formula(commutes, (t37, t37 + 1), [{"kind": "prose", "span": {"start": t37, "end": t37 + 1}}]))
        got = _disagreements(commutes)
        self.assertEqual(got.get("Arta.firstSuppose", 0), base.get("Arta.firstSuppose", 0) + 1, got)

        a164 = raw.index("A is diagonal ∧ B is diagonal".encode("utf-8"))
        e164 = a164 + len("A is diagonal ∧ B is diagonal".encode("utf-8"))
        diagonal = copy.deepcopy(doc)
        self.assertTrue(
            _replace_formula(
                diagonal,
                (a164, e164),
                [
                    {"kind": "formula", "span": {"start": a164, "end": a164 + 1}, "role": "term", "display": None,
                     "tree": _ident(a164, a164 + 1, "A")},
                    {"kind": "prose", "span": {"start": a164 + 1, "end": e164}},
                ],
            )
        )
        got = _disagreements(diagonal)
        self.assertEqual(got.get("Arta.claimMove", 0), base.get("Arta.claimMove", 0) + 1, got)

    @staticmethod
    def _replace_formula_inline(d: JsonObj, span: tuple[int, int], new_items: list[JsonObj]) -> bool:
        replaced = False

        def walk(node: object) -> None:
            nonlocal replaced
            if isinstance(node, dict):
                obj = cast(JsonObj, node)
                inl = obj.get("inline")
                if isinstance(inl, list):
                    items = cast(list[JsonObj], inl)
                    for i, item in enumerate(items):
                        sp = item.get("span")
                        if item.get("kind") == "formula" and isinstance(sp, dict):
                            spd = cast(dict[str, int], sp)
                            if (spd["start"], spd["end"]) == span:
                                items[i : i + 1] = new_items
                                replaced = True
                                break
                for v in obj.values():
                    walk(v)
            elif isinstance(node, list):
                for v in cast(list[object], node):
                    walk(v)

        walk(d)
        return replaced

    @staticmethod
    def _mark_prose_as_formula(d: JsonObj, span: tuple[int, int], name: str) -> bool:
        s_lo, s_hi = span
        replaced = False

        def walk(node: object) -> None:
            nonlocal replaced
            if isinstance(node, dict):
                obj = cast(JsonObj, node)
                inl = obj.get("inline")
                if isinstance(inl, list):
                    items = cast(list[JsonObj], inl)
                    for i, item in enumerate(items):
                        sp = item.get("span")
                        if item.get("kind") == "prose" and isinstance(sp, dict):
                            spd = cast(dict[str, int], sp)
                            lo, hi = spd["start"], spd["end"]
                            if lo <= s_lo and s_hi <= hi:
                                repl: list[JsonObj] = []
                                if lo < s_lo:
                                    repl.append({"kind": "prose", "span": {"start": lo, "end": s_lo}})
                                repl.append(
                                    {
                                        "kind": "formula",
                                        "span": {"start": s_lo, "end": s_hi},
                                        "role": "term",
                                        "display": None,
                                        "tree": {
                                            "kind": "ident",
                                            "span": {"start": s_lo, "end": s_hi},
                                            "name": name,
                                            "quoted": False,
                                            "inTactic": False,
                                        },
                                    }
                                )
                                if s_hi < hi:
                                    repl.append({"kind": "prose", "span": {"start": s_hi, "end": hi}})
                                items[i : i + 1] = repl
                                replaced = True
                                break
                for v in obj.values():
                    walk(v)
            elif isinstance(node, list):
                for v in cast(list[object], node):
                    walk(v)

        walk(d)
        return replaced

    @staticmethod
    def _ident_node(lo: int, hi: int, name: str) -> JsonObj:
        return {"kind": "ident", "span": {"start": lo, "end": hi}, "name": name, "quoted": False, "inTactic": False}

    def test_goal_reference_checks_term_and_words(self) -> None:
        """A goal reference (`the desired result holds for ℓ - 1`) checks its term and words.

        In ComparisonSequences:41-42 split in two: the unmutated control gives 0
        disagreements, while keeping only `ℓ`, making `ℓ - 1` prose, or marking `desired` as a
        formula each give 1 disagreement."""
        src_path = CHECKER_DIR / "Corpus" / "LinearAlgebraAndSequences" / "ComparisonSequences.lean"
        orig = src_path.read_text(encoding="utf-8")
        old_step = (
            "    By the induction hypothesis, U (ℓ - 1) ≤ 2 ⋅ L ∧ V (ℓ - 1) ≤ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)\n"
            "      := ih (ℓ - 1) (by omega) (by omega)\n"
        )
        new_step = (
            "    By the induction hypothesis, the desired result holds for ℓ - 1\n"
            "      := ih (ℓ - 1) (by omega)\n"
            "    We have U (ℓ - 1) ≤ 2 ⋅ L ∧ V (ℓ - 1) ≤ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)\n"
            "      := this (by omega)\n"
        )
        self.assertEqual(orig.count(old_step), 1)
        raw = orig.replace(old_step, new_step).encode("utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ComparisonSequences.lean"
            path.write_bytes(raw)
            rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)])
            self.assertEqual(rnd.returncode, 0, rnd.stderr + rnd.stdout)
            env_obj = cast(JsonObj, json.loads(rnd.stdout))
            self.assertEqual(env_obj.get("kind"), "checked", rnd.stdout[:400])
            doc = cast(JsonObj, env_obj["document"])
            probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)])
            self.assertEqual(probe_proc.returncode, 0, probe_proc.stderr + probe_proc.stdout)
            probe = cast(JsonObj, json.loads(probe_proc.stdout))

        # Control: 0 disagreements.
        s_ctrl = ComparisonSummary()
        compare_doc_with_probe("ComparisonSequences.lean", raw, doc, probe, s_ctrl)
        self.assertEqual(s_ctrl.disagreements, [], format_summary(s_ctrl))

        line_bytes = "By the induction hypothesis, the desired result holds for ℓ - 1".encode("utf-8")
        line_lo = raw.index(line_bytes)
        term_bytes = "ℓ - 1".encode("utf-8")
        t_lo = raw.index(term_bytes, line_lo)
        t_hi = t_lo + len(term_bytes)
        ell_hi = t_lo + len("ℓ".encode("utf-8"))
        d_lo = raw.index(b"desired", line_lo)
        d_hi = d_lo + len(b"desired")

        # 1. Keep only `ℓ` of `ℓ - 1`.
        keep_ell = copy.deepcopy(doc)
        self.assertTrue(
            self._replace_formula_inline(
                keep_ell,
                (t_lo, t_hi),
                [
                    {
                        "kind": "formula",
                        "span": {"start": t_lo, "end": ell_hi},
                        "role": "term",
                        "display": None,
                        "tree": self._ident_node(t_lo, ell_hi, "ℓ"),
                    },
                    {"kind": "prose", "span": {"start": ell_hi, "end": t_hi}},
                ],
            )
        )
        s_ell = ComparisonSummary()
        compare_doc_with_probe("ComparisonSequences.lean", raw, keep_ell, probe, s_ell)
        self.assertEqual(len(s_ell.disagreements), 1, format_summary(s_ell))
        self.assertEqual(s_ell.by_form["Arta.claimMove"].formula_missing, 1, format_summary(s_ell))

        # 2. Make the entire term `ℓ - 1` prose.
        term_prose = copy.deepcopy(doc)
        self.assertTrue(
            self._replace_formula_inline(
                term_prose,
                (t_lo, t_hi),
                [{"kind": "prose", "span": {"start": t_lo, "end": t_hi}}],
            )
        )
        s_prose = ComparisonSummary()
        compare_doc_with_probe("ComparisonSequences.lean", raw, term_prose, probe, s_prose)
        self.assertEqual(len(s_prose.disagreements), 1, format_summary(s_prose))
        self.assertEqual(s_prose.by_form["Arta.claimMove"].formula_missing, 1, format_summary(s_prose))

        # 3. Give `desired` a formula while keeping `ℓ - 1`.
        desired_math = copy.deepcopy(doc)
        self.assertTrue(self._mark_prose_as_formula(desired_math, (d_lo, d_hi), "desired"))
        s_word = ComparisonSummary()
        compare_doc_with_probe("ComparisonSequences.lean", raw, desired_math, probe, s_word)
        self.assertEqual(len(s_word.disagreements), 1, format_summary(s_word))
        self.assertEqual(s_word.by_form["Arta.claimMove"].word_in_formula, 1, format_summary(s_word))

    def test_unique_witness_domain_and_intro_words_checked(self) -> None:
        """The probe records a unique witness's written domain and protects introductory words.

        In shipped F049Theorem11:121, replacing `f ∈ (B₀ →ₐ[ℂ] B₁)` with `f` and prose must disagree,
        and marking `unique` as math must disagree as well."""
        path = CHECKER_DIR / "Corpus" / "OpenAIMath" / "F049Theorem11.lean"
        raw = path.read_bytes()
        rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)])
        self.assertEqual(rnd.returncode, 0, rnd.stderr + rnd.stdout)
        doc = cast(JsonObj, cast(JsonObj, json.loads(rnd.stdout))["document"])
        probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)])
        self.assertEqual(probe_proc.returncode, 0, probe_proc.stderr + probe_proc.stdout)
        probe = cast(JsonObj, json.loads(probe_proc.stdout))

        # Unmutated control: clean.
        s_ctrl = ComparisonSummary()
        compare_doc_with_probe("Corpus/OpenAIMath/F049Theorem11.lean", raw, doc, probe, s_ctrl)
        self.assertEqual(s_ctrl.disagreements, [], format_summary(s_ctrl))

        line_bytes = "Define f to be the unique f ∈ (B₀ →ₐ[ℂ] B₁) such that".encode("utf-8")
        line_lo = raw.index(line_bytes)
        bind_bytes = "f ∈ (B₀ →ₐ[ℂ] B₁)".encode("utf-8")
        b_lo = raw.index(bind_bytes, line_lo)
        b_hi = b_lo + len(bind_bytes)
        f_hi = b_lo + 1
        u_lo = raw.index(b"unique", line_lo)
        u_hi = u_lo + len(b"unique")

        # 1. Drop the written domain `(B₀ →ₐ[ℂ] B₁)` while keeping the witness `f`.
        drop_domain = copy.deepcopy(doc)
        self.assertTrue(
            self._replace_formula_inline(
                drop_domain,
                (b_lo, b_hi),
                [
                    {
                        "kind": "formula",
                        "span": {"start": b_lo, "end": f_hi},
                        "role": "binder",
                        "display": None,
                        "tree": self._ident_node(b_lo, f_hi, "f"),
                    },
                    {"kind": "prose", "span": {"start": f_hi, "end": b_hi}},
                ],
            )
        )
        s_dom = ComparisonSummary()
        compare_doc_with_probe("Corpus/OpenAIMath/F049Theorem11.lean", raw, drop_domain, probe, s_dom)
        st_dom = s_dom.by_form["Arta.definePropertiesSentence"]
        self.assertEqual(st_dom.disagree, 1, format_summary(s_dom))
        self.assertEqual(st_dom.formula_missing, 1, format_summary(s_dom))

        # 2. Mark `unique` as math while keeping `f ∈ (B₀ →ₐ[ℂ] B₁)`.
        unique_math = copy.deepcopy(doc)
        self.assertTrue(self._mark_prose_as_formula(unique_math, (u_lo, u_hi), "unique"))
        s_intro = ComparisonSummary()
        compare_doc_with_probe("Corpus/OpenAIMath/F049Theorem11.lean", raw, unique_math, probe, s_intro)
        st_intro = s_intro.by_form["Arta.definePropertiesSentence"]
        self.assertEqual(st_intro.disagree, 1, format_summary(s_intro))
        self.assertEqual(st_intro.prose_as_formula, 1, format_summary(s_intro))

        # 3. Review's combined mutation: drop domain and mark `unique` as math.
        combined = copy.deepcopy(drop_domain)
        self.assertTrue(self._mark_prose_as_formula(combined, (u_lo, u_hi), "unique"))
        s_comb = ComparisonSummary()
        compare_doc_with_probe("Corpus/OpenAIMath/F049Theorem11.lean", raw, combined, probe, s_comb)
        st_comb = s_comb.by_form["Arta.definePropertiesSentence"]
        self.assertEqual(st_comb.formula_missing, 1, format_summary(s_comb))
        self.assertEqual(st_comb.prose_as_formula, 1, format_summary(s_comb))

    def test_other_decl_counted_apart_and_arta_proof_disagrees(self) -> None:
        """Slots inside `otherDecl` are counted apart per book as
        'not lowered: ordinary Lean declaration', while the same sentence in an Arta proof with
        one part removed is still a disagreement."""
        src = (
            "import ArtaReader\n\n"
            "namespace OtherDeclCompareTest\n\n"
            "arta_book\n\n"
            "theorem ordinary_lean (a : Nat) : a + 0 = a := by\n"
            "  Then a + 0 = a, as desired\n"
            "    := rfl\n\n"
            "Theorem arta_proof\n"
            "  ∀ a : Nat, a + 0 = a\n"
            "Proof\n"
            "  Let a ∈ Nat\n"
            "  Then a + 0 = a, as desired\n"
            "    := rfl\n\n"
            "end OtherDeclCompareTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "OtherDeclCompareTest.lean"
            path.write_bytes(raw)
            rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)])
            self.assertEqual(rnd.returncode, 0, rnd.stderr + rnd.stdout)
            env_obj = cast(JsonObj, json.loads(rnd.stdout))
            self.assertEqual(env_obj.get("kind"), "checked", rnd.stdout[:400])
            doc = cast(JsonObj, env_obj["document"])
            probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)])
            self.assertEqual(probe_proc.returncode, 0, probe_proc.stderr + probe_proc.stdout)
            probe = cast(JsonObj, json.loads(probe_proc.stdout))

        # Control: otherDecl slots counted apart, 0 disagreements.
        s_ok = ComparisonSummary()
        compare_doc_with_probe("OtherDeclCompareTest.lean", raw, doc, probe, s_ok)
        text_ok = format_summary(s_ok)
        self.assertEqual(s_ok.disagreements, [], text_ok)
        self.assertEqual(s_ok.just_range_disagree, 0, text_ok)
        self.assertEqual(s_ok.other_decl_justs, 1, text_ok)
        self.assertIn("not lowered: ordinary Lean declaration", text_ok)
        self.assertIn("OtherDeclCompareTest.lean: 1", text_ok)
        self.assertEqual(s_ok.not_lowered_other_decl_by_book, {"OtherDeclCompareTest.lean": 1})

        # Same sentence in the Arta proof with part of `a + 0 = a` dropped still disagrees.
        arta_pos = raw.index(b"Theorem arta_proof")
        f_lo = raw.index(b"a + 0 = a", raw.index(b"Then ", arta_pos))
        f_hi = f_lo + len(b"a + 0 = a")
        mutated = copy.deepcopy(doc)
        self.assertTrue(
            self._replace_formula_inline(
                mutated,
                (f_lo, f_hi),
                [
                    {
                        "kind": "formula",
                        "span": {"start": f_lo, "end": f_lo + 1},
                        "role": "term",
                        "display": None,
                        "tree": self._ident_node(f_lo, f_lo + 1, "a"),
                    },
                    {"kind": "prose", "span": {"start": f_lo + 1, "end": f_hi}},
                ],
            )
        )
        s_bad = ComparisonSummary()
        compare_doc_with_probe("OtherDeclCompareTest.lean", raw, mutated, probe, s_bad)
        self.assertEqual(len(s_bad.disagreements), 1, format_summary(s_bad))
        self.assertEqual(s_bad.by_form["Arta.claimMove"].formula_missing, 1, format_summary(s_bad))
        self.assertEqual(s_bad.not_lowered_other_decl_by_book, {"OtherDeclCompareTest.lean": 1})

    def test_each_choose_arguments_are_binders(self) -> None:
        """The probe reads `eachChoose`'s arguments (`k` in `choose a k`) as
        binders, not dropped prose."""
        src = (
            "import ArtaReader\n\n"
            "namespace EachChooseCompareTest\n\n"
            "arta_book\n\n"
            "Theorem each_choose_demo\n"
            "  ∃ a : Nat → Nat, ∀ k : Nat, a k = k\n"
            "Proof\n"
            "  For each k : Nat, choose a k : Nat such that a k = k\n"
            "    := fun k ↦ ⟨k, rfl⟩\n"
            "  Then ∃ a : Nat → Nat, ∀ k : Nat, a k = k, as desired\n"
            "    := ⟨a, ‹∀ k : Nat, a k = k›⟩\n\n"
            "end EachChooseCompareTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "EachChooseCompareTest.lean"
            path.write_bytes(raw)
            rnd = _run_cmd([str(TOOL), "dev", "render-document", str(path)])
            self.assertEqual(rnd.returncode, 0, rnd.stderr + rnd.stdout)
            env_obj = cast(JsonObj, json.loads(rnd.stdout))
            self.assertEqual(env_obj.get("kind"), "checked", rnd.stdout[:400])
            doc = cast(JsonObj, env_obj["document"])
            probe_proc = _run_cmd(["lake", "env", "lean", "--run", str(PROBE_LEAN), str(path)])
            self.assertEqual(probe_proc.returncode, 0, probe_proc.stderr + probe_proc.stdout)
            probe = cast(JsonObj, json.loads(probe_proc.stdout))

        choose_lo = raw.index(b"choose a k")
        k_lo = choose_lo + len(b"choose a ")
        k_hi = k_lo + 1
        self.assertIn([k_lo, k_hi], cast(list[object], probe["binderSpans"]))
        self.assertNotIn([k_lo, k_hi], cast(list[object], probe["proseSpans"]))

        s_ok = ComparisonSummary()
        compare_doc_with_probe("EachChooseCompareTest.lean", raw, doc, probe, s_ok)
        self.assertEqual(s_ok.disagreements, [], format_summary(s_ok))
        self.assertEqual(s_ok.by_form["Arta.eachChoose"].disagree, 0, format_summary(s_ok))

        # Dropping the binder `k` to prose must now disagree as `binder_missing`.
        mutated = copy.deepcopy(doc)
        self.assertTrue(
            self._replace_formula_inline(
                mutated,
                (k_lo, k_hi),
                [{"kind": "prose", "span": {"start": k_lo, "end": k_hi}}],
            )
        )
        s_bad = ComparisonSummary()
        compare_doc_with_probe("EachChooseCompareTest.lean", raw, mutated, probe, s_bad)
        st_bad = s_bad.by_form["Arta.eachChoose"]
        self.assertEqual(st_bad.disagree, 1, format_summary(s_bad))
        self.assertEqual(st_bad.binder_missing, 1, format_summary(s_bad))

    def test_matched_slots_reported_apart_from_required(self) -> None:
        """Successful slot matches are reported separately from required slots."""
        src = "We have x = x and the desired result holds for y"
        raw = src.encode("utf-8")
        x_lo = raw.index(b"x = x")
        x_hi = x_lo + len(b"x = x")
        des_lo = raw.index(b"desired")
        des_hi = des_lo + len(b"desired")
        y_lo = raw.index(b"y")
        y_hi = y_lo + 1
        split_lo = raw.index(b"the desired")

        probe: JsonObj = {
            "knownForms": ["Arta.claimMove"],
            "coreRefusals": [],
            "justifications": [],
            "discharges": [],
            "proseSpans": [],
            "binderSpans": [],
            "localFVarSpans": [],
            "sentences": [
                {
                    "form": "Arta.claimMove",
                    "start": 0,
                    "stop": len(raw),
                    "slots": [
                        {
                            "start": x_lo,
                            "stop": x_hi,
                            "role": "statement",
                            "exact": True,
                            "pureLabel": False,
                            "terms": [[x_lo, x_hi]],
                            "binders": [],
                            "words": [],
                            "skipped": [],
                        },
                        {
                            "start": split_lo,
                            "stop": y_hi,
                            "role": "statement",
                            "exact": False,
                            "pureLabel": False,
                            "terms": [[y_lo, y_hi]],
                            "binders": [],
                            "words": [[des_lo, des_hi]],
                            "skipped": [],
                        },
                    ],
                    "citations": [],
                }
            ],
        }

        # Document fails BOTH slots: omits `x = x`, and marks `desired` as a formula while keeping `y`.
        bad_doc: JsonObj = {
            "elements": [
                {
                    "kind": "result",
                    "span": {"start": 0, "end": len(raw)},
                    "parts": [
                        {
                            "kind": "proofStep",
                            "span": {"start": 0, "end": len(raw)},
                            "inline": [
                                {"kind": "prose", "span": {"start": 0, "end": des_lo}},
                                {
                                    "kind": "formula",
                                    "span": {"start": des_lo, "end": des_hi},
                                    "role": "term",
                                    "display": None,
                                    "tree": self._ident_node(des_lo, des_hi, "desired"),
                                },
                                {"kind": "prose", "span": {"start": des_hi, "end": y_lo}},
                                {
                                    "kind": "formula",
                                    "span": {"start": y_lo, "end": y_hi},
                                    "role": "term",
                                    "display": None,
                                    "tree": self._ident_node(y_lo, y_hi, "y"),
                                },
                            ],
                            "justification": None,
                            "children": [],
                        }
                    ],
                }
            ]
        }
        s_bad = ComparisonSummary()
        compare_doc_with_probe("synthetic.lean", raw, bad_doc, probe, s_bad)
        text_bad = format_summary(s_bad)
        self.assertIn("0/1 exact matched", text_bad)
        self.assertIn("0/1 split matched", text_bad)
        st_bad = s_bad.by_form["Arta.claimMove"]
        self.assertEqual(st_bad.slots_exact, 1)
        self.assertEqual(st_bad.slots_exact_matched, 0)
        self.assertEqual(st_bad.slots_split, 1)
        self.assertEqual(st_bad.slots_split_matched, 0)
        self.assertEqual(st_bad.split_parts, 1)
        self.assertEqual(st_bad.split_parts_matched, 1)
        self.assertEqual(st_bad.split_words, 1)
        self.assertEqual(st_bad.split_words_clean, 0)

        # Clean document matches both slots.
        good_doc: JsonObj = {
            "elements": [
                {
                    "kind": "result",
                    "span": {"start": 0, "end": len(raw)},
                    "parts": [
                        {
                            "kind": "proofStep",
                            "span": {"start": 0, "end": len(raw)},
                            "inline": [
                                {"kind": "prose", "span": {"start": 0, "end": x_lo}},
                                {
                                    "kind": "formula",
                                    "span": {"start": x_lo, "end": x_hi},
                                    "role": "term",
                                    "display": None,
                                    "tree": self._ident_node(x_lo, x_hi, "x = x"),
                                },
                                {"kind": "prose", "span": {"start": x_hi, "end": y_lo}},
                                {
                                    "kind": "formula",
                                    "span": {"start": y_lo, "end": y_hi},
                                    "role": "term",
                                    "display": None,
                                    "tree": self._ident_node(y_lo, y_hi, "y"),
                                },
                            ],
                            "justification": None,
                            "children": [],
                        }
                    ],
                }
            ]
        }
        s_good = ComparisonSummary()
        compare_doc_with_probe("synthetic.lean", raw, good_doc, probe, s_good)
        text_good = format_summary(s_good)
        self.assertIn("1/1 exact matched", text_good)
        self.assertIn("1/1 split matched", text_good)
        st_good = s_good.by_form["Arta.claimMove"]
        self.assertEqual(st_good.slots_exact_matched, 1)
        self.assertEqual(st_good.slots_split_matched, 1)
        self.assertEqual(st_good.split_words_clean, 1)

    def test_ch5e_and_starter_match_independent_reader(self) -> None:
        """Smoke gate on First.lean and Ch5E.lean: catches a wrong formula in `supposeContradiction` and a term called a tactic (4 in Ch5E)."""
        summary = ComparisonSummary()
        for rel in ("starters/First.lean", "Corpus/Axler/Ch5E.lean"):
            compare_one_file(CHECKER_DIR / rel, summary, run_dev_justifications=True)
        self.assertEqual(summary.files_failed, [], format_summary(summary))
        self.assertEqual(summary.just_cli_probe_mismatch, 0, format_summary(summary))
        self.assertEqual(summary.just_range_disagree, 0, format_summary(summary))
        self.assertEqual(summary.tactic_label_disagree, 0, format_summary(summary))
        sent_disagrees = sum(
            st.disagree for k, st in summary.by_form.items() if not k.startswith("just:")
        )
        self.assertEqual(sent_disagrees, 0, format_summary(summary))
        total_joined = sum(
            st.joined_formulas for k, st in summary.by_form.items() if not k.startswith("just:")
        )
        self.assertGreater(total_joined, 0, format_summary(summary))


if __name__ == "__main__":
    unittest.main()
