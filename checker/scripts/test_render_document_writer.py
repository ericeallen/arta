"""Controls of the document's writer and of its commands.

Tests `ArtaRender.Document` (`arta-render-doc/1`), `ArtaCli.RenderDocument`,
`arta-lean dev render-document`, and `arta-lean dev verify-digests`.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Final, cast

from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run

CHECKER_DIR: Final = Path(__file__).resolve().parents[1]
TOOL: Final = CHECKER_DIR / "arta-lean"
TOOL_BIN: Final = CHECKER_DIR / ".lake" / "build" / "bin" / "arta-lean"
DOC_LEAN: Final = CHECKER_DIR / "ArtaRender" / "Document.lean"
DOC_OLEAN: Final = CHECKER_DIR / ".lake" / "build" / "lib" / "lean" / "ArtaRender" / "Document.olean"
CH3E: Final = CHECKER_DIR / "Corpus" / "Axler" / "Ch3E.lean"
CH4: Final = CHECKER_DIR / "Corpus" / "Axler" / "Ch4.lean"
CH5A: Final = CHECKER_DIR / "Corpus" / "Axler" / "Ch5A.lean"
CH5E: Final = CHECKER_DIR / "Corpus" / "Axler" / "Ch5E.lean"
GROUP_LEAN: Final = CHECKER_DIR / "ArtaReader" / "Almanac" / "Group.lean"
CHAPTERS_1_TO_6: Final = CHECKER_DIR / "Corpus" / "Axler" / "Chapters1To6.lean"
QUOTIENT_SPACES: Final = CHECKER_DIR / "Corpus" / "Axler" / "QuotientSpaces.lean"
STARTER_FIRST: Final = CHECKER_DIR / "starters" / "First.lean"

JsonObj = dict[str, object]

DOCSTRING_SPANS: Final[tuple[tuple[str, str], ...]] = (
    ("map_with_composition", "h ↦ Orchard.mk (graft ∘ h)"),
    ("signature_with_algebra_equivalence", "G.hedgeOfBed b : G.Ψ b ≃* (G.F b ≃ₐ[G.R] G.F b)"),
    ("signature_with_units", "G.bedMulEquiv b : G.Ψ b ≃* (Plot (G.n₁ b))ˣ"),
    (
        "ring_hom_ascription",
        "Ψ w = (graft.comp (G.hedgeOfBed b w).toVine).toTrellis : G.F b →+* ℂ",
    ),
    ("embedding", "G.R ↪ ℂ"),
    (
        "inner_product_with_coercion",
        "⟪ψ, ψ'⟫_ℂ = prune (M.tally ψ) ⬝ᵥ M.plantMatrix.map (↑) *ᵥ M.tally ψ'",
    ),
    ("map_with_nested_applications", "w ↦ prune (τ (prune w))"),
)

MALFORMED_DOCSTRING_SPANS: Final[tuple[str, ...]] = (
    "hello (",
    "foo ↦",
    "G.hedgeOfBed b :",
    "alpha : beta : gamma",
    "G.R ↪",
    "M.map (↑ +)",
)


def _as_obj(value: object, label: str = "value") -> JsonObj:
    if not isinstance(value, dict):
        raise AssertionError(f"expected JSON object for {label}, got {type(value).__name__}")
    return cast(JsonObj, value)


def _as_list(value: object, label: str = "value") -> list[object]:
    if not isinstance(value, list):
        raise AssertionError(f"expected JSON list for {label}, got {type(value).__name__}")
    return cast(list[object], value)


def _as_int(value: object, label: str = "value") -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise AssertionError(f"expected int for {label}, got {value!r}")
    return value


def _as_str(value: object, label: str = "value") -> str:
    if not isinstance(value, str):
        raise AssertionError(f"expected str for {label}, got {value!r}")
    return value


def _span_pair(obj: JsonObj) -> tuple[int, int]:
    span = _as_obj(obj["span"], "span")
    if set(span.keys()) != {"start", "end"}:
        raise AssertionError(f"unexpected span keys: {sorted(span.keys())}")
    return _as_int(span["start"], "span.start"), _as_int(span["end"], "span.end")


def _assert_no_nested_text(node: object, *, top_element: bool = False) -> None:
    if isinstance(node, dict):
        obj = cast(JsonObj, node)
        if not top_element and "text" in obj:
            raise AssertionError(f"forbidden nested 'text' key on {obj.get('kind')!r}")
        for v in obj.values():
            _assert_no_nested_text(v, top_element=False)
    elif isinstance(node, list):
        for item in node:
            _assert_no_nested_text(item, top_element=False)


def _assert_valid_document_partition(doc: JsonObj, raw: bytes) -> None:
    if doc.get("schema") != "arta-render-doc/1":
        raise AssertionError(f"unexpected schema: {doc.get('schema')!r}")
    if _as_int(doc.get("sourceBytes"), "sourceBytes") != len(raw):
        raise AssertionError(f"sourceBytes {doc.get('sourceBytes')!r} != {len(raw)}")
    expected_sha = hashlib.sha256(raw).hexdigest()
    if _as_str(doc.get("sourceSha256"), "sourceSha256") != expected_sha:
        raise AssertionError(f"sourceSha256 {doc.get('sourceSha256')!r} != {expected_sha}")
    elements = _as_list(doc.get("elements"), "elements")
    cursor = 0
    rebuilt = bytearray()
    for raw_elem in elements:
        elem = _as_obj(raw_elem, "element")
        start, end = _span_pair(elem)
        if start != cursor or not (start < end <= len(raw)):
            raise AssertionError(f"bad element span [{start}, {end}) at cursor {cursor}")
        text = _as_str(elem.get("text"), "element.text")
        encoded = text.encode("utf-8")
        if encoded != raw[start:end]:
            raise AssertionError(f"element text mismatch at [{start}, {end})")
        rebuilt.extend(encoded)
        for key, value in elem.items():
            if key != "text":
                _assert_no_nested_text(value, top_element=False)
        cursor = end
    if cursor != len(raw) or bytes(rebuilt) != raw:
        raise AssertionError(f"elements stopped at {cursor} of {len(raw)} bytes")


def _iter_inlines(node: object) -> list[JsonObj]:
    found: list[JsonObj] = []
    if isinstance(node, dict):
        obj = cast(JsonObj, node)
        if "inline" in obj and isinstance(obj["inline"], list):
            for item in _as_list(obj["inline"], "inline"):
                inline_obj = _as_obj(item, "inline item")
                found.append(inline_obj)
                if inline_obj.get("kind") == "comment":
                    found.extend(_iter_inlines(inline_obj))
        for key, value in obj.items():
            if key != "inline":
                found.extend(_iter_inlines(value))
    elif isinstance(node, list):
        for item in node:
            found.extend(_iter_inlines(item))
    return found


def _iter_formula_nodes(tree: JsonObj) -> list[JsonObj]:
    found = [tree]
    if tree.get("kind") == "node":
        for child in _as_list(tree.get("children"), "FormulaNode.children"):
            found.extend(_iter_formula_nodes(_as_obj(child, "FormulaNode child")))
    return found


def _run_arta(
    *args: str,
    stdin_text: str | None = None,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    exe: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    return run(
        [str(exe or TOOL), *args],
        cwd=cwd or CHECKER_DIR,
        env=env,
        input=stdin_text,
        text=True,
        capture_output=True,
    )


_DOC_CACHE: dict[Path, tuple[bytes, JsonObj]] = {}


def _render_checked_once(path: Path) -> tuple[bytes, JsonObj]:
    cached = _DOC_CACHE.get(path)
    if cached is not None:
        return cached
    raw = path.read_bytes()
    proc = _run_arta("dev", "render-document", str(path))
    if proc.returncode != 0:
        raise AssertionError(f"render-document failed for {path}: {proc.stderr}\n{proc.stdout}")
    envelope = _as_obj(json.loads(proc.stdout), f"{path.name} envelope")
    if envelope.get("kind") != "checked":
        raise AssertionError(f"expected checked envelope for {path}, got {envelope.get('kind')!r}")
    if _as_obj(envelope.get("check"), "check").get("status") != "accepted":
        raise AssertionError(f"expected accepted check for {path}, got {envelope.get('check')!r}")
    doc = _as_obj(envelope.get("document"), f"{path.name} document")
    _assert_valid_document_partition(doc, raw)
    result = (raw, doc)
    _DOC_CACHE[path] = result
    return result


def _iter_result_parts(node: object) -> list[JsonObj]:
    found: list[JsonObj] = []
    if isinstance(node, dict):
        obj = cast(JsonObj, node)
        kind = obj.get("kind")
        if kind in (
            "commandPrefix",
            "docComment",
            "attributes",
            "heading",
            "headingCitation",
            "statementClause",
            "proofHeader",
            "proofStep",
            "refusedSentence",
            "rawProof",
            "proofSuffix",
            "comment",
            "whitespace",
        ) and "text" not in obj:
            found.append(obj)
        for key, value in obj.items():
            if key in ("elements", "parts", "children"):
                found.extend(_iter_result_parts(value))
    elif isinstance(node, list):
        for item in node:
            found.extend(_iter_result_parts(item))
    return found


class TestRenderDocumentWriter(unittest.TestCase):
    """The document that the checker writes, and the check of its digests."""

    def test_document_lean_compiles_under_lean_4_36(self) -> None:
        self.assertTrue(DOC_LEAN.is_file(), f"missing {DOC_LEAN}")
        source = DOC_LEAN.read_text(encoding="utf-8")
        imports = [
            line.strip()
            for line in source.splitlines()
            if line.strip().startswith("import ")
        ]
        self.assertEqual(imports, ["import Lean.Data.Json"])
        self.assertIn("(metadata : ResultMeta)", source)
        self.assertTrue(DOC_OLEAN.is_file(), f"missing compiled olean {DOC_OLEAN}")
        self.assertGreaterEqual(
            DOC_OLEAN.stat().st_mtime,
            DOC_LEAN.stat().st_mtime,
            "ArtaRender.Document.olean is older than Document.lean",
        )

    def test_empty_local_module(self) -> None:
        """Locals require exact null/none; decls require non-empty module."""
        self.assertTrue(DOC_LEAN.is_file(), f"missing {DOC_LEAN}")
        proc = run(
            [
                "lake",
                "env",
                "lean",
                "-DautoImplicit=false",
                "-DwarningAsError=true",
                "ArtaCore/Input/RenderDocumentControls.lean",
            ],
            cwd=CHECKER_DIR,
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("RenderDocumentControls: all checks passed", proc.stdout)

    def test_unfenced_quotient_definition(self) -> None:
        """Bare `V / U`, where Ch3E.lean defines it, uses `pattern` + `infix`."""
        raw = CH3E.read_bytes()
        defined_lo = raw.index(b"Define V / U = ") + len(b"Define ")
        defined = (defined_lo, defined_lo + len(b"V / U"))
        proc = _run_arta("dev", "render-document", str(CH3E))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(envelope.get("kind"), "checked")
        check = _as_obj(envelope.get("check"), "check")
        self.assertEqual(check.get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        inlines = _iter_inlines(doc)
        lhs_matches = [
            inl
            for inl in inlines
            if inl.get("kind") == "formula" and _span_pair(inl) == defined
        ]
        self.assertEqual(len(lhs_matches), 1, f"expected exactly one formula inline at {defined}")
        lhs = lhs_matches[0]
        self.assertEqual(lhs.get("role"), "pattern")
        tree = _as_obj(lhs.get("tree"), "lhs.tree")
        self.assertEqual(_span_pair(tree), defined)
        nodes = _iter_formula_nodes(tree)
        slash_nodes = [n for n in nodes if n.get("kind") == "node" and n.get("op") == "/"]
        self.assertTrue(slash_nodes, f"expected infix slash node in {tree!r}")
        for node in slash_nodes:
            self.assertEqual(node.get("nodeKind"), "infix")
            self.assertNotEqual(node.get("nodeKind"), "div")

        # Line 680 (`Let x, y ∈ (V / U)`) under `open scoped QuotientNotation` also preserves `/`.
        usage_offset = raw.index(b"(V / U)") + 1
        self.assertEqual(raw[usage_offset : usage_offset + 5], b"V / U")
        usage_nodes: list[JsonObj] = []
        for inl in inlines:
            if inl.get("kind") == "formula":
                for node in _iter_formula_nodes(_as_obj(inl.get("tree"), "tree")):
                    if node.get("kind") == "node" and _span_pair(node) == (usage_offset, usage_offset + 5):
                        usage_nodes.append(node)
        self.assertTrue(usage_nodes, "expected FormulaNode for V / U usage at line 680")
        for node in usage_nodes:
            self.assertEqual(node.get("nodeKind"), "infix")
            self.assertEqual(node.get("op"), "/")

    def test_command_local_scope(self) -> None:
        """`open scoped ... in` gives written slash inside, div afterward."""
        source = (
            "import ArtaReader\n"
            "import Corpus.Axler.Ch3E\n\n"
            "namespace FirstBook\n"
            "arta_book\n\n"
            "open scoped Corpus.Axler.QuotientNotation in\n"
            "/-- Compute `V / U`. -/\n"
            "def z : Nat := 0\n\n"
            "/-- Afterwards `a / b`. -/\n"
            "Theorem demo\n"
            "  0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n\n"
            "end FirstBook\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "LocalScope.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(envelope.get("kind"), "checked")
        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        inlines = _iter_inlines(doc)
        formulas = [inl for inl in inlines if inl.get("kind") == "formula" and inl.get("role") == "notationSpan"]
        by_text = {
            raw[s:e].decode("utf-8"): _as_obj(inl.get("tree"), "tree")
            for inl in formulas
            for s, e in [_span_pair(inl)]
        }
        self.assertIn("`V / U`", by_text, f"missing `V / U` notationSpan in {list(by_text.keys())}")
        self.assertIn("`a / b`", by_text, f"missing `a / b` notationSpan in {list(by_text.keys())}")

        inside_tree = by_text["`V / U`"]
        inside_slashes = [n for n in _iter_formula_nodes(inside_tree) if n.get("kind") == "node" and n.get("op") == "/"]
        self.assertTrue(inside_slashes, f"expected slash node in {inside_tree!r}")
        for node in inside_slashes:
            self.assertEqual(node.get("nodeKind"), "infix")

        after_tree = by_text["`a / b`"]
        after_slashes = [n for n in _iter_formula_nodes(after_tree) if n.get("kind") == "node" and n.get("op") == "/"]
        self.assertTrue(after_slashes, f"expected slash node in {after_tree!r}")
        for node in after_slashes:
            self.assertEqual(node.get("nodeKind"), "div")

    def test_comment_crlf(self) -> None:
        """`x +<NL> α` in module prose maps α byte-exact under LF and CRLF."""
        cases: tuple[tuple[str, bytes, tuple[int, int]], ...] = (
            ("LF", b"\n", (5, 7)),
            ("CRLF", b"\r\n", (6, 8)),
        )
        for label, nl, rel_expected in cases:
            with self.subTest(nl=label):
                snippet = b"x +" + nl + " α".encode("utf-8")
                raw = (
                    b"import ArtaReader\n\n/-! Consider `"
                    + snippet
                    + b"`. -/\n\nnamespace FirstBook\n\narta_book\n\n"
                    b"Theorem demo\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n\n"
                    b"end FirstBook\n"
                )
                inner_start = raw.index(snippet)
                with tempfile.TemporaryDirectory() as tmp:
                    path = Path(tmp) / f"Offset_{label}.lean"
                    path.write_bytes(raw)
                    proc = _run_arta("dev", "render-document", str(path))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                envelope = _as_obj(json.loads(proc.stdout), "envelope")
                self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
                doc = _as_obj(envelope.get("document"), "document")
                _assert_valid_document_partition(doc, raw)

                inlines = _iter_inlines(doc)
                notations = [inl for inl in inlines if inl.get("kind") == "formula" and inl.get("role") == "notationSpan"]
                self.assertEqual(len(notations), 1, f"{label}: expected 1 notationSpan")
                tree = _as_obj(notations[0].get("tree"), "tree")
                alphas = [
                    n for n in _iter_formula_nodes(tree) if n.get("kind") == "ident" and n.get("name") == "α"
                ]
                self.assertEqual(len(alphas), 1, f"{label}: expected α ident node in {tree!r}")
                a_start, a_end = _span_pair(alphas[0])
                self.assertEqual(raw[a_start:a_end], "α".encode("utf-8"))
                self.assertEqual((a_start - inner_start, a_end - inner_start), rel_expected)

    def test_choice_overlap_quotient_slash_and_singleton_set(self) -> None:
        source = (
            "import ArtaReader\n"
            "import Corpus.Axler.Ch3E\n\n"
            "namespace ChoiceTest\n"
            "arta_book\n\n"
            "Theorem singleton_set\n"
            "  Let p : Nat\n"
            "  Then p ∈ ({p} : Set Nat)\n"
            "Proof\n"
            "  Then p ∈ ({p} : Set Nat), as desired\n"
            "    := rfl\n\n"
            "end ChoiceTest\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ChoiceTest.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        # Require exactly one FormulaNode tree per `{p}` occurrence (rejecting prose fallback
        # and unresolved choiceKind overlap).
        expected_spans: list[tuple[int, int]] = []
        search_from = 0
        while True:
            idx = raw.find(b"{p}", search_from)
            if idx < 0:
                break
            expected_spans.append((idx, idx + 3))
            search_from = idx + 3
        self.assertEqual(len(expected_spans), 2, f"expected two {{p}} occurrences in source, got {expected_spans}")

        inlines = _iter_inlines(doc)
        for s, e in expected_spans:
            matching_trees: list[JsonObj] = []
            for inl in inlines:
                if inl.get("kind") == "formula":
                    for node in _iter_formula_nodes(_as_obj(inl.get("tree"), "tree")):
                        if _span_pair(node) == (s, e):
                            matching_trees.append(node)
                elif inl.get("kind") == "prose":
                    ps, pe = _span_pair(inl)
                    self.assertFalse(
                        ps <= s and e <= pe,
                        f"{{p}} at [{s}, {e}) fell into prose span [{ps}, {pe})",
                    )
            self.assertEqual(
                len(matching_trees),
                1,
                f"expected exactly one FormulaNode tree for {{p}} at [{s}, {e}), got {matching_trees!r}",
            )
            tree = matching_trees[0]
            self.assertEqual(tree.get("kind"), "node")
            leaves = _iter_formula_nodes(tree)
            p_idents = [n for n in leaves if n.get("kind") == "ident" and n.get("name") == "p"]
            self.assertEqual(len(p_idents), 1, f"expected ident 'p' inside {{p}} tree {tree!r}")
            self.assertEqual(_span_pair(p_idents[0]), (s + 1, s + 2))

    def test_comment_notation_scopes_wrapper_rebasing_and_seven_spans(self) -> None:
        span_lines = "\n".join(f"- `{span}`" for _, span in DOCSTRING_SPANS)
        bad_lines = "\n".join(f"- `{bad}`" for bad in MALFORMED_DOCSTRING_SPANS)
        source = (
            "import ArtaReader\n"
            "import Mathlib.Analysis.InnerProductSpace.Basic\n"
            "import Mathlib.Data.Matrix.Mul\n"
            "import Mathlib.Algebra.Algebra.Equiv\n"
            "import Mathlib.Data.ZMod.Basic\n"
            "import Mathlib.Basic.Complex.Basic\n\n"
            f"/-!\n# Spans\n\n{span_lines}\n\n# Malformed\n\n{bad_lines}\n-/\n\n"
            "namespace ScopeTest\n"
            "open scoped Matrix InnerProductSpace\n\n"
            "Theorem demo\n"
            "  0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n\n"
            "end ScopeTest\n\n"
            "-- Trailing notation `⟪ψ, ψ'⟫_ℂ` after end.\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Spans.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", "--not-a-book", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        inlines = _iter_inlines(doc)
        parsed_notations: dict[str, JsonObj] = {}
        for inl in inlines:
            if inl.get("kind") == "formula" and inl.get("role") == "notationSpan":
                s, e = _span_pair(inl)
                parsed_notations[raw[s:e].decode("utf-8")] = inl
                tree = _as_obj(inl.get("tree"), "tree")
                ts, te = _span_pair(tree)
                self.assertEqual((ts, te), (s + 1, e - 1))

        for label, span in DOCSTRING_SPANS:
            self.assertIn(f"`{span}`", parsed_notations, f"missing parsed span {label}: {span!r}")
        self.assertIn("`⟪ψ, ψ'⟫_ℂ`", parsed_notations, "missing trailing comment span after end")
        for bad in MALFORMED_DOCSTRING_SPANS:
            self.assertNotIn(f"`{bad}`", parsed_notations, f"malformed control parsed as formula: {bad!r}")

    def test_example_and_conjecture_headings_exhaustive(self) -> None:
        source = (
            "import ArtaReader\n\n"
            "namespace HeadingsTest\n"
            "arta_book\n\n"
            "Example 6.3 ex_demo (sample example)\n"
            "  0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n\n"
            "Conjecture conj_demo\n"
            "  0 = 0\n\n"
            "end HeadingsTest\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "HeadingsTest.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        results = [
            _as_obj(e, "elem")
            for e in _as_list(doc.get("elements"), "elements")
            if _as_obj(e, "elem").get("kind") == "result"
        ]
        by_short = {
            _as_str(_as_obj(r.get("metadata"), "metadata").get("shortName"), "shortName"): _as_obj(
                r.get("metadata"), "metadata"
            )
            for r in results
        }
        self.assertIn("ex_demo", by_short)
        self.assertEqual(by_short["ex_demo"].get("declKind"), "example")
        self.assertEqual(by_short["ex_demo"].get("ref"), "6.3")
        self.assertEqual(by_short["ex_demo"].get("title"), "sample example")
        self.assertIn("conj_demo", by_short)
        self.assertEqual(by_short["conj_demo"].get("declKind"), "conjecture")

    def test_nested_opt_out_on_other_decl_and_command_in(self) -> None:
        source = (
            "import ArtaReader\n\n"
            "namespace OptOutTest\n"
            "arta_book\n\n"
            "@[junk_ok \"nothing is divided\"] def z : Nat := by\n"
            "  set_option arta.formula.proofs false in exact 0\n\n"
            "set_option arta.spelling \"off\"\n\n"
            "set_option arta.formula.proofs false in\n"
            "Theorem demo\n"
            "  0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n\n"
            "end OptOutTest\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "OptOutTest.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        elems = [_as_obj(e, "elem") for e in _as_list(doc.get("elements"), "elements")]
        other_decls = [e for e in elems if e.get("kind") == "otherDecl"]
        self.assertEqual(len(other_decls), 1)
        z_disclosures = [_as_obj(d, "disc") for d in _as_list(other_decls[0].get("disclosures"), "disclosures")]
        # No check reads the option inside this Lean proof, so it switches none off.
        self.assertEqual(len(z_disclosures), 1)
        zs, ze = _span_pair(z_disclosures[0])
        self.assertEqual(raw[zs:ze], b'junk_ok "nothing is divided"')
        self.assertEqual(z_disclosures[0].get("optKind"), "waiver")
        self.assertEqual(z_disclosures[0].get("name"), "junk_ok")

        results = [e for e in elems if e.get("kind") == "result"]
        self.assertEqual(len(results), 1)
        r_disclosures = [_as_obj(d, "disc") for d in _as_list(results[0].get("disclosures"), "disclosures")]
        self.assertEqual(len(r_disclosures), 1)
        r_parts = [_as_obj(p, "part") for p in _as_list(results[0].get("parts"), "parts")]
        self.assertTrue(any(p.get("kind") == "commandPrefix" for p in r_parts))

        standalone_optouts = [e for e in elems if e.get("kind") == "optOut"]
        self.assertEqual(len(standalone_optouts), 1)
        note = _as_obj(standalone_optouts[0].get("note"), "note")
        self.assertEqual(_span_pair(note), _span_pair(standalone_optouts[0]))
        self.assertEqual(note.get("name"), "arta.spelling")

    def test_linear_size_addition_chain_100_200_400(self) -> None:
        sizes: dict[int, int] = {}
        with tempfile.TemporaryDirectory() as tmp:
            for count in (100, 200, 400):
                chain = " + ".join(["x"] * count)
                source = (
                    "import ArtaReader\n\n"
                    "namespace LinearTest\n"
                    "arta_book\n\n"
                    "Theorem chain_thm\n"
                    "  Let x : Nat\n"
                    f"  Then {chain} = {chain}\n"
                    "Proof\n"
                    f"  Then {chain} = {chain}, as desired\n"
                    "    := rfl\n\n"
                    "end LinearTest\n"
                )
                raw = source.encode("utf-8")
                path = Path(tmp) / f"Chain_{count}.lean"
                path.write_bytes(raw)
                proc = _run_arta("dev", "render-document", "--unchecked", str(path))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                envelope = _as_obj(json.loads(proc.stdout), "envelope")
                doc = _as_obj(envelope.get("document"), "document")
                _assert_valid_document_partition(doc, raw)
                wire = json.dumps(doc, separators=(",", ":")).encode("utf-8")
                sizes[count] = len(wire)
        ratio_1 = sizes[200] / sizes[100]
        ratio_2 = sizes[400] / sizes[200]
        self.assertLess(ratio_1, 2.5, f"superlinear growth 100->200: {sizes} (ratio {ratio_1:.3f})")
        self.assertLess(ratio_2, 2.5, f"superlinear growth 200->400: {sizes} (ratio {ratio_2:.3f})")

    def test_dev_verify_digests_chapters_and_aggregators(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            chapter = Path(tmp) / "Chapter.lean"
            agg = Path(tmp) / "GroupsBook.lean"
            chapter_bytes = b"import ArtaReader\nnamespace T\narta_book\nend T\n"
            agg_bytes = b"import Chapter\n"
            chapter.write_bytes(chapter_bytes)
            agg.write_bytes(agg_bytes)

            payload = json.dumps([
                {"path": str(chapter), "sha256": hashlib.sha256(chapter_bytes).hexdigest(), "kind": "chapter"},
                {"path": str(agg), "sha256": hashlib.sha256(agg_bytes).hexdigest(), "kind": "aggregator"},
            ])
            ok_proc = _run_arta("dev", "verify-digests", stdin_text=payload)
            self.assertEqual(ok_proc.returncode, 0, ok_proc.stderr + ok_proc.stdout)
            self.assertEqual(json.loads(ok_proc.stdout), {"changed": []})

            # Mutate chapter -> StaleSource, exit 1
            chapter.write_bytes(chapter_bytes + b"-- edited\n")
            stale_chap = _run_arta("dev", "verify-digests", stdin_text=payload)
            self.assertEqual(stale_chap.returncode, 1, stale_chap.stderr + stale_chap.stdout)
            self.assertIn("StaleSource", stale_chap.stderr)
            self.assertEqual(json.loads(stale_chap.stdout), {"changed": [str(chapter)]})

            # Restore chapter, mutate skipped aggregator -> StaleAggregator, exit 1
            chapter.write_bytes(chapter_bytes)
            agg.write_bytes(agg_bytes + b"-- edited aggregator\n")
            stale_agg = _run_arta("dev", "verify-digests", stdin_text=payload)
            self.assertEqual(stale_agg.returncode, 1, stale_agg.stderr + stale_agg.stdout)
            self.assertIn("StaleAggregator", stale_agg.stderr)
            self.assertEqual(json.loads(stale_agg.stdout), {"changed": [str(agg)]})

            # A file that is gone has changed too, and a program gets the names of all in their order.
            chapter.unlink()
            gone = _run_arta("dev", "verify-digests", stdin_text=payload)
            self.assertEqual((gone.returncode, json.loads(gone.stdout)), (1, {"changed": [str(chapter), str(agg)]}),
                             gone.stderr)
            chapter.write_bytes(chapter_bytes)

            # Invalid digest rejected
            bad_payload = json.dumps([{"path": str(chapter), "sha256": "not-hex"}])
            bad_proc = _run_arta("dev", "verify-digests", stdin_text=bad_payload)
            self.assertNotEqual(bad_proc.returncode, 0)

    def test_check_with_document_refusal_and_classify_only(self) -> None:
        # 1. Pure aggregators via --classify-only and full render-document
        for agg_path in (CHAPTERS_1_TO_6, QUOTIENT_SPACES):
            raw = agg_path.read_bytes()
            cls_proc = _run_arta("dev", "render-document", "--classify-only", str(agg_path))
            self.assertEqual(cls_proc.returncode, 0, cls_proc.stderr + cls_proc.stdout)
            cls_data = _as_obj(json.loads(cls_proc.stdout), "classified")
            self.assertEqual(cls_data.get("kind"), "classified")
            self.assertTrue(cls_data.get("isAggregator"))
            self.assertEqual(cls_data.get("sourceSha256"), hashlib.sha256(raw).hexdigest())
            self.assertTrue(_as_list(cls_data.get("imports"), "imports"))

            full_proc = _run_arta("dev", "render-document", str(agg_path))
            self.assertEqual(full_proc.returncode, 0, full_proc.stderr + full_proc.stdout)
            full_data = _as_obj(json.loads(full_proc.stdout), "aggregator")
            self.assertEqual(full_data.get("kind"), "aggregator")
            self.assertIsNone(full_data.get("document"))

        # 2. Refused file: document is null, --output file NOT created, exit code matches `check` (1)
        refused_src = (
            "import ArtaReader\n\n"
            "namespace RefusedTest\n"
            "arta_book\n\n"
            "Theorem bad\n"
            "  0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := sorry\n\n"
            "end RefusedTest\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            src_path = Path(tmp) / "Refused.lean"
            out_path = Path(tmp) / "should_not_exist.json"
            src_path.write_text(refused_src, encoding="utf-8")
            ref_proc = _run_arta(
                "dev", "render-document", str(src_path), "--output", str(out_path)
            )
            self.assertEqual(ref_proc.returncode, 1, ref_proc.stderr + ref_proc.stdout)
            self.assertFalse(out_path.exists(), "refused check must never write --output")
            ref_env = _as_obj(json.loads(ref_proc.stdout), "refused envelope")
            self.assertEqual(ref_env.get("kind"), "checked")
            self.assertIsNone(ref_env.get("document"))
            self.assertEqual(_as_obj(ref_env.get("check"), "check").get("status"), "defective")

    def test_crlf_guarded_ref_and_module_doc_copyright(self) -> None:
        source = (
            "import ArtaReader\r\n"
            "/-! Copyright 2026 Example Author. -/\r\n"
            "namespace B\r\n"
            "arta_book\r\n"
            "@[/- ref 9.99 -/ ref 1.23]\r\n"
            "Theorem demo\r\n"
            "  0 = 0\r\n"
            "Proof\r\n"
            "  Then 0 = 0, as desired\r\n"
            "    := rfl\r\n"
            "end B\r\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "WorkedCrlf.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        elems = [_as_obj(e, "elem") for e in _as_list(doc.get("elements"), "elements")]
        module_docs = [e for e in elems if e.get("kind") == "moduleDoc"]
        self.assertEqual(len(module_docs), 1)
        self.assertIn("Copyright 2026", _as_str(module_docs[0].get("text"), "moduleDoc.text"))

        results = [e for e in elems if e.get("kind") == "result"]
        self.assertEqual(len(results), 1)
        meta = _as_obj(results[0].get("metadata"), "metadata")
        self.assertEqual(meta.get("ref"), "1.23")

    def test_output_exclusive_and_stdout_both_modes(self) -> None:
        """Stdout or exclusive create-only `--output`; refuse same file, aliases, and existing targets in both modes."""
        raw = STARTER_FIRST.read_bytes()
        sentinel = b"SENTINEL-EXISTING-TARGET-DO-NOT-OVERWRITE\n"
        modes: tuple[tuple[str, tuple[str, ...]], ...] = (
            ("checked", ()),
            ("unchecked", ("--unchecked",)),
        )
        for mode_label, extra_flags in modes:
            with self.subTest(mode=mode_label):
                with tempfile.TemporaryDirectory() as tmp:
                    tmp_dir = Path(tmp)
                    src_dir = tmp_dir / "src"
                    sub_dir = src_dir / "sub"
                    sub_dir.mkdir(parents=True)
                    src_file = src_dir / "First.lean"
                    src_file.write_bytes(raw)

                    # 1. Stdout mode emits verified document directly and leaves source untouched.
                    stdout_proc = _run_arta(
                        "dev", "render-document", *extra_flags, str(src_file)
                    )
                    self.assertEqual(stdout_proc.returncode, 0, stdout_proc.stderr + stdout_proc.stdout)
                    stdout_env = _as_obj(json.loads(stdout_proc.stdout), f"{mode_label} stdout envelope")
                    self.assertIs(stdout_env.get("documentWritten"), False)
                    _assert_valid_document_partition(
                        _as_obj(stdout_env.get("document"), f"{mode_label} stdout doc"), raw
                    )
                    self.assertEqual(src_file.read_bytes(), raw)

                    # 2. Fresh absent target succeeds via exclusive creation.
                    fresh_out = tmp_dir / "fresh.json"
                    fresh_proc = _run_arta(
                        "dev",
                        "render-document",
                        *extra_flags,
                        str(src_file),
                        "--output",
                        str(fresh_out),
                    )
                    self.assertEqual(fresh_proc.returncode, 0, fresh_proc.stderr + fresh_proc.stdout)
                    fresh_env = _as_obj(json.loads(fresh_proc.stdout), f"{mode_label} fresh envelope")
                    self.assertIs(fresh_env.get("documentWritten"), True)
                    self.assertIsNone(fresh_env.get("document"))
                    self.assertTrue(fresh_out.is_file())
                    _assert_valid_document_partition(
                        _as_obj(json.loads(fresh_out.read_text(encoding="utf-8")), f"{mode_label} fresh doc"),
                        raw,
                    )
                    self.assertEqual(src_file.read_bytes(), raw)

                    # 3. Refuse same file, aliases, and existing targets independently.
                    refused_cases: tuple[str, ...] = (
                        "same-file",
                        "symlink-to-input",
                        "hardlink-to-input",
                        "parent-symlink-alias",
                        "dotdot-alias",
                        "dangling-symlink",
                        "existing-file",
                        "existing-dir",
                    )
                    for case_name in refused_cases:
                        with self.subTest(mode=mode_label, target=case_name):
                            with tempfile.TemporaryDirectory() as case_tmp:
                                ctmp = Path(case_tmp)
                                c_src_dir = ctmp / "src"
                                c_sub_dir = c_src_dir / "sub"
                                c_sub_dir.mkdir(parents=True)
                                c_src_file = c_src_dir / "First.lean"
                                c_src_file.write_bytes(raw)
                                c_sym_to_src = ctmp / "sym_first.lean"
                                os.symlink(c_src_file, c_sym_to_src)
                                c_hard_to_src = ctmp / "hard_first.lean"
                                os.link(c_src_file, c_hard_to_src)
                                c_dir_alias = ctmp / "src_alias"
                                os.symlink(c_src_dir, c_dir_alias)
                                c_dangling_target = ctmp / "dangling_absent.json"
                                c_dangling_sym = ctmp / "dangling.json"
                                os.symlink(c_dangling_target, c_dangling_sym)
                                c_existing_file = ctmp / "existing.json"
                                c_existing_file.write_bytes(sentinel)
                                c_existing_dir = ctmp / "existing_dir"
                                c_existing_dir.mkdir()

                                target_map: dict[str, Path] = {
                                    "same-file": c_src_file,
                                    "symlink-to-input": c_sym_to_src,
                                    "hardlink-to-input": c_hard_to_src,
                                    "parent-symlink-alias": c_dir_alias / "First.lean",
                                    "dotdot-alias": c_sub_dir / ".." / "First.lean",
                                    "dangling-symlink": c_dangling_sym,
                                    "existing-file": c_existing_file,
                                    "existing-dir": c_existing_dir,
                                }
                                target_path = target_map[case_name]
                                proc = _run_arta(
                                    "dev",
                                    "render-document",
                                    *extra_flags,
                                    str(c_src_file),
                                    "--output",
                                    str(target_path),
                                )
                                self.assertNotEqual(
                                    proc.returncode,
                                    0,
                                    f"{mode_label}/{case_name} unexpectedly succeeded: {proc.stdout}",
                                )
                                env_obj = _as_obj(
                                    json.loads(proc.stdout), f"{mode_label}/{case_name} envelope"
                                )
                                self.assertIs(env_obj.get("documentWritten"), False)
                                self.assertIsNone(env_obj.get("document"))
                                self.assertEqual(
                                    c_src_file.read_bytes(),
                                    raw,
                                    f"{mode_label}/{case_name} modified source input",
                                )
                                self.assertEqual(
                                    c_existing_file.read_bytes(),
                                    sentinel,
                                    f"{mode_label}/{case_name} modified existing target",
                                )
                                self.assertEqual(
                                    c_hard_to_src.read_bytes(),
                                    raw,
                                    f"{mode_label}/{case_name} modified hard link",
                                )
                                self.assertTrue(c_sym_to_src.is_symlink())
                                self.assertTrue(c_dangling_sym.is_symlink())
                                self.assertFalse(
                                    c_dangling_target.exists(),
                                    f"{mode_label}/{case_name} created dangling symlink target",
                                )
                                self.assertTrue(c_existing_dir.is_dir())

    def test_refusals_preserve_check_record_and_exit_code(self) -> None:
        """Refusals (missing file, invalid UTF-8, options failure, scope migration, defective) preserve check's exact record and exit code with null document."""
        sentinel = b"KEEP-EXISTING-OUTPUT-ON-REFUSAL\n"
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            missing_file = tmp_dir / "missing.lean"
            bad_utf8_file = tmp_dir / "invalid_utf8.lean"
            bad_utf8_file.write_bytes(b"\xff\xfe\x80\n")
            starter_copy = tmp_dir / "First.lean"
            starter_copy.write_bytes(STARTER_FIRST.read_bytes())
            defective_file = tmp_dir / "Defective.lean"
            defective_file.write_text(
                "import ArtaReader\n\n"
                "namespace RefusalParity\n"
                "arta_book\n\n"
                "Theorem bad\n"
                "  0 = 0\n"
                "Proof\n"
                "  Then 0 = 0, as desired\n"
                "    := sorry\n\n"
                "end RefusalParity\n",
                encoding="utf-8",
            )
            empty_cwd = tmp_dir / "no_lake_ws"
            empty_cwd.mkdir()
            broken_project = tmp_dir / "broken_project"
            broken_project.mkdir()
            (broken_project / "lakefile.toml").write_text("name =\n", encoding="utf-8")
            in_broken_project = broken_project / "First.lean"
            in_broken_project.write_bytes(STARTER_FIRST.read_bytes())
            mig_env = git_environment()
            mig_env["ARTA_SCOPE_MIGRATION"] = "1"

            cases: tuple[tuple[str, Path, int, str, Path | None, dict[str, str] | None, Path | None], ...] = (
                ("missing-input", missing_file, 3, "inconclusive", None, None, None),
                ("invalid-utf8", bad_utf8_file, 3, "inconclusive", None, None, None),
                ("options-load-failure", in_broken_project, 3, "inconclusive", None, None, None),
                ("workspace+missing-input", missing_file, 3, "inconclusive", empty_cwd, None, TOOL_BIN),
                ("workspace+invalid-utf8", bad_utf8_file, 3, "inconclusive", empty_cwd, None, TOOL_BIN),
                ("scope-migration-env", starter_copy, 3, "inconclusive", None, mig_env, None),
                ("defective-sorry", defective_file, 1, "defective", None, None, None),
            )
            for label, src_path, expected_exit, expected_status, cwd, env, exe in cases:
                with self.subTest(case=label):
                    absent_out = tmp_dir / f"{label}_absent.json"
                    existing_out = tmp_dir / f"{label}_existing.json"
                    existing_out.write_bytes(sentinel)

                    chk = _run_arta("check", str(src_path), "--json", cwd=cwd, env=env, exe=exe)
                    self.assertEqual(chk.returncode, expected_exit, chk.stderr + chk.stdout)
                    chk_record = _as_obj(json.loads(chk.stdout), f"{label} check record")
                    self.assertEqual(chk_record.get("status"), expected_status)

                    for out_label, out_path in (("absent", absent_out), ("existing", existing_out)):
                        rnd = _run_arta(
                            "dev",
                            "render-document",
                            str(src_path),
                            "--output",
                            str(out_path),
                            cwd=cwd,
                            env=env,
                            exe=exe,
                        )
                        self.assertEqual(
                            rnd.returncode,
                            chk.returncode,
                            f"{label}/{out_label}: exit {rnd.returncode} != check exit {chk.returncode}; "
                            f"stdout={rnd.stdout!r} stderr={rnd.stderr!r}",
                        )
                        envelope = _as_obj(json.loads(rnd.stdout), f"{label}/{out_label} render envelope")
                        self.assertEqual(envelope.get("kind"), "checked")
                        self.assertIsNone(envelope.get("document"))
                        self.assertIs(envelope.get("documentWritten"), False)
                        self.assertEqual(
                            _as_obj(envelope.get("check"), f"{label}/{out_label} check"),
                            chk_record,
                        )
                        self.assertFalse(absent_out.exists(), f"{label}: created absent --output on refusal")
                        self.assertEqual(
                            existing_out.read_bytes(),
                            sentinel,
                            f"{label}: modified existing --output on refusal",
                        )

            # Unchecked mode on unreadable / invalid UTF-8 inputs also emits structured refusal JSON (no crash / empty stdout).
            for label, src_path in (("unchecked-missing", missing_file), ("unchecked-invalid-utf8", bad_utf8_file)):
                with self.subTest(case=label):
                    absent_out = tmp_dir / f"{label}.json"
                    rnd = _run_arta(
                        "dev",
                        "render-document",
                        "--unchecked",
                        str(src_path),
                        "--output",
                        str(absent_out),
                    )
                    self.assertEqual(rnd.returncode, 1, rnd.stderr + rnd.stdout)
                    envelope = _as_obj(json.loads(rnd.stdout), f"{label} envelope")
                    self.assertEqual(envelope.get("kind"), "unchecked")
                    self.assertIsNone(envelope.get("document"))
                    self.assertIs(envelope.get("documentWritten"), False)
                    self.assertTrue(_as_str(envelope.get("error"), f"{label} error"))
                    self.assertFalse(absent_out.exists())

    def test_unchecked_shares_end_of_input_and_scoped_options(self) -> None:
        """`--unchecked` shares `check`'s `#exit` end-of-input check and scoped option capture."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)

            # 1. `#exit` followed by unparseable trailing text (and without `#exit`) must both be refused.
            with self.subTest(case="exit-garbage"):
                exit_garbage = (
                    "import ArtaReader\n\n"
                    "namespace ExitTest\n"
                    "arta_book\n\n"
                    "#exit\n"
                    "this is not a command ! @@@\n"
                )
                exit_garbage_path = tmp_dir / "ExitGarbage.lean"
                exit_garbage_path.write_text(exit_garbage, encoding="utf-8")
                exit_garbage_out = tmp_dir / "ExitGarbage.json"
                proc_eg = _run_arta(
                    "dev",
                    "render-document",
                    "--unchecked",
                    str(exit_garbage_path),
                    "--output",
                    str(exit_garbage_out),
                )
                self.assertEqual(proc_eg.returncode, 1, proc_eg.stderr + proc_eg.stdout)
                env_eg = _as_obj(json.loads(proc_eg.stdout), "exit-garbage envelope")
                self.assertEqual(env_eg.get("kind"), "unchecked")
                self.assertIsNone(env_eg.get("document"))
                self.assertIs(env_eg.get("documentWritten"), False)
                self.assertIn("#exit", _as_str(env_eg.get("error"), "exit-garbage error"))
                self.assertFalse(exit_garbage_out.exists())

                no_exit_garbage = exit_garbage.replace("#exit\n", "")
                no_exit_path = tmp_dir / "NoExitGarbage.lean"
                no_exit_path.write_text(no_exit_garbage, encoding="utf-8")
                proc_neg = _run_arta("dev", "render-document", "--unchecked", str(no_exit_path))
                self.assertEqual(proc_neg.returncode, 1, proc_neg.stderr + proc_neg.stdout)
                env_neg = _as_obj(json.loads(proc_neg.stdout), "no-exit-garbage envelope")
                self.assertIsNone(env_neg.get("document"))

            # 2. `#exit` followed by a valid theorem must also be refused before EOF.
            with self.subTest(case="exit-valid-trailing"):
                exit_valid = (
                    "import ArtaReader\n\n"
                    "namespace ExitValid\n"
                    "arta_book\n\n"
                    "#exit\n"
                    "Theorem trailing\n"
                    "  0 = 0\n"
                    "Proof\n"
                    "  Then 0 = 0, as desired\n"
                    "    := rfl\n"
                    "end ExitValid\n"
                )
                exit_valid_path = tmp_dir / "ExitValid.lean"
                exit_valid_path.write_text(exit_valid, encoding="utf-8")
                proc_ev = _run_arta("dev", "render-document", "--unchecked", str(exit_valid_path))
                self.assertEqual(proc_ev.returncode, 1, proc_ev.stderr + proc_ev.stdout)
                env_ev = _as_obj(json.loads(proc_ev.stdout), "exit-valid envelope")
                self.assertIsNone(env_ev.get("document"))
                self.assertIn("#exit", _as_str(env_ev.get("error"), "exit-valid error"))

            # 3. `set_option arta.prose.strict true` preceding `set_option arta.prose.strict false in`
            # on the starter theorem must keep the line 8 disclosure in both checked and unchecked modes.
            with self.subTest(case="scoped-strict-starter"):
                scoped_starter = (
                    "import ArtaReader\n\n"
                    "namespace FirstBook\n\n"
                    "arta_book\n\n"
                    "set_option arta.prose.strict true\n"
                    "set_option arta.prose.strict false in\n"
                    "Theorem reflexive\n"
                    "  Let n ∈ Nat\n"
                    "  Then n = n\n"
                    "Proof\n"
                    "  Then n = n, as desired\n"
                    "    := rfl\n\n"
                    "end FirstBook\n"
                )
                scoped_raw = scoped_starter.encode("utf-8")
                scoped_path = tmp_dir / "ScopedStarter.lean"
                scoped_path.write_bytes(scoped_raw)

                chk_proc = _run_arta("dev", "render-document", str(scoped_path))
                self.assertEqual(chk_proc.returncode, 0, chk_proc.stderr + chk_proc.stdout)
                chk_doc = _as_obj(_as_obj(json.loads(chk_proc.stdout), "chk env").get("document"), "chk doc")
                _assert_valid_document_partition(chk_doc, scoped_raw)

                unc_proc = _run_arta("dev", "render-document", "--unchecked", str(scoped_path))
                self.assertEqual(unc_proc.returncode, 0, unc_proc.stderr + unc_proc.stdout)
                unc_doc = _as_obj(_as_obj(json.loads(unc_proc.stdout), "unc env").get("document"), "unc doc")
                _assert_valid_document_partition(unc_doc, scoped_raw)

                chk_results = [
                    _as_obj(e, "elem")
                    for e in _as_list(chk_doc.get("elements"), "chk elements")
                    if _as_obj(e, "elem").get("kind") == "result"
                ]
                unc_results = [
                    _as_obj(e, "elem")
                    for e in _as_list(unc_doc.get("elements"), "unc elements")
                    if _as_obj(e, "elem").get("kind") == "result"
                ]
                self.assertEqual(len(chk_results), 1)
                self.assertEqual(len(unc_results), 1)
                chk_discs = [_as_obj(d, "chk disc") for d in _as_list(chk_results[0].get("disclosures"), "chk discs")]
                unc_discs = [_as_obj(d, "unc disc") for d in _as_list(unc_results[0].get("disclosures"), "unc discs")]
                self.assertEqual(len(chk_discs), 1)
                self.assertEqual(unc_discs, chk_discs)
                self.assertEqual(unc_discs[0].get("line"), 8)
                self.assertEqual(unc_discs[0].get("optKind"), "setOption")
                self.assertEqual(unc_discs[0].get("tag"), "opt-out")
                self.assertEqual(unc_discs[0].get("name"), "arta.prose.strict")
                self.assertEqual(unc_discs[0].get("disclosure"), "set_option arta.prose.strict false")
                ds, de = _span_pair(unc_discs[0])
                self.assertEqual(scoped_raw[ds:de], b"set_option arta.prose.strict false")

            # 4. Section-scoped `set_option arta.prose.strict true` ends at `end`, matching `check`.
            with self.subTest(case="section-scoped-strict"):
                section_scoped = (
                    "import ArtaReader\n\n"
                    "namespace ScopeExit\n"
                    "arta_book\n\n"
                    "section\n"
                    "set_option arta.prose.strict true\n"
                    "set_option arta.prose.strict false in\n"
                    "Theorem inside_sec\n"
                    "  0 = 0\n"
                    "Proof\n"
                    "  Then 0 = 0, as desired\n"
                    "    := rfl\n"
                    "end\n\n"
                    "set_option arta.prose.strict false in\n"
                    "Theorem outside_sec\n"
                    "  0 = 0\n"
                    "Proof\n"
                    "  Then 0 = 0, as desired\n"
                    "    := rfl\n\n"
                    "end ScopeExit\n"
                )
                sec_raw = section_scoped.encode("utf-8")
                sec_path = tmp_dir / "SectionScoped.lean"
                sec_path.write_bytes(sec_raw)

                sec_chk = _run_arta("dev", "render-document", str(sec_path))
                self.assertEqual(sec_chk.returncode, 0, sec_chk.stderr + sec_chk.stdout)
                sec_unc = _run_arta("dev", "render-document", "--unchecked", str(sec_path))
                self.assertEqual(sec_unc.returncode, 0, sec_unc.stderr + sec_unc.stdout)

                def _discs_by_short(doc_obj: JsonObj) -> dict[str, list[object]]:
                    out: dict[str, list[object]] = {}
                    for raw_e in _as_list(doc_obj.get("elements"), "elements"):
                        e = _as_obj(raw_e, "elem")
                        if e.get("kind") == "result":
                            meta = _as_obj(e.get("metadata"), "metadata")
                            out[_as_str(meta.get("shortName"), "shortName")] = _as_list(
                                e.get("disclosures"), "disclosures"
                            )
                    return out

                chk_by_short = _discs_by_short(
                    _as_obj(_as_obj(json.loads(sec_chk.stdout), "sec chk").get("document"), "sec chk doc")
                )
                unc_by_short = _discs_by_short(
                    _as_obj(_as_obj(json.loads(sec_unc.stdout), "sec unc").get("document"), "sec unc doc")
                )
                self.assertEqual(unc_by_short, chk_by_short)
                self.assertEqual(len(unc_by_short["inside_sec"]), 1)
                self.assertEqual(len(unc_by_short["outside_sec"]), 0)

            # 5. Syntactically valid draft with an elaboration error still renders in `--unchecked` mode.
            with self.subTest(case="draft-elab-error"):
                draft_src = (
                    "import ArtaReader\n\n"
                    "namespace DraftTest\n"
                    "arta_book\n\n"
                    "Theorem wip\n"
                    "  0 = 1\n"
                    "Proof\n"
                    "  Then 0 = 1, as desired\n"
                    "    := rfl\n\n"
                    "end DraftTest\n"
                )
                draft_raw = draft_src.encode("utf-8")
                draft_path = tmp_dir / "DraftWip.lean"
                draft_path.write_bytes(draft_raw)
                draft_proc = _run_arta("dev", "render-document", "--unchecked", str(draft_path))
                self.assertEqual(draft_proc.returncode, 0, draft_proc.stderr + draft_proc.stdout)
                draft_doc = _as_obj(_as_obj(json.loads(draft_proc.stdout), "draft env").get("document"), "draft doc")
                _assert_valid_document_partition(draft_doc, draft_raw)

    def test_comments_only_from_token_trivia(self) -> None:
        """Comments come only from Lean's original token trivia and EOF, never scanning strings or quoted names."""
        source = (
            "-- Copyright 2026 Test Author\n"
            "import ArtaReader\n\n"
            "namespace TriviaCommentsTest\n"
            "arta_book\n\n"
            'def label : String := "left -- still a string"\n\n'
            "def «a--b» : Nat := 1\n\n"
            'def blockStr : String := "left /- not a comment -/ right"\n\n'
            "def «a/-b-/c» : Nat := 2\n\n"
            "def withRealComment : Nat := -- real line comment\n"
            "  /- real block -/ 3\n\n"
            "Theorem trivial_thm\n"
            "  0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n\n"
            "end TriviaCommentsTest\n"
            "-- trailing eof comment\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "TriviaCommentsTest.lean"
            path.write_bytes(raw)
            for mode_label, flags in (("checked", ()), ("unchecked", ("--unchecked",))):
                with self.subTest(mode=mode_label):
                    proc = _run_arta("dev", "render-document", *flags, str(path))
                    self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                    envelope = _as_obj(json.loads(proc.stdout), f"{mode_label} envelope")
                    if mode_label == "checked":
                        self.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), "accepted")
                    doc = _as_obj(envelope.get("document"), f"{mode_label} doc")
                    _assert_valid_document_partition(doc, raw)

                    elems = [_as_obj(e, "elem") for e in _as_list(doc.get("elements"), "elements")]
                    other_by_name: dict[str, JsonObj] = {}
                    for e in elems:
                        if e.get("kind") == "otherDecl":
                            other_by_name[_as_str(e.get("name"), "otherDecl.name")] = e

                    # String literals and French-quoted identifiers containing `--` or `/-` must NOT split into comments.
                    for decl_name in (
                        "TriviaCommentsTest.label",
                        "TriviaCommentsTest.«a--b»",
                        "TriviaCommentsTest.blockStr",
                        "TriviaCommentsTest.«a/-b-/c»",
                    ):
                        self.assertIn(decl_name, other_by_name, f"missing {decl_name} in {list(other_by_name.keys())}")
                        decl = other_by_name[decl_name]
                        parts = [_as_obj(p, "part") for p in _as_list(decl.get("parts"), "parts")]
                        comment_parts = [p for p in parts if p.get("kind") == "comment"]
                        self.assertEqual(
                            comment_parts,
                            [],
                            f"{mode_label}/{decl_name}: falsely split non-trivia into comments: {comment_parts!r}",
                        )
                        self.assertEqual(
                            [p.get("kind") for p in parts],
                            ["body"],
                            f"{mode_label}/{decl_name}: expected single body part, got {parts!r}",
                        )

                    # Real token-trivia comments inside `def withRealComment` MUST be split as comments.
                    real_decl = other_by_name["TriviaCommentsTest.withRealComment"]
                    real_parts = [_as_obj(p, "part") for p in _as_list(real_decl.get("parts"), "parts")]
                    real_comments = [
                        (p.get("commentKind"), raw[s:e].decode("utf-8"))
                        for p in real_parts
                        if p.get("kind") == "comment"
                        for s, e in [_span_pair(p)]
                    ]
                    self.assertEqual(
                        real_comments,
                        [("line", "-- real line comment"), ("block", "/- real block -/")],
                        f"{mode_label}: real token-trivia comments missing or wrong: {real_comments!r}",
                    )

                    # Leading license comment before `import` and trailing EOF comment must both be comments.
                    top_comments = [
                        (e.get("commentKind"), e.get("isLicenseHeader"), _as_str(e.get("text"), "comment.text"))
                        for e in elems
                        if e.get("kind") == "comment"
                    ]
                    self.assertIn(("line", True, "-- Copyright 2026 Test Author"), top_comments)
                    self.assertIn(("line", False, "-- trailing eof comment"), top_comments)

    def test_book_membership_and_transcribed_libraries(self) -> None:
        """Derive transcribed candidates from parsed commands and expose checked module's transcribedLibraries."""
        cases: tuple[tuple[str, str, list[str]], ...] = (
            (
                "module-doc-decoy",
                "import Corpus.Axler.Ch3E\n\n"
                "/-!\n"
                "arta_book transcribing Corpus.Axler\n"
                "-/\n\n"
                "namespace BookDocDecoy\n"
                "arta_book\n\n"
                "Theorem ok\n"
                "  0 = 0\n"
                "Proof\n"
                "  Then 0 = 0, as desired\n"
                "    := rfl\n\n"
                "end BookDocDecoy\n",
                [],
            ),
            (
                "next-line-indented",
                "import Corpus.Axler.Ch3E\n\n"
                "namespace BookNextLine\n"
                "arta_book transcribing\n"
                "  Corpus.Axler\n\n"
                "Theorem ok\n"
                "  0 = 0\n"
                "Proof\n"
                "  Then 0 = 0, as desired\n"
                "    := rfl\n\n"
                "end BookNextLine\n",
                ["Corpus.Axler"],
            ),
            (
                "source-and-next-line-transcribing",
                "import Corpus.Axler.Ch3E\n\n"
                "namespace BookSourceNextLine\n"
                "arta_book source Demo2026\n"
                "  transcribing\n"
                "    Corpus.Axler\n\n"
                "Theorem ok\n"
                "  0 = 0\n"
                "Proof\n"
                "  Then 0 = 0, as desired\n"
                "    := rfl\n\n"
                "end BookSourceNextLine\n",
                ["Corpus.Axler"],
            ),
            (
                "comment-and-string-decoy",
                "import Corpus.Axler.Ch3E\n\n"
                "-- arta_book transcribing Corpus.Axler\n"
                "namespace BookCommentDecoy\n"
                "arta_book\n\n"
                'def note : String := "\narta_book transcribing Corpus.Axler\n"\n\n'
                "Theorem ok\n"
                "  0 = 0\n"
                "Proof\n"
                "  Then 0 = 0, as desired\n"
                "    := rfl\n\n"
                "end BookCommentDecoy\n",
                [],
            ),
        )
        with tempfile.TemporaryDirectory() as tmp:
            for label, source, expected_transcribed in cases:
                with self.subTest(case=label):
                    raw = source.encode("utf-8")
                    path = Path(tmp) / f"{label.replace('-', '_')}.lean"
                    path.write_bytes(raw)

                    cls_proc = _run_arta("dev", "render-document", "--classify-only", str(path))
                    self.assertEqual(cls_proc.returncode, 0, cls_proc.stderr + cls_proc.stdout)
                    cls_env = _as_obj(json.loads(cls_proc.stdout), f"{label} classified")
                    self.assertEqual(cls_env.get("kind"), "classified")
                    self.assertIs(cls_env.get("isAggregator"), False)
                    self.assertEqual(_as_list(cls_env.get("imports"), "imports"), ["Corpus.Axler.Ch3E"])
                    self.assertEqual(
                        _as_list(cls_env.get("transcribed"), "classified.transcribed"),
                        expected_transcribed,
                        f"{label}: --classify-only transcribed mismatch",
                    )

                    chk_proc = _run_arta("dev", "render-document", str(path))
                    self.assertEqual(chk_proc.returncode, 0, chk_proc.stderr + chk_proc.stdout)
                    chk_env = _as_obj(json.loads(chk_proc.stdout), f"{label} checked")
                    self.assertEqual(chk_env.get("kind"), "checked")
                    self.assertEqual(_as_obj(chk_env.get("check"), "check").get("status"), "accepted")
                    self.assertEqual(
                        _as_list(chk_env.get("transcribed"), "checked.transcribed"),
                        expected_transcribed,
                        f"{label}: checked transcribedLibraries mismatch",
                    )
                    _assert_valid_document_partition(_as_obj(chk_env.get("document"), "document"), raw)

    def test_proof_steps_and_ch5e_316_justifications(self) -> None:
        """Split chains and nested sentences via Arta.Obligations.sentences and Extent.of (Ch5E:44-49 and all 316 justifications)."""
        just_proc = _run_arta("dev", "justifications", str(CH5E))
        self.assertEqual(just_proc.returncode, 0, just_proc.stderr + just_proc.stdout)
        expected_justs: list[tuple[int, int]] = []
        for line in just_proc.stdout.splitlines():
            if not line.strip():
                continue
            rec = _as_obj(json.loads(line), "justifications record")
            if rec.get("kind") == "justification":
                expected_justs.append(
                    (_as_int(rec.get("assign"), "assign"), _as_int(rec.get("stop"), "stop"))
                )
        self.assertEqual(len(expected_justs), 316, f"expected 316 Ch5E justifications, got {len(expected_justs)}")

        raw, doc = _render_checked_once(CH5E)
        parts = _iter_result_parts(doc)
        emitted_justs: list[tuple[int, int]] = []
        for part in parts:
            just_obj = part.get("justification")
            if just_obj is not None:
                emitted_justs.append(_span_pair(_as_obj(just_obj, "justification")))

        self.assertEqual(
            len(emitted_justs),
            len(set(emitted_justs)),
            "duplicate justification spans emitted in Ch5E",
        )
        self.assertEqual(
            len(emitted_justs),
            316,
            f"expected all 316 Ch5E justifications emitted, got {len(emitted_justs)}",
        )
        self.assertEqual(
            sorted(emitted_justs),
            sorted(expected_justs),
            "emitted justification spans do not match checker's dev justifications 1-to-1",
        )

        # Ch5E:44-49 (`Then matrix_product ... := this`) must be 3 separate proofSteps with independent justifications.
        lines = raw.splitlines(keepends=True)
        l44_start = sum(len(ln) for ln in lines[:43])
        l49_end = sum(len(ln) for ln in lines[:49])
        chain_steps = [
            p
            for p in parts
            if p.get("kind") == "proofStep"
            and l44_start <= _span_pair(p)[0]
            and _span_pair(p)[1] <= l49_end
        ]
        self.assertEqual(
            len(chain_steps),
            3,
            f"expected 3 proofSteps for Ch5E:44-49, got {len(chain_steps)}: {chain_steps!r}",
        )
        self.assertIs(chain_steps[0].get("aligned"), False)
        self.assertIs(chain_steps[1].get("aligned"), True)
        self.assertIs(chain_steps[2].get("aligned"), True)
        # The links stand under the `=` of the first claim, and only that claim has a relation.
        relation = _as_obj(chain_steps[0].get("relation"), "relation")
        self.assertEqual(raw[_as_int(relation["start"]):_as_int(relation["end"])], b"=")
        self.assertEqual([step.get("relation") for step in chain_steps[1:]], [None, None])
        for idx, step in enumerate(chain_steps):
            j_raw = step.get("justification")
            self.assertIsNotNone(j_raw, f"Ch5E:44-49 step {idx} missing justification")
            js, je = _span_pair(_as_obj(j_raw, f"step {idx} justification"))
            self.assertTrue(
                raw[js:je].startswith(b":="),
                f"Ch5E:44-49 step {idx} justification does not start with ':=': {raw[js:je]!r}",
            )
            for inl in _iter_inlines(step):
                if inl.get("kind") == "prose":
                    ps, pe = _span_pair(inl)
                    self.assertNotIn(
                        b":=",
                        raw[ps:pe],
                        f"Ch5E:44-49 step {idx} leaked proof term into prose: {raw[ps:pe]!r}",
                    )

    def test_citation_targets_and_proving_theorem(self) -> None:
        """Citation targets come from ProseReason.resolve, Scope.moduleOf, and provingTheorem (Ch5E:276, second starter theorem, Ch4:533)."""
        # 1. Second starter theorem citing `By reflexive` inside `namespace FirstBook`.
        starter_second = (
            "import ArtaReader\n\n"
            "namespace FirstBook\n\n"
            "arta_book\n\n"
            "Theorem reflexive\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "Theorem reflexive_again\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  By reflexive, n = n, as desired\n"
            "    := reflexive n\n\n"
            "end FirstBook\n"
        )
        raw_second = starter_second.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            second_path = Path(tmp) / "SecondStarter.lean"
            second_path.write_bytes(raw_second)
            for mode_label, flags in (("checked", ()), ("unchecked", ("--unchecked",))):
                with self.subTest(case="second-starter", mode=mode_label):
                    proc = _run_arta("dev", "render-document", *flags, str(second_path))
                    self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                    env_obj = _as_obj(json.loads(proc.stdout), f"{mode_label} second-starter")
                    if mode_label == "checked":
                        self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
                    doc_s = _as_obj(env_obj.get("document"), f"{mode_label} second-starter doc")
                    _assert_valid_document_partition(doc_s, raw_second)
                    doc_mod = _as_str(doc_s.get("module"), "module")
                    cites = [
                        (raw_second[s:e].decode("utf-8"), _as_list(inl.get("targets"), "targets"))
                        for inl in _iter_inlines(doc_s)
                        if inl.get("kind") == "citation"
                        for s, e in [_span_pair(inl)]
                    ]
                    self.assertEqual(
                        cites,
                        [("reflexive", [{"kind": "decl", "name": "FirstBook.reflexive", "module": doc_mod}])],
                        f"{mode_label}: By reflexive must resolve to decl FirstBook.reflexive, got {cites!r}",
                    )

        # 2. Ch5E:276 (`By 1.45, 5.77 and hspaces, ∀ k, u k = 0`): 1.45 -> decl, 5.77 -> localDisplay, hspaces -> localHyp.
        with self.subTest(case="ch5e-276"):
            raw_5e, doc_5e = _render_checked_once(CH5E)
            lines_5e = raw_5e.splitlines(keepends=True)
            l276_start = sum(len(ln) for ln in lines_5e[:275])
            l276_end = sum(len(ln) for ln in lines_5e[:276])
            self.assertIn(b"By 1.45, 5.77 and hspaces", raw_5e[l276_start:l276_end])
            cites_276 = {
                raw_5e[s:e].decode("utf-8"): _as_list(inl.get("targets"), "targets")
                for inl in _iter_inlines(doc_5e)
                if inl.get("kind") == "citation"
                for s, e in [_span_pair(inl)]
                if l276_start <= s and e <= l276_end
            }
            self.assertEqual(
                cites_276.get("1.45"),
                [{"kind": "decl", "name": "Corpus.Axler.direct_sum_iff", "module": "Corpus.Axler.Ch1C"}],
                f"Ch5E:276 '1.45' target mismatch: {cites_276!r}",
            )
            self.assertEqual(
                cites_276.get("5.77"),
                [{"kind": "localDisplay", "name": "5.77", "module": None}],
                f"Ch5E:276 '5.77' must resolve to localDisplay (not prose): {cites_276!r}",
            )
            self.assertEqual(
                cites_276.get("hspaces"),
                [{"kind": "localHyp", "name": "hspaces", "module": None}],
                f"Ch5E:276 'hspaces' target mismatch: {cites_276!r}",
            )

        # 3. Ch4:533 (`Theorem 4.8 of Axler2024 is proved by zeros_le_degree`) via provingTheorem + Scope.moduleOf.
        with self.subTest(case="ch4-533"):
            raw_4, doc_4 = _render_checked_once(CH4)
            discharges = [
                _as_obj(e, "discharge")
                for e in _as_list(doc_4.get("elements"), "Ch4 elements")
                if _as_obj(e, "elem").get("kind") == "discharge"
            ]
            by_line = {_as_int(d.get("line"), "line"): d for d in discharges}
            self.assertIn(533, by_line, f"missing Ch4:533 discharge in lines {sorted(by_line.keys())}")
            d533 = by_line[533]
            self.assertEqual(d533.get("premise"), {"source": "Axler2024", "item": "Theorem 4.8"})
            self.assertEqual(
                d533.get("provedByFullName"),
                "Corpus.Axler.zeros_le_degree",
                f"Ch4:533 provedByFullName must be fully qualified: {d533!r}",
            )
            self.assertEqual(d533.get("provedByModule"), "Corpus.Axler.Ch4")
            self.assertIn(b"zeros_le_degree", raw_4[_span_pair(d533)[0] : _span_pair(d533)[1]])

    def test_formula_boundaries_binders_and_types(self) -> None:
        """Binder groups, type arrows, and command-scoped standing binders come from parsed slots (First.lean:8, Group.lean:56, Ch5E:24)."""
        def _line_bounds(raw: bytes, line_no: int) -> tuple[int, int]:
            lines = raw.splitlines(keepends=True)
            lo = sum(len(ln) for ln in lines[: line_no - 1])
            hi = lo + len(lines[line_no - 1])
            return lo, hi

        # 1. First.lean:8 (`Let n ∈ Nat`)
        with self.subTest(case="first-lean-8"):
            raw_1, doc_1 = _render_checked_once(STARTER_FIRST)
            l8_lo, l8_hi = _line_bounds(raw_1, 8)
            self.assertIn(b"Let n \xe2\x88\x88 Nat", raw_1[l8_lo:l8_hi])
            inls_8 = [
                inl
                for inl in _iter_inlines(doc_1)
                if l8_lo <= _span_pair(inl)[0] and _span_pair(inl)[1] <= l8_hi
            ]
            formulas_8 = [inl for inl in inls_8 if inl.get("kind") == "formula"]
            self.assertEqual(
                [raw_1[s:e].decode("utf-8") for inl in formulas_8 for s, e in [_span_pair(inl)]],
                ["n ∈ Nat"],
                f"First.lean:8 must emit 'n ∈ Nat' as one binder formula, got {inls_8!r}",
            )
            self.assertEqual(formulas_8[0].get("role"), "binder")
            tree_8 = _as_obj(formulas_8[0].get("tree"), "First.lean:8 tree")
            self.assertEqual(tree_8.get("nodeKind"), "infix")
            self.assertEqual(tree_8.get("op"), "∈")
            nodes_8 = _iter_formula_nodes(tree_8)
            idents_8 = [n.get("name") for n in nodes_8 if n.get("kind") == "ident"]
            self.assertEqual(idents_8, ["n", "Nat"])
            prose_8 = "".join(
                raw_1[s:e].decode("utf-8")
                for inl in inls_8
                if inl.get("kind") == "prose"
                for s, e in [_span_pair(inl)]
            )
            for forbidden in ("∈", "Nat"):
                self.assertNotIn(forbidden, prose_8, f"First.lean:8 leaked {forbidden!r} into prose: {prose_8!r}")

        # 2. Group.lean:53 (`Throughout, let G be a group`), Group.lean:56 (`Let a, b, c ∈ G`), and Group.lean:13 field binders
        with self.subTest(case="group-lean-56"):
            raw_g, doc_g = _render_checked_once(GROUP_LEAN)
            # Line 53: Throughout, let G be a group
            l53_lo, l53_hi = _line_bounds(raw_g, 53)
            self.assertIn(b"Throughout, let G be a group", raw_g[l53_lo:l53_hi])
            f53 = [
                (inl.get("role"), raw_g[s:e].decode("utf-8"))
                for inl in _iter_inlines(doc_g)
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
                if l53_lo <= s and e <= l53_hi
            ]
            self.assertEqual(
                f53,
                [("binder", "G")],
                f"Group.lean:53 must emit G as a binder formula, got {f53!r}",
            )
            # Line 56: Let a, b, c ∈ G
            l56_lo, l56_hi = _line_bounds(raw_g, 56)
            self.assertIn(b"Let a, b, c \xe2\x88\x88 G", raw_g[l56_lo:l56_hi])
            inls_56 = [
                inl
                for inl in _iter_inlines(doc_g)
                if l56_lo <= _span_pair(inl)[0] and _span_pair(inl)[1] <= l56_hi
            ]
            formulas_56 = [inl for inl in inls_56 if inl.get("kind") == "formula"]
            self.assertEqual(
                [raw_g[s:e].decode("utf-8") for inl in formulas_56 for s, e in [_span_pair(inl)]],
                ["a, b, c ∈ G"],
                f"Group.lean:56 must emit 'a, b, c ∈ G' as one binder formula, got {inls_56!r}",
            )
            self.assertEqual(formulas_56[0].get("role"), "binder")
            tree_56 = _as_obj(formulas_56[0].get("tree"), "Group.lean:56 tree")
            self.assertEqual(tree_56.get("nodeKind"), "infix")
            self.assertEqual(tree_56.get("op"), "∈")
            nodes_56 = _iter_formula_nodes(tree_56)
            idents_56 = [n.get("name") for n in nodes_56 if n.get("kind") == "ident"]
            self.assertEqual(idents_56, ["a", "b", "c", "G"])
            prose_56 = "".join(
                raw_g[s:e].decode("utf-8")
                for inl in inls_56
                if inl.get("kind") == "prose"
                for s, e in [_span_pair(inl)]
            )
            self.assertNotIn("∈", prose_56)
            self.assertNotIn("G", prose_56)
            # Line 13: a multiplication, written a * b ∈ G, for a, b ∈ G,
            l13_lo, l13_hi = _line_bounds(raw_g, 13)
            f13 = [
                (inl.get("role"), raw_g[s:e].decode("utf-8"))
                for inl in _iter_inlines(doc_g)
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
                if l13_lo <= s and e <= l13_hi
            ]
            self.assertIn(("pattern", "a * b"), f13)
            self.assertIn(("term", "G"), f13)
            self.assertIn(("binder", "a, b ∈ G"), f13)

        # 3. Ch5E:24 (`Let n ∈ ℕ and A, B : Fin n → Fin n → F`)
        with self.subTest(case="ch5e-24"):
            raw_5e, doc_5e = _render_checked_once(CH5E)
            l24_lo, l24_hi = _line_bounds(raw_5e, 24)
            self.assertIn(b"Let n \xe2\x88\x88 \xe2\x84\x95 and A, B : Fin n \xe2\x86\x92 Fin n \xe2\x86\x92 F", raw_5e[l24_lo:l24_hi])
            inls_24 = [
                inl
                for inl in _iter_inlines(doc_5e)
                if l24_lo <= _span_pair(inl)[0] and _span_pair(inl)[1] <= l24_hi
            ]
            formulas_24 = [inl for inl in inls_24 if inl.get("kind") == "formula"]
            self.assertEqual(
                [(inl.get("role"), raw_5e[s:e].decode("utf-8")) for inl in formulas_24 for s, e in [_span_pair(inl)]],
                [("binder", "n ∈ ℕ"), ("binder", "A, B : Fin n → Fin n → F")],
                f"Ch5E:24 binder formulas mismatch: {inls_24!r}",
            )
            ab_tree = _as_obj(formulas_24[1].get("tree"), "Ch5E:24 A,B tree")
            self.assertEqual(ab_tree.get("nodeKind"), "ascribe")
            self.assertEqual(ab_tree.get("op"), ":")
            ab_nodes = _iter_formula_nodes(ab_tree)
            arrow_nodes = [
                (raw_5e[s:e].decode("utf-8"), n)
                for n in ab_nodes
                if n.get("kind") == "node" and n.get("nodeKind") == "infix" and n.get("op") == "→"
                for s, e in [_span_pair(n)]
            ]
            self.assertEqual(
                [txt for txt, _ in arrow_nodes],
                ["Fin n → Fin n → F", "Fin n → F"],
                f"Ch5E:24 must keep Fin n → Fin n → F as intact arrow tree, got {arrow_nodes!r}",
            )
            self.assertEqual(
                [n.get("name") for n in ab_nodes if n.get("kind") == "ident"],
                ["A", "B", "Fin", "n", "Fin", "n", "F"],
            )
            prose_24 = "".join(
                raw_5e[s:e].decode("utf-8")
                for inl in inls_24
                if inl.get("kind") == "prose"
                for s, e in [_span_pair(inl)]
            )
            for forbidden in ("→", "F", "ℕ", "∈", ":"):
                self.assertNotIn(forbidden, prose_24, f"Ch5E:24 leaked {forbidden!r} into prose: {prose_24!r}")

        # 4. Command-scoped standing binders (future/closed section binders never leak; in-scope ones apply)
        with self.subTest(case="standing-binder-scope"):
            scoped_src = (
                "import ArtaReader\n\n"
                "namespace ScopeCheck\n\n"
                "arta_book\n\n"
                "Definition LocalField (widget)\n"
                "  A widget is a set F\n\n"
                "section Later\n\n"
                "Throughout, let widget ∈ Nat\n\n"
                "Definition ScopedSpace (scoped space)\n"
                "  A scoped space over widget is a set V\n\n"
                "end Later\n\n"
                "Definition AfterClose (plain widget)\n"
                "  A plain widget is a set W\n\n"
                "end ScopeCheck\n"
            )
            raw_sc = scoped_src.encode("utf-8")
            with tempfile.TemporaryDirectory() as tmp:
                sc_path = Path(tmp) / "ScopeCheck.lean"
                sc_path.write_bytes(raw_sc)
                proc = _run_arta("dev", "render-document", str(sc_path))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                env_obj = _as_obj(json.loads(proc.stdout), "ScopeCheck envelope")
                self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
                doc_sc = _as_obj(env_obj.get("document"), "ScopeCheck doc")
                _assert_valid_document_partition(doc_sc, raw_sc)

                by_name: dict[str, JsonObj] = {}
                for el in _as_list(doc_sc.get("elements"), "elements"):
                    eo = _as_obj(el, "elem")
                    if eo.get("kind") == "result":
                        meta = _as_obj(eo.get("metadata"), "metadata")
                        by_name[_as_str(meta.get("shortName"), "shortName")] = eo

                def _head_formulas(name: str) -> list[tuple[object, str]]:
                    eo = by_name[name]
                    heads = [
                        p
                        for p in _iter_result_parts(eo)
                        if p.get("kind") == "statementClause" and p.get("clauseKind") == "structureHead"
                    ]
                    self.assertEqual(len(heads), 1, f"{name}: expected 1 structureHead, got {heads!r}")
                    return [
                        (inl.get("role"), raw_sc[s:e].decode("utf-8"))
                        for inl in _iter_inlines(heads[0])
                        if inl.get("kind") == "formula"
                        for s, e in [_span_pair(inl)]
                    ]

                # Before section Later: `widget` is prose, only carrier `F` is a binder formula.
                self.assertEqual(_head_formulas("LocalField"), [("binder", "F")])
                # Inside section Later: `widget` is in scope but is not an argument of the structure
                # (`ScopedSpace (V : Type u_1)`), so the noun reads it as a word and it stays prose.
                self.assertEqual(_head_formulas("ScopedSpace"), [("binder", "V")])
                # After end Later: `widget` is out of scope again, only carrier `W` is a binder formula.
                self.assertEqual(_head_formulas("AfterClose"), [("binder", "W")])

    def test_suppose_contradiction_formula_not_that(self) -> None:
        """Ch5E:598 `Suppose for a contradiction that a 0 ≠ 0` must emit formula `a 0 ≠ 0`, not `that`."""
        raw, doc = _render_checked_once(CH5E)
        target_line = "Suppose for a contradiction that a 0 ≠ 0"
        matching_steps = [
            part
            for part in _iter_result_parts(doc)
            if part.get("kind") == "proofStep"
            and raw[_span_pair(part)[0] : _span_pair(part)[1]].decode("utf-8").strip() == target_line
        ]
        self.assertEqual(len(matching_steps), 1, f"expected 1 proofStep for {target_line!r}")
        step = matching_steps[0]
        formulas = [
            raw[s:e].decode("utf-8")
            for inl in _as_list(step.get("inline"), "step.inline")
            for inl_obj in [_as_obj(inl, "inline")]
            if inl_obj.get("kind") == "formula"
            for s, e in [_span_pair(inl_obj)]
        ]
        self.assertNotIn("that", formulas, f"optional word 'that' misclassified as formula: {formulas!r}")
        self.assertEqual(formulas, ["a 0 ≠ 0"], f"expected ['a 0 ≠ 0'], got {formulas!r}")

    def test_scoped_adaptor_and_unresolved_draft_discharge(self) -> None:
        """`open Helper in Theorem 4.8 of BookX is proved by reflexive` resolves inside open; unresolved `--unchecked` draft stays code."""
        starter_text = STARTER_FIRST.read_text(encoding="utf-8")
        wrapped = starter_text.replace(
            "Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n\n    := rfl\n",
            "namespace Helper\n\n"
            "Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n\n    := rfl\n\n"
            "end Helper\n",
        )
        recalled_block = (
            "Theorem recalled (cited: BookX, Theorem 4.8)\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n\n"
        )
        scoped_src = wrapped.replace(
            "end FirstBook",
            recalled_block + "open Helper in\nTheorem 4.8 of BookX is proved by reflexive\n\nend FirstBook",
        )
        qualified_src = wrapped.replace(
            "end FirstBook",
            recalled_block + "Theorem 4.8 of BookX is proved by Helper.reflexive\n\nend FirstBook",
        )
        draft_src = starter_text.replace(
            "end FirstBook",
            "Theorem 4.8 of Axler2024 is proved by absent\n\nend FirstBook",
        )

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            # One path for both spellings: a file inside the package is named by its path, and TMPDIR may lie there.
            discharge_path = tmp_dir / "Discharge.lean"
            draft_path = tmp_dir / "DraftDischarge.lean"
            draft_path.write_text(draft_src, encoding="utf-8")

            with self.subTest(case="checked-open-in-adaptor"):
                discharge_path.write_text(scoped_src, encoding="utf-8")
                proc_s = _run_arta("dev", "render-document", str(discharge_path))
                self.assertEqual(proc_s.returncode, 0, proc_s.stderr + proc_s.stdout)
                env_s = _as_obj(json.loads(proc_s.stdout), "scoped envelope")
                self.assertEqual(_as_obj(env_s.get("check"), "check").get("status"), "accepted")
                doc_s = _as_obj(env_s.get("document"), "scoped document")
                _assert_valid_document_partition(doc_s, discharge_path.read_bytes())

                discharge_path.write_text(qualified_src, encoding="utf-8")
                proc_q = _run_arta("dev", "render-document", str(discharge_path))
                self.assertEqual(proc_q.returncode, 0, proc_q.stderr + proc_q.stdout)
                env_q = _as_obj(json.loads(proc_q.stdout), "qualified envelope")
                self.assertEqual(_as_obj(env_q.get("check"), "check").get("status"), "accepted")
                doc_q = _as_obj(env_q.get("document"), "qualified document")
                _assert_valid_document_partition(doc_q, discharge_path.read_bytes())

                discharges_s = [
                    _as_obj(e, "elem")
                    for e in _as_list(doc_s.get("elements"), "elements")
                    if _as_obj(e, "elem").get("kind") == "discharge"
                ]
                discharges_q = [
                    _as_obj(e, "elem")
                    for e in _as_list(doc_q.get("elements"), "elements")
                    if _as_obj(e, "elem").get("kind") == "discharge"
                ]
                self.assertEqual(len(discharges_s), 1)
                self.assertEqual(len(discharges_q), 1)
                self.assertEqual(
                    discharges_s[0].get("provedByFullName"),
                    "FirstBook.Helper.reflexive",
                    f"scoped discharge lost full name: {discharges_s[0]!r}",
                )
                self.assertEqual(
                    discharges_s[0].get("provedByModule"),
                    discharges_q[0].get("provedByModule"),
                )

            with self.subTest(case="unchecked-unresolved-draft-stays-code"):
                proc_d = _run_arta("dev", "render-document", "--unchecked", str(draft_path))
                self.assertEqual(proc_d.returncode, 0, proc_d.stderr + proc_d.stdout)
                env_d = _as_obj(json.loads(proc_d.stdout), "draft envelope")
                doc_d = _as_obj(env_d.get("document"), "draft document")
                _assert_valid_document_partition(doc_d, draft_path.read_bytes())
                discharges_d = [
                    _as_obj(e, "elem")
                    for e in _as_list(doc_d.get("elements"), "elements")
                    if _as_obj(e, "elem").get("kind") == "discharge"
                ]
                self.assertEqual(
                    discharges_d,
                    [],
                    f"unresolved draft adaptor fabricated discharge target: {discharges_d!r}",
                )
                code_elems = [
                    _as_str(_as_obj(e, "elem").get("text"), "text")
                    for e in _as_list(doc_d.get("elements"), "elements")
                    if _as_obj(e, "elem").get("kind") == "commandCode"
                ]
                self.assertTrue(
                    any("Theorem 4.8 of Axler2024 is proved by absent" in t for t in code_elems),
                    f"expected unresolved draft adaptor as commandCode, got {code_elems!r}",
                )

    def test_a_carriage_return_that_stands_alone_gives_no_document(self) -> None:
        """A page may show the text after it as a line of its own, and a comment would seem to end in code that Lean
        never read. So no text may hold one, whether the file is checked or not."""
        starter_bytes = STARTER_FIRST.read_bytes()
        marker = b"end FirstBook"
        self.assertIn(marker, starter_bytes)
        raw = starter_bytes.replace(marker, b"-- alpha\rdef fake : Nat := 44\n\n" + marker, 1)

        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "BareCrComment.lean"
            p.write_bytes(raw)
            for flags in ((), ("--unchecked",)):
                with self.subTest(flags=flags):
                    proc = _run_arta("dev", "render-document", *flags, str(p))
                    self.assertEqual(proc.returncode, 1, proc.stderr + proc.stdout)
                    self.assertIsNone(_as_obj(json.loads(proc.stdout), "bare-cr envelope").get("document"))
                    self.assertIn("U+000D, a carriage return that stands alone, at column 9", proc.stdout)

    def test_definition_pattern_with_grouping_clause(self) -> None:
        """Definition patterns with `, grouping as ... does,` must not collapse the whole LHS into prose."""
        starter_text = STARTER_FIRST.read_text(encoding="utf-8")
        combine_src = starter_text.replace(
            "end FirstBook",
            "Definition Combine\n"
            "  Let x, y ∈ Nat\n"
            "  Define x ⊹ y, grouping as + does, = x + y\n\n"
            "end FirstBook",
        )
        ch5a_lines = CH5A.read_text(encoding="utf-8").splitlines(keepends=True)
        ch5a_slice_src = "".join(ch5a_lines[:92]) + "\nend Operators\nend Corpus.Axler\n"

        cases: tuple[tuple[str, str, str, str, str], ...] = (
            ("combine-starter", combine_src, "Combine", "x ⊹ y", ", grouping as + does,"),
            ("ch5a-restrict-operator", ch5a_slice_src, "restrictOperator", "T |_ U", ", grouping as ^ does,"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for label, src, short_name, pattern_text, grouping_text in cases:
                with self.subTest(case=label):
                    p = tmp_dir / f"{short_name}.lean"
                    raw = src.encode("utf-8")
                    p.write_bytes(raw)
                    proc = _run_arta("dev", "render-document", str(p))
                    self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                    env_obj = _as_obj(json.loads(proc.stdout), f"{label} envelope")
                    self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
                    doc = _as_obj(env_obj.get("document"), f"{label} document")
                    _assert_valid_document_partition(doc, raw)

                    results = [
                        _as_obj(e, "elem")
                        for e in _as_list(doc.get("elements"), "elements")
                        if _as_obj(e, "elem").get("kind") == "result"
                        and _as_obj(_as_obj(e, "elem").get("metadata"), "metadata").get("shortName")
                        == short_name
                    ]
                    self.assertEqual(len(results), 1, f"{label}: missing result {short_name}")
                    def_bodies = [
                        part
                        for part in _iter_result_parts(results[0])
                        if part.get("kind") == "statementClause"
                        and part.get("clauseKind") == "definitionBody"
                    ]
                    self.assertEqual(len(def_bodies), 1, f"{label}: missing definitionBody")
                    body_start, body_end = _span_pair(def_bodies[0])
                    pat_bytes = pattern_text.encode("utf-8")
                    pat_start = raw.index(pat_bytes, body_start, body_end)
                    pat_end = pat_start + len(pat_bytes)
                    grp_bytes = grouping_text.encode("utf-8")
                    grp_start = raw.index(grp_bytes, pat_end, body_end)
                    grp_end = grp_start + len(grp_bytes)

                    inlines = _iter_inlines(def_bodies[0])
                    pat_formulas = [
                        (inl.get("role"), raw[s:e].decode("utf-8"))
                        for inl in inlines
                        if inl.get("kind") == "formula"
                        for s, e in [_span_pair(inl)]
                        if pat_start <= s and e <= pat_end
                    ]
                    self.assertTrue(
                        pat_formulas,
                        f"{label}: pattern {pattern_text!r} lost to prose; inlines="
                        f"{[(i.get('kind'), raw[_span_pair(i)[0]:_span_pair(i)[1]].decode('utf-8')) for i in inlines]!r}",
                    )
                    for inl in inlines:
                        if inl.get("kind") == "formula":
                            s, e = _span_pair(inl)
                            txt = raw[s:e].decode("utf-8")
                            self.assertFalse(
                                "grouping" in txt and s < grp_end and e > grp_start,
                                f"{label}: grouping prose swallowed into formula: {txt!r}",
                            )

    def test_nested_by_omega_term_not_labeled_tactic(self) -> None:
        """Terms containing nested `by omega` must have isTactic=False (Ch5E: 67 tactics, not 71)."""
        raw, doc = _render_checked_once(CH5E)
        justs: dict[tuple[int, int], bool] = {}
        for part in _iter_result_parts(doc):
            just_obj = part.get("justification")
            if isinstance(just_obj, dict):
                j = cast(JsonObj, just_obj)
                is_tactic = j.get("isTactic")
                self.assertIsInstance(is_tactic, bool)
                justs[_span_pair(j)] = cast(bool, is_tactic)

        self.assertEqual(len(justs), 316, f"expected 316 Ch5E justifications, got {len(justs)}")
        nested_terms = (
            ":= Fin.ext (by omega)",
            ":= (show n + j.val ≤ n + k.val from by omega)",
            ":= initial_span_member v (by omega)",
            ":= (show 0 ≤ 1 + k.val from by omega)",
        )
        for expected_text in nested_terms:
            written = expected_text.encode("utf-8")
            self.assertEqual(raw.count(written), 1, expected_text)
            lo = raw.index(written)
            hi = lo + len(written)
            self.assertIn((lo, hi), justs, f"missing Ch5E justification [{lo}, {hi})")
            self.assertFalse(
                justs[(lo, hi)],
                f"term justification [{lo}, {hi}) {expected_text!r} mislabeled isTactic=True",
            )
        tactic_count = sum(1 for v in justs.values() if v)
        self.assertEqual(
            tactic_count,
            67,
            f"expected 67 tactic justifications in Ch5E (root byTactic test), got {tactic_count}",
        )

    def test_combined_workspace_and_file_error_parity(self) -> None:
        """When workspace options and input file both fail, render-document must match check's exact refusal record."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            empty_cwd = tmp_dir / "no_lake_ws"
            empty_cwd.mkdir()
            missing_file = tmp_dir / "missing.lean"
            bad_utf8_file = tmp_dir / "invalid_utf8.lean"
            bad_utf8_file.write_bytes(b"\xff\xfe\x80\n")

            for label, src_path in (
                ("workspace+missing-input", missing_file),
                ("workspace+invalid-utf8", bad_utf8_file),
            ):
                with self.subTest(case=label):
                    chk = _run_arta(
                        "check",
                        str(src_path),
                        "--json",
                        cwd=empty_cwd,
                        exe=TOOL_BIN,
                    )
                    self.assertEqual(chk.returncode, 3, chk.stderr + chk.stdout)
                    chk_record = _as_obj(json.loads(chk.stdout), f"{label} check record")
                    self.assertEqual(chk_record.get("status"), "inconclusive")

                    rnd = _run_arta(
                        "dev",
                        "render-document",
                        str(src_path),
                        cwd=empty_cwd,
                        exe=TOOL_BIN,
                    )
                    self.assertEqual(rnd.returncode, chk.returncode, rnd.stderr + rnd.stdout)
                    envelope = _as_obj(json.loads(rnd.stdout), f"{label} render envelope")
                    self.assertEqual(envelope.get("kind"), "checked")
                    self.assertIsNone(envelope.get("document"))
                    self.assertIs(envelope.get("documentWritten"), False)
                    self.assertEqual(
                        _as_obj(envelope.get("check"), f"{label} render check record"),
                        chk_record,
                        f"{label}: render-document reported different refusal precedence than check",
                    )

    def test_stated_motive_binder_is_not_the_word_for(self) -> None:
        """`We use induction on k, proving P for k = a, ..., b` must emit binder `k`, never `'for'`."""
        src = (
            "import ArtaReader\n\n"
            "namespace StatedMotiveTest\n\n"
            "arta_book\n\n"
            "Theorem stated_motive_demo\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  We use induction on k, proving k = k for k = 0, …, n\n"
            "  Case 0\n"
            "    Then 0 = 0, as desired\n"
            "      := rfl\n"
            "  Case j + 1\n"
            "    Then j + 1 = j + 1, as desired\n"
            "      := rfl\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "end StatedMotiveTest\n"
        )
        raw = src.encode("utf-8")
        target_line = "We use induction on k, proving k = k for k = 0, …, n"
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "StatedMotiveTest.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "statedMotive envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "statedMotive doc")
            _assert_valid_document_partition(doc, raw)

            steps = [
                part
                for part in _iter_result_parts(doc)
                if part.get("kind") == "proofStep"
                and raw[_span_pair(part)[0] : _span_pair(part)[1]].decode("utf-8").strip() == target_line
            ]
            self.assertEqual(len(steps), 1, f"expected 1 proofStep for {target_line!r}")
            formulas = [
                raw[s:e].decode("utf-8")
                for inl in _as_list(steps[0].get("inline"), "step.inline")
                for inl_obj in [_as_obj(inl, "inline")]
                if inl_obj.get("kind") == "formula"
                for s, e in [_span_pair(inl_obj)]
            ]
            self.assertNotIn("for", formulas, f"keyword 'for' misclassified as formula: {formulas!r}")
            self.assertTrue(
                any("k = 0" in f or f == "k" for f in formulas[2:]),
                f"missing second binder 'k' in formulas: {formulas!r}",
            )
            self.assertIn("k = k", formulas, f"missing motive formula 'k = k': {formulas!r}")
            self.assertIn("n", formulas, f"missing upper bound 'n': {formulas!r}")

    def test_define_properties_binder_not_pattern(self) -> None:
        """`definePropertiesSentence` and `definePropertiesBlock` emit defined name as binder, not pattern."""
        src = (
            "import ArtaReader\n\n"
            "namespace DefinePropsTest\n\n"
            "arta_book\n\n"
            "Theorem define_props_demo\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  Define w to be the unique y ∈ Nat such that y = n\n"
            "    := ⟨n, rfl, fun _ h ↦ h⟩\n"
            "  Define z to be the unique y ∈ Nat such that y = n\n"
            "    Then ∃ value : Nat, value = n ∧ ∀ other : Nat, other = n → other = value, as desired\n"
            "      := ⟨n, rfl, fun _ h ↦ h⟩\n"
            "  Then n = w\n"
            "           := ‹w = n›.symm\n"
            "         = n\n"
            "           := ‹w = n›\n"
            "         = z\n"
            "           := ‹z = n›.symm\n"
            "         = n, as desired\n"
            "           := ‹z = n›\n\n"
            "end DefinePropsTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "DefinePropsTest.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "defineProps envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "defineProps doc")
            _assert_valid_document_partition(doc, raw)

            for label, line_prefix, def_name in (
                ("definePropertiesSentence", "Define w to be the unique y ∈ Nat such that y = n", "w"),
                ("definePropertiesBlock", "Define z to be the unique y ∈ Nat such that y = n", "z"),
            ):
                with self.subTest(case=label):
                    steps = [
                        part
                        for part in _iter_result_parts(doc)
                        if part.get("kind") == "proofStep"
                        and raw[_span_pair(part)[0] : _span_pair(part)[1]].decode("utf-8").lstrip().startswith(line_prefix)
                    ]
                    self.assertEqual(len(steps), 1, f"{label}: expected 1 proofStep starting {line_prefix!r}")
                    formulas = [
                        (inl_obj.get("role"), raw[s:e].decode("utf-8"))
                        for inl in _as_list(steps[0].get("inline"), "step.inline")
                        for inl_obj in [_as_obj(inl, "inline")]
                        if inl_obj.get("kind") == "formula"
                        for s, e in [_span_pair(inl_obj)]
                    ]
                    self.assertIn(
                        ("binder", def_name),
                        formulas,
                        f"{label}: defined name {def_name!r} must have role 'binder', got {formulas!r}",
                    )
                    self.assertNotIn(
                        ("pattern", def_name),
                        formulas,
                        f"{label}: defined name {def_name!r} misclassified as pattern: {formulas!r}",
                    )
                    self.assertTrue(
                        any(txt == "y = n" for _, txt in formulas),
                        f"{label}: missing defining property 'y = n': {formulas!r}",
                    )

    def test_suppose_not_and_induction_clause(self) -> None:
        """`supposeSentence` (`Suppose not`) and `inductionClause` (`smaller values of ℓ`)."""
        with self.subTest(case="suppose-not"):
            src = (
                "import ArtaReader\n\n"
                "namespace SupposeNotTest\n\n"
                "arta_book\n\n"
                "Theorem suppose_not_demo\n"
                "  Let n ∈ Nat\n"
                "  Then n = n\n"
                "Proof\n"
                "  Suppose not\n"
                "  Then n = n, a contradiction\n"
                "    := rfl\n\n"
                "end SupposeNotTest\n"
            )
            raw = src.encode("utf-8")
            with tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp) / "SupposeNotTest.lean"
                p.write_bytes(raw)
                proc = _run_arta("dev", "render-document", str(p))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                env_obj = _as_obj(json.loads(proc.stdout), "supposeNot envelope")
                self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
                doc = _as_obj(env_obj.get("document"), "supposeNot doc")
                _assert_valid_document_partition(doc, raw)
                steps = [
                    part
                    for part in _iter_result_parts(doc)
                    if part.get("kind") == "proofStep"
                    and raw[_span_pair(part)[0] : _span_pair(part)[1]].decode("utf-8").strip() == "Suppose not"
                ]
                self.assertEqual(len(steps), 1, "expected 1 proofStep for 'Suppose not'")
                formulas = [
                    raw[s:e].decode("utf-8")
                    for inl in _as_list(steps[0].get("inline"), "step.inline")
                    for inl_obj in [_as_obj(inl, "inline")]
                    if inl_obj.get("kind") == "formula"
                    for s, e in [_span_pair(inl_obj)]
                ]
                self.assertEqual(
                    formulas,
                    [],
                    f"Suppose not must emit no formula (not 'not'): {formulas!r}",
                )

        with self.subTest(case="induction-clause"):
            comp_path = CHECKER_DIR / "Corpus" / "LinearAlgebraAndSequences" / "ComparisonSequences.lean"
            raw_c, doc_c = _render_checked_once(comp_path)
            target_prefix = "Now suppose ℓ ≥ 1, and the desired result holds for all smaller values of ℓ"
            steps = [
                part
                for part in _iter_result_parts(doc_c)
                if part.get("kind") == "proofStep"
                and raw_c[_span_pair(part)[0] : _span_pair(part)[1]].decode("utf-8").lstrip().startswith(target_prefix)
            ]
            self.assertEqual(len(steps), 1, f"expected 1 proofStep for {target_prefix!r}")
            formulas = [
                raw_c[s:e].decode("utf-8")
                for inl in _as_list(steps[0].get("inline"), "step.inline")
                for inl_obj in [_as_obj(inl, "inline")]
                if inl_obj.get("kind") == "formula"
                for s, e in [_span_pair(inl_obj)]
            ]
            self.assertEqual(
                formulas,
                ["ℓ ≥ 1", "ℓ"],
                f"inductionClause must emit both 'ℓ ≥ 1' and 'ℓ', got {formulas!r}",
            )

    def test_with_phrase_source_and_holes(self) -> None:
        """`Structures.withPhrase` emits subject, `of V` source, and phrase hole `F`."""
        ch1c = CHECKER_DIR / "Corpus" / "Axler" / "Ch1C.lean"
        raw, doc = _render_checked_once(ch1c)
        lines = raw.splitlines(keepends=True)
        l21_lo = sum(len(ln) for ln in lines[:20])
        l21_hi = l21_lo + len(lines[20])
        self.assertIn(b"U, with the additive identity, addition and scalar multiplication of V, is a vector space over F", raw[l21_lo:l21_hi])
        formulas = [
            raw[s:e].decode("utf-8")
            for inl in _iter_inlines(doc)
            if inl.get("kind") == "formula"
            for s, e in [_span_pair(inl)]
            if l21_lo <= s and e <= l21_hi
        ]
        self.assertEqual(
            formulas,
            ["U", "V", "F"],
            f"withPhrase on Ch1C:21 must emit ['U', 'V', 'F'], got {formulas!r}",
        )

    def test_refused_sentence_emitted_as_source_with_extent(self) -> None:
        """Refused proof sentences emit `refusedSentence` with exact extent and diagnostic in both checked and --unchecked modes."""
        with self.subTest(case="unchecked-refused-sentences"):
            draft_src = (
                "import ArtaReader\n\n"
                "namespace RefusedDraftTest\n\n"
                "arta_book\n\n"
                "Theorem draft_refused\n"
                "  Let n ∈ Nat\n"
                "  Then n = n\n"
                "Proof\n"
                "  We claim that n = n\n"
                "    simp\n"
                "    Then n = n, as desired\n"
                "      := rfl\n"
                "  Then n = n, as desired\n"
                "    := rfl\n\n"
                "end RefusedDraftTest\n"
            )
            raw = draft_src.encode("utf-8")
            with tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp) / "RefusedDraftTest.lean"
                p.write_bytes(raw)
                proc = _run_arta("dev", "render-document", "--unchecked", str(p))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                env_obj = _as_obj(json.loads(proc.stdout), "unchecked refused envelope")
                doc = _as_obj(env_obj.get("document"), "unchecked refused doc")
                _assert_valid_document_partition(doc, raw)

                refused = [
                    part for part in _iter_result_parts(doc) if part.get("kind") == "refusedSentence"
                ]
                self.assertEqual(len(refused), 1, f"expected 1 refusedSentence, got {refused!r}")
                r0_s, r0_e = _span_pair(refused[0])
                self.assertEqual(raw[r0_s:r0_e].decode("utf-8"), "simp")
                self.assertEqual(refused[0].get("reason"), "coreUnread")
                self.assertTrue(_as_str(refused[0].get("message"), "message"))

                steps = [
                    part for part in _iter_result_parts(doc) if part.get("kind") == "proofStep"
                ]
                self.assertEqual(
                    len(steps),
                    3,
                    f"parent We claim and both valid siblings should still render as proofStep: {steps!r}",
                )

        # A draft with a sentence that does not parse has no document. `arta-lean` reads every file
        # with the collecting of failures off, so the option for it makes no difference.
        unparsed = draft_src.replace("\n\nend ", "\n  We consider nonsense here\n\nend ")
        collected = unparsed.replace("Theorem ", "set_option arta.collectFailures true\n\nTheorem ")
        for case, source in (("unparsed-sentence", unparsed), ("unparsed-sentence-collected", collected)):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp) / "RefusedDraftTest.lean"
                p.write_bytes(source.encode("utf-8"))
                proc = _run_arta("dev", "render-document", "--unchecked", str(p))
                self.assertEqual(proc.returncode, 1, proc.stderr + proc.stdout)
                env_obj = _as_obj(json.loads(proc.stdout), "unparsed envelope")
                self.assertIsNone(env_obj.get("document"))
                line = source[: source.index("We consider")].count("\n") + 1
                self.assertRegex(_as_str(env_obj.get("error"), "error"), rf"^line {line}: ")

        with self.subTest(case="unchecked-core-gap-and-token-problem"):
            gap_src = (
                "import ArtaReader\n\n"
                "namespace RefusedGapTest\n\n"
                "arta_book\n\n"
                "Theorem gap_refused\n"
                "  Let n ∈ Nat\n"
                "  Then n = n\n"
                "Proof\n"
                "  It suffices to show that n = n using h\n"
                "  (closed under addition) First suppose n = n\n"
                "  Then n = n, as desired\n"
                "    := rfl\n\n"
                "end RefusedGapTest\n"
            )
            raw = gap_src.encode("utf-8")
            with tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp) / "RefusedGapTest.lean"
                p.write_bytes(raw)
                proc = _run_arta("dev", "render-document", "--unchecked", str(p))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                env_obj = _as_obj(json.loads(proc.stdout), "gap refused envelope")
                doc = _as_obj(env_obj.get("document"), "gap refused doc")
                _assert_valid_document_partition(doc, raw)

                refused = [
                    part for part in _iter_result_parts(doc) if part.get("kind") == "refusedSentence"
                ]
                self.assertEqual(len(refused), 2, f"expected 2 refusedSentences, got {refused!r}")
                r0_s, r0_e = _span_pair(refused[0])
                self.assertEqual(raw[r0_s:r0_e].decode("utf-8"), "It suffices to show that n = n using h")
                self.assertEqual(refused[0].get("form"), "Arta.sufficesSentence")
                self.assertEqual(refused[0].get("reason"), "coreGap")
                self.assertTrue(_as_str(refused[0].get("message"), "message"))

                r1_s, r1_e = _span_pair(refused[1])
                self.assertEqual(raw[r1_s:r1_e].decode("utf-8"), "(closed under addition) First suppose n = n")
                self.assertTrue(_as_str(refused[1].get("reason"), "reason"))
                self.assertTrue(_as_str(refused[1].get("message"), "message"))

                steps = [
                    part for part in _iter_result_parts(doc) if part.get("kind") == "proofStep"
                ]
                self.assertEqual(len(steps), 1, f"sibling sentence should still render as proofStep: {steps!r}")

    def test_unique_grouping_and_model_operator(self) -> None:
        """Explicit and unique definitions with `, grouping as <op> does,` emit infix pattern with precedence and model operator formula."""
        starter_text = STARTER_FIRST.read_text(encoding="utf-8")
        combine_src = starter_text.replace(
            "end FirstBook",
            "Definition Combine\n"
            "  Let x, y ∈ Nat\n"
            "  Define x ⊹ y, grouping as + does, = x + y\n\n"
            "Definition PairJoin\n"
            "  Let x, y ∈ Nat\n"
            "  Define x ⊗ y, grouping as + does, to be the unique z ∈ Nat such that z = x + y\n"
            "Proof of existence and uniqueness\n"
            "  Then ∃ z : Nat, z = x + y ∧ ∀ z' : Nat, z' = x + y → z' = z, as desired\n"
            "    := ⟨x + y, rfl, fun _ h ↦ h⟩\n\n"
            "end FirstBook",
        )
        ch5a_lines = CH5A.read_text(encoding="utf-8").splitlines(keepends=True)
        ch5a_slice_src = "".join(ch5a_lines[:92]) + "\nend Operators\nend Corpus.Axler\n"

        cases: tuple[tuple[str, str, str, str, str, int, str], ...] = (
            ("explicit-combine", combine_src, "Combine", "x ⊹ y", "⊹", 65, "+"),
            ("unique-pair-join", combine_src, "PairJoin", "x ⊗ y", "⊗", 65, "+"),
            ("ch5a-restrict-operator", ch5a_slice_src, "restrictOperator", "T |_ U", "|_", 80, "^"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            combine_path = tmp_dir / "CombineUnique.lean"
            combine_path.write_text(combine_src, encoding="utf-8")
            ch5a_path = tmp_dir / "Ch5ASlice.lean"
            ch5a_path.write_text(ch5a_slice_src, encoding="utf-8")
            docs: dict[str, tuple[bytes, JsonObj]] = {}
            for key, path in (("combine", combine_path), ("ch5a", ch5a_path)):
                proc = _run_arta("dev", "render-document", str(path))
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                env_obj = _as_obj(json.loads(proc.stdout), f"{key} envelope")
                self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
                raw = path.read_bytes()
                doc = _as_obj(env_obj.get("document"), f"{key} doc")
                _assert_valid_document_partition(doc, raw)
                docs[key] = (raw, doc)

            for label, _, short_name, pattern_text, op_sym, expected_prec, model_sym in cases:
                with self.subTest(case=label):
                    raw, doc = docs["ch5a"] if label == "ch5a-restrict-operator" else docs["combine"]
                    results = [
                        _as_obj(e, "elem")
                        for e in _as_list(doc.get("elements"), "elements")
                        if _as_obj(e, "elem").get("kind") == "result"
                        and _as_obj(_as_obj(e, "elem").get("metadata"), "metadata").get("shortName")
                        == short_name
                    ]
                    self.assertEqual(len(results), 1, f"{label}: missing result {short_name}")
                    def_bodies = [
                        part
                        for part in _iter_result_parts(results[0])
                        if part.get("kind") == "statementClause"
                        and part.get("clauseKind") == "definitionBody"
                    ]
                    self.assertEqual(len(def_bodies), 1)
                    body_start, body_end = _span_pair(def_bodies[0])
                    pat_start = raw.index(pattern_text.encode("utf-8"), body_start, body_end)
                    pat_end = pat_start + len(pattern_text.encode("utf-8"))
                    grp_text = f", grouping as {model_sym} does,"
                    grp_start = raw.index(grp_text.encode("utf-8"), pat_end, body_end)
                    grp_end = grp_start + len(grp_text.encode("utf-8"))
                    model_start = raw.index(model_sym.encode("utf-8"), grp_start, grp_end)
                    model_end = model_start + len(model_sym.encode("utf-8"))

                    inlines = _iter_inlines(def_bodies[0])
                    pat_matches = [
                        inl
                        for inl in inlines
                        if inl.get("kind") == "formula" and _span_pair(inl) == (pat_start, pat_end)
                    ]
                    self.assertEqual(len(pat_matches), 1, f"{label}: expected single pattern formula at [{pat_start},{pat_end}), got {inlines!r}")
                    self.assertEqual(pat_matches[0].get("role"), "pattern")
                    tree = _as_obj(pat_matches[0].get("tree"), f"{label} pattern tree")
                    self.assertEqual(tree.get("nodeKind"), "infix")
                    self.assertEqual(tree.get("op"), op_sym)
                    self.assertEqual(tree.get("prec"), expected_prec)

                    model_matches = [
                        inl
                        for inl in inlines
                        if inl.get("kind") == "formula" and _span_pair(inl) == (model_start, model_end)
                    ]
                    self.assertEqual(
                        len(model_matches),
                        1,
                        f"{label}: expected grouping model operator {model_sym!r} as formula, got {inlines!r}",
                    )
                    model_tree = _as_obj(model_matches[0].get("tree"), f"{label} model tree")
                    self.assertEqual(model_tree.get("kind"), "symbol")

    def test_elaborated_carrier_and_constant_parent_hole(self) -> None:
        """Carriers come from what `elabStructure` recorded (surviving `open ... in` scope exit and constant parent holes like `0`)."""
        src = (
            "import ArtaReader\n\n"
            "namespace CarrierScopeTest\n\n"
            "arta_book\n\n"
            "namespace Helper\n\n"
            "Definition Box (box)\n"
            "  Let k ∈ Nat\n"
            "  A box of k is a set V\n\n"
            "end Helper\n\n"
            "open Helper in\n"
            "Definition TaggedBox (tagged box)\n"
            "  Let k ∈ Nat\n"
            "  A tagged box of k is a box V of k together with\n"
            "    a mark, written ⟪u, v⟫ ∈ V, for u, v ∈ V\n\n"
            "open Helper in\n"
            "Definition ZeroBox (zero box)\n"
            "  A zero box is a box V of 0\n\n"
            "end CarrierScopeTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "CarrierScopeTest.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "carrierScope envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "carrierScope doc")
            _assert_valid_document_partition(doc, raw)

            by_name: dict[str, JsonObj] = {}
            for el in _as_list(doc.get("elements"), "elements"):
                eo = _as_obj(el, "elem")
                if eo.get("kind") == "result":
                    meta = _as_obj(eo.get("metadata"), "metadata")
                    by_name[_as_str(meta.get("shortName"), "shortName")] = eo

            def _clause_formulas(name: str, clause_kind: str) -> list[tuple[object, str]]:
                clauses = [
                    part
                    for part in _iter_result_parts(by_name[name])
                    if part.get("kind") == "statementClause" and part.get("clauseKind") == clause_kind
                ]
                self.assertEqual(len(clauses), 1, f"{name}: expected 1 {clause_kind}, got {clauses!r}")
                return [
                    (inl.get("role"), raw[s:e].decode("utf-8"))
                    for inl in _iter_inlines(clauses[0])
                    if inl.get("kind") == "formula"
                    for s, e in [_span_pair(inl)]
                ]

            # Under `open Helper in`: parent carrier `V` and both holes `k` (noun + parent) must survive.
            self.assertEqual(
                _clause_formulas("TaggedBox", "structureHead"),
                [("term", "k"), ("binder", "V"), ("term", "k")],
            )
            # Delimited field pattern `⟪u, v⟫` comes from Pattern/Structures.
            field_fs = _clause_formulas("TaggedBox", "structureField")
            self.assertIn(("pattern", "⟪u, v⟫"), field_fs)
            self.assertIn(("term", "V"), field_fs)
            self.assertIn(("binder", "u, v ∈ V"), field_fs)
            # Constant parent hole `0` (not in inScopeVars) must still be emitted from recorded CarrierSpan.
            self.assertEqual(
                _clause_formulas("ZeroBox", "structureHead"),
                [("binder", "V"), ("term", "0")],
            )

    def test_inductive_left_holes_and_if_clause(self) -> None:
        """Inductive definitions emit index variable holes in `inductiveLeft` and keep `if ..., then ...` prose in `ifClause`."""
        src = (
            "import ArtaReader\n\n"
            "namespace InductiveTest\n\n"
            "arta_book\n\n"
            "Definition Greedy (greedy)\n"
            "  The n ∈ Nat such that n is greedy form the smallest set such that\n"
            "    (base) 0 is greedy;\n"
            "    (step) if m is greedy, then (m + 1) is greedy\n\n"
            "end InductiveTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "InductiveTest.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "inductive envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "inductive doc")
            _assert_valid_document_partition(doc, raw)

            results = [
                _as_obj(e, "elem")
                for e in _as_list(doc.get("elements"), "elements")
                if _as_obj(e, "elem").get("kind") == "result"
            ]
            self.assertEqual(len(results), 1)
            def_bodies = [
                part
                for part in _iter_result_parts(results[0])
                if part.get("kind") == "statementClause" and part.get("clauseKind") == "definitionBody"
            ]
            self.assertEqual(len(def_bodies), 1)
            inlines = _iter_inlines(def_bodies[0])
            formulas = [
                (inl.get("role"), raw[s:e].decode("utf-8"))
                for inl in inlines
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual(
                formulas,
                [
                    ("binder", "n ∈ Nat"),
                    ("term", "n"),
                    ("term", "0"),
                    ("term", "m"),
                    ("term", "(m + 1)"),
                ],
                f"inductiveSentence formulas mismatch: {formulas!r}",
            )
            for _, ftxt in formulas:
                self.assertNotIn("if ", ftxt, f"ifClause prose swallowed into formula: {ftxt!r}")
                self.assertNotIn("then ", ftxt, f"ifClause prose swallowed into formula: {ftxt!r}")

    def test_definition_and_statement_forms(self) -> None:
        """Delimited/application/property/formula/recursion definitions, numberedTheorem, and otherDecl from reader accessors."""
        src = (
            "import ArtaReader\n\n"
            "namespace FormsTest\n\n"
            "arta_book\n\n"
            "Definition DelimitedPair\n"
            "  Let x, y ∈ Nat\n"
            "  Define E(x, y) = x + y\n\n"
            "Definition AppPair\n"
            "  Let x, y ∈ Nat\n"
            "  Define addPair x y = x + y\n\n"
            "Definition CloseTo\n"
            "  Let x, y ∈ Nat\n"
            "  x is close to y iff x = y\n\n"
            "Definition DoubleByAction\n"
            "  Define double : Nat → Nat by double n = n + n\n\n"
            "Definition StepRec\n"
            "  Define stepUp by\n"
            "    stepUp 0 = 0,\n"
            "    stepUp (n + 1) = stepUp n + 1\n\n"
            "Theorem 1.1 legacy_refl (n : Nat) : n = n\n"
            "Proof\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "end FormsTest\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "FormsTest.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "forms envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "forms doc")
            _assert_valid_document_partition(doc, raw)

            by_name: dict[str, JsonObj] = {}
            for el in _as_list(doc.get("elements"), "elements"):
                eo = _as_obj(el, "elem")
                if eo.get("kind") == "result":
                    meta = _as_obj(eo.get("metadata"), "metadata")
                    by_name[_as_str(meta.get("shortName"), "shortName")] = eo

            def _def_formulas(name: str) -> list[tuple[object, str]]:
                bodies = [
                    part
                    for part in _iter_result_parts(by_name[name])
                    if part.get("kind") == "statementClause" and part.get("clauseKind") == "definitionBody"
                ]
                self.assertEqual(len(bodies), 1, f"{name}: expected 1 definitionBody")
                return [
                    (inl.get("role"), raw[s:e].decode("utf-8"))
                    for inl in _iter_inlines(bodies[0])
                    if inl.get("kind") == "formula"
                    for s, e in [_span_pair(inl)]
                ]

            self.assertEqual(_def_formulas("DelimitedPair"), [("pattern", "E(x, y)"), ("term", "x + y")])
            self.assertEqual(_def_formulas("AppPair"), [("pattern", "addPair x y"), ("term", "x + y")])
            self.assertEqual(_def_formulas("CloseTo"), [("term", "x"), ("term", "y"), ("term", "x = y")])
            self.assertEqual(
                _def_formulas("DoubleByAction"),
                [("binder", "double"), ("type", "Nat → Nat"), ("term", "double n = n + n")],
            )
            self.assertEqual(
                _def_formulas("StepRec"),
                [("binder", "stepUp"), ("term", "stepUp 0 = 0"), ("term", "stepUp (n + 1) = stepUp n + 1")],
            )
            legacy_meta = _as_obj(by_name["legacy_refl"].get("metadata"), "legacy_refl meta")
            self.assertEqual(legacy_meta.get("ref"), "1.1")
            self.assertEqual(legacy_meta.get("fullName"), "FormsTest.legacy_refl")

    def test_joined_formulas_statements_and_proofs(self) -> None:
        """Joined formulas in statements and proofs allow only whitespace between reader pieces and preserve exact piece spans."""
        src = (
            "import ArtaReader\n\n"
            "namespace JoinedFormulas\n\n"
            "arta_book\n\n"
            "Theorem stmt_join_clean\n"
            "  Let a, b ∈ Nat and f, g : Nat → Nat\n"
            "  Then f a + g b = f a + g b\n"
            "Proof\n"
            "  Then f a + g b = f a + g b, as desired\n"
            "    := rfl\n\n"
            "Theorem stmt_join_comment_blocks\n"
            "  Let a, /- mid -/ b ∈ Nat and x /- ty -/ : Nat\n"
            "  Then a + b + x = a + b + x\n"
            "Proof\n"
            "  Then a + b + x = a + b + x, as desired\n"
            "    := rfl\n\n"
            "Theorem proof_join_and_comments\n"
            "  ∀ u v : Nat, ∀ p q : Nat, ∀ k : Nat, u + v + p + q + k = u + v + p + q + k\n"
            "Proof\n"
            "  Let u, v ∈ Nat\n"
            "  Let p, /- c1 -/ q ∈ Nat\n"
            "  Let k : Nat\n"
            "  Define w to be the unique y ∈ Nat such that y = k\n"
            "    := ⟨k, rfl, fun _ h ↦ h⟩\n"
            "  Define z to be the unique y : Nat such that y = k\n"
            "    := ⟨k, rfl, fun _ h ↦ h⟩\n"
            "  Then u + v + p + q + k = u + v + p + q + k, as desired\n"
            "    := rfl\n\n"
            "end JoinedFormulas\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "JoinedFormulas.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "JoinedFormulas envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "JoinedFormulas doc")
            _assert_valid_document_partition(doc, raw)

            by_name: dict[str, JsonObj] = {}
            for el in _as_list(doc.get("elements"), "elements"):
                eo = _as_obj(el, "elem")
                if eo.get("kind") == "result":
                    meta = _as_obj(eo.get("metadata"), "metadata")
                    by_name[_as_str(meta.get("shortName"), "shortName")] = eo

            def _node_texts(tree: JsonObj) -> set[str]:
                return {
                    raw[s:e].decode("utf-8")
                    for n in _iter_formula_nodes(tree)
                    if n.get("kind") not in ("whitespace", "comment")
                    for s, e in [_span_pair(n)]
                }

            # 1. Statement clean join keeps exact piece nodes (`a`, `,`, `b`, `∈`, `Nat`; `f`, `,`, `g`, `:`, `Nat → Nat`)
            clean_preambles = [
                part
                for part in _iter_result_parts(by_name["stmt_join_clean"])
                if part.get("kind") == "statementClause" and part.get("clauseKind") == "preamble"
            ]
            self.assertEqual(len(clean_preambles), 1)
            clean_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"), _as_obj(inl.get("tree"), "tree"))
                for inl in _iter_inlines(clean_preambles[0])
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual(
                [(r, t) for r, t, _ in clean_forms],
                [("binder", "a, b ∈ Nat"), ("binder", "f, g : Nat → Nat")],
            )
            self.assertTrue({"a", ",", "b", "∈", "Nat"}.issubset(_node_texts(clean_forms[0][2])))
            self.assertTrue({"f", ",", "g", ":", "Nat → Nat"}.issubset(_node_texts(clean_forms[1][2])))

            # 2. Statement comment between pieces prevents joining (condition 1: only whitespace between pieces)
            blk_preambles = [
                part
                for part in _iter_result_parts(by_name["stmt_join_comment_blocks"])
                if part.get("kind") == "statementClause" and part.get("clauseKind") == "preamble"
            ]
            self.assertEqual(len(blk_preambles), 1)
            blk_inls = _iter_inlines(blk_preambles[0])
            blk_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"))
                for inl in blk_inls
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            for _, txt in blk_forms:
                self.assertNotIn("mid", txt, f"comment leaked into joined statement formula: {blk_forms!r}")
                self.assertNotIn("ty", txt, f"comment leaked into joined statement formula: {blk_forms!r}")
            self.assertEqual(
                blk_forms,
                [("binder", "a"), ("binder", "b"), ("term", "Nat"), ("binder", "x"), ("type", "Nat")],
            )
            blk_comments = [
                raw[s:e].decode("utf-8")
                for inl in blk_inls
                if inl.get("kind") == "comment"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual(blk_comments, ["/- mid -/", "/- ty -/"])

            # 3. Proof sentences: clean joins (`u, v ∈ Nat`, `k : Nat`, `y ∈ Nat`, `y : Nat`), comment blocks join (`p`, `q ∈ Nat`)
            proof_steps = [
                part
                for part in _iter_result_parts(by_name["proof_join_and_comments"])
                if part.get("kind") == "proofStep"
            ]
            step_by_prefix: dict[str, JsonObj] = {}
            for st in proof_steps:
                s, e = _span_pair(st)
                line_txt = raw[s:e].decode("utf-8").splitlines()[0].strip()
                step_by_prefix[line_txt] = st

            uv_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"), _as_obj(inl.get("tree"), "tree"))
                for inl in _iter_inlines(step_by_prefix["Let u, v ∈ Nat"])
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual([(r, t) for r, t, _ in uv_forms], [("binder", "u, v ∈ Nat")])
            self.assertTrue({"u", ",", "v", "∈", "Nat"}.issubset(_node_texts(uv_forms[0][2])))

            pq_inls = _iter_inlines(step_by_prefix["Let p, /- c1 -/ q ∈ Nat"])
            pq_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"))
                for inl in pq_inls
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual(pq_forms, [("binder", "p"), ("binder", "q ∈ Nat")])
            self.assertTrue(any(inl.get("kind") == "comment" for inl in pq_inls))

            k_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"), _as_obj(inl.get("tree"), "tree"))
                for inl in _iter_inlines(step_by_prefix["Let k : Nat"])
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual([(r, t) for r, t, _ in k_forms], [("binder", "k : Nat")])
            self.assertEqual(k_forms[0][2].get("nodeKind"), "ascribe")
            self.assertEqual(k_forms[0][2].get("op"), ":")
            self.assertTrue({"k", ":", "Nat"}.issubset(_node_texts(k_forms[0][2])))

            w_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"))
                for inl in _iter_inlines(step_by_prefix["Define w to be the unique y ∈ Nat such that y = k"])
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual(w_forms, [("binder", "w"), ("binder", "y ∈ Nat"), ("term", "y = k")])

            z_forms = [
                (inl.get("role"), raw[s:e].decode("utf-8"), _as_obj(inl.get("tree"), "tree"))
                for inl in _iter_inlines(step_by_prefix["Define z to be the unique y : Nat such that y = k"])
                if inl.get("kind") == "formula"
                for s, e in [_span_pair(inl)]
            ]
            self.assertEqual([(r, t) for r, t, _ in z_forms], [("binder", "z"), ("binder", "y : Nat"), ("term", "y = k")])
            self.assertEqual(z_forms[1][2].get("nodeKind"), "ascribe")
            self.assertEqual(z_forms[1][2].get("op"), ":")

    def test_numbered_and_unchecked_resolved_adaptor(self) -> None:
        """Adaptor resolved by book number or under `open ... in` captures exact name & module in both checked and --unchecked modes."""
        starter_text = STARTER_FIRST.read_text(encoding="utf-8")
        wrapped = starter_text.replace(
            "Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n\n    := rfl\n",
            "namespace Helper\n\n"
            "Theorem 5.1 reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n\n    := rfl\n\n"
            "end Helper\n",
        )
        recalled_block = (
            "Theorem recalled (cited: BookX, Theorem 4.8)\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n\n"
        )
        by_num_src = wrapped.replace(
            "end FirstBook",
            recalled_block + "open Helper in\nTheorem 4.8 of BookX is proved by Theorem 5.1\n\nend FirstBook",
        )
        by_open_ident_src = wrapped.replace(
            "end FirstBook",
            recalled_block + "open Helper in\nTheorem 4.8 of BookX is proved by reflexive\n\nend FirstBook",
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for label, src, flags in (
                ("checked-numbered", by_num_src, ()),
                ("unchecked-open-ident", by_open_ident_src, ("--unchecked",)),
            ):
                with self.subTest(case=label):
                    p = tmp_dir / f"{label.replace('-', '_')}.lean"
                    raw = src.encode("utf-8")
                    p.write_bytes(raw)
                    proc = _run_arta("dev", "render-document", *flags, str(p))
                    self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                    env_obj = _as_obj(json.loads(proc.stdout), f"{label} envelope")
                    doc = _as_obj(env_obj.get("document"), f"{label} document")
                    _assert_valid_document_partition(doc, raw)
                    discharges = [
                        _as_obj(e, "elem")
                        for e in _as_list(doc.get("elements"), "elements")
                        if _as_obj(e, "elem").get("kind") == "discharge"
                    ]
                    self.assertEqual(len(discharges), 1, f"{label}: expected 1 discharge, got {discharges!r}")
                    self.assertEqual(discharges[0].get("provedByFullName"), "FirstBook.Helper.reflexive")
                    self.assertEqual(discharges[0].get("provedByModule"), doc.get("module"))
                    self.assertEqual(discharges[0].get("premise"), {"source": "BookX", "item": "Theorem 4.8"})

    def test_comment_consumers_nested_and_crlf(self) -> None:
        """Lean comment consumers handle line comments (top-level, inside proof, CRLF, EOF) and nested block comments."""
        raw = (
            b"import ArtaReader\r\n\r\n"
            b"namespace CrCommentTest\r\n\r\n"
            b"arta_book\r\n\r\n"
            b"-- top def bogusTop : Nat := 1\r\n"
            b"/- outer /- inner -- not line -/ rest -/\r\n"
            b"Theorem ok\r\n"
            b"  Let n \xe2\x88\x88 Nat\r\n"
            b"  Then n = n\r\n"
            b"Proof\r\n"
            b"  -- proof Then 0 = 1\r\n"
            b"  Then n = n, as desired\r\n"
            b"    := rfl\r\n\r\n"
            b"end CrCommentTest\r\n"
            b"-- tail def bogusTail : Nat := 2"
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "CrCommentTest.lean"
            p.write_bytes(raw)
            proc = _run_arta("dev", "render-document", str(p))
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            env_obj = _as_obj(json.loads(proc.stdout), "CrCommentTest envelope")
            self.assertEqual(_as_obj(env_obj.get("check"), "check").get("status"), "accepted")
            doc = _as_obj(env_obj.get("document"), "CrCommentTest doc")
            _assert_valid_document_partition(doc, raw)

            elems = [_as_obj(e, "elem") for e in _as_list(doc.get("elements"), "elements")]
            self.assertEqual(
                [e for e in elems if e.get("kind") == "commandCode"],
                [],
                f"comments leaked into commandCode: {elems!r}",
            )
            top_comments = [
                (e.get("commentKind"), _as_str(e.get("text"), "text"))
                for e in elems
                if e.get("kind") == "comment"
            ]
            self.assertIn(("line", "-- top def bogusTop : Nat := 1"), top_comments)
            self.assertIn(("block", "/- outer /- inner -- not line -/ rest -/"), top_comments)
            self.assertIn(("line", "-- tail def bogusTail : Nat := 2"), top_comments)

            proof_comments = [
                raw[s:e].decode("utf-8")
                for part in _iter_result_parts(doc)
                if part.get("kind") == "comment"
                for s, e in [_span_pair(part)]
            ]
            self.assertIn("-- proof Then 0 = 1", proof_comments)
            raw_proofs = [part for part in _iter_result_parts(doc) if part.get("kind") == "rawProof"]
            self.assertEqual(raw_proofs, [], f"proof comment leaked into rawProof: {raw_proofs!r}")

    def test_import_only_shortcut_without_workspace(self) -> None:
        """Shared error precedence preserves the pure import-only aggregator shortcut without loading Lake options."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            empty_cwd = tmp_dir / "no_lake_ws"
            empty_cwd.mkdir()
            agg_file = tmp_dir / "OnlyImports.lean"
            agg_file.write_text("import Corpus.Axler.Ch3E\nimport Corpus.Axler.Ch4\n", encoding="utf-8")

            rnd = _run_arta(
                "dev",
                "render-document",
                str(agg_file),
                cwd=empty_cwd,
                exe=TOOL_BIN,
            )
            self.assertEqual(rnd.returncode, 0, rnd.stderr + rnd.stdout)
            env_obj = _as_obj(json.loads(rnd.stdout), "aggregator envelope")
            self.assertEqual(env_obj.get("kind"), "aggregator")
            self.assertEqual(
                _as_list(env_obj.get("imports"), "imports"),
                ["Corpus.Axler.Ch3E", "Corpus.Axler.Ch4"],
            )
            self.assertIsNone(env_obj.get("document"))

            cls = _run_arta(
                "dev",
                "render-document",
                "--classify-only",
                str(agg_file),
                cwd=empty_cwd,
                exe=TOOL_BIN,
            )
            self.assertEqual(cls.returncode, 0, cls.stderr + cls.stdout)
            cls_obj = _as_obj(json.loads(cls.stdout), "classify aggregator envelope")
            self.assertEqual(cls_obj.get("kind"), "classified")
            self.assertIs(cls_obj.get("isAggregator"), True)
            self.assertEqual(_as_list(cls_obj.get("transcribed"), "transcribed"), [])

    def test_transcribed_library_reconciled_with_checked_record(self) -> None:
        """`--classify-only` never discards import/header/#exit/arta_book errors to fabricate `transcribed: []`, and matches checked `transcribedLibrariesOf`."""
        error_cases: tuple[tuple[str, str], ...] = (
            (
                "missing-import-before-transcribing",
                "import NonExistentModuleForRenderD1cTest\n\n"
                "namespace BadImportBook\n"
                "arta_book transcribing Corpus.Axler\n"
                "end BadImportBook\n",
            ),
            (
                "premature-exit-before-transcribing",
                "import Corpus.Axler.Ch3E\n\n"
                "#exit\n"
                "namespace PrematureExitBook\n"
                "arta_book transcribing Corpus.Axler\n"
                "end PrematureExitBook\n",
            ),
            (
                "arta-book-outside-namespace",
                "import Corpus.Axler.Ch3E\n\n"
                "arta_book transcribing Corpus.Axler\n",
            ),
            (
                "arta-book-transcribing-mathlib",
                "import Corpus.Axler.Ch3E\n\n"
                "namespace BadMathlibBook\n"
                "arta_book transcribing Mathlib\n"
                "end BadMathlibBook\n",
            ),
            (
                "malformed-header",
                "import\n"
                "namespace BadHeaderBook\n"
                "arta_book transcribing Corpus.Axler\n"
                "end BadHeaderBook\n",
            ),
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for label, src in error_cases:
                with self.subTest(case=label):
                    p = tmp_dir / f"{label.replace('-', '_')}.lean"
                    p.write_text(src, encoding="utf-8")
                    cls = _run_arta("dev", "render-document", "--classify-only", str(p))
                    self.assertNotEqual(
                        cls.returncode,
                        0,
                        f"{label}: --classify-only must not discard errors and exit 0: stdout={cls.stdout!r} stderr={cls.stderr!r}",
                    )
                    cls_obj = _as_obj(json.loads(cls.stdout), f"{label} classified error")
                    self.assertEqual(cls_obj.get("kind"), "classified")
                    self.assertTrue(
                        _as_str(cls_obj.get("error"), f"{label} error").strip(),
                        f"{label}: expected non-empty error field in {cls_obj!r}",
                    )

            # Reconciled parity on valid substantive files (including skipped-decl followups like Group.lean and Ch4.lean)
            reconciled_cases: tuple[tuple[str, Path, list[str]], ...] = (
                ("group-almanac", GROUP_LEAN, []),
                ("ch4-with-adaptor", CH4, []),
            )
            for label, book_path, expected_transcribed in reconciled_cases:
                with self.subTest(case=label):
                    cls = _run_arta("dev", "render-document", "--classify-only", str(book_path))
                    self.assertEqual(cls.returncode, 0, cls.stderr + cls.stdout)
                    cls_obj = _as_obj(json.loads(cls.stdout), f"{label} classified")
                    self.assertEqual(cls_obj.get("kind"), "classified")
                    self.assertIs(cls_obj.get("isAggregator"), False)
                    self.assertIsNone(cls_obj.get("error"))
                    self.assertEqual(_as_list(cls_obj.get("transcribed"), "transcribed"), expected_transcribed)

    def test_exact_kinds_and_conflicting_choice_raw_source(self) -> None:
        """Exact syntax kinds (`Set.term_''_`, `Corpus.Axler.«term_|___»`, no suffix match on non-Matroid `↾`) and `rawSource` emission when a `choiceKind` has branches giving different formatter-sensitive kinds or `--table` precedences.

        The text is a draft: no text that `check` accepts can write `infixl`."""
        source = (
            "import Corpus.Axler.Ch5A\n\n"
            "namespace SensitiveKinds\n\n"
            "section ExactKinds\n"
            "local infixl:65 \" ↾ \" => fun (a b : Nat) => a + b\n\n"
            "Theorem exact_kinds_and_non_matroid_bar\n"
            "  Let f : Nat → Nat\n"
            "  Let S : Set Nat\n"
            "  Let p : Nat × Nat\n"
            "  Let a, b ∈ Nat\n"
            "  Let z ∈ ℂ\n"
            "  Suppose z ≠ 0\n"
            "  Then (f '' S) = (f '' S) ∧ (a ^ b) = (a ^ b) ∧ (a ↾ b) = (a ↾ b) ∧ p.1 = p.1 ∧ z⁻¹ = z⁻¹\n"
            "Proof\n"
            "  Then (f '' S) = (f '' S) ∧ (a ^ b) = (a ^ b) ∧ (a ↾ b) = (a ↾ b) ∧ p.1 = p.1 ∧ z⁻¹ = z⁻¹, as desired\n"
            "    := ⟨rfl, rfl, rfl, rfl, rfl⟩\n"
            "end ExactKinds\n\n"
            "section ConflictingPow\n"
            "local infixl:65 \" ^ \" => fun (a b : String) => a ++ b\n\n"
            "/-- Note `a ^ b`. -/\n"
            "Theorem pow_choice_conflict\n"
            "  Let a, b ∈ Nat\n"
            "  Then a ^ b = a ^ b\n"
            "Proof\n"
            "  Then a ^ b = a ^ b, as desired\n"
            "    := rfl\n"
            "end ConflictingPow\n\n"
            "section ConflictingPrec\n"
            "local infixl:65 \" ⊹ \" => fun (a b : Nat) => a + b\n"
            "local infixl:80 \" ⊹ \" => fun (a b : String) => a ++ b\n\n"
            "Theorem prec_choice_conflict\n"
            "  Let a, b ∈ Nat\n"
            "  Then a ⊹ b = a ⊹ b\n"
            "Proof\n"
            "  Then a ⊹ b = a ⊹ b, as desired\n"
            "    := rfl\n"
            "end ConflictingPrec\n\n"
            "end SensitiveKinds\n"
        )
        raw = source.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "SensitiveKinds.lean"
            path.write_bytes(raw)
            proc = _run_arta("dev", "render-document", "--unchecked", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        self.assertEqual(envelope.get("kind"), "unchecked")
        doc = _as_obj(envelope.get("document"), "document")
        _assert_valid_document_partition(doc, raw)

        results_by_name: dict[str, JsonObj] = {}
        for el in _as_list(doc.get("elements"), "elements"):
            eo = _as_obj(el, "elem")
            if eo.get("kind") == "result":
                meta = _as_obj(eo.get("metadata"), "meta")
                results_by_name[_as_str(meta.get("shortName"), "shortName")] = eo

        # 1. Exact syntax kinds in `exact_kinds_and_non_matroid_bar`:
        #    - `f '' S` (`Set.term_''_`) => nodeKind == "image"
        #    - `a ^ b` (`«term_^_»`) => nodeKind == "pow", prec == 80
        #    - `a ↾ b` (local `SensitiveKinds.«term_↾_»`, NOT `Matroid.«term_↾_»`) => nodeKind == "infix", NOT "restriction"
        #    - `p.1` (`Lean.Parser.Term.proj`) => kind == "proj", numeric == True
        #    - `z⁻¹` (`«term_⁻¹»`) => nodeKind == "postfixScript"
        ex_inlines = _iter_inlines(results_by_name["exact_kinds_and_non_matroid_bar"])
        ex_formulas = [inl for inl in ex_inlines if inl.get("kind") == "formula"]
        all_nodes = [
            (raw[_span_pair(n)[0] : _span_pair(n)[1]].decode("utf-8"), n)
            for inl in ex_formulas
            for n in _iter_formula_nodes(_as_obj(inl.get("tree"), "tree"))
        ]
        img_nodes = [n for txt, n in all_nodes if txt == "f '' S" and n.get("kind") == "node"]
        self.assertTrue(img_nodes, "expected FormulaNode for `f '' S`")
        with self.subTest(case="exact-Set.term_''_-image"):
            for n in img_nodes:
                self.assertEqual(n.get("nodeKind"), "image", f"Set.term_''_ must classify as 'image', got {n!r}")

        pow_nodes = [n for txt, n in all_nodes if txt == "a ^ b" and n.get("kind") == "node"]
        self.assertTrue(pow_nodes, "expected FormulaNode for `a ^ b`")
        with self.subTest(case="exact-term_^_-pow"):
            for n in pow_nodes:
                self.assertEqual(n.get("nodeKind"), "pow")
                self.assertEqual(n.get("prec"), 80)

        bar_nodes = [n for txt, n in all_nodes if txt == "a ↾ b" and n.get("kind") == "node"]
        self.assertTrue(bar_nodes, "expected FormulaNode for local `a ↾ b`")
        with self.subTest(case="non-matroid-bar-not-restriction"):
            for n in bar_nodes:
                self.assertEqual(n.get("nodeKind"), "infix", f"non-Matroid `↾` must NOT classify as 'restriction', got {n!r}")
                self.assertEqual(n.get("prec"), 65)

        proj_nodes = [n for txt, n in all_nodes if txt == ".1" and n.get("kind") == "proj"]
        self.assertTrue(proj_nodes, "expected FormulaNode.proj for `.1`")
        with self.subTest(case="exact-Term.proj-numeric"):
            for n in proj_nodes:
                self.assertIs(n.get("numeric"), True)

        inv_nodes = [n for txt, n in all_nodes if txt == "z⁻¹" and n.get("kind") == "node"]
        self.assertTrue(inv_nodes, "expected FormulaNode for `z⁻¹`")
        with self.subTest(case="exact-term_⁻¹-postfixScript"):
            for n in inv_nodes:
                self.assertEqual(n.get("nodeKind"), "postfixScript")

        # 2. `pow_choice_conflict`: `«term_^_»` (.pow, 80) vs local `^` (.infix, 65) => emitted as `rawSource`
        #    in both proof/statement formulas and the doc-comment backtick `a ^ b`.
        pow_inlines = _iter_inlines(results_by_name["pow_choice_conflict"])
        pow_conflict_formulas = [
            (raw[_span_pair(inl)[0] : _span_pair(inl)[1]].decode("utf-8"), inl)
            for inl in pow_inlines
            if inl.get("kind") == "formula" and "^" in raw[_span_pair(inl)[0] : _span_pair(inl)[1]].decode("utf-8")
        ]
        self.assertEqual(
            len(pow_conflict_formulas),
            3,
            f"expected 3 conflicting `^` formulas (docComment, statement, proof), got {pow_conflict_formulas!r}",
        )
        with self.subTest(case="conflicting-pow-choice-rawSource"):
            for txt, inl in pow_conflict_formulas:
                tree = _as_obj(inl.get("tree"), "tree")
                self.assertEqual(
                    tree.get("kind"),
                    "rawSource",
                    f"conflicting choice formula {txt!r} must be emitted as unclassified rawSource, got {tree!r}",
                )

        # 3. `prec_choice_conflict`: two local `⊹` notations with prec 65 vs 80 => emitted as `rawSource`.
        prec_inlines = _iter_inlines(results_by_name["prec_choice_conflict"])
        prec_conflict_formulas = [
            (raw[_span_pair(inl)[0] : _span_pair(inl)[1]].decode("utf-8"), inl)
            for inl in prec_inlines
            if inl.get("kind") == "formula" and "⊹" in raw[_span_pair(inl)[0] : _span_pair(inl)[1]].decode("utf-8")
        ]
        self.assertEqual(
            len(prec_conflict_formulas),
            2,
            f"expected 2 conflicting `⊹` formulas (statement, proof), got {prec_conflict_formulas!r}",
        )
        with self.subTest(case="conflicting-prec-choice-rawSource"):
            for txt, inl in prec_conflict_formulas:
                tree = _as_obj(inl.get("tree"), "tree")
                self.assertEqual(
                    tree.get("kind"),
                    "rawSource",
                    f"conflicting prec formula {txt!r} must be emitted as unclassified rawSource, got {tree!r}",
                )

        # 4. Exact syntax kind `Corpus.Axler.«term_|___»` (`T|_U` in shipped Ch5A.lean) => nodeKind == "restriction".
        ch5a = CHECKER_DIR / "Corpus" / "Axler" / "Ch5A.lean"
        ch5a_raw, ch5a_doc = _render_checked_once(ch5a)
        ch5a_inlines = _iter_inlines(ch5a_doc)
        restrict_nodes = [
            n
            for inl in ch5a_inlines
            if inl.get("kind") == "formula" and inl.get("role") != "pattern"
            for n in _iter_formula_nodes(_as_obj(inl.get("tree"), "tree"))
            if n.get("kind") == "node"
            and ch5a_raw[_span_pair(n)[0] : _span_pair(n)[1]].decode("utf-8", errors="replace") == "T|_U"
        ]
        self.assertTrue(restrict_nodes, "expected `T|_U` FormulaNodes in Corpus/Axler/Ch5A.lean")
        with self.subTest(case="exact-Corpus.Axler.term_|___-restriction"):
            for n in restrict_nodes:
                self.assertEqual(
                    n.get("nodeKind"),
                    "restriction",
                    f"Corpus.Axler.«term_|___» must classify as 'restriction', got {n!r}",
                )
                self.assertEqual(n.get("prec"), 80)



COUNT_CHOICES_LEAN: Final = CHECKER_DIR / "scripts" / "count_formula_choices.lean"
RENDER_DOCUMENT_LEAN: Final = CHECKER_DIR / "ArtaCli" / "RenderDocument.lean"


def _starter_with(theorem_replacement: str | None = None, before_end: str = "") -> str:
    """`starters/First.lean` with its theorem replaced and `before_end` inserted before `end FirstBook`."""
    text = STARTER_FIRST.read_text(encoding="utf-8")
    if theorem_replacement is not None:
        start = text.index("Theorem reflexive")
        stop = text.index("end FirstBook")
        text = text[:start] + theorem_replacement + text[stop:]
    return text.replace("end FirstBook", before_end + "end FirstBook")


def _render_source(
    tc: unittest.TestCase, tmp_dir: Path, name: str, src: str, *flags: str, status: str | None = "accepted"
) -> tuple[bytes, JsonObj]:
    path = tmp_dir / f"{name}.lean"
    raw = src.encode("utf-8")
    path.write_bytes(raw)
    proc = _run_arta("dev", "render-document", *flags, str(path))
    tc.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
    envelope = _as_obj(json.loads(proc.stdout), f"{name} envelope")
    if status is not None:
        tc.assertEqual(_as_obj(envelope.get("check"), "check").get("status"), status, proc.stdout[:2000])
    doc = _as_obj(envelope.get("document"), f"{name} document")
    _assert_valid_document_partition(doc, raw)
    return raw, doc


def _results_named(doc: JsonObj, short_name: str) -> list[JsonObj]:
    return [
        eo
        for e in _as_list(doc.get("elements"), "elements")
        for eo in [_as_obj(e, "element")]
        if eo.get("kind") == "result"
        and _as_obj(eo.get("metadata"), "metadata").get("shortName") == short_name
    ]


def _formula_texts(raw: bytes, node: object) -> list[str]:
    return [
        raw[s:e].decode("utf-8")
        for inl in _iter_inlines(node)
        if inl.get("kind") == "formula"
        for s, e in [_span_pair(inl)]
    ]


class TestRenderDocumentReadsOnce(unittest.TestCase):
    """The writer shows what the checker read, or the source as written, and never reads a fact a second way."""

    def test_structure_head_marks_only_final_noun_holes(self) -> None:
        """An unrelated standing name spelled like a word of the noun stays prose in the head."""
        def book(standing: str) -> str:
            return _starter_with(
                f"Throughout, let {standing} ∈ Nat\n\n"
                "Definition BlueBox (blue box)\n"
                "  A blue box is a set V\n\n"
                "Theorem reflBox\n"
                "  Let V be a blue box\n"
                "  Then V = V\n"
                "Proof\n"
                "  Then V = V, as desired\n"
                "    := rfl\n\n"
            )

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for standing in ("blue", "red"):
                with self.subTest(standing=standing):
                    raw, doc = _render_source(self, tmp_dir, f"Box{standing}", book(standing))
                    results = _results_named(doc, "BlueBox")
                    self.assertEqual(len(results), 1)
                    clauses = [
                        part
                        for part in _iter_result_parts(results[0])
                        if part.get("kind") == "statementClause"
                    ]
                    texts = [t for clause in clauses for t in _formula_texts(raw, clause)]
                    self.assertEqual(texts, ["V"], f"standing name {standing!r}: head formulas {texts!r}")

    def test_unrecorded_pattern_shows_source_and_recorded_keeps_precedence(self) -> None:
        """With no recorded pattern the writer shows source, inventing no pattern; a recorded
        pattern keeps the checker's precedence."""
        invalid = _starter_with(
            before_end="Definition Invalid\n  Let x, y ∈ Nat\n  Define x plus y, grouping as + does, = x + y\n\n"
        )
        valid = _starter_with(
            before_end="Definition Combine\n  Let x, y ∈ Nat\n  Define x ⊹ y, grouping as + does, = x + y\n\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            raw, doc = _render_source(self, tmp_dir, "Invalid", invalid, "--unchecked", status=None)
            results = _results_named(doc, "Invalid")
            self.assertEqual(len(results), 1)
            left = "x plus y".encode("utf-8")
            lo = raw.index(left)
            hi = lo + len(left)
            for inl in _iter_inlines(results[0]):
                if inl.get("kind") != "formula":
                    continue
                s, e = _span_pair(inl)
                self.assertFalse(
                    s < hi and lo < e,
                    f"unrecorded pattern became formula {raw[s:e].decode('utf-8')!r} role {inl.get('role')!r}",
                )

            raw_v, doc_v = _render_source(self, tmp_dir, "Combine", valid)
            results_v = _results_named(doc_v, "Combine")
            self.assertEqual(len(results_v), 1)
            patterns = [
                inl
                for inl in _iter_inlines(results_v[0])
                if inl.get("kind") == "formula" and inl.get("role") == "pattern"
            ]
            self.assertEqual([raw_v[_span_pair(i)[0] : _span_pair(i)[1]].decode("utf-8") for i in patterns], ["x ⊹ y"])
            ops = [
                n
                for n in _iter_formula_nodes(_as_obj(patterns[0].get("tree"), "tree"))
                if n.get("kind") == "symbol"
                and raw_v[_span_pair(n)[0] : _span_pair(n)[1]].decode("utf-8") == "⊹"
            ]
            self.assertEqual(len(ops), 1)
            self.assertEqual(ops[0].get("prec"), 65)

    def test_names_are_the_declared_constants(self) -> None:
        """Result and other-declaration names are the constants the elaborator declared."""
        book = _starter_with(
            before_end=(
                "Theorem recalled (cited: BookX, Theorem 4.8)\n"
                "  Let n ∈ Nat\n"
                "  Then n = n\n\n"
                "Theorem 4.8 of BookX is proved by rootRefl\n\n"
            )
        ).replace("Theorem reflexive", "Theorem _root_.rootRefl")
        draft = (
            "import ArtaReader\n\n"
            "namespace FirstBook\n\n"
            "Theorem 9.1 _root_.rootNumbered : True := trivial\n\n"
            "theorem _root_.otherRoot : True := trivial\n\n"
            "structure Pt where\n"
            "  x : Nat\n\n"
            "instance : Inhabited Pt := ⟨⟨0⟩⟩\n\n"
            "end FirstBook\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            # No book may declare a result outside its own namespace, so this one is read and not checked.
            _, doc = _render_source(self, tmp_dir, "RootBook", book, "--unchecked", status=None)
            elements = [_as_obj(e, "element") for e in _as_list(doc.get("elements"), "elements")]
            results = [e for e in elements if e.get("kind") == "result"]
            root = _as_obj(results[0].get("metadata"), "metadata")
            discharges = [e for e in elements if e.get("kind") == "discharge"]
            self.assertEqual(len(discharges), 1)
            self.assertEqual(discharges[0].get("provedByFullName"), "rootRefl")
            self.assertEqual(root.get("fullName"), "rootRefl", root)
            self.assertIn("rootRefl", _as_list(root.get("selectors"), "selectors"))
            self.assertEqual(root.get("anchor"), "rootRefl")

            _, doc2 = _render_source(self, tmp_dir, "RootDraft", draft, "--not-a-book")
            elements2 = [_as_obj(e, "element") for e in _as_list(doc2.get("elements"), "elements")]
            numbered = [
                _as_obj(e.get("metadata"), "metadata") for e in elements2 if e.get("kind") == "result"
            ]
            self.assertEqual([m.get("fullName") for m in numbered], ["rootNumbered"])
            self.assertIn("rootNumbered", _as_list(numbered[0].get("selectors"), "selectors"))
            others = {e.get("keyword"): e for e in elements2 if e.get("kind") == "otherDecl"}
            self.assertEqual(others["theorem"].get("name"), "otherRoot")
            self.assertEqual(others["theorem"].get("anchor"), "otherRoot")
            self.assertEqual(others["structure"].get("name"), "FirstBook.Pt")
            # An anonymous instance is named by the elaborator, never by the first identifier of its body.
            self.assertEqual(others["instance"].get("name"), "FirstBook.instInhabitedPt")

    def test_numeric_projection_reads_the_field_index_kind(self) -> None:
        """The numeric flag of a projection is the parser's field-index kind, not a test of its digits.

        No source makes the two disagree: Lean's `fieldIdx` is a nonzero-leading digit run and the
        other branch, `rawIdent`, cannot begin with a digit. So this pins the reading in the source
        and checks both flags on a rendered book. (`p.fst` would lex as one dotted identifier, so the
        named field is written `(p).fst`, a real projection whose field is a `rawIdent`.)"""
        text = RENDER_DOCUMENT_LEAN.read_text(encoding="utf-8")
        start = text.index("else if kind == ``Lean.Parser.Term.proj")
        branch = text[start : text.index("| _, _, _, _ => none", start)]
        self.assertIn("fieldIdxKind", branch, "projection numeric flag must come from fieldIdxKind")
        self.assertNotIn("isDigit", branch, "projection numeric flag must not test digits")

        book = _starter_with(
            "Theorem projPow\n"
            "  Let p ∈ Nat × Nat\n"
            "  Then p.1 ^ 2 = (p).fst ^ 2\n"
            "Proof\n"
            "  Then p.1 ^ 2 = (p).fst ^ 2, as desired\n"
            "    := rfl\n\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            raw, doc = _render_source(self, Path(tmp), "ProjPow", book)
            flags = {
                raw[_span_pair(n)[0] : _span_pair(n)[1]].decode("utf-8"): n.get("numeric")
                for inl in _iter_inlines(doc)
                if inl.get("kind") == "formula"
                for n in _iter_formula_nodes(_as_obj(inl.get("tree"), "tree"))
                if n.get("kind") == "proj"
            }
            self.assertEqual(flags, {".1": True, ".fst": False})

    def test_choice_counter_counts_comment_formulas(self) -> None:
        """Choices are counted where formulas are lowered, comment notation included."""
        src = (
            "import ArtaReader\n\n"
            "namespace ChoiceComment\n\n"
            'local infixl:65 " ^ " => fun (a b : String) => a ++ b\n\n'
            "/-- Note `a ^ b`. -/\n"
            "Theorem powSelf\n"
            "  Let a, b ∈ Nat\n"
            "  Then a ^ b = a ^ b\n"
            "Proof\n"
            "  Then a ^ b = a ^ b, as desired\n"
            "    := rfl\n\n"
            "end ChoiceComment\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ChoiceComment.lean"
            path.write_bytes(raw)
            proc = run(
                ["lake", "env", "lean", "--run", str(COUNT_CHOICES_LEAN), str(path)],
                cwd=CHECKER_DIR, text=True, capture_output=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            out = _as_obj(json.loads(proc.stdout), "count")
            c_lo = raw.index(b"/--")
            c_hi = raw.index(b"-/", c_lo) + 2
            in_comment = [
                co
                for c in _as_list(out.get("choices"), "choices")
                for co in [_as_obj(c, "choice")]
                if c_lo <= _as_int(co.get("start")) and _as_int(co.get("stop")) <= c_hi
            ]
            self.assertEqual(len(in_comment), 1, f"comment formula choice not counted: {out}")
            self.assertTrue(in_comment[0].get("inFormula"))
            self.assertTrue(in_comment[0].get("conflicts"))
            self.assertEqual(out.get("inFormulaChoiceCount"), 5, out)
            self.assertEqual(out.get("conflictingInFormulaChoiceCount"), 5, out)
            self.assertEqual(out.get("rawSourceFormulaCount"), 3, out)

    def test_choice_counter_uses_lowering_env_for_scoped_comment(self) -> None:
        """The choice counter walks the comment parse in the environment the writer lowered with,
        not the first reparse whose serialized tree agrees (scoped `+` + local `^` = 2 conflicts)."""
        src = (
            "import ArtaReader\n\n"
            "namespace LocalPlus\n"
            'scoped infixl:64 " + " => fun (a b : String) => a ++ b\n'
            "end LocalPlus\n\n"
            'local infixl:65 " ^ " => fun (a b : String) => a ++ b\n'
            "open scoped LocalPlus in\n"
            "/-- In `(a + b, x ^ y)`. -/\n"
            "def inside : Nat := 1\n"
        )
        raw = src.encode("utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ScopedCommentChoice.lean"
            path.write_bytes(raw)
            proc = run(
                ["lake", "env", "lean", "--run", str(COUNT_CHOICES_LEAN), str(path)],
                cwd=CHECKER_DIR,
                text=True,
                capture_output=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            out = _as_obj(json.loads(proc.stdout), "count")
            self.assertEqual(out.get("commentFormulaCount"), 1, out)
            self.assertEqual(out.get("unmatchedCommentFormulaCount"), 0, out)
            self.assertEqual(out.get("rawSourceFormulaCount"), 1, out)
            self.assertEqual(out.get("inFormulaChoiceCount"), 2, out)
            self.assertEqual(out.get("conflictingInFormulaChoiceCount"), 2, out)

    def test_private_anonymous_instances_keep_names_and_unknown_omits_anchor(self) -> None:
        """Private anonymous instances retain their declared private constants and distinct
        anchors; when no declared name is known, `otherDecl.anchor` is omitted (`null`)."""
        inserted = (
            "structure Pt where\n"
            "  x : Nat\n"
            "structure Lt where\n"
            "  y : Nat\n"
            "private instance : Inhabited Pt := ⟨⟨0⟩⟩\n"
            "private instance : Inhabited Lt := ⟨⟨2⟩⟩\n"
        )
        book = STARTER_FIRST.read_text(encoding="utf-8").replace(
            "arta_book\n", "arta_book\n\n" + inserted, 1
        )
        example_draft = (
            "import ArtaReader\n\n"
            "namespace ExampleAnchor\n"
            "example : True := trivial\n"
            "end ExampleAnchor\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            _, doc = _render_source(self, tmp_dir, "PrivateInstances", book)
            elements = [_as_obj(e, "element") for e in _as_list(doc.get("elements"), "elements")]
            insts = [
                e for e in elements if e.get("kind") == "otherDecl" and e.get("keyword") == "instance"
            ]
            self.assertEqual(len(insts), 2, insts)
            names = [_as_str(e.get("name"), "otherDecl.name") for e in insts]
            anchors = [e.get("anchor") for e in insts]
            self.assertEqual(len(set(names)), 2, f"duplicate instance names: {names!r}")
            self.assertEqual(len(set(anchors)), 2, f"duplicate instance anchors: {anchors!r}")
            self.assertTrue(
                names[0].startswith("_private.") and names[0].endswith(".FirstBook.instInhabitedPt"),
                f"expected private constant for Pt instance, got {names[0]!r}",
            )
            self.assertTrue(
                names[1].startswith("_private.") and names[1].endswith(".FirstBook.instInhabitedLt"),
                f"expected private constant for Lt instance, got {names[1]!r}",
            )
            self.assertEqual(anchors[0], names[0].replace(".", "-"))
            self.assertEqual(anchors[1], names[1].replace(".", "-"))

            # When no declared name is known (e.g., an unelaborated anonymous instance under
            # `--unchecked`, or a checked `example` which declares no constant), `otherDecl.anchor`
            # is omitted (`null`).
            unknown_inst_draft = (
                "import ArtaReader\n\n"
                "namespace UnknownInst\n"
                "private instance : MissingClass Nat := sorry\n"
                "end UnknownInst\n"
            )
            _, doc_un = _render_source(
                self, tmp_dir, "UnknownInstUnchecked", unknown_inst_draft, "--unchecked", status=None
            )
            elems_un = [_as_obj(e, "element") for e in _as_list(doc_un.get("elements"), "elements")]
            insts_un = [
                e for e in elems_un if e.get("kind") == "otherDecl" and e.get("keyword") == "instance"
            ]
            self.assertEqual(len(insts_un), 1, insts_un)
            self.assertEqual(insts_un[0].get("name"), "instance", insts_un[0])
            self.assertIsNone(insts_un[0].get("anchor"), f"unknown name must omit anchor: {insts_un[0]!r}")

            _, doc_ex = _render_source(
                self, tmp_dir, "ExampleAnchor", example_draft, "--unchecked", status=None
            )
            elems_ex = [_as_obj(e, "element") for e in _as_list(doc_ex.get("elements"), "elements")]
            exs = [e for e in elems_ex if e.get("kind") == "otherDecl" and e.get("keyword") == "example"]
            self.assertEqual(len(exs), 1, exs)
            self.assertEqual(exs[0].get("name"), "example", exs[0])
            self.assertIsNone(exs[0].get("anchor"), f"example must omit anchor: {exs[0]!r}")

    def test_result_accessor_failure_falls_back_to_command_code(self) -> None:
        """When both result accessors fail on a command carrying an Arta result kind,
        emit `commandCode` (source case) and invent no name, selectors, or anchor."""
        src = (
            "import ArtaReader\n"
            "open Lean Parser\n"
            "@[command_parser] def shortResult : Parser :=\n"
            '  node ``Arta.Theorems.numberedTheorem (symbol "ShortResult")\n'
            "namespace Sample\n"
            "ShortResult\n"
            "end Sample\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            _, doc = _render_source(
                self, Path(tmp), "ShortResult", src, "--unchecked", status=None
            )
            elements = [_as_obj(e, "element") for e in _as_list(doc.get("elements"), "elements")]
            results = [e for e in elements if e.get("kind") == "result"]
            self.assertEqual(results, [], f"accessor failure must not emit result: {results!r}")
            short_elems = [e for e in elements if e.get("text") == "ShortResult"]
            self.assertEqual(len(short_elems), 1, elements)
            self.assertEqual(short_elems[0].get("kind"), "commandCode", short_elems[0])
            self.assertNotIn("Sample.theorem", json.dumps(doc))

    def test_heading_citation_is_its_own_part(self) -> None:
        """The writer names a heading's `(cited: …)`, so no reader has to tell it from
        an unread proof by where it stands."""
        src = (
            "import ArtaReader\n\n"
            "namespace CitedHeading\n\n"
            "arta_book\n\n"
            "Theorem 1.2 plain (a plain title) (cited: Basics, Theorem 1)\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n\n"
            "Lemma noted (cited: Basics, /- in the source -/ Lemma 2)\n"
            "  1 = 1\n\n"
            "Lemma proved\n"
            "  2 = 2\n"
            "Proof\n"
            "  Then 2 = 2, as desired\n"
            "    := rfl\n\n"
            "end CitedHeading\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            raw, doc = _render_source(self, Path(tmp), "CitedHeading", src)
        cited = {
            "plain": ("(cited: Basics, Theorem 1)", ["prose"]),
            "noted": ("(cited: Basics, /- in the source -/ Lemma 2)", ["prose", "comment", "prose"]),
        }
        for name in ("plain", "noted", "proved"):
            with self.subTest(name=name):
                (result,) = _results_named(doc, name)
                parts = [_as_obj(p, "part") for p in _as_list(result.get("parts"), "parts")]
                kinds = [p.get("kind") for p in parts]
                self.assertNotIn("rawProof", kinds)
                citations = [p for p in parts if p.get("kind") == "headingCitation"]
                if name not in cited:
                    self.assertEqual(citations, [])
                    continue
                text, inline_kinds = cited[name]
                (citation,) = citations
                start, end = _span_pair(citation)
                self.assertEqual(raw[start:end].decode("utf-8"), text)
                self.assertEqual(set(citation), {"kind", "span", "inline"})
                inline = [_as_obj(i, "inline") for i in _as_list(citation.get("inline"), "inline")]
                self.assertEqual([i.get("kind") for i in inline if i.get("kind") != "whitespace"], inline_kinds)
                self.assertLess(kinds.index("heading"), kinds.index("headingCitation"))
                self.assertLess(kinds.index("headingCitation"), kinds.index("statementClause"))

    def test_a_comment_names_a_command_of_either_tool_as_code(self) -> None:
        """`arta …` and `arta-lean …` are both commands: neither is a formula, as a difference of two variables is."""
        src = (
            "import ArtaReader\n\n"
            "/-!\n`arta check --proof` and `arta-lean check --json` are commands, and `a - b` is a formula.\n-/\n\n"
            "namespace Commands\n\narta_book\n\n"
            "Theorem demo\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n\nend Commands\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            raw, doc = _render_source(self, Path(tmp), "Commands", src)
        (comment,) = [
            eo for e in _as_list(doc.get("elements"), "elements")
            for eo in [_as_obj(e, "element")] if eo.get("kind") == "moduleDoc"
        ]
        spans = [(i.get("kind"), raw[slice(*_span_pair(i))].decode("utf-8")) for i in _iter_inlines(comment)]
        self.assertEqual([s for s in spans if s[0] in ("code", "formula")], [
            ("code", "`arta check --proof`"), ("code", "`arta-lean check --json`"), ("formula", "`a - b`")])

    def test_claim_in_parentheses_is_no_item_of_a_list(self) -> None:
        """`(a) = a` opens as the item `(a) a = a` does, and only the checker's own reading tells them apart."""
        src = (
            "import ArtaReader\n\n"
            "namespace Items\n\narta_book\n\n"
            "section\n"
            "Throughout, let a ∈ Nat\n\n"
            "Theorem claimed\n"
            "  (a) = a\n"
            "Proof\n"
            "  Then (a) = a, as desired\n"
            "    := rfl\n\n"
            "end\n\n"
            "Theorem listed\n"
            "  Let a ∈ Nat\n"
            "  Then the following hold:\n"
            "    (a) a = a;\n"
            "    (b) a + 0 = a\n"
            "Proof\n"
            "  (a) Then a = a, as desired\n"
            "    := rfl\n"
            "  (b) Then a + 0 = a, as desired\n"
            "    := rfl\n\n"
            "end Items\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            raw, doc = _render_source(self, Path(tmp), "Items", src)
        formulas = {
            name: [text for p in _iter_result_parts(_results_named(doc, name)[0])
                   if p.get("kind") == "statementClause" and p.get("clauseKind") == "conclusion"
                   for text in _formula_texts(raw, p)]
            for name in ("claimed", "listed")
        }
        self.assertEqual(formulas, {"claimed": ["(a) = a"], "listed": ["a = a", "a + 0 = a"]})

    def test_a_forall_or_an_arrow_makes_a_claim_only_where_lean_made_a_proposition(self) -> None:
        """A page prints words for the `∀` and the `→` of a claim, and the signs for those of a type."""
        claim = (
            "(∃ F : ∀ m : Nat, Fin (m + 1) → Nat, ∀ m : Nat, ∀ i : Fin (m + 1), F m i = m → F m i = m)\n"
            "    ∧ (Nonempty (∀ k < n, Fin (k + 1)) → ∀ k < n, k = k)"
        )
        src = (
            "import ArtaReader\n\n"
            "namespace Signs\n\narta_book\n\n"
            "Definition Family\n"
            "  Define family : ∀ m : Nat, Fin (m + 1) → Nat by family m i = m\n\n"
            "Theorem families\n"
            "  Let n ∈ Nat\n"
            f"  Then {claim}\n"
            "Proof\n"
            f"  Then {claim}, as desired\n"
            "    := ⟨⟨fun m _ ↦ m, fun _ _ h ↦ h⟩, fun _ _ _ ↦ rfl⟩\n\n"
            "end Signs\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            raw, doc = _render_source(self, Path(tmp), "Signs", src)

        def kinds(name: str) -> dict[str, str]:
            """What makes a type or a claim in the first formula of `name` that has any, each with its node's kind."""
            return next(found for inline in _iter_inlines(_results_named(doc, name)[0]) if inline["kind"] == "formula"
                        if (found := {
                            raw[slice(*_span_pair(node))].decode("utf-8"): _as_str(node["nodeKind"], "nodeKind")
                            for node in _iter_formula_nodes(_as_obj(inline["tree"], "tree")) if node["kind"] == "node"
                            for child in _as_list(node["children"], "children")
                            if raw[slice(*_span_pair(_as_obj(child, "child")))].decode("utf-8") in ("∀", "→")}))

        self.assertEqual(kinds("Family"), {
            "∀ m : Nat, Fin (m + 1) → Nat": "group",
            "Fin (m + 1) → Nat": "infix"})
        self.assertEqual(kinds("families"), {
            "∀ m : Nat, Fin (m + 1) → Nat": "group",
            "Fin (m + 1) → Nat": "infix",
            "∀ m : Nat, ∀ i : Fin (m + 1), F m i = m → F m i = m": "quant",
            "∀ i : Fin (m + 1), F m i = m → F m i = m": "quant",
            "F m i = m → F m i = m": "propArrow",
            "Nonempty (∀ k < n, Fin (k + 1)) → ∀ k < n, k = k": "propArrow",
            "∀ k < n, Fin (k + 1)": "group",
            "∀ k < n, k = k": "quant"})

    def test_comment_between_the_head_of_a_part_and_its_first_sentence_stands_there_once(self) -> None:
        """A page once took its comments from the joined words of a sentence, and refused a chapter for such a comment."""
        raw, doc = _render_checked_once(CHECKER_DIR / "scripts/render_document_fixtures/sources/remark_before_a_part.lean")
        proof = [
            (part.get("kind"), raw[slice(*_span_pair(part))].decode("utf-8").splitlines()[0].strip())
            for part in _iter_result_parts(_results_named(doc, "parts")[0])
            if part.get("kind") in ("proofHeader", "comment", "proofStep")
        ]
        self.assertEqual(proof, [
            ("proofHeader", "Proof of (a)"),
            ("comment", "-- Here we add 1 on both sides of `m ≤ n`."),
            ("proofStep", "Then m + 1 ≤ n + 1, as desired"),
            ("proofHeader", "Proof of (b)"),
            ("comment", "/- Here the order is transitive. -/"),
            ("proofStep", "Let k ∈ Nat"),
            ("proofStep", "Suppose n ≤ k"),
            ("proofStep", "Then m ≤ k, as desired"),
        ])

    def test_envelope_names_what_each_declaration_takes_as_given(self) -> None:
        """A page may not seem to prove what it cites or supposes, and only the check knows that a proof rests on a
        cited result, which may stand in another file, and that what a statement supposes is a conjecture: the
        envelope names both with each declaration that takes them."""
        src = (
            "import ArtaReader\n"
            "import ArtaReader.Almanac.LeanLibrary.Nat\n\n"
            "namespace TakenAsGiven\n\n"
            "arta_book\n\n"
            "Theorem 1.1 recalled (cited: Basics, Theorem 1)\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n\n"
            "Theorem 1.2 rests\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  By 1.1, n = n, as desired\n"
            "    := recalled n\n\n"
            "Theorem 1.3 rests_on_that\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  By 1.2, n = n, as desired\n"
            "    := rests n\n\n"
            "Theorem 1.4 free\n"
            "  Let n ∈ Nat\n"
            "  Then n = n\n"
            "Proof\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "def defined (n : Nat) : { m : Nat // m = m } := ⟨n, recalled n⟩\n\n"
            "def free_too (n : Nat) : { m : Nat // m = m } := ⟨n, rfl⟩\n\n"
            # Lean makes `defined.congr_simp` on the way, which also takes 1.1 as given and stands in no text.
            "Theorem 1.5 simplified\n"
            "  Let n ∈ Nat\n"
            "  Then (defined (0 + n)).1 = (defined n).1\n"
            "Proof\n"
            "  Then (defined (0 + n)).1 = (defined n).1, as desired\n"
            "    := by simp only [Nat.zero_add]\n\n"
            "Conjecture 1.6 Guess (all numbers are equal)\n"
            "  Let n ∈ Nat\n"
            "  Then n = 0\n\n"
            "Theorem 1.7 under_the_guess\n"
            "  Suppose Guess\n"
            "  Then 1 = 0\n"
            "Proof\n"
            "  Then 1 = 0, as desired\n"
            "    := ‹Guess› 1\n\n"
            "end TakenAsGiven\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "TakenAsGiven.lean"
            path.write_text(src, encoding="utf-8")
            proc = _run_arta("dev", "render-document", str(path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        envelope = _as_obj(json.loads(proc.stdout), "envelope")
        assumed = [_as_obj(a, "assumption") for a in _as_list(envelope.get("assumes"), "assumes")]
        self.assertEqual(assumed, [
            {"declaration": f"TakenAsGiven.{name}", "source": "Basics", "item": "Theorem 1"}
            for name in ("defined", "recalled", "rests", "rests_on_that", "simplified")])
        self.assertEqual(envelope.get("supposes"), [
            {"declaration": "TakenAsGiven.under_the_guess", "conjecture": "TakenAsGiven.Guess"}])
        # The check's own report counts the theorems among them, and like them none that stands in no text.
        summary = _as_str(_as_obj(envelope.get("check"), "check").get("summary"), "summary")
        self.assertIn("; 4 theorems rest on cited results, 1 theorem supposes conjectures", summary)
        toolchain = (CHECKER_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
        self.assertEqual(toolchain, f"leanprover/lean4:v{_as_str(envelope.get('leanVersion'), 'leanVersion')}")


if __name__ == "__main__":
    unittest.main()
