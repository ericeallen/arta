"""Controls for period-free statement rendering and preview (v0.4.2 Lane P phase 1d)."""
from __future__ import annotations

import html
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

import arta_render  # noqa: E402
from render import lean_syntax, page, proof_text, surface  # noqa: E402
from render.mathml import Converted, Request  # noqa: E402
from render.notation import load_table  # noqa: E402
from render.sentences import Formula, Words  # noqa: E402


def _fake_to_mathml(requests: list[Request] | tuple[Request, ...]) -> list[Converted]:
    """Deterministic Temml stand-in: embeds the exact TeX request in MathML tags."""
    return [Converted(f"<math>{html.escape(r.tex)}</math>", None) for r in requests]


def _render_both(source: str, *, trees: str | None = None,
                 show_justifications: bool = False) -> tuple[str, list[str], str, list[str]]:
    """Render `source` as both HTML (with deterministic MathML) and LaTeX."""
    with patch("render.markup.to_mathml", side_effect=_fake_to_mathml):
        html_page, _, html_unparsed, _ = arta_render.render_text(
            source, "test", None, frozenset(), standalone=False, trees=trees,
            latex=False, show_justifications=show_justifications)
    tex_page, _, tex_unparsed, _ = arta_render.render_text(
        source, "test", None, frozenset(), standalone=False, trees=trees,
        latex=True, show_justifications=show_justifications)
    return html_page, html_unparsed, tex_page, tex_unparsed


class _TreeBuilder:
    """Build byte-exact `ParseTrees.lean` JSON nodes against a UTF-8 source string."""

    def __init__(self, source: str) -> None:
        self.source = source
        self.data = source.encode("utf-8")

    def span_of(self, snippet: str, *, after: int = 0) -> list[int]:
        raw = snippet.encode("utf-8")
        start = self.data.index(raw, after)
        return [start, start + len(raw)]

    def atom(self, text: str, *, after: int = 0) -> dict[str, object]:
        return {"t": text, "r": self.span_of(text, after=after)}

    def ident(self, name: str, *, after: int = 0) -> dict[str, object]:
        return {"i": name, "r": self.span_of(name, after=after)}

    def node(self, kind: str, children: list[dict[str, object]],
             span_text: str | None = None, *, after: int = 0) -> dict[str, object]:
        span: list[int] | None
        if span_text is not None:
            span = self.span_of(span_text, after=after)
        else:
            spans: list[tuple[int, int]] = []
            for c in children:
                raw = c.get("r")
                if (isinstance(raw, list) and len(raw) == 2
                        and isinstance(raw[0], int) and isinstance(raw[1], int)):
                    spans.append((raw[0], raw[1]))
            span = [min(s[0] for s in spans), max(s[1] for s in spans)] if spans else None
        if span is not None:
            prev_end = span[0]
            for child in children:
                child_span = child.get("r")
                if (isinstance(child_span, list) and len(child_span) == 2
                        and isinstance(child_span[0], int) and isinstance(child_span[1], int)):
                    c_start, c_end = child_span[0], child_span[1]
                    if not (span[0] <= c_start <= c_end <= span[1]):
                        raise ValueError(
                            f"child span {child_span} outside parent {kind} span {span}"
                        )
                    if c_start < prev_end:
                        raise ValueError(
                            f"child span {child_span} overlaps/precedes previous end {prev_end} in {kind}"
                        )
                    prev_end = c_end
        return {"k": kind, "r": span, "a": children}

    def jsonl(self, *commands: dict[str, object]) -> str:
        lines = [json.dumps(cmd) for cmd in commands]
        lines.append(json.dumps({"declared": []}))
        return "\n".join(lines) + "\n"


def _tex_formulas_from_html(rendered_html: str) -> list[str]:
    return [html.unescape(m) for m in re.findall(r"<math>(.*?)</math>", rendered_html, re.S)]


class PagePeriodRemovalControls(unittest.TestCase):
    """Phase 1d controls for `page.py` (noted facts, conventions, per-sentence dispatch)."""

    def test_noted_fact_trailing_period_is_no_longer_stripped_and_restored(self) -> None:
        source = (
            "Theorem dotted_noted\n"
            "  Let x ∈ ℝ\n"
            "  Note that x = x.\n"
            "    := rfl\n"
            "  Then x = x\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
            source, show_justifications=True)
        # With noted_markup and sentence_markup(..., period=True) retired, a trailing
        # period on a noted fact is no longer stripped before parsing and re-added as prose.
        self.assertIn("x = x.", html_unparsed)
        self.assertIn("x = x.", tex_unparsed)
        self.assertNotIn("</span>.</span>", html_page)
        self.assertNotIn(r"Note that $x = x$.\par", tex_page)

    def test_attribute_and_written_conventions_have_no_period_in_html_and_latex(self) -> None:
        # PLAN-NO-PERIODS §5: "Convention in the rendered book"
        source = (
            "Theorem written_conv\n"
            "  Let x ∈ ℝ\n"
            "  Under total real division, x / 0 = 0\n"
            "\n"
            "Theorem then_conv\n"
            "  Let a, b, c, d ∈ ℝ\n"
            "  Then, under total real division, (a ⋅ b) / (c ⋅ d) = (a / c) ⋅ (b / d)\n"
            "\n"
            '@[junk_convention "total real division"]\n'
            "Theorem attr_conv\n"
            "  Let x ∈ ℝ\n"
            "  Then x / 0 = 0\n"
            "\n"
            '@[junk_convention "total real division", junk_convention "total real inversion"]\n'
            "Theorem multi_attr_conv\n"
            "  Let x ∈ ℝ\n"
            "  Then x⁻¹ = 0\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])

        # Attribute-driven convention paragraphs: no trailing period.
        self.assertIn("<p>Under total real division</p>", html_page)
        self.assertNotIn("<p>Under total real division.</p>", html_page)
        self.assertIn("Under total real division\\par", tex_page)
        self.assertNotIn("Under total real division.\\par", tex_page)

        self.assertIn("<p>Under total real division and total real inversion</p>", html_page)
        self.assertNotIn("total real inversion.</p>", html_page)
        self.assertIn("Under total real division and total real inversion\\par", tex_page)
        self.assertNotIn("total real inversion.\\par", tex_page)

        # Written conventions keep their authored formulas and acquire no period.
        self.assertIn('Under total real division, <span class="m" title="x / 0 = 0">', html_page)
        self.assertIn('Then, under total real division, <span class="m" title="(a ⋅ b) / (c ⋅ d) = (a / c) ⋅ (b / d)">',
                      html_page)
        self.assertNotIn("= 0</span>.", html_page)
        self.assertIn(r"Under total real division, $\frac{x}{0} = 0$\par", tex_page)
        self.assertIn(
            r"Then, under total real division, $\frac{( a \cdot \artanobreak b )}{( c \cdot d )} = ( \frac{a}{c} ) \cdot ( \frac{b}{d} )$\par",
            tex_page)

    def test_statement_markup_dispatches_each_sentence_separately(self) -> None:
        source = (
            "Theorem multi\n"
            "  Let x ∈ ℝ\n"
            "  Suppose x = 2\n"
            "  Then x.1 = 2\n"
        )
        doc = proof_text.read_document(source)
        table = load_table(None, None)
        surf = surface.Surface.of(source)
        seen: list[str] = []
        original = page.form_markup

        def spy(text: str, formulas: page.Formulas) -> str:
            seen.append(text)
            return original(text, formulas)

        with patch.object(page, "form_markup", side_effect=spy):
            page.render_latex(doc, table, "t", standalone=False, surface=surf)

        self.assertEqual(seen, ["  Let x ∈ ℝ", "  Suppose x = 2", "  Then x.1 = 2"])

    def test_cited_header_line_preserves_statement_sentences_and_lines(self) -> None:
        source = (
            "Theorem 3.8 cited_fact\n"
            "  (cited: KhotNaor2009)\n"
            "  Let x ∈ ℝ\n"
            "  By rfl, x = x\n"
            "    := rfl\n"
            "  Then x = x\n"
        )
        doc = proof_text.read_document(source)
        result = next(item for item in doc.items if isinstance(item, proof_text.Result))
        items = proof_text.statement_sentences(result.source, result.statement, result.line)
        self.assertIsNotNone(items)
        assert items is not None
        self.assertEqual(len(items), 3)
        noted = items[1]
        self.assertIsInstance(noted, proof_text.Sentence)
        assert isinstance(noted, proof_text.Sentence)
        self.assertEqual(noted.line, 4)
        self.assertEqual(noted.justification, ":= rfl")

    def test_noted_fact_beside_formula_internal_let_preserves_both(self) -> None:
        source = (
            "Theorem noted_and_let\n"
            "  Let x ∈ ℝ\n"
            "  By rfl, x = x\n"
            "    := rfl\n"
            "  Then let y := x + 1\n"
            "       y = x + 1\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
            source, show_justifications=True)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        # Only the noted fact has a justification; `Then let y := x + 1` stays a formula!
        self.assertEqual(html_page.count('<pre class="just">'), 1)
        self.assertIn('<pre class="just">:= rfl</pre>', html_page)
        self.assertNotIn('<pre class="just">:= x + 1</pre>', html_page)
        self.assertIn(r"\mathrm{let} \, y \mathrel{:=}", tex_page)

    def test_noted_fact_inline_and_formula_let_justifications(self) -> None:
        source = (
            "Theorem noted_variants\n"
            "  Let x ∈ ℝ\n"
            "  By rfl, x = x := rfl\n"
            "  Note that\n"
            "    x + 0 = x\n"
            "    := add_zero x\n"
            "  Then x = x\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
            source, show_justifications=True)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertIn('<pre class="just">:= rfl</pre>', html_page)
        self.assertIn('<pre class="just">:= add_zero x</pre>', html_page)
        self.assertNotIn("x = x.</span>", html_page)
        self.assertIn(r"By rfl, $x = x$\par", tex_page)

        # Formula-local `let` inside a noted statement sentence is outside handled shapes:
        # stop naming the line instead of leaving `let y := x + 1` unread.
        let_source = (
            "Theorem noted_let\n"
            "  Let x ∈ ℝ\n"
            "  Note that let y := x + 1\n"
            "            y = x + 1\n"
            "    := rfl\n"
            "  Then x = x\n"
        )
        doc = proof_text.read_document(let_source)
        result = next(item for item in doc.items if isinstance(item, proof_text.Result))
        with self.assertRaisesRegex(ValueError, r"\bline 3\b"):
            proof_text.statement_sentences(result.source, result.statement, result.line)


class SurfacePeriodRemovalControls(unittest.TestCase):
    """Controls for reading without periods in `surface.py` (lines 28, 341-343, 397, 429, 435, 439)."""

    def test_separators_have_no_period_and_preserve_projection_dot(self) -> None:
        surf = surface.Surface.of("Let x ∈ ℝ × ℝ\n")
        parts = surf.form("  Then x.1 = 2 and x.2 = 3")
        self.assertEqual(
            [p for p in parts if not (isinstance(p, Formula) and not p.source.strip())],
            [Words("Then"), Formula(" x.1 = 2 ", surface=True),
             Words("and"), Formula(" x.2 = 3", surface=True)],
        )
        # Standalone period is no longer a separator in _SEPARATORS.
        self.assertIsNone(surface._SEPARATORS.search("x = 2."))

    def test_be_noun_regex_without_period_r1_f3(self) -> None:
        # surface.py:435 must not rely on `.` as a boundary and must keep bindings/projections intact.
        surf = surface.Surface.of(
            "Let F be a field\n"
            "Let V be a vector space over F\n"
            "Let W be a vector space over F\n"
            "Let U be a vector space over F\n"
            "Let R be a commutative ring\n"
            "Let A be an algebra over R\n"
            "Let S be an algebra over R\n"
            "Let x ∈ V × W\n"
            "Let y ∈ V × W\n"
        )
        # 1. Plain period-free be-noun.
        parts = surf.form("  Let V be a vector space over F")
        self.assertIn(Words("be a vector space over "), parts)
        self.assertIn(Formula("F", surface=True), parts)

        # 2. be-noun followed by `and x ∈ V`: `∈` must stay Formula, not Words!
        parts_and = surf.form("  Let V be a vector space over F and x ∈ V")
        word_texts = [p.text for p in parts_and if isinstance(p, Words)]
        formula_texts = [p.source.strip() for p in parts_and if isinstance(p, Formula) and p.source.strip()]
        self.assertFalse(any("∈" in w for w in word_texts), f"∈ swallowed as Words: {parts_and}")
        self.assertIn("x ∈ V", formula_texts)

        # 3. be-noun followed by `such that`: predicate stays Formula!
        parts_st = surf.form("  Let V be a vector space over F such that x = y")
        self.assertIn(Words("such that"), parts_st)
        self.assertIn(Formula(" x = y", surface=True), parts_st)

        # 4. be-noun with projection hole `x.1` at end and in middle: projections stay Formula!
        parts_proj_end = surf.form("  Let U be a subspace of x.1")
        self.assertFalse(any("x.1" in p.text for p in parts_proj_end if isinstance(p, Words)),
                         f"x.1 swallowed as Words: {parts_proj_end}")
        self.assertTrue(any("x.1" in p.source for p in parts_proj_end if isinstance(p, Formula)),
                        f"x.1 missing from Formula: {parts_proj_end}")

        parts_proj_mid = surf.form("  Let f be a linear map from x.1 to y.2")
        self.assertFalse(any("x.1" in p.text or "y.2" in p.text for p in parts_proj_mid if isinstance(p, Words)),
                         f"projection swallowed as Words: {parts_proj_mid}")
        self.assertTrue(any("x.1" in p.source for p in parts_proj_mid if isinstance(p, Formula)))
        self.assertTrue(any("y.2" in p.source for p in parts_proj_mid if isinstance(p, Formula)))

        # 5. Noun-internal `and` inside `be a/an` cannot be distinguished from an untyped binder
        # without Lean's noun registry: stop naming the line rather than guessing.
        with self.assertRaisesRegex(ValueError, r"\bline 1\b"):
            surf.form("  Let Γ be a bilinear map from V and W to U")

        # 6. Multi-line wrapped `be a/an` binder clause stops naming the continuation line.
        with self.assertRaisesRegex(ValueError, r"\bline 2\b"):
            surf.form("  Let f be an algebra homomorphism over R\n    from A to S")

    def test_define_by_regex_without_period_r1_f3(self) -> None:
        # surface.py:439 must not use `[^.]+?` and must not grab `by` after a depth-0 `=`.
        surf = surface.Surface()
        for snippet in (
            "  Define I : LinearMap V V by I v = v",
            "  Define Re and Im by\n    Re z = z.re and Im z = z.im",
            "  Define f : MyMod.A → MyMod.B by f x = x",
            "  Define f : {x : ℕ // x = 0} → ℕ by f x = 0",
        ):
            with self.subTest(snippet=snippet):
                parts = surf.form(snippet)
                self.assertIn(Words("by"), parts, f"`by` not marked as Words in {parts}")

        # Explicit `Define j : Fin m = ⟨i.val, by assumption⟩` has `by` inside its RHS term: NOT a Define-by keyword.
        explicit = surf.form("  Define j : Fin m = ⟨i.val, by assumption⟩")
        self.assertNotIn(Words("by"), explicit, f"term tactic `by` misclassified as Define-by: {explicit}")

    def test_structure_without_together_with_or_such_that(self) -> None:
        # surface.py:429 previously required `.` when neither `together with` nor `such that` was present.
        source = (
            "Definition RealVec\n"
            "  Let V be a set\n"
            "  A real vector space is a vector space V over ℝ\n"
            "\n"
            "Definition MapDef\n"
            "  Let V, W be sets\n"
            "  A map from V to W is a function f : V → W\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        # `A real vector space is a vector space` must be prose, not a giant math application!
        self.assertIn("A real vector space is a vector space", html_page)
        self.assertNotIn(r"\mathrm{real} \, \artabreakbetween \mathrm{vector}", tex_page)
        # Function carrier `f : V → W` remains math even without `such that`.
        self.assertIn('title="f : V → W"', html_page)
        self.assertIn(r"$f : V \to W$", tex_page)

    def test_bare_labelled_conclusion_after_preamble_without_period(self) -> None:
        source = (
            "Theorem bare_labels\n"
            "  Let x ∈ ℝ\n"
            "  (a) x = x;\n"
            "    (b) x + 0 = x\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertIn("<ul><li><p>(a)", html_page)
        self.assertIn("<li><p>(b)", html_page)
        self.assertIn(r"\item (a) $x = x$;", tex_page)
        self.assertIn(r"\item (b) $x + 0 = x$", tex_page)

    def test_adoption_and_wrapped_standing_without_period(self) -> None:
        source = (
            "Throughout, let F be ℝ\n"
            "  or ℂ\n"
            "Throughout, we think of ℝ as a subfield of ℂ\n"
            "Throughout, we apply polynomial functions to operators\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertIn("Throughout, we think of", html_page)
        self.assertIn("as a subfield of", html_page)
        self.assertIn("Throughout, we apply polynomial functions to operators", html_page)
        self.assertNotIn("operators.", html_page)
        self.assertNotIn("operators.", tex_page)
        # surface.py:397 no longer classifies a trailing dot on an adoption as prose.
        dotted = surface.Surface().form("Throughout, we think of ℝ as a subfield of ℂ.")
        self.assertFalse(any(isinstance(p, Words) and "." in p.text for p in dotted),
                         f"trailing period still treated as prose in adoption: {dotted}")


class ParsedAndPreviewParityControls(unittest.TestCase):
    """Compare HTML and LaTeX across preview (`--text`) and parsed Lean trees."""

    def test_labelled_and_convention_and_noted_parsed_vs_preview_parity(self) -> None:
        source = (
            '@[junk_convention "total real division"]\n'
            "Theorem combo\n"
            "  Let x ∈ ℝ\n"
            "  By rfl, x = x\n"
            "    := rfl\n"
            "  Then the following hold:\n"
            "    (a) x / 0 = 0;\n"
            "    (b) x = x\n"
        )
        tb = _TreeBuilder(source)
        let_pos = tb.span_of("Let x ∈ ℝ")[0]
        by_pos = tb.span_of("By rfl")[0]
        just_pos = tb.span_of(":=", after=by_pos)[0]
        then_pos = tb.span_of("Then the following hold:")[0]
        a_pos = tb.span_of("(a)")[0]
        b_pos = tb.span_of("(b)")[0]
        let_node = tb.node(
            "Arta.Preamble.letSentence",
            [tb.atom("Let", after=let_pos), tb.ident("x", after=let_pos)],
            "Let x ∈ ℝ", after=let_pos,
        )
        noted_node = tb.node(
            "Arta.Preamble.notedSentence",
            [tb.atom("By", after=by_pos), tb.ident("rfl", after=by_pos),
             tb.node("Arta.justification",
                     [tb.atom(":=", after=just_pos), tb.ident("rfl", after=just_pos)],
                     ":= rfl", after=just_pos)],
            "By rfl, x = x\n    := rfl", after=by_pos,
        )
        list_head = tb.node(
            "Arta.LabelledLists.listHead",
            [tb.atom("the", after=then_pos), tb.atom("following", after=then_pos),
             tb.atom("hold:", after=then_pos)],
            "the following hold:", after=then_pos,
        )
        label_a = tb.node("Arta.LabelledLists.itemLabel",
                          [tb.atom("(", after=a_pos), tb.ident("a", after=a_pos), tb.atom(")", after=a_pos)],
                          "(a)", after=a_pos)
        label_b = tb.node("Arta.LabelledLists.itemLabel",
                          [tb.atom("(", after=b_pos), tb.ident("b", after=b_pos), tb.atom(")", after=b_pos)],
                          "(b)", after=b_pos)
        labelled_node = tb.node(
            "Arta.LabelledLists.labelledConclusion",
            [tb.atom("Then", after=then_pos), list_head, label_a, label_b],
            "Then the following hold:\n    (a) x / 0 = 0;\n    (b) x = x",
            after=then_pos,
        )
        stmt_node = tb.node(
            "Arta.Theorems.statement",
            [let_node, noted_node, labelled_node],
            source[let_pos:].rstrip(),
            after=let_pos,
        )
        cmd = tb.node(
            "Arta.Theorems.theorem",
            [tb.atom("@["), tb.atom("Theorem"), tb.ident("combo"), stmt_node],
            source.rstrip(),
        )
        trees = tb.jsonl(cmd)

        preview_html, pu_h, preview_tex, pu_t = _render_both(source, show_justifications=True)
        parsed_html, au_h, parsed_tex, au_t = _render_both(source, trees=trees, show_justifications=True)
        self.assertEqual((pu_h, pu_t, au_h, au_t), ([], [], [], []))
        self.assertEqual(preview_html, parsed_html)
        self.assertEqual(preview_tex, parsed_tex)
        self.assertIn("<p>Under total real division</p>", parsed_html)
        self.assertIn("Under total real division\\par", parsed_tex)
        self.assertIn("<ul><li><p>(a)", parsed_html)
        self.assertIn("<li><p>(b)", parsed_html)
        self.assertIn('<pre class="just">:= rfl</pre>', parsed_html)
        # Same formula TeX produced for HTML and LaTeX.
        html_formulas = _tex_formulas_from_html(parsed_html)
        self.assertTrue(any(r"\frac{x}{0} = 0" in f for f in html_formulas))
        self.assertIn(r"\frac{x}{0} = 0", parsed_tex)

    def test_parsed_empty_labels_indexed_for_definition_sentences(self) -> None:
        source = (
            "Definition id_paren\n"
            "  Let a ∈ ℝ\n"
            "  Define f a = (a)\n"
        )
        tb = _TreeBuilder(source)
        let_pos = tb.span_of("Let a ∈ ℝ")[0]
        def_pos = tb.span_of("Define f a = (a)")[0]
        let_node = tb.node("Arta.Preamble.letSentence", [tb.atom("Let", after=let_pos)],
                           "Let a ∈ ℝ", after=let_pos)
        def_node = tb.node("Arta.Definitions.explicitSentence", [tb.atom("Define", after=def_pos)],
                           "Define f a = (a)", after=def_pos)
        cmd = tb.node("Arta.Definitions.definition", [tb.atom("Definition"), let_node, def_node],
                      source.rstrip())
        lf = lean_syntax.LeanFormulas.of(source, lean_syntax.read_trees(tb.jsonl(cmd)))
        self.assertIn(lean_syntax.token_key("Define f a = (a)"), lf.labels)
        self.assertEqual(lf.labels[lean_syntax.token_key("Define f a = (a)")], ())

    def test_doc_comment_ends_preceding_statement_sentence(self) -> None:
        source = (
            "Theorem with_doc\n"
            "  Let x ∈ ℝ\n"
            "    /-- Indented doc comment keeps its period. -/\n"
            "  Then x = x\n"
        )
        doc = proof_text.read_document(source)
        result = next(item for item in doc.items if isinstance(item, proof_text.Result))
        items = proof_text.statement_sentences(result.source, result.statement, result.line)
        self.assertIsNotNone(items)
        assert items is not None
        self.assertEqual(len(items), 3)
        self.assertIsInstance(items[0], proof_text.StatementSentence)
        self.assertIsInstance(items[1], proof_text.Quote)
        self.assertIsInstance(items[2], proof_text.StatementSentence)
        assert isinstance(items[0], proof_text.StatementSentence)
        assert isinstance(items[1], proof_text.Quote)
        assert isinstance(items[2], proof_text.StatementSentence)
        self.assertEqual(items[0].source, "  Let x ∈ ℝ")
        self.assertEqual(items[1].text, "Indented doc comment keeps its period.")
        self.assertEqual(items[2].source, "  Then x = x")

    def test_stdin_preview_cli_renders_period_free_statements_without_build(self) -> None:
        source = (
            '@[junk_convention "total real division"]\n'
            "Theorem preview_cli\n"
            "  Let x ∈ ℝ × ℝ\n"
            "  By rfl, x.1 = x.1\n"
            "    := rfl\n"
            "  Then x.1 / 0 = 0\n"
        )
        script = Path(__file__).resolve().parent / "arta_render.py"
        done = subprocess.run(
            [sys.executable, str(script), "--stdin", "--latex", "--path", "preview.lean"],
            input=source, capture_output=True, text=True, check=False, timeout=30,
        )
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("Under total real division\\par", done.stdout)
        self.assertNotIn("Under total real division.\\par", done.stdout)
        self.assertIn(r"By rfl, $x .\mathrm{1} = x .\mathrm{1}$\par", done.stdout)
        self.assertIn(r"Then $\frac{x .\mathrm{1}}{0} = 0$\par", done.stdout)


class ReviewP2FixControls(unittest.TestCase):
    """Period-free inputs a renderer can misread silently: proofs, comments, nouns and labels stay intact."""

    def test_noted_inline_assignment_preserves_proof_section_r1_f1(self) -> None:
        source = (
            "Theorem t\n"
            "  Note that 0 = 0 := rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        doc = proof_text.read_document(source)
        result = next(item for item in doc.items if isinstance(item, proof_text.Result))
        self.assertIsNotNone(result.proof, "Proof section lost when noted fact has inline `:= rfl`")
        assert result.proof is not None
        self.assertEqual(len(result.proof), 1)
        self.assertIsInstance(result.proof[0], proof_text.Sentence)
        assert isinstance(result.proof[0], proof_text.Sentence)
        self.assertEqual(result.proof[0].text, "Then 0 = 0, as desired")
        self.assertEqual(result.proof[0].justification, ":= rfl")
        self.assertNotIn("Proof", result.statement)

        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
            source, show_justifications=True)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertIn('<div class="proof"><p class="proof-head">Proof</p>', html_page)
        self.assertNotIn('title="Proof"', html_page)
        self.assertEqual(html_page.count('<pre class="just">:= rfl</pre>'), 2)
        self.assertIn("\\begin{proof}", tex_page)
        self.assertIn("\\end{proof}", tex_page)
        self.assertNotIn("$\\mathrm{Proof}$", tex_page)

        script = Path(__file__).resolve().parent / "arta_render.py"
        stdin_done = subprocess.run(
            [sys.executable, str(script), "--stdin", "--latex", "--path", "t.lean"],
            input=source, capture_output=True, text=True, check=False, timeout=30,
        )
        self.assertEqual(stdin_done.returncode, 0, stdin_done.stderr)
        self.assertIn("\\begin{proof}", stdin_done.stdout)
        with tempfile.TemporaryDirectory() as tmpdir:
            lean_file = Path(tmpdir) / "t.lean"
            lean_file.write_text(source, encoding="utf-8")
            text_done = subprocess.run(
                [sys.executable, str(script), "--text", "--latex", str(lean_file)],
                capture_output=True, text=True, check=False, timeout=30,
            )
        self.assertEqual(text_done.returncode, 0, text_done.stderr)
        self.assertIn("\\begin{proof}", text_done.stdout)

    def test_noted_deeper_by_tactic_preserves_conclusion_and_proof_r1_f1(self) -> None:
        deeper_by = (
            "Theorem t\n"
            "  Note that 0 = 0\n"
            "    := by\n"
            "      rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        inline_by = (
            "Theorem t_inline_by\n"
            "  Note that 0 = 0 := by\n"
            "                       rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        by_inline_rfl = (
            "Theorem t_by_rfl\n"
            "  By rfl, 0 = 0 := rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        deeper_by_with_let = (
            "Theorem t_by_let\n"
            "  Note that 0 = 0\n"
            "    := by\n"
            "      let y := 0\n"
            "      rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        for name, source in (
            ("deeper_by", deeper_by),
            ("inline_by", inline_by),
            ("by_inline_rfl", by_inline_rfl),
            ("deeper_by_with_let", deeper_by_with_let),
        ):
            with self.subTest(case=name):
                doc = proof_text.read_document(source)
                result = next(item for item in doc.items if isinstance(item, proof_text.Result))
                self.assertIn("Then 0 = 0", result.statement)
                self.assertNotIn("Proof", result.statement)
                self.assertIsNotNone(result.proof)
                assert result.proof is not None
                self.assertEqual(len(result.proof), 1)
                self.assertIsInstance(result.proof[0], proof_text.Sentence)
                assert isinstance(result.proof[0], proof_text.Sentence)
                self.assertEqual(result.proof[0].text, "Then 0 = 0, as desired")
                html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
                    source, show_justifications=True)
                self.assertEqual(html_unparsed, [])
                self.assertEqual(tex_unparsed, [])
                self.assertIn('<div class="proof"><p class="proof-head">Proof</p>', html_page)
                self.assertIn("\\begin{proof}", tex_page)
                self.assertIn("Then ", html_page)
                self.assertIn("Then $0 = 0$", tex_page)

        # Multiline formula-local `let` inside a noted fact leaves `let y := 0` unread in
        # sentence_markup: stop naming the line instead of exiting with broken output.
        multiline_noted_let = (
            "Theorem t_multiline_noted_let\n"
            "  Note that let y := 0\n"
            "            y = 0 := rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        with self.assertRaisesRegex(ValueError, r"\bline 2\b"):
            _render_both(multiline_noted_let, show_justifications=True)

        # Without a Proof section, a noted fact's deeper `:= by` still must not drop the conclusion.
        no_proof = (
            "Theorem t_no_proof\n"
            "  Note that 0 = 0\n"
            "    := by\n"
            "      rfl\n"
            "  Then 0 = 0\n"
        )
        doc = proof_text.read_document(no_proof)
        result = next(item for item in doc.items if isinstance(item, proof_text.Result))
        self.assertIsNone(result.proof)
        self.assertIn("Then 0 = 0", result.statement)

        # Legacy declaration with statement-local `let ... := by` still splits at its own `:= by`.
        legacy_let = (
            "theorem legacy_let : let y := by\n"
            "    exact 0\n"
            "  y = 0 := by\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        legacy_doc = proof_text.read_document(legacy_let)
        legacy_result = next(item for item in legacy_doc.items if isinstance(item, proof_text.Result))
        self.assertIsNotNone(legacy_result.proof)
        assert legacy_result.proof is not None
        self.assertEqual(len(legacy_result.proof), 1)

    def test_ordinary_comments_ignored_for_statement_layout_r1_f2(self) -> None:
        template = (
            "Definition MultiplicativeGroup (group)\n"
            "  A group is a set G together with\n"
            "    a multiplication, written a * b ∈ G, for a, b ∈ G,\n"
            "    an inversion, written a⁻¹ ∈ G, for a ∈ G, and\n"
            "    an identity, written 1 ∈ G,\n"
            "{comment}\n"
            "  such that\n"
            "    (associativity) for all a, b, c ∈ G, (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c);\n"
            "    (identity) for all a ∈ G, 1 ⋅ a = a;\n"
            "    (inverse) for all a ∈ G, a⁻¹ ⋅ a = 1\n"
        )
        for kind, comment, expected_text, check_unparsed in (
            ("line", "  -- These are the axioms.", "These are the axioms.", False),
            ("block", "  /- These are the axioms. -/", "These are the axioms.", False),
            ("multiline_block", "  /- These are\n     the axioms. -/", "the axioms.", False),
            ("disjoint_words", "  -- Rules.", "Rules.", True),
        ):
            with self.subTest(comment=kind):
                source = template.format(comment=comment)
                doc = proof_text.read_document(source)
                result = next(item for item in doc.items if isinstance(item, proof_text.Result))
                items = proof_text.statement_sentences(result.source, result.statement, result.line)
                self.assertIsNotNone(items)
                assert items is not None
                self.assertEqual(len(items), 1)
                html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
                if check_unparsed:
                    self.assertEqual(html_unparsed, [])
                    self.assertEqual(tex_unparsed, [])
                for label in ("(associativity)", "(identity)", "(inverse)"):
                    self.assertIn(f"<li><p>{label}", html_page)
                    self.assertIn(f"\\item {label}", tex_page)
                self.assertIn(expected_text, html_page)
                self.assertIn(expected_text, tex_page)

        # Ordinary comment between distinct sentences stays a preserved Quote between them.
        between = (
            "Theorem between_comments\n"
            "  Let x ∈ ℝ\n"
            "  -- Between sentences.\n"
            "  Then x = x\n"
        )
        doc = proof_text.read_document(between)
        result = next(item for item in doc.items if isinstance(item, proof_text.Result))
        items = proof_text.statement_sentences(result.source, result.statement, result.line)
        self.assertIsNotNone(items)
        assert items is not None
        self.assertEqual(len(items), 3)
        self.assertIsInstance(items[0], proof_text.StatementSentence)
        self.assertIsInstance(items[1], proof_text.Quote)
        self.assertIsInstance(items[2], proof_text.StatementSentence)

        # Leading inline block comment shifts a code line's column per 2-concrete-syntax.md:99-106.
        inline_comment_continuation = (
            "Theorem code_col\n"
            "  Let x ∈ ℝ\n"
            "  /- continued -/ × ℝ\n"
            "  Then x = x\n"
        )
        doc_cc = proof_text.read_document(inline_comment_continuation)
        res_cc = next(item for item in doc_cc.items if isinstance(item, proof_text.Result))
        cc_items = proof_text.statement_sentences(res_cc.source, res_cc.statement, res_cc.line)
        self.assertIsNotNone(cc_items)
        assert cc_items is not None
        self.assertEqual(len(cc_items), 2)
        self.assertIsInstance(cc_items[0], proof_text.StatementSentence)
        assert isinstance(cc_items[0], proof_text.StatementSentence)
        self.assertIn("× ℝ", cc_items[0].source)

    def test_wrapped_be_noun_stops_at_standing_and_primed_binders_r1_f3(self) -> None:
        # Comma-separated wrapped standing renders cleanly with exact formula spans.
        comma_wrapped = (
            "Throughout, let F be a field,\n"
            "  and suppose 0 ≠ (1 : F)\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(comma_wrapped)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertIn('title="0 ≠ (1 : F)"', html_page)
        self.assertIn(r"$0 \ne ( 1 : F )$", tex_page)

        surf = surface.Surface.of(
            "Throughout, let F be a field\n"
            "  and let V be a vector space over F\n"
            "  and let W be a vector space over F\n"
            "  and let U be a vector space over F\n"
        )
        # Single-line unambiguous `and` continuations after `be a/an` render with certainty.
        for label, snippet, expected_formulas in (
            ("suppose", "Throughout, let F be a field and suppose 0 ≠ (1 : F)", ("0 ≠ (1 : F)",)),
            ("Suppose", "Throughout, let F be a field and Suppose 0 ≠ (1 : F)", ("0 ≠ (1 : F)",)),
            ("suppose_that", "Throughout, let F be a field and suppose that 0 ≠ (1 : F)", ("0 ≠ (1 : F)",)),
            ("Let", "Throughout, let F be a field and Let V be a vector space over F", ("V", "F")),
            ("primed_mem", "Throughout, let V be a vector space over F and x' ∈ V", ("x' ∈ V",)),
            ("primed_list", "Throughout, let V be a vector space over F and x', y' ∈ V", ("x'", "y' ∈ V")),
            ("primed_be", "Throughout, let F be a field and V' be a vector space over F", ("V'", "F")),
        ):
            with self.subTest(case=label):
                parts = surf.form(snippet)
                formulas = [p.source.strip() for p in parts if isinstance(p, Formula) and p.source.strip()]
                words = [p.text for p in parts if isinstance(p, Words)]
                for expected_formula in expected_formulas:
                    self.assertIn(expected_formula, formulas, f"{expected_formula!r} lost in {parts}")
                self.assertFalse(
                    any("≠" in w or "∈" in w for w in words),
                    f"formula symbol swallowed as Words: {parts}",
                )

        # Comma-less multiline `be a/an` continuations stop naming the continuation line.
        for label, snippet in (
            ("wrapped_suppose", "Throughout, let F be a field\n  and suppose 0 ≠ (1 : F)\n"),
            ("wrapped_primed_mem", "Throughout, let V be a vector space over F\n  and x' ∈ V\n"),
            ("wrapped_primed_be", "Throughout, let F be a field\n  and V' be a vector space over F\n"),
            ("wrapped_plural_be", "Throughout, let F be a field\n  and V' and W' be vector spaces over F\n"),
            ("wrapped_bilinear", "  Let Γ be a bilinear map\n    from V and W to U\n"),
        ):
            with self.subTest(refused=label):
                with self.assertRaisesRegex(ValueError, r"\bline 2\b"):
                    surf.form(snippet)

    def test_authoritative_parsed_labels_override_preview_in_both_formats_r1_f5(self) -> None:
        # 1. Authoritative empty label list on a Definition suppresses preview's false-positive label.
        def_source = (
            "Definition paren_iff\n"
            "  Let x ∈ ℝ\n"
            "  x is good iff\n"
            "    (x) = x\n"
        )
        tb = _TreeBuilder(def_source)
        let_pos = tb.span_of("Let x ∈ ℝ")[0]
        prop_stmt = "x is good iff\n    (x) = x"
        prop_pos = tb.span_of(prop_stmt)[0]
        let_node = tb.node(
            "Arta.Preamble.letSentence",
            [tb.atom("Let", after=let_pos), tb.ident("x", after=let_pos)],
            "Let x ∈ ℝ", after=let_pos,
        )
        prop_node = tb.node(
            "Arta.Definitions.propertySentence",
            [tb.ident("x", after=prop_pos), tb.atom("iff", after=prop_pos)],
            prop_stmt, after=prop_pos,
        )
        def_cmd = tb.node(
            "Arta.Definitions.definition",
            [tb.atom("Definition"), tb.ident("paren_iff"), let_node, prop_node],
            def_source.rstrip(),
        )
        def_trees = tb.jsonl(def_cmd)

        prev_html, pu_h, prev_tex, pu_t = _render_both(def_source)
        parsed_html, au_h, parsed_tex, au_t = _render_both(def_source, trees=def_trees)
        self.assertEqual((pu_h, pu_t, au_h, au_t), ([], [], [], []))
        # Preview treats `(x)` after `iff` as a list label; authoritative empty labels override it.
        self.assertIn("<ul><li><p>(x)", prev_html)
        self.assertIn(r"\item (x)", prev_tex)
        with self.subTest(override="empty_labels", format="html"):
            self.assertNotIn("<ul>", parsed_html)
            self.assertIn('title="(x) = x"', parsed_html)
        with self.subTest(override="empty_labels", format="latex"):
            self.assertNotIn(r"\item", parsed_tex)
            self.assertIn(r"$( x ) = x$", parsed_tex)

        # 2. Authoritative non-empty itemLabel overrides preview when `parse_term` accepts `(a) x = x`.
        thm_source = (
            "Theorem app_label\n"
            "  Let a, x ∈ ℝ\n"
            "  Then\n"
            "    (a) x = x\n"
        )
        tb2 = _TreeBuilder(thm_source)
        let2_pos = tb2.span_of("Let a, x ∈ ℝ")[0]
        then2_stmt = "Then\n    (a) x = x"
        then2_pos = tb2.span_of(then2_stmt)[0]
        a_pos = tb2.span_of("(a)", after=then2_pos)[0]
        let2_node = tb2.node(
            "Arta.Preamble.letSentence",
            [tb2.atom("Let", after=let2_pos), tb2.ident("a", after=let2_pos)],
            "Let a, x ∈ ℝ", after=let2_pos,
        )
        label_a = tb2.node(
            "Arta.LabelledLists.itemLabel",
            [tb2.atom("(", after=a_pos), tb2.ident("a", after=a_pos), tb2.atom(")", after=a_pos)],
            "(a)", after=a_pos,
        )
        conc2_node = tb2.node(
            "Arta.LabelledLists.labelledConclusion",
            [tb2.atom("Then", after=then2_pos), label_a],
            then2_stmt, after=then2_pos,
        )
        stmt2_node = tb2.node(
            "Arta.Theorems.statement",
            [let2_node, conc2_node],
            thm_source[let2_pos:].rstrip(), after=let2_pos,
        )
        thm_cmd = tb2.node(
            "Arta.Theorems.theorem",
            [tb2.atom("Theorem"), tb2.ident("app_label"), stmt2_node],
            thm_source.rstrip(),
        )
        thm_trees = tb2.jsonl(thm_cmd)

        prev2_html, pu2_h, prev2_tex, pu2_t = _render_both(thm_source)
        parsed2_html, au2_h, parsed2_tex, au2_t = _render_both(thm_source, trees=thm_trees)
        self.assertEqual((pu2_h, pu2_t, au2_h, au2_t), ([], [], [], []))
        # Preview reads `(a) x = x` as a term application; authoritative itemLabel renders a list.
        self.assertNotIn("<ul>", prev2_html)
        self.assertNotIn(r"\item", prev2_tex)
        with self.subTest(override="nonempty_labels", format="html"):
            self.assertIn("<ul><li><p>(a)", parsed2_html)
        with self.subTest(override="nonempty_labels", format="latex"):
            self.assertIn(r"\item (a)", parsed2_tex)


class PreservationControls(unittest.TestCase):
    """Non-regression controls that already pass on base `764e1fb` and must stay green."""

    def test_noted_fact_renders_via_sentence_markup_with_justification_and_no_period(self) -> None:
        source = (
            "Theorem 8.22 noted_demo\n"
            "  Let x ∈ ℝ × ℝ\n"
            "  By rfl, x.1 = x.1\n"
            "    := rfl\n"
            "  Note that x.2 = x.2\n"
            "    := rfl\n"
            "  Then the following hold:\n"
            "    (a) x.1 = x.1;\n"
            "    (b) x.2 = x.2\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
            source, show_justifications=True)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])

        # Both noted facts attach their justification toggle and retain x.1 / x.2 dots, with no trailing dot.
        self.assertEqual(html_page.count('<pre class="just">:= rfl</pre>'), 2)
        self.assertIn('title="x.1 = x.1"', html_page)
        self.assertIn('title="x.2 = x.2"', html_page)
        self.assertNotIn("</span>.</span>", html_page)
        self.assertIn(r"By rfl, $x .\mathrm{1} = x .\mathrm{1}$\par", tex_page)
        self.assertIn(r"Note that $x .\mathrm{2} = x .\mathrm{2}$\par", tex_page)
        self.assertNotIn(r"x .\mathrm{1}$.\par", tex_page)
        # Labelled conclusion rendered as a list in both HTML and LaTeX.
        self.assertIn("<ul><li><p>(a)", html_page)
        self.assertIn(r"\item (a) $x .\mathrm{1} = x .\mathrm{1}$;", tex_page)
        self.assertIn(r"\item (b) $x .\mathrm{2} = x .\mathrm{2}$", tex_page)

    def test_formula_internal_let_is_not_misread_as_noted_justification(self) -> None:
        # Matches Corpus/OpenAIMath/F049AppendixA.lean:65-73 without periods.
        source = (
            "Lemma inverse_relations\n"
            "  Let A be a commutative ring\n"
            "  Let h, x, y, s, α, β, T ∈ A\n"
            "  Suppose x ^ 2 + y ^ 3 = h ⋅ s and α ⋅ h + β ⋅ y = 1\n"
            "  Then let u := U(h, x, β, T)\n"
            "       let g := G(x, y, α, T)\n"
            "       let w := W(h, y, s, α, β, u, g)\n"
            "       u ^ 3 + h ⋅ (g - u ⋅ w) = x ∧ -u ^ 2 + h ⋅ w = y\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(
            source, show_justifications=True)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertNotIn('<pre class="just">', html_page)
        self.assertIn("let u := U(h, x, β, T)", html_page)
        self.assertIn("let g := G(x, y, α, T)", html_page)
        self.assertIn("let w := W(h, y, s, α, β, u, g)", html_page)
        self.assertIn(r"\mathrm{let} \, u \mathrel{:=}", tex_page)
        self.assertIn(r"\mathrm{let} \, g \mathrel{:=}", tex_page)

    def test_aligned_such_that_structure_keeps_named_labels_in_one_sentence(self) -> None:
        # Matches Almanac/Group.lean:11-19 without periods.
        source = (
            "Definition MultiplicativeGroup (group)\n"
            "  A group is a set G together with\n"
            "    a multiplication, written a * b ∈ G, for a, b ∈ G,\n"
            "    an inversion, written a⁻¹ ∈ G, for a ∈ G, and\n"
            "    an identity, written 1 ∈ G,\n"
            "  such that\n"
            "    (associativity) for all a, b, c ∈ G, (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c);\n"
            "    (identity) for all a ∈ G, 1 ⋅ a = a;\n"
            "    (inverse) for all a ∈ G, a⁻¹ ⋅ a = 1\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        for label in ("(associativity)", "(identity)", "(inverse)"):
            self.assertIn(f"<li><p>{label}", html_page)
            self.assertIn(f"\\item {label}", tex_page)

    def test_parenthesized_term_is_not_misread_as_label(self) -> None:
        source = (
            "Theorem paren_term\n"
            "  Let a ∈ ℝ\n"
            "  (a) = a\n"
        )
        html_page, html_unparsed, tex_page, tex_unparsed = _render_both(source)
        self.assertEqual(html_unparsed, [])
        self.assertEqual(tex_unparsed, [])
        self.assertNotIn("<ul>", html_page)
        self.assertNotIn(r"\item", tex_page)
        self.assertIn('title="(a) = a"', html_page)

    def test_ordinary_statement_with_projection_and_comments_parity(self) -> None:
        source = (
            "/-- Docstring keeps its period. -/\n"
            "Theorem proj_demo\n"
            "  -- Statement comment keeps its period.\n"
            "  Let x ∈ ℝ × ℝ -- Inline comment keeps its period.\n"
            "  Then x.1 = x.1\n"
            "Proof\n"
            "  -- Proof comment keeps its period.\n"
            "  Then x.1 = x.1, as desired -- Inline proof note keeps its period.\n"
            "    := rfl\n"
        )
        tb = _TreeBuilder(source)
        let_stmt = "Let x ∈ ℝ × ℝ"
        let_pos = tb.span_of(let_stmt)[0]
        times_pos = tb.span_of("×", after=let_pos)[0]
        then_stmt = "Then x.1 = x.1"
        then_pos = tb.span_of(then_stmt)[0]
        x1_left = tb.node(
            "Lean.Parser.Term.proj",
            [tb.ident("x", after=then_pos), tb.atom(".", after=then_pos),
             tb.node("fieldIdx", [tb.atom("1", after=then_pos)], "1", after=then_pos)],
            "x.1", after=then_pos,
        )
        rhs_after = tb.span_of("=", after=then_pos)[1]
        x1_right = tb.node(
            "Lean.Parser.Term.proj",
            [tb.ident("x", after=rhs_after), tb.atom(".", after=rhs_after),
             tb.node("fieldIdx", [tb.atom("1", after=rhs_after)], "1", after=rhs_after)],
            "x.1", after=rhs_after,
        )
        eq_node = tb.node(
            "«term_=_»",
            [x1_left, tb.atom("=", after=then_pos), x1_right],
            "x.1 = x.1", after=then_pos,
        )
        let_node = tb.node(
            "Arta.Preamble.letSentence",
            [tb.atom("Let", after=let_pos), tb.ident("x", after=let_pos),
             tb.atom("∈", after=let_pos), tb.atom("ℝ", after=let_pos),
             tb.atom("×", after=times_pos), tb.atom("ℝ", after=times_pos)],
            let_stmt, after=let_pos,
        )
        conc_node = tb.node(
            "Arta.Preamble.conclusion",
            [tb.atom("Then", after=then_pos), eq_node],
            then_stmt, after=then_pos,
        )
        stmt_node = tb.node(
            "Arta.Theorems.statement",
            [let_node, conc_node],
            "Let x ∈ ℝ × ℝ -- Inline comment keeps its period.\n  Then x.1 = x.1",
            after=let_pos,
        )
        proof_pos = tb.span_of("Proof")[0]
        cmd = tb.node(
            "Arta.Theorems.theorem",
            [tb.atom("Theorem"), tb.ident("proj_demo"), stmt_node,
             tb.atom("Proof", after=proof_pos), tb.atom(":=", after=proof_pos),
             tb.ident("rfl", after=proof_pos)],
            source[tb.span_of("Theorem")[0]:].rstrip(),
        )
        trees = tb.jsonl(cmd)

        preview_html, pu_h, preview_tex, pu_t = _render_both(source)
        parsed_html, au_h, parsed_tex, au_t = _render_both(source, trees=trees)
        self.assertEqual((pu_h, pu_t, au_h, au_t), ([], [], [], []))
        self.assertEqual(preview_html, parsed_html)
        self.assertEqual(preview_tex, parsed_tex)

        # Projection dot preserved; no statement period; all comment periods preserved.
        self.assertIn(r"x .\mathrm{1} = x .\mathrm{1}", parsed_tex)
        self.assertIn("Docstring keeps its period.", parsed_html)
        self.assertIn("Statement comment keeps its period.", parsed_html)
        self.assertIn("Inline comment keeps its period.", parsed_html)
        self.assertIn("Proof comment keeps its period.", parsed_html)
        self.assertIn("Inline proof note keeps its period.", parsed_html)
        self.assertIn("Docstring keeps its period.", parsed_tex)
        self.assertIn("Statement comment keeps its period.", parsed_tex)
        self.assertIn("Inline comment keeps its period.", parsed_tex)
        self.assertIn("Proof comment keeps its period.", parsed_tex)
        self.assertIn("Inline proof note keeps its period.", parsed_tex)


class RenderOrStopBarControls(unittest.TestCase):
    """The renderer stops and names the line, never exits 0, on a construct it does not handle."""

    def _assert_stops_naming_line(self, source: str, expected_line: int, *,
                                  trees: str | None = None, filename: str = "case.lean") -> None:
        line_re = rf"\bline {expected_line}\b"
        with patch("render.markup.to_mathml", side_effect=_fake_to_mathml):
            with self.assertRaisesRegex(ValueError, line_re):
                arta_render.render_text(
                    source, "case", None, frozenset(), standalone=False, latex=False,
                    show_justifications=True, source_path=Path(filename),
                )
        with self.assertRaisesRegex(ValueError, line_re):
            arta_render.render_text(
                source, "case", None, frozenset(), standalone=False, latex=True,
                show_justifications=True, source_path=Path(filename),
            )
        if trees is not None:
            with patch("render.markup.to_mathml", side_effect=_fake_to_mathml):
                with self.assertRaisesRegex(ValueError, line_re):
                    arta_render.render_text(
                        source, "case", None, frozenset(), standalone=False, trees=trees,
                        latex=False, show_justifications=True, source_path=Path(filename),
                    )
            with self.assertRaisesRegex(ValueError, line_re):
                arta_render.render_text(
                    source, "case", None, frozenset(), standalone=False, trees=trees,
                    latex=True, show_justifications=True, source_path=Path(filename),
                )

        script = Path(__file__).resolve().parent / "arta_render.py"
        stdin_done = subprocess.run(
            [sys.executable, str(script), "--stdin", "--latex", "--path", filename],
            input=source, capture_output=True, text=True, check=False, timeout=30,
        )
        self.assertNotEqual(stdin_done.returncode, 0, f"--stdin exited 0:\n{stdin_done.stdout}")
        self.assertEqual(stdin_done.stdout, "")
        self.assertRegex(stdin_done.stderr, line_re)

        with tempfile.TemporaryDirectory() as tmpdir:
            lean_file = Path(tmpdir) / filename
            lean_file.write_text(source, encoding="utf-8")
            text_done = subprocess.run(
                [sys.executable, str(script), "--text", "--latex", str(lean_file)],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertNotEqual(text_done.returncode, 0, f"--text exited 0:\n{text_done.stdout}")
            self.assertEqual(text_done.stdout, "")
            self.assertRegex(text_done.stderr, line_re)
            if trees is not None:
                trees_file = Path(tmpdir) / "case.jsonl"
                trees_file.write_text(trees, encoding="utf-8")
                trees_done = subprocess.run(
                    [sys.executable, str(script), "--trees", str(trees_file), "--latex", str(lean_file)],
                    capture_output=True, text=True, check=False, timeout=30,
                )
                self.assertNotEqual(trees_done.returncode, 0, f"--trees exited 0:\n{trees_done.stdout}")
                self.assertEqual(trees_done.stdout, "")
                self.assertRegex(trees_done.stderr, line_re)

    def test_r2_f1_noted_multiline_formula_let_stops_naming_line(self) -> None:
        # A noted fact whose formula-local `let` puts its `:=` on a line of its own.
        source = (
            "Theorem t\n"
            "  Note that let y\n"
            "              := 0\n"
            "            y = 0 := rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        tb = _TreeBuilder(source)
        note_pos = tb.span_of("Note that")[0]
        just_pos = tb.span_of(":= rfl", after=note_pos)[0]
        then_pos = tb.span_of("Then 0 = 0", after=just_pos)[0]
        proof_pos = tb.span_of("Proof")[0]
        noted_node = tb.node(
            "Arta.Preamble.notedSentence",
            [tb.atom("Note", after=note_pos), tb.atom("that", after=note_pos),
             tb.node("Arta.justification",
                     [tb.atom(":=", after=just_pos), tb.ident("rfl", after=just_pos)],
                     ":= rfl", after=just_pos)],
            "Note that let y\n              := 0\n            y = 0 := rfl", after=note_pos,
        )
        conc_node = tb.node(
            "Arta.Preamble.conclusion",
            [tb.atom("Then", after=then_pos)],
            "Then 0 = 0", after=then_pos,
        )
        stmt_node = tb.node(
            "Arta.Theorems.statement",
            [noted_node, conc_node],
            "Note that let y\n              := 0\n            y = 0 := rfl\n  Then 0 = 0",
            after=note_pos,
        )
        cmd = tb.node(
            "Arta.Theorems.theorem",
            [tb.atom("Theorem"), tb.ident("t"), stmt_node, tb.atom("Proof", after=proof_pos)],
            source.rstrip(),
        )
        self._assert_stops_naming_line(source, 2, trees=tb.jsonl(cmd), filename="r2_f1.lean")

    def test_r2_f2_comment_inside_noted_justification_stops_naming_line(self) -> None:
        # A line comment between a noted fact's `by` and its tactic.
        source = (
            "Theorem t\n"
            "  Note that 0 = 0 := by\n"
            "  -- aside\n"
            "                       rfl\n"
            "  Then 0 = 0\n"
            "Proof\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
        )
        tb = _TreeBuilder(source)
        note_pos = tb.span_of("Note that")[0]
        just_pos = tb.span_of(":= by", after=note_pos)[0]
        rfl_pos = tb.span_of("rfl", after=just_pos)[0]
        then_pos = tb.span_of("Then 0 = 0", after=rfl_pos)[0]
        proof_pos = tb.span_of("Proof")[0]
        noted_node = tb.node(
            "Arta.Preamble.notedSentence",
            [tb.atom("Note", after=note_pos), tb.atom("that", after=note_pos),
             tb.node("Arta.justification",
                     [tb.atom(":=", after=just_pos), tb.atom("by", after=just_pos),
                      tb.ident("rfl", after=rfl_pos)],
                     ":= by\n  -- aside\n                       rfl", after=just_pos)],
            "Note that 0 = 0 := by\n  -- aside\n                       rfl", after=note_pos,
        )
        conc_node = tb.node(
            "Arta.Preamble.conclusion",
            [tb.atom("Then", after=then_pos)],
            "Then 0 = 0", after=then_pos,
        )
        stmt_node = tb.node(
            "Arta.Theorems.statement",
            [noted_node, conc_node],
            "Note that 0 = 0 := by\n  -- aside\n                       rfl\n  Then 0 = 0",
            after=note_pos,
        )
        cmd = tb.node(
            "Arta.Theorems.theorem",
            [tb.atom("Theorem"), tb.ident("t"), stmt_node, tb.atom("Proof", after=proof_pos)],
            source.rstrip(),
        )
        self._assert_stops_naming_line(source, 3, trees=tb.jsonl(cmd), filename="r2_f2.lean")

        # Deeper `:= by` interrupted by a comment stops too.
        deeper_comment = (
            "Theorem t\n"
            "  Note that 0 = 0\n"
            "    := by\n"
            "  -- aside\n"
            "      rfl\n"
            "  Then 0 = 0\n"
        )
        self._assert_stops_naming_line(deeper_comment, 4, filename="r2_f2_deeper.lean")

        # Leading block comment on a noted justification row stops too.
        leading_block = (
            "Theorem t\n"
            "  Note that 0 = 0\n"
            "  /- aside -/ := rfl\n"
            "  Then 0 = 0\n"
        )
        self._assert_stops_naming_line(leading_block, 3, filename="r2_f2_block.lean")

    def test_r2_f3_wrapped_quoted_and_plural_binders_stop_naming_line(self) -> None:
        # A quoted binder on a wrapped line (both preview and Lean trees).
        quoted = (
            "Throughout, let F be a field\n"
            "  and «x'» ∈ F\n"
        )
        tb = _TreeBuilder(quoted)
        be_pos = tb.span_of("F be a field")[0]
        noun_be = tb.node(
            "Arta.NounBinders.nounBe",
            [tb.ident("F", after=be_pos), tb.atom("be", after=be_pos),
             tb.atom("a", after=be_pos), tb.atom("field", after=be_pos)],
            "F be a field", after=be_pos,
        )
        cmd = tb.node(
            "Arta.Standing.throughout",
            [tb.atom("Throughout"), tb.atom(","), tb.atom("let"), noun_be],
            quoted.rstrip(),
        )
        self._assert_stops_naming_line(quoted, 2, trees=tb.jsonl(cmd), filename="r2_f3_quoted.lean")

        # Plural binders on a wrapped line.
        plural_wrapped = (
            "Throughout, let F be a field\n"
            "  and V' and W' be vector spaces over F\n"
        )
        self._assert_stops_naming_line(plural_wrapped, 2, filename="r2_f3_plural.lean")

        # Single-line variants of quoted and plural binders in standing preambles stop too.
        self._assert_stops_naming_line(
            "Throughout, let F be a field and «x'» ∈ F\n", 1, filename="r2_f3_quoted_1l.lean")
        self._assert_stops_naming_line(
            "Throughout, let F be a field and V' and W' be vector spaces over F\n", 1,
            filename="r2_f3_plural_1l.lean")
        self._assert_stops_naming_line(
            "Throughout, let V' and W' be vector spaces over F\n", 1,
            filename="r2_f3_standing_plural.lean")

    def test_unhandled_statement_constructs_stop_naming_line(self) -> None:
        # Constructs outside the shapes scripts/render handles must never exit 0 silently.
        cases = (
            (
                "formula_have_with_proof",
                "Theorem t\n"
                "  Then have h : 0 = 0 := rfl\n"
                "       0 = 0\n"
                "Proof\n"
                "  Then 0 = 0, as desired\n"
                "    := rfl\n",
                2,
            ),
            (
                "draft_noted_without_justification",
                "Theorem t\n"
                "  Note that 0 = 0\n"
                "  Then 0 = 0\n",
                2,
            ),
            (
                "draft_by_without_justification",
                "Theorem t\n"
                "  By rfl, 0 = 0\n"
                "  Then 0 = 0\n",
                2,
            ),
            (
                "multiline_formula_let_assign",
                "Theorem t\n"
                "  Then let y\n"
                "         := 0\n"
                "       y = 0\n",
                3,
            ),
            (
                "formula_let_by_tactic",
                "Theorem t\n"
                "  Then let y := by\n"
                "         exact 0\n"
                "       y = 0\n",
                2,
            ),
            (
                "untyped_binder_after_be_and",
                "Throughout, let F be a field and x\n",
                1,
            ),
            (
                "custom_binder_relation_after_be_and",
                "Throughout, let F be a field and x ∼ y\n",
                1,
            ),
            (
                "quoted_ident_in_theorem_statement",
                "Theorem t\n"
                "  Let «x'» ∈ ℝ\n"
                "  Then «x'» = «x'»\n",
                2,
            ),
            (
                "misaligned_such_that_after_let",
                "Theorem t\n"
                "  Let x ∈ ℝ\n"
                "  such that x = 0\n"
                "  Then x = 0\n",
                3,
            ),
        )
        for name, source, expected_line in cases:
            with self.subTest(case=name):
                self._assert_stops_naming_line(source, expected_line, filename=f"{name}.lean")


if __name__ == "__main__":
    unittest.main()
