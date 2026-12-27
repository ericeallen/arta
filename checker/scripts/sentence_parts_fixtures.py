"""Documented fixtures for `ArtaReader.Certify.SentenceParts`.

Covers:
- All 26 proof-sentence forms with no instance in the 40 shipped books first compared.
- All 7 proof-sentence form families where `Certify/Tokens.lean` hides or merges
  mathematics into `.phrase`, `.hole`, or `.dropped`.

Every expected formula, binder, phrase, and citation is written here as a literal string
derived directly from each form's documentation in `checker/ArtaReader/`, never copied
from writer output.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Final


@dataclass(frozen=True)
class SentenceExpectation:
    """Literal expected parts for one proof sentence, from its form's documentation."""

    case_id: str
    form: str
    doc_ref: str
    source_lines: tuple[str, ...]
    expected_formulas: tuple[tuple[str, str], ...]  # (literal_text, role)
    expected_binders: tuple[str, ...] = ()
    expected_phrases: tuple[str, ...] = ()
    expected_citations: tuple[str, ...] = ()
    forbidden_formulas: tuple[str, ...] = ()
    expected_inner_forms: tuple[str, ...] = ()
    frame_only: bool = False
    has_nested_block: bool = False
    expected_child_count: int = 0
    needs_elab: bool = False
    theorem_source: str | None = None
    # Extra trailing lines needed only to keep the proof block syntactically valid
    # (e.g. a sentence after a frame-only `(a)` line).
    trailing_lines: tuple[str, ...] = ()


UNSHIPPED_26_FORMS: Final[tuple[str, ...]] = (
    "Arta.caseHeading",
    "Arta.completesImplication",
    "Arta.computationSentence",
    "Arta.contradictsSentence",
    "Arta.defineApplied",
    "Arta.defineByMove",
    "Arta.defineBySentence",
    "Arta.definePropertiesBlock",
    "Arta.desiredFollows",
    "Arta.eachCaseSentence",
    "Arta.eachDefine",
    "Arta.existSentence",
    "Arta.ifBinding",
    "Arta.implicationsShown",
    "Arta.inversionSentence",
    "Arta.partSentence",
    "Arta.remainsSentence",
    "Arta.similarlySentence",
    "Arta.simultaneousInduction",
    "Arta.sizeInductionSentence",
    "Arta.statedMotive",
    "Arta.toSentence",
    "Arta.unfoldingCasesSentence",
    "Arta.weShow",
    "Arta.wlogSentence",
    "Arta.wordPartSentence",
)


# Fixtures for all 26 sentence forms with no instance in the 40 shipped books first compared.
UNSHIPPED_26_FIXTURES: Final[tuple[SentenceExpectation, ...]] = (
    # 1. Arta.caseHeading (Structure.lean:4278-4290)
    SentenceExpectation(
        case_id="caseHeading_base_case",
        form="Arta.caseHeading",
        doc_ref="ArtaReader/Structure.lean:4278-4290",
        source_lines=(
            "Proof of the base case",
            "  Then 0 = 0 := rfl",
        ),
        expected_formulas=(),
        expected_binders=(),
        expected_phrases=("Proof of", "the base case"),
        forbidden_formulas=("the base case", "base case"),
        has_nested_block=True,
        expected_child_count=1,
    ),
    # 2. Arta.completesImplication (Structure.lean:4385-4389)
    SentenceExpectation(
        case_id="completesImplication_a_implies_b",
        form="Arta.completesImplication",
        doc_ref="ArtaReader/Structure.lean:4385-4389",
        source_lines=(
            "This completes the proof that (a) implies (b)",
        ),
        expected_formulas=(),
        expected_phrases=("This completes the proof", "that", "(a)", "implies", "(b)"),
    ),
    # 3. Arta.computationSentence (Structure.lean:2307-2321)
    SentenceExpectation(
        case_id="computationSentence_fx",
        form="Arta.computationSentence",
        doc_ref="ArtaReader/Structure.lean:2307-2321",
        source_lines=(
            "We consider how f x was computed",
        ),
        expected_formulas=(("f x", "value"),),
        expected_phrases=("We consider how", "was computed"),
    ),
    # 4. Arta.contradictsSentence (Words.lean:319-324)
    SentenceExpectation(
        case_id="contradictsSentence_h_and_k",
        form="Arta.contradictsSentence",
        doc_ref="ArtaReader/Words.lean:319-324",
        source_lines=(
            "This contradicts h and k",
        ),
        expected_formulas=(),
        expected_citations=("h", "k"),
        expected_phrases=("This contradicts", "and"),
    ),
    # 5. Arta.defineApplied (ForEach.lean:104-107)
    SentenceExpectation(
        case_id="defineApplied_wk",
        form="Arta.defineApplied",
        doc_ref="ArtaReader/ForEach.lean:104-107",
        source_lines=(
            "Define w k = k + 1",
        ),
        expected_formulas=(("k + 1", "statement"),),
        expected_binders=("w", "k"),
        expected_phrases=("Define", "="),
    ),
    # 6. Arta.defineByMove (Formulas.lean:31-34)
    SentenceExpectation(
        case_id="defineByMove_by_h",
        form="Arta.generalSentence",
        doc_ref="ArtaReader/Formulas.lean:31-34",
        source_lines=(
            "By h, define f : ℕ → ℕ by f n = n + 1 := j",
        ),
        expected_formulas=(
            ("ℕ → ℕ", "type"),
            ("f n = n + 1", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("f",),
        expected_citations=("h",),
        expected_phrases=("By", ",", "define", ":", "by", ":="),
        expected_inner_forms=("Arta.defineByMove",),
    ),
    # 7. Arta.defineBySentence (Formulas.lean:21-29)
    SentenceExpectation(
        case_id="defineBySentence_with_just",
        form="Arta.defineBySentence",
        doc_ref="ArtaReader/Formulas.lean:21-29",
        source_lines=(
            "Define f : ℕ → ℕ by f n = n + 1 := j",
        ),
        expected_formulas=(
            ("ℕ → ℕ", "type"),
            ("f n = n + 1", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("f",),
        expected_phrases=("Define", ":", "by", ":="),
    ),
    # 8. Arta.definePropertiesBlock (Properties.lean:21-25)
    SentenceExpectation(
        case_id="definePropertiesBlock_unique_mem",
        form="Arta.definePropertiesBlock",
        doc_ref="ArtaReader/Properties.lean:21-25",
        source_lines=(
            "Define x to be the unique y ∈ S such that y = a",
            "  Then a = a := rfl",
        ),
        expected_formulas=(
            ("S", "value"),
            ("y = a", "statement"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("Define", "to", "be", "the", "unique", "∈", "such that"),
        has_nested_block=True,
        expected_child_count=1,
    ),
    # 9. Arta.desiredFollows (Structure.lean:4059-4065)
    SentenceExpectation(
        case_id="desiredFollows_from_h_and_k",
        form="Arta.desiredFollows",
        doc_ref="ArtaReader/Structure.lean:4059-4065",
        source_lines=(
            "The desired result follows from h and k := j",
        ),
        expected_formulas=(("j", "justification"),),
        expected_citations=("h", "k"),
        expected_phrases=("The desired result follows", "from", "and", ":="),
    ),
    # 10. Arta.eachCaseSentence (Structure.lean:4088-4100) — inline, named cases, and block
    SentenceExpectation(
        case_id="eachCaseSentence_inline",
        form="Arta.eachCaseSentence",
        doc_ref="ArtaReader/Structure.lean:4088-4100",
        source_lines=(
            "In each case, we have x = x := rfl",
        ),
        expected_formulas=(
            ("x = x", "statement"),
            ("rfl", "justification"),
        ),
        expected_phrases=("In each case", ",", ":="),
    ),
    SentenceExpectation(
        case_id="eachCaseSentence_remaining",
        form="Arta.eachCaseSentence",
        doc_ref="ArtaReader/Structure.lean:4088-4100",
        source_lines=(
            "In each remaining case, we have x = x := rfl",
        ),
        expected_formulas=(
            ("x = x", "statement"),
            ("rfl", "justification"),
        ),
        expected_phrases=("In each remaining case", ",", ":="),
    ),
    SentenceExpectation(
        case_id="eachCaseSentence_named_cases",
        form="Arta.eachCaseSentence",
        doc_ref="ArtaReader/Structure.lean:4090-4100",
        source_lines=(
            "In the cases p and q, we have x = x := rfl",
        ),
        expected_formulas=(
            ("p", "value"),
            ("q", "value"),
            ("x = x", "statement"),
            ("rfl", "justification"),
        ),
        expected_phrases=("In the cases", "and", ",", ":="),
    ),
    SentenceExpectation(
        case_id="eachCaseSentence_block",
        form="Arta.eachCaseSentence",
        doc_ref="ArtaReader/Structure.lean:4099-4100",
        source_lines=(
            "In each case,",
            "  Suppose p",
            "  Then x = x := rfl",
        ),
        expected_formulas=(),
        expected_phrases=("In each case", ","),
        has_nested_block=True,
        expected_child_count=2,
    ),
    # 11. Arta.eachDefine (ForEach.lean:94-102)
    SentenceExpectation(
        case_id="eachDefine_typed",
        form="Arta.eachDefine",
        doc_ref="ArtaReader/ForEach.lean:94-102",
        source_lines=(
            "For each k : Fin m, define w k = k + 1",
        ),
        expected_formulas=(
            ("Fin m", "type"),
            ("k + 1", "statement"),
        ),
        expected_binders=("k", "w", "k"),
        expected_phrases=("For", "each", ":", ",", "define", "="),
    ),
    SentenceExpectation(
        case_id="eachDefine_mem",
        form="Arta.eachDefine",
        doc_ref="ArtaReader/ForEach.lean:98-102",
        source_lines=(
            "For each k ∈ S, define w k = k + 1",
        ),
        expected_formulas=(
            ("S", "value"),
            ("k + 1", "statement"),
        ),
        expected_binders=("k", "w", "k"),
        expected_phrases=("For", "each", "∈", ",", "define", "="),
    ),
    # 12. Arta.existSentence (Structure.lean:5572-5579)
    SentenceExpectation(
        case_id="existSentence_xy",
        form="Arta.existSentence",
        doc_ref="ArtaReader/Structure.lean:5572-5579",
        source_lines=(
            "There exist x, y such that x = y := j",
        ),
        expected_formulas=(
            ("x = y", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("There exist", ",", "such that", ":="),
    ),
    # 13. Arta.ifBinding (Words.lean:369-376)
    SentenceExpectation(
        case_id="ifBinding_typed",
        form="Arta.ifBinding",
        doc_ref="ArtaReader/Words.lean:369-376",
        source_lines=(
            "If x, y : ℕ, then x + y = y + x := j",
        ),
        expected_formulas=(
            ("ℕ", "type"),
            ("x + y = y + x", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("If", ",", ":", ", then", ":="),
    ),
    SentenceExpectation(
        case_id="ifBinding_mem_such_that",
        form="Arta.ifBinding",
        doc_ref="ArtaReader/Words.lean:370-376",
        source_lines=(
            "If x ∈ S such that x > 0, then x ≠ 0 := j",
        ),
        expected_formulas=(
            ("S", "value"),
            ("x > 0", "statement"),
            ("x ≠ 0", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x",),
        expected_phrases=("If", "∈", "such that", ", then", ":="),
    ),
    SentenceExpectation(
        case_id="ifBinding_bare_such_that",
        form="Arta.ifBinding",
        doc_ref="ArtaReader/Words.lean:371-376",
        source_lines=(
            "If x such that x = 0, then x + 1 = 1 := j",
        ),
        expected_formulas=(
            ("x = 0", "statement"),
            ("x + 1 = 1", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x",),
        expected_phrases=("If", "such that", ", then", ":="),
    ),
    SentenceExpectation(
        case_id="ifBinding_multi_group",
        form="Arta.ifBinding",
        doc_ref="ArtaReader/Words.lean:372-376",
        source_lines=(
            "If x ∈ S and y > 0, then x + y > 0 := j",
        ),
        expected_formulas=(
            ("S", "value"),
            ("0", "value"),
            ("x + y > 0", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("If", "∈", "and", ">", ", then", ":="),
    ),
    # 14. Arta.implicationsShown (Structure.lean:4398-4408)
    SentenceExpectation(
        case_id="implicationsShown_completing",
        form="Arta.implicationsShown",
        doc_ref="ArtaReader/Structure.lean:4398-4408",
        source_lines=(
            "We have shown that (a) ⇒ (b) ⇒ (c) ⇒ (a), completing the proof",
        ),
        expected_formulas=(),
        expected_phrases=("We have shown that", "(a)", "⇒", "(b)", "(c)", ", completing the proof"),
    ),
    SentenceExpectation(
        case_id="implicationsShown_equivalent",
        form="Arta.implicationsShown",
        doc_ref="ArtaReader/Structure.lean:4398-4408",
        source_lines=(
            "We have shown that (a) ⇒ (b) ⇒ (a), which shows that (a) and (b) are equivalent",
        ),
        expected_formulas=(),
        expected_phrases=("We have shown that", "(a)", "⇒", "(b)", ", which shows that"),
    ),
    # 15. Arta.inversionSentence (Structure.lean:2212-2222)
    SentenceExpectation(
        case_id="inversionSentence_h",
        form="Arta.inversionSentence",
        doc_ref="ArtaReader/Structure.lean:2212-2222",
        source_lines=(
            "We consider how h was derived",
        ),
        expected_formulas=(("h", "value"),),
        expected_phrases=("We consider how was derived",),
    ),
    # 16. Arta.partSentence (Structure.lean:5715-5723) — standalone frame & inline
    SentenceExpectation(
        case_id="partSentence_standalone",
        form="Arta.partSentence",
        doc_ref="ArtaReader/Structure.lean:5715-5723",
        source_lines=("(a)",),
        trailing_lines=("Then 0 = 0 := rfl",),
        expected_formulas=(),
        expected_phrases=("(a)",),
        frame_only=True,
    ),
    SentenceExpectation(
        case_id="partSentence_inline",
        form="Arta.partSentence",
        doc_ref="ArtaReader/Structure.lean:5721-5723",
        source_lines=(
            "(a) First suppose p",
        ),
        expected_formulas=(("p", "statement"),),
        expected_phrases=("(a)", "First suppose"),
        expected_inner_forms=("Arta.firstSuppose",),
    ),
    # 17. Arta.remainsSentence (Structure.lean:4787-4789)
    SentenceExpectation(
        case_id="remainsSentence_show_that",
        form="Arta.remainsSentence",
        doc_ref="ArtaReader/Structure.lean:4787-4789",
        source_lines=(
            "It remains to show that p",
        ),
        expected_formulas=(("p", "statement"),),
        expected_phrases=("It remains to show", "that"),
    ),
    # 18. Arta.similarlySentence (Similarly.lean:54-65)
    SentenceExpectation(
        case_id="similarlySentence_plain",
        form="Arta.similarlySentence",
        doc_ref="ArtaReader/Similarly.lean:54-65",
        source_lines=(
            "Similarly, b = b",
        ),
        expected_formulas=(("b = b", "statement"),),
        expected_phrases=("Similarly", ","),
    ),
    SentenceExpectation(
        case_id="similarlySentence_substitution",
        form="Arta.similarlySentence",
        doc_ref="ArtaReader/Similarly.lean:56-65",
        source_lines=(
            "Similarly with g, v for f, u, g v = v",
        ),
        expected_formulas=(
            ("g", "value"),
            ("v", "value"),
            ("g v = v", "statement"),
        ),
        expected_binders=("f", "u"),
        expected_phrases=("Similarly", "with", "for", ","),
    ),
    SentenceExpectation(
        case_id="similarlySentence_as_in",
        form="Arta.similarlySentence",
        doc_ref="ArtaReader/Similarly.lean:56-65",
        source_lines=(
            "As in (A), b = b",
        ),
        expected_formulas=(("b = b", "statement"),),
        expected_phrases=("As in", "(A)", ","),
    ),
    SentenceExpectation(
        case_id="similarlySentence_symmetry",
        form="Arta.similarlySentence",
        doc_ref="ArtaReader/Similarly.lean:58-65",
        source_lines=(
            "By symmetry, b = a",
        ),
        expected_formulas=(("b = a", "statement"),),
        expected_phrases=("By symmetry", ","),
    ),
    SentenceExpectation(
        case_id="similarlySentence_argument_for",
        form="Arta.similarlySentence",
        doc_ref="ArtaReader/Similarly.lean:57-65",
        source_lines=(
            "By the argument for 6.3, b = b",
        ),
        expected_formulas=(("b = b", "statement"),),
        expected_phrases=("By the argument for", "6.3", ","),
    ),
    # 19. Arta.simultaneousInduction (Structure.lean:2649-2675)
    SentenceExpectation(
        case_id="simultaneousInduction_var",
        form="Arta.simultaneousInduction",
        doc_ref="ArtaReader/Structure.lean:2649-2675",
        source_lines=(
            "We prove the following simultaneously, by induction on h:",
            "  (a) P",
            "  (b) Q",
        ),
        expected_formulas=(
            ("P", "statement"),
            ("Q", "statement"),
        ),
        expected_binders=("h",),
        expected_phrases=(
            "We prove the following simultaneously, by induction on",
            ":",
            "(a)",
            "(b)",
        ),
    ),
    SentenceExpectation(
        case_id="simultaneousInduction_derivations",
        form="Arta.simultaneousInduction",
        doc_ref="ArtaReader/Structure.lean:2659-2675",
        source_lines=(
            "We prove the following simultaneously, by induction on the derivations of Ev n and Od n:",
            "  (a) P",
            "  (b) Q",
        ),
        expected_formulas=(
            ("Ev n", "judgment"),
            ("Od n", "judgment"),
            ("P", "statement"),
            ("Q", "statement"),
        ),
        expected_phrases=(
            "We prove the following simultaneously, by induction on",
            "the derivations of",
            "and",
            ":",
            "(a)",
            "(b)",
        ),
    ),
    # 20. Arta.sizeInductionSentence (Structure.lean:2110-2116)
    SentenceExpectation(
        case_id="sizeInductionSentence_plain",
        form="Arta.sizeInductionSentence",
        doc_ref="ArtaReader/Structure.lean:2110-2116",
        source_lines=(
            "We use strong induction on the size of x",
        ),
        expected_formulas=(("x", "value"),),
        expected_phrases=("We use strong induction on the size of",),
    ),
    SentenceExpectation(
        case_id="sizeInductionSentence_named_and_gen",
        form="Arta.sizeInductionSentence",
        doc_ref="ArtaReader/Structure.lean:2110-2121",
        source_lines=(
            "We use induction on the size n of x, for every y",
        ),
        expected_formulas=(("x", "value"),),
        expected_binders=("n", "y"),
        expected_phrases=("We use induction on the size of", ", for every"),
    ),
    # 21. Arta.statedMotive (Structure.lean:3769-3782) — the binder is `k`, not `"for"`
    SentenceExpectation(
        case_id="statedMotive_k_a_to_b",
        form="Arta.statedMotive",
        doc_ref="ArtaReader/Structure.lean:3769-3782",
        source_lines=(
            "We use induction on k, proving P for k = a, …, b",
        ),
        expected_formulas=(
            ("P", "statement"),
            ("a", "value"),
            ("b", "value"),
        ),
        expected_binders=("k", "k"),
        expected_phrases=("We use induction on", ", proving", "for", "=", ",", "…"),
        forbidden_formulas=("for",),
    ),
    # 22. Arta.toSentence (Structure.lean:5875-5886)
    SentenceExpectation(
        case_id="toSentence_prove_that",
        form="Arta.toSentence",
        doc_ref="ArtaReader/Structure.lean:5875-5886",
        source_lines=(
            "To prove that p, suppose q",
        ),
        expected_formulas=(
            ("p", "statement"),
            ("q", "statement"),
        ),
        expected_phrases=("To prove that", ",", "suppose"),
        expected_inner_forms=("Arta.supposeSentence",),
    ),
    SentenceExpectation(
        case_id="toSentence_uniqueness",
        form="Arta.toSentence",
        doc_ref="ArtaReader/Structure.lean:5878-5886",
        source_lines=(
            "To prove uniqueness, suppose q",
        ),
        expected_formulas=(("q", "statement"),),
        expected_phrases=("To prove uniqueness", ",", "suppose"),
        expected_inner_forms=("Arta.supposeSentence",),
    ),
    SentenceExpectation(
        case_id="toSentence_other_direction",
        form="Arta.toSentence",
        doc_ref="ArtaReader/Structure.lean:5879-5886",
        source_lines=(
            "To prove the other direction, suppose q",
        ),
        expected_formulas=(("q", "statement"),),
        expected_phrases=("To prove the other direction", ",", "suppose"),
        expected_inner_forms=("Arta.supposeSentence",),
    ),
    SentenceExpectation(
        case_id="toSentence_do_this",
        form="Arta.toSentence",
        doc_ref="ArtaReader/Structure.lean:5883-5886",
        source_lines=(
            "To do this, we have x = x := rfl",
        ),
        expected_formulas=(
            ("x = x", "statement"),
            ("rfl", "justification"),
        ),
        expected_phrases=("To do this", ",", ":="),
    ),
    # 23. Arta.unfoldingCasesSentence (Structure.lean:3166-3176)
    SentenceExpectation(
        case_id="unfoldingCasesSentence_in_h_and_goal",
        form="Arta.unfoldingCasesSentence",
        doc_ref="ArtaReader/Structure.lean:3166-3176",
        source_lines=(
            "Unfolding f and g in h and the goal, we consider the cases of e",
        ),
        expected_formulas=(("e", "value"),),
        expected_citations=("f", "g", "h"),
        expected_phrases=("Unfolding", "and", "in", "the goal", ",", "we consider the cases of"),
    ),
    # 24. Arta.weShow (Structure.lean:4782-4783)
    SentenceExpectation(
        case_id="weShow_that_p",
        form="Arta.weShow",
        doc_ref="ArtaReader/Structure.lean:4782-4783",
        source_lines=(
            "We need to show that p",
        ),
        expected_formulas=(("p", "statement"),),
        expected_phrases=("We need to show", "that"),
    ),
    # 25. Arta.wlogSentence (Structure.lean:940-945)
    SentenceExpectation(
        case_id="wlogSentence_a_le_b",
        form="Arta.wlogSentence",
        doc_ref="ArtaReader/Structure.lean:940-945",
        source_lines=(
            "Without loss of generality, suppose a ≤ b := j",
        ),
        expected_formulas=(
            ("a ≤ b", "statement"),
            ("j", "justification"),
        ),
        expected_phrases=("Without loss of generality, suppose", ":="),
    ),
    # 26. Arta.wordPartSentence (Structure.lean:5845-5850) — requires declared statement label in env
    SentenceExpectation(
        case_id="wordPartSentence_closed_under_addition",
        form="Arta.wordPartSentence",
        doc_ref="ArtaReader/Structure.lean:5845-5850",
        source_lines=(
            "(closed under addition) First suppose 0 = 0",
        ),
        expected_formulas=(("0 = 0", "statement"),),
        expected_phrases=("(closed under addition)", "First suppose"),
        expected_inner_forms=("Arta.firstSuppose",),
        needs_elab=True,
        theorem_source=(
            "import ArtaReader\n\n"
            "namespace WordPartFixture\n\n"
            "Theorem word_part_example\n"
            "  Let a, b ∈ ℕ\n"
            "  Then (closed under addition) (0 = 0 ↔ 0 = 0), and (closed under zero) 0 = 0\n"
            "Proof\n"
            "  (closed under addition) First suppose 0 = 0\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
            "  Conversely, suppose 0 = 0\n"
            "  Then 0 = 0, as desired\n"
            "    := rfl\n"
            "  (closed under zero) Then 0 = 0, as desired\n"
            "    := rfl\n\n"
            "end WordPartFixture\n"
        ),
    ),
)


# Dedicated fixtures for the 7 proof-sentence form families where `Certify/Tokens.lean`
# hides or drops mathematical syntax in `.phrase`, `.hole`, or `.dropped`.
TOKEN_HIDDEN_7_FIXTURES: Final[tuple[SentenceExpectation, ...]] = (
    # Hidden 1: eachDefine / defineApplied (Tokens.lean:1754-1759)
    SentenceExpectation(
        case_id="hidden1_eachDefine_multi_param",
        form="Arta.eachDefine",
        doc_ref="ArtaReader/ForEach.lean:94-102",
        source_lines=(
            "For each i and j, define a i j = i + j",
        ),
        expected_formulas=(("i + j", "statement"),),
        expected_binders=("i", "j", "a", "i", "j"),
        expected_phrases=("For", "each", "and", ",", "define", "="),
    ),
    SentenceExpectation(
        case_id="hidden1_defineApplied_multi_param",
        form="Arta.defineApplied",
        doc_ref="ArtaReader/ForEach.lean:104-107",
        source_lines=(
            "Define a i j = i + j",
        ),
        expected_formulas=(("i + j", "statement"),),
        expected_binders=("a", "i", "j"),
        expected_phrases=("Define", "="),
    ),
    # Hidden 2: eachChoose (Tokens.lean:1760-1778; Ch4:35192 dropped parameter `i`)
    SentenceExpectation(
        case_id="hidden2_eachChoose_mem",
        form="Arta.eachChoose",
        doc_ref="ArtaReader/ForEach.lean:162-171",
        source_lines=(
            "For each i, choose A i ∈ S such that A i = 0 := j",
        ),
        expected_formulas=(
            ("S", "value"),
            ("A i = 0", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("i", "A", "i"),
        expected_phrases=("For each", ",", "choose", "∈", "such that", ":="),
    ),
    SentenceExpectation(
        case_id="hidden2_eachChoose_typed_index_and_domain",
        form="Arta.eachChoose",
        doc_ref="ArtaReader/ForEach.lean:162-171",
        source_lines=(
            "For each k : Fin m, choose x k : ℕ such that x k = k := j",
        ),
        expected_formulas=(
            ("Fin m", "type"),
            ("ℕ", "type"),
            ("x k = k", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("k", "x", "k"),
        expected_phrases=("For each", ":", ",", "choose", ":", "such that", ":="),
    ),
    # Hidden 3: definePropertiesSentence / definePropertiesBlock (Tokens.lean:1735-1748)
    SentenceExpectation(
        case_id="hidden3_definePropertiesSentence_mem",
        form="Arta.definePropertiesSentence",
        doc_ref="ArtaReader/Properties.lean:17-20",
        source_lines=(
            "Define x to be the unique y ∈ T such that y = a := j",
        ),
        expected_formulas=(
            ("T", "value"),
            ("y = a", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("Define", "to", "be", "the", "unique", "∈", "such that", ":="),
    ),
    SentenceExpectation(
        case_id="hidden3_definePropertiesSentence_typed",
        form="Arta.definePropertiesSentence",
        doc_ref="ArtaReader/Properties.lean:17-20",
        source_lines=(
            "Define x to be the unique y : ℕ such that y = a := j",
        ),
        expected_formulas=(
            ("ℕ", "type"),
            ("y = a", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("Define", "to", "be", "the", "unique", ":", "such that", ":="),
    ),
    # Hidden 4: sizeInductionSentence (Tokens.lean:1345-1353)
    SentenceExpectation(
        case_id="hidden4_sizeInductionSentence_expr",
        form="Arta.sizeInductionSentence",
        doc_ref="ArtaReader/Structure.lean:2110-2116",
        source_lines=(
            "We use strong induction on the size n of t",
        ),
        expected_formulas=(("t", "value"),),
        expected_binders=("n",),
        expected_phrases=("We use strong induction on the size of",),
    ),
    # Hidden 5: caseSentence / eachCaseSentence / caseHeading (Tokens.lean:1451-1479, 1495-1511)
    SentenceExpectation(
        case_id="hidden5_caseSentence_multi_patterns_and_where",
        form="Arta.caseSentence",
        doc_ref="ArtaReader/Structure.lean:3435-3476",
        source_lines=(
            "Case p, q, where r and s",
            "  Then 0 = 0 := rfl",
        ),
        expected_formulas=(
            ("p", "value"),
            ("q", "value"),
            ("r", "type"),
            ("s", "type"),
        ),
        expected_phrases=("Case", ",", ", where", "and"),
        has_nested_block=True,
        expected_child_count=1,
    ),
    SentenceExpectation(
        case_id="hidden5_caseSentence_where_caseBinding",
        form="Arta.caseSentence",
        doc_ref="ArtaReader/Structure.lean:3481-3510",
        source_lines=(
            "Case succ n, where a, b ∈ S such that a = b",
            "  Then 0 = 0 := rfl",
        ),
        expected_formulas=(
            ("succ n", "value"),
            ("S", "value"),
            ("a = b", "type"),
        ),
        expected_binders=("a", "b"),
        expected_phrases=("Case", ", where", "such that"),
        has_nested_block=True,
        expected_child_count=1,
    ),
    # Hidden 6: multi-group Choose & multi-group `, for every` (Tokens.lean:845-876, 1170-1212)
    SentenceExpectation(
        case_id="hidden6_choose_multi_group",
        form="Arta.chooseSentence",
        doc_ref="ArtaReader/Structure.lean:5525",
        source_lines=(
            "Choose x ∈ A and y : ℕ such that x = y := j",
        ),
        expected_formulas=(
            ("A", "value"),
            ("ℕ", "type"),
            ("x = y", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("Choose", "∈", "and", ":", "such that", ":="),
    ),
    SentenceExpectation(
        case_id="hidden6_exist_multi_group",
        form="Arta.existSentence",
        doc_ref="ArtaReader/Structure.lean:5572-5579",
        source_lines=(
            "There exist x ∈ A and y : ℕ such that x = y := j",
        ),
        expected_formulas=(
            ("A", "value"),
            ("ℕ", "type"),
            ("x = y", "statement"),
            ("j", "justification"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("There exist", "∈", "and", ":", "such that", ":="),
    ),
    SentenceExpectation(
        case_id="hidden6_generalizing_multi_group",
        form="Arta.inductionSentence",
        doc_ref="ArtaReader/Structure.lean:1082-1096",
        source_lines=(
            "We use induction on n, for every x ∈ A and y : ℕ such that x = y",
        ),
        expected_formulas=(
            ("n", "value"),
            ("A", "value"),
            ("ℕ", "type"),
            ("x = y", "statement"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("We use induction on", ", for every", "∈", "and", ":", "such that"),
    ),
    # Hidden 7: multi-group Let & multi-supposition Suppose (+ Suppose not + inductionClause)
    SentenceExpectation(
        case_id="hidden7_let_multi_group",
        form="Arta.letSentence",
        doc_ref="ArtaReader/Structure.lean:105",
        source_lines=(
            "Let x ∈ A and y : ℕ",
        ),
        expected_formulas=(
            ("A", "value"),
            ("ℕ", "value"),
        ),
        expected_binders=("x", "y"),
        expected_phrases=("Let", "∈", "and", ":"),
    ),
    SentenceExpectation(
        case_id="hidden7_suppose_multi_supposition",
        form="Arta.supposeSentence",
        doc_ref="ArtaReader/Structure.lean:691-696",
        source_lines=(
            "Suppose x ≤ 3, y ≤ 2, and x + y = 5",
        ),
        expected_formulas=(
            ("x ≤ 3", "statement"),
            ("y ≤ 2", "statement"),
            ("x + y = 5", "statement"),
        ),
        expected_phrases=("Suppose", ",", ", and"),
    ),
    SentenceExpectation(
        case_id="hidden7_suppose_not",
        form="Arta.supposeSentence",
        doc_ref="ArtaReader/Structure.lean:685-696",
        source_lines=(
            "Suppose not",
        ),
        expected_formulas=(),
        expected_phrases=("Suppose not",),
        forbidden_formulas=("not",),
    ),
    SentenceExpectation(
        case_id="hidden7_suppose_induction_clause",
        form="Arta.supposeSentence",
        doc_ref="ArtaReader/Structure.lean:683-696",
        source_lines=(
            "Now suppose n > 1, and the desired result holds for all smaller values of ℓ",
        ),
        expected_formulas=(
            ("n > 1", "statement"),
            ("ℓ", "value"),
        ),
        expected_phrases=(
            "Now",
            "suppose",
            ", and the desired result holds for",
            "all smaller values of",
        ),
    ),
)
