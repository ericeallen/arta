"""Generated justification guard around quotations inside constructors, projections and applications.

Every case pins v0.4.0's verdict (`v040_status`) and compares the candidate live against a built
v0.4.0 checker. It combines the 95 hand-built guard cases with the 216-cell generated grid
(2 roles x 3 positions x 6 wrappers x 3 spellings x 2 stated modes = 311 total cases). Each case
is written once, in v0.4.0's dotted statement spelling, which the baseline checks; the candidate
checks the period-free v0.4.2 spelling that the repository's period remover derives from it,
with byte-identical proofs (`candidate_spelling`). Any status
difference not on the exact approved list (`APPROVED_DIFFS`: derived from the measuring run of
the v0.4.2 checker at 47e649c, each difference reviewed — cases 42, 43, 94, 95 plus
the 10 Class (i) and 6 Class (ii) stricter refusals, each listed by name) fails. Never approves a
`defective -> accepted` difference. Refuses to run without a baseline v0.4.0 checker.

Run as unittest (requires ARTA_BASELINE_CHECKER pointing to a built v0.4.0 arta-lean binary):
    ARTA_BASELINE_CHECKER=/path/to/v0.4.0/checker/arta-lean \\
      python3 -m unittest -v scripts.test_justification_guard

Run live differential comparison from CLI:
    python3 -m scripts.test_justification_guard --compare /path/to/v0.4.0/checker/arta-lean
"""
from __future__ import annotations

import argparse
from collections import Counter
import itertools
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Any
import unittest

CHECKER = Path(__file__).resolve().parents[1]
if str(CHECKER) not in sys.path:
    sys.path.insert(0, str(CHECKER))

from ArtaCore.processes import command_pool, run
from scripts import convert_periods, period_rewriter  # noqa: E402

TOOL = CHECKER / "arta-lean"
BOOK = {"frontend": "passed", "validation": "passed", "scope": "passed"}

# Required exit code for each verdict status per checker/README.md ("Verdicts").
STATUS_EXIT_CODES: dict[str, int] = {
    "accepted": 0,
    "defective": 1,
    "unsupported": 2,
    "inconclusive": 3,
}
REQUIRED_STAGES: tuple[str, ...] = ("frontend", "validation", "scope")
VALID_STAGE_VALUES: frozenset[str] = frozenset({"passed", "failed", "unchecked", "unreached"})

# Resource-limit and inconclusive diagnostic codes (ArtaReader/Budget.lean, ArtaMain.lean).
RESOURCE_LIMIT_CODES: frozenset[str] = frozenset({
    "heartbeat-limit",
    "recursion-depth-limit",
    "timeout",
})
TIMEOUT_REASON_CODES: frozenset[str] = frozenset({"heartbeat-limit", "timeout"})
# A check that these stop has reached no stage.
UNREACHED_REASON_CODES: frozenset[str] = frozenset({"stale-imports", "check-unavailable"})
INCONCLUSIVE_REASON_CODES: frozenset[str] = RESOURCE_LIMIT_CODES | UNREACHED_REASON_CODES

# Author-file defective diagnostic codes grouped by stage (ArtaCli.lean:check).
FRONTEND_FAILURE_REASON_CODES: frozenset[str] = frozenset({
    "frontend",
    "kernel",
    "prose",
    "spelling",
    "setup",
})
VALIDATION_REASON_CODES: frozenset[str] = frozenset({
    "validation",
    "obligation",
    "layout",
    "alignment",
    "prose",
    "spelling",
    "setup",
    "axioms",
    "admission",
    "empty",
})
SCOPE_REASON_CODES: frozenset[str] = frozenset({
    "book-required",
    "scope",
    "order",
})
DEFECTIVE_REASON_CODES: frozenset[str] = (
    FRONTEND_FAILURE_REASON_CODES | VALIDATION_REASON_CODES | SCOPE_REASON_CODES
)
UNCHECKED_SCOPE_LABELS: frozenset[str] = frozenset({
    "scope unchecked",
    "chunk, scope unchecked",
})
BOOK_SCOPE_LABELS: frozenset[str] = frozenset({"book", "book (external chunks)"})
DEFECTIVE_SCOPE_LABELS: frozenset[str] = BOOK_SCOPE_LABELS | UNCHECKED_SCOPE_LABELS
ANONYMOUS_EXAMPLE_PREFIX: str = "the check cannot validate an anonymous `example`:"
# The reader's refusals of a statement period (ArtaReader/Points.lean), the second after a number. A
# candidate refusal that carries one stopped at the spelling, before the justification check under test.
STATEMENT_PERIOD_REFUSALS: tuple[str, ...] = (
    "Delete the final period",
    "Delete the point, or write ",
)

# Complete approved list of status differences from v0.4.0 for the v0.4.2 checker at 47e649c
# (measured over all 311 cases; each difference was reviewed, and is a stricter refusal or a
# timeout fixed): case id -> (v0.4.0 status, candidate status, note label).
# No cell with ("defective", "accepted") may ever appear here.
APPROVED_DIFFS: dict[str, tuple[str, str, str]] = {
    # Cases 42 and 43: proof-local applications inside constructors (v0.4.0 hole closed).
    "ctor_prooflocal_quoted_app_succ": ("accepted", "defective", "approved-stricter-refusal"),
    "ctor_prooflocal_poly_const_succ": ("accepted", "defective", "approved-stricter-refusal"),
    # Cases 94 and 95: deterministic heartbeat timeouts fixed by this release.
    "timeout_gap3_quoted_lookup": ("inconclusive", "accepted", "approved-timeout-fix"),
    "timeout_gap2_gives_data_validation": ("inconclusive", "accepted", "approved-timeout-fix"),
    # Class (i) — quoted fact `‹…›` inside a data argument whose polymorphic or
    # projected type is undecided before elaboration (at 47e649c, `givesData?` skips speculative
    # elaboration when a term contains `‹…›`, Opaque.lean:1029-1030): 10 cells.
    "grid_data_head_id_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_head_proj_fst_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_id_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_proj_fst_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_of_arg_none_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_of_arg_id_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_of_arg_subtype_mk_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_of_arg_plift_up_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_of_arg_proj_mp_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    "grid_data_arg_of_arg_proj_fst_quote_stated": ("accepted", "defective", "approved-stricter-refusal-r683-class-i"),
    # Class (ii) — unstated 2-step proof containing `‹p›` inside a `.1`
    # data-projection receiver (at 47e649c, the `‹…›` guard in `givesData?` skips speculative
    # elaboration so `isValue` refuses it; `this` spelling already refused in v0.4.0; quote-free
    # `.1`/`.2` receivers remain a documented known wrong acceptance in `review_regressions.py`):
    # 6 cells.
    "grid_data_head_proj_fst_name_unstated": ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"),
    "grid_data_head_proj_fst_quote_unstated": ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"),
    "grid_data_arg_proj_fst_name_unstated": ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"),
    "grid_data_arg_proj_fst_quote_unstated": ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"),
    "grid_data_arg_of_arg_proj_fst_name_unstated": ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"),
    "grid_data_arg_of_arg_proj_fst_quote_unstated": ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"),
}

GRID_PREAMBLE = """import ArtaReader

namespace GuardGrid

private def tagOf {P : Prop} (_ : P) : Nat := 0

arta_book

Lemma take_and (cited: Grid, Lemma 1)
  Let A : Prop.
  Let B : Prop.
  Let S : Prop.
  Suppose A ∧ B.
  Then S.

Lemma use_nat (cited: Grid, Lemma 2)
  Let S : Prop.
  Let n ∈ Nat.
  Then S.

Lemma use_plift (cited: Grid, Lemma 3)
  Let P : Prop.
  Let S : Prop.
  Let x ∈ PLift P.
  Then S.

Lemma use_sub (cited: Grid, Lemma 4)
  Let P : Prop.
  Let S : Prop.
  Let x ∈ Subtype (fun _ : Nat ↦ P).
  Then S.
"""

GRID_ROLES = ("proof", "data")
GRID_POSITIONS = ("head", "arg", "arg_of_arg")
GRID_WRAPPERS = ("none", "id", "subtype_mk", "plift_up", "proj_mp", "proj_fst")
GRID_SPELLINGS = ("name", "this", "quote")
GRID_STATED_MODES = ("unstated", "stated")

COMMON_PREAMBLE = """import ArtaReader

namespace GuardFamily

arta_book

Lemma step_one (cited: Test, Lemma 1)
  Suppose 0 = 0.
  Then 1 = 1.

Lemma step_two (cited: Test, Lemma 2)
  Suppose 1 = 1.
  Then 2 = 2.

Lemma take_pair (cited: Test, Lemma 3)
  Suppose 1 = 1 ∧ 0 = 0.
  Then 2 = 2.

Lemma take_nested_pair (cited: Test, Lemma 4)
  Suppose (1 = 1 ∧ 0 = 0) ∧ 0 = 0.
  Then 2 = 2.

Lemma take_or (cited: Test, Lemma 5)
  Suppose 1 = 1 ∨ 0 = 0.
  Then 2 = 2.

Lemma take_exists_nat (cited: Test, Lemma 6)
  Suppose ∃ n : Nat, n = n.
  Then 2 = 2.

Lemma take_exists_sub (cited: Test, Lemma 7)
  Suppose ∃ _x : Subtype (fun n : Nat ↦ n = 0), 0 = 0.
  Then 2 = 2.

Lemma use_subtype_zero (cited: Test, Lemma 8)
  Let x ∈ Subtype (fun n : Nat ↦ n = 0).
  Then 2 = 2.

Lemma use_subtype_one (cited: Test, Lemma 9)
  Let x ∈ Subtype (fun n : Nat ↦ n = 1).
  Then 2 = 2.

Lemma use_forall (cited: Test, Lemma 10)
  Suppose ∀ n : Nat, n = n.
  Then 2 = 2.

Lemma step_pair (cited: Test, Lemma 11)
  Suppose 0 = 0.
  Then 1 = 1 ∧ 0 = 0.

Lemma eq_from_two (cited: Test, Lemma 12)
  Suppose 2 = 2.
  Then 3 = 3.

Lemma use_forall_succ (cited: Test, Lemma 13)
  Suppose ∀ n : Nat, Nat.succ n = Nat.succ n.
  Then 2 = 2.

section WithInstance
variable {α : Type} [Inhabited α]

Lemma with_tc (cited: Test, Lemma 14)
  Suppose ∀ n : α, n = n.
  Let k ∈ α.
  Suppose (default : α) = (default : α).
  Then k = k.

end WithInstance
"""


def _proof_bodies(source: str) -> tuple[str, ...]:
    """Every proof in `source`, from its `Proof` line to the blank line or `end` that closes it."""
    return tuple(re.findall(r"^Proof\n.*?(?=\n\n|\nend |\Z)", source, re.S | re.M))


def candidate_spelling(source: str, file: str) -> str:
    """Return the period-free v0.4.2 spelling of a case written in v0.4.0's dotted spelling.

    The repository's period remover (`scripts/convert_periods.py`, book mode) derives it. That
    tool is trusted only where its removals are checked, so here it must plan the
    whole file without a flag, remove only `.` bytes that end their line, and leave every proof
    byte-identical.
    """
    plan = convert_periods.analyze_bytes(source.encode(), file=file, mode="book")
    if plan.flags or plan.file_uncertain:
        raise ValueError(f"{file}: the converter flagged the case: {plan.flags!r}")
    period_rewriter.verify_only_period_bytes_removed(
        plan.original_bytes, plan.rewritten_bytes, label=file
    )
    candidate = plan.rewritten_bytes.decode()
    if any(plan.original_bytes[e.dot_offset + 1:e.dot_offset + 2] != b"\n" for e in plan.edits):
        raise ValueError(f"{file}: the converter removed a period that does not end its line")
    if not plan.edits:
        raise ValueError(f"{file}: the case has no statement period to remove")
    if _proof_bodies(candidate) != _proof_bodies(source) or not _proof_bodies(source):
        raise ValueError(f"{file}: the converter changed a proof")
    return candidate


def _lemma_block(name: str, hyps: list[str], goal: str, proof_lines: list[str]) -> str:
    hyp_block = "\n".join(f"  {h}" for h in hyps)
    proof_block = "\n".join(f"  {p}" for p in proof_lines)
    return f"Lemma {name}\n{hyp_block}\n  Then {goal}.\nProof\n{proof_block}\n"


def generate_cases() -> list[dict[str, Any]]:
    """Return deterministic list of generated justification cases.

    Each entry is a dict with keys:
      id, category, v040_status ("accepted" | "defective" | "inconclusive"),
      standalone_only (bool), source (full Lean file), block (lemma block or None).
    Candidate expected status is derived solely from `v040_status` and `APPROVED_DIFFS`.
    """
    cases: list[dict[str, Any]] = []

    def add(
        cat: str,
        name: str,
        v040_status: str,
        hyps: list[str],
        goal: str,
        proof: list[str],
    ) -> None:
        block = _lemma_block(name, hyps, goal, proof)
        src = f"{COMMON_PREAMBLE}\n{block}\nend GuardFamily\n"
        cases.append({
            "id": name,
            "category": cat,
            "v040_status": v040_status,
            "standalone_only": False,
            "source": src,
            "block": block,
        })

    base_hyps = [
        "Suppose ∀ n : Nat, n = n.",
        "Suppose ∀ n : Nat, Nat.succ n = n + 1.",
        "Suppose Nat.succ 0 = 1.",
        "Suppose ∀ a : Nat, ∀ b : Nat, a = b → a = b.",
        "Suppose ∀ n : Nat, n = n ∧ 0 = 0.",
        "Suppose 0 = 0 ↔ 1 = 1.",
        "Suppose 1 = 1 ∧ 0 = 0.",
        "Suppose 1 = 1 ∨ 0 = 0.",
        "Suppose 1 = 1.",
        "Suppose 0 = 0.",
        "Let sub0 ∈ Subtype (fun n : Nat ↦ n = 0).",
    ]

    # ------------------------------------------------------------------
    # 1. CONSTRUCTORS: generated matrix of (outer x payload)
    # ------------------------------------------------------------------
    conj_payloads = [
        ("bare_quote", "accepted", "‹1 = 1›"),
        ("quoted_app_succ", "defective", "‹∀ n : Nat, n = n› (Nat.succ 0)"),
        ("quoted_app_lit", "defective", "‹∀ n : Nat, n = n› 1"),
        ("poly_const_succ", "defective", "Function.const Nat ‹1 = 1› (Nat.succ 0)"),
        ("poly_const_lit", "defective", "Function.const Nat ‹1 = 1› 1"),
        ("poly_id", "defective", "id ‹1 = 1›"),
        ("cited_lemma_quote", "defective", "step_one ‹0 = 0›"),
        ("with_tc_inst_succ", "defective", "with_tc ‹∀ n : Nat, n = n› (Nat.succ 0) ‹0 = 0›"),
        (
            "curried_quoted_app",
            "defective",
            "((‹∀ a : Nat, ∀ b : Nat, a = b → a = b› (Nat.succ 0)) (Nat.succ 0)) ‹1 = 1›",
        ),
        ("proj_quoted_app", "defective", "(‹∀ n : Nat, n = n ∧ 0 = 0› (Nat.succ 0)).1"),
        ("proj_iff_mp_quote", "defective", "(‹0 = 0 ↔ 1 = 1›).mp ‹0 = 0›"),
        ("show_quoted_app", "defective", "(show 1 = 1 from ‹∀ n : Nat, n = n› (Nat.succ 0))"),
        ("ascribed_quoted_app", "defective", "(‹∀ n : Nat, n = n› (Nat.succ 0) : 1 = 1)"),
        ("fun_applied_quote", "defective", "(fun _ : Nat ↦ ‹1 = 1›) (Nat.succ 0)"),
        ("eq_rec_quotes", "defective", "(‹0 = 0› ▸ ‹1 = 1›)"),
    ]

    # Plain And.left (no cited lemma: both spellings of Plain.lean + matrix)
    for pid, expected, payload in conj_payloads:
        add(
            "ctor_and_left",
            f"ctor_and_left_{pid}",
            expected,
            base_hyps,
            "1 = 1",
            ["Then 1 = 1", f"  := And.left ⟨{payload}, ‹0 = 0›⟩"],
        )

    # Cited take_pair (QuotedPremise / Poly / Literal / Stated + variants)
    for pid, expected, payload in [
        ("bare_quote", "accepted", "‹1 = 1›"),
        ("quoted_app_succ", "defective", "‹∀ n : Nat, n = n› (Nat.succ 0)"),
        ("quoted_app_lit", "defective", "‹∀ n : Nat, n = n› 1"),
        ("poly_const_succ", "defective", "Function.const Nat ‹1 = 1› (Nat.succ 0)"),
        ("poly_id", "defective", "id ‹1 = 1›"),
        ("proj_quoted_app", "defective", "(‹∀ n : Nat, n = n ∧ 0 = 0› (Nat.succ 0)).1"),
        ("show_quoted_app", "defective", "(show 1 = 1 from ‹∀ n : Nat, n = n› (Nat.succ 0))"),
    ]:
        add(
            "ctor_take_pair",
            f"ctor_take_pair_{pid}",
            expected,
            base_hyps,
            "2 = 2",
            ["Then 2 = 2", f"  := take_pair ⟨{payload}, ‹0 = 0›⟩"],
        )

    # Alternative constructor forms, nested constructors, and tactic wrappers
    alt_ctors = [
        ("and_intro_succ", "defective", "2 = 2", "take_pair (And.intro (‹∀ n : Nat, n = n› (Nat.succ 0)) ‹0 = 0›)"),
        ("and_intro_bare", "accepted", "2 = 2", "take_pair (And.intro ‹1 = 1› ‹0 = 0›)"),
        ("and_intro_named_succ", "defective", "2 = 2", "take_pair (And.intro (left := ‹∀ n : Nat, n = n› (Nat.succ 0)) (right := ‹0 = 0›))"),
        ("or_inl_succ", "defective", "2 = 2", "take_or (Or.inl (‹∀ n : Nat, n = n› (Nat.succ 0)))"),
        ("dot_inl_succ", "defective", "2 = 2", "take_or (.inl (‹∀ n : Nat, n = n› (Nat.succ 0)))"),
        ("or_inl_bare", "accepted", "2 = 2", "take_or (Or.inl ‹1 = 1›)"),
        ("nested_ctor_succ", "defective", "2 = 2", "take_nested_pair ⟨⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩, ‹0 = 0›⟩"),
        ("nested_ctor_bare", "accepted", "2 = 2", "take_nested_pair ⟨⟨‹1 = 1›, ‹0 = 0›⟩, ‹0 = 0›⟩"),
        ("ascribed_ctor_succ", "defective", "2 = 2", "take_pair (⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩ : 1 = 1 ∧ 0 = 0)"),
        ("show_ctor_succ", "defective", "2 = 2", "take_pair (show 1 = 1 ∧ 0 = 0 from ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩)"),
        ("exists_intro_succ", "defective", "2 = 2", "take_exists_nat (Exists.intro (Nat.succ 0) (‹∀ n : Nat, n = n› (Nat.succ 0)))"),
        ("exists_intro_bare", "accepted", "2 = 2", "take_exists_nat (Exists.intro (Nat.succ 0) ‹1 = 1›)"),
        ("exists_anon_succ", "defective", "2 = 2", "take_exists_nat ⟨Nat.succ 0, ‹∀ n : Nat, n = n› (Nat.succ 0)⟩"),
        ("exists_anon_bare", "accepted", "2 = 2", "take_exists_nat ⟨Nat.succ 0, ‹1 = 1›⟩"),
        ("by_exact_and_left_succ", "defective", "1 = 1", "by exact And.left ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩"),
        ("by_exact_take_pair_succ", "defective", "2 = 2", "by exact take_pair ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩"),
        ("by_exact_take_pair_bare", "accepted", "2 = 2", "by exact take_pair ⟨‹1 = 1›, ‹0 = 0›⟩"),
        ("by_rw_and_left_succ", "defective", "Nat.succ 0 = 1", "by rw [And.left ⟨‹∀ n : Nat, Nat.succ n = n + 1› (Nat.pred 1), ‹0 = 0›⟩]"),
        ("by_rw_and_left_bare", "accepted", "Nat.succ 0 = 1", "by rw [And.left ⟨‹Nat.succ 0 = 1›, ‹0 = 0›⟩]"),
    ]
    for name, expected, goal, term in alt_ctors:
        add("ctor_forms", f"ctor_{name}", expected, base_hyps, goal, [f"Then {goal}", f"  := {term}"])

    # Proof-local hypotheses inside constructors: v0.4.0 accepted cases 42 and 43;
    # v0.4.2 refuses them, since each hides an applied step inside a constructor.
    add(
        "ctor_local",
        "ctor_prooflocal_quoted_app_succ",
        "accepted",
        ["Suppose 0 = 0."],
        "1 = 1",
        [
            "We have ∀ n : Nat, n = n",
            "  := fun _ ↦ rfl",
            "Then 1 = 1",
            "  := And.left ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩",
        ],
    )
    add(
        "ctor_local",
        "ctor_prooflocal_poly_const_succ",
        "accepted",
        ["Suppose 0 = 0."],
        "2 = 2",
        [
            "We have 1 = 1",
            "  := rfl",
            "Then 2 = 2",
            "  := take_pair ⟨Function.const Nat ‹1 = 1› (Nat.succ 0), ‹0 = 0›⟩",
        ],
    )
    add(
        "ctor_local",
        "ctor_prooflocal_bare_pair",
        "accepted",
        ["Suppose 0 = 0."],
        "2 = 2",
        [
            "We have 1 = 1",
            "  := rfl",
            "Then 2 = 2",
            "  := take_pair ⟨‹1 = 1›, ‹0 = 0›⟩",
        ],
    )

    # Data constructors, structure instances, and `show` / ascription with `by`
    data_ctors = [
        ("subtype_mk_bare", "accepted", "2 = 2", "use_subtype_zero (Subtype.mk 0 ‹0 = 0›)"),
        ("subtype_mk_succ_bare", "accepted", "2 = 2", "use_subtype_one (Subtype.mk (Nat.succ 0) ‹1 = 1›)"),
        ("subtype_mk_succ_qapp", "accepted", "2 = 2", "use_subtype_one (Subtype.mk (Nat.succ 0) (‹∀ n : Nat, n = n› (Nat.succ 0)))"),
        ("subtype_anon_bare", "accepted", "2 = 2", "use_subtype_zero ⟨0, ‹0 = 0›⟩"),
        ("subtype_anon_succ_bare", "accepted", "2 = 2", "use_subtype_one ⟨Nat.succ 0, ‹1 = 1›⟩"),
        ("subtype_anon_succ_qapp", "defective", "2 = 2", "use_subtype_one ⟨Nat.succ 0, ‹∀ n : Nat, n = n› (Nat.succ 0)⟩"),
        (
            "struct_show_bare",
            "accepted",
            "2 = 2",
            "use_subtype_zero (show Subtype (fun n : Nat ↦ n = 0) from { val := 0, property := ‹0 = 0› })",
        ),
        (
            "struct_ascribed_bare",
            "accepted",
            "2 = 2",
            "use_subtype_zero ({ val := 0, property := ‹0 = 0› } : Subtype (fun n : Nat ↦ n = 0))",
        ),
        (
            "struct_show_nested_step",
            "defective",
            "2 = 2",
            "use_subtype_zero (show Subtype (fun n : Nat ↦ n = 0) from { val := 0, property := Eq.symm (Eq.symm ‹0 = 0›) })",
        ),
        (
            "struct_show_by_field",
            "defective",
            "2 = 2",
            "use_subtype_zero (show Subtype (fun n : Nat ↦ n = 0) from { val := 0, property := by assumption })",
        ),
        (
            "ctor_show_by_data",
            "defective",
            "2 = 2",
            "take_exists_sub ⟨(show Subtype (fun n : Nat ↦ n = 0) from by assumption), ‹0 = 0›⟩",
        ),
        (
            "ctor_ascribed_by_data",
            "defective",
            "2 = 2",
            "take_exists_sub ⟨((by assumption) : Subtype (fun n : Nat ↦ n = 0)), ‹0 = 0›⟩",
        ),
        (
            "ctor_ascribed_by_direct",
            "defective",
            "2 = 2",
            "take_exists_sub ⟨(by assumption : Subtype (fun n : Nat ↦ n = 0)), ‹0 = 0›⟩",
        ),
        (
            "ctor_show_data_anon_bare",
            "accepted",
            "2 = 2",
            "take_exists_sub ⟨(show Subtype (fun n : Nat ↦ n = 0) from ⟨0, ‹0 = 0›⟩), ‹0 = 0›⟩",
        ),
        (
            "ctor_show_data_anon_qapp",
            "defective",
            "2 = 2",
            "take_exists_sub ⟨(show Subtype (fun n : Nat ↦ n = 0) from ⟨0, ‹∀ n : Nat, n = n› 0⟩), ‹0 = 0›⟩",
        ),
    ]
    for name, expected, goal, term in data_ctors:
        add("data_ctor", f"data_{name}", expected, base_hyps, goal, [f"Then {goal}", f"  := {term}"])

    # ------------------------------------------------------------------
    # 2. PROJECTIONS with quotes
    # ------------------------------------------------------------------
    proj_cases = [
        ("bare_quote_proj1", "accepted", "1 = 1", "(‹1 = 1 ∧ 0 = 0›).1"),
        ("bare_quote_iff_mp", "accepted", "1 = 1", "(‹0 = 0 ↔ 1 = 1›).mp ‹0 = 0›"),
        ("quoted_app_proj1_top", "accepted", "1 = 1", "(‹∀ n : Nat, n = n ∧ 0 = 0› (Nat.succ 0)).1"),
        ("quoted_app_proj1_arg", "defective", "2 = 2", "step_two ((‹∀ n : Nat, n = n ∧ 0 = 0› (Nat.succ 0)).1)"),
        ("iff_mp_quote_arg", "defective", "2 = 2", "step_two ((‹0 = 0 ↔ 1 = 1›).mp ‹0 = 0›)"),
        ("ctor_ascribed_proj1_bare", "accepted", "1 = 1", "(⟨‹1 = 1›, ‹0 = 0›⟩ : 1 = 1 ∧ 0 = 0).1"),
        ("ctor_ascribed_proj1_succ", "accepted", "1 = 1", "(⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩ : 1 = 1 ∧ 0 = 0).1"),
        ("ctor_ascribed_left_succ", "accepted", "1 = 1", "(⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩ : 1 = 1 ∧ 0 = 0).left"),
        ("ctor_ascribed_proj1_arg_succ", "defective", "2 = 2", "step_two ((⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩ : 1 = 1 ∧ 0 = 0).1)"),
        ("step_pair_proj1_top", "accepted", "1 = 1", "(step_pair ‹0 = 0›).1"),
        ("step_pair_proj1_arg", "defective", "2 = 2", "step_two ((step_pair ‹0 = 0›).1)"),
        ("trans_two_quotes", "accepted", "0 = 0", "(‹0 = 0›).trans ‹0 = 0›"),
        ("trans_chain_quotes", "defective", "0 = 0", "((‹0 = 0›).trans ‹0 = 0›).trans ‹0 = 0›"),
        ("trans_quoted_app_lit", "defective", "0 = 0", "(‹0 = 0›).trans (‹∀ n : Nat, n = n› 0)"),
        ("trans_quoted_app_succ", "defective", "0 = 0", "(‹0 = 0›).trans (‹∀ n : Nat, n = n› (Nat.pred 1))"),
    ]
    for name, expected, goal, term in proj_cases:
        add("proj", f"proj_{name}", expected, base_hyps, goal, [f"Then {goal}", f"  := {term}"])

    # ------------------------------------------------------------------
    # 3. APPLICATIONS with quotes
    # ------------------------------------------------------------------
    app_cases = [
        ("quoted_app_top", "accepted", "1 = 1", "‹∀ n : Nat, n = n› (Nat.succ 0)"),
        ("nested_lemma_quote", "defective", "2 = 2", "step_two (step_one ‹0 = 0›)"),
        ("nested_quoted_app_succ", "defective", "2 = 2", "step_two (‹∀ n : Nat, n = n› (Nat.succ 0))"),
        ("nested_quoted_app_lit", "defective", "2 = 2", "step_two (‹∀ n : Nat, n = n› 1)"),
        ("nested_poly_id", "defective", "2 = 2", "step_two (id ‹1 = 1›)"),
        ("nested_poly_const_succ", "defective", "2 = 2", "step_two (Function.const Nat ‹1 = 1› (Nat.succ 0))"),
        ("nested_poly_const_lit", "defective", "2 = 2", "step_two (Function.const Nat ‹1 = 1› 1)"),
        ("nested_show_prop_qapp", "defective", "2 = 2", "step_two (show 1 = 1 from ‹∀ n : Nat, n = n› (Nat.succ 0))"),
        ("nested_ascribed_prop_qapp", "defective", "2 = 2", "step_two (‹∀ n : Nat, n = n› (Nat.succ 0) : 1 = 1)"),
        ("fun_passing_qapp_top", "accepted", "2 = 2", "use_forall_succ (fun n ↦ ‹∀ k : Nat, k = k› (Nat.succ n))"),
        ("fun_nested_qapp_refused", "defective", "3 = 3", "eq_from_two (use_forall_succ (fun n ↦ ‹∀ k : Nat, k = k› (Nat.succ n)))"),
        ("fun_body_nested_qapp", "defective", "2 = 2", "use_forall (fun n ↦ Eq.symm (‹∀ k : Nat, k = k› (Nat.succ n)))"),
        ("eliminator_or_elim_quote", "defective", "1 = 1", "Or.elim ‹1 = 1 ∨ 0 = 0› (fun h ↦ h) (fun _ ↦ ‹1 = 1›)"),
        ("by_side_cond_qapp", "defective", "2 = 2", "step_two (by exact ‹∀ n : Nat, n = n› (Nat.succ 0))"),
        ("by_side_cond_bare", "accepted", "2 = 2", "step_two (by exact ‹1 = 1›)"),
        ("by_rw_cited_quote", "accepted", "1 = 1", "by rw [step_one ‹0 = 0›]"),
        ("by_rw_nested_quote", "defective", "2 = 2", "by rw [step_two (step_one ‹0 = 0›)]"),
        ("eq_rec_top_quotes", "defective", "1 = 1", "‹0 = 0› ▸ ‹1 = 1›"),
        ("eq_rec_arg_quotes", "defective", "2 = 2", "step_two (‹0 = 0› ▸ ‹1 = 1›)"),
    ]
    for name, expected, goal, term in app_cases:
        add("app", f"app_{name}", expected, base_hyps, goal, [f"Then {goal}", f"  := {term}"])

    # ------------------------------------------------------------------
    # 4. TIMEOUTS REMOVED BY THIS RELEASE (cases 94 and 95)
    # ------------------------------------------------------------------
    cases.append({
        "id": "timeout_gap3_quoted_lookup",
        "category": "timeout",
        "v040_status": "inconclusive",
        "standalone_only": True,
        "block": None,
        "source": """import ArtaReader

namespace GuardTimeoutGap3

private def spin : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => spin n (k + 1) + spin n (k + 2)

private def Tag (a : Nat) : Prop := spin 18 a = 0

arta_book

Lemma pick_older
  Suppose Tag 0.
  Suppose Tag 1.
  Then Tag 0.
Proof
  Then Tag 0
    := ‹Tag 0›

end GuardTimeoutGap3
""",
    })
    cases.append({
        "id": "timeout_gap2_gives_data_validation",
        "category": "timeout",
        "v040_status": "inconclusive",
        "standalone_only": True,
        "block": None,
        "source": """import ArtaReader

namespace GuardTimeoutGap2

private def spin : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => spin n (k + 1) + spin n (k + 2)

private def Tag (a : Nat) : Prop := spin 18 a = 0

arta_book

Lemma mk_second (cited: Test, Lemma 1)
  Suppose Tag 0.
  Then Tag 1.

Lemma use_second (cited: Test, Lemma 2)
  Suppose Tag 1.
  Then 0 = 0.

Lemma pilot_shape
  Suppose Tag 0.
  Then 0 = 0.
Proof
  We have Tag 1
    := mk_second ‹Tag 0›
  Hence 0 = 0
    := use_second ‹Tag 1›

end GuardTimeoutGap2
""",
    })
    cases.extend(generate_grid_cases())
    return cases


def _grid_fact_setup(
    wrapper: str, spelling: str, domain: str, codomain: str, base_name: str
) -> tuple[str, str, str]:
    """Return (hyp_prop, hyp_name, step_expr) producing `codomain` from `‹domain›`."""
    cod_paren = f"({codomain})" if "→" in codomain else codomain
    if wrapper == "proj_mp":
        hyp_prop = f"{domain} ↔ {cod_paren}"
        hyp_name = f"{base_name}_iff"
        fact = {"name": hyp_name, "this": "this", "quote": f"(‹{hyp_prop}›)"}[spelling]
        return hyp_prop, hyp_name, f"{fact}.mp ‹{domain}›"
    if wrapper == "proj_fst":
        hyp_prop = f"{domain} → {cod_paren} ∧ {domain}"
        hyp_name = f"{base_name}_pair"
        fact = {"name": hyp_name, "this": "this", "quote": f"‹{hyp_prop}›"}[spelling]
        return hyp_prop, hyp_name, f"({fact} ‹{domain}›).1"
    hyp_prop = f"{domain} → {codomain}"
    hyp_name = base_name
    fact = {"name": hyp_name, "this": "this", "quote": f"‹{hyp_prop}›"}[spelling]
    return hyp_prop, hyp_name, f"{fact} ‹{domain}›"


def _grid_ref(name: str, prop: str, spelling: str) -> str:
    return {"name": name, "this": "this", "quote": f"‹{prop}›"}[spelling]


def _grid_wrap_proof(wrapper: str, expr: str, target_prop: str, is_atomic: bool) -> str:
    arg = expr if is_atomic else f"({expr})"
    if wrapper in ("none", "proj_mp", "proj_fst"):
        return expr
    if wrapper == "id":
        return f"id {arg}"
    if wrapper == "subtype_mk":
        return f"(Subtype.mk (p := fun _ : Nat ↦ {target_prop}) 0 {arg}).2"
    if wrapper == "plift_up":
        return f"(PLift.up {arg}).down"
    raise ValueError(wrapper)


def _grid_wrap_data(wrapper: str, expr: str, is_atomic: bool) -> tuple[str, str]:
    """Return (consumer_fn, data_expr) where consumer_fn takes data_expr and proves s."""
    arg = expr if is_atomic else f"({expr})"
    if wrapper in ("none", "proj_mp"):
        return "use_nat s", f"tagOf {arg}"
    if wrapper == "id":
        return "use_plift s", f"id (PLift.up {arg})"
    if wrapper == "subtype_mk":
        return "use_sub s", f"Subtype.mk (p := fun _ : Nat ↦ r) 0 {arg}"
    if wrapper == "plift_up":
        return "use_plift s", f"PLift.up {arg}"
    if wrapper == "proj_fst":
        return "use_nat s", f"(Subtype.mk (p := fun _ : Nat ↦ r) 0 {arg}).1"
    raise ValueError(wrapper)


def _grid_pinned_v040_status(
    role: str, pos: str, wrapper: str, spelling: str, stated: str
) -> str:
    """Exact pinned v0.4.0 (7709b9b) verdict for a generated grid cell."""
    if role == "proof":
        if stated == "stated":
            if wrapper in ("none", "proj_mp", "proj_fst") or (pos == "head" and wrapper == "id"):
                return "accepted"
            return "defective"
        if pos == "head" and wrapper in ("none", "proj_mp"):
            return "accepted"
        return "defective"
    # role == "data"
    if stated == "stated":
        return "accepted"
    if wrapper == "proj_fst" and spelling in ("name", "quote"):
        return "accepted"
    return "defective"


def generate_grid_cases() -> list[dict[str, Any]]:
    """Generate the 216-cell Cartesian grid (2 roles x 3 positions x 6 wrappers x 3 spellings x 2 stated)."""
    cases: list[dict[str, Any]] = []
    for role, pos, wrapper, spelling, stated in itertools.product(
        GRID_ROLES, GRID_POSITIONS, GRID_WRAPPERS, GRID_SPELLINGS, GRID_STATED_MODES
    ):
        cid = f"grid_{role}_{pos}_{wrapper}_{spelling}_{stated}"
        hyps = [
            "Let a : Prop.",
            "Let p : Prop.",
            "Let q : Prop.",
            "Let r : Prop.",
            "Let s : Prop.",
            "Suppose a.",
            "Suppose p.",
        ]
        proof_lines: list[str] = []

        if role == "proof" and pos == "head":
            hyp_prop, hyp_name, step_pq = _grid_fact_setup(wrapper, spelling, "a", "p → q", "hapq")
            proof_lines.append(f"Suppose {hyp_prop}, and call this {hyp_name}")
            if stated == "stated":
                proof_lines.extend([
                    f"By {hyp_name}, p → q, and call this hpq",
                    f"  := {step_pq}",
                ])
                pq_ref = _grid_ref("hpq", "p → q", spelling)
                head_expr = _grid_wrap_proof(wrapper, pq_ref, "p → q", is_atomic=True)
                final_cite = "By hpq, "
            else:
                head_expr = _grid_wrap_proof(wrapper, step_pq, "p → q", is_atomic=False)
                final_cite = f"By {hyp_name}, "
            head_arg = head_expr if head_expr in ("hpq", "this", "‹p → q›") else f"({head_expr})"
            goal = "q"
            full_goal = f"({hyp_prop}) → {goal}"
            proof_lines.extend([f"{final_cite}{goal}", f"  := {head_arg} ‹p›"])
        elif role == "proof":
            hyp_prop, hyp_name, step_q = _grid_fact_setup(wrapper, spelling, "p", "q", "hpq")
            need_hqr = pos == "arg"
            if need_hqr:
                proof_lines.append("Suppose q → r, and call this hqr")
            proof_lines.append(f"Suppose {hyp_prop}, and call this {hyp_name}")
            if stated == "stated":
                proof_lines.extend([
                    f"By {hyp_name}, q, and call this hq",
                    f"  := {step_q}",
                ])
                q_ref = _grid_ref("hq", "q", spelling)
                wrapped = _grid_wrap_proof(wrapper, q_ref, "q", is_atomic=True)
                final_cite = "By hqr and hq, " if need_hqr else "By hq, "
            else:
                wrapped = _grid_wrap_proof(wrapper, step_q, "q", is_atomic=False)
                final_cite = f"By hqr and {hyp_name}, " if need_hqr else f"By {hyp_name}, "

            if pos == "arg":
                goal = "r"
                arg = wrapped if wrapped in ("hq", "this", "‹q›") else f"({wrapped})"
                term = f"hqr {arg}"
                full_goal = f"(q → r) → ({hyp_prop}) → {goal}"
            else:
                goal = "s"
                term = f"take_and s ⟨{wrapped}, ‹p›⟩"
                full_goal = f"({hyp_prop}) → {goal}"
            proof_lines.extend([f"{final_cite}{goal}", f"  := {term}"])
        else:
            hyp_prop, hyp_name, step_q = _grid_fact_setup(wrapper, spelling, "p", "q", "hpq")
            proof_lines.append("Suppose q → r, and call this hqr")
            proof_lines.append(f"Suppose {hyp_prop}, and call this {hyp_name}")
            goal = "s"
            full_goal = f"(q → r) → ({hyp_prop}) → {goal}"
            if stated == "stated":
                q_ref = _grid_ref("hq", "q", spelling)
                r_ref = _grid_ref("hr", "r", spelling)
                proof_lines.extend([
                    f"By {hyp_name}, q, and call this hq",
                    f"  := {step_q}",
                    "By hqr and hq, r, and call this hr",
                    f"  := hqr {q_ref}",
                ])
                consumer, data_expr = _grid_wrap_data(wrapper, r_ref, is_atomic=True)
                final_cite = "By hr, "
            else:
                inner_r = f"hqr ({step_q})"
                consumer, data_expr = _grid_wrap_data(wrapper, inner_r, is_atomic=False)
                final_cite = f"By hqr and {hyp_name}, "

            if pos == "head":
                term = f"(PLift.up ({consumer} ({data_expr}))).down"
            elif pos == "arg":
                term = f"{consumer} ({data_expr})"
            else:
                term = f"{consumer} (id ({data_expr}))"
            proof_lines.extend([f"{final_cite}{goal}", f"  := {term}"])

        block = _lemma_block(cid, hyps, full_goal, proof_lines)
        cases.append({
            "id": cid,
            "category": f"grid_{role}",
            "v040_status": _grid_pinned_v040_status(role, pos, wrapper, spelling, stated),
            "standalone_only": False,
            "source": f"{GRID_PREAMBLE}\n{block}\nend GuardGrid\n",
            "block": block,
        })
    return cases


def expected_candidate_status(case: dict[str, Any]) -> str:
    """Derive the candidate's expected status strictly from `v040_status` and `APPROVED_DIFFS`."""
    cid = str(case["id"])
    v040 = str(case["v040_status"])
    if cid in APPROVED_DIFFS:
        approved_base, approved_cand, _label = APPROVED_DIFFS[cid]
        if v040 != approved_base:
            raise ValueError(
                f"{cid}: pinned v040_status {v040!r} disagrees with "
                f"APPROVED_DIFFS baseline {approved_base!r}"
            )
        return approved_cand
    return v040


def validate_approved_diffs(cases: list[dict[str, Any]]) -> None:
    """Verify every APPROVED_DIFFS entry refers to a generated case with matching v0.4.0 pin
    and that none approves `defective -> accepted`, a proof v0.4.0 refused."""
    by_id = {c["id"]: c for c in cases}
    for cid, (approved_base, approved_cand, label) in APPROVED_DIFFS.items():
        if cid not in by_id:
            raise ValueError(f"APPROVED_DIFFS names unknown case {cid!r}")
        if by_id[cid]["v040_status"] != approved_base:
            raise ValueError(
                f"{cid}: pinned v040_status {by_id[cid]['v040_status']!r} "
                f"!= APPROVED_DIFFS baseline {approved_base!r}"
            )
        if (approved_base, approved_cand) == ("defective", "accepted"):
            raise ValueError(
                f"{cid}: APPROVED_DIFFS may never approve defective -> accepted"
            )
        if (approved_base, approved_cand) == ("accepted", "defective"):
            if not label.startswith("approved-stricter-refusal"):
                raise ValueError(f"{cid}: stricter refusal has unexpected label {label!r}")
        elif (approved_base, approved_cand) == ("inconclusive", "accepted"):
            if label != "approved-timeout-fix":
                raise ValueError(f"{cid}: timeout fix has unexpected label {label!r}")
        else:
            raise ValueError(
                f"{cid}: unsupported APPROVED_DIFFS transition {approved_base!r} -> {approved_cand!r}"
            )


def require_baseline_checker(explicit: Path | None = None) -> Path:
    """Resolve and validate the required v0.4.0 baseline checker binary."""
    raw = str(explicit) if explicit is not None else os.environ.get("ARTA_BASELINE_CHECKER", "").strip()
    if not raw:
        raise RuntimeError(
            "baseline v0.4.0 checker is required: pass --compare PATH or set "
            "ARTA_BASELINE_CHECKER to an executable v0.4.0 arta-lean binary"
        )
    path = Path(raw)
    if not path.is_file() or not os.access(path, os.X_OK):
        raise RuntimeError(
            f"baseline v0.4.0 checker is not an executable file: {path} "
            "(pass --compare PATH or set ARTA_BASELINE_CHECKER)"
        )
    return path


def run_checker(tool: Path, path: Path, strict: bool = False) -> dict[str, Any]:
    cmd = [str(tool), "check", str(path)]
    if strict:
        cmd.extend(["--prose-strict", "--junk=fail"])
    cmd.append("--json")
    proc = run(
        cmd,
        cwd=tool.parent,
        text=True,
        capture_output=True,
    )
    try:
        record = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        record = {
            "status": None,
            "stages": {},
            "reasons": [{
                "code": "missing-record",
                "message": f"invalid or missing JSON record ({exc}): {proc.stderr.strip()}",
            }],
        }
    if not isinstance(record, dict):
        record = {
            "status": None,
            "stages": {},
            "reasons": [{
                "code": "missing-record",
                "message": f"expected JSON object, got {type(record).__name__}",
            }],
        }
    record["returncode"] = proc.returncode
    return record


def _valid_inconclusive_stages(code: str) -> tuple[dict[str, str], ...]:
    """Return exact stage mappings emitted for an author-file inconclusive reason code.

    Matches `ArtaCli.lean:1385-1394` (`exhaustedCheck`) and `ArtaMain.lean:249-254, 299-303, 317`
    (`failedCheck` / wall-clock `.timeExpired`).
    """
    if code in RESOURCE_LIMIT_CODES:
        allowed: list[dict[str, str]] = [
            {"frontend": "failed", "validation": "unreached", "scope": "unreached", code: "failed"},
            {"frontend": "passed", "validation": "failed", "scope": "unreached", code: "failed"},
        ]
        if code == "timeout":
            allowed.append(
                {"frontend": "unreached", "validation": "unreached", "scope": "unreached", "timeout": "failed"}
            )
        return tuple(allowed)
    if code in UNREACHED_REASON_CODES:
        return ({"frontend": "unreached", "validation": "unreached", "scope": "unreached"},)
    return ()


def is_timeout_record(record: object) -> bool:
    if not isinstance(record, dict) or record.get("status") != "inconclusive":
        return False
    reasons = record.get("reasons")
    stages = record.get("stages")
    if not isinstance(reasons, list) or len(reasons) != 1 or not isinstance(stages, dict):
        return False
    item = reasons[0]
    if not isinstance(item, dict):
        return False
    code = item.get("code")
    msg = item.get("message")
    if not isinstance(code, str) or code not in TIMEOUT_REASON_CODES or not isinstance(msg, str):
        return False
    return any(stages == valid for valid in _valid_inconclusive_stages(code))


def _extract_valid_stages(
    cid: str,
    role: str,
    stages: object,
) -> tuple[dict[str, str] | None, list[str]]:
    if not isinstance(stages, dict):
        return None, [f"{cid}: {role} stages must be an object, got {stages!r}"]
    missing = [k for k in REQUIRED_STAGES if k not in stages]
    if missing:
        return None, [f"{cid}: {role} stages missing required keys {missing!r}: {stages!r}"]
    bad_entries = [
        (k, v)
        for k, v in stages.items()
        if not isinstance(k, str) or not k or not isinstance(v, str) or v not in VALID_STAGE_VALUES
    ]
    if bad_entries:
        return None, [f"{cid}: {role} stages has invalid entries {bad_entries!r}: {stages!r}"]
    normalized: dict[str, str] = {str(k): str(v) for k, v in stages.items()}
    return normalized, []


def _extract_valid_reasons(
    cid: str,
    role: str,
    reasons: object,
) -> tuple[list[dict[str, str]] | None, list[str]]:
    if not isinstance(reasons, list):
        return None, [f"{cid}: {role} reasons must be a list, got {reasons!r}"]
    normalized: list[dict[str, str]] = []
    for idx, item in enumerate(reasons):
        if not isinstance(item, dict):
            return None, [f"{cid}: {role} reasons[{idx}] must be an object, got {item!r}"]
        code = item.get("code")
        msg = item.get("message")
        if not isinstance(code, str) or not code:
            return None, [f"{cid}: {role} reasons[{idx}].code must be a non-empty string, got {code!r}"]
        if not isinstance(msg, str):
            return None, [f"{cid}: {role} reasons[{idx}].message must be a string, got {msg!r}"]
        normalized.append({"code": code, "message": msg})
    return normalized, []


def _validate_stages_and_reasons(
    cid: str,
    role: str,
    status: str,
    rc: object,
    stages: object,
    reasons: object,
    *,
    scope_label: str | None,
    require_justification_refusal: bool,
) -> list[str]:
    violations: list[str] = []
    valid_stages, stage_errs = _extract_valid_stages(cid, role, stages)
    violations.extend(stage_errs)
    valid_reasons, reason_errs = _extract_valid_reasons(cid, role, reasons)
    violations.extend(reason_errs)

    if status == "unsupported":
        violations.append(
            f"{cid}: {role} status 'unsupported' is not valid for author-file checks "
            f"(stages={stages!r})"
        )
        return violations

    if status == "accepted":
        if valid_stages is not None and valid_stages != BOOK:
            violations.append(f"{cid}: {role} accepted with incomplete or unexpected stages={valid_stages!r}")
        if valid_reasons is not None and valid_reasons:
            violations.append(f"{cid}: {role} accepted with non-empty reasons={reasons!r}")
        return violations

    if status == "defective":
        if valid_stages is not None:
            extra_stages = sorted(set(valid_stages) - set(REQUIRED_STAGES))
            if extra_stages:
                violations.append(
                    f"{cid}: {role} defective cannot include extra stages {extra_stages!r}: {valid_stages!r}"
                )
            frontend = valid_stages["frontend"]
            validation = valid_stages["validation"]
            scope_stage = valid_stages["scope"]
            if frontend not in ("passed", "failed"):
                violations.append(
                    f"{cid}: {role} defective has invalid frontend stage {frontend!r}: {valid_stages!r}"
                )
            elif frontend == "failed":
                if validation != "unreached" or scope_stage != "unreached":
                    violations.append(
                        f"{cid}: {role} defective with failed frontend requires unreached validation and scope, "
                        f"got {valid_stages!r}"
                    )
            else:
                if validation not in ("passed", "failed"):
                    violations.append(
                        f"{cid}: {role} defective with passed frontend requires passed/failed validation, "
                        f"got {valid_stages!r}"
                    )
                elif validation == "passed" and scope_stage != "failed":
                    violations.append(
                        f"{cid}: {role} defective with passed frontend and validation requires failed scope, "
                        f"got {valid_stages!r}"
                    )
                elif validation == "failed" and scope_stage == "unchecked":
                    if scope_label not in UNCHECKED_SCOPE_LABELS:
                        violations.append(
                            f"{cid}: {role} defective book record cannot have scope='unchecked' "
                            f"(scope={scope_label!r}, stages={valid_stages!r})"
                        )
            if scope_label is not None and scope_stage == "passed" and scope_label not in BOOK_SCOPE_LABELS:
                violations.append(
                    f"{cid}: {role} defective with stages.scope='passed' requires a book's scope, "
                    f"got scope={scope_label!r}"
                )
            if not any(valid_stages[k] == "failed" for k in REQUIRED_STAGES):
                violations.append(
                    f"{cid}: {role} defective status requires a failed core stage, got stages={valid_stages!r}"
                )

        if valid_reasons is not None:
            if not valid_reasons:
                violations.append(f"{cid}: {role} status 'defective' requires at least one reason, got []")
            else:
                bad_codes = [r["code"] for r in valid_reasons if r["code"] not in DEFECTIVE_REASON_CODES]
                if bad_codes:
                    violations.append(
                        f"{cid}: {role} defective has invalid reason codes {bad_codes!r}: {reasons!r}"
                    )
                for idx, item in enumerate(valid_reasons):
                    if item["code"] == "prose" and not item["message"].startswith("prose:"):
                        violations.append(
                            f"{cid}: {role} reasons[{idx}] has code 'prose' without prose message: "
                            f"{item['message']!r}"
                        )
                if require_justification_refusal:
                    non_prose_msgs = [r["message"] for r in valid_reasons if r["code"] != "prose"]
                    if not any(
                        ("this justification" in m) or ("closes a side condition" in m)
                        for m in non_prose_msgs
                    ):
                        violations.append(
                            f"{cid}: {role} expected Arta justification refusal (rc=1), "
                            f"got rc={rc} msgs={[r['message'] for r in valid_reasons]}"
                        )
                codes = {r["code"] for r in valid_reasons}
                if scope_label is not None and "book-required" in codes and scope_label != "scope unchecked":
                    violations.append(
                        f"{cid}: {role} 'book-required' reason requires scope='scope unchecked', "
                        f"got scope={scope_label!r}"
                    )

                if valid_stages is not None:
                    frontend = valid_stages["frontend"]
                    validation = valid_stages["validation"]
                    scope_stage = valid_stages["scope"]
                    if frontend == "failed":
                        if not (codes & FRONTEND_FAILURE_REASON_CODES):
                            violations.append(
                                f"{cid}: {role} defective with failed frontend requires a frontend-stage "
                                f"reason ({sorted(FRONTEND_FAILURE_REASON_CODES)}), got codes={sorted(codes)}"
                            )
                        if "empty" in codes:
                            violations.append(
                                f"{cid}: {role} defective with failed frontend cannot emit 'empty' reason"
                            )
                    elif frontend == "passed":
                        if "frontend" in codes:
                            violations.append(
                                f"{cid}: {role} defective with passed frontend cannot emit 'frontend' reason"
                            )
                        if "empty" in codes and scope_stage == "passed":
                            violations.append(
                                f"{cid}: {role} defective with 'empty' reason cannot have scope='passed' "
                                f"(stages={valid_stages!r})"
                            )
                        val_codes = sorted(codes & VALIDATION_REASON_CODES)
                        if validation == "failed" and not val_codes:
                            violations.append(
                                f"{cid}: {role} defective with failed validation requires a validation-stage "
                                f"reason, got codes={sorted(codes)}"
                            )
                        elif validation == "passed" and val_codes:
                            violations.append(
                                f"{cid}: {role} defective with passed validation cannot emit "
                                f"validation-stage reasons {val_codes!r}"
                            )
                        scope_codes = sorted(codes & SCOPE_REASON_CODES)
                        has_scope_blocker = any(
                            r["code"] == "admission"
                            or (
                                r["code"] == "validation"
                                and r["message"].startswith(ANONYMOUS_EXAMPLE_PREFIX)
                            )
                            for r in valid_reasons
                        )
                        if has_scope_blocker:
                            if scope_stage != "unreached":
                                violations.append(
                                    f"{cid}: {role} defective with admission or anonymous example requires "
                                    f"scope='unreached', got stages={valid_stages!r}"
                                )
                        else:
                            if scope_stage == "unreached":
                                violations.append(
                                    f"{cid}: {role} defective with passed frontend and scope='unreached' "
                                    f"requires an admission or anonymous-example reason, got codes={sorted(codes)}"
                                )
                            elif scope_stage == "failed" and not scope_codes:
                                violations.append(
                                    f"{cid}: {role} defective with failed scope requires a scope-stage "
                                    f"reason ({sorted(SCOPE_REASON_CODES)}), got codes={sorted(codes)}"
                                )
                            elif scope_stage in ("passed", "unchecked") and scope_codes:
                                violations.append(
                                    f"{cid}: {role} defective with scope={scope_stage!r} cannot emit "
                                    f"scope-failure reasons {scope_codes!r}"
                                )
        return violations

    if status == "inconclusive":
        if valid_reasons is not None:
            if len(valid_reasons) != 1:
                violations.append(
                    f"{cid}: {role} status 'inconclusive' requires exactly one reason, got {reasons!r}"
                )
            else:
                reason_code = valid_reasons[0]["code"]
                if reason_code not in INCONCLUSIVE_REASON_CODES:
                    violations.append(
                        f"{cid}: {role} inconclusive has invalid reason code {reason_code!r} "
                        f"(expected one of {sorted(INCONCLUSIVE_REASON_CODES)})"
                    )
                elif valid_stages is not None:
                    allowed_stages = _valid_inconclusive_stages(reason_code)
                    if valid_stages not in allowed_stages:
                        violations.append(
                            f"{cid}: {role} inconclusive reason {reason_code!r} contradicts "
                            f"stages={valid_stages!r}; expected one of {allowed_stages!r}"
                        )
        if valid_stages is not None and (valid_reasons is None or len(valid_reasons) != 1):
            all_valid_inc = tuple(
                s for code in sorted(INCONCLUSIVE_REASON_CODES) for s in _valid_inconclusive_stages(code)
            )
            if valid_stages not in all_valid_inc:
                violations.append(
                    f"{cid}: {role} inconclusive has invalid stages={valid_stages!r}"
                )
        return violations

    return violations


def check_record(
    cid: str,
    role: str,
    record: object,
    *,
    require_justification_refusal: bool = True,
) -> list[str]:
    """Validate JSON check record shape, exit code, status, stages, and refusal reasons once."""
    if not isinstance(record, dict):
        return [f"{cid}: {role} record must be a JSON object, got {type(record).__name__}"]
    violations: list[str] = []
    status = record.get("status")
    rc = record.get("returncode")
    if not isinstance(status, str) or status not in STATUS_EXIT_CODES:
        violations.append(
            f"{cid}: {role} returned unknown or missing status {status!r} "
            f"(rc={rc!r}, reasons={record.get('reasons')!r})"
        )
        return violations
    expected_rc = STATUS_EXIT_CODES[status]
    if isinstance(rc, bool) or not isinstance(rc, int) or rc != expected_rc:
        violations.append(
            f"{cid}: {role} status {status!r} requires exit {expected_rc}, got rc={rc!r}"
        )
    if "mode" in record and record["mode"] != "F":
        violations.append(f"{cid}: {role} expected author-file mode 'F', got {record['mode']!r}")
    scope_label: str | None = None
    if "scope" in record:
        raw_scope = record["scope"]
        if not isinstance(raw_scope, str):
            violations.append(f"{cid}: {role} scope must be a string, got {raw_scope!r}")
        else:
            scope_label = raw_scope
            if status == "accepted" and scope_label not in BOOK_SCOPE_LABELS:
                violations.append(f"{cid}: {role} accepted book check requires a book's scope, got {scope_label!r}")
            elif status == "inconclusive" and scope_label != "no verdict":
                violations.append(
                    f"{cid}: {role} inconclusive requires scope='no verdict', got {scope_label!r}"
                )
            elif status == "defective" and scope_label not in DEFECTIVE_SCOPE_LABELS:
                violations.append(
                    f"{cid}: {role} defective has invalid scope={scope_label!r}"
                )
    violations.extend(
        _validate_stages_and_reasons(
            cid,
            role,
            status,
            rc,
            record.get("stages"),
            record.get("reasons"),
            scope_label=scope_label,
            require_justification_refusal=require_justification_refusal,
        )
    )
    return violations


def refuses_statement_period(message: str) -> bool:
    """Whether `message` is the reader's refusal of a statement period."""
    return any(refusal in message for refusal in STATEMENT_PERIOD_REFUSALS)


def evaluate_case(case: dict[str, Any], old: object, new: object) -> tuple[str, list[str]]:
    """Evaluate one live (baseline, candidate) verdict pair against pinned v0.4.0 and APPROVED_DIFFS."""
    cid = case["id"]
    pinned_v040 = case["v040_status"]
    old_status = old.get("status") if isinstance(old, dict) else None
    new_status = new.get("status") if isinstance(new, dict) else None
    old_stages = old.get("stages") if isinstance(old, dict) else None
    new_stages = new.get("stages") if isinstance(new, dict) else None
    old_reasons = old.get("reasons", []) if isinstance(old, dict) else None
    violations: list[str] = []

    violations.extend(check_record(cid, "baseline", old))
    violations.extend(check_record(cid, "candidate", new))

    if old_status != pinned_v040:
        violations.append(
            f"{cid}: live baseline status {old_status!r} disagrees with pinned v0.4.0 status {pinned_v040!r}"
        )

    if old_status == new_status:
        if cid in APPROVED_DIFFS:
            approved_base, approved_cand, _label = APPROVED_DIFFS[cid]
            note = "VIOLATION"
            violations.append(
                f"{cid}: expected approved difference {approved_base!r} -> {approved_cand!r}, "
                f"but baseline and candidate both returned {old_status!r}"
            )
        else:
            note = "match"
    else:
        if cid in APPROVED_DIFFS:
            approved_base, approved_cand, label = APPROVED_DIFFS[cid]
            if (old_status, new_status) != (approved_base, approved_cand):
                note = "VIOLATION"
                violations.append(
                    f"{cid}: status change {old_status!r} -> {new_status!r} disagrees with "
                    f"approved {approved_base!r} -> {approved_cand!r}"
                )
            elif label == "approved-timeout-fix" and not is_timeout_record(old):
                note = "VIOLATION"
                violations.append(
                    f"{cid}: approved timeout fix requires baseline timeout/heartbeat-limit, "
                    f"got {old_reasons!r}"
                )
            else:
                note = label
        else:
            note = "VIOLATION"
            violations.append(
                f"{cid}: unapproved status difference baseline={old_status!r} ({old_stages!r}) "
                f"-> candidate={new_status!r} ({new_stages!r})"
            )

    new_reasons = new.get("reasons", []) if isinstance(new, dict) else []
    if isinstance(new_reasons, list) and any(
        isinstance(r, dict) and refuses_statement_period(str(r.get("message", "")))
        for r in new_reasons
    ):
        violations.append(
            f"{cid}: the candidate refused a statement period, so its verdict never reached "
            f"the justification check: {new_reasons!r}"
        )

    exp_cand = expected_candidate_status(case)
    if new_status != exp_cand:
        violations.append(
            f"{cid}: expected candidate={exp_cand!r} got {new_status!r}"
        )

    if violations:
        note = "VIOLATION"
    return note, violations


def _status_key(status: object) -> str | None:
    if status is None or isinstance(status, str):
        return status
    return repr(status)


def summarize_rows(rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Derive exact verdict counts directly from comparison rows."""
    pairs = Counter(
        (_status_key(r["baseline"]["status"]), _status_key(r["candidate"]["status"]))
        for r in rows
    )
    notes = Counter(r["note"] for r in rows)
    approved_stricter = sum(
        count for label, count in notes.items() if label.startswith("approved-stricter-refusal")
    )
    return {
        "total": len(rows),
        "exact_matches": sum(
            count for (b, c), count in pairs.items() if b in STATUS_EXIT_CODES and b == c
        ),
        "shared_refusals": pairs[("defective", "defective")],
        "shared_acceptances": pairs[("accepted", "accepted")],
        "approved_stricter_refusals": approved_stricter,
        "approved_stricter_r676": notes["approved-stricter-refusal"],
        "approved_stricter_r683_class_i": notes["approved-stricter-refusal-r683-class-i"],
        "approved_stricter_r683_class_ii": notes["approved-stricter-refusal-r683-class-ii"],
        "approved_timeout_fixes": notes["approved-timeout-fix"],
        "violations": notes["VIOLATION"],
        "by_pair": dict(sorted((f"{b}->{c}", count) for (b, c), count in pairs.items())),
    }


def compare_with_baseline(
    baseline_tool: Path,
    candidate_tool: Path = TOOL,
    out_json: Path | None = None,
) -> tuple[list[dict[str, Any]], list[str]]:
    """Run every generated case against both checkers and check the guard invariant."""
    baseline_tool = require_baseline_checker(baseline_tool)
    cases = generate_cases()
    validate_approved_diffs(cases)
    rows: list[dict[str, Any]] = []
    violations: list[str] = []
    with tempfile.TemporaryDirectory() as tmp, command_pool(2) as pair_pool:
        baseline_dir = Path(tmp) / "v040"
        candidate_dir = Path(tmp) / "v042"
        baseline_dir.mkdir()
        candidate_dir.mkdir()
        for idx, case in enumerate(cases, 1):
            cid = case["id"]
            baseline_path = baseline_dir / f"{cid}.lean"
            candidate_path = candidate_dir / f"{cid}.lean"
            baseline_path.write_text(case["source"])
            candidate_path.write_text(candidate_spelling(case["source"], baseline_path.name))
            fut_old = pair_pool.submit(run_checker, baseline_tool, baseline_path)
            fut_new = pair_pool.submit(run_checker, candidate_tool, candidate_path)
            old = fut_old.result()
            new = fut_new.result()
            note, case_violations = evaluate_case(case, old, new)
            violations.extend(case_violations)
            rows.append({
                "index": idx,
                "id": cid,
                "category": case["category"],
                "v040_status": case["v040_status"],
                "expected_status": expected_candidate_status(case),
                "note": note,
                "baseline": {
                    "status": old.get("status"),
                    "returncode": old.get("returncode"),
                    "stages": old.get("stages"),
                    "reasons": old.get("reasons", []),
                },
                "candidate": {
                    "status": new.get("status"),
                    "returncode": new.get("returncode"),
                    "stages": new.get("stages"),
                    "reasons": new.get("reasons", []),
                },
            })
            print(
                f"[{idx:03d}/{len(cases)}] {cid:48s} | "
                f"base={str(old.get('status')):12s} | cand={str(new.get('status')):12s} | {note}",
                flush=True,
            )
    summary = summarize_rows(rows)
    print(
        f"Summary: total={summary['total']} exact_matches={summary['exact_matches']} "
        f"(shared_refusals={summary['shared_refusals']}, "
        f"shared_acceptances={summary['shared_acceptances']}) "
        f"approved_stricter_refusals={summary['approved_stricter_refusals']} "
        f"(r676={summary['approved_stricter_r676']}, "
        f"r683_class_i={summary['approved_stricter_r683_class_i']}, "
        f"r683_class_ii={summary['approved_stricter_r683_class_ii']}) "
        f"approved_timeout_fixes={summary['approved_timeout_fixes']} "
        f"violations={len(violations)}",
        flush=True,
    )
    if out_json is not None:
        out_json.write_text(json.dumps(rows, indent=2))
    return rows, violations


class CandidateSpellingTests(unittest.TestCase):
    """The two spellings of each case differ only in statement periods, and the difference matters."""

    def test_every_case_has_a_period_free_spelling_with_identical_proofs(self) -> None:
        for case in generate_cases():
            with self.subTest(case=case["id"]):
                candidate = candidate_spelling(case["source"], f"{case['id']}.lean")
                self.assertLess(len(candidate), len(case["source"]))

    def test_candidate_refuses_the_dotted_spelling_and_accepts_the_derived_one(self) -> None:
        case = next(c for c in generate_cases() if c["id"] == "ctor_and_left_bare_quote")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ctor_and_left_bare_quote.lean"
            path.write_text(case["source"])
            dotted = run_checker(TOOL, path)
            self.assertEqual(dotted["status"], "defective", dotted)
            self.assertTrue(
                any(refuses_statement_period(r["message"]) for r in dotted["reasons"]), dotted
            )
            path.write_text(candidate_spelling(case["source"], path.name))
            derived = run_checker(TOOL, path)
            self.assertEqual(derived["status"], "accepted", derived)
            self.assertEqual(derived["stages"], BOOK, derived)


class JustificationGuardTests(unittest.TestCase):
    """Live differential guard against v0.4.0; refuses to run without ARTA_BASELINE_CHECKER."""

    baseline_tool: Path

    @classmethod
    def setUpClass(cls) -> None:
        try:
            cls.baseline_tool = require_baseline_checker()
        except RuntimeError as exc:
            raise AssertionError(str(exc)) from exc

    def test_live_baseline_differential(self) -> None:
        rows, violations = compare_with_baseline(self.baseline_tool, TOOL)
        self.assertEqual(violations, [], "\n".join(violations))
        summary = summarize_rows(rows)
        self.assertEqual(summary["total"], 311)
        self.assertEqual(summary["shared_refusals"], 181)
        self.assertEqual(summary["shared_acceptances"], 110)
        self.assertEqual(summary["approved_stricter_refusals"], 18)
        self.assertEqual(summary["approved_stricter_r676"], 2)
        self.assertEqual(summary["approved_stricter_r683_class_i"], 10)
        self.assertEqual(summary["approved_stricter_r683_class_ii"], 6)
        self.assertEqual(summary["approved_timeout_fixes"], 2)
        self.assertEqual(summary["violations"], 0)

        # Also check all non-standalone accepted lemmas together in batched book files.
        cases = generate_cases()
        base_batched = [
            c for c in cases
            if expected_candidate_status(c) == "accepted"
            and not c["standalone_only"]
            and not c["category"].startswith("grid_")
        ]
        grid_batched = [
            c for c in cases
            if expected_candidate_status(c) == "accepted"
            and not c["standalone_only"]
            and c["category"].startswith("grid_")
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for fname, preamble, ns_end, batch in (
                ("GuardAcceptedBatch.lean", COMMON_PREAMBLE, "end GuardFamily", base_batched),
                ("GuardGridAcceptedBatch.lean", GRID_PREAMBLE, "end GuardGrid", grid_batched),
            ):
                with self.subTest(batch=fname):
                    combined_src = (
                        preamble + "\n" + "\n".join(c["block"] for c in batch) + f"\n{ns_end}\n"
                    )
                    batch_path = Path(tmp) / fname
                    batch_path.write_text(candidate_spelling(combined_src, fname))
                    rec = run_checker(TOOL, batch_path)
                    self.assertEqual(rec["returncode"], 0, rec)
                    self.assertEqual(rec["status"], "accepted", rec)
                    self.assertEqual(rec["stages"], BOOK, rec)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="Path to baseline v0.4.0 arta-lean binary")
    parser.add_argument("--out", type=Path, help="Optional JSON output path for comparison rows")
    args = parser.parse_args(argv)
    try:
        baseline = require_baseline_checker(args.compare)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    rows, violations = compare_with_baseline(baseline, TOOL, args.out)
    print(f"Compared {len(rows)} cases; violations={len(violations)}")
    for v in violations:
        print(f"VIOLATION: {v}", file=sys.stderr)
    return 1 if violations else 0


if __name__ == "__main__":
    raise SystemExit(main())
