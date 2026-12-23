"""Regression cases from every test file of the four reviews of v0.4.2's justification checks.

Covers all 74 `.lean` files, by the review (R1 to R4) and the commit it read:
  - R1, at 418a9b4: 6 books + 2 non-book probes
  - R2, at 47e649c: 6 books + 2 non-book probes
  - R3, at 8bb71fd: 32 books (4 identical to R2) + 4 probes
  - R4, at cd0c36f: 19 books + 3 non-book probes

Verdicts are pinned to those measured with v0.4.0 and with the v0.4.2 checker at 47e649c, so
any later change of a verdict fails here.

Each source is kept byte for byte as the evidence file wrote it (`sha256_16`), in v0.4.0's dotted
statement spelling. The runners check the period-free v0.4.2 spelling that
`candidate_spelling` derives from it.

IMPORTANT — `KNOWN_WRONG_ACCEPTANCES`:
The six quote-free `.1`/`.2` data-projection files (`r4_direct`, `r4_explicit`, `r4_add`,
`r4_applied`, `r4_uncurried`, `r4_curried`) exploit the pre-existing v0.4.0 `Term.proj`
catch-all in `Opaque.lean:335-336` and are wrongly accepted by both v0.4.0 and 47e649c.
They are pinned here as `accepted` with class `known-wrong-acceptance-projection-hole`
so that the v0.5.0 in-sync soundness round (`isValue` redesign) turns them RED on purpose
when closing the projection hole.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

try:
    from scripts.test_justification_guard import (
        BOOK as BOOK,
        STATUS_EXIT_CODES as STATUS_EXIT_CODES,
        candidate_spelling as candidate_spelling,
        check_record as check_record,
        run_checker as run_checker,
    )
except ImportError:
    from test_justification_guard import (  # type: ignore[import-not-found,no-redef]
        BOOK as BOOK,
        STATUS_EXIT_CODES as STATUS_EXIT_CODES,
        candidate_spelling as candidate_spelling,
        check_record as check_record,
        run_checker as run_checker,
    )

CHECKER = Path(__file__).resolve().parents[1]
TOOL = CHECKER / "arta-lean"

# Six pre-existing v0.4.0/47e649c projection-hole cases accepted wrongly on purpose here
# so the v0.5.0 in-sync soundness round turns them red when closing the hole.
KNOWN_WRONG_ACCEPTANCES: dict[str, str] = {
    "r4_direct": "Pre-existing v0.4.0/47e649c projection hole (Opaque.lean:335-336): quote-free unstated 2-step proof `hqr (hpq hp)` inside `(Subtype.mk ...).1`. Pinned as accepted so the v0.5.0 in-sync soundness round turns this test red on purpose.",
    "r4_explicit": "Pre-existing v0.4.0/47e649c projection hole (Opaque.lean:335-336): `@`-wrapped receiver `(@(Subtype.mk ... (hqr (hpq hp)))).1` hides an unstated proof step. Pinned as accepted so the v0.5.0 in-sync soundness round turns this test red on purpose.",
    "r4_add": "Pre-existing v0.4.0/47e649c projection hole (Opaque.lean:335-336): nested inside `Nat.add ((Subtype.mk ... (hqr (hpq hp))).1) 0`. Pinned as accepted so the v0.5.0 in-sync soundness round turns this test red on purpose.",
    "r4_applied": "Pre-existing v0.4.0/47e649c projection hole (Opaque.lean:335-336): dot-applied projection `(Subtype.mk ... (hqr (hpq hp))).1.add 0`. Pinned as accepted so the v0.5.0 in-sync soundness round turns this test red on purpose.",
    "r4_uncurried": "Pre-existing v0.4.0/47e649c projection hole (Opaque.lean:335-336): tuple projection `(Prod.mk (PLift.up (hqr (hpq hp))) 0).2` hides an unstated proof step. Pinned as accepted so the v0.5.0 in-sync soundness round turns this test red on purpose.",
    "r4_curried": "Pre-existing v0.4.0/47e649c projection hole (Opaque.lean:335-336): curried tuple projection `((Prod.mk (PLift.up (hqr (hpq hp)))) 0).2` hides an unstated proof step. Pinned as accepted so the v0.5.0 in-sync soundness round turns this test red on purpose."
}

KNOWN_UNFIXED_TIMEOUTS: dict[str, str] = {
    "r2_projection_by": "Projected quote with `by` argument hits 200k-heartbeat limit on v0.4.0 and 47e649c.",
    "r3_projection_via_id": "Projected `id ‹…›` with `by` argument hits 200k-heartbeat limit on v0.4.0 and 47e649c.",
}

# Not fixed in v0.4.2: both Scope-cache faults (ArtaReader/Prerequisites.lean:scopeCache) pinned at
# their measured v0.4.2 verdicts beside the six projection-hole acceptances so v0.4.3
# turns them red on purpose when verifying the fix.
KNOWN_SCOPE_CACHE_CASE_B_PINS: dict[str, str] = {
    "scope_cache_b_warm_true": (
        "Case B known wrong refusal (Prerequisites.lean:scopeCache): setting "
        "`backward.whnf.reducibleClassField false` at an earlier `rfl` lemma caches "
        "`patternClasses` without `FieldData.UsesPick`, refusing `FieldData.instUsesPick` "
        "in a later lemma under `true` even though fresh `scopeIn` admits it as plumbing."
    ),
    "scope_cache_b_warm_false": (
        "Case B known wrong acceptance (Prerequisites.lean:scopeCache): setting "
        "`backward.whnf.reducibleClassField true` at an earlier `rfl` lemma caches "
        "`patternClasses` with `FieldData.UsesPick`, admitting `FieldData.instUsesPick` "
        "as plumbing in a later lemma under `false` even though fresh `scopeIn` refuses it."
    ),
}

KNOWN_SCOPE_CACHE_CASE_A_PINS: dict[str, str] = {
    "scope_cache_a_yes_then_no": (
        "Case A known wrong acceptance (Prerequisites.lean:scopeCache): checking `Yes.lean` "
        "then `No.lean` in one Lean process via `RunSolo.lean` shares the `_stdin` cache key "
        "and falsely accepts `No.lean` as resting on `BoxYes`."
    ),
    "scope_cache_a_no_then_yes": (
        "Case A known wrong refusal (Prerequisites.lean:scopeCache): checking `No.lean` "
        "then `Yes.lean` in one Lean process via `RunSolo.lean` shares the `_stdin` cache key "
        "and falsely refuses `Yes.lean`'s `BoxData.wanted`."
    ),
}

APPROVED_STRICTER_REFUSALS: dict[str, str] = {
    "r2_lift_id": "Class (i): `id (PLift.up ‹0 = 0›)` refused at 47e649c (`hasQuote` guard); rewrite by dropping `id`, ascribing `: PLift (0 = 0)`, or naming the fact.",
    "r2_subtype_id": "Class (i): `id (Subtype.mk … ‹0 = 0›)` refused at 47e649c (`hasQuote` guard); rewrite by dropping `id`, ascribing the subtype, or naming the fact.",
    "r3_subst_data": "Class (i): `id (PLift.up ‹a = 0 ∧ b = 0›)` inside `Substituting` refused at 47e649c (`hasQuote` guard).",
}

APPROVED_TIMEOUT_FIXES: dict[str, str] = {
    "r2_projection_bare": "Bare-argument control: `(‹Tag 1 ↔ 0 = 0›).mpr ‹0 = 0›` timed out on v0.4.0 and is accepted on 47e649c.",
}

# All 59 unique arta_book evidence files across Reviews 1–4 (63 files counting 4 R2/R3 aliases).
REVIEW_CASES: tuple[dict[str, Any], ...] = (
    {
        'id': 'r1_literal',
        'review': 'R1-418a9b4',
        'filename': 'Literal.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '653bb5523e217f36',
        'source': 'import ArtaReader\n\nnamespace QuotedPremise\n\narta_book\n\nLemma take_pair (cited: Test, Lemma 1)\n  Suppose 1 = 1 ∧ 0 = 0.\n  Then 2 = 2.\n\nLemma nested\n  Suppose ∀ n : Nat, n = n.\n  Suppose 0 = 0.\n  Then 2 = 2.\nProof\n  Then 2 = 2\n    := take_pair ⟨‹∀ n : Nat, n = n› 1, ‹0 = 0›⟩\n\nend QuotedPremise\n',
    },
    {
        'id': 'r1_plain',
        'review': 'R1-418a9b4',
        'filename': 'Plain.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '35d4ec88df9b5aab',
        'source': 'import ArtaReader\n\nnamespace UnstatedStep\n\narta_book\n\nLemma projection\n  Suppose ∀ n : Nat, n = n.\n  Suppose 0 = 0.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := And.left ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩\n\nend UnstatedStep\n',
    },
    {
        'id': 'r1_plain_literal',
        'review': 'R1-418a9b4',
        'filename': 'PlainLiteral.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'a183da76f9d140d1',
        'source': 'import ArtaReader\n\nnamespace UnstatedStep\n\narta_book\n\nLemma projection\n  Suppose ∀ n : Nat, n = n.\n  Suppose 0 = 0.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := And.left ⟨‹∀ n : Nat, n = n› 1, ‹0 = 0›⟩\n\nend UnstatedStep\n',
    },
    {
        'id': 'r1_poly',
        'review': 'R1-418a9b4',
        'filename': 'Poly.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '8b6037af58b3b3d4',
        'source': 'import ArtaReader\n\nnamespace QuotedPremise\n\narta_book\n\nLemma take_pair (cited: Test, Lemma 1)\n  Suppose 1 = 1 ∧ 0 = 0.\n  Then 2 = 2.\n\nLemma nested\n  Suppose 1 = 1.\n  Suppose 0 = 0.\n  Then 2 = 2.\nProof\n  Then 2 = 2\n    := take_pair ⟨Function.const Nat ‹1 = 1› (Nat.succ 0), ‹0 = 0›⟩\n\nend QuotedPremise\n',
    },
    {
        'id': 'r1_quoted_premise',
        'review': 'R1-418a9b4',
        'filename': 'QuotedPremise.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '0888bf93d21ff17d',
        'source': 'import ArtaReader\n\nnamespace QuotedPremise\n\narta_book\n\nLemma take_pair (cited: Test, Lemma 1)\n  Suppose 1 = 1 ∧ 0 = 0.\n  Then 2 = 2.\n\nLemma nested\n  Suppose ∀ n : Nat, n = n.\n  Suppose 0 = 0.\n  Then 2 = 2.\nProof\n  Then 2 = 2\n    := take_pair ⟨‹∀ n : Nat, n = n› (Nat.succ 0), ‹0 = 0›⟩\n\nend QuotedPremise\n',
    },
    {
        'id': 'r1_stated',
        'review': 'R1-418a9b4',
        'filename': 'Stated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '83f34ac6c9aadb10',
        'source': 'import ArtaReader\n\nnamespace QuotedPremise\n\narta_book\n\nLemma take_pair (cited: Test, Lemma 1)\n  Suppose 1 = 1 ∧ 0 = 0.\n  Then 2 = 2.\n\nLemma nested\n  Suppose 1 = 1.\n  Suppose 0 = 0.\n  Then 2 = 2.\nProof\n  Then 2 = 2\n    := take_pair ⟨‹1 = 1›, ‹0 = 0›⟩\n\nend QuotedPremise\n',
    },
    {
        'id': 'r2_lift_bare',
        'review': 'R2-47e649c',
        'filename': 'LiftBare.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '310fa595889b5345',
        'source': 'import ArtaReader\n\nnamespace LiftedValue\n\narta_book\n\nLemma use_data (cited: Test, Lemma 1)\n  Let x ∈ PLift (0 = 0).\n  Then 1 = 1.\n\nLemma lifted\n  Suppose 0 = 0.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := use_data (PLift.up ‹0 = 0›)\n\nend LiftedValue\n',
    },
    {
        'id': 'r2_lift_id',
        'review': 'R2-47e649c',
        'filename': 'LiftId.lean',
        'aliases': ('R3-8bb71fd/LiftId.lean',),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'approved-stricter-refusal-r683-class-i',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '6e75ff3b5ffa5e12',
        'source': 'import ArtaReader\n\nnamespace LiftedValue\n\narta_book\n\nLemma use_data (cited: Test, Lemma 1)\n  Let x ∈ PLift (0 = 0).\n  Then 1 = 1.\n\nLemma lifted\n  Suppose 0 = 0.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := use_data (id (PLift.up ‹0 = 0›))\n\nend LiftedValue\n',
    },
    {
        'id': 'r2_lift_typed',
        'review': 'R2-47e649c',
        'filename': 'LiftTyped.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': 'e42afce27d63fa5f',
        'source': 'import ArtaReader\n\nnamespace LiftedValue\n\narta_book\n\nLemma use_data (cited: Test, Lemma 1)\n  Let x ∈ PLift (0 = 0).\n  Then 1 = 1.\n\nLemma lifted\n  Suppose 0 = 0.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := use_data (id (PLift.up ‹0 = 0›) : PLift (0 = 0))\n\nend LiftedValue\n',
    },
    {
        'id': 'r2_projection_bare',
        'review': 'R2-47e649c',
        'filename': 'ProjectionBare.lean',
        'aliases': ('R3-8bb71fd/ProjectionBare.lean',),
        'v040_status': 'inconclusive',
        'v040_strict_status': 'inconclusive',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'approved-timeout-fix',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '4f503e3d22057563',
        'source': 'import ArtaReader\n\nnamespace ProjectedQuote\n\nprivate def spin : Nat → Nat → Nat\n  | 0, k => k\n  | n + 1, k => spin n (k + 1) + spin n (k + 2)\n\nprivate def Tag (a : Nat) : Prop := spin 18 a = 0\n\narta_book\n\nLemma next_iff (cited: Test, Lemma 1)\n  Suppose Tag 0 ↔ 0 = 0.\n  Then Tag 1 ↔ 0 = 0.\n\nLemma use_iff\n  Suppose Tag 0 ↔ 0 = 0.\n  Suppose 0 = 0.\n  Then Tag 1.\nProof\n  We have Tag 1 ↔ 0 = 0\n    := next_iff ‹Tag 0 ↔ 0 = 0›\n  Then Tag 1\n    := (‹Tag 1 ↔ 0 = 0›).mpr ‹0 = 0›\n\nend ProjectedQuote\n',
    },
    {
        'id': 'r2_projection_by',
        'review': 'R2-47e649c',
        'filename': 'ProjectionBy.lean',
        'aliases': ('R3-8bb71fd/ProjectionBy.lean',),
        'v040_status': 'inconclusive',
        'v040_strict_status': 'inconclusive',
        'expected_status': 'inconclusive',
        'expected_strict_status': 'inconclusive',
        'verdict_class': 'known-unfixed-timeout-r2-f1',
        'expected_reason_codes': ('heartbeat-limit',),
        'expected_strict_reason_codes': ('heartbeat-limit',),
        'sha256_16': 'a4412873fddca793',
        'source': 'import ArtaReader\n\nnamespace ProjectedQuote\n\nprivate def spin : Nat → Nat → Nat\n  | 0, k => k\n  | n + 1, k => spin n (k + 1) + spin n (k + 2)\n\nprivate def Tag (a : Nat) : Prop := spin 18 a = 0\n\narta_book\n\nLemma next_iff (cited: Test, Lemma 1)\n  Suppose Tag 0 ↔ 0 = 0.\n  Then Tag 1 ↔ 0 = 0.\n\nLemma use_iff\n  Suppose Tag 0 ↔ 0 = 0.\n  Suppose 0 = 0.\n  Then Tag 1.\nProof\n  We have Tag 1 ↔ 0 = 0\n    := next_iff ‹Tag 0 ↔ 0 = 0›\n  Then Tag 1\n    := (‹Tag 1 ↔ 0 = 0›).mpr (by exact ‹0 = 0›)\n\nend ProjectedQuote\n',
    },
    {
        'id': 'r2_subtype_id',
        'review': 'R2-47e649c',
        'filename': 'SubtypeId.lean',
        'aliases': ('R3-8bb71fd/SubtypeId.lean',),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'approved-stricter-refusal-r683-class-i',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '65106844b031dc3a',
        'source': 'import ArtaReader\n\nnamespace LiftedValue\n\narta_book\n\nLemma use_data (cited: Test, Lemma 1)\n  Let x ∈ Subtype (fun n : Nat ↦ n = 0).\n  Then 1 = 1.\n\nLemma lifted\n  Suppose 0 = 0.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := use_data (id (Subtype.mk (p := fun n : Nat ↦ n = 0) 0 ‹0 = 0›))\n\nend LiftedValue\n',
    },
    {
        'id': 'r3_explicit',
        'review': 'R3-8bb71fd',
        'filename': 'Explicit.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend', 'prose', 'prose'),
        'sha256_16': '81d64af510e3f2e8',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0, and call this hzero.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair.\n  Then 1 = 1.\nProof\n  By hzero and hpair, 1 = 1\n    := And.left (hpair ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_hypothesis',
        'review': 'R3-8bb71fd',
        'filename': 'Hypothesis.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'a9f5ba32ea41e46c',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  0 = 0 → (0 = 0 → 1 = 1 ∧ 2 = 2) → 1 = 1.\nProof\n  Suppose 0 = 0, and call this hzero\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair\n  By hzero and hpair, 1 = 1\n    := And.left (this ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_hypothesis_named',
        'review': 'R3-8bb71fd',
        'filename': 'HypothesisNamed.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '6f80bc02b437fd83',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  0 = 0 → (0 = 0 → 1 = 1 ∧ 2 = 2) → 1 = 1.\nProof\n  Suppose 0 = 0, and call this hzero\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair\n  By hzero and hpair, 1 = 1\n    := And.left (hpair ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_hypothesis_stated',
        'review': 'R3-8bb71fd',
        'filename': 'HypothesisStated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': 'ccb08fb467d348d5',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  0 = 0 → (0 = 0 → 1 = 1 ∧ 2 = 2) → 1 = 1.\nProof\n  Suppose 0 = 0, and call this hzero\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair\n  By hzero and hpair, 1 = 1 ∧ 2 = 2\n    := this ‹0 = 0›\n  Then 1 = 1\n    := And.left ‹1 = 1 ∧ 2 = 2›\n\nend Nested\n',
    },
    {
        'id': 'r3_implication',
        'review': 'R3-8bb71fd',
        'filename': 'Implication.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '00429032743caec1',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Suppose p.\n  Then (q → r) → (p → q) → r.\nProof\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hqr and hpq, r\n    := hqr (this ‹p›)\n\nend Nested\n',
    },
    {
        'id': 'r3_implication_named',
        'review': 'R3-8bb71fd',
        'filename': 'ImplicationNamed.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'd36aaaa9e49e80d1',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Suppose p.\n  Then (q → r) → (p → q) → r.\nProof\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hqr and hpq, r\n    := hqr (hpq ‹p›)\n\nend Nested\n',
    },
    {
        'id': 'r3_implication_stated',
        'review': 'R3-8bb71fd',
        'filename': 'ImplicationStated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '16112b966f99571f',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Suppose p.\n  Then (q → r) → (p → q) → r.\nProof\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hpq, q\n    := this ‹p›\n  By hqr, r\n    := hqr ‹q›\n\nend Nested\n',
    },
    {
        'id': 'r3_implicit',
        'review': 'R3-8bb71fd',
        'filename': 'Implicit.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend', 'prose', 'prose'),
        'sha256_16': '1efb849e1e1a3e14',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0, and call this hzero.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair.\n  Then 1 = 1.\nProof\n  By hzero and hpair, 1 = 1\n    := And.left (this ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_no_quote_arg',
        'review': 'R3-8bb71fd',
        'filename': 'NoQuoteArg.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend', 'prose', 'prose'),
        'sha256_16': 'f916d697d90662bf',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0, and call this hzero.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair.\n  Then 1 = 1.\nProof\n  By hzero and hpair, 1 = 1\n    := And.left (this hzero)\n\nend Nested\n',
    },
    {
        'id': 'r3_projection_via_id',
        'review': 'R3-8bb71fd',
        'filename': 'ProjectionViaId.lean',
        'aliases': (),
        'v040_status': 'inconclusive',
        'v040_strict_status': 'inconclusive',
        'expected_status': 'inconclusive',
        'expected_strict_status': 'inconclusive',
        'verdict_class': 'known-unfixed-timeout-r2-f1',
        'expected_reason_codes': ('heartbeat-limit',),
        'expected_strict_reason_codes': ('heartbeat-limit',),
        'sha256_16': '0431142e3452af35',
        'source': 'import ArtaReader\n\nnamespace ProjectedQuote\n\nprivate def spin : Nat → Nat → Nat\n  | 0, k => k\n  | n + 1, k => spin n (k + 1) + spin n (k + 2)\n\nprivate def Tag (a : Nat) : Prop := spin 18 a = 0\n\narta_book\n\nLemma next_iff (cited: Test, Lemma 1)\n  Suppose Tag 0 ↔ 0 = 0.\n  Then Tag 1 ↔ 0 = 0.\n\nLemma use_iff\n  Suppose Tag 0 ↔ 0 = 0.\n  Suppose 0 = 0.\n  Then Tag 1.\nProof\n  We have Tag 1 ↔ 0 = 0\n    := next_iff ‹Tag 0 ↔ 0 = 0›\n  Then Tag 1\n    := (id ‹Tag 1 ↔ 0 = 0›).mpr (by exact ‹0 = 0›)\n\nend ProjectedQuote\n',
    },
    {
        'id': 'r3_proof_id',
        'review': 'R3-8bb71fd',
        'filename': 'ProofId.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'c570f28a9c8cf027',
        'source': 'import ArtaReader\n\nnamespace ProofId\n\narta_book\n\nLemma left\n  Suppose 0 = 0 ∧ 0 = 0.\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := And.left (id ‹0 = 0 ∧ 0 = 0›)\n\nend ProofId\n',
    },
    {
        'id': 'r3_proof_id_bare',
        'review': 'R3-8bb71fd',
        'filename': 'ProofIdBare.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '7228810104e60022',
        'source': 'import ArtaReader\n\nnamespace ProofIdBare\n\narta_book\n\nLemma left\n  Suppose 0 = 0 ∧ 0 = 0.\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := And.left ‹0 = 0 ∧ 0 = 0›\n\nend ProofIdBare\n',
    },
    {
        'id': 'r3_proof_id_named',
        'review': 'R3-8bb71fd',
        'filename': 'ProofIdNamed.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '8378e955d0fa0d1e',
        'source': 'import ArtaReader\n\nnamespace ProofIdNamed\n\narta_book\n\nLemma left\n  Suppose 0 = 0 ∧ 0 = 0.\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := And.left (self := id ‹0 = 0 ∧ 0 = 0›)\n\nend ProofIdNamed\n',
    },
    {
        'id': 'r3_proof_id_nested',
        'review': 'R3-8bb71fd',
        'filename': 'ProofIdNested.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '230a407916e5e053',
        'source': 'import ArtaReader\n\nnamespace ProofIdNested\n\narta_book\n\nLemma left\n  Suppose 0 = 0 ∧ 0 = 0.\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := And.left (id (id ‹0 = 0 ∧ 0 = 0›))\n\nend ProofIdNested\n',
    },
    {
        'id': 'r3_proof_id_projected',
        'review': 'R3-8bb71fd',
        'filename': 'ProofIdProjected.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'c88666798bf496ee',
        'source': 'import ArtaReader\n\nnamespace ProofIdProjected\n\narta_book\n\nLemma left\n  Suppose 0 = 0 ∧ 0 = 0.\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := And.left ((id (PLift.up ‹0 = 0 ∧ 0 = 0›)).down)\n\nend ProofIdProjected\n',
    },
    {
        'id': 'r3_quoted_head',
        'review': 'R3-8bb71fd',
        'filename': 'QuotedHead.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '3c1c177e53bbd836',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := And.left (‹0 = 0 → 1 = 1 ∧ 2 = 2› ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_split_direct',
        'review': 'R3-8bb71fd',
        'filename': 'SplitDirect.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '4b39c7a6e52f05ed',
        'source': 'import ArtaReader\nopen Lean Meta Elab Term\n\nprivate inductive PairProp (A B : Prop) : Prop\n  | left : A → PairProp A B\n  | right : B → PairProp A B\n\nprivate theorem PairProp.route {A B C : Prop} (h : PairProp A B) (ha : A → C) (hb : B → C) : C :=\n  PairProp.rec ha hb h\n\nnamespace Route\n\narta_book\n\nLemma hidden_split\n  Suppose PairProp (0 = 0) (0 = 0).\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := (‹PairProp (0 = 0) (0 = 0)›).route (fun h ↦ h) (fun h ↦ h)\n\nend Route\n',
    },
    {
        'id': 'r3_split_via_id',
        'review': 'R3-8bb71fd',
        'filename': 'SplitViaId.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '1505026e1db385e3',
        'source': 'import ArtaReader\nopen Lean Meta Elab Term\n\nprivate inductive PairProp (A B : Prop) : Prop\n  | left : A → PairProp A B\n  | right : B → PairProp A B\n\nprivate theorem PairProp.route {A B C : Prop} (h : PairProp A B) (ha : A → C) (hb : B → C) : C :=\n  PairProp.rec ha hb h\n\nnamespace Route\n\narta_book\n\nLemma hidden_split\n  Suppose PairProp (0 = 0) (0 = 0).\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := (id ‹PairProp (0 = 0) (0 = 0)›).route (fun h ↦ h) (fun h ↦ h)\n\nend Route\n',
    },
    {
        'id': 'r3_split_via_id_tactic',
        'review': 'R3-8bb71fd',
        'filename': 'SplitViaIdTactic.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '8cf6bbe8a908982b',
        'source': 'import ArtaReader\nopen Lean Meta Elab Term\n\nprivate inductive PairProp (A B : Prop) : Prop\n  | left : A → PairProp A B\n  | right : B → PairProp A B\n\nprivate theorem PairProp.route {A B C : Prop} (h : PairProp A B) (ha : A → C) (hb : B → C) : C :=\n  PairProp.rec ha hb h\n\nnamespace Route\n\narta_book\n\nLemma hidden_split\n  Suppose PairProp (0 = 0) (0 = 0).\n  Then 0 = 0.\nProof\n  Then 0 = 0\n    := by exact (id ‹PairProp (0 = 0) (0 = 0)›).route (fun h ↦ h) (fun h ↦ h)\n\nend Route\n',
    },
    {
        'id': 'r3_stated_pair',
        'review': 'R3-8bb71fd',
        'filename': 'StatedPair.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'defective',
        'expected_status': 'accepted',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': ('prose', 'prose'),
        'sha256_16': '7dc141dc853415ee',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0, and call this hzero.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair.\n  Then 1 = 1.\nProof\n  By hzero and hpair, 1 = 1 ∧ 2 = 2\n    := this ‹0 = 0›\n  Then 1 = 1\n    := And.left ‹1 = 1 ∧ 2 = 2›\n\nend Nested\n',
    },
    {
        'id': 'r3_stated_unnamed',
        'review': 'R3-8bb71fd',
        'filename': 'StatedUnnamed.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': 'f2ffe8ac1712dcde',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2.\n  Then 1 = 1.\nProof\n  We have 1 = 1 ∧ 2 = 2\n    := this ‹0 = 0›\n  Then 1 = 1\n    := And.left ‹1 = 1 ∧ 2 = 2›\n\nend Nested\n',
    },
    {
        'id': 'r3_subst_bare',
        'review': 'R3-8bb71fd',
        'filename': 'SubstBare.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '9b40c337edcd0a5f',
        'source': 'import ArtaReader\n\nnamespace SubstBare\n\narta_book\n\nLemma together\n  Let a, b ∈ Nat.\n  Suppose (a = 0 ∧ b = 0) ∧ 0 = 0.\n  Suppose a = 0 ∧ b = 0.\n  Then a = b.\nProof\n  Substituting 0 for a and 0 for b\n    := And.left ‹(a = 0 ∧ b = 0) ∧ 0 = 0›\n  Then 0 = 0\n    := rfl\n\nend SubstBare\n',
    },
    {
        'id': 'r3_subst_data',
        'review': 'R3-8bb71fd',
        'filename': 'SubstData.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'approved-stricter-refusal-r683-class-i',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '9b51341265896fde',
        'source': 'import ArtaReader\n\nnamespace SubstData\n\narta_book\n\nLemma together\n  Let a, b ∈ Nat.\n  Suppose (a = 0 ∧ b = 0) ∧ 0 = 0.\n  Suppose a = 0 ∧ b = 0.\n  Then a = b.\nProof\n  Substituting 0 for a and 0 for b\n    := PLift.down (id (PLift.up ‹a = 0 ∧ b = 0›))\n  Then 0 = 0\n    := rfl\n\nend SubstData\n',
    },
    {
        'id': 'r3_subst_proof',
        'review': 'R3-8bb71fd',
        'filename': 'SubstProof.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'ad54ea9c4ecc12db',
        'source': 'import ArtaReader\n\nnamespace SubstProof\n\narta_book\n\nLemma together\n  Let a, b ∈ Nat.\n  Suppose (a = 0 ∧ b = 0) ∧ 0 = 0.\n  Suppose a = 0 ∧ b = 0.\n  Then a = b.\nProof\n  Substituting 0 for a and 0 for b\n    := And.left (id ‹(a = 0 ∧ b = 0) ∧ 0 = 0›)\n  Then 0 = 0\n    := rfl\n\nend SubstProof\n',
    },
    {
        'id': 'r3_tactic',
        'review': 'R3-8bb71fd',
        'filename': 'Tactic.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend', 'prose', 'prose'),
        'sha256_16': '4f0ca94ac09ef58c',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0, and call this hzero.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2, and call this hpair.\n  Then 1 = 1.\nProof\n  By hzero and hpair, 1 = 1\n    := by exact And.left (this ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_this_cited',
        'review': 'R3-8bb71fd',
        'filename': 'ThisCited.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '83787079583a5db4',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma finish (cited: Test, Lemma 1)\n  Suppose 1 = 1.\n  Then 2 = 2.\n\nLemma demo\n  Suppose 0 = 0.\n  Suppose 0 = 0 → 1 = 1.\n  Then 2 = 2.\nProof\n  Then 2 = 2\n    := finish (this ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r3_this_cited_stated',
        'review': 'R3-8bb71fd',
        'filename': 'ThisCitedStated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': 'd07a44bc07678d2a',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma finish (cited: Test, Lemma 1)\n  Suppose 1 = 1.\n  Then 2 = 2.\n\nLemma demo\n  Suppose 0 = 0.\n  Suppose 0 = 0 → 1 = 1.\n  Then 2 = 2.\nProof\n  We have 1 = 1\n    := this ‹0 = 0›\n  Then 2 = 2\n    := finish ‹1 = 1›\n\nend Nested\n',
    },
    {
        'id': 'r3_unnamed',
        'review': 'R3-8bb71fd',
        'filename': 'Unnamed.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'e929f893e546b4a0',
        'source': 'import ArtaReader\n\nnamespace Nested\n\narta_book\n\nLemma demo\n  Suppose 0 = 0.\n  Suppose 0 = 0 → 1 = 1 ∧ 2 = 2.\n  Then 1 = 1.\nProof\n  Then 1 = 1\n    := And.left (this ‹0 = 0›)\n\nend Nested\n',
    },
    {
        'id': 'r4_add',
        'review': 'R5-cd0c36f',
        'filename': 'Add.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'known-wrong-acceptance-projection-hole',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '5220412eb2fd6ae3',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, s\n    := use_nat s (Nat.add ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq hp))).1) 0)\n\nend Receiver\n',
    },
    {
        'id': 'r4_applied',
        'review': 'R5-cd0c36f',
        'filename': 'Applied.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'known-wrong-acceptance-projection-hole',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '7ea386c3d1649699',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, s\n    := use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq hp))).1.add 0)\n\nend Receiver\n',
    },
    {
        'id': 'r4_applied_head',
        'review': 'R5-cd0c36f',
        'filename': 'AppliedHead.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'ded4a09902b5ce49',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := ((Function.const Nat (PLift.up (hqr (this hp))), 0).1 0 : PLift r).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_applied_head_untyped',
        'review': 'R5-cd0c36f',
        'filename': 'AppliedHeadUntyped.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '8ab9bd4c7703de85',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := ((Function.const Nat (PLift.up (hqr (this hp))), 0).1 0).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_applied_stated',
        'review': 'R5-cd0c36f',
        'filename': 'AppliedStated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '9565ce77c84340df',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp and hpq, q, and call this hq\n    := hpq hp\n  By hqr and hq, r, and call this hr\n    := hqr hq\n  By hr, s\n    := use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 hr).1.add 0)\n\nend Receiver\n',
    },
    {
        'id': 'r4_const_curried',
        'review': 'R5-cd0c36f',
        'filename': 'ConstCurried.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '0a504bb01e64703d',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := ((Function.const Nat (PLift.up (hqr (this hp)))) 0 : PLift r).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_const_flat',
        'review': 'R5-cd0c36f',
        'filename': 'ConstFlat.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '741ee8d9355aecd6',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := (Function.const Nat (PLift.up (hqr (this hp))) 0 : PLift r).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_const_untyped',
        'review': 'R5-cd0c36f',
        'filename': 'ConstUntyped.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '9dd57d3958a6a2d4',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := ((Function.const Nat (PLift.up (hqr (this hp)))) 0).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_curried',
        'review': 'R5-cd0c36f',
        'filename': 'Curried.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'known-wrong-acceptance-projection-hole',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': 'a926a6abd9c5ed34',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, s\n    := use_nat s (((Prod.mk (PLift.up (hqr (hpq hp)))) 0).2)\n\nend Receiver\n',
    },
    {
        'id': 'r4_direct',
        'review': 'R5-cd0c36f',
        'filename': 'Direct.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'known-wrong-acceptance-projection-hole',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': 'fc231fb7fbe38084',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, s\n    := use_nat s ((Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq hp))).1)\n\nend Receiver\n',
    },
    {
        'id': 'r4_explicit',
        'review': 'R5-cd0c36f',
        'filename': 'Explicit.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'known-wrong-acceptance-projection-hole',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '95f910671b162ea4',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, s\n    := use_nat s ((@(Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq hp)))).1)\n\nend Receiver\n',
    },
    {
        'id': 'r4_lift_at',
        'review': 'R5-cd0c36f',
        'filename': 'LiftAt.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '555d1a2d653f6570',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := (@(PLift.up (hqr (hpq hp)))).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_lift_paren',
        'review': 'R5-cd0c36f',
        'filename': 'LiftParen.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '1e86625bf700abd0',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := ((PLift.up (hqr (hpq hp)))).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_lift_stated',
        'review': 'R5-cd0c36f',
        'filename': 'LiftStated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '5159505f42848851',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp and hpq, q, and call this hq\n    := hpq hp\n  By hqr and hq, r\n    := (PLift.up (hqr hq)).down\n\nend Receiver\n',
    },
    {
        'id': 'r4_plain',
        'review': 'R5-cd0c36f',
        'filename': 'Plain.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': 'c9ac466d6de76c22',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := hqr (hpq hp)\n\nend Receiver\n',
    },
    {
        'id': 'r4_plain_stated',
        'review': 'R5-cd0c36f',
        'filename': 'PlainStated.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'shared-acceptance',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '9fe08a4fcc31e675',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp and hpq, q, and call this hq\n    := hpq hp\n  By hqr and hq, r\n    := hqr hq\n\nend Receiver\n',
    },
    {
        'id': 'r4_subtype',
        'review': 'R5-cd0c36f',
        'filename': 'Subtype.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '1f8d36340671ea47',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := (Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq hp))).property\n\nend Receiver\n',
    },
    {
        'id': 'r4_uncurried',
        'review': 'R5-cd0c36f',
        'filename': 'Uncurried.lean',
        'aliases': (),
        'v040_status': 'accepted',
        'v040_strict_status': 'accepted',
        'expected_status': 'accepted',
        'expected_strict_status': 'accepted',
        'verdict_class': 'known-wrong-acceptance-projection-hole',
        'expected_reason_codes': (),
        'expected_strict_reason_codes': (),
        'sha256_16': '28557e5e1046cada',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma use_nat (cited: Test, Lemma 1)\n  Let S : Prop.\n  Let n ∈ Nat.\n  Then S.\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Let s : Prop.\n  Then p → (q → r) → (p → q) → s.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, s\n    := use_nat s ((Prod.mk (PLift.up (hqr (hpq hp))) 0).2)\n\nend Receiver\n',
    },
    {
        'id': 'r4_update',
        'review': 'R5-cd0c36f',
        'filename': 'Update.lean',
        'aliases': (),
        'v040_status': 'defective',
        'v040_strict_status': 'defective',
        'expected_status': 'defective',
        'expected_strict_status': 'defective',
        'verdict_class': 'shared-refusal',
        'expected_reason_codes': ('frontend',),
        'expected_strict_reason_codes': ('frontend',),
        'sha256_16': '5429082e78fe2cb1',
        'source': 'import ArtaReader\n\nnamespace Receiver\n\narta_book\n\nLemma demo\n  Let p : Prop.\n  Let q : Prop.\n  Let r : Prop.\n  Then p → (q → r) → (p → q) → r.\nProof\n  Suppose p, and call this hp\n  Suppose q → r, and call this hqr\n  Suppose p → q, and call this hpq\n  By hp, hqr and hpq, r\n    := ({ (Subtype.mk (p := fun _ : Nat ↦ r) 0 (hqr (hpq hp))) with val := 1 } : Subtype (fun _ : Nat ↦ r)).property\n\nend Receiver\n',
    },
)

# All 11 non-book diagnostic Lean probes across Reviews 1–4 (accounting for all 74 .lean files).
NON_BOOK_DIAGNOSTIC_PROBES: tuple[dict[str, Any], ...] = (
    {
        'review': 'R1-418a9b4',
        'filename': 'Alias.lean',
        'kind': 'diagnostic-superseded',
        'sha256_16': '8d0260d7c151676a',
        'note': 'Asserts the R1 418a9b4 bug (`answer == newer`), fixed at 07d2176/47e649c; superseded by R2-47e649c/Alias.lean.',
        'source': None,
    },
    {
        'review': 'R1-418a9b4',
        'filename': 'Compare.lean',
        'kind': 'diagnostic-cli',
        'sha256_16': 'c92cec1c5063a3d8',
        'note': 'Standalone compiled-olean diff utility (takes two olean directories on argv), not an arta_book file.',
        'source': None,
    },
    {
        'review': 'R2-47e649c',
        'filename': 'Alias.lean',
        'kind': 'diagnostic-runnable',
        'sha256_16': '58c75e5c7f616b24',
        'note': 'Meta #eval probe asserting structural tier (earlier True) wins over newer reducible abbreviation.',
        'source': 'import ArtaReader\nimport ArtaCore.Host\nopen Lean Meta Elab Term\n\nabbrev ReviewAlias : Prop := True\n#eval show TermElabM Unit from do\n  let p := Lean.mkConst ``True\n  withLocalDeclD `earlier p fun earlier =>\n    withLocalDeclD `newer (Lean.mkConst ``ReviewAlias) fun newer => do\n      let some host ← ArtaCore.quotedFact? (← getLCtx) p | throwError "no indexed quote"\n      let some known ← Arta.knownFact? p | throwError "no book fact"\n      let e ← elabTerm (← `(‹True›)) (some p)\n      synthesizeSyntheticMVarsNoPostponing\n      let answer ← instantiateMVars e\n      IO.println s!"indexed = {host.userName}, knownFact? = {known.userName}, book quote = {← ppExpr answer}"\n      unless host.fvarId == earlier.fvarId! && answer == earlier && known.fvarId == earlier.fvarId! do\n        throwError m!"expected {earlier} with newer alias {newer}"\n',
    },
    {
        'review': 'R2-47e649c',
        'filename': 'ProjectionCount.lean',
        'kind': 'diagnostic-runnable',
        'sha256_16': 'ea583f28b5e83a5f',
        'note': 'Meta #eval probe counting quotedFactFallbacks in Justification.resolve: 0 on bare arg, 1 on `by exact` at 47e649c (with a `by` argument, the quoted fact is still looked up before the proof).',
        'source': 'import ArtaReader\nopen Lean Meta Elab Term\n\nprivate def Wrapper : Prop := True ↔ True\n\n-- A successful quotation of True ↔ True must use Tier 3. Only classify syntax.\n#eval show TermElabM Unit from do\n  withLocalDeclD `alias (Lean.mkConst ``Wrapper) fun _ => do\n    for src in ["(‹True ↔ True›).mp True.intro", "(‹True ↔ True›).mp (by exact True.intro)"] do\n      let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term src\n      for permissive in [false, true] do\n        Arta.quotedFactFallbacks.set (some 0)\n        discard <| Arta.Justification.resolve stx (permissive := permissive)\n        let some calls ← Arta.quotedFactFallbacks.get | throwError "counter lost"\n        IO.println s!"permissive={permissive} calls={calls}  {src}"\n    Arta.quotedFactFallbacks.set none\n',
    },
    {
        'review': 'R3-8bb71fd',
        'filename': 'Branches.lean',
        'kind': 'diagnostic-runnable',
        'sha256_16': '816790e7a16a36b4',
        'note': 'Meta #eval probe asserting PairProp.route split classification and quotedFactFallbacks=1 on both receivers in both modes plus positive control at 47e649c.',
        'source': 'import ArtaReader\nopen Lean Meta Elab Term\n\nprivate inductive PairProp (A B : Prop) : Prop\n  | left : A → PairProp A B\n  | right : B → PairProp A B\n\nprivate theorem PairProp.route {A B C : Prop} (h : PairProp A B) (ha : A → C) (hb : B → C) : C :=\n  PairProp.rec ha hb h\n\nprivate def Wrapped : Prop := PairProp True True\n\n#eval show TermElabM Unit from do\n  withLocalDeclD `alias (Lean.mkConst ``Wrapped) fun _ => do\n    for src in ["(‹PairProp True True›).route (fun h ↦ h) (fun h ↦ h)",\n                "(id ‹PairProp True True›).route (fun h ↦ h) (fun h ↦ h)"] do\n      let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term src\n      for permissive in [false, true] do\n        Arta.quotedFactFallbacks.set (some 0)\n        let (elim, _) ← Arta.Justification.resolve stx (permissive := permissive)\n        let head := Arta.Justification.headCore (Arta.Justification.flattenApp stx)[0]\n        let some calls ← Arta.quotedFactFallbacks.get | throwError "counter disabled"\n        IO.println s!"permissive={permissive} calls={calls} classifiedAsSplit={elim head} {src}"\n    Arta.quotedFactFallbacks.set (some 0)\n    discard <| elabTerm (← `(‹PairProp True True›)) none\n    synthesizeSyntheticMVarsNoPostponing\n    let some calls ← Arta.quotedFactFallbacks.get | throwError "counter disabled"\n    IO.println s!"positive control, real quotation calls={calls}"\n    Arta.quotedFactFallbacks.set none\n',
    },
    {
        'review': 'R3-8bb71fd',
        'filename': 'Deferred.lean',
        'kind': 'diagnostic-absent-at-47e649c',
        'sha256_16': '73b9e349b93a8d50',
        'note': 'Calls 2ff5f22/8bb71fd `deferQuoted` and `hasUndecidedQuoteCandidate`, which do not exist on 47e649c.',
        'source': None,
    },
    {
        'review': 'R3-8bb71fd',
        'filename': 'ImplicationShape.lean',
        'kind': 'diagnostic-absent-at-47e649c',
        'sha256_16': 'cb37303c2fb54151',
        'note': 'Calls 2ff5f22/8bb71fd `deferQuoted` and `hasUndecidedQuoteCandidate`, which do not exist on 47e649c.',
        'source': None,
    },
    {
        'review': 'R3-8bb71fd',
        'filename': 'ProjectionCount.lean',
        'kind': 'diagnostic-alias',
        'sha256_16': 'ea583f28b5e83a5f',
        'note': 'Byte-identical to R2-47e649c/ProjectionCount.lean.',
        'source': None,
    },
    {
        'review': 'R5-cd0c36f',
        'filename': 'Appscd0c36f.lean',
        'kind': 'diagnostic-absent-at-47e649c',
        'sha256_16': 'a8c496d19e935d3b',
        'note': 'Imports scratch module Rcd0c36f built from cd0c36f Opaque.lean, absent on 47e649c.',
        'source': None,
    },
    {
        'review': 'R5-cd0c36f',
        'filename': 'Checkcd0c36f.lean',
        'kind': 'diagnostic-absent-at-47e649c',
        'sha256_16': '57cdd240a70f9d09',
        'note': 'Imports scratch module Rcd0c36f built from cd0c36f Opaque.lean, absent on 47e649c.',
        'source': None,
    },
    {
        'review': 'R5-cd0c36f',
        'filename': 'Inspect.lean',
        'kind': 'diagnostic-absent-at-47e649c',
        'sha256_16': '213466314d0bd484',
        'note': 'Helper fragment calling `hasProjectedBranch` (introduced in 2ff5f22, absent on 47e649c).',
        'source': None,
    },
)

def run_check_case(tool: Path, path: Path, strict: bool = False) -> dict[str, Any]:
    return run_checker(tool, path, strict=strict)


def check_case_verdict(case: dict[str, Any], record: object, strict: bool = False) -> list[str]:
    cid = case["id"]
    mode = "strict" if strict else "default"
    exp_status = case["expected_strict_status"] if strict else case["expected_status"]
    exp_codes = list(case["expected_strict_reason_codes"] if strict else case["expected_reason_codes"])
    require_justification = exp_status == "defective" and any(c != "prose" for c in exp_codes)
    errors = check_record(
        cid,
        mode,
        record,
        require_justification_refusal=require_justification,
    )
    if not isinstance(record, dict):
        return errors
    status = record.get("status")
    rc = record.get("returncode")
    if status != exp_status:
        extra = ""
        if cid in KNOWN_WRONG_ACCEPTANCES and status == "defective":
            extra = " [KNOWN_WRONG_ACCEPTANCE turned defective — update pin when closing projection hole]"
        errors.append(
            f"{cid} ({mode}): expected status {exp_status!r}, got {status!r} "
            f"(rc={rc!r}, reasons={record.get('reasons')!r}){extra}"
        )
    exp_rc = STATUS_EXIT_CODES[exp_status]
    if status != exp_status and (isinstance(rc, bool) or not isinstance(rc, int) or rc != exp_rc):
        errors.append(f"{cid} ({mode}): expected rc={exp_rc} for status {exp_status!r}, got rc={rc!r}")
    reasons = record.get("reasons")
    if isinstance(reasons, list) and all(
        isinstance(r, dict) and isinstance(r.get("code"), str) for r in reasons
    ):
        got_codes = [r["code"] for r in reasons]
        if got_codes != exp_codes:
            errors.append(f"{cid} ({mode}): expected reason codes {exp_codes!r}, got {got_codes!r}")
    return errors


def run_all_cases(tool: Path = TOOL, max_workers: int = 2) -> tuple[list[dict[str, Any]], list[str]]:
    """Run all 59 unique review book cases in both default and strict modes against `tool`."""
    rows: list[dict[str, Any]] = []
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=max_workers) as pool:
        tmp_path = Path(tmp)
        jobs = []
        for case in REVIEW_CASES:
            p = tmp_path / f"{case['id']}.lean"
            p.write_text(candidate_spelling(case["source"], p.name))
            jobs.append((case, False, pool.submit(run_check_case, tool, p, False)))
            jobs.append((case, True, pool.submit(run_check_case, tool, p, True)))
        for case, strict, fut in jobs:
            rec = fut.result()
            case_errs = check_case_verdict(case, rec, strict=strict)
            errors.extend(case_errs)
            rows.append({
                "id": case["id"],
                "review": case["review"],
                "filename": case["filename"],
                "mode": "strict" if strict else "default",
                "verdict_class": case["verdict_class"],
                "status": rec.get("status"),
                "returncode": rec.get("returncode"),
                "errors": case_errs,
            })
    return rows, errors


# Fixtures for Case B (backward.whnf.reducibleClassField leak) and Case A (same-process
# `_stdin` equal-count import collision), byte for byte as the faults were measured.
SCOPE_CACHE_CASE_B_SUPPORT: tuple[tuple[str, str], ...] = (
    (
        "FieldData.lean",
        "namespace FieldData\n\n"
        "structure ProofBox : Type where\n"
        "  proof : True\n\n"
        "class Pick where\n"
        "  T : Type\n"
        "attribute [reducible] Pick.T\n"
        "instance instPick : Pick := ⟨ProofBox⟩\n\n"
        "class Stable : Type where\n"
        "  ok : True\n\n"
        "class UsesPick : Type where\n"
        "  item : Pick.T\n"
        "instance instUsesPick : UsesPick := ⟨⟨True.intro⟩⟩\n\n"
        "end FieldData\n",
    ),
    (
        "ArtaReader/Almanac/FieldFixture.lean",
        "import ArtaReader.ScopeRegistry\n"
        "import FieldData\n"
        "namespace Arta.Almanac.FieldFixture\n"
        "arta_chunk\n"
        "arta_plumbing \"class field pattern\" classes in FieldData\n"
        "theorem usePick (_b : FieldData.UsesPick) (n : Nat) : n = n := rfl\n"
        "end Arta.Almanac.FieldFixture\n",
    ),
)


def _case_b_book(at_rfl: bool, at_use: bool) -> str:
    rfl_val = "true" if at_rfl else "false"
    use_val = "true" if at_use else "false"
    return (
        "import ArtaReader\n"
        "import ArtaReader.Almanac.FieldFixture\n\n"
        "namespace FieldCheck\n"
        "arta_book source FixtureSource\n\n"
        f"set_option backward.whnf.reducibleClassField {rfl_val}\n"
        "Lemma warm\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := rfl\n\n"
        f"set_option backward.whnf.reducibleClassField {use_val}\n"
        "Lemma use_pick\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := Arta.Almanac.FieldFixture.usePick FieldData.instUsesPick n\n\n"
        "end FieldCheck\n"
    )


SCOPE_CACHE_CASE_B_CASES: tuple[dict[str, Any], ...] = (
    {
        "id": "scope_cache_b_same_true",
        "filename": "SameTrue.lean",
        "at_rfl": True,
        "at_use": True,
        "expected_status": "accepted",
        "fresh_status": "accepted",
        "verdict_class": "scope-cache-b-control-accepted",
        "expected_reason_codes": (),
        "expected_qualification": "rests on class field pattern (ArtaReader.Almanac.FieldFixture)",
        "expected_refused_constant": None,
        "source": _case_b_book(True, True),
    },
    {
        "id": "scope_cache_b_warm_true",
        "filename": "WarmTrue.lean",
        "at_rfl": False,
        "at_use": True,
        "expected_status": "defective",
        "fresh_status": "accepted",
        "verdict_class": "known-wrong-refusal-scope-cache-b",
        "expected_reason_codes": ("frontend", "scope"),
        "expected_qualification": None,
        "expected_refused_constant": "FieldData.instUsesPick",
        "source": _case_b_book(False, True),
    },
    {
        "id": "scope_cache_b_same_false",
        "filename": "SameFalse.lean",
        "at_rfl": False,
        "at_use": False,
        "expected_status": "defective",
        "fresh_status": "defective",
        "verdict_class": "scope-cache-b-control-defective",
        "expected_reason_codes": ("frontend", "scope"),
        "expected_qualification": None,
        "expected_refused_constant": "FieldData.instUsesPick",
        "source": _case_b_book(False, False),
    },
    {
        "id": "scope_cache_b_warm_false",
        "filename": "WarmFalse.lean",
        "at_rfl": True,
        "at_use": False,
        "expected_status": "accepted",
        "fresh_status": "defective",
        "verdict_class": "known-wrong-acceptance-scope-cache-b",
        "expected_reason_codes": (),
        "expected_qualification": "rests on class field pattern (ArtaReader.Almanac.FieldFixture)",
        "expected_refused_constant": None,
        "source": _case_b_book(True, False),
    },
)

SCOPE_CACHE_CASE_A_SUPPORT: tuple[tuple[str, str], ...] = (
    (
        "BoxData.lean",
        "namespace BoxData\n"
        "structure Box : Type where\n"
        "  proof : True\n"
        "def wanted : Box := ⟨True.intro⟩\n"
        "def other : Box := ⟨True.intro⟩\n"
        "end BoxData\n",
    ),
    (
        "ArtaReader/Almanac/BoxBase.lean",
        "import ArtaReader.ScopeRegistry\n"
        "import BoxData\n"
        "namespace Arta.Almanac.BoxBase\n"
        "arta_chunk\n"
        "theorem useBox (_b : BoxData.Box) (n : Nat) : n = n := rfl\n"
        "end Arta.Almanac.BoxBase\n",
    ),
    (
        "ArtaReader/Almanac/BoxYes.lean",
        "import ArtaReader.Almanac.BoxBase\n"
        "namespace Arta.Almanac.BoxYes\n"
        "arta_chunk\n"
        "arta_plumbing \"wanted box\" BoxData.wanted\n"
        "end Arta.Almanac.BoxYes\n",
    ),
    (
        "ArtaReader/Almanac/BoxNo.lean",
        "import ArtaReader.Almanac.BoxBase\n"
        "namespace Arta.Almanac.BoxNo\n"
        "arta_chunk\n"
        "arta_plumbing \"other box\" BoxData.other\n"
        "end Arta.Almanac.BoxNo\n",
    ),
)

SCOPE_CACHE_CASE_A_BOOKS: dict[str, str] = {
    "Yes.lean": (
        "import ArtaReader\n"
        "import ArtaReader.Almanac.BoxYes\n\n"
        "namespace BoxCheck\n"
        "arta_book source FixtureSource\n\n"
        "Lemma use_box\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := Arta.Almanac.BoxBase.useBox BoxData.wanted n\n\n"
        "end BoxCheck\n"
    ),
    "No.lean": (
        "import ArtaReader\n"
        "import ArtaReader.Almanac.BoxNo\n\n"
        "namespace BoxCheck\n"
        "arta_book source FixtureSource\n\n"
        "Lemma use_box\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := Arta.Almanac.BoxBase.useBox BoxData.wanted n\n\n"
        "end BoxCheck\n"
    ),
}

SCOPE_CACHE_CASE_A_DRIVER: str = (
    "import ArtaCli\n"
    "open Lean\n\n"
    "unsafe def main (paths : List String) : IO Unit := do\n"
    "  let opts := ({} : Options).setBool `autoImplicit false\n"
    "  let opts := opts.setBool `relaxedAutoImplicit false\n"
    "  let opts := opts.setBool `pp.unicode.fun true\n"
    "  let opts := opts.setBool `weak.linter.mathlibStandardSet false\n"
    "  let opts := ArtaCli.interpretedOptions (Arta.Prose.arta.prose.strict.set opts true)\n"
    "  initSearchPath (← findSysroot)\n"
    "  IO.eprintln s!\"scope from {← findOLean `ArtaReader.Prerequisites}\"\n"
    "  for path in paths do\n"
    "    let file := System.FilePath.mk path\n"
    "    let module := `_stdin\n"
    "    IO.eprintln s!\"checking {file} as {module}\"\n"
    "    enableInitializersExecution\n"
    "    let result ← IO.withStdout (← IO.getStderr)\n"
    "      (ArtaCli.check file { module, options := opts } (junk := .fail))\n"
    "    discard (result.emit true)\n"
)

SCOPE_CACHE_CASE_A_ORDERS: tuple[dict[str, Any], ...] = (
    {
        "id": "scope_cache_a_yes_then_no",
        "books": ("Yes.lean", "No.lean"),
        "expected_books": (
            {
                "filename": "Yes.lean",
                "expected_status": "accepted",
                "fresh_status": "accepted",
                "expected_reason_codes": (),
                "expected_qualification": "rests on wanted box (ArtaReader.Almanac.BoxYes)",
                "expected_refused_constant": None,
            },
            {
                "filename": "No.lean",
                "expected_status": "accepted",
                "fresh_status": "defective",
                "expected_reason_codes": (),
                "expected_qualification": "rests on wanted box (ArtaReader.Almanac.BoxYes)",
                "expected_refused_constant": None,
            },
        ),
    },
    {
        "id": "scope_cache_a_no_then_yes",
        "books": ("No.lean", "Yes.lean"),
        "expected_books": (
            {
                "filename": "No.lean",
                "expected_status": "defective",
                "fresh_status": "defective",
                "expected_reason_codes": ("frontend", "scope"),
                "expected_qualification": None,
                "expected_refused_constant": "BoxData.wanted",
            },
            {
                "filename": "Yes.lean",
                "expected_status": "defective",
                "fresh_status": "accepted",
                "expected_reason_codes": ("frontend", "scope"),
                "expected_qualification": None,
                "expected_refused_constant": "BoxData.wanted",
            },
        ),
    },
)


def _clean_scope_env() -> dict[str, str]:
    env = dict(os.environ)
    for key in ("ARTA_SCOPE_MIGRATION", "ARTA_READING_DIR", "ARTA_READING_THEOREM", "LEAN_PATH"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "2"
    return env


def _make_external_manifest(checker: Path) -> str:
    manifest = json.loads((checker / "lake-manifest.json").read_text(encoding="utf-8"))
    packages: list[dict[str, Any]] = [
        {
            "type": "path",
            "scope": "",
            "name": "arta",
            "manifestFile": "lake-manifest.json",
            "inherited": False,
            "dir": str(checker),
            "copy": False,
            "configFile": "lakefile.lean",
        }
    ]
    for pkg in manifest["packages"]:
        entry = dict(pkg)
        entry["inherited"] = True
        if entry.get("type") == "path":
            entry["dir"] = str((checker / entry["dir"]).resolve())
        packages.append(entry)
    return json.dumps(
        {
            "version": manifest["version"],
            "packagesDir": ".lake/packages",
            "packages": packages,
            "name": "scopeCachePin",
            "lakeDir": ".lake",
        },
        indent=2,
    ) + "\n"


def _build_scope_cache_workspace(
    checker: Path,
    work_dir: Path,
    support_files: tuple[tuple[str, str], ...],
) -> tuple[Path, Path, str]:
    """Compile temporary fixture chunks into an isolated overlay workspace without touching checker/.lake/build."""
    checker_dir = checker.resolve()
    ws = work_dir / "ws"
    overlay = ws / ".lake/build/lib/lean"
    src_dir = work_dir / "src"
    (overlay / "ArtaReader/Almanac").mkdir(parents=True)
    src_dir.mkdir(parents=True)

    (ws / ".lake/packages").symlink_to((checker_dir / ".lake/packages").resolve())
    (ws / "lean-toolchain").write_text((checker_dir / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8")
    (ws / "lakefile.toml").write_text(
        "name = \"scopeCachePin\"\n"
        "defaultTargets = []\n"
        "allowNonModules = true\n\n"
        "[leanOptions]\n"
        "autoImplicit = false\n"
        "relaxedAutoImplicit = false\n"
        "pp.unicode.fun = true\n"
        "weak.linter.mathlibStandardSet = false\n\n"
        "[[require]]\n"
        "name = \"arta\"\n"
        f"path = {json.dumps(str(checker_dir))}\n",
        encoding="utf-8",
    )
    (ws / "lake-manifest.json").write_text(_make_external_manifest(checker_dir), encoding="utf-8")

    checker_lib = checker_dir / ".lake/build/lib/lean"
    for root_art in checker_lib.glob("ArtaReader.olean*"):
        (overlay / root_art.name).symlink_to(root_art)
    for entry in (checker_lib / "ArtaReader").iterdir():
        if entry.name != "Almanac":
            (overlay / "ArtaReader" / entry.name).symlink_to(entry)
    almanac_dir = checker_lib / "ArtaReader/Almanac"
    if almanac_dir.is_dir():
        for entry in almanac_dir.iterdir():
            (overlay / "ArtaReader/Almanac" / entry.name).symlink_to(entry)

    clean_env = _clean_scope_env()
    lp_proc = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=checker_dir,
        env=clean_env,
        text=True,
        capture_output=True,
        timeout=120,
    )
    if lp_proc.returncode != 0:
        raise RuntimeError(f"lake env printenv LEAN_PATH failed ({lp_proc.returncode}): {lp_proc.stderr}")
    compile_lean_path = f"{overlay}:{lp_proc.stdout.strip()}"
    compile_env = dict(clean_env, LEAN_PATH=compile_lean_path)

    for rel_path, source in support_files:
        src_path = src_dir / rel_path
        src_path.parent.mkdir(parents=True, exist_ok=True)
        src_path.write_text(source, encoding="utf-8")
        olean_path = overlay / Path(rel_path).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(
            ["lean", "-R", str(src_dir), "-o", str(olean_path), str(src_path)],
            cwd=checker_dir,
            env=compile_env,
            text=True,
            capture_output=True,
            timeout=300,
        )
        if proc.returncode != 0 or not olean_path.is_file() or olean_path.stat().st_size == 0:
            raise RuntimeError(
                f"failed to compile {rel_path} (rc={proc.returncode}): {proc.stderr}{proc.stdout}"
            )
    return ws, overlay, compile_lean_path


def check_scope_cache_case_b_verdict(case: dict[str, Any], record: object) -> list[str]:
    cid = str(case["id"])
    exp_status = str(case["expected_status"])
    exp_codes = list(case["expected_reason_codes"])
    errors = check_record(cid, "strict", record, require_justification_refusal=False)
    if not isinstance(record, dict):
        return errors
    status = record.get("status")
    rc = record.get("returncode")
    if status != exp_status:
        extra = ""
        if cid in KNOWN_SCOPE_CACHE_CASE_B_PINS and status == case["fresh_status"]:
            extra = " [KNOWN_SCOPE_CACHE_CASE_B_PIN turned fresh — update pin when closing Case B]"
        errors.append(
            f"{cid}: expected status {exp_status!r}, got {status!r} "
            f"(rc={rc!r}, reasons={record.get('reasons')!r}){extra}"
        )
    exp_stages = (
        BOOK
        if exp_status == "accepted"
        else {"frontend": "failed", "validation": "unreached", "scope": "unreached"}
    )
    if record.get("stages") != exp_stages:
        errors.append(f"{cid}: expected stages {exp_stages!r}, got {record.get('stages')!r}")
    reasons = record.get("reasons")
    if isinstance(reasons, list) and all(
        isinstance(r, dict) and isinstance(r.get("code"), str) and isinstance(r.get("message"), str)
        for r in reasons
    ):
        got_codes = [r["code"] for r in reasons]
        if got_codes != exp_codes:
            errors.append(f"{cid}: expected reason codes {exp_codes!r}, got {got_codes!r}")
        refused_const = case["expected_refused_constant"]
        if isinstance(refused_const, str):
            for reason in reasons:
                if refused_const not in reason["message"]:
                    errors.append(f"{cid}: reason {reason['code']!r} missing {refused_const!r}: {reason['message']!r}")
                if "neither a ArtaReader book nor a chunk" not in reason["message"]:
                    errors.append(f"{cid}: reason {reason['code']!r} missing outside-scope detail: {reason['message']!r}")
    exp_qual = case["expected_qualification"]
    if isinstance(exp_qual, str):
        quals = record.get("qualifications")
        if not isinstance(quals, list) or not any(isinstance(q, str) and exp_qual in q for q in quals):
            errors.append(f"{cid}: expected qualification containing {exp_qual!r}, got {quals!r}")
    return errors


def run_scope_cache_case_b(tool: Path = TOOL) -> tuple[list[dict[str, Any]], list[str]]:
    """Run all four standalone Case B books through `arta-lean check --json --junk=fail --prose-strict`."""
    checker_dir = tool.resolve().parent
    rows: list[dict[str, Any]] = []
    errors: list[str] = []
    cache_root = checker_dir / ".cache"
    cache_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache_root, prefix="scope-cache-pin-") as tmp:
        work_dir = Path(tmp).resolve()
        ws, _overlay, _lp = _build_scope_cache_workspace(checker_dir, work_dir, SCOPE_CACHE_CASE_B_SUPPORT)
        books_dir = work_dir / "books"
        books_dir.mkdir()
        run_env = _clean_scope_env()
        for case in SCOPE_CACHE_CASE_B_CASES:
            book_path = books_dir / str(case["filename"])
            book_path.write_text(candidate_spelling(str(case["source"]), book_path.name), encoding="utf-8")
            proc = subprocess.run(
                [str(tool.resolve()), "check", str(book_path), "--json", "--junk=fail", "--prose-strict"],
                cwd=ws,
                env=run_env,
                text=True,
                capture_output=True,
                timeout=300,
            )
            try:
                rec: Any = json.loads(proc.stdout)
            except json.JSONDecodeError as exc:
                rec = {
                    "status": None,
                    "stages": {},
                    "reasons": [{"code": "missing-record", "message": f"{exc}: {proc.stderr.strip()}"}],
                }
            if isinstance(rec, dict):
                rec["returncode"] = proc.returncode
            case_errs = check_scope_cache_case_b_verdict(case, rec)
            errors.extend(case_errs)
            rows.append({
                "id": case["id"],
                "filename": case["filename"],
                "status": rec.get("status") if isinstance(rec, dict) else None,
                "returncode": proc.returncode,
                "errors": case_errs,
            })
    return rows, errors


def check_scope_cache_case_a_order(order: dict[str, Any], records: list[object]) -> list[str]:
    oid = str(order["id"])
    expected_books = order["expected_books"]
    if len(records) != len(expected_books):
        return [f"{oid}: expected {len(expected_books)} JSON records from driver, got {len(records)}"]
    errors: list[str] = []
    for idx, (exp, rec) in enumerate(zip(expected_books, records)):
        label = f"{oid}[{idx}:{exp['filename']}]"
        if not isinstance(rec, dict):
            errors.append(f"{label}: expected JSON object, got {type(rec).__name__}")
            continue
        if rec.get("schemaVersion") != 1:
            errors.append(f"{label}: expected schemaVersion=1, got {rec.get('schemaVersion')!r}")
        if rec.get("mode") != "F":
            errors.append(f"{label}: expected mode='F', got {rec.get('mode')!r}")
        if rec.get("scope") != "book":
            errors.append(f"{label}: expected scope='book', got {rec.get('scope')!r}")
        target = rec.get("target")
        if not isinstance(target, str) or not target.endswith(str(exp["filename"])):
            errors.append(f"{label}: expected target ending in {exp['filename']!r}, got {target!r}")
        status = rec.get("status")
        exp_status = str(exp["expected_status"])
        if status != exp_status:
            extra = ""
            if idx == 1 and oid in KNOWN_SCOPE_CACHE_CASE_A_PINS and status == exp["fresh_status"]:
                extra = " [KNOWN_SCOPE_CACHE_CASE_A_PIN turned fresh — update pin when closing Case A]"
            errors.append(
                f"{label}: expected status {exp_status!r}, got {status!r} "
                f"(reasons={rec.get('reasons')!r}){extra}"
            )
        exp_stages = (
            BOOK
            if exp_status == "accepted"
            else {"frontend": "failed", "validation": "unreached", "scope": "unreached"}
        )
        if rec.get("stages") != exp_stages:
            errors.append(f"{label}: expected stages {exp_stages!r}, got {rec.get('stages')!r}")
        reasons = rec.get("reasons")
        if not isinstance(reasons, list) or not all(
            isinstance(r, dict) and isinstance(r.get("code"), str) and isinstance(r.get("message"), str)
            for r in reasons
        ):
            errors.append(f"{label}: malformed reasons {reasons!r}")
        else:
            got_codes = [r["code"] for r in reasons]
            exp_codes = list(exp["expected_reason_codes"])
            if got_codes != exp_codes:
                errors.append(f"{label}: expected reason codes {exp_codes!r}, got {got_codes!r}")
            refused_const = exp["expected_refused_constant"]
            if isinstance(refused_const, str):
                for reason in reasons:
                    if refused_const not in reason["message"]:
                        errors.append(f"{label}: reason {reason['code']!r} missing {refused_const!r}")
                    if "neither a ArtaReader book nor a chunk" not in reason["message"]:
                        errors.append(f"{label}: reason {reason['code']!r} missing outside-scope detail")
        exp_qual = exp["expected_qualification"]
        if isinstance(exp_qual, str):
            quals = rec.get("qualifications")
            if not isinstance(quals, list) or not any(isinstance(q, str) and exp_qual in q for q in quals):
                errors.append(f"{label}: expected qualification containing {exp_qual!r}, got {quals!r}")
    return errors


def run_scope_cache_case_a(checker: Path = CHECKER) -> tuple[list[dict[str, Any]], list[str]]:
    """Run Case A's two orders (`Yes -> No` and `No -> Yes`) in one Lean process via `RunSolo.lean`."""
    checker_dir = checker.resolve()
    rows: list[dict[str, Any]] = []
    errors: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        work_dir = Path(tmp).resolve()
        _ws, _overlay, compile_lean_path = _build_scope_cache_workspace(
            checker_dir, work_dir, SCOPE_CACHE_CASE_A_SUPPORT
        )
        books_dir = work_dir / "books"
        books_dir.mkdir()
        for name, src in SCOPE_CACHE_CASE_A_BOOKS.items():
            (books_dir / name).write_text(candidate_spelling(src, name), encoding="utf-8")
        driver_path = work_dir / "RunSolo.lean"
        driver_path.write_text(SCOPE_CACHE_CASE_A_DRIVER, encoding="utf-8")
        run_env = dict(_clean_scope_env(), LEAN_PATH=compile_lean_path)

        for order in SCOPE_CACHE_CASE_A_ORDERS:
            oid = str(order["id"])
            book_paths = [books_dir / b for b in order["books"]]
            proc = subprocess.run(
                ["lean", "--run", str(driver_path), *(str(p) for p in book_paths)],
                cwd=checker_dir,
                env=run_env,
                text=True,
                capture_output=True,
                timeout=300,
            )
            order_errs: list[str] = []
            if proc.returncode != 0:
                order_errs.append(f"{oid}: RunSolo.lean exited {proc.returncode}: {proc.stderr}")
            for p in book_paths:
                marker = f"checking {p} as _stdin"
                if marker not in proc.stderr:
                    order_errs.append(f"{oid}: stderr missing {marker!r}")
            records: list[object] = []
            for line in proc.stdout.splitlines():
                if not line.strip():
                    continue
                try:
                    records.append(json.loads(line))
                except json.JSONDecodeError as exc:
                    order_errs.append(f"{oid}: invalid JSON line {line!r}: {exc}")
            if not order_errs:
                order_errs.extend(check_scope_cache_case_a_order(order, records))
            errors.extend(order_errs)
            statuses = tuple(
                r.get("status") if isinstance(r, dict) else None
                for r in records
            )
            rows.append({
                "id": oid,
                "books": order["books"],
                "statuses": statuses,
                "returncode": proc.returncode,
                "errors": order_errs,
            })
    return rows, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", type=Path, default=TOOL, help="Path to arta-lean binary")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args(argv)
    rows, errors = run_all_cases(args.tool, max_workers=args.workers)
    print(f"Checked {len(rows)} mode-runs across {len(REVIEW_CASES)} unique review cases; errors={len(errors)}")
    for err in errors:
        print(f"ERROR: {err}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
