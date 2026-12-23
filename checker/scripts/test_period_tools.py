"""Tests for Arta v0.4.2 statement-period tools: shared rewriter, Tool (a), Tool (b), CLI absence."""
from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import unittest

CHECKER_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = CHECKER_ROOT.parent
if str(CHECKER_ROOT) not in sys.path:
    sys.path.insert(0, str(CHECKER_ROOT))

# Frozen v0.4.0/v0.4.1 dotted examples: v0.4.2 converts the repository's own files, so tests cannot read them there.
FROZEN_FIRST_LEAN_V041: bytes = (
    "import ArtaReader\n\n"
    "namespace FirstBook\n\n"
    "arta_book\n\n"
    "Theorem reflexive\n"
    "  Let n ∈ Nat.\n"
    "  Then n = n.\n"
    "Proof\n"
    "  Then n = n, as desired\n"
    "    := rfl\n\n"
    "end FirstBook\n"
).encode("utf-8")

FROZEN_ZERO_SMUL_ARTA_V041: bytes = (
    "Theorem 1.30 zero_smul (the number 0 times a vector)\n"
    "  For all v ∈ V, 0 • v = 0.\n"
    "Proof\n"
).encode("utf-8")

FROZEN_PILOT_ARTA_V041: bytes = (
    "namespace Corpus.Axler\n"
    "compass_book source Axler2024\n"
    "Throughout, let F be ℝ or ℂ.\n"
    "Throughout, let V be an inner product space over F.\n"
    "Theorem 6.21 parallelogram (parallelogram equality)\n"
    "  Let u, v ∈ V.\n"
    "  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2).\n"
    "end Corpus.Axler\n"
).encode("utf-8")

FROZEN_LINEAR_MAP_ZERO_ARTA_V041: bytes = (
    "namespace Corpus.Axler\n"
    "compass_book source Axler2024\n"
    "open Arta.Almanac.RealOrComplex hiding RCLike\n"
    "open Arta.Almanac.Field Arta.Almanac.FiniteSums\n"
    "open scoped BigOperators Classical\n"
    "open scoped Corpus.Axler\n"
    "Throughout, let F be ℝ or ℂ.\n"
    "Throughout, let V be a vector space over F.\n"
    "Throughout, let W be a vector space over F.\n"
    "Theorem 3.10 linear_map_zero (linear maps take 0 to 0)\n"
    "  Let T be a linear map from V to W.\n"
    "  Then T 0 = 0.\n"
    "end Corpus.Axler\n"
).encode("utf-8")

FROZEN_F049_LET_V041: bytes = (
    "import ArtaReader\n"
    "namespace OpenAIMath\n"
    "arta_book\n\n"
    "Lemma inverse_relations\n"
    "  Let A be a commutative ring.\n"
    "  Let h, x, y, s, α, β, T ∈ A.\n"
    "  Suppose x ^ 2 + y ^ 3 = h ⋅ s and α ⋅ h + β ⋅ y = 1.\n"
    "  Then let u := U(h, x, β, T)\n"
    "       let g := G(x, y, α, T)\n"
    "       let w := W(h, y, s, α, β, u, g)\n"
    "       u ^ 3 + h ⋅ (g - u ⋅ w) = x ∧ -u ^ 2 + h ⋅ w = y ∧\n"
    "         S h u (g - u ⋅ w) w = s.\n"
    "Proof\n"
    "  Then rfl, as desired\n"
    "    := rfl\n"
    "end OpenAIMath\n"
).encode("utf-8")

FROZEN_GROUP_STRUCTURE_V041: bytes = (
    "import ArtaReader.Almanac.Functions\n\n"
    "namespace Arta.Almanac.Group\n\n"
    "arta_chunk\n\n"
    "Definition MultiplicativeGroup (group)\n"
    "  A group is a set G together with\n"
    "    a multiplication, written a * b ∈ G, for a, b ∈ G,\n"
    "    an inversion, written a⁻¹ ∈ G, for a ∈ G, and\n"
    "    an identity, written 1 ∈ G,\n"
    "  such that\n"
    "    (associativity) for all a, b, c ∈ G, (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c);\n"
    "    (identity) for all a ∈ G, 1 ⋅ a = a;\n"
    "    (inverse) for all a ∈ G, a⁻¹ ⋅ a = 1.\n"
    "end Arta.Almanac.Group\n"
).encode("utf-8")

FROZEN_RESOURCE_CONTROLS_V041: bytes = (
    "import ArtaReader.Certify.Certify\n\n"
    "open Lean Elab Command\n\n"
    "#check_resource_limits\n"
    "Theorem valid\n"
    "  Let n ∈ Nat.\n"
    "  Then (n + 1) - 1 = n + 1 - 1.\n"
    "Proof\n"
    "  Then (n + 1) - 1 = n + 1 - 1, as desired\n"
    "    := rfl\n\n"
    "#check_domain_limits\n"
    "Theorem restricted_reflexive\n"
    "  Let n ∈ Nat.\n"
    "  Suppose 0 < n.\n"
    "  Then restricted n = restricted n.\n"
    "Proof\n"
    "  Then restricted n = restricted n, as desired\n"
    "    := rfl\n"
).encode("utf-8")


def _frozen_ch6a_v041() -> bytes:
    """Build a frozen dotted 865-line legacy Ch6A fixture whose PILOT_CH6A_LINES match FROZEN_PILOT_ARTA_V041."""
    pilot_lines = FROZEN_PILOT_ARTA_V041.decode("utf-8").splitlines(keepends=True)
    line_map = dict(zip((15, 17, 19, 316, 847, 848, 849, 865), pilot_lines))
    buf: list[str] = []
    for line_no in range(1, 866):
        if line_no in line_map:
            buf.append(line_map[line_no])
        elif line_no == 1:
            buf.append("import ArtaReader\n")
        else:
            buf.append("\n")
    return "".join(buf).encode("utf-8")


def _frozen_printed_pairs_v041() -> tuple[tuple[str, bytes, bytes], ...]:
    """Eleven real frozen v0.4.1 dotted (name, printed_bytes, manuscript_bytes) pairs totaling 27 edits."""
    specs: tuple[tuple[str, str, str], ...] = (
        (
            "zero_smul",
            "Theorem 1.30 zero_smul (the number 0 times a vector)\n"
            "  For all v ∈ V, 0 • v = 0.\n",
            "Proof\n  Then 0 • v = 0, as desired\n    := rfl\n",
        ),
        (
            "scalar_neg_smul",
            "Theorem scalar_neg_smul\n"
            "  Let a ∈ F and x ∈ V.\n"
            "  Then (-a) • x = -(a • x).\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "linear_map_zero",
            "Theorem 3.10 linear_map_zero (linear maps take 0 to 0)\n"
            "  Let T be a linear map from V to W.\n"
            "  Then T 0 = 0.\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "ordered_degrees_independent",
            "Theorem ordered_degrees_independent\n"
            "  Let n ∈ ℕ and v : Fin (n + 1) → (F → F).\n"
            "  Suppose ∀ i, (v i) has degree i.val.\n"
            "  Then v is linearly independent.\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "pythagoras",
            "Theorem 6.12 pythagoras (Pythagorean theorem)\n"
            "  Let u, v ∈ V.\n"
            "  Suppose u is orthogonal to v.\n"
            "  Then ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2.\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "norm_basic",
            "Theorem 6.9 norm_basic (basic properties of the norm)\n"
            "  Let v ∈ V.\n"
            "  Then the following hold:\n"
            "    (a) ‖v‖ = 0 ↔ v = 0;\n"
            "    (b) ∀ a : F, ‖a • v‖ = ‖a‖ ⋅ ‖v‖.\n",
            "Proof of (a)\n  Then rfl, as desired\n    := rfl\n"
            "Proof of (b)\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "orthogonality_zero",
            "Theorem 6.11 orthogonality_zero (orthogonality and zero)\n"
            "  the following hold:\n"
            "    (a) ∀ v : V, 0 is orthogonal to v;\n"
            "    (b) ∀ v : V, v is orthogonal to v ↔ v = 0.\n",
            "Proof of (a)\n  Then rfl, as desired\n    := rfl\n"
            "Proof of (b)\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "parallelogram",
            "Theorem 6.21 parallelogram (parallelogram equality)\n"
            "  Let u, v ∈ V.\n"
            "  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2).\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "orthonormal_linIndep",
            "Theorem 6.25 orthonormal_linIndep (orthonormal lists are linearly independent)\n"
            "  Let m ∈ ℕ and e : Fin m → V.\n"
            "  Suppose e is orthonormal.\n"
            "  Then e is linearly independent.\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "bessel",
            "Theorem 6.26 bessel (Bessel’s inequality)\n"
            "  Let m ∈ ℕ and e : Fin m → V and v ∈ V.\n"
            "  Suppose e is orthonormal.\n"
            "  Then (∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ ‖v‖ ^ 2.\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
        (
            "orthonormal_length_dim",
            "Theorem 6.28 orthonormal_length_dim (orthonormal lists of the right length are orthonormal bases)\n"
            "  Suppose V is finite-dimensional.\n"
            "  Let m ∈ ℕ and e : Fin m → V.\n"
            "  Suppose e is orthonormal.\n"
            "  Suppose m = dim V.\n"
            "  Then IsOrthonormalBasis V e.\n",
            "Proof\n  Then rfl, as desired\n    := rfl\n",
        ),
    )
    return tuple(
        (name, printed.encode("utf-8"), (printed + proof_tail).encode("utf-8"))
        for name, printed, proof_tail in specs
    )


def _make_fake_engine_repo(root: Path) -> Path:
    """Create an isolated repository tree populated with frozen v0.4.1 dotted inputs."""
    repo = root / "frozen_repo"
    (repo / "checker/ArtaCore/Examples").mkdir(parents=True)
    (repo / "checker/ArtaCore/Examples/release-theorems.tsv").write_text(
        "Corpus.Axler.zero_smul\tCorpus.Axler.Ch1B\tzero_smul\n"
        "Corpus.Axler.linear_map_zero\tCorpus.Axler.Ch3A\tlinear_map_zero\n"
        "Corpus.Axler.parallelogram\tCorpus.Axler.Ch6A\tparallelogram\n"
        "Corpus.Axler.orthonormal_length_dim\tCorpus.Axler.Ch6B\torthonormal_length_dim\n",
        encoding="utf-8",
    )
    (repo / "checker/starters").mkdir(parents=True)
    (repo / "checker/starters/First.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
    (repo / "checker/starters/zero_smul.arta").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
    (repo / "checker/ArtaReader/Certify").mkdir(parents=True)
    (repo / "checker/ArtaReader/Certify/ResourceControls.lean").write_bytes(FROZEN_RESOURCE_CONTROLS_V041)
    (repo / "engine/Corpus/Axler").mkdir(parents=True)
    (repo / "engine/Corpus/Axler/Ch6A.lean").write_bytes(_frozen_ch6a_v041())
    (repo / "engine/validation/arta-engine/modules/parallelogram").mkdir(parents=True)
    (repo / "engine/validation/arta-engine/modules/parallelogram/pilot.arta").write_bytes(FROZEN_PILOT_ARTA_V041)
    (repo / "engine/validation/arta-engine/statement-page").mkdir(parents=True)
    (repo / "engine/validation/arta-engine/statement-page/linear-map-zero.arta").write_bytes(
        FROZEN_LINEAR_MAP_ZERO_ARTA_V041
    )
    return repo

CH8B_MULTILINE_LABELED_BEFORE = """\
Theorem 8.22 generalized_eigenspace_decomposition (generalized eigenspace decomposition)
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W.
    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)
  Then the following hold:
    (a) ∀ k, G(μ k, T) is invariant under T;
    (b) ∀ k, (generalizedRestriction T (μ k)) is nilpotent;
    (c) sum_space (fun k ↦ G(μ k, T)) = Set.univ ∧
      (fun k ↦ G(μ k, T)) is a direct sum.
Proof
"""

CH8B_MULTILINE_LABELED_AFTER = """\
Theorem 8.22 generalized_eigenspace_decomposition (generalized eigenspace decomposition)
  Let T be a linear map from W to W
  Let m ∈ ℕ and μ : Fin m → ℂ
  Suppose μ lists the distinct eigenvalues of T
  By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W
    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)
  Then the following hold:
    (a) ∀ k, G(μ k, T) is invariant under T;
    (b) ∀ k, (generalizedRestriction T (μ k)) is nilpotent;
    (c) sum_space (fun k ↦ G(μ k, T)) = Set.univ ∧
      (fun k ↦ G(μ k, T)) is a direct sum
Proof
"""

CH8B_NOTED_FACT_BEFORE = """\
Theorem generalized_eigenspace_nilpotent_bases
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ.
  Suppose μ lists the distinct eigenvalues of T.
  Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k).
  By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W.
    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)
  Then ∀ k, ∃ u : Fin (d k) → G(μ k, T),
    IsBasis (F := ℂ) u (Set.univ : Set G(μ k, T)) ∧
      ∀ i j, j ≤ i → ℳ(generalizedRestriction T (μ k), u) i j = 0.
Proof
"""

CH8B_NOTED_FACT_AFTER = """\
Theorem generalized_eigenspace_nilpotent_bases
  Let T be a linear map from W to W
  Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ
  Suppose μ lists the distinct eigenvalues of T
  Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k)
  By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W
    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)
  Then ∀ k, ∃ u : Fin (d k) → G(μ k, T),
    IsBasis (F := ℂ) u (Set.univ : Set G(μ k, T)) ∧
      ∀ i j, j ≤ i → ℳ(generalizedRestriction T (μ k), u) i j = 0
Proof
"""


def _slice_lines(path: Path, start_line: int, end_line: int) -> str:
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    return "".join(lines[start_line - 1:end_line])


class TestR3F2StringReadingProtection(unittest.TestCase):
    """Protect whole quoted regions and require agreement across string readings."""

    def test_ordinary_string_with_brace_and_fake_heading_is_protected(self) -> None:
        from scripts import convert_periods

        source = (
            "import ArtaReader\n"
            "namespace Example\n"
            "arta_book\n\n"
            'def prose := "{\n'
            "Theorem fake\n"
            "  Then 0 = 0.\n"
            '}"\n\n'
            "Theorem real\n"
            "  Then 1 = 1.\n"
            "Proof\n"
            "  Then 1 = 1, as desired\n"
            "    := rfl\n"
            "end Example\n"
        )
        plan = convert_periods.analyze_bytes(source.encode("utf-8"), file="Prose.lean", mode="auto")
        self.assertEqual(plan.flags, ())
        self.assertFalse(plan.file_uncertain)
        self.assertEqual(len(plan.edits), 1)
        rewritten = plan.rewritten_bytes.decode("utf-8")
        # Fake heading inside ordinary string must keep its dot untouched.
        self.assertIn('def prose := "{\nTheorem fake\n  Then 0 = 0.\n}"', rewritten)
        # Real theorem outside string must be converted.
        self.assertIn("Theorem real\n  Then 1 = 1\nProof", rewritten)

    def test_multiline_raw_string_with_interior_quote_and_fake_heading_is_protected(self) -> None:
        from scripts import convert_periods

        source = (
            "import ArtaReader\n"
            "namespace Example\n"
            "arta_book\n\n"
            'def rawProse := r#"... " ... \n'
            "Theorem fake\n"
            "  Then 0 = 0.\n"
            '..."#\n\n'
            "Theorem real\n"
            "  Then 2 = 2.\n"
            "Proof\n"
            "  Then 2 = 2, as desired\n"
            "    := rfl\n"
            "end Example\n"
        )
        plan = convert_periods.analyze_bytes(source.encode("utf-8"), file="RawProse.lean", mode="auto")
        self.assertEqual(plan.flags, ())
        self.assertFalse(plan.file_uncertain)
        self.assertEqual(len(plan.edits), 1)
        rewritten = plan.rewritten_bytes.decode("utf-8")
        self.assertIn("Theorem fake\n  Then 0 = 0.\n", rewritten)
        self.assertIn("Theorem real\n  Then 2 = 2\nProof", rewritten)

    def test_ambiguous_interpolated_string_flags_line_and_leaves_file_unchanged(self) -> None:
        from scripts import convert_periods

        source = (
            "import ArtaReader\n"
            "namespace Example\n"
            "arta_book\n\n"
            'def msg (b : Bool) := s!"{if b then "\n'
            "Theorem fake\n"
            "  Then 0 = 0.\n"
            '" else "ok"}"\n\n'
            "Theorem real\n"
            "  Then 1 = 1.\n"
            "Proof\n"
            "  Then 1 = 1, as desired\n"
            "    := rfl\n"
        )
        raw = source.encode("utf-8")
        plan = convert_periods.analyze_bytes(raw, file="Ambig.lean", mode="auto")
        self.assertTrue(plan.file_uncertain)
        self.assertEqual(plan.edits, ())
        self.assertEqual(plan.rewritten_bytes, raw)
        self.assertTrue(any(f.line == 5 for f in plan.flags), plan.flags)

        # Under --apply, file-level uncertainty must write NO guessed output and exit non-zero.
        with tempfile.TemporaryDirectory(prefix="arta-r3f2-") as td:
            src = Path(td) / "Ambig.lean"
            dst = Path(td) / "out.lean"
            src.write_bytes(raw)
            rc = convert_periods.main(["--mode", "auto", "--apply", str(src), str(dst)])
            self.assertNotEqual(rc, 0)
            self.assertFalse(dst.exists(), "must not write guessed output for file-level uncertainty")

    def test_unterminated_string_raw_string_and_block_comment_flag_exact_line(self) -> None:
        from scripts import convert_periods

        cases = [
            ("unterminated string", 'import ArtaReader\narta_book\ndef s := "oops\nTheorem a\n  Then 0 = 0.\n', 3),
            ("unterminated raw string", 'import ArtaReader\narta_book\ndef s := r#"oops\nTheorem a\n  Then 0 = 0.\n', 3),
            ("unterminated block comment", "import ArtaReader\narta_book\n/- oops\nTheorem a\n  Then 0 = 0.\n", 3),
        ]
        for label, src, expected_line in cases:
            with self.subTest(label=label):
                raw = src.encode("utf-8")
                plan = convert_periods.analyze_bytes(raw, file="Bad.lean", mode="auto")
                self.assertTrue(plan.file_uncertain)
                self.assertEqual(plan.edits, ())
                self.assertEqual(plan.rewritten_bytes, raw)
                self.assertTrue(any(f.line == expected_line for f in plan.flags), plan.flags)


class TestR3F1EngineContextDerivation(unittest.TestCase):
    """Derive context.arta from complete submitted pages, never feed context to SourceShape."""

    def test_context_passed_directly_to_engine_scanner_is_refused(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        pilot = FROZEN_PILOT_ARTA_V041
        heading_idx = pilot.index(b"Theorem 6.21 ")
        context_bytes = pilot[:heading_idx]
        with self.assertRaises(ConflictError) as ctx:
            migrate_repo_periods.plan_engine_submitted_page(context_bytes, file="context.arta")
        self.assertIn("unclosed", str(ctx.exception).lower())

    def test_context_derived_from_complete_submitted_page_and_prefix_verified(self) -> None:
        from scripts import migrate_repo_periods

        pilot = FROZEN_PILOT_ARTA_V041
        heading_idx = pilot.index(b"Theorem 6.21 ")
        context_bytes = pilot[:heading_idx]

        stmt_plan = migrate_repo_periods.plan_engine_submitted_page(pilot, file="statement.arta")
        self.assertEqual(len(stmt_plan.edits), 4)
        self.assertEqual(len(stmt_plan.rewritten_bytes), 299)

        ctx_plan = migrate_repo_periods.derive_engine_context(
            context_bytes,
            statement_bytes=pilot,
            statement_plan=stmt_plan,
            file="context.arta",
        )
        self.assertEqual(len(ctx_plan.edits), 2)
        self.assertTrue(
            stmt_plan.rewritten_bytes.startswith(ctx_plan.rewritten_bytes),
            "converted context must remain exact prefix of converted statement",
        )
        self.assertEqual(
            ctx_plan.rewritten_bytes,
            (
                "namespace Corpus.Axler\n"
                "compass_book source Axler2024\n"
                "Throughout, let F be ℝ or ℂ\n"
                "Throughout, let V be an inner product space over F\n"
            ).encode("utf-8"),
        )

    def test_reworded_submission_owns_its_own_context(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        pilot = FROZEN_PILOT_ARTA_V041
        reworded = pilot.replace(b"let F be", b"let K be").replace(b"over F.", b"over K.")
        reworded_ctx = reworded[:reworded.index(b"Theorem 6.21 ")]

        stmt_plan = migrate_repo_periods.plan_engine_submitted_page(pilot, file="statement.arta")
        # Pairing a reworded context with the default statement must be refused.
        with self.assertRaises(ConflictError):
            migrate_repo_periods.derive_engine_context(
                reworded_ctx,
                statement_bytes=pilot,
                statement_plan=stmt_plan,
                file="reworded/context.arta",
            )

        # Pairing the reworded context with its own reworded statement succeeds.
        reworded_plan = migrate_repo_periods.plan_engine_submitted_page(reworded, file="reworded/statement.arta")
        ctx_plan = migrate_repo_periods.derive_engine_context(
            reworded_ctx,
            statement_bytes=reworded,
            statement_plan=reworded_plan,
            file="reworded/context.arta",
        )
        self.assertTrue(reworded_plan.rewritten_bytes.startswith(ctx_plan.rewritten_bytes))

    def test_printed_arta_derived_solely_from_indexed_manuscripts_and_refused_by_engine_scanner(self) -> None:
        from scripts import convert_periods, migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        frozen_pairs = _frozen_printed_pairs_v041()
        self.assertEqual(len(frozen_pairs), 11)
        total_dots = 0
        for name, printed_bytes, ms_bytes in frozen_pairs:
            # Engine SourceShape scanner must refuse printed.arta (omits the namespace and the book command).
            with self.assertRaises(ConflictError):
                migrate_repo_periods.plan_engine_submitted_page(printed_bytes, file=f"{name}/printed.arta")

            # Derive printed.arta solely from converted indexed manuscript prefix.
            ms_plan = convert_periods.analyze_bytes(ms_bytes, file=f"{name}/proof.arta.lean", mode="manuscript")
            self.assertEqual(ms_plan.flags, (), f"unexpected flags on {name}: {ms_plan.flags}")
            printed_plan = migrate_repo_periods.derive_printed_from_manuscript(
                printed_bytes,
                manuscript_bytes=ms_bytes,
                manuscript_edits=ms_plan.edits,
                manuscript_regions=ms_plan.regions,
                file=f"{name}/printed.arta",
            )
            self.assertEqual(len(printed_plan.regions), len(printed_plan.edits))
            self.assertTrue(ms_plan.rewritten_bytes.startswith(printed_plan.rewritten_bytes))
            total_dots += len(printed_plan.edits)
        # Plan §1 & R3 confirm 27 period-ending lines across all 11 printed.arta files.
        self.assertEqual(total_dots, 27)

        # The live pairs differ by exactly the statement periods: the engine requires them on its
        # pages and Arta Lean refuses them in its manuscripts (the Definition's note `[^period]`).
        live_entries = migrate_repo_periods.load_engine_printed_pairs(REPO_ROOT)
        self.assertEqual(len(live_entries), 11)
        live_dots = 0
        for entry in live_entries:
            with self.subTest(live=entry.name):
                printed_bytes = entry.printed_path.read_bytes()
                ms_bytes = entry.manuscript_path.read_bytes()
                with self.assertRaises(ConflictError):
                    migrate_repo_periods.plan_engine_submitted_page(printed_bytes, file=str(entry.printed_path))
                page_plan = migrate_repo_periods.plan_engine_heading_page(printed_bytes, file=str(entry.printed_path))
                live_dots += len(page_plan.edits)
                heading = page_plan.rewritten_bytes
                self.assertEqual(ms_bytes[:len(heading)], heading)
                tail = ms_bytes[len(heading):]
                self.assertTrue(tail == b"Proof" or tail.startswith((b"Proof\n", b"Proof\r\n", b"Proof of ")))
        self.assertEqual(live_dots, 27)

    def test_linear_map_zero_captures_five_clauses_before_noun_lookup(self) -> None:
        from scripts import migrate_repo_periods

        lmz_bytes = FROZEN_LINEAR_MAP_ZERO_ARTA_V041
        plan = migrate_repo_periods.plan_engine_submitted_page(lmz_bytes, file="linear-map-zero.arta")
        self.assertEqual(len(plan.edits), 5)
        rewritten = plan.rewritten_bytes.decode("utf-8")
        self.assertIn("Throughout, let F be ℝ or ℂ\n", rewritten)
        self.assertIn("  Let T be a linear map from V to W\n", rewritten)
        self.assertIn("  Then T 0 = 0\n", rewritten)


class TestSharedRewriterAndRecovery(unittest.TestCase):
    """Shared offline byte rewriter, BOM/CRLF offsets, sentence pairing, atomic recovery, security."""

    def test_first_lean_and_pilot_arta_exact_byte_offsets(self) -> None:
        from scripts import period_rewriter

        first_bytes = FROZEN_FIRST_LEAN_V041
        self.assertEqual(len(first_bytes), 157)
        self.assertEqual(first_bytes[84:85], b".")
        self.assertEqual(first_bytes[98:99], b".")
        edits = (
            period_rewriter.DotEdit("First.lean", "let", 70, 85, 84, 8),
            period_rewriter.DotEdit("First.lean", "conclusion", 86, 99, 98, 9),
        )
        rewritten = period_rewriter.rewrite(first_bytes, edits)
        self.assertEqual(len(rewritten), 155)
        self.assertEqual(period_rewriter.restore_bytes(rewritten, edits), first_bytes)

    def test_bom_crlf_preserves_bytes_and_maps_raw_81_kept_75(self) -> None:
        from scripts import convert_periods, period_rewriter

        # Exact 4-line dotted sample from line 16 of the engine's SourceBoundary.lean,
        # saved with UTF-8 BOM + CRLF: trailing dot of `Then 0 = 0.` is at raw byte 81 / kept byte 75.
        sb_path = REPO_ROOT / "engine/validation/arta-engine/modules/SourceBoundary.lean"
        sb_text = sb_path.read_text(encoding="utf-8")
        sample_lf = (
            "namespace Corpus.Axler\n"
            "compass_book source Axler2024\n"
            "Theorem t\n"
            "  Then 0 = 0.\n"
            "end Corpus.Axler\n"
        )
        sample_lf_post = sample_lf.replace("0.\n", "0\n")
        self.assertTrue(
            sample_lf.replace("\n", "\\n") in sb_text or sample_lf_post.replace("\n", "\\n") in sb_text,
            "SourceBoundary.lean should contain either pre-switch or post-switch sample",
        )
        raw_crlf = b"\xef\xbb\xbf" + sample_lf.replace("\n", "\r\n").encode("utf-8")
        norm = period_rewriter.normalize_bytes(raw_crlf)
        self.assertTrue(norm.has_bom)
        dot_char = norm.text.index("0.") + 1
        kept_dot = norm.char_to_kept_byte[dot_char]
        raw_dot = norm.char_to_raw_byte[dot_char]
        self.assertEqual(kept_dot, 75)
        self.assertEqual(raw_dot, 81)
        self.assertEqual(norm.kept_byte_to_raw_byte(75), 81)
        self.assertEqual(raw_crlf[raw_dot:raw_dot + 1], b".")

        plan = convert_periods.analyze_bytes(raw_crlf, file="BomCrlf.arta", mode="engine")
        self.assertEqual(plan.flags, ())
        self.assertEqual(len(plan.edits), 1)
        self.assertEqual(plan.edits[0].dot_offset, 81)
        self.assertTrue(plan.rewritten_bytes.startswith(b"\xef\xbb\xbf"))
        self.assertIn(b"  Then 0 = 0\r\n", plan.rewritten_bytes)
        self.assertEqual(len(plan.rewritten_bytes), len(raw_crlf) - 1)

    def test_sentence_pairing_rejects_moved_boundary_with_same_count(self) -> None:
        from scripts import period_rewriter

        original = b"Theorem t\n  Let x : Nat.\n  Then x = x.\n"
        e1 = period_rewriter.DotEdit("t.lean", "let", 12, 24, 23, 2)
        e2 = period_rewriter.DotEdit("t.lean", "conclusion", 27, 38, 37, 3)
        rewritten = period_rewriter.rewrite(original, (e1, e2))

        old_regions = (
            period_rewriter.SentenceRegion("t.lean", "let", 2, 12, 24, 24, 25, 23, 2),
            period_rewriter.SentenceRegion("t.lean", "conclusion", 2, 27, 38, 38, 39, 37, 3),
        )
        good_new = (
            period_rewriter.SentenceRegion("t.lean", "let", 2, 12, 23, 23, 24, None, 2),
            period_rewriter.SentenceRegion("t.lean", "conclusion", 2, 26, 36, 36, 37, None, 3),
        )
        period_rewriter.verify_sentence_pairing(original, rewritten, old_regions, good_new, (e1, e2))

        # Moving a boundary by 1 byte without changing counts MUST fail.
        moved_new = (
            period_rewriter.SentenceRegion("t.lean", "let", 2, 12, 22, 22, 24, None, 2),
            period_rewriter.SentenceRegion("t.lean", "conclusion", 2, 26, 36, 36, 37, None, 3),
        )
        with self.assertRaises(period_rewriter.ConflictError):
            period_rewriter.verify_sentence_pairing(original, rewritten, old_regions, moved_new, (e1, e2))

    def test_create_only_output_refuses_existing_and_symlink_destinations(self) -> None:
        from scripts import period_rewriter

        with tempfile.TemporaryDirectory(prefix="arta-create-only-") as td:
            root = Path(td)
            src = root / "src"
            out = root / "out"
            src.mkdir()
            orig_a = b"a.\n"
            orig_b = b"b.\n"
            new_a = b"a\n"
            new_b = b"b\n"
            (src / "a.lean").write_bytes(orig_a)
            (src / "b.lean").write_bytes(orig_b)
            outputs = [
                period_rewriter.PlannedOutput(src / "a.lean", out / "a.lean", orig_a, new_a),
                period_rewriter.PlannedOutput(src / "b.lean", out / "b.lean", orig_b, new_b),
            ]

            # Existing empty OUT directory must be refused (696: OUT must not exist).
            out.mkdir()
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.apply_outputs(outputs, out_root=out)
            self.assertEqual(list(out.iterdir()), [])

            # Existing pre-populated OUT with partial/identical output must also be refused without touching it.
            (out / "a.lean").write_bytes(new_a)
            (out / ".b.lean.partial").write_bytes(b"half")
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.apply_outputs(outputs, out_root=out)
            self.assertFalse((out / "b.lean").exists())
            self.assertEqual((out / ".b.lean.partial").read_bytes(), b"half")

            # Absent OUT succeeds exclusively; a repeat to the same OUT must fail with zero changes.
            out_fresh = root / "out_fresh"
            fresh_outputs = [
                period_rewriter.PlannedOutput(src / "a.lean", out_fresh / "a.lean", orig_a, new_a),
                period_rewriter.PlannedOutput(src / "b.lean", out_fresh / "b.lean", orig_b, new_b),
            ]
            stats = period_rewriter.apply_outputs(fresh_outputs, out_root=out_fresh)
            self.assertEqual(stats.written, 2)
            self.assertEqual(stats.skipped_identical, 0)
            self.assertEqual((out_fresh / "a.lean").read_bytes(), new_a)
            self.assertEqual((out_fresh / "b.lean").read_bytes(), new_b)

            st_before = (out_fresh / "a.lean").stat()
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.apply_outputs(fresh_outputs, out_root=out_fresh)
            st_after = (out_fresh / "a.lean").stat()
            self.assertEqual(st_before.st_ino, st_after.st_ino)
            self.assertEqual(st_before.st_mtime_ns, st_after.st_mtime_ns)

            # Symlink at OUT is refused.
            out_link = root / "out_link"
            out_link.symlink_to(out)
            link_outputs = [
                period_rewriter.PlannedOutput(src / "a.lean", out_link / "a.lean", orig_a, new_a),
            ]
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.apply_outputs(link_outputs, out_root=out_link)

            # Same-file aliasing is refused on all filesystems via hard link, and via case alias when identical.
            hard_link = src / "a_link.lean"
            os.link(src / "a.lean", hard_link)
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.ensure_separate_paths(src / "a.lean", hard_link)
            case_alias = src / "A.lean"
            if case_alias.exists() and os.path.samefile(src / "a.lean", case_alias):
                with self.assertRaises(period_rewriter.ConflictError):
                    period_rewriter.ensure_separate_paths(src / "a.lean", case_alias)
            else:
                period_rewriter.ensure_separate_paths(src / "a.lean", case_alias)


class TestConvertPeriodsGrammarAndUncertainty(unittest.TestCase):
    """Tool (b): clean grammar coverage, positive controls, sample conversions, and unsure-line refusals."""

    def test_ch8b_sample_conversions_match_exact_expected(self) -> None:
        from scripts import convert_periods

        # Verify our frozen expected snippets match live Ch8B.lean (either pre-switch dotted or post-switch converted).
        ch8b = CHECKER_ROOT / "Corpus/Axler/Ch8B.lean"
        self.assertIn(
            _slice_lines(ch8b, 244, 255),
            (CH8B_MULTILINE_LABELED_BEFORE, CH8B_MULTILINE_LABELED_AFTER),
        )
        self.assertIn(
            _slice_lines(ch8b, 1161, 1171),
            (CH8B_NOTED_FACT_BEFORE, CH8B_NOTED_FACT_AFTER),
        )

        prefix = "import ArtaReader\nnamespace Test\narta_book\n\n"
        for label, before, after, expected_edits in (
            ("Ch8B:248 multiline labeled heading", CH8B_MULTILINE_LABELED_BEFORE, CH8B_MULTILINE_LABELED_AFTER, 5),
            ("Ch8B:1166 justified noted fact", CH8B_NOTED_FACT_BEFORE, CH8B_NOTED_FACT_AFTER, 6),
        ):
            with self.subTest(label=label):
                plan = convert_periods.analyze_bytes((prefix + before).encode("utf-8"), file="Ch8B.lean", mode="book")
                self.assertEqual(plan.flags, (), plan.flags)
                self.assertEqual(len(plan.edits), expected_edits)
                self.assertEqual(plan.rewritten_bytes.decode("utf-8"), prefix + after)

    def test_positive_controls_real_corpus_files(self) -> None:
        from scripts import convert_periods

        # 1. Frozen F049AppendixA.lean:69-73 (formula-internal let := bindings).
        plan_f049 = convert_periods.analyze_bytes(FROZEN_F049_LET_V041, file="F049AppendixA.lean", mode="auto")
        self.assertEqual(plan_f049.flags, (), plan_f049.flags)
        f049_text = plan_f049.rewritten_bytes.decode("utf-8")
        self.assertIn("  Then let u := U(h, x, β, T)\n", f049_text)
        self.assertIn("       let g := G(x, y, α, T)\n", f049_text)
        self.assertIn("       let w := W(h, y, s, α, β, u, g)\n", f049_text)
        self.assertIn("         S h u (g - u ⋅ w) w = s\nProof\n", f049_text)

        # 2. Frozen Almanac/Group.lean (aligned-`such that` structure definitions, `arta_chunk`).
        plan_grp = convert_periods.analyze_bytes(FROZEN_GROUP_STRUCTURE_V041, file="Group.lean", mode="auto")
        self.assertEqual(plan_grp.flags, (), plan_grp.flags)
        self.assertIn("    (inverse) for all a ∈ G, a⁻¹ ⋅ a = 1\n", plan_grp.rewritten_bytes.decode("utf-8"))

        # 3. Ch4.lean:533 (`is proved by` adaptor).
        ch4_snippet = (
            "import ArtaReader\narta_book\n"
            "Theorem 4.8 of Axler2024 is proved by zeros_le_degree.\n"
        )
        plan_ch4 = convert_periods.analyze_bytes(ch4_snippet.encode("utf-8"), file="Ch4.lean", mode="auto")
        self.assertEqual(plan_ch4.flags, ())
        self.assertEqual(
            plan_ch4.rewritten_bytes.decode("utf-8"),
            "import ArtaReader\narta_book\nTheorem 4.8 of Axler2024 is proved by zeros_le_degree\n",
        )

        # 4. Separate-line @[junk_condition] / @[junk_ok "..."], .re. projection, doc comments, cited bare conclusion.
        tricky = (
            "import ArtaReader\nnamespace T\narta_book\n\n"
            "/-- Throughout the book, we keep prose periods.\n"
            "Theorem fake\n  Then 0 = 0.\n-/\n"
            '@[junk_ok "Keep trailing dot."]\n'
            "Theorem cited_bare (cited: Src, Theorem 1.1)\n"
            "  0 = 0.\n\n"
            "@[junk_condition]\n"
            "Lemma real_part\n"
            "  Let z ∈ ℂ.\n"
            "  Then z.re = z.re.\n"
            "Proof\n"
            "  Then z.re = z.re, as desired\n"
            "    := rfl\n\n"
            "Theorem 1.1 lean_sig (x : Nat) : x = x := rfl\n"
            "end T\n"
        )
        plan_tricky = convert_periods.analyze_bytes(tricky.encode("utf-8"), file="Tricky.lean", mode="auto")
        self.assertEqual(plan_tricky.flags, (), plan_tricky.flags)
        out_tricky = plan_tricky.rewritten_bytes.decode("utf-8")
        self.assertIn('/-- Throughout the book, we keep prose periods.\nTheorem fake\n  Then 0 = 0.\n-/', out_tricky)
        self.assertIn('@[junk_ok "Keep trailing dot."]', out_tricky)
        self.assertIn("  0 = 0\n\n@[junk_condition]", out_tricky)
        self.assertIn("  Let z ∈ ℂ\n  Then z.re = z.re\nProof", out_tricky)
        self.assertIn("Theorem 1.1 lean_sig (x : Nat) : x = x := rfl", out_tricky)

    def test_legacy_engine_ch6a_matches_converted_pilot_lines(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        ch6a_bytes = _frozen_ch6a_v041()
        pilot_bytes = FROZEN_PILOT_ARTA_V041
        ch6a_plan = convert_periods.analyze_bytes(ch6a_bytes, file="engine/Corpus/Axler/Ch6A.lean", mode="book")
        self.assertEqual(ch6a_plan.flags, (), ch6a_plan.flags)
        pilot_plan = migrate_repo_periods.plan_engine_submitted_page(pilot_bytes, file="pilot.arta")
        migrate_repo_periods.verify_pilot_matches_ch6a(ch6a_plan.rewritten_bytes, pilot_plan.rewritten_bytes)

    def test_unsure_constructs_emit_zero_edits_and_flag_exact_line(self) -> None:
        from scripts import convert_periods

        cases = [
            (
                "same-line Let. Then",
                "import ArtaReader\narta_book\nTheorem t\n  Let x : Nat. Then x = x.\nProof\n  Then x = x, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "same-line Suppose. Then",
                "import ArtaReader\narta_book\nTheorem t\n  Suppose x = 2. Then x = 2.\nProof\n  Then x = 2, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "multiple trailing dots x.1..",
                "import ArtaReader\narta_book\nTheorem t\n  Then x.1..\nProof\n  Then x.1, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "ambiguous inline := in noted fact",
                "import ArtaReader\narta_book\nTheorem t\n  By h, x = 0. := h\n  Then x = 0.\nProof\n  Then x = 0, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "missing statement period",
                "import ArtaReader\narta_book\nTheorem t\n  Let x ∈ Nat\n  Then x = x.\nProof\n  Then x = x, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "same-line attribute before heading",
                "import ArtaReader\narta_book\n@[junk_condition] Theorem t\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n",
                "auto",
                3,
            ),
            (
                "macro wrapped heading",
                "import ArtaReader\narta_book\n#check_resource_limits\nTheorem t\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "open ... in wrapped heading",
                "import ArtaReader\narta_book\nopen Foo in\nTheorem t\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n",
                "auto",
                4,
            ),
            (
                "mixed tabs and spaces in heading",
                "import ArtaReader\narta_book\nTheorem t\n  Let x ∈ Nat.\n\tThen x = x.\nProof\n  Then x = x, as desired\n    := rfl\n",
                "auto",
                5,
            ),
            (
                "unexpected dedent in heading",
                "import ArtaReader\narta_book\nTheorem t\n    Let x ∈ Nat.\n  Then x = x.\nProof\n  Then x = x, as desired\n    := rfl\n",
                "auto",
                5,
            ),
            (
                "ambiguous mode auto with heading-like line",
                "Theorem t\n  Then 0 = 0.\n",
                "auto",
                1,
            ),
        ]
        for label, src, mode, expected_line in cases:
            with self.subTest(label=label):
                raw = src.encode("utf-8")
                plan = convert_periods.analyze_bytes(raw, file="Unsure.lean", mode=mode)
                self.assertTrue(plan.flags, f"expected flag for {label}")
                self.assertTrue(
                    any(f.line == expected_line for f in plan.flags),
                    f"expected line {expected_line} in {plan.flags}",
                )
                # Ensure the flagged line itself was NOT edited.
                orig_line = src.splitlines()[expected_line - 1]
                new_line = plan.rewritten_bytes.decode("utf-8").splitlines()[expected_line - 1]
                self.assertEqual(new_line, orig_line, f"flagged line was edited in {label}")


class TestMigrateRepoPeriodsToolA(unittest.TestCase):
    """Tool (a): ParseTrees AST extraction, agreement with Tool (b), and unknown-family refusal."""

    def test_parse_trees_ast_extraction_selects_only_statement_terminators(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        # Build a realistic ParseTrees JSON stream for Ch8B:248 (including notedSentence with child 3 '.'
        # BEFORE child 4 justification containing dots/projections, plus labelledConclusion).
        source = CH8B_MULTILINE_LABELED_BEFORE
        raw = source.encode("utf-8")

        def byte_range(needle: str, start: int = 0) -> list[int]:
            idx = raw.index(needle.encode("utf-8"), start)
            return [idx, idx + len(needle.encode("utf-8"))]

        def dot_atom_at(line_text: str) -> dict[str, object]:
            r = byte_range(line_text)
            dot_pos = r[1] - 1
            assert raw[dot_pos:dot_pos + 1] == b"."
            return {"t": ".", "r": [dot_pos, dot_pos + 1]}

        noted_r = byte_range(
            "By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W.\n"
            "    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)"
        )
        labelled_r = byte_range(
            "Then the following hold:\n"
            "    (a) ∀ k, G(μ k, T) is invariant under T;\n"
            "    (b) ∀ k, (generalizedRestriction T (μ k)) is nilpotent;\n"
            "    (c) sum_space (fun k ↦ G(μ k, T)) = Set.univ ∧\n"
            "      (fun k ↦ G(μ k, T)) is a direct sum."
        )
        fake_tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [0, len(raw)],
            "a": [
                {
                    "k": "Arta.Theorems.statement",
                    "r": [byte_range("Let T")[0], labelled_r[1]],
                    "a": [
                        {
                            "k": "null",
                            "r": [byte_range("Let T")[0], noted_r[1]],
                            "a": [
                                {
                                    "k": "Arta.Preamble.letSentence",
                                    "r": byte_range("Let T be a linear map from W to W."),
                                    "a": [
                                        {"t": "Let", "r": None},
                                        {"k": "Arta.Binders.letBinders", "r": None, "a": []},
                                        dot_atom_at("Let T be a linear map from W to W."),
                                    ],
                                },
                                {
                                    "k": "Arta.Preamble.letSentence",
                                    "r": byte_range("Let m ∈ ℕ and μ : Fin m → ℂ."),
                                    "a": [
                                        {"t": "Let", "r": None},
                                        {"k": "Arta.Binders.letBinders", "r": None, "a": []},
                                        dot_atom_at("Let m ∈ ℕ and μ : Fin m → ℂ."),
                                    ],
                                },
                                {
                                    "k": "Arta.Preamble.supposeSentence",
                                    "r": byte_range("Suppose μ lists the distinct eigenvalues of T."),
                                    "a": [
                                        {"t": "Suppose", "r": None},
                                        {"k": "null", "r": None, "a": []},
                                        {"k": "suppositions", "r": None, "a": []},
                                        dot_atom_at("Suppose μ lists the distinct eigenvalues of T."),
                                    ],
                                },
                                {
                                    "k": "Arta.Preamble.notedSentence",
                                    "r": noted_r,
                                    "a": [
                                        {"k": "Arta.Preamble.notedBy", "r": None, "a": []},
                                        {"k": "Arta.Preamble.notedFormula", "r": None, "a": []},
                                        {"k": "null", "r": None, "a": []},
                                        dot_atom_at("By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W."),
                                        # Justification child after the period — must NOT be edited even if it had dots!
                                        {
                                            "k": "null",
                                            "r": None,
                                            "a": [
                                                {
                                                    "k": "justification",
                                                    "r": None,
                                                    "a": [{"t": ".", "r": [noted_r[1] - 1, noted_r[1]]}],
                                                }
                                            ],
                                        },
                                    ],
                                },
                            ],
                        },
                        {
                            "k": "Arta.LabelledLists.labelledConclusion",
                            "r": labelled_r,
                            "a": [
                                {"k": "Arta.LabelledLists.labelledBody", "r": None, "a": []},
                                dot_atom_at("      (fun k ↦ G(μ k, T)) is a direct sum."),
                            ],
                        },
                    ],
                },
            ],
        }
        trees_ndjson = json.dumps(fake_tree) + "\n" + json.dumps({"declared": [], "commandCount": 1}) + "\n"
        plan_a = migrate_repo_periods.plan_lean_from_parse_trees(raw, trees_ndjson, file="Ch8B.lean")
        self.assertEqual(len(plan_a.edits), 5)
        self.assertEqual(plan_a.rewritten_bytes.decode("utf-8"), CH8B_MULTILINE_LABELED_AFTER)

        # Must agree byte-for-byte with Tool (b) on the same sample!
        plan_b = convert_periods.analyze_bytes(raw, file="Ch8B.lean", mode="manuscript")
        self.assertEqual(plan_a.rewritten_bytes, plan_b.rewritten_bytes)
        self.assertEqual([e.dot_offset for e in plan_a.edits], [e.dot_offset for e in plan_b.edits])

    def test_unknown_family_refused(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        # Confirm unknown family is refused.
        with self.assertRaises(ConflictError):
            migrate_repo_periods.classify_family(Path("unknown/mystery.xyz"))

    def test_ch8b_1166_noted_fact_tool_a_and_tool_b_agree(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        source = CH8B_NOTED_FACT_BEFORE
        raw = source.encode("utf-8")

        def byte_range(needle: str, start: int = 0) -> list[int]:
            idx = raw.index(needle.encode("utf-8"), start)
            return [idx, idx + len(needle.encode("utf-8"))]

        def dot_atom_at(line_text: str) -> dict[str, object]:
            r = byte_range(line_text)
            dot_pos = r[1] - 1
            assert raw[dot_pos:dot_pos + 1] == b"."
            return {"t": ".", "r": [dot_pos, dot_pos + 1]}

        noted_r = byte_range(
            "By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W.\n"
            "    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)"
        )
        concl_r = byte_range(
            "Then ∀ k, ∃ u : Fin (d k) → G(μ k, T),\n"
            "    IsBasis (F := ℂ) u (Set.univ : Set G(μ k, T)) ∧\n"
            "      ∀ i j, j ≤ i → ℳ(generalizedRestriction T (μ k), u) i j = 0."
        )
        fake_tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [0, len(raw)],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": byte_range("Let T be a linear map from W to W."),
                    "a": [{"t": "Let", "r": None}, {"k": "b", "r": None, "a": []}, dot_atom_at("Let T be a linear map from W to W.")],
                },
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": byte_range("Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ."),
                    "a": [{"t": "Let", "r": None}, {"k": "b", "r": None, "a": []}, dot_atom_at("Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ.")],
                },
                {
                    "k": "Arta.Preamble.supposeSentence",
                    "r": byte_range("Suppose μ lists the distinct eigenvalues of T."),
                    "a": [{"t": "Suppose", "r": None}, {"k": "b", "r": None, "a": []}, dot_atom_at("Suppose μ lists the distinct eigenvalues of T.")],
                },
                {
                    "k": "Arta.Preamble.supposeSentence",
                    "r": byte_range("Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k)."),
                    "a": [{"t": "Suppose", "r": None}, {"k": "b", "r": None, "a": []}, dot_atom_at("Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k).")],
                },
                {
                    "k": "Arta.Preamble.notedSentence",
                    "r": noted_r,
                    "a": [
                        {"k": "Arta.Preamble.notedBy", "r": None, "a": []},
                        {"k": "Arta.Preamble.notedFormula", "r": None, "a": []},
                        {"k": "null", "r": None, "a": []},
                        dot_atom_at("By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W."),
                        {"k": "null", "r": None, "a": []},
                    ],
                },
                {
                    "k": "Arta.Preamble.conclusion",
                    "r": concl_r,
                    "a": [
                        {"k": "body", "r": None, "a": []},
                        dot_atom_at("      ∀ i j, j ≤ i → ℳ(generalizedRestriction T (μ k), u) i j = 0."),
                    ],
                },
            ],
        }
        trees_ndjson = (
            json.dumps(fake_tree)
            + "\n"
            + json.dumps({"proofStartByte": raw.index(b"Proof"), "commandCount": 1})
            + "\n"
        )
        plan_a = migrate_repo_periods.plan_lean_from_parse_trees(
            raw, trees_ndjson, file="Ch8B.lean", family="indexed_manuscript"
        )
        plan_b = convert_periods.analyze_bytes(raw, file="Ch8B.lean", mode="manuscript")
        self.assertEqual(plan_b.flags, ())
        self.assertEqual(len(plan_a.edits), 6)
        self.assertEqual(plan_a.rewritten_bytes.decode("utf-8"), CH8B_NOTED_FACT_AFTER)
        self.assertEqual(plan_a.rewritten_bytes, plan_b.rewritten_bytes)
        self.assertEqual([e.dot_offset for e in plan_a.edits], [e.dot_offset for e in plan_b.edits])

    def test_attached_book_number_parts_wrapped_throughout_and_tree_symlinks(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, period_rewriter

        # Attached book-number parts like 1.28(b) and 6.3(b).
        attached = (
            "import ArtaReader\narta_book\n\n"
            "Definition 1.28(b) sub (w − v)\n"
            "  Let v, w ∈ V.\n"
            "  Define w - v = w + -v.\n"
        ).encode("utf-8")
        plan_att = convert_periods.analyze_bytes(attached, file="Ch1B.lean", mode="auto")
        self.assertEqual(plan_att.flags, ())
        self.assertEqual(len(plan_att.edits), 2)

        # Wrapped Throughout in both Tool (a) and Tool (b) engine mode.
        wrapped = (
            "namespace Corpus.Axler\n"
            "compass_book source Axler2024\n"
            "Throughout, let F be ℝ\n"
            "  or ℂ.\n"
            "Theorem t\n"
            "  Then 0 = 0.\n"
            "end Corpus.Axler\n"
        ).encode("utf-8")
        plan_a = migrate_repo_periods.plan_engine_submitted_page(wrapped, file="wrapped.arta")
        plan_b = convert_periods.analyze_bytes(wrapped, file="wrapped.arta", mode="engine")
        self.assertEqual(plan_b.flags, ())
        self.assertEqual(plan_a.rewritten_bytes, plan_b.rewritten_bytes)
        self.assertIn(b"Throughout, let F be \xe2\x84\x9d\n  or \xe2\x84\x82\n", plan_a.rewritten_bytes)

        # Conflict checks in period_rewriter.rewrite (non-dot, duplicate, unordered).
        raw = b"abc.\n"
        with self.assertRaises(period_rewriter.ConflictError):
            period_rewriter.rewrite(raw, (period_rewriter.DotEdit("f", "let", 0, 4, 2, 1),))
        with self.assertRaises(period_rewriter.ConflictError):
            period_rewriter.rewrite(
                b"a.b.\n",
                (
                    period_rewriter.DotEdit("f", "let", 2, 4, 3, 1),
                    period_rewriter.DotEdit("f", "let", 0, 2, 1, 1),
                ),
            )

        # Directory tree: skips .git/.lake, refuses symlink in SRC.
        with tempfile.TemporaryDirectory(prefix="arta-tree-") as td:
            root = Path(td)
            src = root / "src"
            out = root / "out"
            src.mkdir()
            (src / ".git").mkdir()
            (src / ".git" / "HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
            (src / ".lake").mkdir()
            (src / ".lake" / "ignored.lean").write_text("Theorem x\n  Then 0 = 0.\n", encoding="utf-8")
            (src / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
            (src / "First.lean").write_bytes(FROZEN_FIRST_LEAN_V041)

            summary = convert_periods.convert_path(src, out, mode="auto", apply=True)
            self.assertEqual(summary.flags, ())
            self.assertEqual(summary.total_removals, 2)
            self.assertTrue((out / "lake-manifest.json").is_file())
            self.assertFalse((out / ".git").exists())
            self.assertFalse((out / ".lake").exists())

            # Adding a symlink in SRC must be refused cleanly.
            (src / "evil.lean").symlink_to(src / "First.lean")
            with self.assertRaises(period_rewriter.ConflictError):
                convert_periods.convert_path(src, out, mode="auto", apply=False)


class TestR1P1Fixes(unittest.TestCase):
    """Tool A runs from the command line, and OUT cannot overwrite SRC through an alias."""

    def test_r1_f1_tool_a_cli_help_and_missing_or_unknown_inputs(self) -> None:
        help_res = subprocess.run(
            [sys.executable, "-m", "scripts.migrate_repo_periods", "--help"],
            cwd=CHECKER_ROOT,
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(help_res.returncode, 0, help_res.stderr + help_res.stdout)
        self.assertIn("usage:", help_res.stdout.lower())
        self.assertIn("--apply", help_res.stdout)

        with tempfile.TemporaryDirectory(prefix="arta-r1f1-missing-") as td:
            out = Path(td) / "OUT"
            missing_res = subprocess.run(
                [sys.executable, "-m", "scripts.migrate_repo_periods", "--apply", "never-existed", str(out)],
                cwd=CHECKER_ROOT,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(missing_res.returncode, 0, "missing input must exit non-zero")
            self.assertTrue(missing_res.stderr.strip(), "missing input must print a diagnostic")
            self.assertFalse(out.exists(), "missing input must not create OUT")

            unknown_res = subprocess.run(
                [sys.executable, "-m", "scripts.migrate_repo_periods", "--apply", "README.md", str(out)],
                cwd=CHECKER_ROOT,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(unknown_res.returncode, 0, "unknown family must exit non-zero")
            self.assertIn("unknown", unknown_res.stderr.lower())
            self.assertFalse(out.exists(), "unknown family must not create OUT")

    def test_r1_f1_tool_a_cli_preview_apply_and_repeat_on_real_sources(self) -> None:
        from scripts import migrate_repo_periods

        # 1. End-to-end CLI test on a frozen dotted repository fixture (`engine/Corpus/Axler/Ch6A.lean`).
        ch6a_rel = "engine/Corpus/Axler/Ch6A.lean"

        with tempfile.TemporaryDirectory(prefix="arta-r1f1-real-") as td:
            fake_cli_repo = _make_fake_engine_repo(Path(td))
            ch6a_src = fake_cli_repo / ch6a_rel
            orig_bytes = ch6a_src.read_bytes()
            out = Path(td) / "OUT"

            prev = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "scripts.migrate_repo_periods",
                    "--repo-root",
                    str(fake_cli_repo),
                    ch6a_rel,
                    str(out),
                ],
                cwd=CHECKER_ROOT,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(prev.returncode, 0, prev.stderr + prev.stdout)
            self.assertFalse(out.exists(), "preview must not create OUT")
            self.assertIn("legacy_ch6a", prev.stdout)
            self.assertIn("removals=4", prev.stdout)

            applied = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "scripts.migrate_repo_periods",
                    "--apply",
                    "--repo-root",
                    str(fake_cli_repo),
                    ch6a_rel,
                    str(out),
                ],
                cwd=CHECKER_ROOT,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(applied.returncode, 0, applied.stderr + applied.stdout)
            self.assertEqual(ch6a_src.read_bytes(), orig_bytes, "original source must remain untouched")
            dst_file = out / ch6a_rel
            self.assertTrue(dst_file.is_file(), f"expected migrated output at {dst_file}")
            self.assertEqual(len(dst_file.read_bytes()), len(orig_bytes) - 4)
            self.assertIn("written=1", applied.stdout)

            # Repeat --apply into existing OUT must fail (696: OUT must not exist; inode & mtime unchanged).
            st_before = dst_file.stat()
            repeat = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "scripts.migrate_repo_periods",
                    "--apply",
                    "--repo-root",
                    str(fake_cli_repo),
                    ch6a_rel,
                    str(out),
                ],
                cwd=CHECKER_ROOT,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(repeat.returncode, 3, repeat.stderr + repeat.stdout)
            st_after = dst_file.stat()
            self.assertEqual(st_before.st_ino, st_after.st_ino)
            self.assertEqual(st_before.st_mtime_ns, st_after.st_mtime_ns)

        # 2. Verify Tool A's migration driver actually calls run_parse_trees,
        #    run_heading_prefix_tree, summarize_by_family, and apply_plans (using frozen dotted inputs).
        first_raw = FROZEN_FIRST_LEAN_V041
        zero_raw = FROZEN_ZERO_SMUL_ARTA_V041
        called: list[str] = []

        orig_parse = migrate_repo_periods.run_parse_trees
        orig_heading = migrate_repo_periods.run_heading_prefix_tree
        orig_summarize = migrate_repo_periods.summarize_by_family
        orig_apply = migrate_repo_periods.apply_plans

        def fake_parse(lean_file: Path, **kwargs: object) -> str:
            called.append("run_parse_trees")
            dot1 = first_raw.index(b"Nat.") + 3
            dot2 = first_raw.index(b"n = n.") + 5
            tree = {
                "k": "Arta.Theorems.resultHeading",
                "r": [first_raw.index(b"Theorem"), dot2 + 1],
                "a": [
                    {
                        "k": "Arta.Preamble.letSentence",
                        "r": [first_raw.index(b"Let"), dot1 + 1],
                        "a": [{"t": "Let", "r": None}, {"t": ".", "r": [dot1, dot1 + 1]}],
                    },
                    {
                        "k": "Arta.Preamble.conclusion",
                        "r": [first_raw.index(b"Then"), dot2 + 1],
                        "a": [{"t": "Then", "r": None}, {"t": ".", "r": [dot2, dot2 + 1]}],
                    },
                ],
            }
            return json.dumps(tree) + "\n" + json.dumps({"declared": [], "commandCount": 1}) + "\n"

        def fake_heading(manuscript_file: Path, target: str, declaring_module: str, **kwargs: object) -> str:
            called.append("run_heading_prefix_tree")
            dot = zero_raw.index(b"= 0.") + 3
            tree = {
                "k": "Arta.Theorems.resultHeading",
                "r": [0, dot + 1],
                "a": [
                    {
                        "k": "Arta.Preamble.conclusion",
                        "r": [zero_raw.index(b"For"), dot + 1],
                        "a": [{"t": "For", "r": None}, {"t": ".", "r": [dot, dot + 1]}],
                    }
                ],
            }
            return (
                json.dumps(tree)
                + "\n"
                + json.dumps({"proofStartByte": zero_raw.index(b"Proof"), "commandCount": 1})
                + "\n"
            )

        def spy_summarize(*args: object, **kwargs: object) -> tuple[migrate_repo_periods.FamilyReport, ...]:
            called.append("summarize_by_family")
            return orig_summarize(*args, **kwargs)  # type: ignore[arg-type]

        def spy_apply(*args: object, **kwargs: object) -> object:
            called.append("apply_plans")
            return orig_apply(*args, **kwargs)  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory(prefix="arta-r1f1-wire-") as td:
            fake_repo = Path(td) / "repo"
            (fake_repo / "checker/starters").mkdir(parents=True)
            (fake_repo / "checker/starters/First.lean").write_bytes(first_raw)
            (fake_repo / "checker/starters/zero_smul.arta").write_bytes(zero_raw)
            out = Path(td) / "OUT"
            setattr(migrate_repo_periods, "run_parse_trees", fake_parse)
            setattr(migrate_repo_periods, "run_heading_prefix_tree", fake_heading)
            setattr(migrate_repo_periods, "summarize_by_family", spy_summarize)
            setattr(migrate_repo_periods, "apply_plans", spy_apply)
            try:
                rc = migrate_repo_periods.main(
                    [
                        "--apply",
                        "--repo-root",
                        str(fake_repo),
                        "checker/starters/First.lean",
                        "checker/starters/zero_smul.arta",
                        str(out),
                    ]
                )
            finally:
                setattr(migrate_repo_periods, "run_parse_trees", orig_parse)
                setattr(migrate_repo_periods, "run_heading_prefix_tree", orig_heading)
                setattr(migrate_repo_periods, "summarize_by_family", orig_summarize)
                setattr(migrate_repo_periods, "apply_plans", orig_apply)
            self.assertEqual(rc, 0)
            self.assertIn("run_parse_trees", called)
            self.assertIn("run_heading_prefix_tree", called)
            self.assertIn("summarize_by_family", called)
            self.assertIn("apply_plans", called)
            self.assertEqual(len((out / "checker/starters/First.lean").read_bytes()), 155)
            self.assertEqual(len((out / "checker/starters/zero_smul.arta").read_bytes()), len(zero_raw) - 1)

    def test_r1_f2_tool_b_refuses_case_alias_ancestor_and_preserves_originals(self) -> None:
        from scripts import convert_periods, period_rewriter

        first_bytes = FROZEN_FIRST_LEAN_V041
        self.assertEqual(len(first_bytes), 157)

        with tempfile.TemporaryDirectory(prefix="arta-r1f2-") as td:
            root = Path(td)
            book = root / "Book"
            nested = book / "Converted"
            nested.mkdir(parents=True)
            (book / "F.lean").write_bytes(first_bytes)
            (nested / "F.lean").write_bytes(first_bytes)

            # Exact reviewer reproduction on case-insensitive FS: Book vs book/Converted.
            book_lower = root / "book"
            if book_lower.exists() and os.path.samefile(book, book_lower):
                rc_preview = convert_periods.main([str(book), str(book_lower / "Converted")])
                self.assertNotEqual(rc_preview, 0, "preview must refuse overlapping case-alias OUT")

                rc_apply = convert_periods.main(["--apply", str(book), str(book_lower / "Converted")])
                self.assertNotEqual(rc_apply, 0, "apply must refuse overlapping case-alias OUT")
                self.assertEqual(len((book / "F.lean").read_bytes()), 157)
                self.assertEqual(len((nested / "F.lean").read_bytes()), 157)
                self.assertEqual((nested / "F.lean").read_bytes(), first_bytes)

                # Non-existent child under case-alias ancestor must also be refused before traversal.
                rc_new = convert_periods.main(["--apply", str(book), str(book_lower / "BrandNewOut")])
                self.assertNotEqual(rc_new, 0, "apply must refuse new child under case-alias SRC")
                self.assertFalse((book / "BrandNewOut").exists())

                # Reverse direction: SRC inside case-alias OUT must also be refused.
                rc_rev = convert_periods.main(["--apply", str(nested), str(book_lower)])
                self.assertNotEqual(rc_rev, 0, "apply must refuse OUT that is a case-alias ancestor of SRC")

            # Portable filesystem-independent check: hard-linked file inside batch cannot be overwritten.
            src_dir = root / "SrcDir"
            out_dir = root / "OutDir"
            src_dir.mkdir()
            out_dir.mkdir()
            (src_dir / "A.lean").write_bytes(first_bytes)
            (src_dir / "B.lean").write_bytes(first_bytes)
            # Make OutDir/A.lean a hard link to SrcDir/B.lean (a different source file read in the batch!).
            os.link(src_dir / "B.lean", out_dir / "A.lean")
            rc_hl = convert_periods.main(["--apply", str(src_dir), str(out_dir)])
            self.assertNotEqual(rc_hl, 0, "apply must refuse writing over a hard-linked source file")
            self.assertEqual(len((src_dir / "B.lean").read_bytes()), 157)

            # Direct apply_outputs refusal when dst shares identity with any src in the batch.
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.apply_outputs(
                    [
                        period_rewriter.PlannedOutput(src_dir / "A.lean", out_dir / "A.lean", first_bytes, first_bytes[:-2]),
                        period_rewriter.PlannedOutput(src_dir / "B.lean", out_dir / "B.lean", first_bytes, first_bytes[:-2]),
                    ],
                    out_root=out_dir,
                )

    def test_r1_f2_tool_a_refuses_overlapping_destination_before_traversal(self) -> None:
        from scripts import migrate_repo_periods

        # Using repo root (or case-only alias of checker/) as OUT must fail before any parser runs.
        rc_root = migrate_repo_periods.main(["--apply", "engine/Corpus/Axler/Ch6A.lean", str(REPO_ROOT)])
        self.assertNotEqual(rc_root, 0, "Tool A must refuse OUT overlapping SRC root")

        engine_upper = REPO_ROOT / "ENGINE"
        if engine_upper.exists() and os.path.samefile(REPO_ROOT / "engine", engine_upper):
            rc_alias = migrate_repo_periods.main(
                ["--apply", "engine/Corpus/Axler/Ch6A.lean", str(engine_upper)]
            )
            self.assertNotEqual(rc_alias, 0, "Tool A must refuse case-alias ancestor OUT")


class TestR1P2ToolBAndLauncher(unittest.TestCase):
    """Tool B: quoted identifiers, unmatched header delimiters, ambiguous interpolation, and wrapped commands."""

    def test_r1_f5_quoted_identifier_preserves_qualifier_dot_in_both_spellings(self) -> None:
        from scripts import convert_periods

        dotted = (
            "import ArtaReader\n"
            "namespace Example\n"
            "arta_book\n\n"
            "Theorem q\n"
            "  Nat.«zero» = Nat.«zero».\n"
            "Proof\n"
            "  Then Nat.«zero» = Nat.«zero», as desired\n"
            "    := rfl\n"
            "end Example\n"
        ).encode("utf-8")
        undotted = dotted.replace(b"Nat.\xc2\xabzero\xc2\xbb.\n", b"Nat.\xc2\xabzero\xc2\xbb\n", 1)

        plan_dotted = convert_periods.analyze_bytes(dotted, file="Quoted.lean", mode="book")
        self.assertEqual(plan_dotted.flags, (), plan_dotted.flags)
        self.assertEqual(len(plan_dotted.edits), 1)
        self.assertEqual(plan_dotted.rewritten_bytes, undotted)

        plan_undotted = convert_periods.analyze_bytes(undotted, file="Quoted.lean", mode="book")
        self.assertTrue(plan_undotted.flags, "undotted quoted-identifier sentence must flag missing period")
        self.assertEqual(plan_undotted.edits, (), "undotted quoted-identifier sentence must emit zero edits")
        self.assertEqual(plan_undotted.rewritten_bytes, undotted)
        self.assertNotIn(b"Nat\xc2\xabzero\xc2\xbb", plan_undotted.rewritten_bytes)

        with tempfile.TemporaryDirectory(prefix="arta-r1f5-") as td:
            src = Path(td) / "Quoted.lean"
            dst = Path(td) / "Out.lean"
            src.write_bytes(undotted)
            rc = convert_periods.main(["--mode", "book", str(src), str(dst)])
            self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)

    def test_r1_f6_unmatched_header_delimiters_terminate_and_flag_block(self) -> None:
        from scripts import convert_periods

        cases = [
            ("stray right bracket", "import ArtaReader\narta_book\nTheorem t ]\n  Then 0 = 0.\n", 3),
            ("stray right paren", "import ArtaReader\narta_book\nTheorem t (typo))\n  Then 0 = 0.\n", 3),
            ("stray right brace", "import ArtaReader\narta_book\nTheorem t }\n  Then 0 = 0.\n", 3),
            ("mismatched nested delimiters", "import ArtaReader\narta_book\nTheorem t ([)]\n  Then 0 = 0.\n", 3),
            ("unclosed universe params", "import ArtaReader\narta_book\nTheorem t.{u\n  Then 0 = 0.\n", 3),
        ]
        script = CHECKER_ROOT / "scripts/convert_periods.py"
        with tempfile.TemporaryDirectory(prefix="arta-r1f6-") as td:
            for idx, (label, text, expected_line) in enumerate(cases):
                with self.subTest(label=label):
                    src = Path(td) / f"bad_{idx}.lean"
                    dst = Path(td) / f"out_{idx}.lean"
                    raw = text.encode("utf-8")
                    src.write_bytes(raw)
                    try:
                        proc = subprocess.run(
                            [sys.executable, "-I", str(script), "--mode", "book", "--apply", str(src), str(dst)],
                            capture_output=True,
                            text=True,
                            timeout=2,
                        )
                    except subprocess.TimeoutExpired:
                        self.fail(f"{label} hung on unmatched delimiter")
                    self.assertEqual(proc.returncode, convert_periods.EXIT_UNCERTAIN, proc.stderr + proc.stdout)
                    self.assertIn(f":{expected_line}:", proc.stderr)
                    self.assertEqual(dst.read_bytes(), raw, f"{label} must emit zero edits")

    def test_r1_f7_strict_set_option_interpolation_ambiguity_exits_4_with_no_output(self) -> None:
        from scripts import convert_periods

        first_text = FROZEN_FIRST_LEAN_V041.decode("utf-8")
        marker = "Theorem reflexive\n"
        self.assertIn(marker, first_text)
        mutated = first_text.replace(marker, 'def prose := "{set_option foo true}"\n' + marker, 1)
        raw = mutated.encode("utf-8")

        plan = convert_periods.analyze_bytes(raw, file="FirstMut.lean", mode="auto")
        self.assertTrue(plan.file_uncertain)
        self.assertEqual(plan.edits, ())
        self.assertEqual(plan.rewritten_bytes, raw)
        self.assertTrue(any(f.line == 7 for f in plan.flags), plan.flags)

        with tempfile.TemporaryDirectory(prefix="arta-r1f7-") as td:
            src = Path(td) / "FirstMut.lean"
            dst = Path(td) / "Out.lean"
            src.write_bytes(raw)
            rc = convert_periods.main(["--mode", "auto", "--apply", str(src), str(dst)])
            self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
            self.assertFalse(dst.exists(), "strict LexError must produce no output file")

    def test_r1_f8_restricts_throughout_forms_and_checks_preceding_wrappers(self) -> None:
        from scripts import convert_periods

        flagged_cases = [
            (
                "prose Throughout",
                "import ArtaReader\narta_book\nThroughout, this is some prose.\n",
                3,
            ),
            (
                "open in before Throughout",
                "import ArtaReader\narta_book\nopen Foo in\nThroughout, let F be ℝ or ℂ.\n",
                4,
            ),
            (
                "macro before Throughout",
                "import ArtaReader\narta_book\n#check_resource_limits\nThroughout, let F be ℝ or ℂ.\n",
                4,
            ),
        ]
        for label, src, expected_line in flagged_cases:
            with self.subTest(label=label):
                raw = src.encode("utf-8")
                plan = convert_periods.analyze_bytes(raw, file="Dir.lean", mode="book")
                self.assertTrue(plan.flags, f"expected flag for {label}")
                self.assertEqual(plan.edits, (), f"expected zero edits for {label}")
                self.assertEqual(plan.rewritten_bytes, raw)
                self.assertTrue(any(f.line == expected_line for f in plan.flags), plan.flags)

        allowed = (
            "import ArtaReader\narta_book\n"
            "Throughout, let F be ℝ or ℂ.\n"
            "Throughout, suppose F ≠ 0.\n"
            "Throughout, we think of ℝ as a subfield of ℂ.\n"
            "Throughout, we apply polynomial functions to operators.\n"
        ).encode("utf-8")
        plan_ok = convert_periods.analyze_bytes(allowed, file="OkDir.lean", mode="book")
        self.assertEqual(plan_ok.flags, (), plan_ok.flags)
        self.assertEqual(len(plan_ok.edits), 4)


class TestR1P2ToolAAndRewriter(unittest.TestCase):
    """Tool A: complete records, residual counts and pairing; engine contexts; a BOM with CRLF line ends."""

    def test_r1_f3_rejects_empty_or_incomplete_parse_trees(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        first_raw = FROZEN_FIRST_LEAN_V041
        zero_raw = FROZEN_ZERO_SMUL_ARTA_V041

        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_lean_from_parse_trees(first_raw, "", file="First.lean", family="lean_book")
        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_lean_from_parse_trees(
                first_raw, '{"k":"Arta.Theorems.resultHeading","r":[0,10],"a":[]}\n', file="First.lean", family="lean_book"
            )
        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_lean_from_parse_trees(
                first_raw, '{"declared": []}\n', file="First.lean", family="lean_book"
            )
        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_lean_from_parse_trees(
                zero_raw, "", file="zero_smul.arta", family="indexed_manuscript"
            )
        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_lean_from_parse_trees(
                zero_raw,
                '{"k":"Arta.Theorems.resultHeading","r":[0,10],"a":[]}\n',
                file="zero_smul.arta",
                family="indexed_manuscript",
            )

    def test_r1_f3_printed_plans_report_sentences_and_pending_residuals_unmeasured(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        frozen_pairs = _frozen_printed_pairs_v041()
        printed_plans = []
        for name, printed_bytes, ms_bytes in frozen_pairs:
            ms_plan = convert_periods.analyze_bytes(ms_bytes, file=f"{name}/proof.arta.lean", mode="manuscript")
            p_plan = migrate_repo_periods.derive_printed_from_manuscript(
                printed_bytes,
                manuscript_bytes=ms_bytes,
                manuscript_edits=ms_plan.edits,
                manuscript_regions=ms_plan.regions,
                file=f"{name}/printed.arta",
            )
            printed_plans.append(p_plan)

        reports = migrate_repo_periods.summarize_by_family(printed_plans)
        self.assertEqual(len(reports), 1)
        rep = reports[0]
        self.assertEqual(rep.family, "engine_printed")
        self.assertEqual(rep.files, 11)
        self.assertEqual(rep.sentences, 27, "all 11 printed plans must report 27 sentences, not 0")
        self.assertEqual(rep.removals, 27)
        self.assertIsNone(rep.residuals, "pending post-switch residuals must be marked unmeasured (None), not 0")

        measured = migrate_repo_periods.summarize_by_family(
            printed_plans,
            residuals_by_file={p.file: 0 for p in printed_plans},
        )
        self.assertEqual(measured[0].residuals, 0)

    def test_r1_f3_pairing_rejects_shifted_code_end_layout_stop_and_comment_edit(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, period_rewriter

        # 1. Ch8B:248 notedSentence with deeper `:=` justification: 1-byte shift in code_end_byte
        #    or layout_stop_byte MUST fail verify_sentence_pairing.
        prefix = "import ArtaReader\nnamespace Test\narta_book\n\n"
        orig = (prefix + CH8B_MULTILINE_LABELED_BEFORE).encode("utf-8")
        plan_b = convert_periods.analyze_bytes(orig, file="Ch8B.lean", mode="book")
        self.assertEqual(plan_b.flags, ())
        self.assertEqual(len(plan_b.regions), 5)

        new_regions, new_flags = convert_periods.read_period_free_regions(
            plan_b.rewritten_bytes, file="Ch8B.lean", mode="book"
        )
        self.assertEqual(new_flags, ())
        period_rewriter.verify_sentence_pairing(
            orig, plan_b.rewritten_bytes, plan_b.regions, new_regions, plan_b.edits
        )

        # Shift code_end_byte by 1 byte on the notedSentence (index 3, Ch8B:248).
        noted = new_regions[3]
        self.assertEqual(noted.kind, "noted")
        shifted_code_end = list(new_regions)
        shifted_code_end[3] = period_rewriter.SentenceRegion(
            noted.file, noted.kind, noted.open_col, noted.start_byte, noted.end_byte,
            noted.code_end_byte - 1, noted.layout_stop_byte, noted.dot_offset, noted.line,
        )
        with self.assertRaises(period_rewriter.ConflictError):
            period_rewriter.verify_sentence_pairing(
                orig, plan_b.rewritten_bytes, plan_b.regions, shifted_code_end, plan_b.edits
            )

        # Shift layout_stop_byte by 1 byte on the notedSentence (index 3, Ch8B:248).
        shifted_layout = list(new_regions)
        shifted_layout[3] = period_rewriter.SentenceRegion(
            noted.file, noted.kind, noted.open_col, noted.start_byte, noted.end_byte,
            noted.code_end_byte, noted.layout_stop_byte - 1, noted.dot_offset, noted.line,
        )
        with self.assertRaises(period_rewriter.ConflictError):
            period_rewriter.verify_sentence_pairing(
                orig, plan_b.rewritten_bytes, plan_b.regions, shifted_layout, plan_b.edits
            )

        # 2. Rogue edit deleting a dot from a trailing `-- Keep.` comment MUST fail pairing.
        with_comment = b"Theorem t\n  Let x : Nat. -- Keep.\n  Then x = x.\n"
        d1 = with_comment.index(b"Nat.") + 3
        d_comment = with_comment.index(b"Keep.") + 4
        d2 = with_comment.index(b"x = x.") + 5
        e1 = period_rewriter.DotEdit("t.lean", "let", with_comment.index(b"Let"), d1 + 1, d1, 2)
        e_comment = period_rewriter.DotEdit("t.lean", "comment", d_comment, d_comment + 1, d_comment, 2)
        e2 = period_rewriter.DotEdit("t.lean", "conclusion", with_comment.index(b"Then"), d2 + 1, d2, 3)
        rogue_rewritten = period_rewriter.rewrite(with_comment, (e1, e_comment, e2))
        old_regs = (
            period_rewriter.SentenceRegion(
                "t.lean", "let", 2, with_comment.index(b"Let"), d1 + 1, d1 + 1, with_comment.index(b"  Then"), d1, 2
            ),
            period_rewriter.SentenceRegion(
                "t.lean", "conclusion", 2, with_comment.index(b"Then"), d2 + 1, d2 + 1, len(with_comment), d2, 3
            ),
        )
        new_regs = (
            period_rewriter.SentenceRegion(
                "t.lean", "let", 2, rogue_rewritten.index(b"Let"), rogue_rewritten.index(b"Nat") + 3,
                rogue_rewritten.index(b"Nat") + 3, rogue_rewritten.index(b"  Then"), None, 2
            ),
            period_rewriter.SentenceRegion(
                "t.lean", "conclusion", 2, rogue_rewritten.index(b"Then"), rogue_rewritten.index(b"x = x") + 5,
                rogue_rewritten.index(b"x = x") + 5, len(rogue_rewritten), None, 3
            ),
        )
        with self.assertRaises(period_rewriter.ConflictError):
            period_rewriter.verify_sentence_pairing(
                with_comment, rogue_rewritten, old_regs, new_regs, (e1, e_comment, e2)
            )

        # 3. Verify Tool A's migrate_inputs actually invokes verify_sentence_pairing.
        called_pairing: list[str] = []
        orig_verify = period_rewriter.verify_sentence_pairing

        def spy_verify(*args: object, **kwargs: object) -> None:
            called_pairing.append("called")
            orig_verify(*args, **kwargs)  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory(prefix="arta-r1f3-pair-") as td:
            fake_repo = _make_fake_engine_repo(Path(td))
            setattr(period_rewriter, "verify_sentence_pairing", spy_verify)
            try:
                plans, reports, _ = migrate_repo_periods.migrate_inputs(
                    ["engine/Corpus/Axler/Ch6A.lean"],
                    Path(td) / "OUT",
                    apply=False,
                    repo_root=fake_repo,
                )
            finally:
                setattr(period_rewriter, "verify_sentence_pairing", orig_verify)
            self.assertTrue(called_pairing, "Tool A must call verify_sentence_pairing during migration")
            self.assertEqual(len(plans), 1)
            self.assertEqual(reports[0].pairing_verified, 1)

    def test_r1_f4_context_requires_exact_prefix_and_engine_confirmation_rejects_wrong_namespace(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        pilot = FROZEN_PILOT_ARTA_V041
        heading_idx = pilot.index(b"Theorem 6.21 ")
        self.assertEqual(heading_idx, 138)

        stmt_plan = migrate_repo_periods.plan_engine_submitted_page(
            pilot,
            file="pilot.arta",
            expected_namespace="Corpus.Axler",
            expected_source="Axler2024",
        )
        # Dropping the trailing newline (137 of 138 prefix bytes) MUST be refused.
        with self.assertRaises(ConflictError):
            migrate_repo_periods.derive_engine_context(
                pilot[:137],
                statement_bytes=pilot,
                statement_plan=stmt_plan,
                file="context.arta",
            )
        # Exact 138-byte prefix succeeds.
        ctx_plan = migrate_repo_periods.derive_engine_context(
            pilot[:138],
            statement_bytes=pilot,
            statement_plan=stmt_plan,
            file="context.arta",
        )
        self.assertEqual(len(ctx_plan.edits), 2)

        # Replacing namespace with Wrong.Other must be refused in registered context.
        wrong_ns = pilot.replace(b"Corpus.Axler", b"Wrong.Other")
        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_engine_submitted_page(
                wrong_ns,
                file="pilot.arta",
                expected_namespace="Corpus.Axler",
                expected_source="Axler2024",
            )

        # Real old-reader confirmation check (using frozen repo + fail-closed check).
        with tempfile.TemporaryDirectory(prefix="arta-r1f4-eng-") as td:
            fake_repo = _make_fake_engine_repo(Path(td))
            # Without any engine binary or confirmer, migrate_inputs on engine_submitted must fail closed.
            with self.assertRaises(ConflictError):
                migrate_repo_periods.migrate_inputs(
                    ["engine/validation/arta-engine/modules/parallelogram/pilot.arta"],
                    Path(td) / "OUT",
                    repo_root=fake_repo,
                    engine_bin=Path(td) / "no-such-arta",
                )

            # Portable mock old-engine check verifying caller wiring for pilot, Wrong.Other, and linear-map-zero.
            stub = Path(td) / "stub-arta"
            stub.write_text(
                "#!/usr/bin/env python3\n"
                "import json, sys\n"
                "from pathlib import Path\n"
                "page = Path(sys.argv[2]).read_text(encoding='utf-8')\n"
                "target = sys.argv[sys.argv.index('--theorem') + 1] if '--theorem' in sys.argv else None\n"
                "if 'Wrong.Other' in page:\n"
                "    print(json.dumps({'verdict':'refused','stage':'statement shaping','cause':'namespace outside the registered chapter','exitCode':1,'target':None}))\n"
                "    sys.exit(1)\n"
                "if 'a linear map from V to W' in page:\n"
                "    print(json.dumps({'verdict':'no verdict','stage':'statement shaping','cause':'unavailable standing noun: a linear map from V to W','exitCode':2,'target':None}))\n"
                "    sys.exit(2)\n"
                "print(json.dumps({'verdict':'no verdict','stage':'proof input','cause':'missing export','exitCode':2,'target':target,'holes':[]}))\n"
                "sys.exit(2)\n",
                encoding="utf-8",
            )
            stub.chmod(0o755)
            confirmer_para = migrate_repo_periods.make_old_engine_confirmer(
                engine_bin=stub, target="Corpus.Axler.parallelogram", expected_missing_noun=None
            )
            confirmer_para(pilot)
            with self.assertRaises(ConflictError):
                confirmer_para(wrong_ns)

            lmz = FROZEN_LINEAR_MAP_ZERO_ARTA_V041
            confirmer_lmz = migrate_repo_periods.make_old_engine_confirmer(
                engine_bin=stub,
                target="Corpus.Axler.linear_map_zero",
                expected_missing_noun="a linear map from V to W",
            )
            confirmer_lmz(lmz)

            plans, _, _ = migrate_repo_periods.migrate_inputs(
                [
                    "engine/validation/arta-engine/modules/parallelogram/pilot.arta",
                    "engine/validation/arta-engine/statement-page/linear-map-zero.arta",
                ],
                Path(td) / "OUT",
                repo_root=fake_repo,
                engine_bin=stub,
            )
            self.assertEqual([len(p.edits) for p in plans], [4, 5])

    def test_r1_f9_bom_crlf_normalized_for_old_parsers_and_maps_raw_bytes(self) -> None:
        from scripts import migrate_repo_periods

        # HeadingPrefixTree.lean must strip leading UTF-8 BOM and normalize CRLF -> LF,
        # and support normalized Lean book elaboration preserving module context.
        hpt_src = (CHECKER_ROOT / "scripts/HeadingPrefixTree.lean").read_text(encoding="utf-8")
        self.assertIn("\\uFEFF", hpt_src, "HeadingPrefixTree.lean must strip leading UTF-8 BOM")
        self.assertIn("\\r\\n", hpt_src, "HeadingPrefixTree.lean must normalize CRLF to LF")
        self.assertIn("--book", hpt_src, "HeadingPrefixTree.lean must support normalized --book parsing")

        # Verify BOM+CRLF mapping for First.lean selects exact raw bytes 94 and 109.
        first_lf = FROZEN_FIRST_LEAN_V041
        first_bom_crlf = b"\xef\xbb\xbf" + first_lf.replace(b"\n", b"\r\n")
        dot1_kept = first_lf.index(b"Nat.") + 3
        dot2_kept = first_lf.index(b"n = n.") + 5
        tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [first_lf.index(b"Theorem"), dot2_kept + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [first_lf.index(b"Let"), dot1_kept + 1],
                    "a": [{"t": "Let", "r": None}, {"t": ".", "r": [dot1_kept, dot1_kept + 1]}],
                },
                {
                    "k": "Arta.Preamble.conclusion",
                    "r": [first_lf.index(b"Then"), dot2_kept + 1],
                    "a": [{"t": "Then", "r": None}, {"t": ".", "r": [dot2_kept, dot2_kept + 1]}],
                },
            ],
        }
        trees_ndjson = json.dumps(tree) + "\n" + json.dumps({"declared": [], "commandCount": 1}) + "\n"
        plan = migrate_repo_periods.plan_lean_from_parse_trees(
            first_bom_crlf, trees_ndjson, file="First.lean", family="lean_book"
        )
        self.assertEqual([e.dot_offset for e in plan.edits], [94, 109])
        self.assertTrue(plan.rewritten_bytes.startswith(b"\xef\xbb\xbf"))
        self.assertIn(b"  Let n \xe2\x88\x88 Nat\r\n", plan.rewritten_bytes)
        self.assertIn(b"  Then n = n\r\n", plan.rewritten_bytes)


class TestR1P3BuildNotes(unittest.TestCase):
    """A worktree's .git file, structure and layout alignment, check-controls, and files that look like staging leftovers."""

    def test_r1_f12_worktree_git_marker_file_is_not_copied_to_out(self) -> None:
        from scripts import convert_periods

        with tempfile.TemporaryDirectory(prefix="arta-r1f12-") as td:
            root = Path(td)
            src = root / "src"
            out = root / "out"
            src.mkdir()
            (src / ".git").write_text("gitdir: /some/repo/.git/worktrees/wt\n", encoding="utf-8")
            (src / "First.lean").write_text(
                "import ArtaReader\nnamespace F\narta_book\nTheorem t\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\nend F\n",
                encoding="utf-8",
            )
            summary = convert_periods.convert_path(src, out, mode="auto", apply=True)
            self.assertEqual(summary.flags, ())
            self.assertTrue((out / "First.lean").is_file())
            self.assertFalse((out / ".git").exists(), "worktree regular .git marker file must be skipped")

    def test_r1_f14_matrix_a_definitions_not_structures_and_layout_stop_aligned(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        defs = (
            "import ArtaReader\nnamespace Test\narta_book\n\n"
            "Definition 8.35 HasDiagonalBlocks (block diagonal matrix)\n"
            "  Let n, m ∈ ℕ and A : Fin n → Fin n → F and d : Fin m → ℕ.\n"
            "  Let B : (k : Fin m) → Fin (d k) → Fin (d k) → F.\n"
            "  A has diagonal blocks B of sizes d iff\n"
            "    n = ∑ k, d k.\n\n"
            "Definition BlockDiagonal (8.35 block diagonal matrices)\n"
            "  Let n ∈ ℕ and A : Fin n → Fin n → F.\n"
            "  A is block diagonal iff ∃ m : ℕ, m = n.\n\n"
            "Definition Symm (symmetric matrix)\n"
            "  Let n ∈ ℕ and A : Fin n → Fin n → F.\n"
            "  A is a symmetric matrix iff A = A.\n\n"
            "Definition VecSpace (vector space)\n"
            "  Let F be a field.\n"
            "  A vector space over F is a set V together with\n"
            "    an addition, written u + v ∈ V, for u, v ∈ V,\n"
            "  such that\n"
            "    (comm) for all u, v ∈ V, u + v = v + u.\n"
            "end Test\n"
        ).encode("utf-8")
        plan = convert_periods.analyze_bytes(defs, file="Ch8B.lean", mode="book")
        self.assertEqual(plan.flags, (), plan.flags)
        kinds_by_line = {r.line: r.kind for r in plan.regions}
        self.assertEqual(kinds_by_line[8], "definition", "Ch8B:988 'A has diagonal blocks ... iff' is a definition, not structure")
        self.assertEqual(kinds_by_line[13], "definition", "Ch8B:996 'A is block diagonal iff ...' is a definition, not structure")
        self.assertEqual(kinds_by_line[17], "definition", "'A is a symmetric matrix iff ...' is a definition, not structure")
        self.assertEqual(kinds_by_line[21], "structure", "'A vector space over F is a set V ...' must remain structure")

        # Tool A and Tool B layout_stop_byte must agree on First.lean:8 (both 86).
        first_lf = (
            "import ArtaReader\n\n"
            "namespace FirstBook\n\n"
            "arta_book\n\n"
            "Theorem reflexive\n"
            "  Let n ∈ Nat.\n"
            "  Then n = n.\n"
            "Proof\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "end FirstBook\n"
        ).encode("utf-8")
        dot1 = first_lf.index(b"Nat.") + 3
        dot2 = first_lf.index(b"n = n.") + 5
        tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [first_lf.index(b"Theorem"), dot2 + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [first_lf.index(b"Let"), dot1 + 1],
                    "a": [{"t": "Let", "r": None}, {"t": ".", "r": [dot1, dot1 + 1]}],
                },
                {
                    "k": "Arta.Preamble.conclusion",
                    "r": [first_lf.index(b"Then"), dot2 + 1],
                    "a": [{"t": "Then", "r": None}, {"t": ".", "r": [dot2, dot2 + 1]}],
                },
            ],
        }
        plan_a = migrate_repo_periods.plan_lean_from_parse_trees(
            first_lf, json.dumps(tree) + "\n" + json.dumps({"declared": [], "commandCount": 1}) + "\n", file="First.lean"
        )
        plan_b = convert_periods.analyze_bytes(first_lf, file="First.lean", mode="book")
        self.assertEqual(plan_a.regions[0].layout_stop_byte, 86)
        self.assertEqual(plan_a.regions, plan_b.regions)

    def test_r1_f15_check_controls_includes_period_tools_suite(self) -> None:
        controls = (CHECKER_ROOT / "check-controls").read_text(encoding="utf-8")
        self.assertIn("scripts.test_period_tools", controls)

    def test_r1_f16_no_staging_prefix_sweep_deletes_unrelated_files(self) -> None:
        from scripts import period_rewriter

        # Under 696, the shared create-only publisher never sweeps user directories by prefix.
        self.assertFalse(hasattr(period_rewriter, "_remove_converter_leftovers"))
        self.assertFalse(hasattr(period_rewriter, "STAGED_PREFIX"))

        with tempfile.TemporaryDirectory(prefix="arta-r1f16-") as td:
            root = Path(td)
            src = root / "src"
            out = root / "out"
            src.mkdir()
            out.mkdir()
            orig_a = b"a.\n"
            new_a = b"a\n"
            (src / "a.lean").write_bytes(orig_a)
            (out / "a.lean").write_bytes(new_a)
            staged_like = out / ".arta-period-staged-a.lean.notes.tmp"
            unrelated = out / ".b.lean.user.tmp"
            staged_like.write_bytes(b"user notes matching old prefix")
            unrelated.write_bytes(b"keep me")

            outputs = [
                period_rewriter.PlannedOutput(src / "a.lean", out / "a.lean", orig_a, new_a),
            ]
            with self.assertRaises(period_rewriter.ConflictError):
                period_rewriter.apply_outputs(outputs, out_root=out)
            self.assertEqual(staged_like.read_bytes(), b"user notes matching old prefix")
            self.assertEqual(unrelated.read_bytes(), b"keep me")


class TestCreateOnlyOutputAndStrictTrees(unittest.TestCase):
    """The tools never overwrite a file, and refuse malformed trees, wrappers and residual counts."""

    def test_r2_f1_unrelated_file_matching_old_staging_pattern_is_preserved(self) -> None:
        from scripts import convert_periods

        first_dotted = FROZEN_FIRST_LEAN_V041
        first_converted = first_dotted.replace(b"Nat.\n", b"Nat\n").replace(b"n = n.\n", b"n = n\n")
        self.assertEqual(len(first_dotted), 157)
        self.assertEqual(len(first_converted), 155)

        with tempfile.TemporaryDirectory(prefix="arta-r2f1-") as td:
            root = Path(td)

            # 1. A user's file with a staging file's name: dotted First stored in `.arta-period-staged-target.lean.notes.tmp`
            #    beside an already-converted `target.lean`. Must refuse existing target and preserve SRC intact.
            single_dir = root / "single"
            single_dir.mkdir()
            src_staged_name = single_dir / ".arta-period-staged-target.lean.notes.tmp"
            target_existing = single_dir / "target.lean"
            src_staged_name.write_bytes(first_dotted)
            target_existing.write_bytes(first_converted)

            rc_existing = convert_periods.main(
                ["--mode", "book", "--apply", str(src_staged_name), str(target_existing)]
            )
            self.assertEqual(rc_existing, convert_periods.EXIT_IO_OR_CONFLICT)
            self.assertTrue(src_staged_name.is_file(), "SRC matching old staging pattern must never be unlinked")
            self.assertEqual(src_staged_name.read_bytes(), first_dotted)
            self.assertEqual(target_existing.read_bytes(), first_converted)

            # 2. Same staging-pattern SRC written to an absent destination succeeds and preserves SRC.
            fresh_target = single_dir / "fresh.lean"
            src_fresh_name = single_dir / ".arta-period-staged-fresh.lean.notes.tmp"
            src_fresh_name.write_bytes(first_dotted)
            rc_fresh = convert_periods.main(
                ["--mode", "book", "--apply", str(src_fresh_name), str(fresh_target)]
            )
            self.assertEqual(rc_fresh, convert_periods.EXIT_OK)
            self.assertTrue(src_fresh_name.is_file(), "SRC matching old staging pattern must not be deleted on write")
            self.assertEqual(src_fresh_name.read_bytes(), first_dotted)
            self.assertEqual(fresh_target.read_bytes(), first_converted)

            # 3. The same in a tree: `F.lean` + `.arta-period-staged-F.lean.notes.tmp` in SRC tree.
            src_tree = root / "src_tree"
            out_tree = root / "out_tree"
            src_tree.mkdir()
            (src_tree / "F.lean").write_bytes(first_dotted)
            notes_bytes = b"unrelated notes matching old staging pattern\n"
            (src_tree / ".arta-period-staged-F.lean.notes.tmp").write_bytes(notes_bytes)

            rc_tree = convert_periods.main(["--mode", "book", "--apply", str(src_tree), str(out_tree)])
            self.assertEqual(rc_tree, convert_periods.EXIT_OK)
            self.assertEqual((out_tree / "F.lean").read_bytes(), first_converted)
            self.assertTrue(
                (out_tree / ".arta-period-staged-F.lean.notes.tmp").is_file(),
                "tree output must retain unrelated file matching old staging pattern",
            )
            self.assertEqual((out_tree / ".arta-period-staged-F.lean.notes.tmp").read_bytes(), notes_bytes)
            self.assertEqual((src_tree / ".arta-period-staged-F.lean.notes.tmp").read_bytes(), notes_bytes)

    def test_r2_f2_refuses_existing_unmarked_empty_identical_and_symlink_outputs(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        first_dotted = FROZEN_FIRST_LEAN_V041
        ch6a_rel = "engine/Corpus/Axler/Ch6A.lean"

        with tempfile.TemporaryDirectory(prefix="arta-r2f2-") as td:
            root = Path(td)
            fake_repo = _make_fake_engine_repo(root)
            ch6a_bytes = (fake_repo / ch6a_rel).read_bytes()

            # 1. Tool A: existing unmarked copy of legacy Ch6A in OUT must be refused.
            out_a = root / "out_a"
            ch6a_dst = out_a / ch6a_rel
            ch6a_dst.parent.mkdir(parents=True)
            ch6a_dst.write_bytes(ch6a_bytes)
            rc_a = migrate_repo_periods.main(["--apply", "--repo-root", str(fake_repo), ch6a_rel, str(out_a)])
            self.assertEqual(rc_a, migrate_repo_periods.EXIT_IO_OR_CONFLICT)
            self.assertEqual(ch6a_dst.read_bytes(), ch6a_bytes, "Tool A must never overwrite an existing file")

            # 2. Tool B, single file: existing unmarked copy of First at OUT must be refused.
            src_first = root / "First.lean"
            dst_first = root / "CopyFirst.lean"
            src_first.write_bytes(first_dotted)
            dst_first.write_bytes(first_dotted)
            rc_b_file = convert_periods.main(["--mode", "book", "--apply", str(src_first), str(dst_first)])
            self.assertEqual(rc_b_file, convert_periods.EXIT_IO_OR_CONFLICT)
            self.assertEqual(dst_first.read_bytes(), first_dotted, "Tool B must never overwrite an existing file")

            # 3. Existing empty OUT directory must fail in both Tool A and Tool B (preview and --apply).
            empty_out_a = root / "empty_out_a"
            empty_out_a.mkdir()
            self.assertEqual(
                migrate_repo_periods.main(["--repo-root", str(fake_repo), ch6a_rel, str(empty_out_a)]),
                migrate_repo_periods.EXIT_IO_OR_CONFLICT,
            )
            self.assertEqual(
                migrate_repo_periods.main(["--apply", "--repo-root", str(fake_repo), ch6a_rel, str(empty_out_a)]),
                migrate_repo_periods.EXIT_IO_OR_CONFLICT,
            )
            self.assertEqual(list(empty_out_a.iterdir()), [])

            src_dir = root / "src_dir"
            src_dir.mkdir()
            (src_dir / "First.lean").write_bytes(first_dotted)
            empty_out_b = root / "empty_out_b"
            empty_out_b.mkdir()
            self.assertEqual(
                convert_periods.main(["--mode", "book", str(src_dir), str(empty_out_b)]),
                convert_periods.EXIT_IO_OR_CONFLICT,
            )
            self.assertEqual(
                convert_periods.main(["--mode", "book", "--apply", str(src_dir), str(empty_out_b)]),
                convert_periods.EXIT_IO_OR_CONFLICT,
            )
            self.assertEqual(list(empty_out_b.iterdir()), [])

            # 4. Symlink at OUT pointing to an unrelated archive directory must be refused without touching archive.
            archive = root / "archive"
            archive.mkdir()
            link_out = root / "link_out"
            link_out.symlink_to(archive)
            self.assertEqual(
                convert_periods.main(["--mode", "book", "--apply", str(src_dir), str(link_out)]),
                convert_periods.EXIT_IO_OR_CONFLICT,
            )
            self.assertEqual(list(archive.iterdir()), [])

    def test_r2_f2_concurrent_arrival_cannot_be_overwritten(self) -> None:
        from scripts import period_rewriter

        first_dotted = FROZEN_FIRST_LEAN_V041
        first_converted = first_dotted.replace(b"Nat.\n", b"Nat\n").replace(b"n = n.\n", b"n = n\n")
        concurrent_payload = b"UNRELATED CONCURRENT WRITER SAVE\n"

        with tempfile.TemporaryDirectory(prefix="arta-r2f2-race-") as td:
            root = Path(td)
            src = root / "First.lean"
            dst = root / "Out.lean"
            src.write_bytes(first_dotted)

            real_replace = os.replace
            real_open = os.open
            injected = False

            def racing_replace(s: object, d: object, *args: object, **kwargs: object) -> None:
                nonlocal injected
                if not injected and Path(str(d)) == dst:
                    injected = True
                    dst.write_bytes(concurrent_payload)
                real_replace(s, d, *args, **kwargs)  # type: ignore[arg-type]

            def racing_open(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal injected
                is_excl_create = bool(flags & os.O_CREAT) and bool(flags & os.O_EXCL)
                if not injected and is_excl_create and Path(str(path)).name == dst.name:
                    injected = True
                    dst.write_bytes(concurrent_payload)
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "replace", racing_replace)
            setattr(os, "open", racing_open)
            try:
                with self.assertRaises(period_rewriter.ConflictError):
                    period_rewriter.apply_outputs(
                        [period_rewriter.PlannedOutput(src, dst, first_dotted, first_converted)]
                    )
            finally:
                setattr(os, "replace", real_replace)
                setattr(os, "open", real_open)

            self.assertTrue(injected, "concurrent arrival hook must fire during publication")
            self.assertEqual(
                dst.read_bytes(),
                concurrent_payload,
                "concurrently created unrelated file must remain untouched",
            )

    def test_r2_f2_shared_publisher_contract_modes_partial_failure_and_submission(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, publish

        with tempfile.TemporaryDirectory(prefix="arta-r2f2-pub-") as td:
            root = Path(td)

            # 1. Shared stdlib publisher accepts arbitrary bytes (source, license, executable, read-only)
            #    and preserves exact bytes and POSIX modes inside an exclusively created directory.
            out_dir = root / "published_tree"
            payloads = (
                publish.FilePayload(Path("First.lean"), b"Theorem t\n  Then 0 = 0\n", mode=0o644),
                publish.FilePayload(Path("LICENSE"), b"Apache-2.0\n", mode=0o444),
                publish.FilePayload(Path("bin/tool.sh"), b"#!/bin/sh\necho ok\n", mode=0o755),
            )
            res = publish.publish_new_tree(out_dir, payloads)
            self.assertEqual(res.written, 3)
            self.assertEqual((out_dir / "First.lean").read_bytes(), b"Theorem t\n  Then 0 = 0\n")
            self.assertEqual((out_dir / "LICENSE").read_bytes(), b"Apache-2.0\n")
            self.assertEqual((out_dir / "bin/tool.sh").read_bytes(), b"#!/bin/sh\necho ok\n")
            self.assertEqual(stat.S_IMODE((out_dir / "bin/tool.sh").stat().st_mode), 0o755)
            self.assertEqual(stat.S_IMODE((out_dir / "LICENSE").stat().st_mode), 0o444)
            # Restore writable mode on LICENSE so TemporaryDirectory cleanup succeeds on all systems.
            (out_dir / "LICENSE").chmod(0o644)

            # 2. Invalid batch fails validation BEFORE creating out_dir.
            bad_out = root / "bad_out"
            with self.assertRaises(publish.PublishError):
                publish.publish_new_tree(
                    bad_out,
                    (
                        publish.FilePayload(Path("a.lean"), b"ok"),
                        publish.FilePayload(Path("../escape.lean"), b"bad"),
                    ),
                )
            self.assertFalse(bad_out.exists(), "batch validation must refuse before creating OUT")

            # 3. Mid-batch failure leaves partial output directory in place and names it in the error.
            partial_out = root / "partial_out"
            real_open = os.open
            blocked_second = False

            def fail_second_open(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal blocked_second
                if (
                    not blocked_second
                    and bool(flags & os.O_CREAT)
                    and bool(flags & os.O_EXCL)
                    and str(path) == "second.lean"
                ):
                    blocked_second = True
                    raise FileExistsError(17, "injected concurrent arrival", str(path))
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "open", fail_second_open)
            try:
                with self.assertRaises(publish.PublishError) as err_ctx:
                    publish.publish_new_tree(
                        partial_out,
                        (
                            publish.FilePayload(Path("first.lean"), b"one\n"),
                            publish.FilePayload(Path("second.lean"), b"two\n"),
                        ),
                    )
            finally:
                setattr(os, "open", real_open)

            self.assertTrue(blocked_second)
            self.assertIn(str(partial_out), str(err_ctx.exception), "failure must name the partial output directory")
            self.assertTrue(partial_out.is_dir(), "partial output directory must be left in place on failure")
            self.assertEqual((partial_out / "first.lean").read_bytes(), b"one\n")

            # 4. Tool B tree mode preserves executable mode and verbatim license bytes through shared publisher.
            src_tree = root / "book_src"
            dst_tree = root / "book_dst"
            src_tree.mkdir()
            (src_tree / "First.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
            (src_tree / "LICENSE").write_bytes(b"Apache-2.0\n")
            exe_script = src_tree / "run.sh"
            exe_script.write_bytes(b"#!/bin/sh\nexit 0\n")
            exe_script.chmod(0o755)
            convert_periods.convert_path(src_tree, dst_tree, mode="book", apply=True)
            self.assertEqual(stat.S_IMODE((dst_tree / "run.sh").stat().st_mode), 0o755)
            self.assertEqual((dst_tree / "LICENSE").read_bytes(), b"Apache-2.0\n")

            # 5. Tool A's private submission.arta uses shared publish.publish_new_tree (not truncating write_bytes).
            stub = root / "stub-arta"
            stub.write_text(
                "#!/usr/bin/env python3\n"
                "import json, sys\n"
                "print(json.dumps({'verdict':'no verdict','stage':'proof input','cause':'missing export',"
                "'exitCode':2,'target':'Corpus.Axler.parallelogram','holes':[]}))\n"
                "sys.exit(2)\n",
                encoding="utf-8",
            )
            stub.chmod(0o755)
            pub_calls: list[Path] = []
            orig_pub_tree = publish.publish_new_tree

            def spy_pub_tree(
                target_dir: Path,
                files: object,
                *,
                protected_sources: object = (),
            ) -> publish.TreePublishResult:
                pub_calls.append(target_dir)
                return orig_pub_tree(target_dir, files, protected_sources=protected_sources)  # type: ignore[arg-type]

            setattr(publish, "publish_new_tree", spy_pub_tree)
            try:
                migrate_repo_periods.confirm_engine_submission_with_old_reader(
                    b"submission bytes\n",
                    target="Corpus.Axler.parallelogram",
                    engine_bin=stub,
                )
            finally:
                setattr(publish, "publish_new_tree", orig_pub_tree)
            self.assertTrue(pub_calls, "private submission.arta must route through shared publish_new_tree")

    def test_r2_f3_rejects_malformed_trees_bad_final_records_and_dropped_commands(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        first_raw = FROZEN_FIRST_LEAN_V041
        dot1 = first_raw.index(b"Nat.") + 3
        dot2 = first_raw.index(b"n = n.") + 5
        valid_tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [first_raw.index(b"Theorem"), dot2 + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [first_raw.index(b"Let"), dot1 + 1],
                    "a": [{"t": "Let", "r": None}, {"t": ".", "r": [dot1, dot1 + 1]}],
                },
                {
                    "k": "Arta.Preamble.conclusion",
                    "r": [first_raw.index(b"Then"), dot2 + 1],
                    "a": [{"t": "Then", "r": None}, {"t": ".", "r": [dot2, dot2 + 1]}],
                },
            ],
        }

        bad_streams = [
            ("k null and declared false", '{"k":null}\n{"declared":false}\n'),
            ("declared not list", json.dumps(valid_tree) + '\n{"declared":false,"commandCount":1}\n'),
            ("missing commandCount", json.dumps(valid_tree) + '\n{"declared":[]}\n'),
            ("dropped command mismatch", json.dumps(valid_tree) + '\n{"declared":[],"commandCount":2}\n'),
            ("boolean commandCount", json.dumps(valid_tree) + '\n{"declared":[],"commandCount":true}\n'),
            (
                "duplicate final record",
                json.dumps(valid_tree) + '\n{"declared":[],"commandCount":1}\n{"declared":[],"commandCount":1}\n',
            ),
            (
                "final record before tree",
                '{"declared":[],"commandCount":1}\n' + json.dumps(valid_tree) + "\n",
            ),
            (
                "malformed child missing a",
                json.dumps({"k": "Command", "r": [0, 1], "a": [{"k": "Bad"}]}) + '\n{"declared":[],"commandCount":1}\n',
            ),
            (
                "out-of-range node span",
                json.dumps({"k": "Command", "r": [0, len(first_raw) + 50], "a": []})
                + '\n{"declared":[],"commandCount":1}\n',
            ),
        ]
        for label, stream in bad_streams:
            with self.subTest(label=label):
                with self.assertRaises(ConflictError):
                    migrate_repo_periods.plan_lean_from_parse_trees(
                        first_raw, stream, file="First.lean", family="lean_book"
                    )

        # End-to-end: a dropped command on ResourceControls (e.g., #check_domain_limits missing from stream)
        # must fail BEFORE creating OUT or writing any bytes.
        rc_src = FROZEN_RESOURCE_CONTROLS_V041
        t1_dot1 = rc_src.index(b"Nat.") + 3
        t1_dot2 = rc_src.index(b"n + 1 - 1.") + 9
        partial_rc_stream = (
            json.dumps(
                {
                    "k": "Arta.Theorems.resultHeading",
                    "r": [rc_src.index(b"Theorem valid"), t1_dot2 + 1],
                    "a": [
                        {
                            "k": "Arta.Preamble.letSentence",
                            "r": [rc_src.index(b"Let n"), t1_dot1 + 1],
                            "a": [{"t": "Let", "r": None}, {"t": ".", "r": [t1_dot1, t1_dot1 + 1]}],
                        },
                        {
                            "k": "Arta.Preamble.conclusion",
                            "r": [rc_src.index(b"Then (n + 1)"), t1_dot2 + 1],
                            "a": [{"t": "Then", "r": None}, {"t": ".", "r": [t1_dot2, t1_dot2 + 1]}],
                        },
                    ],
                }
            )
            + '\n{"declared":[],"commandCount":2}\n'
        )
        orig_parse = migrate_repo_periods.run_parse_trees
        with tempfile.TemporaryDirectory(prefix="arta-r2f3-") as td:
            fake_repo = _make_fake_engine_repo(Path(td))
            out = Path(td) / "OUT"
            setattr(migrate_repo_periods, "run_parse_trees", lambda *_a, **_kw: partial_rc_stream)
            try:
                with self.assertRaises(ConflictError):
                    migrate_repo_periods.migrate_inputs(
                        ["checker/ArtaReader/Certify/ResourceControls.lean"],
                        out,
                        apply=True,
                        repo_root=fake_repo,
                    )
            finally:
                setattr(migrate_repo_periods, "run_parse_trees", orig_parse)
            self.assertFalse(out.exists(), "partial tree stream must refuse before creating OUT")

        hpt_src = (CHECKER_ROOT / "scripts/HeadingPrefixTree.lean").read_text(encoding="utf-8")
        self.assertIn("commandCount", hpt_src, "HeadingPrefixTree.lean must emit producer commandCount")

    def test_r2_f4_engine_confirmation_validates_noun_stage_verdict_exit_code_and_target(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        pilot = FROZEN_PILOT_ARTA_V041
        lmz = FROZEN_LINEAR_MAP_ZERO_ARTA_V041
        swapped_lmz = lmz.replace(b"from V to W.", b"from W to V.")

        with tempfile.TemporaryDirectory(prefix="arta-r2f4-") as td:
            root = Path(td)

            # 1. Swapped V/W returns "a linear map from W to V" -> MUST fail before write.
            fake_repo = root / "repo"
            (fake_repo / "checker/ArtaCore/Examples").mkdir(parents=True)
            (fake_repo / "checker/ArtaCore/Examples/release-theorems.tsv").write_text(
                "Corpus.Axler.linear_map_zero\tCorpus.Axler.Ch3A\tlinear_map_zero\n",
                encoding="utf-8",
            )
            lmz_rel = "engine/validation/arta-engine/statement-page/linear-map-zero.arta"
            (fake_repo / lmz_rel).parent.mkdir(parents=True)
            (fake_repo / lmz_rel).write_bytes(swapped_lmz)

            stub_swapped = root / "stub-swapped"
            stub_swapped.write_text(
                "#!/usr/bin/env python3\n"
                "import json, sys\n"
                "print(json.dumps({'verdict':'no verdict','stage':'statement shaping',"
                "'cause':'unavailable standing noun: a linear map from W to V','exitCode':2,'target':None}))\n"
                "sys.exit(2)\n",
                encoding="utf-8",
            )
            stub_swapped.chmod(0o755)
            out_swapped = root / "OUT_SWAPPED"
            with self.assertRaises(ConflictError):
                migrate_repo_periods.migrate_inputs(
                    [lmz_rel],
                    out_swapped,
                    apply=True,
                    repo_root=fake_repo,
                    engine_bin=stub_swapped,
                )
            self.assertFalse(out_swapped.exists(), "wrong missing noun must fail before creating OUT")

            # 2. Bad engine confirmation records (exit 0 with {}, contradictory verdict/exitCode/target/holes).
            bad_records: list[tuple[str, int, str]] = [
                ("exit 0 empty object", 0, "{}"),
                (
                    "exit 0 accepted despite missing export",
                    0,
                    json.dumps(
                        {
                            "verdict": "accepted",
                            "exitCode": 0,
                            "stage": None,
                            "target": "Corpus.Axler.parallelogram",
                            "cause": None,
                            "holes": [],
                        }
                    ),
                ),
                (
                    "contradictory verdict at proof input",
                    2,
                    json.dumps(
                        {
                            "verdict": "refused",
                            "exitCode": 2,
                            "stage": "proof input",
                            "target": "Corpus.Axler.parallelogram",
                            "holes": [],
                            "cause": "missing export",
                        }
                    ),
                ),
                (
                    "contradictory exitCode at proof input",
                    2,
                    json.dumps(
                        {
                            "verdict": "no verdict",
                            "exitCode": 1,
                            "stage": "proof input",
                            "target": "Corpus.Axler.parallelogram",
                            "holes": [],
                            "cause": "missing export",
                        }
                    ),
                ),
                (
                    "wrong target at proof input",
                    2,
                    json.dumps(
                        {
                            "verdict": "no verdict",
                            "exitCode": 2,
                            "stage": "proof input",
                            "target": "Corpus.Axler.other",
                            "holes": [],
                            "cause": "missing export",
                        }
                    ),
                ),
                (
                    "null holes at proof input",
                    2,
                    json.dumps(
                        {
                            "verdict": "no verdict",
                            "exitCode": 2,
                            "stage": "proof input",
                            "target": "Corpus.Axler.parallelogram",
                            "holes": None,
                            "cause": "missing export",
                        }
                    ),
                ),
            ]
            for idx, (label, exit_code, payload_json) in enumerate(bad_records):
                with self.subTest(label=label):
                    bad_bin = root / f"stub-bad-{idx}"
                    bad_bin.write_text(
                        "#!/usr/bin/env python3\n"
                        f"import sys\nprint({payload_json!r})\nsys.exit({exit_code})\n",
                        encoding="utf-8",
                    )
                    bad_bin.chmod(0o755)
                    with self.assertRaises(ConflictError):
                        migrate_repo_periods.confirm_engine_submission_with_old_reader(
                            pilot,
                            target="Corpus.Axler.parallelogram",
                            engine_bin=bad_bin,
                        )

    def test_r2_f5_unbalanced_attached_universe_params_flagged_preserved_and_exit_4(self) -> None:
        from scripts import convert_periods

        bad_cases = [
            ("mismatched bracket in universe list", "import ArtaReader\narta_book\nTheorem t.{u]}\n  Then 0 = 0.\n", 3),
            ("unclosed paren in universe list", "import ArtaReader\narta_book\nTheorem t.{u(}\n  Then 0 = 0.\n", 3),
            ("extra closing brace after universe list", "import ArtaReader\narta_book\nTheorem t.{u}}\n  Then 0 = 0.\n", 3),
            ("empty universe list", "import ArtaReader\narta_book\nTheorem t.{}\n  Then 0 = 0.\n", 3),
        ]
        with tempfile.TemporaryDirectory(prefix="arta-r2f5-") as td:
            for idx, (label, text, expected_line) in enumerate(bad_cases):
                with self.subTest(label=label):
                    raw = text.encode("utf-8")
                    plan = convert_periods.analyze_bytes(raw, file="Univ.lean", mode="book")
                    self.assertTrue(plan.flags, f"expected flag for {label}")
                    self.assertTrue(any(f.line == expected_line for f in plan.flags), plan.flags)
                    self.assertEqual(plan.edits, (), f"{label} must emit zero edits")
                    self.assertEqual(plan.rewritten_bytes, raw)

                    src = Path(td) / f"in_{idx}.lean"
                    dst = Path(td) / f"out_{idx}.lean"
                    src.write_bytes(raw)
                    rc = convert_periods.main(["--mode", "book", "--apply", str(src), str(dst)])
                    self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
                    self.assertEqual(dst.read_bytes(), raw)

        # Positive control: balanced universe param list converts cleanly.
        good = b"import ArtaReader\narta_book\nTheorem t.{u, v}\n  Then 0 = 0.\n"
        plan_good = convert_periods.analyze_bytes(good, file="GoodUniv.lean", mode="book")
        self.assertEqual(plan_good.flags, (), plan_good.flags)
        self.assertEqual(len(plan_good.edits), 1)

    def test_r2_f6_wrappers_same_line_multiline_and_blank_line_macros_flagged_and_exit_4(self) -> None:
        from scripts import convert_periods

        cases = [
            (
                "same-line open Foo in Throughout,",
                "import ArtaReader\narta_book\nopen Foo in Throughout, let F be ℝ or ℂ.\n",
                3,
            ),
            (
                "multiline open Foo / in / Throughout,",
                "import ArtaReader\narta_book\nopen Foo\n  in\nThroughout, let F be ℝ or ℂ.\n",
                5,
            ),
            (
                "multiline open Foo / in / Theorem",
                "import ArtaReader\narta_book\nopen Foo\n  in\nTheorem t\n  Then 0 = 0.\n",
                5,
            ),
            (
                "multiline open Foo / in Theorem on same line",
                "import ArtaReader\narta_book\nopen Foo\n  in Theorem t\n  Then 0 = 0.\n",
                4,
            ),
            (
                "multiline open Foo / comment / in / blank / Theorem",
                "import ArtaReader\narta_book\nopen Foo\n  -- comment\n  in\n\nTheorem t\n  Then 0 = 0.\n",
                7,
            ),
            (
                "omit in before Theorem",
                "import ArtaReader\narta_book\nomit [DecidableEq I] in\nTheorem t\n  Then 0 = 0.\n",
                4,
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="arta-r2f6-") as td:
            for idx, (label, text, expected_line) in enumerate(cases):
                with self.subTest(label=label):
                    raw = text.encode("utf-8")
                    plan = convert_periods.analyze_bytes(raw, file="Wrap.lean", mode="book")
                    self.assertTrue(plan.flags, f"expected flag for {label}")
                    self.assertTrue(any(f.line == expected_line for f in plan.flags), plan.flags)
                    self.assertEqual(plan.edits, (), f"{label} must emit zero edits")
                    self.assertEqual(plan.rewritten_bytes, raw)

                    src = Path(td) / f"wrap_{idx}.lean"
                    dst = Path(td) / f"wrap_out_{idx}.lean"
                    src.write_bytes(raw)
                    rc = convert_periods.main(["--mode", "book", "--apply", str(src), str(dst)])
                    self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
                    self.assertEqual(dst.read_bytes(), raw)

            # ResourceControls with its macros spaced out: blank line after each macro must still exit 4, 2 flags, 0 edits.
            rc_text = FROZEN_RESOURCE_CONTROLS_V041.decode("utf-8")
            spaced_rc = (
                rc_text.replace("#check_resource_limits\n", "#check_resource_limits\n\n", 1)
                .replace("#check_domain_limits\n", "#check_domain_limits\n\n", 1)
                .encode("utf-8")
            )
            plan_rc = convert_periods.analyze_bytes(spaced_rc, file="ResourceControls.lean", mode="book")
            self.assertEqual(len(plan_rc.flags), 2, plan_rc.flags)
            self.assertEqual(plan_rc.edits, ())
            self.assertEqual(plan_rc.rewritten_bytes, spaced_rc)
            rc_src = Path(td) / "ResourceControls.lean"
            rc_dst = Path(td) / "ResourceControls.out.lean"
            rc_src.write_bytes(spaced_rc)
            self.assertEqual(
                convert_periods.main(["--mode", "book", "--apply", str(rc_src), str(rc_dst)]),
                convert_periods.EXIT_UNCERTAIN,
            )
            self.assertEqual(rc_dst.read_bytes(), spaced_rc)

    def test_r2_f7_explicit_mapped_inputs_worked_628_and_published_fixtures_have_routes(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        self.assertEqual(
            migrate_repo_periods.classify_family(Path("checker/manuscripts/worked-6.28.arta.lean")),
            "indexed_manuscript",
        )
        self.assertEqual(
            migrate_repo_periods.resolve_manuscript_target(REPO_ROOT, "checker/manuscripts/worked-6.28.arta.lean"),
            ("Corpus.Axler.orthonormal_length_dim", "Corpus.Axler.Ch6B"),
        )
        for fixture_rel in (
            "checker/fixtures/Draft.lean",
            "checker/fixtures/Forms.lean",
            "checker/fixtures/Wlog.lean",
        ):
            with self.subTest(fixture=fixture_rel):
                self.assertEqual(migrate_repo_periods.classify_family(Path(fixture_rel)), "lean_book")

        # Unknown fixtures must still be refused.
        with self.assertRaises(ConflictError):
            migrate_repo_periods.classify_family(Path("checker/fixtures/UnlistedFixture.lean"))

    def test_r2_f8_live_corpus_controls_pass_pre_or_post_switch(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        # Every live corpus control must parse cleanly as EITHER pre-switch dotted OR post-switch period-free.
        live_book_controls = (
            CHECKER_ROOT / "Corpus/OpenAIMath/F049AppendixA.lean",
            CHECKER_ROOT / "ArtaReader/Almanac/Group.lean",
            CHECKER_ROOT / "starters/First.lean",
            CHECKER_ROOT / "fixtures/Draft.lean",
            CHECKER_ROOT / "fixtures/Forms.lean",
            CHECKER_ROOT / "fixtures/Wlog.lean",
            REPO_ROOT / "engine/Corpus/Axler/Ch6A.lean",
        )
        for path in live_book_controls:
            with self.subTest(path=str(path)):
                raw = path.read_bytes()
                dotted = convert_periods.analyze_bytes(raw, file=str(path), mode="book")
                period_free_regions, period_free_flags = convert_periods.read_period_free_regions(
                    raw, file=str(path), mode="book"
                )
                self.assertTrue(
                    (not dotted.flags and len(dotted.regions) > 0)
                    or (not period_free_flags and len(period_free_regions) > 0),
                    f"{path} parsed cleanly in neither pre-switch nor post-switch mode",
                )

        # Live worked-6.28 and 11 indexed manuscripts parse cleanly pre- or post-switch.
        for ms_path in (
            CHECKER_ROOT / "manuscripts/worked-6.28.arta.lean",
            CHECKER_ROOT / "starters/zero_smul.arta",
            *(entry.manuscript_path for entry in migrate_repo_periods.load_engine_printed_pairs(REPO_ROOT)),
        ):
            with self.subTest(manuscript=str(ms_path)):
                raw = ms_path.read_bytes()
                dotted = convert_periods.analyze_bytes(raw, file=str(ms_path), mode="manuscript")
                pf_regions, pf_flags = convert_periods.read_period_free_regions(
                    raw, file=str(ms_path), mode="manuscript"
                )
                self.assertTrue(
                    (not dotted.flags and len(dotted.regions) > 0)
                    or (not pf_flags and len(pf_regions) > 0),
                    f"{ms_path} parsed cleanly in neither pre-switch nor post-switch mode",
                )

        # Live pilot.arta and linear-map-zero.arta parse cleanly pre- or post-switch.
        for eng_path in (
            REPO_ROOT / "engine/validation/arta-engine/modules/parallelogram/pilot.arta",
            REPO_ROOT / "engine/validation/arta-engine/statement-page/linear-map-zero.arta",
        ):
            with self.subTest(engine_page=str(eng_path)):
                raw = eng_path.read_bytes()
                dotted = convert_periods.analyze_bytes(raw, file=str(eng_path), mode="engine")
                pf_regions, pf_flags = convert_periods.read_period_free_regions(
                    raw, file=str(eng_path), mode="engine"
                )
                self.assertTrue(
                    (not dotted.flags and len(dotted.regions) > 0)
                    or (not pf_flags and len(pf_regions) > 0),
                    f"{eng_path} parsed cleanly in neither pre-switch nor post-switch mode",
                )

    def test_r2_f9_validates_supplied_residuals_before_first_write(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        with tempfile.TemporaryDirectory(prefix="arta-r2f9-") as td:
            fake_repo = _make_fake_engine_repo(Path(td))
            out = Path(td) / "OUT"
            with self.assertRaises(ConflictError):
                migrate_repo_periods.migrate_inputs(
                    ["engine/Corpus/Axler/Ch6A.lean"],
                    out,
                    apply=True,
                    repo_root=fake_repo,
                    residuals_by_file={},
                )
            self.assertFalse(out.exists(), "missing residual counts must fail BEFORE creating OUT or writing bytes")


class TestPeriodsOnlyOutputAndBinding(unittest.TestCase):
    """The tools remove only period bytes, write only in the directory they made, and flag what they cannot read.

    They were committed after 9277260, before the tools were changed to pass them.
    """

    def test_r3_f1_tree_publisher_rejects_swapped_directory_and_verifies_binding(self) -> None:
        from scripts import convert_periods, publish

        with tempfile.TemporaryDirectory(prefix="arta-r3f1-") as td:
            root = Path(td)

            # 1. Directory swap: between mkdir and open, move created dir aside and
            #    put an existing directory containing user notes in its place.
            #    Must refuse with PublishError (and CLI exit 3), writing ZERO files into the substitute.
            case1 = root / "case1_notes"
            case1.mkdir()
            src1 = case1 / "src"
            src1.mkdir()
            (src1 / "First.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
            (src1 / "Second.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
            (src1 / "README.txt").write_bytes(b"readme\n")
            other1 = case1 / "existing_with_notes"
            other1.mkdir()
            notes_path = other1 / "notes.txt"
            notes_path.write_bytes(b"keep my notes\n")
            aside1 = case1 / "created_aside"
            out1 = case1 / "OUT"
            other1_ino = other1.stat().st_ino

            real_mkdir = os.mkdir
            real_open = os.open
            created_name_1: str | None = None
            swapped_1 = False

            def spy_mkdir_1(path: object, mode: int = 0o777, *, dir_fd: int | None = None) -> None:
                nonlocal created_name_1
                if dir_fd is None:
                    real_mkdir(path, mode)  # type: ignore[arg-type]
                else:
                    real_mkdir(path, mode, dir_fd=dir_fd)  # type: ignore[arg-type]
                    if created_name_1 is None:
                        created_name_1 = os.fsdecode(path)  # type: ignore[arg-type]

            def swap_open_1(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal swapped_1
                if (
                    not swapped_1
                    and created_name_1 is not None
                    and dir_fd is not None
                    and bool(flags & getattr(os, "O_DIRECTORY", 0))
                    and os.fsdecode(path) == created_name_1  # type: ignore[arg-type]
                ):
                    swapped_1 = True
                    target_entry = case1 / created_name_1
                    os.rename(target_entry, aside1)
                    os.rename(other1, target_entry)
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "mkdir", spy_mkdir_1)
            setattr(os, "open", swap_open_1)
            try:
                rc1 = convert_periods.main(["--mode", "book", "--apply", str(src1), str(out1)])
            finally:
                setattr(os, "mkdir", real_mkdir)
                setattr(os, "open", real_open)

            self.assertTrue(swapped_1, "the swap hook must fire between mkdir and open")
            self.assertEqual(rc1, convert_periods.EXIT_IO_OR_CONFLICT, "swapped directory must stop with exit 3")
            assert created_name_1 is not None
            swapped_dir = case1 / created_name_1
            self.assertEqual(swapped_dir.stat().st_ino, other1_ino)
            self.assertEqual(sorted(p.name for p in swapped_dir.iterdir()), ["notes.txt"])
            self.assertEqual((swapped_dir / "notes.txt").read_bytes(), b"keep my notes\n")
            self.assertEqual(list(aside1.iterdir()), [])

            # 2. Empty existing directory with default mode (0o755) swapped between mkdir and open must also stop.
            case2 = root / "case2_empty_755"
            case2.mkdir()
            other2 = case2 / "existing_empty"
            other2.mkdir(mode=0o755)
            other2.chmod(0o755)
            aside2 = case2 / "created_aside"
            out2 = case2 / "OUT"
            created_name_2: str | None = None
            swapped_2 = False

            def spy_mkdir_2(path: object, mode: int = 0o777, *, dir_fd: int | None = None) -> None:
                nonlocal created_name_2
                if dir_fd is None:
                    real_mkdir(path, mode)  # type: ignore[arg-type]
                else:
                    real_mkdir(path, mode, dir_fd=dir_fd)  # type: ignore[arg-type]
                    if created_name_2 is None:
                        created_name_2 = os.fsdecode(path)  # type: ignore[arg-type]

            def swap_open_2(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal swapped_2
                if (
                    not swapped_2
                    and created_name_2 is not None
                    and dir_fd is not None
                    and bool(flags & getattr(os, "O_DIRECTORY", 0))
                    and os.fsdecode(path) == created_name_2  # type: ignore[arg-type]
                ):
                    swapped_2 = True
                    target_entry = case2 / created_name_2
                    os.rename(target_entry, aside2)
                    os.rename(other2, target_entry)
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "mkdir", spy_mkdir_2)
            setattr(os, "open", swap_open_2)
            try:
                with self.assertRaises(publish.PublishError):
                    publish.publish_new_tree(
                        out2,
                        (publish.FilePayload(Path("a.lean"), b"a\n"),),
                    )
            finally:
                setattr(os, "mkdir", real_mkdir)
                setattr(os, "open", real_open)

            self.assertTrue(swapped_2)
            assert created_name_2 is not None
            self.assertEqual(list((case2 / created_name_2).iterdir()), [], "no files may land in swapped empty dir")

            # 3. Empty 0o700 substitute placed at OUT right before file writes (or right before claiming OUT):
            #    zero files may land in the substitute, and publish_new_tree must refuse before returning success.
            case3 = root / "case3_empty_700_out_swap"
            case3.mkdir()
            other3 = case3 / "existing_empty_700"
            other3.mkdir(mode=0o700)
            other3.chmod(0o700)
            aside3 = case3 / "out_aside"
            out3 = case3 / "OUT"
            swapped_3 = False

            def swap_on_first_file(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal swapped_3
                if (
                    not swapped_3
                    and dir_fd is not None
                    and bool(flags & os.O_CREAT)
                    and bool(flags & os.O_EXCL)
                    and out3.exists()
                ):
                    swapped_3 = True
                    os.rename(out3, aside3)
                    os.rename(other3, out3)
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "open", swap_on_first_file)
            try:
                with self.assertRaises(publish.PublishError):
                    publish.publish_new_tree(
                        out3,
                        (
                            publish.FilePayload(Path("first.lean"), b"one\n"),
                            publish.FilePayload(Path("second.lean"), b"two\n"),
                        ),
                    )
            finally:
                setattr(os, "open", real_open)

            self.assertTrue(swapped_3)
            self.assertEqual(list(out3.iterdir()), [], "substitute directory at OUT must stay completely empty")

            # 4. Concurrent arrival of an empty 0o700 directory at OUT before exclusive claim must fail cleanly.
            case4 = root / "case4_concurrent_out_empty_700"
            case4.mkdir()
            other4 = case4 / "other_empty_700"
            other4.mkdir(mode=0o700)
            other4.chmod(0o700)
            aside4 = case4 / "created_aside"
            out4 = case4 / "OUT"
            created_name_4: str | None = None
            injected_4 = False

            def spy_mkdir_4(path: object, mode: int = 0o777, *, dir_fd: int | None = None) -> None:
                nonlocal created_name_4
                if dir_fd is None:
                    real_mkdir(path, mode)  # type: ignore[arg-type]
                else:
                    real_mkdir(path, mode, dir_fd=dir_fd)  # type: ignore[arg-type]
                    if created_name_4 is None:
                        created_name_4 = os.fsdecode(path)  # type: ignore[arg-type]

            def race_out_4(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal injected_4
                if (
                    not injected_4
                    and created_name_4 is not None
                    and dir_fd is not None
                    and bool(flags & getattr(os, "O_DIRECTORY", 0))
                    and os.fsdecode(path) == created_name_4  # type: ignore[arg-type]
                ):
                    injected_4 = True
                    if created_name_4 == out4.name:
                        os.rename(out4, aside4)
                        os.rename(other4, out4)
                    else:
                        os.rename(other4, out4)
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "mkdir", spy_mkdir_4)
            setattr(os, "open", race_out_4)
            try:
                with self.assertRaises(publish.PublishError):
                    publish.publish_new_tree(
                        out4,
                        (publish.FilePayload(Path("a.lean"), b"a\n"),),
                    )
            finally:
                setattr(os, "mkdir", real_mkdir)
                setattr(os, "open", real_open)

            self.assertTrue(injected_4)
            self.assertEqual(list(out4.iterdir()), [], "concurrent empty 0o700 OUT must receive zero files")

            # 5. Swapping a newly created subdirectory inside OUT between mkdir and open with a non-empty dir stops.
            case5 = root / "case5_subdir_swap"
            case5.mkdir()
            other_sub = case5 / "existing_sub"
            other_sub.mkdir()
            (other_sub / "keep.txt").write_bytes(b"keep\n")
            aside_sub = case5 / "sub_aside"
            out5 = case5 / "OUT"
            swapped_5 = False

            def swap_sub_open(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                nonlocal swapped_5
                if (
                    not swapped_5
                    and dir_fd is not None
                    and bool(flags & getattr(os, "O_DIRECTORY", 0))
                    and os.fsdecode(path) == "sub"  # type: ignore[arg-type]
                    and (out5 / "sub").is_dir()
                ):
                    swapped_5 = True
                    os.rename(out5 / "sub", aside_sub)
                    os.rename(other_sub, out5 / "sub")
                if dir_fd is None:
                    return real_open(path, flags, mode)  # type: ignore[arg-type]
                return real_open(path, flags, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            setattr(os, "open", swap_sub_open)
            try:
                with self.assertRaises(publish.PublishError):
                    publish.publish_new_tree(
                        out5,
                        (publish.FilePayload(Path("sub/a.lean"), b"a\n"),),
                    )
            finally:
                setattr(os, "open", real_open)

            self.assertTrue(swapped_5)
            self.assertEqual(sorted(p.name for p in (out5 / "sub").iterdir()), ["keep.txt"])

    def test_ruling_700_planted_non_period_change_stops_before_write(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, period_rewriter
        from scripts.period_rewriter import ConflictError

        first_dotted = FROZEN_FIRST_LEAN_V041
        planted_variants: tuple[tuple[str, bytes], ...] = (
            ("character substitution", first_dotted.replace(b"n = n.", b"n = m")),
            ("inserted extra space", first_dotted.replace(b"Nat.", b"Nat ")),
            ("inserted extra period", first_dotted + b"."),
            ("moved period same length", first_dotted.replace(b"Nat.\n", b"Nat\n.")),
            ("period replaced with bang", first_dotted.replace(b"Nat.", b"Nat!")),
            ("deleted non-period byte", first_dotted.replace(b"Let n", b"Letn")),
            ("deleted newline byte", first_dotted.replace(b"Nat.\n", b"Nat")),
        )

        with tempfile.TemporaryDirectory(prefix="arta-r700-plant-") as td:
            root = Path(td)
            src_file = root / "First.lean"
            src_file.write_bytes(first_dotted)

            # 1. Direct apply_outputs must refuse EVERY planted non-period change before creating OUT.
            for idx, (label, tampered) in enumerate(planted_variants):
                with self.subTest(path="apply_outputs_file", variant=label):
                    dst_f = root / f"direct_file_{idx}.lean"
                    with self.assertRaises(ConflictError):
                        period_rewriter.apply_outputs(
                            [period_rewriter.PlannedOutput(src_file, dst_f, first_dotted, tampered)]
                        )
                    self.assertFalse(dst_f.exists(), f"{label} must not create output file")

                with self.subTest(path="apply_outputs_tree", variant=label):
                    dst_t = root / f"direct_tree_{idx}"
                    with self.assertRaises(ConflictError):
                        period_rewriter.apply_outputs(
                            [
                                period_rewriter.PlannedOutput(src_file, dst_t / "ok.lean", first_dotted, first_dotted),
                                period_rewriter.PlannedOutput(src_file, dst_t / "bad.lean", first_dotted, tampered),
                            ],
                            out_root=dst_t,
                        )
                    self.assertFalse(dst_t.exists(), f"{label} in 2nd file must refuse BEFORE creating OUT")

            # 2. Tool B single-file and tree modes: plant a non-period change via analyze_bytes and via rewrite.
            orig_analyze = convert_periods.analyze_bytes
            orig_rewrite = period_rewriter.rewrite

            def tampered_analyze(raw: bytes, *, file: str, mode: str = "auto") -> convert_periods.FilePlan:
                plan = orig_analyze(raw, file=file, mode=mode)
                if file.endswith("Bad.lean") or file == str(src_file):
                    bad_bytes = plan.rewritten_bytes.replace(b"n = n", b"n = m", 1)
                    return convert_periods.FilePlan(
                        file=plan.file,
                        mode=plan.mode,
                        original_bytes=plan.original_bytes,
                        rewritten_bytes=bad_bytes,
                        regions=plan.regions,
                        edits=plan.edits,
                        flags=plan.flags,
                        file_uncertain=plan.file_uncertain,
                    )
                return plan

            setattr(convert_periods, "analyze_bytes", tampered_analyze)
            try:
                dst_b_single = root / "b_single_out.lean"
                rc_single = convert_periods.main(["--mode", "book", "--apply", str(src_file), str(dst_b_single)])
                self.assertEqual(rc_single, convert_periods.EXIT_IO_OR_CONFLICT)
                self.assertFalse(dst_b_single.exists(), "Tool B single-file must stop before writing tampered bytes")

                src_tree = root / "b_src_tree"
                src_tree.mkdir()
                (src_tree / "Good.lean").write_bytes(first_dotted)
                (src_tree / "Bad.lean").write_bytes(first_dotted)
                dst_b_tree = root / "b_tree_out"
                rc_tree = convert_periods.main(["--mode", "book", "--apply", str(src_tree), str(dst_b_tree)])
                self.assertEqual(rc_tree, convert_periods.EXIT_IO_OR_CONFLICT)
                self.assertFalse(dst_b_tree.exists(), "Tool B tree must stop before creating OUT when any file has a non-period change")
            finally:
                setattr(convert_periods, "analyze_bytes", orig_analyze)

            def tampered_rewrite(original: bytes, edits: object) -> bytes:
                out = orig_rewrite(original, edits)  # type: ignore[arg-type]
                return out.replace(b"Nat", b"Int", 1)

            setattr(period_rewriter, "rewrite", tampered_rewrite)
            try:
                dst_rw = root / "b_rw_out.lean"
                rc_rw = convert_periods.main(["--mode", "book", "--apply", str(src_file), str(dst_rw)])
                self.assertEqual(rc_rw, convert_periods.EXIT_IO_OR_CONFLICT)
                self.assertFalse(dst_rw.exists(), "planted change in rewrite must stop before write")
            finally:
                setattr(period_rewriter, "rewrite", orig_rewrite)

            # 3. Tool A: planted non-period change (and tampered original_bytes) in planner stops before creating OUT.
            fake_repo = _make_fake_engine_repo(root)
            orig_plan_ch6a = migrate_repo_periods.plan_legacy_ch6a
            orig_verify_pair = migrate_repo_periods.verify_plan_pairing

            def tampered_plan_ch6a(raw: bytes, *, file: str) -> migrate_repo_periods.MigrationPlan:
                plan = orig_plan_ch6a(raw, file=file)
                return migrate_repo_periods.MigrationPlan(
                    file=plan.file,
                    family=plan.family,
                    original_bytes=plan.original_bytes,
                    rewritten_bytes=plan.rewritten_bytes.replace(b"Axler2024", b"Axler9999", 1),
                    regions=plan.regions,
                    edits=plan.edits,
                )

            setattr(migrate_repo_periods, "plan_legacy_ch6a", tampered_plan_ch6a)
            setattr(migrate_repo_periods, "verify_plan_pairing", lambda _plan: True)
            try:
                out_a = root / "tool_a_out"
                rc_a = migrate_repo_periods.main(
                    ["--apply", "--repo-root", str(fake_repo), "engine/Corpus/Axler/Ch6A.lean", str(out_a)]
                )
                self.assertEqual(rc_a, migrate_repo_periods.EXIT_IO_OR_CONFLICT)
                self.assertFalse(out_a.exists(), "Tool A must stop before creating OUT on planted non-period change")
            finally:
                setattr(migrate_repo_periods, "plan_legacy_ch6a", orig_plan_ch6a)
                setattr(migrate_repo_periods, "verify_plan_pairing", orig_verify_pair)

    def test_ruling_700_verify_only_period_bytes_removed_edge_cases(self) -> None:
        from scripts import period_rewriter
        from scripts.period_rewriter import ConflictError

        # Valid period-only removals (including empty, unchanged, consecutive dots, BOM+CRLF).
        for orig, cand in (
            (b"", b""),
            (b"abc", b"abc"),
            (b"...", b""),
            (b"a..b", b"a.b"),
            (b"a.b.c.", b"abc"),
            (b"\xef\xbb\xbfLet n \xe2\x88\x88 Nat.\r\n", b"\xef\xbb\xbfLet n \xe2\x88\x88 Nat\r\n"),
        ):
            period_rewriter.verify_only_period_bytes_removed(orig, cand, label="edge")

        # Invalid edits (any change other than removing 0x2E).
        for orig, cand in (
            (b"a", b"a."),
            (b"a.", b"a!"),
            (b"a.b", b"ab."),
            (b"a.b.", b"ab.."),
            (b"ab", b"a"),
            (b"a\xc2\xb7b", b"a\xc2b"),
            (b"\xef\xbb\xbfa.", b"a"),
        ):
            with self.subTest(orig=orig, cand=cand):
                with self.assertRaises(ConflictError):
                    period_rewriter.verify_only_period_bytes_removed(orig, cand, label="edge")

    def test_r3_f3_indented_and_multiline_open_in_wrappers_flagged_preserved_and_exit_4(self) -> None:
        from scripts import convert_periods

        # 1. An indented wrapper: `  open Nat in` (2 spaces) before `Theorem reflexive` in First.lean.
        first_text = FROZEN_FIRST_LEAN_V041.decode("utf-8")
        indented_open_first = first_text.replace(
            "Theorem reflexive\n", "  open Nat in\nTheorem reflexive\n", 1
        ).encode("utf-8")
        self.assertEqual(len(indented_open_first), 171)

        cases: list[tuple[str, bytes, tuple[str, ...], int]] = [
            ("indented open Nat in before First.lean Theorem", indented_open_first, ("auto", "book"), 8),
            (
                "split open / indented Nat in Throughout (book)",
                (
                    "import ArtaReader\n"
                    "arta_book\n"
                    "open\n"
                    "  Nat in Throughout, let n ∈ Nat.\n"
                ).encode("utf-8"),
                ("auto", "book"),
                4,
            ),
            (
                "split open / indented Nat in Throughout (bare auto)",
                (
                    "open\n"
                    "  Nat in Throughout, let n ∈ Nat.\n"
                ).encode("utf-8"),
                ("auto", "book"),
                2,
            ),
            (
                "indented multiline open / Nat in before col-0 Theorem",
                (
                    "import ArtaReader\n"
                    "arta_book\n"
                    "  open\n"
                    "    Nat in\n"
                    "Theorem reflexive\n"
                    "  Let n ∈ Nat.\n"
                    "  Then n = n.\n"
                ).encode("utf-8"),
                ("auto", "book"),
                5,
            ),
            (
                "split open / indented Nat in Theorem",
                (
                    "import ArtaReader\n"
                    "arta_book\n"
                    "open\n"
                    "  Nat in Theorem reflexive\n"
                    "  Let n ∈ Nat.\n"
                    "  Then n = n.\n"
                ).encode("utf-8"),
                ("auto", "book"),
                4,
            ),
            (
                "indented open Nat in above @[junk_condition] attribute",
                (
                    "import ArtaReader\n"
                    "arta_book\n"
                    "  open Nat in\n"
                    "@[junk_condition]\n"
                    "Theorem reflexive\n"
                    "  Let n ∈ Nat.\n"
                    "  Then n = n.\n"
                ).encode("utf-8"),
                ("auto", "book"),
                5,
            ),
            (
                "indented macro before Theorem",
                (
                    "import ArtaReader\n"
                    "arta_book\n"
                    "  #check_resource_limits\n"
                    "Theorem valid\n"
                    "  Let n ∈ Nat.\n"
                    "  Then n = n.\n"
                ).encode("utf-8"),
                ("auto", "book"),
                4,
            ),
        ]

        with tempfile.TemporaryDirectory(prefix="arta-r3f3-") as td:
            for idx, (label, raw, modes, expected_line) in enumerate(cases):
                for mode in modes:
                    with self.subTest(label=label, mode=mode):
                        plan = convert_periods.analyze_bytes(raw, file="Wrap.lean", mode=mode)
                        self.assertTrue(plan.flags, f"expected flag for {label} ({mode})")
                        self.assertTrue(any(f.line == expected_line for f in plan.flags), plan.flags)
                        self.assertEqual(plan.edits, (), f"{label} ({mode}) must emit zero edits")
                        self.assertEqual(plan.rewritten_bytes, raw)

                        src = Path(td) / f"in_{idx}_{mode}.lean"
                        dst = Path(td) / f"out_{idx}_{mode}.lean"
                        src.write_bytes(raw)
                        rc = convert_periods.main(["--mode", mode, "--apply", str(src), str(dst)])
                        self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
                        if not plan.file_uncertain:
                            self.assertEqual(dst.read_bytes(), raw)

        # Positive control: ordinary standalone `open` (including multiline `open`) WITHOUT `in` converts cleanly.
        plain_open = (
            "import ArtaReader\n"
            "arta_book\n"
            "open\n"
            "  Nat\n"
            "Throughout, let n ∈ Nat.\n"
            "Theorem reflexive\n"
            "  Let m ∈ Nat.\n"
            "  Then m = m.\n"
        ).encode("utf-8")
        plan_ok = convert_periods.analyze_bytes(plain_open, file="PlainOpen.lean", mode="book")
        self.assertEqual(plan_ok.flags, (), plan_ok.flags)
        self.assertEqual(len(plan_ok.edits), 3)

    def test_r3_f4_adaptor_validates_full_reference_and_universe_params(self) -> None:
        from scripts import convert_periods

        bad_adaptors: list[tuple[str, str]] = [
            (
                "mismatched universe bracket on adaptor",
                "import ArtaReader\narta_book\nTheorem 4.8 of Axler2024 is proved by zeros_le_degree.{u]}.\n",
            ),
            (
                "unsupported universe list on adaptor",
                "import ArtaReader\narta_book\nTheorem 4.8 of Axler2024 is proved by zeros_le_degree.{u}.\n",
            ),
            (
                "mismatched bracket on adaptor source",
                "import ArtaReader\narta_book\nTheorem 4.8 of Axler2024.{u]} is proved by zeros_le_degree.\n",
            ),
            (
                "extra trailing token on adaptor",
                "import ArtaReader\narta_book\nTheorem 4.8 of Axler2024 is proved by zeros_le_degree extra.\n",
            ),
            (
                "parenthesized reference on adaptor",
                "import ArtaReader\narta_book\nTheorem 4.8 of Axler2024 is proved by (zeros_le_degree).\n",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="arta-r3f4-") as td:
            for idx, (label, text) in enumerate(bad_adaptors):
                with self.subTest(label=label):
                    raw = text.encode("utf-8")
                    plan = convert_periods.analyze_bytes(raw, file="Adaptor.lean", mode="book")
                    self.assertTrue(plan.flags, f"expected flag for {label}")
                    self.assertTrue(any(f.line == 3 for f in plan.flags), plan.flags)
                    self.assertEqual(plan.edits, (), f"{label} must emit zero edits")
                    self.assertEqual(plan.rewritten_bytes, raw)

                    src = Path(td) / f"adaptor_{idx}.lean"
                    dst = Path(td) / f"adaptor_out_{idx}.lean"
                    src.write_bytes(raw)
                    rc = convert_periods.main(["--mode", "book", "--apply", str(src), str(dst)])
                    self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
                    self.assertEqual(dst.read_bytes(), raw)

        # Positive controls: valid identifier, qualified identifier, and numbered result adaptors convert cleanly.
        for label, line in (
            ("plain ident", "Theorem 4.8 of Axler2024 is proved by zeros_le_degree.\n"),
            ("qualified ident", "Theorem 4.8 of Axler2024 is proved by Axler.Ch4.zeros_le_degree.\n"),
            ("numbered result", "Theorem 3.8 of KhotNaor2009 is proved by Theorem 5.1.\n"),
            ("numbered part", "Lemma 8.17(b) of Axler2024 is proved by Proposition 8.17(b).\n"),
        ):
            with self.subTest(valid_adaptor=label):
                raw = ("import ArtaReader\narta_book\n" + line).encode("utf-8")
                plan = convert_periods.analyze_bytes(raw, file="GoodAdaptor.lean", mode="book")
                self.assertEqual(plan.flags, (), plan.flags)
                self.assertEqual(len(plan.edits), 1)
                self.assertEqual(plan.rewritten_bytes, raw[:-2] + b"\n")

    def test_r3_f6_book_final_record_requires_empty_declared_list(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        first_raw = FROZEN_FIRST_LEAN_V041
        dot1 = first_raw.index(b"Nat.") + 3
        dot2 = first_raw.index(b"n = n.") + 5
        valid_tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [first_raw.index(b"Theorem"), dot2 + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [first_raw.index(b"Let"), dot1 + 1],
                    "a": [{"t": "Let", "r": None}, {"t": ".", "r": [dot1, dot1 + 1]}],
                },
                {
                    "k": "Arta.Preamble.conclusion",
                    "r": [first_raw.index(b"Then"), dot2 + 1],
                    "a": [{"t": "Then", "r": None}, {"t": ".", "r": [dot2, dot2 + 1]}],
                },
            ],
        }
        stream = json.dumps(valid_tree) + '\n{"declared":[false],"commandCount":1}\n'
        with self.assertRaises(ConflictError):
            migrate_repo_periods.plan_lean_from_parse_trees(
                first_raw, stream, file="First.lean", family="lean_book"
            )

    def test_r3_f5_frozen_printed_pairs_match_real_prefixes_and_per_example_counts(self) -> None:
        from scripts import convert_periods

        expected_counts = {
            "zero_smul": 1,
            "scalar_neg_smul": 2,
            "linear_map_zero": 2,
            "ordered_degrees_independent": 3,
            "pythagoras": 3,
            "norm_basic": 2,
            "orthogonality_zero": 1,
            "parallelogram": 2,
            "orthonormal_linIndep": 3,
            "bessel": 3,
            "orthonormal_length_dim": 5,
        }
        frozen_pairs = _frozen_printed_pairs_v041()
        by_name = {name: (printed, ms) for name, printed, ms in frozen_pairs}
        self.assertEqual(set(by_name.keys()), set(expected_counts.keys()))
        for name, expected_edits in expected_counts.items():
            with self.subTest(example=name):
                printed_bytes, ms_bytes = by_name[name]
                plan = convert_periods.analyze_bytes(ms_bytes, file=f"{name}/proof.arta.lean", mode="manuscript")
                self.assertEqual(plan.flags, (), plan.flags)
                self.assertEqual(len(plan.edits), expected_edits)
                # Verify real printed prefix matches the live repo's printed.arta (pre- or post-switch).
                live_printed = (
                    REPO_ROOT / "engine/validation/arta-engine/modules" / name / "printed.arta"
                ).read_bytes()
                converted_printed = plan.rewritten_bytes[:len(printed_bytes) - expected_edits]
                self.assertIn(
                    live_printed,
                    (printed_bytes, converted_printed),
                    f"frozen {name}/printed.arta does not match real dotted or converted prefix",
                )
        # Both norm_basic and orthogonality_zero are multipart (`Proof of (a)`).
        for multipart_name in ("norm_basic", "orthogonality_zero"):
            printed_bytes, ms_bytes = by_name[multipart_name]
            tail = ms_bytes[len(printed_bytes):]
            self.assertTrue(tail.startswith(b"Proof of (a)\n"), f"{multipart_name} must retain multipart Proof of (a)")


class TestLabelledConclusionClassification(unittest.TestCase):
    """All four labelled-conclusion spellings and ordinary parenthesized conclusions choose the right period."""

    @staticmethod
    def _wrap_theorem(conclusion_body: str, *, preamble: str = "  Let n ∈ ℕ.\n") -> bytes:
        return (
            "import ArtaReader\n"
            "namespace Example\n"
            "arta_book\n\n"
            "Theorem sample\n"
            f"{preamble}"
            f"{conclusion_body}\n"
            "Proof\n"
            "  Then rfl, as desired\n"
            "    := rfl\n"
            "end Example\n"
        ).encode("utf-8")

    def _assert_conclusion_period_chosen(
        self,
        label: str,
        conclusion_body: str,
        *,
        preamble: str = "  Let n ∈ ℕ.\n",
    ) -> None:
        from scripts import convert_periods, period_rewriter

        raw = self._wrap_theorem(conclusion_body, preamble=preamble)
        expected_dots: list[int] = []
        if preamble:
            expected_dots.append(raw.index(b".\n", raw.index(b"Theorem sample\n")))
        expected_dots.append(raw.rindex(b".\nProof\n"))

        with self.subTest(case=label, phase="pre_switch"):
            plan = convert_periods.analyze_bytes(raw, file="Sample.lean", mode="book")
            self.assertEqual(plan.flags, (), plan.flags)
            self.assertFalse(plan.file_uncertain)
            self.assertEqual([e.dot_offset for e in plan.edits], expected_dots, label)

        with self.subTest(case=label, phase="post_switch"):
            pf_regions, pf_flags = convert_periods.read_period_free_regions(
                plan.rewritten_bytes, file="Sample.lean", mode="book"
            )
            self.assertEqual(pf_flags, (), pf_flags)
            self.assertEqual(len(pf_regions), len(plan.regions))
            period_rewriter.verify_sentence_pairing(
                raw, plan.rewritten_bytes, plan.regions, pf_regions, plan.edits
            )

    def test_the_following_hold_with_and_without_then(self) -> None:
        cases = (
            (
                "Then the following hold multiline",
                "  Then the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare the following hold multiline",
                "  the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1.",
                "",
            ),
            (
                "Then on own line before the following hold",
                "  Then\n    the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then the following hold single line",
                "  Then the following hold: (a) 0 = 0; (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
        )
        for label, body, preamble in cases:
            self._assert_conclusion_period_chosen(label, body, preamble=preamble)

    def test_the_following_are_equivalent_with_and_without_then(self) -> None:
        cases = (
            (
                "Then the following are equivalent multiline",
                "  Then the following are equivalent:\n    (a) n = 0;\n    (b) 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare the following are equivalent multiline",
                "  the following are equivalent:\n    (a) 0 = 0;\n    (b) 1 = 1.",
                "",
            ),
            (
                "Then on own line before the following are equivalent",
                "  Then\n    the following are equivalent:\n    (a) n = 0;\n    (b) 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then the following are equivalent single line",
                "  Then the following are equivalent: (a) n = 0; (b) 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare the following are equivalent single line",
                "  the following are equivalent: (a) 0 = 0, and (b) 1 = 1.",
                "",
            ),
        )
        for label, body, preamble in cases:
            self._assert_conclusion_period_chosen(label, body, preamble=preamble)

    def test_iff_labelled_list_with_and_without_then(self) -> None:
        cases = (
            (
                "Then U is a subspace of V iff multiline named labels (Ch1C:25)",
                "  Then U is a subspace of V iff\n"
                "    (additive identity) 0 ∈ U;\n"
                "    (closed under addition) for all u ∈ U and w ∈ U, u + w ∈ U;\n"
                "    (closed under scalar multiplication) for all a ∈ F and u ∈ U, a • u ∈ U.",
                "  Let U ⊆ V.\n",
            ),
            (
                "bare U is a subspace of V iff multiline named labels",
                "  U is a subspace of V iff\n"
                "    (additive identity) 0 ∈ U;\n"
                "    (closed under addition) for all u ∈ U and w ∈ U, u + w ∈ U.",
                "",
            ),
            (
                "Then P iff single line with comma and",
                "  Then n = 0 iff (a) n ≤ 0, and (b) 0 ≤ n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare P iff single line with semicolon",
                "  n = 0 iff (a) n ≤ 0; (b) 0 ≤ n.",
                "",
            ),
            (
                "Then P iff wrapped before iff",
                "  Then U is a subspace of V\n"
                "    iff (a) 0 ∈ U;\n"
                "    (b) 1 ∈ U.",
                "  Let U ⊆ V.\n",
            ),
            (
                "Then P iff single item",
                "  Then 0 = 0 iff (a) 0 = 0.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare P iff single item",
                "  0 = 0 iff (a) 0 = 0.",
                "",
            ),
        )
        for label, body, preamble in cases:
            self._assert_conclusion_period_chosen(label, body, preamble=preamble)

    def test_bare_labelled_list_with_and_without_then(self) -> None:
        cases = (
            (
                "Then bare list multiline semicolon",
                "  Then (a) n = n;\n    (b) n + 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare list without Then multiline semicolon",
                "  (a) n = n;\n    (b) n + 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare list without preamble or Then",
                "  (a) 0 = 0;\n    (b) 1 = 1.",
                "",
            ),
            (
                "Then on own line before bare list",
                "  Then\n    (a) n = n;\n    (b) n + 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then bare list comma and",
                "  Then (a) 0 = 0, and (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare list without Then comma and",
                "  (a) 0 = 0, and (b) 1 = 1.",
                "",
            ),
            (
                "Then bare list comma only",
                "  Then (a) 0 = 0, (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare list without Then comma only",
                "  (a) 0 = 0, (b) 1 = 1.",
                "",
            ),
            (
                "Then bare list multi-word labels",
                "  Then (closed under addition) 0 ∈ U; (closed under scaling) 1 ∈ U.",
                "  Let U ⊆ V.\n",
            ),
            (
                "Then bare list with quantifier inside first item",
                "  Then (a) ∀ k, (f k) = k, (b) 0 = 0.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then bare list with for-all inside first item",
                "  Then (a) for all x ∈ S, x ∈ T, (b) 0 = 0.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then single-item bare labelled quantifier",
                "  Then (a) ∀ k : ℕ, k = k.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare single-item labelled word formula",
                "  (a) for all k ∈ ℕ, k = k.",
                "",
            ),
        )
        for label, body, preamble in cases:
            self._assert_conclusion_period_chosen(label, body, preamble=preamble)

    def test_ordinary_conclusions_with_parenthesized_prefixes_stay_conclusion(self) -> None:
        cases = (
            ("Then (range n).card = n", "  Then (range n).card = n.", "  Let n ∈ ℕ.\n"),
            ("bare (range n).card = n", "  (range n).card = n.", ""),
            (
                "Then (range n).card = n and forall with paren",
                "  Then (range n).card = n ∧ ∀ k, (f k) = k.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (sumMap U) v = sum (Ch3E:328)",
                "  Then (sumMap U) v = ∑ k, (v k : V).",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (S - T) v = S v - T v (Ch5A:102)",
                "  Then (S - T) v = S v - T v.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (-T) v = -(T v) (Ch8A:243)",
                "  Then (-T) v = -(T v).",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (-a) • x = -(a • x)",
                "  Then (-a) • x = -(a • x).",
                "  Let a ∈ F.\n",
            ),
            (
                "Then (embed r) ∈ S",
                "  Then (embed r) ∈ S.",
                "  Let r ∈ R.\n",
            ),
            (
                "Then (BilinearFunctional V W), with ..., is a vector space (Ch9D:233)",
                "  Then (BilinearFunctional V W), with the additive identity, is a vector space over F.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (sum_space U) is a subspace of V",
                "  Then (sum_space U) is a subspace of V.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (U is a direct sum) ↔ ...",
                "  Then (U is a direct sum) ↔ ∀ w, w = 0.",
                "  Let n ∈ ℕ.\n",
            ),
            ("Then (a) holds", "  Then (a) holds.", "  Let n ∈ ℕ.\n"),
            ("Then (a) implies (b)", "  Then (a) implies (b).", "  Let n ∈ ℕ.\n"),
            ("Then (a) 0 = 0 (function application)", "  Then (a) 0 = 0.", "  Let n ∈ ℕ.\n"),
            (
                "Then (a) 0 = 0 ∧ ∀ k, (b) k = k (binder comma)",
                "  Then (a) 0 = 0 ∧ ∀ k, (b) k = k.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "Then (a) 0 = 0 ∧ for all x, y ∈ S, (b) x = y (for-all binder comma)",
                "  Then (a) 0 = 0 ∧ for all x, y ∈ S, (b) x = y.",
                "  Let n ∈ ℕ.\n",
            ),
            ("Then (h).iff (a) = 0 (.iff projection)", "  Then (h).iff (a) = 0.", "  Let n ∈ ℕ.\n"),
            ("Then diff (a) = 0 (word ending in iff)", "  Then diff (a) = 0.", "  Let n ∈ ℕ.\n"),
            ("Then (foo iff (a)) = 0 (bracketed iff)", "  Then (foo iff (a)) = 0.", "  Let n ∈ ℕ.\n"),
            ("Then (a) - b = 0 (binary minus)", "  Then (a) - b = 0.", "  Let n ∈ ℕ.\n"),
        )
        for label, body, preamble in cases:
            self._assert_conclusion_period_chosen(label, body, preamble=preamble)

    def test_reading_comparison_stays_strict_and_non_final_bare_sentences_stay_flagged(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, period_rewriter
        from scripts.period_rewriter import ConflictError

        # 1. Pairing verification MUST still reject kind disagreement (e.g. 'suppose' vs 'conclusion').
        raw = self._wrap_theorem("  Then (range n).card = n.")
        plan_b = convert_periods.analyze_bytes(raw, file="Strict.lean", mode="book")
        self.assertEqual(plan_b.regions[-1].kind, "conclusion")
        mismatched_regions = (
            *plan_b.regions[:-1],
            period_rewriter.SentenceRegion(
                file=plan_b.regions[-1].file,
                kind="suppose",
                open_col=plan_b.regions[-1].open_col,
                start_byte=plan_b.regions[-1].start_byte,
                end_byte=plan_b.regions[-1].end_byte,
                code_end_byte=plan_b.regions[-1].code_end_byte,
                layout_stop_byte=plan_b.regions[-1].layout_stop_byte,
                dot_offset=plan_b.regions[-1].dot_offset,
                line=plan_b.regions[-1].line,
            ),
        )
        mismatched_edits = (
            *plan_b.edits[:-1],
            period_rewriter.DotEdit(
                file=plan_b.edits[-1].file,
                kind="suppose",
                start_byte=plan_b.edits[-1].start_byte,
                end_byte=plan_b.edits[-1].end_byte,
                dot_offset=plan_b.edits[-1].dot_offset,
                line=plan_b.edits[-1].line,
            ),
        )
        mismatched_plan = migrate_repo_periods.MigrationPlan(
            file="Strict.lean",
            family="lean_book",
            original_bytes=raw,
            rewritten_bytes=plan_b.rewritten_bytes,
            regions=mismatched_regions,
            edits=mismatched_edits,
        )
        with self.assertRaises(ConflictError) as ctx:
            migrate_repo_periods.verify_plan_pairing(mismatched_plan)
        self.assertIn("paired sentence kind mismatch", str(ctx.exception))

        # 2. Non-final bare labelled list or bare iff sentence without `Then` must still flag as unrecognized.
        for label, bad_body in (
            ("non-final bare labelled list", "  (a) 0 = 0; (b) 1 = 1.\n  Then n = n."),
            ("non-final bare iff list", "  n = 0 iff (a) n ≤ 0; (b) 0 ≤ n.\n  Then n = n."),
        ):
            with self.subTest(non_final=label):
                bad_raw = self._wrap_theorem(bad_body)
                bad_plan = convert_periods.analyze_bytes(bad_raw, file="BadNonFinal.lean", mode="book")
                self.assertTrue(
                    any("unrecognized non-final sentence opener" in f.reason for f in bad_plan.flags),
                    bad_plan.flags,
                )


class TestManuscriptOriginalRoute(unittest.TestCase):
    """Route checker/manuscripts/*/original.lean using sibling proof.arta.lean's target."""

    def test_classify_and_resolve_all_eleven_manuscript_originals(self) -> None:
        from scripts import convert_periods, migrate_repo_periods

        tsv_path = CHECKER_ROOT / "ArtaCore/Examples/release-theorems.tsv"
        rows: list[tuple[str, str, str]] = []
        for line in tsv_path.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            target, module, example_dir = stripped.split("\t")
            rows.append((target, module, example_dir))
        self.assertEqual(len(rows), 11)

        live_originals = sorted((CHECKER_ROOT / "manuscripts").glob("*/original.lean"))
        self.assertEqual(len(live_originals), 11)
        self.assertEqual(
            [p.parent.name for p in live_originals],
            sorted(example_dir for _, _, example_dir in rows),
        )

        for target, module, example_dir in rows:
            orig_rel = f"checker/manuscripts/{example_dir}/original.lean"
            proof_rel = f"checker/manuscripts/{example_dir}/proof.arta.lean"
            with self.subTest(example=example_dir):
                self.assertEqual(
                    migrate_repo_periods.classify_family(Path(orig_rel), repo_root=REPO_ROOT),
                    "indexed_manuscript",
                )
                proof_target = migrate_repo_periods.resolve_manuscript_target(REPO_ROOT, proof_rel)
                orig_target = migrate_repo_periods.resolve_manuscript_target(REPO_ROOT, orig_rel)
                self.assertEqual(orig_target, proof_target)
                self.assertEqual(orig_target, (target, module))

                src_path, rel_posix, family = migrate_repo_periods.resolve_explicit_input(orig_rel, REPO_ROOT)
                self.assertEqual(src_path.resolve(), (REPO_ROOT / orig_rel).resolve())
                self.assertEqual(rel_posix, orig_rel)
                self.assertEqual(family, "indexed_manuscript")

                raw = src_path.read_bytes()
                dotted = convert_periods.analyze_bytes(raw, file=orig_rel, mode="manuscript")
                pf_regions, pf_flags = convert_periods.read_period_free_regions(
                    raw, file=orig_rel, mode="manuscript"
                )
                self.assertTrue(
                    (not dotted.flags and len(dotted.regions) > 0)
                    or (not pf_flags and len(pf_regions) > 0),
                    f"{orig_rel} parsed cleanly in neither pre-switch nor post-switch mode",
                )

    def test_refuse_orphan_unindexed_nested_and_symlinked_originals(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        with tempfile.TemporaryDirectory(prefix="arta-r730-orig-") as td:
            fake_repo = _make_fake_engine_repo(Path(td))
            ms_root = fake_repo / "checker/manuscripts"

            # Valid pair in fake repo (indexed in release-theorems.tsv).
            (ms_root / "zero_smul").mkdir(parents=True)
            (ms_root / "zero_smul/proof.arta.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            (ms_root / "zero_smul/original.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            self.assertEqual(
                migrate_repo_periods.classify_family(
                    Path("checker/manuscripts/zero_smul/original.lean"), repo_root=fake_repo
                ),
                "indexed_manuscript",
            )
            self.assertEqual(
                migrate_repo_periods.resolve_manuscript_target(
                    fake_repo, "checker/manuscripts/zero_smul/original.lean"
                ),
                ("Corpus.Axler.zero_smul", "Corpus.Axler.Ch1B"),
            )

            # Orphan original.lean without sibling proof.arta.lean must be refused.
            (ms_root / "orphan").mkdir()
            (ms_root / "orphan/original.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            with self.assertRaises(ConflictError):
                migrate_repo_periods.classify_family(
                    Path("checker/manuscripts/orphan/original.lean"), repo_root=fake_repo
                )
            with self.assertRaises(ConflictError):
                migrate_repo_periods.resolve_manuscript_target(
                    fake_repo, "checker/manuscripts/orphan/original.lean"
                )

            # Unindexed sibling pair (present on disk but absent from release-theorems.tsv) must be refused on resolve.
            (ms_root / "unindexed").mkdir()
            (ms_root / "unindexed/proof.arta.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            (ms_root / "unindexed/original.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            with self.assertRaises(ConflictError):
                migrate_repo_periods.resolve_manuscript_target(
                    fake_repo, "checker/manuscripts/unindexed/original.lean"
                )

            # Wrong depth or filename must be refused by classify_family.
            for bad_rel in (
                "checker/manuscripts/original.lean",
                "checker/manuscripts/zero_smul/nested/original.lean",
                "checker/manuscripts/zero_smul/other.lean",
            ):
                with self.subTest(bad_rel=bad_rel):
                    with self.assertRaises(ConflictError):
                        migrate_repo_periods.classify_family(Path(bad_rel), repo_root=fake_repo)

            # Symlinked sibling proof.arta.lean must be refused.
            (ms_root / "symlinked").mkdir()
            (ms_root / "symlinked/original.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            (ms_root / "symlinked/proof.arta.lean").symlink_to(ms_root / "zero_smul/proof.arta.lean")
            with self.assertRaises(ConflictError):
                migrate_repo_periods.classify_family(
                    Path("checker/manuscripts/symlinked/original.lean"), repo_root=fake_repo
                )
            with self.assertRaises(ConflictError):
                migrate_repo_periods.resolve_manuscript_target(
                    fake_repo, "checker/manuscripts/symlinked/original.lean"
                )

    def test_original_lean_routes_through_indexed_manuscript_migration_and_pairing(self) -> None:
        from scripts import migrate_repo_periods

        with tempfile.TemporaryDirectory(prefix="arta-r730-migrate-orig-") as td:
            root = Path(td)
            fake_repo = _make_fake_engine_repo(root)
            ms_dir = fake_repo / "checker/manuscripts/zero_smul"
            ms_dir.mkdir(parents=True)
            raw = FROZEN_ZERO_SMUL_ARTA_V041
            (ms_dir / "proof.arta.lean").write_bytes(raw)
            (ms_dir / "original.lean").write_bytes(raw)

            stmt_start = raw.index(b"For all")
            dot_pos = raw.index(b"= 0.") + 3
            proof_start = raw.index(b"Proof")
            fake_tree = {
                "k": "Arta.Theorems.resultHeading",
                "r": [0, dot_pos + 1],
                "a": [
                    {
                        "k": "Arta.Preamble.conclusion",
                        "r": [stmt_start, dot_pos + 1],
                        "a": [{"t": ".", "r": [dot_pos, dot_pos + 1]}],
                    }
                ],
            }
            fake_stream = (
                json.dumps(fake_tree)
                + "\n"
                + json.dumps({"proofStartByte": proof_start, "commandCount": 1})
                + "\n"
            )
            calls: list[tuple[Path, str, str]] = []
            orig_runner = migrate_repo_periods.run_heading_prefix_tree

            def stub_runner(
                manuscript_file: Path,
                target: str,
                declaring_module: str,
                *,
                checker_root: Path = migrate_repo_periods.ROOT,
                timeout_seconds: int = 300,
                lean_path: str | None = None,
            ) -> str:
                del checker_root, timeout_seconds, lean_path
                calls.append((manuscript_file.resolve(), target, declaring_module))
                return fake_stream

            setattr(migrate_repo_periods, "run_heading_prefix_tree", stub_runner)
            try:
                out_dir = root / "OUT"
                plans, reports, apply_stats = migrate_repo_periods.migrate_inputs(
                    ["checker/manuscripts/zero_smul/original.lean"],
                    out_dir,
                    apply=False,
                    repo_root=fake_repo,
                )
            finally:
                setattr(migrate_repo_periods, "run_heading_prefix_tree", orig_runner)

            self.assertIsNone(apply_stats)
            self.assertFalse(out_dir.exists(), "preview mode must not create OUT")
            self.assertEqual(
                calls,
                [((ms_dir / "original.lean").resolve(), "Corpus.Axler.zero_smul", "Corpus.Axler.Ch1B")],
            )
            self.assertEqual(len(plans), 1)
            self.assertEqual(plans[0].family, "indexed_manuscript")
            self.assertEqual(len(plans[0].edits), 1)
            self.assertEqual(plans[0].rewritten_bytes, raw[:dot_pos] + raw[dot_pos + 1:])
            self.assertEqual(len(reports), 1)
            self.assertEqual(reports[0].pairing_verified, 1)
            self.assertEqual(reports[0].pairing_unmeasured, 0)


class TestConclusionKindAndOriginalRoute(unittest.TestCase):
    """One conclusion kind; non-final lines are flagged; an original takes its sibling manuscript's target first."""

    @staticmethod
    def _wrap_book_theorem(body: str, *, preamble: str = "  Let n ∈ ℕ.\n") -> bytes:
        return (
            "import ArtaReader\n"
            "namespace Example\n"
            "arta_book\n\n"
            "Theorem sample\n"
            f"{preamble}"
            f"{body}\n"
            "Proof\n"
            "  Then rfl, as desired\n"
            "    := rfl\n"
            "end Example\n"
        ).encode("utf-8")

    def test_one_conclusion_kind_in_text_pass_and_matcher_removal(self) -> None:
        from scripts import convert_periods

        cases = (
            ("Then the following hold", "  Then the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1.", "  Let n ∈ ℕ.\n"),
            ("bare the following hold (last)", "  the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1.", ""),
            (
                "Then the following are equivalent",
                "  Then the following are equivalent:\n    (a) n = 0;\n    (b) 0 = n.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare the following are equivalent (last)",
                "  the following are equivalent:\n    (a) 0 = 0;\n    (b) 1 = 1.",
                "",
            ),
            ("Then P iff labelled list", "  Then n = 0 iff (a) n ≤ 0; (b) 0 ≤ n.", "  Let n ∈ ℕ.\n"),
            ("bare P iff labelled list (last)", "  n = 0 iff (a) n ≤ 0; (b) 0 ≤ n.", ""),
            ("Then bare labelled list", "  Then (a) n = n;\n    (b) n + 0 = n.", "  Let n ∈ ℕ.\n"),
            ("bare labelled list (last)", "  (a) 0 = 0;\n    (b) 1 = 1.", ""),
            (
                "unary minus in labelled list",
                "  Then the following hold: (a) - 1 = -1; (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "multiline label",
                "  Then the following hold: (first\n    case) 0 = 0; (b) 1 = 1.",
                "  Let n ∈ ℕ.\n",
            ),
            (
                "bare ordinary/labelled forms",
                "  Then (id) 0 = let n := 0; (id) n.",
                "  Let n ∈ ℕ.\n",
            ),
            ("bare iff form", "  Then True iff (id) True.", "  Let n ∈ ℕ.\n"),
            ("bare match form", "  Then (a) match n with | _ => True.", "  Let n ∈ ℕ.\n"),
            ("ordinary parenthesized conclusion", "  Then (range n).card = n.", "  Let n ∈ ℕ.\n"),
        )
        for label, body, preamble in cases:
            raw = self._wrap_book_theorem(body, preamble=preamble)
            expected_dot = raw.rindex(b".\nProof\n")
            with self.subTest(case=label):
                plan = convert_periods.analyze_bytes(raw, file="OneKind.lean", mode="book")
                self.assertEqual(plan.flags, (), plan.flags)
                self.assertFalse(plan.file_uncertain)
                self.assertEqual(plan.edits[-1].dot_offset, expected_dot)
                self.assertEqual(plan.regions[-1].kind, "conclusion")
                self.assertEqual(plan.edits[-1].kind, "conclusion")

                pf_regions, pf_flags = convert_periods.read_period_free_regions(
                    plan.rewritten_bytes, file="OneKind.lean", mode="book"
                )
                self.assertEqual(pf_flags, (), pf_flags)
                self.assertEqual(len(pf_regions), len(plan.regions))
                self.assertEqual(pf_regions[-1].kind, "conclusion")

        for deleted_name in (
            "_is_labelled_conclusion_body",
            "_match_labelled_list_head",
            "_match_iff_labelled_list",
            "_match_bare_labelled_list",
        ):
            with self.subTest(deleted=deleted_name):
                self.assertFalse(
                    hasattr(convert_periods, deleted_name),
                    f"{deleted_name} should be removed when conclusions share one kind",
                )

    def test_migrate_maps_both_reader_conclusion_kinds_to_one_and_stays_strict(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, period_rewriter
        from scripts.period_rewriter import ConflictError

        self.assertEqual(
            migrate_repo_periods.STATEMENT_DOT_KINDS["Arta.Preamble.conclusion"],
            "conclusion",
        )
        self.assertEqual(
            migrate_repo_periods.STATEMENT_DOT_KINDS["Arta.LabelledLists.labelledConclusion"],
            "conclusion",
        )

        # Build a ParseTrees stream where Lean reports `Arta.LabelledLists.labelledConclusion`
        # and verify it maps to `"conclusion"` and pairs strictly with Tool (b)'s period-free reader.
        raw = self._wrap_book_theorem("  Then the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1.")
        let_start = raw.index(b"Let n")
        let_dot = raw.index(b".\n  Then")
        concl_start = raw.index(b"Then the following hold:")
        concl_dot = raw.index(b".\nProof")
        fake_tree = {
            "k": "Arta.Theorems.resultHeading",
            "r": [raw.index(b"Theorem sample"), concl_dot + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [let_start, let_dot + 1],
                    "a": [{"t": ".", "r": [let_dot, let_dot + 1]}],
                },
                {
                    "k": "Arta.LabelledLists.labelledConclusion",
                    "r": [concl_start, concl_dot + 1],
                    "a": [{"t": ".", "r": [concl_dot, concl_dot + 1]}],
                },
            ],
        }
        trees_ndjson = json.dumps(fake_tree) + "\n" + json.dumps({"declared": [], "commandCount": 1}) + "\n"
        plan = migrate_repo_periods.plan_lean_from_parse_trees(
            raw, trees_ndjson, file="Sample.lean", family="lean_book"
        )
        self.assertEqual([r.kind for r in plan.regions], ["let", "conclusion"])
        self.assertEqual([e.kind for e in plan.edits], ["let", "conclusion"])
        self.assertTrue(migrate_repo_periods.verify_plan_pairing(plan))

        # Every other kind distinction remains strict in pairing verification.
        for wrong_kind in ("suppose", "convention_conclusion", "let"):
            with self.subTest(wrong_kind=wrong_kind):
                bad_regions = (
                    *plan.regions[:-1],
                    period_rewriter.SentenceRegion(
                        file=plan.regions[-1].file,
                        kind=wrong_kind,
                        open_col=plan.regions[-1].open_col,
                        start_byte=plan.regions[-1].start_byte,
                        end_byte=plan.regions[-1].end_byte,
                        code_end_byte=plan.regions[-1].code_end_byte,
                        layout_stop_byte=plan.regions[-1].layout_stop_byte,
                        dot_offset=plan.regions[-1].dot_offset,
                        line=plan.regions[-1].line,
                    ),
                )
                bad_edits = (
                    *plan.edits[:-1],
                    period_rewriter.DotEdit(
                        file=plan.edits[-1].file,
                        kind=wrong_kind,
                        start_byte=plan.edits[-1].start_byte,
                        end_byte=plan.edits[-1].end_byte,
                        dot_offset=plan.edits[-1].dot_offset,
                        line=plan.edits[-1].line,
                    ),
                )
                bad_plan = migrate_repo_periods.MigrationPlan(
                    file=plan.file,
                    family=plan.family,
                    original_bytes=plan.original_bytes,
                    rewritten_bytes=plan.rewritten_bytes,
                    regions=bad_regions,
                    edits=bad_edits,
                )
                with self.assertRaises(ConflictError) as ctx:
                    migrate_repo_periods.verify_plan_pairing(bad_plan)
                self.assertIn("paired sentence kind mismatch", str(ctx.exception))

        # Ensure Tool (b) still matches byte-for-byte.
        plan_b = convert_periods.analyze_bytes(raw, file="Sample.lean", mode="book")
        self.assertEqual(plan.rewritten_bytes, plan_b.rewritten_bytes)

    def test_decimal_in_open_expression_flags_by_nonfinal_rule_beside_real_endings(self) -> None:
        from scripts import convert_periods

        # A decimal point inside an open Lean expression, in checker/fixtures/Draft.lean (FirstBook -> Numbers).
        # The converter reads text by line and does not track Lean expressions;
        # this sample stays flagged by the non-final sentence rule (keeping `1.`, exiting 4)
        # while converting `Theorem reflexive`'s two real sentence endings.
        draft_with_sample = (
            "import ArtaReader\n\n"
            "namespace Numbers\n\n"
            "abbrev a {α : Type} (_ : α) (_ : Float) := Option α\n"
            "def Theorem {α : Type} (_ _ _ _ _ : Nat) : Option α := none\n"
            "def sample (x the following are equivalent : Nat) := (\n"
            "Theorem x\n"
            "  the following are equivalent: (a) 1.\n"
            "  2.\n"
            ")\n\n\n"
            "Theorem reflexive\n"
            "  Let n ∈ Nat.\n"
            "  Then n = n.\n"
            "Proof\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "end Numbers\n"
        )
        raw = draft_with_sample.encode("utf-8")
        plan = convert_periods.analyze_bytes(raw, file="Draft.lean", mode="auto")
        self.assertTrue(
            any(
                f.scope == "sentence" and "unrecognized non-final sentence opener" in f.reason
                for f in plan.flags
            ),
            f"the sample must be flagged by the non-final sentence rule, got {plan.flags}",
        )
        self.assertFalse(plan.file_uncertain)
        rewritten = plan.rewritten_bytes.decode("utf-8")
        # The flagged non-final `1.` must stay untouched; `2.` is the final line of a column-0
        # heading word (outside the converter's stated assumption) and real endings still convert.
        self.assertIn("  the following are equivalent: (a) 1.\n  2\n)", rewritten)
        self.assertIn("Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof", rewritten)

        with tempfile.TemporaryDirectory(prefix="arta-r734-sample-") as td:
            src = Path(td) / "Draft.lean"
            dst = Path(td) / "Out.lean"
            src.write_bytes(raw)
            rc = convert_periods.main(["--apply", str(src), str(dst)])
            self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
            out_text = dst.read_text(encoding="utf-8")
            self.assertIn("  the following are equivalent: (a) 1.\n  2\n)", out_text)
            self.assertIn("Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof", out_text)

    def test_r1_f1_nonfinal_conclusion_without_then_is_flagged(self) -> None:
        from scripts import convert_periods

        # Both `the following are equivalent:` and `the following hold:` MUST be flagged when non-final.
        bad_nonfinal_cases = (
            (
                "non-final bare the following are equivalent",
                "  the following are equivalent: (a) 1.\n  2.",
                "  the following are equivalent: (a) 1.\n  2\n",
            ),
            (
                "non-final bare the following hold (removed from c1737e1)",
                "  the following hold: (a) 1.\n  2.",
                "  the following hold: (a) 1.\n  2\n",
            ),
            (
                "non-final bare labelled list",
                "  (a) 0 = 0; (b) 1 = 1.\n  Then n = n.",
                "  (a) 0 = 0; (b) 1 = 1.\n  Then n = n\n",
            ),
            (
                "non-final bare iff list",
                "  n = 0 iff (a) n ≤ 0; (b) 0 ≤ n.\n  Then n = n.",
                "  n = 0 iff (a) n ≤ 0; (b) 0 ≤ n.\n  Then n = n\n",
            ),
        )
        for label, body, expected_fragment in bad_nonfinal_cases:
            with self.subTest(nonfinal=label):
                raw = self._wrap_book_theorem(body, preamble="")
                plan = convert_periods.analyze_bytes(raw, file="NonFinal.lean", mode="book")
                self.assertTrue(
                    any("unrecognized non-final sentence opener" in f.reason for f in plan.flags),
                    f"{label}: expected non-final flag, got {plan.flags}",
                )
                self.assertEqual(len(plan.edits), 1, f"{label}: only the final sentence period may be removed")
                self.assertIn(expected_fragment, plan.rewritten_bytes.decode("utf-8"))

    def test_r1_f5_original_routes_through_sibling_before_published_index(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        with tempfile.TemporaryDirectory(prefix="arta-r734-r1f5-") as td:
            root = Path(td)
            fake_repo = _make_fake_engine_repo(root)
            ms_root = fake_repo / "checker/manuscripts"

            # Synthetic `F` rows in `published-texts.tsv` for originals must NEVER bypass sibling routing.
            (fake_repo / "checker/published-texts.tsv").write_text(
                "# Role\tMode\tTarget\tPath\n"
                "fixture\tF\t-\tmanuscripts/orphan/original.lean\n"
                "fixture\tF\t-\tmanuscripts/zero_smul/original.lean\n"
                "fixture\tF\t-\tmanuscripts/dir_sib/original.lean\n"
                "fixture\tF\t-\tmanuscripts/sym_sib/original.lean\n",
                encoding="utf-8",
            )

            # 1. Orphan original with First.lean contents, no sibling proof.arta.lean, and synthetic `F` row.
            (ms_root / "orphan").mkdir(parents=True)
            (ms_root / "orphan/original.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
            orphan_rel = "checker/manuscripts/orphan/original.lean"
            with self.assertRaises(ConflictError):
                migrate_repo_periods.classify_family(Path(orphan_rel), repo_root=fake_repo)
            with self.assertRaises(ConflictError):
                migrate_repo_periods.resolve_explicit_input(orphan_rel, fake_repo)
            with self.assertRaises(ConflictError):
                migrate_repo_periods.resolve_manuscript_target(fake_repo, orphan_rel)
            out_dir = root / "OUT_ORPHAN"
            with self.assertRaises(ConflictError):
                migrate_repo_periods.migrate_inputs(
                    [orphan_rel], out_dir, apply=False, repo_root=fake_repo
                )
            self.assertFalse(out_dir.exists())

            # 2. Valid original with regular sibling proof.arta.lean AND synthetic `F` row:
            # must classify as indexed_manuscript via sibling, NOT lean_book via published-texts.tsv.
            (ms_root / "zero_smul").mkdir(parents=True)
            (ms_root / "zero_smul/proof.arta.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            (ms_root / "zero_smul/original.lean").write_bytes(FROZEN_ZERO_SMUL_ARTA_V041)
            valid_rel = "checker/manuscripts/zero_smul/original.lean"
            self.assertEqual(
                migrate_repo_periods.classify_family(Path(valid_rel), repo_root=fake_repo),
                "indexed_manuscript",
            )
            self.assertEqual(
                migrate_repo_periods.resolve_manuscript_target(fake_repo, valid_rel),
                ("Corpus.Axler.zero_smul", "Corpus.Axler.Ch1B"),
            )

            # 3. Directory sibling and symlink sibling with synthetic `F` rows must both be refused.
            (ms_root / "dir_sib").mkdir(parents=True)
            (ms_root / "dir_sib/proof.arta.lean").mkdir()
            (ms_root / "dir_sib/original.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
            with self.assertRaises(ConflictError):
                migrate_repo_periods.classify_family(
                    Path("checker/manuscripts/dir_sib/original.lean"), repo_root=fake_repo
                )

            (ms_root / "sym_sib").mkdir(parents=True)
            (ms_root / "sym_sib/proof.arta.lean").symlink_to(ms_root / "zero_smul/proof.arta.lean")
            (ms_root / "sym_sib/original.lean").write_bytes(FROZEN_FIRST_LEAN_V041)
            with self.assertRaises(ConflictError):
                migrate_repo_periods.classify_family(
                    Path("checker/manuscripts/sym_sib/original.lean"), repo_root=fake_repo
                )


class TestConverterContract(unittest.TestCase):
    """The converter's contract: no Lean expression tracking, one stated assumption, bare Under rule, strict migration exceptions."""

    EXPECTED_ASSUMPTION = (
        "The command assumes that the book does not use a heading word "
        "(`Theorem`, `Lemma`, `Proposition`, `Corollary`, `Example`, `Exercise`, `Conjecture`, `Definition`) "
        "as a Lean identifier at the start of a line. "
        "In such a book it can remove a period that is not a sentence's."
    )

    R2_F3_ANGLE_TITLE_BOOK = (
        "import ArtaReader\n\n"
        "namespace FirstBook\n\n"
        "arta_book\n\n"
        "Theorem first (The symbol ⟨)\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := rfl\n\n"
        "Theorem reflexive\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := rfl\n\n"
        "end FirstBook\n"
    ).encode("utf-8")

    DECIMAL_IN_OPEN_EXPRESSION_SAMPLE = (
        "import ArtaReader\n\n"
        "namespace Numbers\n\n"
        "abbrev a {α : Type} (_ : α) (_ : Float) := Option α\n"
        "def Theorem {α : Type} (_ _ _ _ _ : Nat) : Option α := none\n"
        "def sample (x the following are equivalent : Nat) := (\n"
        "Theorem x\n"
        "  the following are equivalent: (a) 1.\n"
        "  2.\n"
        ")\n\n\n"
        "Theorem reflexive\n"
        "  Let n ∈ Nat.\n"
        "  Then n = n.\n"
        "Proof\n"
        "  Then n = n, as desired\n"
        "    := rfl\n\n"
        "end Numbers\n"
    ).encode("utf-8")

    @staticmethod
    def _build_r2_f3_trees_ndjson(raw: bytes, *, second_conclusion_kind: str) -> str:
        t1_start = raw.index(b"Theorem first (The symbol")
        let1_start = raw.index(b"Let n", t1_start)
        let1_dot = raw.index(b".\n  Then", let1_start)
        concl1_start = raw.index(b"Then n = n.", let1_dot)
        concl1_dot = raw.index(b".\nProof", concl1_start)

        t2_start = raw.index(b"Theorem reflexive")
        let2_start = raw.index(b"Let n", t2_start)
        let2_dot = raw.index(b".\n  Then", let2_start)
        concl2_start = raw.index(b"Then n = n.", let2_dot)
        concl2_dot = raw.index(b".\nProof", concl2_start)

        tree1 = {
            "k": "Arta.Theorems.resultHeading",
            "r": [t1_start, concl1_dot + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [let1_start, let1_dot + 1],
                    "a": [{"t": ".", "r": [let1_dot, let1_dot + 1]}],
                },
                {
                    "k": "Arta.Preamble.conclusion",
                    "r": [concl1_start, concl1_dot + 1],
                    "a": [{"t": ".", "r": [concl1_dot, concl1_dot + 1]}],
                },
            ],
        }
        tree2 = {
            "k": "Arta.Theorems.resultHeading",
            "r": [t2_start, concl2_dot + 1],
            "a": [
                {
                    "k": "Arta.Preamble.letSentence",
                    "r": [let2_start, let2_dot + 1],
                    "a": [{"t": ".", "r": [let2_dot, let2_dot + 1]}],
                },
                {
                    "k": second_conclusion_kind,
                    "r": [concl2_start, concl2_dot + 1],
                    "a": [{"t": ".", "r": [concl2_dot, concl2_dot + 1]}],
                },
            ],
        }
        return (
            json.dumps(tree1)
            + "\n"
            + json.dumps(tree2)
            + "\n"
            + json.dumps({"declared": [], "commandCount": 2})
            + "\n"
        )

    def test_r2_f3_title_with_angle_bracket_removes_all_four_periods_without_expression_tracking(self) -> None:
        from scripts import convert_periods, period_rewriter

        for removed_name in (
            "_line_open_depths",
            "_preceding_line_leaves_expression_open",
            "_MATCHING_CLOSE_BRACKET",
        ):
            with self.subTest(removed=removed_name):
                self.assertFalse(
                    hasattr(convert_periods, removed_name),
                    f"{removed_name} must be removed: the converter does not track Lean expressions",
                )

        raw = self.R2_F3_ANGLE_TITLE_BOOK
        d1 = raw.index(b"Let n \xe2\x88\x88 Nat.") + len(b"Let n \xe2\x88\x88 Nat")
        d2 = raw.index(b"Then n = n.", d1) + len(b"Then n = n")
        d3 = raw.index(b"Let n \xe2\x88\x88 Nat.", d2) + len(b"Let n \xe2\x88\x88 Nat")
        d4 = raw.index(b"Then n = n.", d3) + len(b"Then n = n")

        for mode in ("auto", "book"):
            with self.subTest(mode=mode):
                plan = convert_periods.analyze_bytes(raw, file="First.lean", mode=mode)
                self.assertEqual(plan.flags, (), plan.flags)
                self.assertFalse(plan.file_uncertain)
                self.assertEqual([e.dot_offset for e in plan.edits], [d1, d2, d3, d4])
                self.assertEqual([e.kind for e in plan.edits], ["let", "conclusion", "let", "conclusion"])
                pf_regions, pf_flags = convert_periods.read_period_free_regions(
                    plan.rewritten_bytes, file="First.lean", mode=mode
                )
                self.assertEqual(pf_flags, (), pf_flags)
                period_rewriter.verify_sentence_pairing(
                    raw, plan.rewritten_bytes, plan.regions, pf_regions, plan.edits
                )

        with tempfile.TemporaryDirectory(prefix="arta-r738-r2f3-title-") as td:
            src = Path(td) / "First.lean"
            dst = Path(td) / "Out.lean"
            src.write_bytes(raw)
            out_buf = io.StringIO()
            err_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                rc = convert_periods.main(["--apply", str(src), str(dst)])
            self.assertEqual(rc, convert_periods.EXIT_OK, err_buf.getvalue())
            out_text = dst.read_text(encoding="utf-8")
            self.assertIn("Theorem first (The symbol ⟨)\n  Let n ∈ Nat\n  Then n = n\nProof", out_text)
            self.assertIn("Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof", out_text)

        # The decimal point in an open expression stays flagged by the non-final sentence rule,
        # NOT by a bracket count.
        sample_plan = convert_periods.analyze_bytes(self.DECIMAL_IN_OPEN_EXPRESSION_SAMPLE, file="Draft.lean", mode="auto")
        self.assertTrue(
            any(
                f.scope == "sentence" and "unrecognized non-final sentence opener" in f.reason
                for f in sample_plan.flags
            ),
            f"expected non-final sentence flag, got {sample_plan.flags}",
        )
        self.assertFalse(
            any("open expression" in f.reason for f in sample_plan.flags),
            f"expression tracking must not flag sample: {sample_plan.flags}",
        )
        sample_rewritten = sample_plan.rewritten_bytes.decode("utf-8")
        self.assertIn("  the following are equivalent: (a) 1.\n", sample_rewritten)
        self.assertIn("Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof", sample_rewritten)

    def test_assumption_wording_in_help_report_and_r2_f1_samples_outside_assumption(self) -> None:
        from scripts import convert_periods

        listed_words = tuple(re.findall(r"`([^`]+)`", self.EXPECTED_ASSUMPTION))
        self.assertEqual(
            listed_words,
            tuple(convert_periods.HEADING_WORDS),
            "assumption heading-word list must match convert_periods.HEADING_WORDS exactly",
        )
        self.assertEqual(getattr(convert_periods, "ASSUMPTION_TEXT", None), self.EXPECTED_ASSUMPTION)

        help_buf = io.StringIO()
        with contextlib.redirect_stdout(help_buf):
            rc_help = convert_periods.main(["--help"])
        self.assertEqual(rc_help, convert_periods.EXIT_OK)
        self.assertIn(self.EXPECTED_ASSUMPTION, help_buf.getvalue())

        # Normal book preview and --apply reports both print the assumption word for word.
        with tempfile.TemporaryDirectory(prefix="arta-r738-assumption-") as td:
            src_ok = Path(td) / "First.lean"
            dst_ok = Path(td) / "FirstOut.lean"
            src_ok.write_bytes(FROZEN_FIRST_LEAN_V041)

            prev_buf = io.StringIO()
            with contextlib.redirect_stdout(prev_buf):
                rc_prev = convert_periods.main([str(src_ok), str(dst_ok)])
            self.assertEqual(rc_prev, convert_periods.EXIT_OK)
            self.assertIn(self.EXPECTED_ASSUMPTION, prev_buf.getvalue())

            apply_buf = io.StringIO()
            with contextlib.redirect_stdout(apply_buf):
                rc_apply = convert_periods.main(["--apply", str(src_ok), str(dst_ok)])
            self.assertEqual(rc_apply, convert_periods.EXIT_OK)
            self.assertIn(self.EXPECTED_ASSUMPTION, apply_buf.getvalue())

        # These two samples are outside the stated assumption: each uses a word in
        # HEADING_WORDS (`Lemma`, `Example`) as a Lean identifier at column 0.
        r2_f1_outside_assumption_samples = (
            (
                "pipe-left with column-0 Lemma (outside assumption)",
                "Lemma",
                (
                    "import ArtaReader\n"
                    "import ArtaReader.Almanac.LeanLibrary.List\n\n"
                    "namespace Numbers\n\n"
                    "arta_book\n\n"
                    "def Lemma (_ : Nat) {α : Type} (v : α) := v\n"
                    "def sample (x : Nat) := id <|\n"
                    "Lemma x\n"
                    "  1.\n\n"
                    "Theorem reflexive\n"
                    "  Let n ∈ Nat.\n"
                    "  Then n = n.\n"
                    "Proof\n"
                    "  Then n = n, as desired\n"
                    "    := rfl\n\n"
                    "end Numbers\n"
                ).encode("utf-8"),
            ),
            (
                "quotient brackets with column-0 Example (outside assumption)",
                "Example",
                (
                    "import ArtaReader\n"
                    "import ArtaReader.Almanac.LeanLibrary.List\n\n"
                    "namespace Numbers\n\n"
                    "arta_book\n\n"
                    "def Example (_ : Nat) {α : Type} (v : α) := v\n"
                    "def sample (x : Nat) := ⟦\n"
                    "Example x\n"
                    "  1.\n"
                    "⟧\n\n"
                    "Theorem reflexive\n"
                    "  Let n ∈ Nat.\n"
                    "  Then n = n.\n"
                    "Proof\n"
                    "  Then n = n, as desired\n"
                    "    := rfl\n\n"
                    "end Numbers\n"
                ).encode("utf-8"),
            ),
        )
        for label, col0_ident, sample_raw in r2_f1_outside_assumption_samples:
            with self.subTest(sample=label):
                self.assertIn(col0_ident, convert_periods.HEADING_WORDS)
                self.assertIn(f"\n{col0_ident} x\n".encode("utf-8"), sample_raw)
                with tempfile.TemporaryDirectory(prefix="arta-r738-r2f1-") as td:
                    src = Path(td) / "Numbers.lean"
                    dst = Path(td) / "Out.lean"
                    src.write_bytes(sample_raw)

                    preview_out = io.StringIO()
                    with contextlib.redirect_stdout(preview_out):
                        rc_p = convert_periods.main([str(src), str(dst)])
                    self.assertEqual(rc_p, convert_periods.EXIT_OK)
                    self.assertIn(self.EXPECTED_ASSUMPTION, preview_out.getvalue())

                    apply_out = io.StringIO()
                    with contextlib.redirect_stdout(apply_out):
                        rc_a = convert_periods.main(["--apply", str(src), str(dst)])
                    self.assertEqual(rc_a, convert_periods.EXIT_OK)
                    self.assertIn(self.EXPECTED_ASSUMPTION, apply_out.getvalue())
                    self.assertIn("removals=3", apply_out.getvalue())

    def test_r2_f2_nonfinal_bare_under_flagged_and_final_under_kept_as_convention_conclusion(self) -> None:
        from scripts import convert_periods

        book_raw = (
            "import ArtaReader\n\n"
            "namespace Example\n\n"
            "arta_book\n\n"
            "Theorem test\n"
            "  Under total real division, True.\n"
            "  Then True.\n"
            "Proof\n"
            "  Then True, as desired\n"
            "    := trivial\n\n"
            "end Example\n"
        ).encode("utf-8")
        ms_raw = (
            "Theorem test\n"
            "  Under total real division, True.\n"
            "  Then True.\n"
            "Proof\n"
            "  Then True, as desired\n"
            "    := trivial\n"
        ).encode("utf-8")

        for label, raw, mode in (
            ("book/auto", book_raw, "auto"),
            ("book/book", book_raw, "book"),
            ("manuscript/auto", ms_raw, "auto"),
            ("manuscript/manuscript", ms_raw, "manuscript"),
        ):
            expected_then_dot = raw.index(b"Then True.") + len(b"Then True")
            with self.subTest(case=label):
                plan = convert_periods.analyze_bytes(raw, file="Under.lean", mode=mode)
                self.assertTrue(
                    any(
                        f.scope == "sentence" and "unrecognized non-final sentence opener" in f.reason
                        for f in plan.flags
                    ),
                    f"{label}: bare non-final Under must be flagged, got {plan.flags}",
                )
                self.assertEqual([e.dot_offset for e in plan.edits], [expected_then_dot])
                self.assertEqual(plan.edits[0].kind, "conclusion")
                rewritten = plan.rewritten_bytes.decode("utf-8")
                self.assertIn("  Under total real division, True.\n  Then True\n", rewritten)

                with tempfile.TemporaryDirectory(prefix="arta-r738-r2f2-") as td:
                    src = Path(td) / "Under.lean"
                    dst = Path(td) / "Out.lean"
                    src.write_bytes(raw)
                    out_buf = io.StringIO()
                    err_buf = io.StringIO()
                    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                        rc = convert_periods.main(["--mode", mode, "--apply", str(src), str(dst)])
                    self.assertEqual(rc, convert_periods.EXIT_UNCERTAIN)
                    self.assertIn(
                        "  Under total real division, True.\n  Then True\n",
                        dst.read_text(encoding="utf-8"),
                    )

        # Final bare `Under` keeps its distinct `convention_conclusion` kind and removes its dot.
        final_under_book = (
            "import ArtaReader\n\n"
            "namespace Example\n\n"
            "arta_book\n\n"
            "Theorem test\n"
            "  Under total real division, True.\n"
            "Proof\n"
            "  Then True, as desired\n"
            "    := trivial\n\n"
            "end Example\n"
        ).encode("utf-8")
        final_plan = convert_periods.analyze_bytes(final_under_book, file="FinalUnder.lean", mode="book")
        self.assertEqual(final_plan.flags, (), final_plan.flags)
        self.assertEqual(len(final_plan.edits), 1)
        self.assertEqual(final_plan.edits[0].kind, "convention_conclusion")
        self.assertEqual(final_plan.regions[0].kind, "convention_conclusion")
        pf_regs, pf_flags = convert_periods.read_period_free_regions(
            final_plan.rewritten_bytes, file="FinalUnder.lean", mode="book"
        )
        self.assertEqual(pf_flags, (), pf_flags)
        self.assertEqual([r.kind for r in pf_regs], ["convention_conclusion"])

        # `Then, under ...` opens with `Then`, so it remains `convention_conclusion`.
        then_under_book = (
            "import ArtaReader\n\n"
            "namespace Example\n\n"
            "arta_book\n\n"
            "Theorem test\n"
            "  Let x ∈ ℝ.\n"
            "  Then, under total real division, True.\n"
            "Proof\n"
            "  Then True, as desired\n"
            "    := trivial\n\n"
            "end Example\n"
        ).encode("utf-8")
        then_plan = convert_periods.analyze_bytes(then_under_book, file="ThenUnder.lean", mode="book")
        self.assertEqual(then_plan.flags, (), then_plan.flags)
        self.assertEqual([r.kind for r in then_plan.regions], ["let", "convention_conclusion"])

    def test_r2_f3_migration_refuses_mutated_trees_on_angle_bracket_title(self) -> None:
        from scripts import migrate_repo_periods
        from scripts.period_rewriter import ConflictError

        raw = self.R2_F3_ANGLE_TITLE_BOOK
        orig_parse = migrate_repo_periods.run_parse_trees

        for label, bad_kind in (
            ("second conclusion mutated to supposeSentence", "Arta.Preamble.supposeSentence"),
            ("second conclusion mutated to unknown kind (leaves residual dot)", "Arta.Preamble.unknownConclusion"),
        ):
            with self.subTest(mutation=label):
                stream = self._build_r2_f3_trees_ndjson(raw, second_conclusion_kind=bad_kind)
                with tempfile.TemporaryDirectory(prefix="arta-r738-r2f3-mig-") as td:
                    root = Path(td)
                    fake_repo = _make_fake_engine_repo(root)
                    (fake_repo / "checker/starters/First.lean").write_bytes(raw)
                    out_dir = root / "OUT"
                    setattr(migrate_repo_periods, "run_parse_trees", lambda *_a, **_kw: stream)
                    try:
                        with self.assertRaises(ConflictError):
                            migrate_repo_periods.migrate_inputs(
                                ["checker/starters/First.lean"],
                                out_dir,
                                apply=True,
                                repo_root=fake_repo,
                            )
                    finally:
                        setattr(migrate_repo_periods, "run_parse_trees", orig_parse)
                    self.assertFalse(out_dir.exists(), f"{label}: refused migration must not create OUT")

        # Unmutated 4-edit tree succeeds with pairing_verified=1, pairing_unmeasured=0.
        good_stream = self._build_r2_f3_trees_ndjson(raw, second_conclusion_kind="Arta.Preamble.conclusion")
        with tempfile.TemporaryDirectory(prefix="arta-r738-r2f3-ok-") as td:
            root = Path(td)
            fake_repo = _make_fake_engine_repo(root)
            (fake_repo / "checker/starters/First.lean").write_bytes(raw)
            out_dir = root / "OUT"
            setattr(migrate_repo_periods, "run_parse_trees", lambda *_a, **_kw: good_stream)
            try:
                plans, reports, apply_stats = migrate_repo_periods.migrate_inputs(
                    ["checker/starters/First.lean"],
                    out_dir,
                    apply=True,
                    repo_root=fake_repo,
                )
            finally:
                setattr(migrate_repo_periods, "run_parse_trees", orig_parse)
            self.assertIsNotNone(apply_stats)
            self.assertEqual(len(plans), 1)
            self.assertEqual(len(plans[0].edits), 4)
            self.assertEqual(reports[0].pairing_verified, 1)
            self.assertEqual(reports[0].pairing_unmeasured, 0)

    def test_migration_refuses_any_flag_outside_listed_exceptions(self) -> None:
        from scripts import convert_periods, migrate_repo_periods, period_rewriter
        from scripts.period_rewriter import ConflictError

        # 1. A non-exception file (`checker/starters/First.lean`) with a wrapped heading flag
        #    MUST be refused by migrate_inputs and NEVER skip comparison to write OUT.
        wrapped_first = (
            "import ArtaReader\n\n"
            "namespace FirstBook\n\n"
            "arta_book\n\n"
            "open Nat in\n"
            "Theorem reflexive\n"
            "  Let n ∈ Nat.\n"
            "  Then n = n.\n"
            "Proof\n"
            "  Then n = n, as desired\n"
            "    := rfl\n\n"
            "end FirstBook\n"
        ).encode("utf-8")
        let_start = wrapped_first.index(b"Let n")
        let_dot = wrapped_first.index(b".\n  Then")
        concl_start = wrapped_first.index(b"Then n = n.")
        concl_dot = wrapped_first.index(b".\nProof")
        wrapped_stream = (
            json.dumps(
                {
                    "k": "Arta.Theorems.resultHeading",
                    "r": [wrapped_first.index(b"Theorem reflexive"), concl_dot + 1],
                    "a": [
                        {
                            "k": "Arta.Preamble.letSentence",
                            "r": [let_start, let_dot + 1],
                            "a": [{"t": ".", "r": [let_dot, let_dot + 1]}],
                        },
                        {
                            "k": "Arta.Preamble.conclusion",
                            "r": [concl_start, concl_dot + 1],
                            "a": [{"t": ".", "r": [concl_dot, concl_dot + 1]}],
                        },
                    ],
                }
            )
            + "\n"
            + json.dumps({"declared": [], "commandCount": 1})
            + "\n"
        )
        orig_parse = migrate_repo_periods.run_parse_trees
        with tempfile.TemporaryDirectory(prefix="arta-r738-unexempt-wrap-") as td:
            root = Path(td)
            fake_repo = _make_fake_engine_repo(root)
            (fake_repo / "checker/starters/First.lean").write_bytes(wrapped_first)
            out_dir = root / "OUT"
            setattr(migrate_repo_periods, "run_parse_trees", lambda *_a, **_kw: wrapped_stream)
            try:
                with self.assertRaises(ConflictError):
                    migrate_repo_periods.migrate_inputs(
                        ["checker/starters/First.lean"],
                        out_dir,
                        apply=True,
                        repo_root=fake_repo,
                    )
            finally:
                setattr(migrate_repo_periods, "run_parse_trees", orig_parse)
            self.assertFalse(out_dir.exists(), "unexempted block flag must refuse before creating OUT")

        # 2. Listed exception file: exact listed flag is allowed (`pairing_unmeasured`),
        #    while an unlisted line or reason on the same file (or any flag on an unlisted file) is refused.
        plan_first = convert_periods.analyze_bytes(
            FROZEN_FIRST_LEAN_V041, file="checker/starters/First.lean", mode="book"
        )
        mig_first = migrate_repo_periods.MigrationPlan(
            file="checker/starters/First.lean",
            family="lean_book",
            original_bytes=FROZEN_FIRST_LEAN_V041,
            rewritten_bytes=plan_first.rewritten_bytes,
            regions=plan_first.regions,
            edits=plan_first.edits,
        )
        with self.assertRaises(ConflictError):
            migrate_repo_periods.verify_plan_pairing(
                mig_first,
                post_regions_parser=lambda _b, f, _m: (
                    (),
                    (convert_periods.Flag(file=f, line=7, reason="heading wrapped by preceding 'in' modifier", scope="block"),),
                ),
            )

        mig_ch4 = migrate_repo_periods.MigrationPlan(
            file="checker/Corpus/Axler/Ch4.lean",
            family="lean_book",
            original_bytes=FROZEN_FIRST_LEAN_V041,
            rewritten_bytes=plan_first.rewritten_bytes,
            regions=plan_first.regions,
            edits=plan_first.edits,
        )
        listed_ch4_flag = convert_periods.Flag(
            file="checker/Corpus/Axler/Ch4.lean",
            line=49,
            reason="heading wrapped by preceding 'in' modifier",
            scope="block",
        )
        self.assertFalse(
            migrate_repo_periods.verify_plan_pairing(
                mig_ch4,
                post_regions_parser=lambda _b, _f, _m: ((), (listed_ch4_flag,)),
            )
        )
        for label, bad_flag in (
            (
                "unlisted line in exception file",
                convert_periods.Flag(
                    file="checker/Corpus/Axler/Ch4.lean",
                    line=500,
                    reason="heading wrapped by preceding 'in' modifier",
                    scope="block",
                ),
            ),
            (
                "unlisted reason at listed line in exception file",
                convert_periods.Flag(
                    file="checker/Corpus/Axler/Ch4.lean",
                    line=49,
                    reason="unrecognized non-final sentence opener in heading",
                    scope="sentence",
                ),
            ),
        ):
            def _parser_with_extra(
                _b: bytes,
                _f: str,
                _m: str,
                extra: convert_periods.Flag = bad_flag,
            ) -> tuple[tuple[period_rewriter.SentenceRegion, ...], tuple[convert_periods.Flag, ...]]:
                return (), (listed_ch4_flag, extra)

            with self.subTest(exception_guard=label):
                with self.assertRaises(ConflictError):
                    migrate_repo_periods.verify_plan_pairing(
                        mig_ch4,
                        post_regions_parser=_parser_with_extra,
                    )


class TestConvertPeriodsNotShipped(unittest.TestCase):
    """v0.4.2 ships without `arta-lean convert-periods`, on both routes: the tool can alter a number unflagged."""

    def _assert_route_rejects_convert_periods(self, program: Path, cwd: Path) -> None:
        for help_args in (["--help"], ["dev", "--help"]):
            with self.subTest(program=str(program), args=help_args):
                proc = subprocess.run(
                    [str(program), *help_args],
                    cwd=cwd,
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                self.assertNotIn("convert-periods", proc.stdout)
                self.assertNotIn("convert-periods", proc.stderr)

        with tempfile.TemporaryDirectory(prefix="arta-r745-") as td:
            work = Path(td)
            src = work / "First.lean"
            src.write_bytes(FROZEN_FIRST_LEAN_V041)

            cases: tuple[tuple[list[str], str, Path | None], ...] = (
                (["convert-periods"], "unknown arta-lean command convert-periods", None),
                (["convert-periods", "--help"], "unknown arta-lean command convert-periods", None),
                (["convert-periods", str(src), str(work / "Out_preview.lean")], "unknown arta-lean command convert-periods", work / "Out_preview.lean"),
                (["convert-periods", "--apply", str(src), str(work / "Out_apply.lean")], "unknown flag --apply", work / "Out_apply.lean"),
                (["convert-periods", "--mode", "book", str(src), str(work / "Out_mode.lean")], "unknown flag --mode", work / "Out_mode.lean"),
                (["dev", "convert-periods"], "unknown arta-lean dev command convert-periods", None),
            )
            for argv, expected_err, dst in cases:
                with self.subTest(program=str(program), args=argv):
                    proc = subprocess.run(
                        [str(program), *argv],
                        cwd=cwd,
                        capture_output=True,
                        text=True,
                        timeout=60,
                        check=False,
                    )
                    self.assertEqual(proc.returncode, 2, proc.stderr + proc.stdout)
                    self.assertEqual(proc.stdout, "", f"unexpected stdout for {argv}: {proc.stdout!r}")
                    self.assertIn(expected_err, proc.stderr)
                    self.assertNotIn("convert-periods [--mode", proc.stderr)
                    if dst is not None:
                        self.assertFalse(dst.exists(), f"rejected command {argv} must not create {dst}")

    def test_compiled_route_refuses_convert_periods_and_help_omits_it(self) -> None:
        exe = CHECKER_ROOT / ".lake/build/bin/arta-lean"
        self.assertTrue(exe.is_file(), f"compiled binary missing at {exe}; build arta-lean first")
        self._assert_route_rejects_convert_periods(exe, CHECKER_ROOT)

    def test_launcher_route_refuses_convert_periods_and_help_omits_it(self) -> None:
        launcher = CHECKER_ROOT / "arta-lean"
        self.assertTrue(launcher.is_file(), f"launcher missing at {launcher}")
        self._assert_route_rejects_convert_periods(launcher, CHECKER_ROOT)

        with tempfile.TemporaryDirectory(prefix="arta-r745-link-") as td:
            work = Path(td)
            symlink_launcher = work / "arta-lean"
            symlink_launcher.symlink_to(launcher)
            self._assert_route_rejects_convert_periods(symlink_launcher, work)

    def test_convert_periods_header_and_readme_omit_shipped_command(self) -> None:
        from scripts import convert_periods

        doc = convert_periods.__doc__ or ""
        self.assertNotIn("shipped", doc.lower())
        self.assertIn("repository's own tool", doc)
        self.assertIn("migrate_repo_periods.py", doc)
        self.assertIn("v0.4.1", doc)
        self.assertIn("Three books are known", doc)
        self.assertIn("removes a decimal point without a flag", doc)

        readme = (CHECKER_ROOT / "README.md").read_text(encoding="utf-8")
        self.assertNotIn("convert-periods", readme)
        self.assertNotIn("### Converting a v0.4.0 or v0.4.1 book", readme)
        self.assertIn("v0.4.3", readme)


if __name__ == "__main__":
    unittest.main()
