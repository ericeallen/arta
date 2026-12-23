"""Regression controls for Arta v0.4.2 quotation lookup, data checks, and external book projects."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any
import unittest

CHECKER = Path(__file__).resolve().parents[1]
TOOL = CHECKER / "arta-lean"
BOOK = {"frontend": "passed", "validation": "passed", "scope": "passed"}


def run_check(path: Path, *flags: str, cwd: Path = CHECKER) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(TOOL), "check", str(path), *flags],
        cwd=cwd,
        text=True,
        capture_output=True,
        timeout=300,
    )


class QuotedFactLookupTests(unittest.TestCase):
    """Part A (gap 3): ‹φ› resolves by knownFact? (reducible, newest first), then assumption."""

    def test_newer_same_head_does_not_timeout(self) -> None:
        source = """import ArtaReader

namespace QuotedFactTimeout

private def spin : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => spin n (k + 1) + spin n (k + 2)

private def Tag (a : Nat) : Prop := spin 18 a = 0

arta_book

Lemma pick_older
  Suppose Tag 0
  Suppose Tag 1
  Then Tag 0
Proof
  Then Tag 0
    := ‹Tag 0›

end QuotedFactTimeout
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "QuotedFactTimeout.lean"
            path.write_text(source)
            result = run_check(path, "--json")
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "accepted")
            self.assertEqual(record["stages"], BOOK)

    def test_unmatched_quoted_fact_refused_with_assumption_message(self) -> None:
        source = """import ArtaReader

namespace QuotedFactMissing

arta_book

Lemma missing
  Let n ∈ Nat
  Suppose n = n
  Then n = n + 1
Proof
  Then n = n + 1
    := ‹n = n + 1›

end QuotedFactMissing
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "QuotedFactMissing.lean"
            path.write_text(source)
            result = run_check(path, "--json")
            self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "defective")
            self.assertEqual(record["stages"]["frontend"], "failed")
            self.assertTrue(
                any("Tactic `assumption` failed" in r["message"] for r in record["reasons"]),
                record["reasons"],
            )

    def test_unfolded_quoted_fact_accepted_and_counted_as_fallback(self) -> None:
        book_source = """import ArtaReader

namespace QuotedFactFallback

private def Alias (n : Nat) : Prop := n = n

arta_book

Lemma via_unfolding
  Let n ∈ Nat
  Suppose Alias n
  Then n = n
Proof
  Then n = n, as desired
    := ‹n = n›

end QuotedFactFallback
"""
        trace_source = """import ArtaReader

private def Alias (n : Nat) : Prop := n = n

set_option trace.arta.quotedFact.fallback true in
example (n : Nat) (h : Alias n) : n = n := ‹n = n›

set_option trace.arta.quotedFact.fallback true in
example (n : Nat) (h : n = n) : n = n := ‹n = n›
"""
        with tempfile.TemporaryDirectory() as tmp:
            book_path = Path(tmp) / "QuotedFactFallback.lean"
            book_path.write_text(book_source)
            result = run_check(book_path, "--json")
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "accepted")
            self.assertEqual(record["stages"], BOOK)

            trace_path = Path(tmp) / "TraceFallback.lean"
            trace_path.write_text(trace_source)
            traced = subprocess.run(
                ["lake", "env", "lean", str(trace_path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(traced.returncode, 0, traced.stderr + traced.stdout)
            combined = traced.stdout + traced.stderr
            self.assertEqual(combined.count("[arta.quotedFact.fallback]"), 1, combined)

    def test_known_fact_and_quoted_fact_are_newest_first(self) -> None:
        source = """import ArtaReader

open Lean Meta Elab Term

#eval show TermElabM Unit from do
  let p := Lean.mkConst ``True
  withLocalDeclD `h_old p fun _old =>
    withLocalDeclD `h_new p fun new => do
      let some found ← Arta.knownFact? p | throwError "knownFact? returned none"
      unless found.fvarId == new.fvarId! do
        throwError s!"knownFact? picked {found.userName}, expected h_new"
      let stx ← `(‹True›)
      let e ← elabTerm stx (some p)
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      unless e == new do
        throwError s!"‹True› elaborated to {← ppExpr e}, expected h_new"
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "NewestFirst.lean"
            path.write_text(source)
            proc = subprocess.run(
                ["lake", "env", "lean", str(path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_structural_tier_beats_newer_reducible_abbreviation(self) -> None:
        """Tier 1 (structural selector, no unfolding) beats Tier 2 (reducible) and Tier 3 (assumption)."""
        source = """import ArtaReader
import ArtaCore.Host

open Lean Meta Elab Term

abbrev TrueAlias : Prop := True
private def OpaqueTrue : Prop := True

#eval show TermElabM Unit from do
  let p := Lean.mkConst ``True
  -- Earlier literal True vs newer reducible abbreviation: Tier 1 picks earlier.
  withLocalDeclD `earlier p fun earlier =>
    withLocalDeclD `newer (Lean.mkConst ``TrueAlias) fun _newer => do
      let some host ← ArtaCore.quotedFact? (← getLCtx) p | throwError "no indexed quote"
      let some known ← Arta.knownFact? p | throwError "no knownFact?"
      let e ← elabTerm (← `(‹True›)) (some p)
      synthesizeSyntheticMVarsNoPostponing
      let answer ← instantiateMVars e
      unless host.fvarId == earlier.fvarId! do
        throwError s!"host picked {host.userName}, expected earlier"
      unless known.fvarId == earlier.fvarId! do
        throwError s!"knownFact? picked {known.userName}, expected earlier"
      unless answer == earlier do
        throwError s!"‹True› picked {← ppExpr answer}, expected earlier"
  -- Two reducible abbreviations with no literal True: Tier 2 picks newer (newest-first).
  withLocalDeclD `alias_old (Lean.mkConst ``TrueAlias) fun _old =>
    withLocalDeclD `alias_new (Lean.mkConst ``TrueAlias) fun newer => do
      let some known ← Arta.knownFact? p | throwError "no reducible knownFact?"
      let e ← elabTerm (← `(‹True›)) (some p)
      synthesizeSyntheticMVarsNoPostponing
      let answer ← instantiateMVars e
      unless known.fvarId == newer.fvarId! do
        throwError s!"knownFact? picked {known.userName}, expected alias_new"
      unless answer == newer do
        throwError s!"‹True› picked {← ppExpr answer}, expected alias_new"

set_option trace.arta.quotedFact.tier true in
example (earlier : True) (newer : TrueAlias) : True := ‹True›

set_option trace.arta.quotedFact.tier true in
example (h : TrueAlias) : True := ‹True›

set_option trace.arta.quotedFact.tier true in
example (h : OpaqueTrue) : True := ‹True›
"""
        book_source = """import ArtaReader

namespace QuotedFactTiersBook

abbrev TrueAlias : Prop := True

arta_book

Lemma structural_wins
  Suppose True
  Suppose TrueAlias
  Then True
Proof
  Then True
    := ‹True›

end QuotedFactTiersBook
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "StructuralBeatsAlias.lean"
            path.write_text(source)
            proc = subprocess.run(
                ["lake", "env", "lean", str(path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            combined = proc.stdout + proc.stderr
            self.assertIn("tier=structural", combined, combined)
            self.assertIn("tier=reducible", combined, combined)
            self.assertIn("tier=assumption", combined, combined)
            # Verify each traced byte span slices the exact `‹…›` quotation in source.
            raw_bytes = path.read_bytes()
            import re
            spans = re.findall(r"tier=(\w+) .*?span=(\d+)\.\.(\d+)", combined)
            self.assertEqual([t for t, _, _ in spans], ["structural", "reducible", "assumption"], spans)
            for _tier, start_s, stop_s in spans:
                sliced = raw_bytes[int(start_s):int(stop_s)].decode("utf-8")
                self.assertEqual(sliced, "‹True›", f"span {start_s}..{stop_s} sliced {sliced!r}")

            book_path = Path(tmp) / "QuotedFactTiersBook.lean"
            book_path.write_text(book_source)
            result = run_check(book_path, "--json")
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "accepted", record)
            self.assertEqual(record["stages"], BOOK, record)

    def test_is_known_decl_respected_across_tiers(self) -> None:
        """Non-known implementation details are skipped; definitionEquations are retained."""
        source = """import ArtaReader

open Lean Meta Elab Term

#eval show TermElabM Unit from do
  let p := Lean.mkConst ``True
  withLocalDeclD `visible p fun visible =>
    withLocalDecl `hidden .default p (kind := .implDetail) fun _hidden => do
      let some known ← Arta.knownFact? p | throwError "knownFact? missed visible"
      unless known.fvarId == visible.fvarId! do
        throwError s!"knownFact? picked hidden implDetail {known.userName}"
      let e ← elabTerm (← `(‹True›)) (some p)
      synthesizeSyntheticMVarsNoPostponing
      let answer ← instantiateMVars e
      unless answer == visible do
        throwError s!"‹True› picked hidden implDetail {← ppExpr answer}"
  withLocalDeclD `earlier p fun _earlier =>
    withLocalDecl `def_eq .default p (kind := .implDetail) fun defEq => do
      Arta.markDefinition defEq.fvarId!
      let some known ← Arta.knownFact? p | throwError "knownFact? missed definitionEquation"
      unless known.fvarId == defEq.fvarId! do
        throwError s!"knownFact? picked {known.userName}, expected def_eq"
      let e ← elabTerm (← `(‹True›)) (some p)
      synthesizeSyntheticMVarsNoPostponing
      let answer ← instantiateMVars e
      unless answer == defEq do
        throwError s!"‹True› picked {← ppExpr answer}, expected def_eq"
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "IsKnownDeclTiers.lean"
            path.write_text(source)
            proc = subprocess.run(
                ["lake", "env", "lean", str(path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_assertions_calls_host_selector_and_find_decl_rev(self) -> None:
        """Part A shares the indexed selector (never copies it) and uses findDeclRevM?."""
        assertions = (CHECKER / "ArtaReader/Assertions.lean").read_text()
        host = (CHECKER / "ArtaCore/Host.lean").read_text()
        shared = (CHECKER / "ArtaReader/Budget.lean").read_text()
        self.assertIn("import ArtaReader.Budget", assertions)
        self.assertIn("import ArtaReader.Budget", host)
        self.assertIn("def quotedFact?", shared)
        lookup_block = assertions[assertions.index("def resolveKnownFact?"):assertions.index("def knownPart?")]
        self.assertIn("ArtaCore.quotedFact?", lookup_block)
        self.assertIn("findDeclRevM?", lookup_block)
        self.assertNotIn("decls.toArray", lookup_block)
        self.assertNotIn("def sameQuotedFormula", assertions)
        self.assertNotIn("def quotedFact?", host)
        self.assertNotIn("def sameQuotedFormula", host)


class GivesDataQuotedFactTests(unittest.TestCase):
    """Part B (gap 2): givesData? skips ‹…› as it skips `by`, never running it pre-proof."""

    def test_gives_data_skips_quoted_fact_in_validation(self) -> None:
        source = """import ArtaReader

namespace GivesDataQuotedFact

private def spin : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => spin n (k + 1) + spin n (k + 2)

private def Tag (a : Nat) : Prop := spin 18 a = 0

arta_book

Lemma mk_second (cited: Test, Lemma 1)
  Suppose Tag 0
  Then Tag 1

Lemma use_second (cited: Test, Lemma 2)
  Suppose Tag 1
  Then 0 = 0

Lemma pilot_shape
  Suppose Tag 0
  Then 0 = 0
Proof
  We have Tag 1
    := mk_second ‹Tag 0›
  Hence 0 = 0
    := use_second ‹Tag 1›

end GivesDataQuotedFact
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "GivesDataQuotedFact.lean"
            path.write_text(source)
            result = run_check(path, "--json")
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "accepted")
            self.assertEqual(record["stages"], BOOK)

    def test_nested_proof_and_data_with_quoted_fact(self) -> None:
        nested_proof = """import ArtaReader

namespace GivesDataSoundness

arta_book

Lemma step_one (cited: Test, Lemma 1)
  Suppose 0 = 0
  Then 1 = 1

Lemma step_two (cited: Test, Lemma 2)
  Suppose 1 = 1
  Then 2 = 2

Lemma nested_citation_refused
  Suppose 0 = 0
  Then 2 = 2
Proof
  Then 2 = 2
    := step_two (step_one ‹0 = 0›)

end GivesDataSoundness
"""
        poly_nested_proof = """import ArtaReader

namespace GivesDataPolySoundness

arta_book

Lemma step_two (cited: Test, Lemma 2)
  Suppose 0 = 0
  Then 2 = 2

Lemma poly_nested_refused
  Suppose 0 = 0
  Then 2 = 2
Proof
  Then 2 = 2
    := step_two (id ‹0 = 0›)

end GivesDataPolySoundness
"""
        data_app = """import ArtaReader

namespace GivesDataValue

arta_book

Lemma use_subtype (cited: Test, Lemma 1)
  Let x ∈ Subtype (fun n : Nat ↦ n = 0)
  Then 0 = 0

Lemma data_constructor_accepted
  Suppose 0 = 0
  Then 0 = 0
Proof
  Then 0 = 0
    := use_subtype (Subtype.mk 0 ‹0 = 0›)

end GivesDataValue
"""
        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "NestedProof.lean"
            p1.write_text(nested_proof)
            r1 = run_check(p1, "--json")
            self.assertEqual(r1.returncode, 1, r1.stderr + r1.stdout)
            rec1 = json.loads(r1.stdout)
            self.assertEqual(rec1["status"], "defective")
            self.assertIn("not a citation", rec1["reasons"][0]["message"])

            p2 = Path(tmp) / "PolyNested.lean"
            p2.write_text(poly_nested_proof)
            r2 = run_check(p2, "--json")
            self.assertEqual(r2.returncode, 1, r2.stderr + r2.stdout)
            rec2 = json.loads(r2.stdout)
            self.assertEqual(rec2["status"], "defective")
            self.assertIn("not a citation", rec2["reasons"][0]["message"])

            p3 = Path(tmp) / "DataApp.lean"
            p3.write_text(data_app)
            r3 = run_check(p3, "--json")
            self.assertEqual(r3.returncode, 0, r3.stderr + r3.stdout)
            rec3 = json.loads(r3.stdout)
            self.assertEqual(rec3["status"], "accepted")
            self.assertEqual(rec3["stages"], BOOK)

    def test_ascribed_data_structure_with_quoted_fact(self) -> None:
        ascribed_data = """import ArtaReader

namespace GivesDataAscribed

arta_book

Lemma use_subtype (cited: Test, Lemma 1)
  Let x ∈ Subtype (fun n : Nat ↦ n = 0)
  Then 0 = 0

Lemma ascribed_structure_accepted
  Suppose 0 = 0
  Then 0 = 0
Proof
  Then 0 = 0
    := use_subtype (show Subtype (fun n : Nat ↦ n = 0) from { val := 0, property := ‹0 = 0› })

end GivesDataAscribed
"""
        ascribed_prop_refused = """import ArtaReader

namespace GivesDataAscribedProp

arta_book

Lemma step_one (cited: Test, Lemma 1)
  Suppose 0 = 0
  Then 0 = 0

Lemma use_prop (cited: Test, Lemma 2)
  Suppose 0 = 0
  Then 1 = 1

Lemma ascribed_prop_argument_refused
  Suppose 0 = 0
  Then 1 = 1
Proof
  Then 1 = 1
    := use_prop (show 0 = 0 from step_one ‹0 = 0›)

end GivesDataAscribedProp
"""
        ascribed_bad_field = """import ArtaReader

namespace GivesDataAscribedBad

arta_book

Lemma step_one (cited: Test, Lemma 1)
  Suppose 0 = 0
  Then 0 = 0

Lemma use_subtype (cited: Test, Lemma 2)
  Let x ∈ Subtype (fun n : Nat ↦ n = 0)
  Then 0 = 0

Lemma ascribed_nested_step_refused
  Suppose 0 = 0
  Then 0 = 0
Proof
  Then 0 = 0
    := use_subtype (show Subtype (fun n : Nat ↦ n = 0) from { val := 0, property := step_one (step_one ‹0 = 0›) })

end GivesDataAscribedBad
"""
        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "AscribedData.lean"
            p1.write_text(ascribed_data)
            r1 = run_check(p1, "--json")
            self.assertEqual(r1.returncode, 0, r1.stderr + r1.stdout)
            rec1 = json.loads(r1.stdout)
            self.assertEqual(rec1["status"], "accepted")
            self.assertEqual(rec1["stages"], BOOK)

            for name, src in (("AscribedProp.lean", ascribed_prop_refused),
                              ("AscribedBadField.lean", ascribed_bad_field)):
                with self.subTest(name=name):
                    p = Path(tmp) / name
                    p.write_text(src)
                    r = run_check(p, "--json")
                    self.assertEqual(r.returncode, 1, r.stderr + r.stdout)
                    rec = json.loads(r.stdout)
                    self.assertEqual(rec["status"], "defective")
                    self.assertIn("not a citation", rec["reasons"][0]["message"])


RIEMANN_CHUNKS = (
    "GRHSource",
    "DirichletZeros",
    "PrimeWeights",
    "PrimeEstimates",
    "PrimeCounting",
    "PrimeTransforms",
)


def make_external_manifest(checker: Path) -> str:
    manifest = json.loads((checker / "lake-manifest.json").read_text())
    packages = [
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
            "name": "sampleBook",
            "lakeDir": ".lake",
            "fixedToolchain": False,
        },
        indent=2,
    )


class ExternalProjectTests(unittest.TestCase):
    """Part C (gap 1): six Riemann chunks, workspace-aware arta-lean, unbuilt chunk message."""

    def test_six_riemann_chunks_shipped_and_not_default(self) -> None:
        almanac = CHECKER / "ArtaReader/Almanac"
        reader_root = (CHECKER / "ArtaReader.lean").read_text()
        lakefile = (CHECKER / "lakefile.lean").read_text()
        reuse = (CHECKER / "REUSE.toml").read_text()
        for chunk in RIEMANN_CHUNKS:
            path = almanac / f"{chunk}.lean"
            self.assertTrue(path.is_file(), f"missing shipped chunk: {path}")
            self.assertNotIn(f"ArtaReader.Almanac.{chunk}", reader_root)
            self.assertNotIn(f"ArtaReader.Almanac.{chunk}", lakefile)
            self.assertIn(f"ArtaReader/Almanac/{chunk}.lean", reuse)
        self.assertIn("2026 Anthropic, PBC", reuse)

    def test_external_project_two_files_and_shipped_chunk(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp).resolve() / "sample-book"
            (project / "SampleBook").mkdir(parents=True)
            (project / "lean-toolchain").write_text((CHECKER / "lean-toolchain").read_text())
            (project / "lakefile.toml").write_text(
                f"""name = "sampleBook"
defaultTargets = ["SampleBook"]
allowNonModules = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
pp.unicode.fun = true
weak.linter.mathlibStandardSet = false

[[require]]
name = "arta"
path = {json.dumps(str(CHECKER.resolve()))}

[[lean_lib]]
name = "SampleBook"
"""
            )
            (project / "lake-manifest.json").write_text(make_external_manifest(CHECKER.resolve()))
            (project / ".lake").mkdir()
            (project / ".lake/packages").symlink_to((CHECKER / ".lake/packages").resolve())

            (project / "SampleBook/Base.lean").write_text(
                """import ArtaReader
import ArtaReader.Almanac.Calculation

namespace SampleBook

arta_book

Lemma base_refl
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end SampleBook
"""
            )
            (project / "SampleBook/Derived.lean").write_text(
                """import ArtaReader
import ArtaReader.Almanac.Calculation
import SampleBook.Base

namespace SampleBook

arta_book

Lemma derived_refl
  Let n ∈ Nat
  Then n = n
Proof
  By base_refl, n = n, as desired
    := base_refl n

end SampleBook
"""
            )
            build = subprocess.run(
                ["lake", "build", "SampleBook.Base", "SampleBook.Derived"],
                cwd=project,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(build.returncode, 0, build.stderr + build.stdout)

            # Check from the external project's root and from a subdirectory.
            root_record = None
            for run_cwd, target in (
                (project, Path("SampleBook/Derived.lean")),
                (project / "SampleBook", Path("Derived.lean")),
            ):
                with self.subTest(cwd=run_cwd.name, target=str(target)):
                    result = run_check(target, "--json", cwd=run_cwd)
                    self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                    record = json.loads(result.stdout)
                    self.assertEqual(record["status"], "accepted")
                    self.assertEqual(record["stages"], BOOK)
                    if run_cwd == project:
                        root_record = record

            # Alternative from the book root documented in README.md: `lake exe arta-lean check ...`
            with self.subTest(mode="lake_exe"):
                exe = subprocess.run(
                    ["lake", "exe", "arta-lean", "check", "SampleBook/Derived.lean", "--json"],
                    cwd=project,
                    text=True,
                    capture_output=True,
                    timeout=300,
                )
                self.assertEqual(exe.returncode, 0, exe.stderr + exe.stdout)
                exe_record = json.loads(exe.stdout)
                self.assertEqual(exe_record, root_record)

    def test_guide_documents_lake_exe_alternative(self) -> None:
        readme = (CHECKER / "README.md").read_text()
        self.assertIn("lake exe arta-lean check MyBook/Chapter2.lean", readme)

    def test_external_project_under_corpus_prefix(self) -> None:
        """An external book whose lean_lib shares the `Corpus` prefix with checker/
        (such as the Riemann book's `Corpus.GRH.*`) must resolve its own `.olean`s
        ahead of checker/'s `Corpus/`."""
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp).resolve() / "corpus-book"
            (project / "Corpus/ExternalBook").mkdir(parents=True)
            (project / "lean-toolchain").write_text((CHECKER / "lean-toolchain").read_text())
            (project / "lakefile.toml").write_text(
                f"""name = "corpusBook"
defaultTargets = ["Corpus"]
allowNonModules = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
pp.unicode.fun = true
weak.linter.mathlibStandardSet = false

[[require]]
name = "arta"
path = {json.dumps(str(CHECKER.resolve()))}

[[lean_lib]]
name = "Corpus"
"""
            )
            (project / "lake-manifest.json").write_text(make_external_manifest(CHECKER.resolve()))
            (project / ".lake").mkdir()
            (project / ".lake/packages").symlink_to((CHECKER / ".lake/packages").resolve())

            (project / "Corpus/ExternalBook/Base.lean").write_text(
                """import ArtaReader
import ArtaReader.Almanac.Calculation

namespace Corpus.ExternalBook

arta_book

Lemma base_refl
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end Corpus.ExternalBook
"""
            )
            (project / "Corpus/ExternalBook/Derived.lean").write_text(
                """import ArtaReader
import ArtaReader.Almanac.Calculation
import Corpus.ExternalBook.Base

namespace Corpus.ExternalBook

arta_book

Lemma derived_refl
  Let n ∈ Nat
  Then n = n
Proof
  By base_refl, n = n, as desired
    := base_refl n

end Corpus.ExternalBook
"""
            )
            build = subprocess.run(
                ["lake", "build", "Corpus.ExternalBook.Base", "Corpus.ExternalBook.Derived"],
                cwd=project,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(build.returncode, 0, build.stderr + build.stdout)

            result = run_check(Path("Corpus/ExternalBook/Derived.lean"), "--json", cwd=project)
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "accepted")
            self.assertEqual(record["stages"], BOOK)

    def test_unbuilt_shipped_chunk_gives_lake_build_command(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            shadow = root / "checker"
            (shadow / "ArtaReader/Almanac").mkdir(parents=True)
            tool = shadow / "arta-lean"
            tool.write_bytes(TOOL.read_bytes())
            tool.chmod(0o755)
            for name in (".lake", "lakefile.lean", "lean-toolchain", "lake-manifest.json",
                         "correspondence", "scripts"):
                (shadow / name).symlink_to((CHECKER / name).resolve())
            (shadow / "ArtaReader/Almanac/UnbuiltFixture.lean").write_text(
                "import ArtaReader.Libraries\nnamespace Arta.Almanac.UnbuiltFixture\narta_chunk\nend Arta.Almanac.UnbuiltFixture\n"
            )
            book = root / "NeedsChunk.lean"
            book.write_text(
                """import ArtaReader
import ArtaReader.Almanac.UnbuiltFixture

namespace NeedsChunk

arta_book

Theorem trivial
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

end NeedsChunk
"""
            )
            result = subprocess.run(
                [str(tool), "check", str(book), "--json"],
                cwd=root,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
            record = json.loads(result.stdout)
            self.assertEqual(record["status"], "defective")
            self.assertEqual(record["stages"]["frontend"], "failed")
            self.assertTrue(
                any(
                    "lake build ArtaReader.Almanac.UnbuiltFixture" in r["message"]
                    for r in record["reasons"]
                ),
                record["reasons"],
            )


class JustificationGuardPolicyTests(unittest.TestCase):
    """The guard pins v0.4.0 verdicts, fails on unapproved diffs,
    checks baseline exit/status, refuses without baseline, and summarizes missing records."""

    def test_pins_v040_verdicts_and_exact_approved_list(self) -> None:
        from scripts import test_justification_guard as guard

        cases = guard.generate_cases()
        self.assertEqual(len(cases), 311)
        grid_cases = [c for c in cases if c["category"].startswith("grid_")]
        self.assertEqual(len(grid_cases), 216)
        self.assertEqual(len(set(c["id"] for c in cases)), 311)
        for case in cases:
            self.assertIn("v040_status", case, f"missing v040_status pin on {case['id']}")
            self.assertIn(case["v040_status"], ("accepted", "defective", "inconclusive"))
            self.assertNotIn("expected_status", case, "candidate expectation must be derived, not duplicated")

        guard.validate_approved_diffs(cases)

        # Approved list is strictly cases 42, 43, 94 and 95 plus the 10 Class (i)
        # and 6 Class (ii) stricter refusals measured at 47e649c,
        # never approving defective -> accepted.
        approved = guard.APPROVED_DIFFS
        r676_keys = {
            "ctor_prooflocal_quoted_app_succ",
            "ctor_prooflocal_poly_const_succ",
            "timeout_gap3_quoted_lookup",
            "timeout_gap2_gives_data_validation",
        }
        r683_class_i_keys = {
            "grid_data_head_id_quote_stated",
            "grid_data_head_proj_fst_quote_stated",
            "grid_data_arg_id_quote_stated",
            "grid_data_arg_proj_fst_quote_stated",
            "grid_data_arg_of_arg_none_quote_stated",
            "grid_data_arg_of_arg_id_quote_stated",
            "grid_data_arg_of_arg_subtype_mk_quote_stated",
            "grid_data_arg_of_arg_plift_up_quote_stated",
            "grid_data_arg_of_arg_proj_mp_quote_stated",
            "grid_data_arg_of_arg_proj_fst_quote_stated",
        }
        r683_class_ii_keys = {
            "grid_data_head_proj_fst_name_unstated",
            "grid_data_head_proj_fst_quote_unstated",
            "grid_data_arg_proj_fst_name_unstated",
            "grid_data_arg_proj_fst_quote_unstated",
            "grid_data_arg_of_arg_proj_fst_name_unstated",
            "grid_data_arg_of_arg_proj_fst_quote_unstated",
        }
        self.assertEqual(set(approved.keys()), r676_keys | r683_class_i_keys | r683_class_ii_keys)
        for cid, (base_s, cand_s, label) in approved.items():
            self.assertNotEqual(
                (base_s, cand_s),
                ("defective", "accepted"),
                f"{cid}: never approve defective -> accepted",
            )
            if cid in r683_class_i_keys:
                self.assertEqual((base_s, cand_s, label), ("accepted", "defective", "approved-stricter-refusal-r683-class-i"))
            elif cid in r683_class_ii_keys:
                self.assertEqual((base_s, cand_s, label), ("accepted", "defective", "approved-stricter-refusal-r683-class-ii"))

        index_by_id = {c["id"]: i for i, c in enumerate(cases, 1)}
        self.assertEqual(index_by_id["ctor_prooflocal_quoted_app_succ"], 42)
        self.assertEqual(index_by_id["ctor_prooflocal_poly_const_succ"], 43)
        self.assertEqual(index_by_id["timeout_gap3_quoted_lookup"], 94)
        self.assertEqual(index_by_id["timeout_gap2_gives_data_validation"], 95)

        # Pinned counts for v0.4.0 across all 311 cases: 61+120=181 defective, 32+96=128 accepted, 2 inconclusive.
        v040_counts: dict[str, int] = {}
        for case in cases:
            v040_counts[case["v040_status"]] = v040_counts.get(case["v040_status"], 0) + 1
        self.assertEqual(v040_counts, {"defective": 181, "accepted": 128, "inconclusive": 2})

        # validate_approved_diffs MUST reject any defective -> accepted entry.
        saved = dict(guard.APPROVED_DIFFS)
        try:
            guard.APPROVED_DIFFS["grid_data_arg_proj_fst_this_unstated"] = (
                "defective",
                "accepted",
                "approved-stricter-refusal",
            )
            with self.assertRaises(ValueError):
                guard.validate_approved_diffs(cases)
        finally:
            guard.APPROVED_DIFFS.clear()
            guard.APPROVED_DIFFS.update(saved)

    def test_evaluate_case_fails_on_every_unapproved_difference(self) -> None:
        from scripts import test_justification_guard as guard

        cases = {c["id"]: c for c in guard.generate_cases()}
        acc_rec = {"status": "accepted", "returncode": 0, "stages": BOOK, "reasons": []}
        def_rec = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
        }
        timeout_rec = {
            "status": "inconclusive",
            "returncode": 3,
            "stages": {
                "frontend": "passed",
                "validation": "failed",
                "scope": "unreached",
                "heartbeat-limit": "failed",
            },
            "reasons": [{"code": "heartbeat-limit", "message": "timeout"}],
        }
        other_inc_rec = {
            "status": "inconclusive",
            "returncode": 3,
            "stages": {
                "frontend": "passed",
                "validation": "failed",
                "scope": "unreached",
                "recursion-depth-limit": "failed",
            },
            "reasons": [{"code": "recursion-depth-limit", "message": "maximum recursion depth has been reached"}],
        }

        # Shared acceptance and shared refusal pass.
        note, viols = guard.evaluate_case(cases["ctor_and_left_bare_quote"], acc_rec, acc_rec)
        self.assertEqual((note, viols), ("match", []))
        note, viols = guard.evaluate_case(cases["ctor_and_left_quoted_app_succ"], def_rec, def_rec)
        self.assertEqual((note, viols), ("match", []))

        # Approved exceptions (42, 43, 94, 95) pass.
        for cid in ("ctor_prooflocal_quoted_app_succ", "ctor_prooflocal_poly_const_succ"):
            note, viols = guard.evaluate_case(cases[cid], acc_rec, def_rec)
            self.assertEqual((note, viols), ("approved-stricter-refusal", []))
        for cid in ("timeout_gap3_quoted_lookup", "timeout_gap2_gives_data_validation"):
            note, viols = guard.evaluate_case(cases[cid], timeout_rec, acc_rec)
            self.assertEqual((note, viols), ("approved-timeout-fix", []))

        # Unapproved stricter refusal (accepted -> defective) MUST fail.
        note, viols = guard.evaluate_case(cases["ctor_and_left_bare_quote"], acc_rec, def_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Inconclusive becoming defective MUST fail (never treated as a match).
        note, viols = guard.evaluate_case(cases["timeout_gap3_quoted_lookup"], timeout_rec, def_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)
        note, viols = guard.evaluate_case(cases["ctor_and_left_quoted_app_succ"], timeout_rec, def_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Unapproved new acceptance (defective -> accepted) MUST fail.
        note, viols = guard.evaluate_case(cases["ctor_and_left_quoted_app_succ"], def_rec, acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Baseline disagreeing with pinned v0.4.0 status MUST fail.
        note, viols = guard.evaluate_case(cases["ctor_and_left_quoted_app_succ"], acc_rec, acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Approved timeout fix without a real timeout code MUST fail.
        note, viols = guard.evaluate_case(cases["timeout_gap3_quoted_lookup"], other_inc_rec, acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Stale approved exception (no longer differs) MUST fail.
        note, viols = guard.evaluate_case(cases["ctor_prooflocal_quoted_app_succ"], acc_rec, acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

    def test_evaluate_case_checks_baseline_and_candidate_exit_and_status(self) -> None:
        """Baseline and candidate exit codes must match their verdicts per README."""
        from scripts import test_justification_guard as guard

        cases = {c["id"]: c for c in guard.generate_cases()}
        acc_rec = {"status": "accepted", "returncode": 0, "stages": BOOK, "reasons": []}
        def_rec = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
        }
        timeout_rec = {
            "status": "inconclusive",
            "returncode": 3,
            "stages": {
                "frontend": "passed",
                "validation": "failed",
                "scope": "unreached",
                "heartbeat-limit": "failed",
            },
            "reasons": [{"code": "heartbeat-limit", "message": "timeout"}],
        }

        # Mutating only the baseline exit code to 70 while keeping valid JSON MUST fail.
        for cid, base_ok, cand_ok in (
            ("ctor_and_left_bare_quote", acc_rec, acc_rec),
            ("ctor_and_left_quoted_app_succ", def_rec, def_rec),
            ("timeout_gap3_quoted_lookup", timeout_rec, acc_rec),
        ):
            with self.subTest(bad_baseline_exit=cid):
                bad_base = dict(base_ok, returncode=70)
                note, viols = guard.evaluate_case(cases[cid], bad_base, cand_ok)
                self.assertEqual(note, "VIOLATION")
                self.assertTrue(viols, f"{cid}: baseline exit 70 must fail")

        # Baseline accepted with incomplete stages MUST fail.
        bad_stages_base = dict(
            acc_rec,
            stages={"frontend": "passed", "validation": "unreached", "scope": "unreached"},
        )
        note, viols = guard.evaluate_case(cases["ctor_and_left_bare_quote"], bad_stages_base, acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Candidate defective with wrong exit MUST fail.
        bad_rc_cand = dict(def_rec, returncode=70)
        note, viols = guard.evaluate_case(cases["ctor_and_left_quoted_app_succ"], def_rec, bad_rc_cand)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

    def test_docs_document_arta_baseline_checker_before_check_controls(self) -> None:
        """Both READMEs document ARTA_BASELINE_CHECKER before `./check-controls`."""
        for rel in ("README.md", "scripts/README.md"):
            with self.subTest(doc=rel):
                text = (CHECKER / rel).read_text()
                self.assertIn("ARTA_BASELINE_CHECKER", text)
                self.assertIn("./check-controls", text)
                self.assertLess(
                    text.index("ARTA_BASELINE_CHECKER"),
                    text.index("./check-controls"),
                    f"{rel}: ARTA_BASELINE_CHECKER must be documented before ./check-controls",
                )

    def test_guard_refuses_to_run_without_baseline_checker(self) -> None:
        env = {k: v for k, v in os.environ.items() if k != "ARTA_BASELINE_CHECKER"}
        for cmd in (
            [sys.executable, "-m", "unittest", "-v", "scripts.test_justification_guard"],
            [sys.executable, "-m", "scripts.test_justification_guard"],
        ):
            with self.subTest(cmd=cmd):
                proc = subprocess.run(
                    cmd,
                    cwd=CHECKER,
                    env=env,
                    text=True,
                    capture_output=True,
                    timeout=240,
                )
                self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                combined = proc.stdout + proc.stderr
                self.assertIn("ARTA_BASELINE_CHECKER", combined)
                self.assertNotIn("skipped", combined.lower())

    def test_summarize_rows_derives_exact_counts(self) -> None:
        from scripts import test_justification_guard as guard

        rows = (
            [{"baseline": {"status": "defective"}, "candidate": {"status": "defective"}, "note": "match"}] * 181
            + [{"baseline": {"status": "accepted"}, "candidate": {"status": "accepted"}, "note": "match"}] * 110
            + [{"baseline": {"status": "accepted"}, "candidate": {"status": "defective"}, "note": "approved-stricter-refusal"}] * 2
            + [{"baseline": {"status": "accepted"}, "candidate": {"status": "defective"}, "note": "approved-stricter-refusal-r683-class-i"}] * 10
            + [{"baseline": {"status": "accepted"}, "candidate": {"status": "defective"}, "note": "approved-stricter-refusal-r683-class-ii"}] * 6
            + [{"baseline": {"status": "inconclusive"}, "candidate": {"status": "accepted"}, "note": "approved-timeout-fix"}] * 2
        )
        summary = guard.summarize_rows(rows)
        self.assertEqual(summary["total"], 311)
        self.assertEqual(summary["shared_refusals"], 181)
        self.assertEqual(summary["shared_acceptances"], 110)
        self.assertEqual(summary["approved_stricter_refusals"], 18)
        self.assertEqual(summary["approved_stricter_r676"], 2)
        self.assertEqual(summary["approved_stricter_r683_class_i"], 10)
        self.assertEqual(summary["approved_stricter_r683_class_ii"], 6)
        self.assertEqual(summary["approved_timeout_fixes"], 2)
        self.assertEqual(summary["exact_matches"], 291)
        self.assertEqual(summary["violations"], 0)

    def test_summarize_rows_handles_missing_record_none_status(self) -> None:
        """A missing JSON record (status=None) beside a valid record must not raise TypeError."""
        from scripts import test_justification_guard as guard

        rows: list[dict[str, Any]] = [
            {"baseline": {"status": "accepted"}, "candidate": {"status": "accepted"}, "note": "match"},
            {"baseline": {"status": None}, "candidate": {"status": "defective"}, "note": "VIOLATION"},
            {"baseline": {"status": "defective"}, "candidate": {"status": None}, "note": "VIOLATION"},
            {"baseline": {"status": None}, "candidate": {"status": None}, "note": "VIOLATION"},
        ]
        summary = guard.summarize_rows(rows)
        self.assertEqual(summary["total"], 4)
        self.assertEqual(summary["exact_matches"], 1)
        self.assertEqual(summary["violations"], 3)
        self.assertEqual(
            summary["by_pair"],
            {
                "None->None": 1,
                "None->defective": 1,
                "accepted->accepted": 1,
                "defective->None": 1,
            },
        )

    def test_malformed_and_inconsistent_records_are_refused(self) -> None:
        """Malformed or stage-inconsistent records must return violations, never match or raise."""
        from scripts import review_regressions as reg
        from scripts import test_justification_guard as guard

        cases = {c["id"]: c for c in guard.generate_cases()}
        row2 = cases["ctor_and_left_quoted_app_succ"]
        acc_case = cases["ctor_and_left_bare_quote"]
        timeout_case = cases["timeout_gap3_quoted_lookup"]

        acc_rec = {"status": "accepted", "returncode": 0, "stages": dict(BOOK), "reasons": []}
        def_rec = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
        }
        timeout_rec = {
            "status": "inconclusive",
            "returncode": 3,
            "stages": {
                "frontend": "passed",
                "validation": "failed",
                "scope": "unreached",
                "heartbeat-limit": "failed",
            },
            "reasons": [{"code": "heartbeat-limit", "message": "timeout"}],
        }

        # One malformed or inconsistent field at a time, on baseline and candidate sides.
        row2_mutations = [
            ("status_list", dict(def_rec, status=[])),
            ("reasons_none", dict(def_rec, reasons=None)),
            ("stages_empty", dict(def_rec, stages={})),
            ("stages_all_passed", dict(def_rec, stages=dict(BOOK))),
        ]
        for label, bad in row2_mutations:
            for side in ("baseline", "candidate"):
                with self.subTest(mutation=label, side=side):
                    old = bad if side == "baseline" else def_rec
                    new = bad if side == "candidate" else def_rec
                    note, viols = guard.evaluate_case(row2, old, new)
                    self.assertEqual(note, "VIOLATION", f"{side} {label}: must not match")
                    self.assertTrue(viols, f"{side} {label}: must report violation")

        # Additional malformed record shapes must return violations without raising.
        bad_records: list[tuple[str, object]] = [
            ("record_none", None),
            ("record_list", []),
            ("status_dict", dict(def_rec, status={})),
            ("status_int", dict(def_rec, status=123)),
            ("rc_bool_true", dict(def_rec, returncode=True)),
            ("rc_bool_false", dict(acc_rec, returncode=False)),
            ("rc_str", dict(def_rec, returncode="1")),
            ("rc_none", dict(def_rec, returncode=None)),
            ("stages_none", dict(def_rec, stages=None)),
            ("stages_list", dict(def_rec, stages=[])),
            ("stages_missing_scope", dict(def_rec, stages={"frontend": "failed", "validation": "unreached"})),
            ("stages_unhashable_val", dict(def_rec, stages={"frontend": [], "validation": "unreached", "scope": "unreached"})),
            ("stages_bogus_val", dict(def_rec, stages={"frontend": "bogus", "validation": "unreached", "scope": "unreached"})),
            ("stages_frontend_failed_but_validation_passed", dict(def_rec, stages={"frontend": "failed", "validation": "passed", "scope": "passed"})),
            ("stages_frontend_passed_validation_unreached", dict(def_rec, stages={"frontend": "passed", "validation": "unreached", "scope": "failed"})),
            ("reasons_str", dict(def_rec, reasons="bad")),
            ("reasons_item_none", dict(def_rec, reasons=[None])),
            ("reasons_item_empty_dict", dict(def_rec, reasons=[{}])),
            ("reasons_code_list", dict(def_rec, reasons=[{"code": [], "message": "this justification"}])),
            ("reasons_msg_none", dict(def_rec, reasons=[{"code": "frontend", "message": None}])),
            ("defective_empty_reasons", dict(def_rec, reasons=[])),
            ("accepted_nonempty_reasons", dict(acc_rec, reasons=[{"code": "note", "message": "extra"}])),
            ("inconclusive_empty_stages", dict(timeout_rec, stages={})),
            ("inconclusive_all_passed_stages", dict(timeout_rec, stages=dict(BOOK))),
            ("inconclusive_reasons_none", dict(timeout_rec, reasons=None)),
            ("inconclusive_empty_reasons", dict(timeout_rec, reasons=[])),
        ]
        for label, bad_obj in bad_records:
            with self.subTest(bad_record=label):
                viols = guard.check_record("test_case", "candidate", bad_obj)
                self.assertTrue(viols, f"{label}: check_record must report violation")

        # evaluate_case on accepted and timeout cases with malformed records must not raise.
        note, viols = guard.evaluate_case(acc_case, dict(acc_rec, reasons=[{"code": "x", "message": "y"}]), acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)
        for bad_inc in (
            dict(timeout_rec, reasons=None),
            dict(timeout_rec, reasons=[{"code": [], "message": "timeout"}]),
            dict(timeout_rec, stages={}),
            dict(timeout_rec, stages=dict(BOOK)),
        ):
            self.assertFalse(guard.is_timeout_record(bad_inc) and bad_inc.get("reasons") is None)
            note, viols = guard.evaluate_case(timeout_case, bad_inc, acc_rec)
            self.assertEqual(note, "VIOLATION")
            self.assertTrue(viols)

        # is_timeout_record must not raise on malformed inputs.
        self.assertFalse(guard.is_timeout_record(None))
        self.assertFalse(guard.is_timeout_record({"status": "inconclusive", "reasons": None}))
        self.assertFalse(guard.is_timeout_record({"status": "inconclusive", "reasons": [None]}))
        self.assertFalse(guard.is_timeout_record({"status": "inconclusive", "reasons": [{"code": []}]}))

        # Regression checker must also refuse malformed records without raising.
        lift_at = {c["id"]: c for c in reg.REVIEW_CASES}["r4_lift_at"]
        for label, bad_obj in (
            ("record_none", None),
            ("status_list", dict(def_rec, status=[])),
            ("reasons_none", dict(def_rec, reasons=None)),
            ("stages_empty", dict(def_rec, stages={})),
            ("stages_all_passed", dict(def_rec, stages=dict(BOOK))),
        ):
            with self.subTest(reg_malformed=label):
                errs = reg.check_case_verdict(lift_at, bad_obj, strict=False)
                self.assertTrue(errs, f"check_case_verdict {label}: must report error")

        # summarize_rows must not raise TypeError on unhashable malformed statuses.
        summary = guard.summarize_rows([
            {"baseline": {"status": "accepted"}, "candidate": {"status": "accepted"}, "note": "match"},
            {"baseline": {"status": []}, "candidate": {"status": []}, "note": "VIOLATION"},
        ])
        self.assertEqual(summary["total"], 2)
        self.assertEqual(summary["exact_matches"], 1)
        self.assertEqual(summary["violations"], 1)

    def test_stage_contradictions_with_verdict_or_reason_are_refused(self) -> None:
        """The shared validator refuses any record whose stages contradict its verdict or reason."""
        from scripts import review_regressions as reg
        from scripts import test_justification_guard as guard

        cases = {c["id"]: c for c in guard.generate_cases()}
        acc_rec: dict[str, Any] = {
            "status": "accepted",
            "returncode": 0,
            "stages": dict(BOOK),
            "reasons": [],
        }

        # Measured v0.4.0 baseline shapes for guard rows 94 and 95 (02-guard-311.json).
        row94_case = cases["timeout_gap3_quoted_lookup"]
        row94_base: dict[str, Any] = {
            "status": "inconclusive",
            "returncode": 3,
            "stages": {
                "frontend": "failed",
                "validation": "unreached",
                "scope": "unreached",
                "heartbeat-limit": "failed",
            },
            "reasons": [{
                "code": "heartbeat-limit",
                "message": "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached",
                "span": {"line": 19, "endLine": 19},
            }],
        }
        row95_case = cases["timeout_gap2_gives_data_validation"]
        row95_base: dict[str, Any] = {
            "status": "inconclusive",
            "returncode": 3,
            "stages": {
                "frontend": "passed",
                "validation": "failed",
                "scope": "unreached",
                "heartbeat-limit": "failed",
            },
            "reasons": [{
                "code": "heartbeat-limit",
                "message": "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached",
                "span": {"line": 28, "endLine": 28},
            }],
        }

        # Controls: unmodified measured baseline rows 94 and 95 pass as approved-timeout-fix.
        self.assertEqual(guard.evaluate_case(row94_case, row94_base, acc_rec), ("approved-timeout-fix", []))
        self.assertEqual(guard.evaluate_case(row95_case, row95_base, acc_rec), ("approved-timeout-fix", []))
        self.assertTrue(guard.is_timeout_record(row94_base))
        self.assertTrue(guard.is_timeout_record(row95_base))

        # Changing only baseline.stages["heartbeat-limit"] failed -> passed
        # on row 94 or row 95 must produce VIOLATION and change the timeout-fix / violation summary.
        for label, case, base_rec, other_case, other_rec in (
            ("row94_heartbeat_passed", row94_case, row94_base, row95_case, row95_base),
            ("row95_heartbeat_passed", row95_case, row95_base, row94_case, row94_base),
        ):
            with self.subTest(r6_f1=label):
                mutated = dict(base_rec, stages={**base_rec["stages"], "heartbeat-limit": "passed"})
                note, viols = guard.evaluate_case(case, mutated, acc_rec)
                self.assertEqual(note, "VIOLATION", f"{label}: must not earn approved-timeout-fix")
                self.assertTrue(viols, f"{label}: must report stage/reason contradiction")
                self.assertFalse(guard.is_timeout_record(mutated), f"{label}: must not count as timeout record")
                other_note, other_viols = guard.evaluate_case(other_case, other_rec, acc_rec)
                self.assertEqual((other_note, other_viols), ("approved-timeout-fix", []))
                summary = guard.summarize_rows([
                    {"baseline": mutated, "candidate": acc_rec, "note": note},
                    {"baseline": other_rec, "candidate": acc_rec, "note": other_note},
                ])
                self.assertEqual(summary["approved_timeout_fixes"], 1)
                self.assertEqual(summary["violations"], 1)

        # Records of rows 94 and 95 with one stage changed (heartbeat-limit and core stages).
        row_stage_mutations: list[tuple[str, dict[str, Any], dict[str, Any], dict[str, str]]] = [
            ("row94_hb_unreached", row94_case, row94_base, {**row94_base["stages"], "heartbeat-limit": "unreached"}),
            ("row94_hb_unchecked", row94_case, row94_base, {**row94_base["stages"], "heartbeat-limit": "unchecked"}),
            ("row94_hb_missing", row94_case, row94_base, {"frontend": "failed", "validation": "unreached", "scope": "unreached"}),
            ("row94_all_core_passed", row94_case, row94_base, {**BOOK, "heartbeat-limit": "failed"}),
            ("row94_frontend_and_validation_failed", row94_case, row94_base, {"frontend": "failed", "validation": "failed", "scope": "unreached", "heartbeat-limit": "failed"}),
            ("row94_scope_passed", row94_case, row94_base, {"frontend": "failed", "validation": "unreached", "scope": "passed", "heartbeat-limit": "failed"}),
            ("row94_all_core_unreached", row94_case, row94_base, {"frontend": "unreached", "validation": "unreached", "scope": "unreached", "heartbeat-limit": "failed"}),
            ("row94_wrong_limit_stage", row94_case, row94_base, {"frontend": "failed", "validation": "unreached", "scope": "unreached", "timeout": "failed"}),
            ("row94_extra_limit_stage", row94_case, row94_base, {**row94_base["stages"], "timeout": "passed"}),
            ("row95_hb_unreached", row95_case, row95_base, {**row95_base["stages"], "heartbeat-limit": "unreached"}),
            ("row95_hb_unchecked", row95_case, row95_base, {**row95_base["stages"], "heartbeat-limit": "unchecked"}),
            ("row95_hb_missing", row95_case, row95_base, {"frontend": "passed", "validation": "failed", "scope": "unreached"}),
            ("row95_validation_unchecked", row95_case, row95_base, {"frontend": "passed", "validation": "unchecked", "scope": "unreached", "heartbeat-limit": "failed"}),
            ("row95_validation_unreached", row95_case, row95_base, {"frontend": "passed", "validation": "unreached", "scope": "unreached", "heartbeat-limit": "failed"}),
            ("row95_validation_passed", row95_case, row95_base, {"frontend": "passed", "validation": "passed", "scope": "unreached", "heartbeat-limit": "failed"}),
            ("row95_all_core_passed", row95_case, row95_base, {**BOOK, "heartbeat-limit": "failed"}),
            ("row95_scope_passed", row95_case, row95_base, {"frontend": "passed", "validation": "failed", "scope": "passed", "heartbeat-limit": "failed"}),
            ("row95_scope_failed", row95_case, row95_base, {"frontend": "passed", "validation": "failed", "scope": "failed", "heartbeat-limit": "failed"}),
            ("row95_wrong_limit_stage", row95_case, row95_base, {"frontend": "passed", "validation": "failed", "scope": "unreached", "recursion-depth-limit": "failed"}),
        ]
        for label, case, base_rec, bad_stages in row_stage_mutations:
            with self.subTest(row_mutation=label):
                mutated = dict(base_rec, stages=bad_stages)
                note, viols = guard.evaluate_case(case, mutated, acc_rec)
                self.assertEqual(note, "VIOLATION", f"{label}: must be VIOLATION")
                self.assertTrue(viols, f"{label}: must report violations")
                self.assertFalse(guard.is_timeout_record(mutated), f"{label}: must not satisfy is_timeout_record")

        # The same stage contradictions on r2_projection_by and r3_projection_via_id in default and strict modes.
        review_by_id = {c["id"]: c for c in reg.REVIEW_CASES}
        for cid in ("r2_projection_by", "r3_projection_via_id"):
            rcase = review_by_id[cid]
            for strict in (False, True):
                self.assertEqual(reg.check_case_verdict(rcase, row95_base, strict=strict), [])
                for mut_label, bad_stages in (
                    ("heartbeat_passed", {**row95_base["stages"], "heartbeat-limit": "passed"}),
                    ("validation_unchecked", {"frontend": "passed", "validation": "unchecked", "scope": "unreached", "heartbeat-limit": "failed"}),
                    ("all_core_passed", {**BOOK, "heartbeat-limit": "failed"}),
                ):
                    with self.subTest(review_case=cid, strict=strict, mutation=mut_label):
                        bad_rec = dict(row95_base, stages=bad_stages)
                        errs = reg.check_case_verdict(rcase, bad_rec, strict=strict)
                        self.assertTrue(errs, f"{cid} (strict={strict}) {mut_label}: must fail")

        # Preserve valid inconclusive paths: ArtaMain.lean:299-302 wall-clock timeout, ArtaCli.lean:1385-1394
        # timeout / recursion-depth-limit, and ArtaMain.lean:249-254 check-unavailable.
        wall_clock_timeout: dict[str, Any] = {
            "status": "inconclusive",
            "returncode": 3,
            "scope": "no verdict",
            "stages": {
                "frontend": "unreached",
                "validation": "unreached",
                "scope": "unreached",
                "timeout": "failed",
            },
            "reasons": [{"code": "timeout", "message": "time expired"}],
        }
        with self.subTest(valid_inconclusive="wall_clock_timeout"):
            self.assertEqual(guard.check_record("wall_timeout", "baseline", wall_clock_timeout), [])
            self.assertTrue(guard.is_timeout_record(wall_clock_timeout))
            self.assertEqual(
                guard.evaluate_case(row94_case, wall_clock_timeout, acc_rec),
                ("approved-timeout-fix", []),
            )

        valid_inconclusive_controls: list[tuple[str, dict[str, Any], bool]] = [
            (
                "frontend_timeout",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "timeout": "failed"},
                    "reasons": [{"code": "timeout", "message": "timed out in frontend"}],
                },
                True,
            ),
            (
                "validation_timeout",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached", "timeout": "failed"},
                    "reasons": [{"code": "timeout", "message": "timed out in validation"}],
                },
                True,
            ),
            (
                "frontend_recursion_depth",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "recursion-depth-limit": "failed"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maximum recursion depth has been reached"}],
                },
                False,
            ),
            (
                "validation_recursion_depth",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached", "recursion-depth-limit": "failed"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maximum recursion depth has been reached"}],
                },
                False,
            ),
            (
                "check_unavailable",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "scope": "no verdict",
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "check-unavailable", "message": "Unset ARTA_SCOPE_MIGRATION before checking."}],
                },
                False,
            ),
        ]
        for label, valid_inc, expect_timeout in valid_inconclusive_controls:
            with self.subTest(valid_inconclusive=label):
                self.assertEqual(guard.check_record(label, "baseline", valid_inc), [])
                self.assertEqual(guard.is_timeout_record(valid_inc), expect_timeout)

        # check-unavailable is a valid inconclusive record, not a timeout fix.
        note, viols = guard.evaluate_case(row94_case, valid_inconclusive_controls[-1][1], acc_rec)
        self.assertEqual(note, "VIOLATION")
        self.assertTrue(viols)

        # Contradictions at EVERY stage (frontend, validation, scope, heartbeat-limit,
        # recursion-depth-limit, timeout, extra/unknown stage) and verdict/reason/scope/mode.
        contradictory_records: list[tuple[str, dict[str, Any], bool]] = [
            # --- timeout stage contradictions ---
            (
                "timeout_stage_passed",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "unreached", "timeout": "passed"},
                    "reasons": [{"code": "timeout", "message": "time expired"}],
                },
                False,
            ),
            (
                "timeout_stage_missing",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "timeout", "message": "time expired"}],
                },
                False,
            ),
            (
                "timeout_with_heartbeat_stage",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached", "heartbeat-limit": "failed"},
                    "reasons": [{"code": "timeout", "message": "time expired"}],
                },
                False,
            ),
            (
                "timeout_all_core_passed",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {**BOOK, "timeout": "failed"},
                    "reasons": [{"code": "timeout", "message": "time expired"}],
                },
                False,
            ),
            (
                "timeout_frontend_passed_validation_unreached",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "passed", "validation": "unreached", "scope": "unreached", "timeout": "failed"},
                    "reasons": [{"code": "timeout", "message": "time expired"}],
                },
                False,
            ),
            (
                "timeout_wall_clock_scope_passed",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "passed", "timeout": "failed"},
                    "reasons": [{"code": "timeout", "message": "time expired"}],
                },
                False,
            ),
            # --- recursion-depth-limit stage contradictions ---
            (
                "recdepth_stage_passed",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "recursion-depth-limit": "passed"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maxRecDepth"}],
                },
                False,
            ),
            (
                "recdepth_stage_missing",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maxRecDepth"}],
                },
                False,
            ),
            (
                "recdepth_wrong_limit_stage",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "heartbeat-limit": "failed"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maxRecDepth"}],
                },
                False,
            ),
            (
                "recdepth_all_core_unreached",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "unreached", "recursion-depth-limit": "failed"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maxRecDepth"}],
                },
                False,
            ),
            (
                "recdepth_all_core_passed",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {**BOOK, "recursion-depth-limit": "failed"},
                    "reasons": [{"code": "recursion-depth-limit", "message": "maxRecDepth"}],
                },
                False,
            ),
            # --- check-unavailable & other inconclusive contradictions ---
            (
                "check_unavailable_frontend_failed",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "check-unavailable", "message": "unavailable"}],
                },
                False,
            ),
            (
                "check_unavailable_with_timeout_stage",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "unreached", "timeout": "failed"},
                    "reasons": [{"code": "check-unavailable", "message": "unavailable"}],
                },
                False,
            ),
            (
                "check_unavailable_with_self_stage",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "unreached", "validation": "unreached", "scope": "unreached", "check-unavailable": "failed"},
                    "reasons": [{"code": "check-unavailable", "message": "unavailable"}],
                },
                False,
            ),
            (
                "inconclusive_unknown_reason",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached"},
                    "reasons": [{"code": "other", "message": "inconclusive"}],
                },
                False,
            ),
            (
                "inconclusive_defective_reason",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "heartbeat-limit": "failed"},
                    "reasons": [{"code": "frontend", "message": "error"}],
                },
                False,
            ),
            (
                "inconclusive_multiple_reasons",
                {
                    "status": "inconclusive",
                    "returncode": 3,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "heartbeat-limit": "failed"},
                    "reasons": [
                        {"code": "heartbeat-limit", "message": "timeout"},
                        {"code": "frontend", "message": "extra"},
                    ],
                },
                False,
            ),
            # --- frontend stage contradictions on defective ---
            (
                "frontend_passed_with_frontend_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
                },
                True,
            ),
            (
                "frontend_passed_with_frontend_and_validation_reasons",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [
                        {"code": "frontend", "message": "this justification's term is not a citation"},
                        {"code": "validation", "message": "the proof does not correspond to its text: this justification's term is not a citation"},
                    ],
                },
                True,
            ),
            (
                "frontend_failed_with_only_validation_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "validation", "message": "the proof does not correspond to its text: this justification's term is not a citation"}],
                },
                True,
            ),
            (
                "frontend_failed_with_empty_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [
                        {"code": "frontend", "message": "parse error"},
                        {"code": "empty", "message": "no declarations to check"},
                    ],
                },
                False,
            ),
            # --- validation stage contradictions on defective ---
            (
                "validation_passed_with_validation_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "passed", "scope": "failed"},
                    "reasons": [
                        {"code": "validation", "message": "the proof does not correspond to its text: mismatch"},
                        {"code": "scope", "message": "out of scope"},
                    ],
                },
                False,
            ),
            (
                "validation_passed_with_prose_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "passed", "scope": "failed"},
                    "reasons": [
                        {"code": "prose", "message": "prose: label in a theorem statement (column 16)"},
                        {"code": "book-required", "message": "missing arta_book"},
                    ],
                },
                False,
            ),
            (
                "validation_failed_with_only_scope_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "failed"},
                    "reasons": [{"code": "scope", "message": "out of scope"}],
                },
                False,
            ),
            (
                "validation_failed_with_only_book_required_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [{"code": "book-required", "message": "missing arta_book"}],
                },
                False,
            ),
            (
                "validation_unchecked_on_defective",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "unchecked", "scope": "failed"},
                    "reasons": [{"code": "scope", "message": "out of scope"}],
                },
                False,
            ),
            # --- scope stage contradictions on defective ---
            (
                "scope_passed_with_scope_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [
                        {"code": "validation", "message": "mismatch"},
                        {"code": "scope", "message": "out of scope"},
                    ],
                },
                False,
            ),
            (
                "scope_passed_with_order_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [
                        {"code": "validation", "message": "mismatch"},
                        {"code": "order", "message": "later result cited"},
                    ],
                },
                False,
            ),
            (
                "scope_passed_with_book_required_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [
                        {"code": "validation", "message": "mismatch"},
                        {"code": "book-required", "message": "missing arta_book"},
                    ],
                },
                False,
            ),
            (
                "scope_failed_without_scope_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "failed"},
                    "reasons": [{"code": "validation", "message": "the proof does not correspond to its text: mismatch"}],
                },
                False,
            ),
            (
                "scope_unreached_without_admission_or_example",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached"},
                    "reasons": [{"code": "validation", "message": "the proof does not correspond to its text: this justification's term is not a citation"}],
                },
                True,
            ),
            (
                "scope_passed_with_admission_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [{"code": "admission", "message": "contains an admission"}],
                },
                False,
            ),
            (
                "scope_passed_with_anonymous_example_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [{"code": "validation", "message": "the check cannot validate an anonymous `example`: write a theorem"}],
                },
                False,
            ),
            (
                "scope_unchecked_without_unchecked_scope_label",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unchecked"},
                    "reasons": [{"code": "validation", "message": "the proof does not correspond to its text: mismatch"}],
                },
                False,
            ),
            (
                "scope_unchecked_with_book_scope_label",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "book",
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unchecked"},
                    "reasons": [{"code": "validation", "message": "the proof does not correspond to its text: mismatch"}],
                },
                False,
            ),
            # --- extra / resource-limit stages and reasons on accepted / defective ---
            (
                "accepted_extra_heartbeat_stage",
                {
                    "status": "accepted",
                    "returncode": 0,
                    "stages": {**BOOK, "heartbeat-limit": "passed"},
                    "reasons": [],
                },
                False,
            ),
            (
                "defective_extra_heartbeat_stage_failed",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "heartbeat-limit": "failed"},
                    "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
                },
                True,
            ),
            (
                "defective_extra_timeout_stage",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "timeout": "passed"},
                    "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
                },
                True,
            ),
            (
                "defective_extra_unknown_stage",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached", "extra": "passed"},
                    "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
                },
                True,
            ),
            (
                "defective_heartbeat_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "heartbeat-limit", "message": "timeout"}],
                },
                False,
            ),
            (
                "defective_unknown_reason",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "unknown", "message": "something"}],
                },
                False,
            ),
            # --- unsupported verdict in author-file validator ---
            (
                "unsupported_author_frontend_failed",
                {
                    "status": "unsupported",
                    "returncode": 2,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "indexed-grammar", "message": "unsupported"}],
                },
                False,
            ),
            (
                "unsupported_author_scope_unchecked",
                {
                    "status": "unsupported",
                    "returncode": 2,
                    "stages": {"frontend": "passed", "validation": "passed", "scope": "unchecked"},
                    "reasons": [{"code": "indexed-grammar", "message": "unsupported"}],
                },
                False,
            ),
            # --- top-level scope and mode field contradictions ---
            (
                "accepted_scope_no_verdict",
                {
                    "status": "accepted",
                    "returncode": 0,
                    "scope": "no verdict",
                    "stages": dict(BOOK),
                    "reasons": [],
                },
                False,
            ),
            (
                "defective_scope_no_verdict",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "no verdict",
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "frontend", "message": "error"}],
                },
                False,
            ),
            (
                "defective_book_required_with_scope_book",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "book",
                    "stages": {"frontend": "passed", "validation": "passed", "scope": "failed"},
                    "reasons": [{"code": "book-required", "message": "missing arta_book"}],
                },
                False,
            ),
            (
                "inconclusive_scope_book",
                dict(row94_base, scope="book"),
                False,
            ),
            (
                "mode_M_in_author_validator",
                dict(acc_rec, mode="M"),
                False,
            ),
        ]
        for label, bad_rec, req_just in contradictory_records:
            with self.subTest(contradiction=label):
                viols = guard.check_record(
                    label,
                    "candidate",
                    bad_rec,
                    require_justification_refusal=req_just,
                )
                self.assertTrue(viols, f"{label}: check_record must refuse contradiction")

        # Positive controls: valid ArtaCli.lean defective shapes must still pass check_record.
        valid_defective_controls: list[tuple[str, dict[str, Any]]] = [
            (
                "frontend_failed_frontend_and_validation",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [
                        {"code": "frontend", "message": "this justification's term is not a citation"},
                        {"code": "validation", "message": "the proof does not correspond to its text: mismatch"},
                    ],
                },
            ),
            (
                "frontend_failed_spelling",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "spelling", "message": "bad symbol"}],
                },
            ),
            (
                "frontend_failed_setup",
                {
                    "status": "defective",
                    "returncode": 1,
                    "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    "reasons": [{"code": "setup", "message": "#eval forbidden"}],
                },
            ),
            (
                "validation_failed_setup_above_book",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "book",
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "passed"},
                    "reasons": [{"code": "setup", "message": "#eval forbidden"}],
                },
            ),
            (
                "validation_failed_admission_scope_unreached",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "book",
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached"},
                    "reasons": [{"code": "admission", "message": "contains an admission"}],
                },
            ),
            (
                "validation_failed_anonymous_example_scope_unreached",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "book",
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unreached"},
                    "reasons": [{"code": "validation", "message": "the check cannot validate an anonymous `example`: write a theorem"}],
                },
            ),
            (
                "validation_and_scope_failed_empty_file",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "scope unchecked",
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "failed"},
                    "reasons": [
                        {"code": "book-required", "message": "missing arta_book"},
                        {"code": "empty", "message": "no declarations to check"},
                    ],
                },
            ),
            (
                "scope_failed_book_required",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "scope unchecked",
                    "stages": {"frontend": "passed", "validation": "passed", "scope": "failed"},
                    "reasons": [{"code": "book-required", "message": "missing arta_book"}],
                },
            ),
            (
                "scope_failed_order",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "book",
                    "stages": {"frontend": "passed", "validation": "passed", "scope": "failed"},
                    "reasons": [{"code": "order", "message": "uses later result"}],
                },
            ),
            (
                "chunk_validation_failed_scope_unchecked",
                {
                    "status": "defective",
                    "returncode": 1,
                    "scope": "chunk, scope unchecked",
                    "stages": {"frontend": "passed", "validation": "failed", "scope": "unchecked"},
                    "reasons": [{"code": "validation", "message": "mismatch"}],
                },
            ),
        ]
        for label, valid_rec in valid_defective_controls:
            with self.subTest(valid_defective=label):
                self.assertEqual(
                    guard.check_record(label, "candidate", valid_rec, require_justification_refusal=False),
                    [],
                )


class ReviewRegressionCaseTests(unittest.TestCase):
    """Every test file of the four reviews of the justification checks, as a regression case at 47e649c,
    with the six pre-existing projection-hole acceptances explicitly pinned as known wrong acceptances
    so the v0.5.0 in-sync soundness round turns them red on purpose."""

    def test_review_evidence_inventory_and_known_wrong_acceptances(self) -> None:
        from scripts import review_regressions as reg

        cases = reg.REVIEW_CASES
        self.assertEqual(len(cases), 59)
        self.assertEqual(len({c["id"] for c in cases}), 59)
        self.assertEqual(sum(1 + len(c["aliases"]) for c in cases), 63)
        self.assertEqual(len(reg.NON_BOOK_DIAGNOSTIC_PROBES), 11)
        self.assertEqual(sum(1 + len(c["aliases"]) for c in cases) + len(reg.NON_BOOK_DIAGNOSTIC_PROBES), 74)

        by_id = {c["id"]: c for c in cases}
        for c in cases:
            self.assertNotEqual(
                (c["v040_status"], c["expected_status"]),
                ("defective", "accepted"),
                f"{c['id']}: default defective -> accepted is forbidden",
            )
            self.assertNotEqual(
                (c["v040_strict_status"], c["expected_strict_status"]),
                ("defective", "accepted"),
                f"{c['id']}: strict defective -> accepted is forbidden",
            )

        expected_kwa = {
            "r4_direct",
            "r4_explicit",
            "r4_add",
            "r4_applied",
            "r4_uncurried",
            "r4_curried",
        }
        self.assertEqual(set(reg.KNOWN_WRONG_ACCEPTANCES.keys()), expected_kwa)
        kwa_from_cases = {
            c["id"] for c in cases if c["verdict_class"] == "known-wrong-acceptance-projection-hole"
        }
        self.assertEqual(kwa_from_cases, expected_kwa)
        for cid in expected_kwa:
            c = by_id[cid]
            self.assertEqual(c["v040_status"], "accepted")
            self.assertEqual(c["expected_status"], "accepted")
            self.assertEqual(c["expected_strict_status"], "accepted")
            # Confirm that fixing the projection hole turns this case red on purpose.
            fixed_rec = {
                "status": "defective",
                "returncode": 1,
                "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                "reasons": [{"code": "frontend", "message": "this justification's term is not a citation"}],
            }
            errs = reg.check_case_verdict(c, fixed_rec, strict=False)
            self.assertTrue(errs, f"{cid}: flipping a known wrong acceptance to defective must fail")
            self.assertTrue(any("KNOWN_WRONG_ACCEPTANCE" in e for e in errs), errs)

        self.assertEqual(
            set(reg.KNOWN_UNFIXED_TIMEOUTS.keys()),
            {c["id"] for c in cases if c["verdict_class"] == "known-unfixed-timeout-r2-f1"},
        )
        self.assertEqual(
            set(reg.APPROVED_STRICTER_REFUSALS.keys()),
            {c["id"] for c in cases if c["verdict_class"] == "approved-stricter-refusal-r683-class-i"},
        )
        self.assertEqual(
            set(reg.APPROVED_TIMEOUT_FIXES.keys()),
            {c["id"] for c in cases if c["verdict_class"] == "approved-timeout-fix"},
        )

    def test_all_four_reviews_book_verdicts(self) -> None:
        from scripts import review_regressions as reg

        rows, errors = reg.run_all_cases(TOOL, max_workers=2)
        self.assertEqual(len(rows), 118)
        self.assertEqual(errors, [], "\n".join(errors))

    def test_citation_refusal_rejects_type_error_and_preserves_prose_checks(self) -> None:
        """The shared reader/validator rejects type errors on citation tests while keeping prose checks."""
        from scripts import review_regressions as reg
        from scripts import test_justification_guard as guard

        self.assertIs(reg.run_checker, guard.run_checker)
        self.assertIs(reg.check_record, guard.check_record)

        by_id = {c["id"]: c for c in reg.REVIEW_CASES}
        lift_at = by_id["r4_lift_at"]
        stated_pair = by_id["r3_stated_pair"]
        r3_explicit = by_id["r3_explicit"]

        # Exact LiftAt.lean type-mismatch refusal, a type error and no refusal of the justification, must FAIL.
        type_err_rec = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [{
                "code": "frontend",
                "message": "Type mismatch\n  True.intro\nhas type\n  True\nbut is expected to have type\n  r",
                "span": {"line": 17, "endLine": 17},
            }],
        }
        for strict in (False, True):
            errs = reg.check_case_verdict(lift_at, type_err_rec, strict=strict)
            self.assertTrue(errs, f"r4_lift_at (strict={strict}): type error must fail citation test")
            self.assertTrue(any("Arta justification refusal" in e for e in errs), errs)

        # Genuine Arta justification refusal still passes r4_lift_at.
        citation_err_rec = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [{
                "code": "frontend",
                "message": "this justification's term is not a citation (`(@(PLift.up (hqr (hpq hp)))).down`)",
                "span": {"line": 17, "endLine": 17},
            }],
        }
        for strict in (False, True):
            self.assertEqual(reg.check_case_verdict(lift_at, citation_err_rec, strict=strict), [])

        # Live reproduction: substituting True.intro in LiftAt.lean produces a frontend type error that must fail.
        mutated_src = lift_at["source"].replace("(@(PLift.up (hqr (hpq hp)))).down", "True.intro", 1)
        self.assertNotEqual(mutated_src, lift_at["source"])
        with tempfile.TemporaryDirectory() as tmp:
            mutated_path = Path(tmp) / "LiftAtTypeError.lean"
            mutated_path.write_text(reg.candidate_spelling(mutated_src, mutated_path.name))
            live_rec = reg.run_check_case(TOOL, mutated_path, strict=False)
        self.assertEqual(live_rec["status"], "defective", live_rec)
        self.assertEqual(live_rec["returncode"], 1, live_rec)
        self.assertEqual([r["code"] for r in live_rec["reasons"]], ["frontend"], live_rec)
        self.assertIn("Type mismatch", live_rec["reasons"][0]["message"])
        live_errs = reg.check_case_verdict(lift_at, live_rec, strict=False)
        self.assertTrue(live_errs, "live LiftAtTypeError must fail check_case_verdict")

        # Pure strict-prose case (r3_stated_pair) keeps distinct prose checking without demanding a citation error.
        prose_only_rec = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [
                {"code": "prose", "message": "prose: label in a theorem statement (column 16)"},
                {"code": "prose", "message": "prose: label in a theorem statement (column 32)"},
            ],
        }
        self.assertEqual(reg.check_case_verdict(stated_pair, prose_only_rec, strict=True), [])
        bad_prose_rec = dict(
            prose_only_rec,
            reasons=[
                {"code": "prose", "message": "Type mismatch"},
                {"code": "prose", "message": "prose: label in a theorem statement (column 32)"},
            ],
        )
        self.assertTrue(reg.check_case_verdict(stated_pair, bad_prose_rec, strict=True))

        # Mixed citation + strict-prose case (r3_explicit) requires both a citation refusal and prose refusals.
        mixed_ok = {
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "reasons": [
                {"code": "frontend", "message": "this justification's term is not a citation"},
                {"code": "prose", "message": "prose: label in a theorem statement (column 16)"},
                {"code": "prose", "message": "prose: label in a theorem statement (column 32)"},
            ],
        }
        self.assertEqual(reg.check_case_verdict(r3_explicit, mixed_ok, strict=True), [])
        mixed_type_err = dict(
            mixed_ok,
            reasons=[
                {"code": "frontend", "message": "Type mismatch\n  True.intro"},
                {"code": "prose", "message": "prose: label in a theorem statement (column 16)"},
                {"code": "prose", "message": "prose: label in a theorem statement (column 32)"},
            ],
        )
        self.assertTrue(reg.check_case_verdict(r3_explicit, mixed_type_err, strict=True))

    def test_runnable_review_diagnostic_probes(self) -> None:
        from scripts import review_regressions as reg

        probes = {
            (p["review"], p["filename"]): p
            for p in reg.NON_BOOK_DIAGNOSTIC_PROBES
            if p["kind"] == "diagnostic-runnable"
        }
        self.assertEqual(
            set(probes.keys()),
            {
                ("R2-47e649c", "Alias.lean"),
                ("R2-47e649c", "ProjectionCount.lean"),
                ("R3-8bb71fd", "Branches.lean"),
            },
        )
        for key, probe in probes.items():
            self.assertIsNotNone(probe["source"], f"{key}: runnable probe must embed source")
            digest = hashlib.sha256(probe["source"].encode("utf-8")).hexdigest()[:16]
            self.assertEqual(digest, probe["sha256_16"], f"{key}: embedded source digest mismatch")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            alias_path = tmp_path / "Alias.lean"
            alias_path.write_text(probes[("R2-47e649c", "Alias.lean")]["source"])
            alias_res = subprocess.run(
                ["lake", "env", "lean", str(alias_path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(alias_res.returncode, 0, alias_res.stderr + alias_res.stdout)
            self.assertIn(
                "indexed = earlier, knownFact? = earlier, book quote = earlier",
                alias_res.stdout,
            )

            proj_path = tmp_path / "ProjectionCount.lean"
            proj_path.write_text(probes[("R2-47e649c", "ProjectionCount.lean")]["source"])
            proj_res = subprocess.run(
                ["lake", "env", "lean", str(proj_path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(proj_res.returncode, 0, proj_res.stderr + proj_res.stdout)
            self.assertIn("permissive=false calls=0  (‹True ↔ True›).mp True.intro", proj_res.stdout)
            self.assertIn("permissive=true calls=0  (‹True ↔ True›).mp True.intro", proj_res.stdout)
            # With a `by` argument, 47e649c still looks the quoted fact up before the proof (red once that is fixed).
            self.assertIn("permissive=false calls=1  (‹True ↔ True›).mp (by exact True.intro)", proj_res.stdout)
            self.assertIn("permissive=true calls=1  (‹True ↔ True›).mp (by exact True.intro)", proj_res.stdout)

            branches_path = tmp_path / "Branches.lean"
            branches_path.write_text(probes[("R3-8bb71fd", "Branches.lean")]["source"])
            branches_res = subprocess.run(
                ["lake", "env", "lean", str(branches_path)],
                cwd=CHECKER,
                text=True,
                capture_output=True,
                timeout=300,
            )
            self.assertEqual(branches_res.returncode, 0, branches_res.stderr + branches_res.stdout)
            branches_lines = [line.strip() for line in branches_res.stdout.splitlines() if line.strip()]
            # Assert all five measured observations for Branches.lean at 47e649c.
            for expected_line in (
                "permissive=false calls=1 classifiedAsSplit=true (‹PairProp True True›).route (fun h ↦ h) (fun h ↦ h)",
                "permissive=true calls=1 classifiedAsSplit=true (‹PairProp True True›).route (fun h ↦ h) (fun h ↦ h)",
                "permissive=false calls=1 classifiedAsSplit=true (id ‹PairProp True True›).route (fun h ↦ h) (fun h ↦ h)",
                "permissive=true calls=1 classifiedAsSplit=true (id ‹PairProp True True›).route (fun h ↦ h) (fun h ↦ h)",
                "positive control, real quotation calls=1",
            ):
                self.assertIn(expected_line, branches_lines, branches_res.stdout)

    def test_scope_cache_case_b_reducible_class_field_pins(self) -> None:
        """Pin Case B's four standalone runs (backward.whnf.reducibleClassField leak in scopeCache)."""
        from scripts import review_regressions as reg

        cases = reg.SCOPE_CACHE_CASE_B_CASES
        self.assertEqual(len(cases), 4)
        by_id = {c["id"]: c for c in cases}
        self.assertEqual(
            set(by_id.keys()),
            {
                "scope_cache_b_same_true",
                "scope_cache_b_warm_true",
                "scope_cache_b_same_false",
                "scope_cache_b_warm_false",
            },
        )
        self.assertEqual(
            set(reg.KNOWN_SCOPE_CACHE_CASE_B_PINS.keys()),
            {"scope_cache_b_warm_true", "scope_cache_b_warm_false"},
        )

        # Confirm that fixing Case B turns both mismatched pins red on purpose.
        fixed_warm_true = {
            "mode": "F",
            "scope": "book",
            "status": "accepted",
            "returncode": 0,
            "stages": BOOK,
            "qualifications": [
                "  FieldCheck.use_pick: uses chunk theorems Arta.Almanac.FieldFixture.usePick",
                "  FieldCheck.use_pick: rests on class field pattern (ArtaReader.Almanac.FieldFixture)",
            ],
            "reasons": [],
        }
        errs_wt = reg.check_scope_cache_case_b_verdict(by_id["scope_cache_b_warm_true"], fixed_warm_true)
        self.assertTrue(errs_wt, "flipping scope_cache_b_warm_true to fresh accepted must fail")
        self.assertTrue(any("KNOWN_SCOPE_CACHE_CASE_B_PIN" in e for e in errs_wt), errs_wt)

        fixed_warm_false = {
            "mode": "F",
            "scope": "book",
            "status": "defective",
            "returncode": 1,
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "qualifications": [],
            "reasons": [
                {
                    "code": "frontend",
                    "message": "the justification uses `FieldData.instUsesPick`, data that holds proofs from `FieldData`, which is neither a ArtaReader book nor a chunk",
                },
                {
                    "code": "scope",
                    "message": "`FieldCheck.use_pick` uses `FieldData.instUsesPick`, data that holds proofs from `FieldData`, which is neither a ArtaReader book nor a chunk",
                },
            ],
        }
        errs_wf = reg.check_scope_cache_case_b_verdict(by_id["scope_cache_b_warm_false"], fixed_warm_false)
        self.assertTrue(errs_wf, "flipping scope_cache_b_warm_false to fresh defective must fail")
        self.assertTrue(any("KNOWN_SCOPE_CACHE_CASE_B_PIN" in e for e in errs_wf), errs_wf)

        rows, errors = reg.run_scope_cache_case_b(TOOL)
        self.assertEqual(len(rows), 4)
        self.assertEqual(errors, [], "\n".join(errors))
        self.assertEqual(
            [(r["id"], r["status"]) for r in rows],
            [
                ("scope_cache_b_same_true", "accepted"),
                ("scope_cache_b_warm_true", "defective"),
                ("scope_cache_b_same_false", "defective"),
                ("scope_cache_b_warm_false", "accepted"),
            ],
        )

    def test_scope_cache_case_a_import_collision_pins(self) -> None:
        """Pin Case A's two same-process _stdin orders through the RunSolo test driver."""
        from scripts import review_regressions as reg

        orders = reg.SCOPE_CACHE_CASE_A_ORDERS
        self.assertEqual(len(orders), 2)
        by_id = {o["id"]: o for o in orders}
        self.assertEqual(
            set(by_id.keys()),
            {"scope_cache_a_yes_then_no", "scope_cache_a_no_then_yes"},
        )
        self.assertEqual(
            set(reg.KNOWN_SCOPE_CACHE_CASE_A_PINS.keys()),
            {"scope_cache_a_yes_then_no", "scope_cache_a_no_then_yes"},
        )

        # Confirm that fixing Case A turns both same-process order pins red on purpose.
        yes_accepted = {
            "schemaVersion": 1,
            "mode": "F",
            "scope": "book",
            "target": "/tmp/Yes.lean",
            "status": "accepted",
            "stages": BOOK,
            "qualifications": [
                "  BoxCheck.use_box: uses chunk theorems Arta.Almanac.BoxBase.useBox",
                "  BoxCheck.use_box: rests on wanted box (ArtaReader.Almanac.BoxYes)",
            ],
            "reasons": [],
        }
        no_defective = {
            "schemaVersion": 1,
            "mode": "F",
            "scope": "book",
            "target": "/tmp/No.lean",
            "status": "defective",
            "stages": {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            "qualifications": [],
            "reasons": [
                {
                    "code": "frontend",
                    "message": "the justification uses `BoxData.wanted`, data that holds proofs from `BoxData`, which is neither a ArtaReader book nor a chunk",
                },
                {
                    "code": "scope",
                    "message": "`BoxCheck.use_box` uses `BoxData.wanted`, data that holds proofs from `BoxData`, which is neither a ArtaReader book nor a chunk",
                },
            ],
        }
        errs_yn = reg.check_scope_cache_case_a_order(
            by_id["scope_cache_a_yes_then_no"],
            [yes_accepted, no_defective],
        )
        self.assertTrue(errs_yn, "flipping Yes->No second book to fresh defective must fail")
        self.assertTrue(any("KNOWN_SCOPE_CACHE_CASE_A_PIN" in e for e in errs_yn), errs_yn)

        errs_ny = reg.check_scope_cache_case_a_order(
            by_id["scope_cache_a_no_then_yes"],
            [no_defective, yes_accepted],
        )
        self.assertTrue(errs_ny, "flipping No->Yes second book to fresh accepted must fail")
        self.assertTrue(any("KNOWN_SCOPE_CACHE_CASE_A_PIN" in e for e in errs_ny), errs_ny)

        rows, errors = reg.run_scope_cache_case_a(CHECKER)
        self.assertEqual(len(rows), 2)
        self.assertEqual(errors, [], "\n".join(errors))
        self.assertEqual(
            [(r["id"], r["statuses"]) for r in rows],
            [
                ("scope_cache_a_yes_then_no", ("accepted", "accepted")),
                ("scope_cache_a_no_then_yes", ("defective", "defective")),
            ],
        )


if __name__ == "__main__":
    unittest.main()
