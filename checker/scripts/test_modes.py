"""Run from checker/ after lake build.

To replay the original readers, copy just this test, starters/ and fixtures/
into a checkout at REFERENCE. Only that commit uses the old CLI contract.
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import tempfile
import unittest

from ArtaCore.Examples.release_bundles import ROOT

REFERENCE = "06200bbf17bd88088cc8c2ebcceaf4aab6ffb2b1"
FIRST = ROOT / "starters/First.lean"
FORMS = ROOT / "fixtures/Forms.lean"
DRAFT = ROOT / "fixtures/Draft.lean"
WLOG = ROOT / "fixtures/Wlog.lean"
HEADING = ROOT / "starters/zero_smul.arta"
PROOF = ROOT / "manuscripts/zero_smul/proof.arta.lean"
CHAPTER = ROOT / "Corpus/Axler/Ch1B.lean"
TARGET = "Corpus.Axler.zero_smul"


def require_fresh_build() -> str:
    """Check the installed readers and return the revision whose CLI to expect."""
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True, timeout=30).strip()
    print(f"Checking build freshness at {head}", flush=True)
    build = subprocess.run(["lake", "build", "--no-build"], cwd=ROOT, timeout=900)
    if build.returncode:
        raise RuntimeError(f"Lake freshness check exited {build.returncode}. Run lake build before testing.")
    return head


def replace_heading_line(source: str, old: str, new: str) -> str:
    """Replace the one heading line `old` (ending in its newline) and leave every proof unchanged.

    Without a statement period, a heading line is a prefix of the proof line that restates it
    (`  Then n = n` and `  Then n = n, as desired`), so the anchor runs through the newline and
    must match exactly once, before the `Proof` that follows it.
    """
    if not old.endswith("\n") or source.count(old) != 1:
        raise AssertionError(f"expected one heading line {old!r}, found {source.count(old)}")
    at = source.index(old)
    proof = source.index("\nProof\n", at)
    changed = source.replace(old, new)
    if changed[proof + len(new) - len(old):] != source[proof:]:
        raise AssertionError(f"replacing {old!r} changed a proof")
    return changed


def self_use() -> str:
    # Production sees all constants. Only the independent core check excludes
    # the target. Apply it at its own goal, with no intervening facts to use.
    return HEADING.read_text() + "  Let v ∈ V\n  Then 0 • v = 0, as desired\n    := zero_smul v\n"


class Modes(unittest.TestCase):
    reference: bool

    @classmethod
    def setUpClass(cls) -> None:
        cls.reference = require_fresh_build() == REFERENCE

    def verdict(self, expected: int, *args: str | Path) -> subprocess.CompletedProcess[str]:
        print(*args, flush=True)
        result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=900)
        self.assertEqual(result.returncode, expected, f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}")
        return result

    def author(self, expected: int, path: Path, *flags: str) -> str:
        if self.reference:
            return self.verdict(expected, "lake", "env", ".lake/build/bin/arta", "check", path, *flags).stderr
        result = self.verdict(expected, "./arta-lean", "check", path, *flags)
        self.assertIn("cooperative", result.stderr)
        return result.stdout

    def indexed_failure(self, path: Path, target: str, stage: str, reason: str) -> None:
        result = self.verdict(1, "./arta-check", path, target)
        diagnostic = result.stdout if self.reference else result.stderr
        marker = f"failed during {stage}:"
        self.assertIn(marker, diagnostic)
        self.assertIn(reason, diagnostic.partition(marker)[2].partition("\n")[0])

    def changed(self, original: Path, old: str, new: str) -> str:
        source = original.read_text()
        self.assertEqual(source.count(old), 1)
        print(f"{original.name}: {old!r} → {new!r}", flush=True)
        return source.replace(old, new)

    def test_indexed(self) -> None:
        proof = PROOF.read_text()
        self.assertEqual(HEADING.read_text(), proof.partition("Proof\n")[0] + "Proof\n")
        self.assertIn(f"Accepted {TARGET}. The heading, kernel, independent artifact and surface checks passed.",
                      self.verdict(0, "./arta-check", PROOF, TARGET).stdout)
        self.indexed_failure(ROOT / "fixtures/ChangedHeading.arta", TARGET, "parse",
                             "parsed heading differs from the frozen theorem type")
        self.indexed_failure(PROOF, "scalar_neg_smul", "parse", "heading states 0 parameters")
        unknown = self.verdict(1, "./arta-check", PROOF, "unregistered")
        self.assertIn("outside this release's checked corpus: unregistered.", unknown.stderr)

    def test_indexed_mutations(self) -> None:
        bad_heading = "heading parse: <Arta heading>:1:0: expected"
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "proof.arta"
            with self.subTest(change="target self-use"):
                path.write_text(self_use())
                self.indexed_failure(path, TARGET, "independent core check",
                                     "raw: identifier outside current signature: zero_smul")
            for old, new, stage, reason in (
                ("Hence 0 = 0 • v", "Hence 0 = 1 • v", "produce", "Show states a different goal"),
                ("Theorem", "import ArtaReader\nTheorem", "parse", bad_heading),
                ("Theorem", "namespace Extra\nTheorem", "parse", bad_heading),
                (":= this", ":= by exact this", "produce", "raw: tactic blocks are forbidden"),
            ):
                with self.subTest(change=new):
                    path.write_text(self.changed(PROOF, old, new))
                    self.indexed_failure(path, TARGET, stage, reason)

    def test_author(self) -> None:
        # Replay the chapter with its tactic sequences, including the same step as 1.30.
        shared = "VectorSpace.distributivity_over_scalars 0 0 v"
        for path in (PROOF, CHAPTER):
            self.assertIn(shared, path.read_text())
        refusal = self.author(1, DRAFT)
        wording = "says that its scope is not checked" if self.reference else "labels the draft scope unchecked"
        self.assertRegex(refusal, rf"line 1: .*declare `arta_book`.*which {wording}")
        for path, detail, draft in (
            (FIRST, "1 sentence justified", False),
            (FORMS, "Cited.Basics.theorem_1", False),
            (CHAPTER, TARGET, False),
            (DRAFT, "1 sentence justified", True),
            (WLOG, "2 sentences justified", True),
        ):
            with self.subTest(path=path):
                message = self.author(0, path, "--not-a-book") if draft else self.author(0, path)
                verdict = ": passes:" if self.reference else ": accepted —"
                self.assertIn(f"{path}{verdict}", message)
                self.assertIn("standard axioms only", message)
                self.assertIn(detail, message)
                self.assertNotIn("passes with opt-outs", message)
                if self.reference and draft:
                    self.assertIn("not a book, scope not checked;", message)
                if not self.reference:
                    scope = "scope unchecked" if draft else "book"
                    self.assertIn(f"Arta Lean · author file · {scope}", message.splitlines())
                if not draft:
                    self.assertNotIn("scope not checked", message)
                    self.assertNotIn("scope unchecked", message)

    def test_author_refusals(self) -> None:
        # Make one edit at a time so an earlier error cannot mask a later acceptance.
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Changed.lean"
            with self.subTest(change="bad argument to cited theorem"):
                path.write_text(self.changed(FORMS, "identity n", "identity 0"))
                diagnostic = self.author(1, path)
                if self.reference:
                    # The reference discarded the cited instance after recovery from this error.
                    self.assertIn("unexpected internal error: failed to synthesize instance of type class "
                                  "Cited.Basics.theorem_1", " ".join(diagnostic.split()))
                else:
                    self.assertIn(f"{path}: defective —", diagnostic)
                    self.assertIn("line 17: Type mismatch\n  identity 0\nhas type\n  0 = 0\n"
                                  "but is expected to have type\n  n = n", diagnostic)
                    self.assertNotIn("unexpected internal error", diagnostic)

            # The original axiom report names the declaration without a line.
            axiom = "FirstBook.extra depends on nonstandard axioms"
            for original, old, new, diagnostic in (
                (FIRST, ":= rfl", ":= True.intro", "line 12: Type mismatch\n  True.intro"),
                (FIRST, "Then n = n,", "By missing, n = n,", "line 11: no result or hypothesis is named `missing`"),
                (FIRST, "Theorem reflexive", "axiom extra : False\n\nTheorem reflexive",
                 axiom if self.reference else f"line 7: {axiom}"),
                (FIRST, "  Then n = n, as desired\n    :=", "  Then n = n, as desired :=",
                 "line 11: `:=` does not begin its own line"),
                (FIRST, "Theorem reflexive", "Theorem reflexive (cited: Basics, Theorem 1)",
                 "line 10: a cited result has no proof"),
                (FORMS, "source Examples", "source 42", "line 6: unexpected token; expected identifier"),
                (FORMS, "Init.Data.List", "Mathlib", "line 6: a book does not transcribe Mathlib"),
                (FORMS, "ArtaReader.Almanac.LeanLibrary.Nat", "Mathlib.Data.Nat.Notation",
                 "line 6: this book imports `Mathlib.Data.Nat.Notation`, which is neither a ArtaReader book nor a chunk"),
                (FORMS, "Case m + 1", "Case 0", "line 27: this case names none of the rules open here: succ"),
                (FORMS, "a, b, c ∈", "a, b, 0 ∈", "line 51: unexpected token; expected identifier"),
                (FORMS, "Then a = a ∧ b = b\n", "Then a = a /\\ b = b\n",
                 r"line 33: `/\` is refused: Arta text writes each symbol one way"),
                (FORMS, "Similarly, b = b", "Similarly, a = a", "line 38: this replay changes nothing"),
                (FORMS, "Take 1, 1", "Take 1, 1, 1", "line 45: `Take` supplies 3 witnesses, but after 2"),
                (FORMS, "Nat.one_pos", "rfl", "line 46: Type mismatch\n  rfl"),
                (FORMS, "Take 1, 1", "Take 0, 0", "line 46: Type mismatch\n  Nat.one_pos"),
                (FORMS, "Because a = b", "Because a = c", "line 55: Because gives\n  a = c"),
                (FORMS, "Since b = c", "Since a = c", "line 57: Since gives\n  a = c"),
                (FORMS, "congrArg Nat.succ this", "rfl", "line 68: Type mismatch\n  rfl"),
                (WLOG, "Nat.eq_zero_of_not_pos this", "rfl", "line 11: Application type mismatch: The argument\n  rfl"),
                (WLOG, "by exact this", "by exact rfl", "line 13: Type mismatch\n  rfl"),
                (CHAPTER, "Throughout, let V", "Throughout, let W", "line 32: Unknown identifier `V`"),
                (CHAPTER, "rw [this]; exact inverse_equation v", "rw [this]; exact rfl",
                 "line 100: Type mismatch\n  rfl"),
            ):
                with self.subTest(change=(old, new)):
                    path.write_text(self.changed(original, old, new))
                    flags = ["--not-a-book"] if original == WLOG else []
                    self.assertIn(diagnostic, self.author(1, path, *flags))


if __name__ == "__main__":
    unittest.main()
