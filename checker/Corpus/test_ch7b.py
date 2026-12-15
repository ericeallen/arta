"""Check both endings of Axler 7B after building arta-lean and its chapter imports."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

CHECKER = Path(__file__).resolve().parents[1]
CHAPTER = CHECKER / "Corpus/Axler/Ch7B.lean"
THEOREM = "selfAdjoint_minimal_has_no_quadratic_factor"


class DegreeContradiction(unittest.TestCase):
    def test_book_scope(self) -> None:
        # Automatic contradiction can prove the goal using facts outside the book.
        # Keep the same imports, local context and proof prefix in both runs.
        original = CHAPTER.read_text()
        ending = "  But m + 2 ≰ m, a contradiction\n    := by omega"
        with tempfile.TemporaryDirectory() as directory:
            changed = Path(directory) / CHAPTER.name
            for path, expected in ((CHAPTER, 0), (changed, 1)):
                if path == changed:
                    self.assertEqual(original.count(ending), 1)
                    path.write_text(original.replace(ending, "  This is a contradiction"))
                result = subprocess.run(
                    ["./arta-lean", "check", path, "--json"],
                    cwd=CHECKER, check=False, text=True, capture_output=True, timeout=900,
                )
                self.assertEqual(result.returncode, expected, result.stderr + result.stdout)
                record = json.loads(result.stdout)
                self.assertEqual(record["scope"], "book")
                self.assertEqual(record["stages"]["frontend"], "passed")
                self.assertEqual(record["stages"]["validation"], "passed")
                self.assertEqual(record["stages"]["scope"], "failed" if expected else "passed")
                if expected:
                    self.assertEqual(record["status"], "defective")
                    reasons = record["reasons"]
                    self.assertTrue(reasons)
                    for reason in reasons:
                        self.assertEqual(reason["code"], "scope")
                        self.assertIn(THEOREM, reason["message"])
                else:
                    self.assertEqual(record["status"], "accepted")
                    self.assertEqual(record["reasons"], [])
