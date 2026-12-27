"""Bound what finding one certificate of Axler 5E costs, after building arta-lean and Axler 5D."""
import json
import tempfile
import unittest
from pathlib import Path

from ArtaCore.processes import run

CHECKER = Path(__file__).resolve().parents[1]
CHAPTER = CHECKER / "Corpus/Axler/Ch5E.lean"
THEOREM = "triangular_after_adjoining"


def theorem(chapter: str, name: str) -> str:
    """One theorem of the chapter, from its heading up to the next one."""
    start = chapter.index(f"\nTheorem {name} ")
    return chapter[start:chapter.index("\nTheorem ", start + 1)]


class SearchCost(unittest.TestCase):
    def test_reasons_with_an_unnamed_variable(self) -> None:
        # Five reasons hold `fun _`, whose variable Lean names anew each time it reads it. So each of
        # those sentences can be read in several ways, and each way asks for the same rest of the proof.
        chapter = CHAPTER.read_text()
        text = "\n".join((
            chapter[:chapter.index("section ")],
            "Throughout, let V be a vector space over F",
            theorem(chapter, "initial_span_append"),
            theorem(chapter, THEOREM),
            "end Corpus.Axler\n",
        ))
        with tempfile.TemporaryDirectory() as directory:
            excerpt = Path(directory) / CHAPTER.name
            excerpt.write_text(text)
            result = run(
                ["./arta-lean", "dev", "certify", "--json", excerpt],
                cwd=CHECKER, check=False, text=True, capture_output=True,
            )
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        rows = {record["name"]: record["rows_tried"]
                for record in map(json.loads, result.stdout.splitlines()) if record["kind"] == "theorem"}
        self.assertLess(rows[f"Corpus.Axler.{THEOREM}"], 1000)
