"""Standing check: each place where the checker catches an error without a look at it has its row in
`caught-errors.tsv`.

Lean gives up a search at a limit with an error, and `catch _` goes on as if the search had said no. Then the
checker can accept a text that it did not finish checking. The table says of each such place, by its
declaration, what a limit does there. A new `catch _` fails here until somebody has asked that of it, and has
either mended it or placed it. A mended place has to throw again what says that there is no answer
(`Arta.Unanswered`, ArtaReader/Budget.lean).
"""
from __future__ import annotations

from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
import re
import sys
import unittest

CHECKER = Path(__file__).resolve().parents[1]
if str(CHECKER) not in sys.path:
    sys.path.insert(0, str(CHECKER))

from scripts.lean_headers import code_text, declaration_at, declaration_lines  # noqa: E402
from scripts.test_text_readings import OWN_TEXTS  # noqa: E402

TABLE = CHECKER / "caught-errors.tsv"
# Where the modules are on which a verdict rests, beside those in checker/ itself.
DIRECTORIES = ("ArtaReader", "ArtaCli", "ArtaCore", "ArtaRender", "correspondence/ArtaSemantics")
# `catch _` in each spelling that Lean has: in parentheses, with a type, or with a name that says it is not used, of
# which Lean gives no warning. A `catch` by alternatives counts whatever they are, since a later one can be `_`.
CAUGHT = re.compile(r"\bcatch\b\s*(?:\||(?:\(\s*)?_[\w']*\s*(?::[^=>\n]+)?\)?\s*=>)")
PASSED_ON = re.compile(r"\bUnanswered\.(?:rethrow|trial\?|ofMessage\?)")


class Placement(Enum):
    """What a limit does where an error is caught."""
    REFUSES = "refuses"
    NONE = "none"
    MENDED = "mended"


@dataclass(frozen=True)
class Place:
    """A declaration of a file, relative to checker/."""
    file: str
    declaration: str

    def __str__(self) -> str:
        return f"{self.file}: {self.declaration}"


@dataclass(frozen=True)
class Row:
    place: Place
    count: int
    placement: Placement


def read_table(text: str) -> tuple[Row, ...]:
    """The rows of the table. A row that lacks a part, or has a placement of its own, is an error."""
    rows: list[Row] = []
    for line in text.splitlines():
        if line.startswith("#"):
            continue
        file, declaration, count, placement, effect = line.split("\t")
        if not effect.strip():
            raise ValueError(f"{file}: {declaration}: the row does not say what a limit does")
        rows.append(Row(Place(file, declaration), int(count), Placement(placement)))
    return tuple(rows)


def places(file: str, source: str, pattern: re.Pattern[str]) -> Counter[Place]:
    """How often each declaration of the Lean text `source` has `pattern`, comments and strings aside."""
    code, lines = code_text(source), declaration_lines(source)
    found: Counter[Place] = Counter()
    for match in pattern.finditer(code):
        line = code.count("\n", 0, match.start())
        above = (declaration_at(lines, i) for i in range(line, -1, -1))
        declaration = next((d.name for d in above if d is not None), "")
        found[Place(file, declaration)] += 1
    return found


def in_checker(pattern: re.Pattern[str]) -> Counter[Place]:
    """`places` of every module on which a verdict rests, controls and tests left out."""
    files = [*CHECKER.glob("*.lean"),
             *(path for directory in DIRECTORIES for path in (CHECKER / directory).rglob("*.lean"))]
    found: Counter[Place] = Counter()
    for path in files:
        file = path.relative_to(CHECKER).as_posix()
        if not OWN_TEXTS.search(file):
            found.update(places(file, path.read_text(encoding="utf-8"), pattern))
    return found


def counted(rows: Iterable[Row]) -> Counter[Place]:
    found: Counter[Place] = Counter()
    for row in rows:
        found[row.place] += row.count
    return found


class CaughtErrors(unittest.TestCase):
    maxDiff = None

    def setUp(self) -> None:
        self.rows = read_table(TABLE.read_text(encoding="utf-8"))

    def test_every_caught_error_has_its_row(self) -> None:
        found = in_checker(CAUGHT)
        listed = counted(row for row in self.rows if row.placement is not Placement.MENDED)
        self.assertEqual([], sorted(
            f"{place}: {found[place]} of `catch _`, {listed[place]} listed"
            for place in found.keys() | listed.keys() if found[place] != listed[place]),
            f"say in {TABLE.name} what a limit does there; where it can lead to acceptance, throw it "
            "again with Unanswered.rethrow, and add a control to ArtaReader/LimitControls.lean")

    def test_each_mended_place_throws_again_what_is_no_answer(self) -> None:
        found = in_checker(PASSED_ON)
        listed = counted(row for row in self.rows if row.placement is Placement.MENDED)
        self.assertNotEqual({}, listed)
        self.assertEqual([], sorted(f"{place}: {listed[place]} mended, but {found[place]} throw it again"
                                    for place in listed if found[place] < listed[place]))

    def test_a_place_is_counted_by_its_declaration(self) -> None:
        source = ('def first : MetaM Bool := do\n  try a catch _ => pure false -- try b catch _ => c\n'
                  '/-- `catch _` -/\nprivate partial def second := do\n  try a\n  catch\n    _ => log "catch _"\n'
                  '  try a catch error => throw error\n  try a catch _ : IO.Error => b\n')
        self.assertEqual({Place("F.lean", "first"): 1, Place("F.lean", "second"): 2},
                         places("F.lean", source, CAUGHT))

    def test_each_spelling_counts(self) -> None:
        def counted_in(caught: str) -> Counter[Place]:
            return places("F.lean", f"def f := do\n  try a catch {caught} => b\n", CAUGHT)
        for unread in ("_", "\n    _", "(_)", "( _ )", "_error", "_e'", "_ : IO.Error", "(_ : IO.Error)", "| _",
                       "\n    | _", "| .error _ why => a\n    | _"):
            with self.subTest(unread):
                self.assertEqual({Place("F.lean", "f"): 1}, counted_in(unread))
        for read in ("error", "(error)", "error : IO.Error", "e_"):
            with self.subTest(read):
                self.assertEqual({}, counted_in(read))

    def test_a_row_has_every_part(self) -> None:
        good = "F.lean\tf\t1\trefuses\ta text is refused"
        self.assertEqual((Row(Place("F.lean", "f"), 1, Placement.REFUSES),), read_table(f"# File\n{good}\n"))
        for bad in ("F.lean\tf\t1\trefuses", "F.lean\tf\t1\trefuses\t", "F.lean\tf\tone\tnone\twhy",
                    "F.lean\tf\t1\taccepts\twhy"):
            with self.subTest(bad), self.assertRaises(ValueError):
                read_table(bad)


if __name__ == "__main__":
    unittest.main()
