"""Controls for Arta Lean v0.4.3: what `dev scope` hands the process that judges a book, and what
it takes back; which books it selects; and what its report says of them.

The parent hands a child one book's name and takes back one record. The record says which module
the child judged and whether it is a book there, and the parent counts the refusals it lists.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_scope_verdict
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from unicodedata import normalize
import unittest
from unittest import mock

from scripts.test_external_chunks import (
    _compile_module,
    _parse_json_lines,
    _run_lean,
    _run_tool,
    _unseen_by_the_build,
)
from scripts.test_scope_alone import ScopeRun, Workspace, _external_chunk, _refl_book

LOGIC = "ArtaReader.Almanac.Logic"


def _at(value: object, *path: str) -> object:
    """What `value`, a JSON object, holds at `path`."""
    for key in path:
        value = _fields(value)[key]
    return value


def _fields(value: object) -> dict[str, object]:
    """`value`, which must be a JSON object."""
    assert isinstance(value, dict), value
    return value


def _items(value: object) -> list[object]:
    """`value`, which must be a JSON array."""
    assert isinstance(value, list), value
    return value


def _altered(record: object, **parts: object) -> object:
    """The record of a judged book with `parts` in place of the same parts of its verdict."""
    verdict = {**_fields(_at(record, "judged", "verdict")), **parts}
    return {"judged": {**_fields(_at(record, "judged")), "verdict": verdict}}


def _refused_book(namespace: str) -> str:
    """A book with one refusal: it cites a theorem of Lean's library that no import provides."""
    return f"""import ArtaReader
namespace {namespace}
arta_book
Lemma swapped
  0 + 1 = 1 + 0
Proof
  Then 0 + 1 = 1 + 0, as desired
    := Nat.add_comm 0 1
end {namespace}
"""


def _book_transcribing(name: str, library: str) -> str:
    """An accepted book that imports the ordinary module `library`."""
    book = _refl_book(name, library, "0")
    return book.replace("arta_book\n", f"arta_book transcribing {library}\n")


def _book_citing(name: str, modules: tuple[str, ...], theorem: str) -> str:
    """A book that cites `theorem` for `0 + 1 = 1 + 0`, and imports `modules` in their order."""
    book = _refused_book(name).replace("Nat.add_comm 0 1", theorem)
    imports = "".join(f"import {module}\n" for module in ("ArtaReader", *modules))
    return book.replace("import ArtaReader\n", imports)


def _early(namespace: str) -> str:
    """A book with a theorem above its `arta_book`: setup, which no book may cite as a result."""
    return _unseen_by_the_build(f"""import ArtaReader
namespace {namespace}
theorem early : 0 + 1 = 1 + 0 := rfl
arta_book
end {namespace}
""")


def _provenance_check(name: str, module: str, loaded: str | None = None) -> str:
    """A module whose initializer registers a check that refuses `module`, if `loaded` is loaded."""
    found = (
        f"#[{{ module := `{module}, origin := .forbiddenExternalRoot `{module}, "
        f'message := "leaked" }}]'
    )
    body = (
        found
        if loaded is None
        else f"if env.header.moduleNames.contains `{loaded} then {found} else #[]"
    )
    env = "_" if loaded is None else "env"
    return f"""import ArtaReader.Libraries
open Arta.Prerequisites
initialize registerProvenanceCheck `{name} fun {env} _ =>
  {body}
"""


# In the process that judges a book, writes SCOPE_RECORD to the pipe its record goes to and ends, with the exit code
# SCOPE_EXIT, or with 0.
SPEAKER = """import Lean
initialize do
  if (← IO.getEnv "SCOPE_RECORD").isSome then
    let child ← IO.Process.spawn { cmd := "printenv", args := #["SCOPE_RECORD"] }
    discard child.wait
    let code? := (← IO.getEnv "SCOPE_EXIT").bind (·.toNat?)
    IO.Process.exit (code?.getD 0).toUInt8
"""


# Writes the module `Pieces`, which imports `Pieces/3.lean` and `Pieces/«3».lean`. Lean's syntax
# cannot write the second import, since a name in guillemets cannot hold one.
IMPORT_BOTH_PIECES = """import Lean
open Lean
#eval show IO Unit from do
  let both := #["3", "«3»"].map fun piece => { module := .str `Pieces piece : Import }
  writeModule ((← importModules both {}).setMainModule `Pieces) OLEAN
"""


# Names whose components Lean prints without marks, prints alike, or cannot read back, first alone
# and then at random. The rule: the process that judges a book is asked for that book, with the
# assumed modules in order, and a record names the module that it was written for.
NAME_CONTROLS = """import ArtaMain
import Plausible
open Lean Plausible ArtaCli ArtaCli.CommandLine

def reachesItsCheck (book : Name) (assumed : Array Name) : Bool :=
  match judgeArguments book assumed with
  | .error _ => false
  | .ok args => match parse args.toList "." with
    | .ok (.run (.scopeAlone book' assumed') _) => book' == book && assumed' == assumed
    | _ => false

def namedInItsRecord (book : Name) : Bool :=
  let verdict := {
    provenance := #[], externalChunks := #[], isTranscription := false, entries := #[]
    declarations := 1 }
  let record := (toJson (BookRecord.judged { name := book } verdict)).compress
  (BookRecord.verdictOn book (fun _ => false) record).isOk &&
    !(BookRecord.verdictOn (book.str "Other") (fun _ => false) record).isOk

def components : Array String := #["Units", "A", "Units.A", "#Chapter", "?m", "_inaccessible",
  "_", "", "0", "3", "00", "x41", "u0041", "«a»", "a»b", "«", "a,b", "--json", "a b", "é", "𝔸",
  "\\n"]

/-- A name as its components, the last first. -/
inductive Spelled where
  | root
  | text (parent : Spelled) (component : String)
  | number (parent : Spelled) (n : Nat)
  deriving Repr

def Spelled.name : Spelled → Name
  | .root => .anonymous
  | .text parent component => .str parent.name component
  | .number parent n => .num parent.name n

def Spelled.smaller : Spelled → List Spelled
  | .root => []
  | .text parent component => parent :: parent.smaller.map (.text · component)
  | .number parent n => parent :: parent.smaller.map (.number · n)

def Spelled.generate : Nat → Gen Spelled
  | 0 => return .root
  | size + 1 => do
    let parent ← Spelled.generate size
    if (← Gen.choose Nat 0 4 (by decide)).val == 0 then
      return .number parent (← Gen.choose Nat 0 12 (by decide)).val
    let index ← Gen.choose Nat 0 (components.size - 1) (by decide)
    return .text parent components[index.val]!

-- The anonymous name is no module's.
instance : Shrinkable Spelled := ⟨fun name => name.smaller.filter fun n => !(n matches .root)⟩
instance : Arbitrary Spelled :=
  ⟨do Spelled.generate (← Gen.choose Nat 1 4 (by decide)).val⟩

#eval show IO Unit from do
  for book in components.map (.str .anonymous ·) ++ #[
      .str (.str (.str .anonymous "Volumes") "Units.A") "_inaccessible",
      .str (.str (.str (.str .anonymous "Volumes") "Units") "A") "_inaccessible",
      .num `Book 3, .str `Book "3", .num (.str `Book "_") 0, .str (.num `Book 1) "00"] do
    unless reachesItsCheck book #[book, `Book] && namedInItsRecord book do
      throw <| IO.userError s!"lost: {repr book}"

#eval Testable.check (cfg := { numInst := 5000, randomSeed := some 786 })
  (∀ book first second : Spelled,
    reachesItsCheck book.name #[first.name, second.name] && namedInItsRecord book.name)
"""

# A process that ends, one that never writes, and one that closes its output and does not end.
BOUND_CONTROLS = """import ArtaCli
open ArtaCli

def sh (script : String) : IO.Process.SpawnArgs := { cmd := "sh", args := #["-c", script] }

#eval show IO Unit from do
  unless (← outputWithin 60000 (sh "printf record; exit 3")) == some (3, "record") do
    throw <| IO.userError "a process that ended lost its output or its exit code"
  for script in ["echo $$ > PID; exec sleep 100",
      "echo $$ > PID; printf record; exec >&-; exec sleep 100"] do
    let start ← IO.monoMsNow
    unless (← outputWithin 1000 (sh script)).isNone do
      throw <| IO.userError s!"not stopped: {script}"
    -- Unless it was stopped, it ends by itself after 100 s.
    let ended ← IO.Process.output (sh "while kill -0 $(cat PID) 2> /dev/null; do sleep 0.1; done")
    unless ended.exitCode == 0 && (← IO.monoMsNow) - start < 50000 do
      throw <| IO.userError s!"stopped late or not at all: {script}"
"""


class ScopeVerdictTestCase(unittest.TestCase):
    def setUp(self) -> None:
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.ws = Workspace(Path(scratch.name).resolve() / "scope_verdict_ws")

    def build(self, module: str, source: str, *, migration: bool = False) -> None:
        """Build `module`, its components separated by slashes."""
        (self.ws.root / module).parent.mkdir(parents=True, exist_ok=True)
        self.ws.build(module, source, migration=migration)

    def build_apart(self, module: str, source: str) -> None:
        """Build `module` from a source directory of its own. So it is named as it is written here,
        even on a disk that takes its directory for another module's, `leaf` for `Leaf`."""
        root = self.ws.root / "Apart"
        path = root / f"{module}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        _compile_module(root, self.ws.lib, f"{module}.lean", f"{module}.olean")

    def import_both_pieces(self) -> None:
        """Build `Pieces`, which imports `Pieces/3.lean` and `Pieces/«3».lean`."""
        script = self.ws.root / "ImportBothPieces.lean"
        olean = json.dumps(str(self.ws.lib / "Pieces.olean"), ensure_ascii=False)
        script.write_text(IMPORT_BOTH_PIECES.replace("OLEAN", olean))
        res = _run_lean([self.ws.lib], str(script))
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

    def text(self, *args: str) -> subprocess.CompletedProcess[str]:
        return _run_tool(self.ws.root, "dev", "scope", *args)

    def plain(self, *args: str) -> ScopeRun:
        """The plain report, which has no rows."""
        res = self.text(*args)
        return ScopeRun(res.returncode, [], res.stderr + res.stdout)


class BookNameTests(ScopeVerdictTestCase):
    """The child judges the book the parent chose, whatever its name."""

    def test_a_name_lean_prints_as_another_modules_name(self) -> None:
        """Lean prints `Volumes.«Units.A»._inaccessible`, a refused book, as the name of
        `Volumes.Units.A._inaccessible`, an accepted one."""
        dotted, plain = "Volumes.«Units.A»._inaccessible", "Volumes.Units.A._inaccessible"
        self.build("Volumes/Units.A/_inaccessible", _refused_book("Refused"), migration=True)
        self.build("Volumes/Units/A/_inaccessible", _refl_book("Accepted", LOGIC, "0"))
        self.build("Volumes", f"import {dotted}\n")
        for roots, books in (
            (("Volumes",), [(dotted, 1, 1)]),
            ((dotted,), [(dotted, 1, 1)]),
            ((dotted, plain), [(plain, 1, 0), (dotted, 1, 1)]),
            ((plain, dotted), [(plain, 1, 0), (dotted, 1, 1)]),
        ):
            with self.subTest(roots=roots):
                run = self.ws.scope(*roots)
                self.assertEqual(run.exit, 1, run.output)
                self.assertEqual(
                    [(row["module"], row["constant"]) for row in run.rows],
                    [(dotted, "Nat.add_comm")],
                    run.output,
                )
                self.assertEqual(run.counted(), books, run.output)

    def test_names_that_lean_prints_without_their_marks(self) -> None:
        """A user's `«#Chapter»` and `--assume «#Assumed»` reach those modules. Lean prints both
        without the marks, and reads what it printed as the anonymous name."""
        self.build("#Chapter", _refl_book("Chapter", LOGIC, "0"))
        self.build("#Assumed", "\n")
        run = self.ws.scope("--assume", "«#Assumed»", "«#Chapter»")
        self.assertEqual((run.exit, run.rows), (0, []), run.output)
        self.assertEqual(run.counted(), [("«#Chapter»", 1, 0)], run.output)

    def test_every_name_reaches_the_check_and_comes_back(self) -> None:
        """The rule of the encoding, over names of every shape, by Plausible."""
        self.ws.root.joinpath("NameControls.lean").write_text(NAME_CONTROLS)
        res = _run_lean([], str(self.ws.root / "NameControls.lean"))
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        self.assertIn("Unable to find a counter-example", res.stdout)


class SelectionTests(ScopeVerdictTestCase):
    """The books that a run judges are those named, or below a name, and no others; and what a
    report calls a book is that book's name and no other's."""

    def test_a_name_that_only_begins_with_the_same_letters(self) -> None:
        """A book is below a name when the name's components begin its own. Lean prints the
        three refused books here as names that begin with the letters of a name given."""
        dotted = "Volumes.«Units.A»._inaccessible"
        for refused in ("Shelfish", "UnitAB", "Volumes/Units.A/_inaccessible"):
            self.build(refused, _refused_book("Refused"), migration=True)
        for accepted in ("Shelf/Good", "UnitA", "Volumes/Units/Good"):
            self.build(accepted, _refl_book("Accepted", LOGIC, "0"))
        self.build("Shelf", "import Shelf.Good\nimport Shelfish\n")
        self.build("Volumes/Units", f"import Volumes.Units.Good\nimport {dotted}\n")
        for args, book in (
            (("Shelf",), "Shelf.Good"),
            (("--assume", "UnitAB", "UnitA"), "UnitA"),
            (("Volumes.Units",), "Volumes.Units.Good"),
        ):
            with self.subTest(args=args):
                run = self.ws.scope(*args)
                self.assertEqual(run.counted(), [(book, 1, 0)], run.output)
                self.assertEqual((run.exit, run.rows), (0, []), run.output)

    def test_a_book_whose_printed_name_is_another_books(self) -> None:
        """Lean prints the books of `Pieces/3.lean` and `Pieces/«3».lean` alike, and reads what it
        prints as the first. So a run that selects the second says to rename its file."""
        for piece in ("3", "«3»"):
            self.build(f"Pieces/{piece}", _refl_book("Piece", LOGIC, "0"))
        self.import_both_pieces()
        run = self.ws.scope("Pieces.«3»")
        self.assertEqual((run.exit, run.counted()), (0, [("Pieces.«3»", 1, 0)]), run.output)
        for run in (self.ws.scope("Pieces"), self.plain("Pieces")):
            self.assertEqual((run.exit, run.rows), (1, []), run.output)
            self.assertIn('["Pieces","«3»"]', run.output)
            self.assertIn("rename its file", run.output)
            self.assertNotIn("passes", run.output)

    def test_a_module_that_selects_no_book(self) -> None:
        """A check that found nothing to check has not passed: the run fails, and its first line and
        its last name the module. It still judges the book named beside it, as it does alone."""
        self.build("Accepted", _refl_book("Accepted", LOGIC, "0"))
        self.build("Refused", _refused_book("Refused"), migration=True)
        self.build("Ordinary", "def ordinary := 0\n")

        def assert_named(run: ScopeRun) -> None:
            self.assertEqual(run.exit, 1, run.output)
            # The lines of standard error come first in the output, and the rows after them.
            lines = [line for line in run.output.splitlines() if not line.startswith("{")]
            for line in (lines[0], lines[-1]):
                self.assertRegex(line, "^arta-lean dev scope: .*no book.*`Ordinary`")

        for run in (self.ws.scope("Ordinary"), self.plain("Ordinary")):
            assert_named(run)
            self.assertEqual((run.rows, run.counted()), ([], []), run.output)
        for book in ("Accepted", "Refused"):
            alone = self.ws.scope(book)
            self.assertEqual(alone.counted(), [(book, 1, int(book == "Refused"))], alone.output)
            for roots in ((book, "Ordinary"), ("Ordinary", book)):
                with self.subTest(roots=roots):
                    run = self.ws.scope(*roots)
                    assert_named(run)
                    self.assertEqual(run.rows, alone.rows, run.output)
                    self.assertEqual(run.counted(), alone.counted(), run.output)
                    plain = self.plain(*roots)
                    assert_named(plain)
                    self.assertEqual(plain.counted(), alone.counted(), plain.output)

    def test_names_given_together_select_what_each_selects_alone(self) -> None:
        """A name selects among the books that its own module loads, whatever else the run loads.
        Here `Void` loads no book, and `Guest` loads a refused one below `Named`, which does not."""
        self.build("Void", "def void := 0\n")
        self.build("Void/Found", _refl_book("Found", LOGIC, "0"))
        self.build("Named", _refl_book("Named", LOGIC, "0"))
        self.build("Named/Extra", _refused_book("Extra"), migration=True)
        self.build("Guest", _refl_book("Guest", "Named.Extra", "0"))
        books = ("Guest", "Named", "Void.Found")

        def assert_selected(*roots: str, flags: tuple[str, ...] = ()) -> None:
            with self.subTest(roots=roots, flags=flags):
                run = self.ws.scope(*flags, *roots)
                judged = [(book, 1, 0) for book in books if book in roots]
                self.assertEqual(run.counted(), judged, run.output)
                self.assertEqual((run.exit, run.rows), (int("Void" in roots), []), run.output)
                self.assertEqual(
                    re.findall(r"no book at or below (.+)$", run.output, re.MULTILINE),
                    ["`Void`"] * 2 if "Void" in roots else [],
                )

        for root in ("Void", *books):
            assert_selected(root)
        for root, other in (("Void", "Void.Found"), ("Named", "Guest")):
            assert_selected(root, other)
            assert_selected(other, root)
            assert_selected(root, flags=("--assume", other))

    def assert_misspelled(self, run: ScopeRun, stored: str, *, opened: bool) -> None:
        """The run fails before it judges a book, and gives the name as the disk has it. A disk that
        tells the spellings apart has no file for the one given (`opened`), and Lean says so."""
        self.assertEqual((run.exit, run.rows), (1, []), run.output)
        self.assertNotIn("declarations", run.output)
        why = f"has the name `{stored}` on the disk" if opened else "does not exist"
        self.assertIn(why, run.output)

    def test_a_misspelled_group_beside_a_book_below_that_spelling(self) -> None:
        """On a disk that ignores letter case, `leaf` opens the group `Leaf`, whose refused book is
        not below `leaf`. A book that another module loads is, and must not stand in for it."""
        self.build("Leaf/Bad", _refused_book("Bad"), migration=True)
        self.build("Leaf", "import Leaf.Bad\n")
        self.build_apart("leaf/Good", _refl_book("Good", LOGIC, "0"))
        self.build("Elsewhere", _refl_book("Elsewhere", "leaf.Good", "0"))
        opened = (self.ws.lib / "leaf.olean").exists()
        for args, stored in (
            (("leaf", "Elsewhere"), "Leaf"),
            (("Elsewhere", "leaf"), "Leaf"),
            (("leaf", "leaf.Good"), "Leaf"),
            (("leaf.Good", "leaf"), "Leaf.Good"),
            (("--assume", "leaf.Good", "leaf"), "Leaf"),
            (("--assume", "leaf", "Elsewhere"), "Leaf"),
        ):
            with self.subTest(args=args):
                self.assert_misspelled(self.ws.scope(*args), stored, opened=opened)
        for roots in (("Leaf", "Elsewhere"), ("Elsewhere", "Leaf")):
            with self.subTest(roots=roots):
                run = self.ws.scope(*roots)
                self.assertEqual(run.counted(), [("Elsewhere", 1, 0), ("Leaf.Bad", 1, 1)])
                self.assertEqual(run.exit, 1, run.output)

    def test_a_group_with_a_book_below_each_spelling_of_its_name(self) -> None:
        """Each spelling selects a book among the group's own imports, so only the disk can say
        which of them is its name."""
        self.build("Mixed/Bad", _refused_book("Bad"), migration=True)
        self.build_apart("mixed/Good", _refl_book("Good", LOGIC, "0"))
        self.build("Mixed", "import Mixed.Bad\nimport mixed.Good\n")
        run = self.ws.scope("Mixed")
        self.assertEqual((run.exit, run.counted()), (1, [("Mixed.Bad", 1, 1)]), run.output)
        opened = (self.ws.lib / "mixed.olean").exists()
        self.assert_misspelled(self.ws.scope("mixed"), "Mixed", opened=opened)

    def test_another_spelling_of_a_groups_name(self) -> None:
        """A disk may open one file by several spellings of its name, in letter case or in Unicode
        form. The one that it stores is the name, that of a symbolic link as it is stored too."""
        self.build("Unit/Café/Bad", _refused_book("Bad"), migration=True)
        self.build("Unit/Café", "import Unit.«Café».Bad\n")
        judged = [("Unit.Café.Bad", 1, 1)]
        self.assertEqual(self.ws.scope("Unit.«Café»").counted(), judged)
        for spelling in (normalize("NFD", "Café"), "café"):
            with self.subTest(spelling=ascii(spelling)):
                run = self.ws.scope(f"Unit.«{spelling}»")
                opened = (self.ws.lib / "Unit" / f"{spelling}.olean").exists()
                self.assert_misspelled(run, "Unit.Café", opened=opened)
        (self.ws.lib / "Unit").rename(self.ws.root / "Moved")
        (self.ws.lib / "Unit").symlink_to(self.ws.root / "Moved")
        self.assertEqual(self.ws.scope("Unit.«Café»").counted(), judged)

    def test_an_argument_that_names_no_module(self) -> None:
        """It is refused as it is read, before any import, whether a book or an assumed module."""
        self.build("Regular", _refl_book("Regular", LOGIC, "0"))
        self.build("Pieces/3", _refl_book("Piece", LOGIC, "0"))
        self.build("Unit/Groups", "def ordinary := 0\n")
        for text, why in (
            ("Unit.«».Groups", "empty component"),
            ("Pieces.3", "number"),
            ("Pieces.03", "number"),
            ("Pieces..B", "cannot be read as a module's name"),
        ):
            for args in ((text,), ("--assume", text, "Regular"), ("--index", text)):
                with self.subTest(args=args):
                    run = self.plain(*args)
                    self.assertEqual(run.exit, 2, run.output)
                    self.assertRegex(run.output, f"fails: .*`{text}`.*{why}")

    def test_the_name_that_the_message_for_a_number_gives(self) -> None:
        """It is the name of the file that has those digits for its name: `03`, and not `3`."""
        self.build("Pieces/3", _refl_book("Piece", LOGIC, "0"))
        self.build("Pieces/03", _refused_book("Refused"), migration=True)
        for digits, refusals in (("3", 0), ("03", 1)):
            with self.subTest(digits=digits):
                told = self.plain(f"Pieces.{digits}")
                self.assertEqual(told.exit, 2, told.output)
                [component] = re.findall(r"write `(.+?)`", told.output)
                run = self.ws.scope(f"Pieces.{component}")
                self.assertEqual(run.counted(), [(f"Pieces.«{digits}»", 1, refusals)], run.output)

    def test_an_assumed_name_that_holds_a_comma(self) -> None:
        """`--assume` splits its list at every comma, one in guillemets too, and says so."""
        self.build("Regular", _refl_book("Regular", LOGIC, "0"))
        self.build("Pieces/a,b", _refl_book("Comma", LOGIC, "0"))
        run = self.ws.scope("Pieces.«a,b»")
        self.assertEqual((run.exit, run.counted()), (0, [("Pieces.«a,b»", 1, 0)]), run.output)
        run = self.plain("--assume", "Pieces.«a,b»", "Regular")
        self.assertEqual(run.exit, 2, run.output)
        self.assertRegex(run.output, "fails: .*comma")
        self.assertRegex(self.plain("--help").output, "--assume .*comma")


class ReportTests(ScopeVerdictTestCase):
    """What a report says of a book's refusals: how many, whose, and about which modules."""

    def test_two_chunks_whose_names_lean_prints_alike(self) -> None:
        """Each is a refusal, and its message names it as its row does."""
        dotted, nested = "Raw.«Units.A»._inaccessible", "Raw.Units.A._inaccessible"
        self.build("Raw/Source", "def rawSource := 1\n")
        self.build("Plain", _book_transcribing("Plain", "Raw.Source"))
        self.build("Raw/Units.A/_inaccessible", _external_chunk("Dotted"))
        self.build("Raw/Units/A/_inaccessible", _external_chunk("Nested"))
        for chunks in ((dotted,), (dotted, nested), (nested, dotted)):
            with self.subTest(chunks=chunks):
                args = ("--trust-chunks", "Raw", "--assume", ",".join(chunks), "Plain")
                run, plain = self.ws.scope(*args), self.plain(*args)
                self.assertEqual({str(row["externalChunk"]) for row in run.rows}, set(chunks))
                for row in run.rows:
                    self.assertIn(f"external chunk `{row['externalChunk']}`", str(row["message"]))
                for report in (run, plain):
                    self.assertEqual(report.exit, 1, report.output)
                    self.assertEqual(report.counted(), [("Plain", 1, len(chunks))], report.output)
                for chunk in chunks:
                    self.assertEqual(plain.output.count(f"external chunk `{chunk}`"), 1, plain.output)

    def test_a_message_names_a_module_as_its_row_does(self) -> None:
        """For a refused constant too: here one of `Raw.«Units.A»._inaccessible`."""
        module = "Raw.«Units.A»._inaccessible"
        self.build("Raw/Units.A/_inaccessible", "theorem raw : 0 + 1 = 1 + 0 := rfl\n")
        citing = _book_citing("Citing", (module,), "raw")
        citing = citing.replace("arta_book\n", f"arta_book transcribing {module}\n")
        self.build("Citing", citing, migration=True)
        run = self.ws.scope("Citing")
        self.assertEqual(run.counted(), [("Citing", 1, 1)], run.output)
        [row] = run.rows
        self.assertEqual(
            (row["reason"], row["library"]), ("transcribedOutside", module), run.output
        )
        self.assertIn(f"`{module}`", str(row["message"]))
        self.assertNotIn("`Raw.Units.A._inaccessible`", str(row["message"]))

    def test_a_theorem_above_a_books_marker(self) -> None:
        """The row belongs to the book judged, and says which module declares the theorem."""
        self.build("Early", _early("Early"))
        citing = _book_citing("UsesEarly", ("Early",), "Early.early")
        self.build("UsesEarly", citing, migration=True)
        own = _refused_book("OwnEarly").replace("Nat.add_comm 0 1", "early")
        marker = "arta_book\n"
        own = own.replace(marker, f"theorem early : 0 + 1 = 1 + 0 := rfl\n{marker}")
        self.build("OwnEarly", _unseen_by_the_build(own), migration=True)
        # The theorem is one of the declarations of the book that declares it.
        for roots, book, declarer, declarations in (
            (("UsesEarly",), "UsesEarly", "Early", 1),
            (("Early", "UsesEarly"), "UsesEarly", "Early", 1),
            (("UsesEarly", "Early"), "UsesEarly", "Early", 1),
            (("OwnEarly",), "OwnEarly", "OwnEarly", 2),
        ):
            with self.subTest(roots=roots):
                run = self.ws.scope(*roots)
                self.assertEqual(run.exit, 1, run.output)
                self.assertEqual(
                    [(row["module"], row["reason"], row.get("from")) for row in run.rows],
                    [(book, "setup", declarer)],
                    run.output,
                )
                self.assertIn((book, declarations, 1), run.counted())

    def test_a_theorem_above_a_marker_that_another_module_declares_too(self) -> None:
        """Lean lets two modules declare one theorem, and takes the first of them for its module.
        The refusal names the one that declares it above an `arta_book`, `Second`, in any order."""
        self.build("Second", _early("Twin"))
        marker = "arta_chunk external\n"
        axiom = f"{marker}axiom early : 0 + 1 = 1 + 0\n"
        self.build("Chunk", _external_chunk("Twin").replace(marker, axiom))
        result = _refused_book("Twin").replace("Nat.add_comm 0 1", "rfl")
        self.build("Result", result.replace("swapped", "early"))

        def assert_blames_second(book: str, *flags: str) -> None:
            run = self.ws.scope("--trust-chunks", "Chunk", *flags, book)
            self.assertEqual((run.exit, run.counted()), (1, [(book, 1, 1)]), run.output)
            [row] = run.rows
            self.assertEqual(
                (row["module"], row["reason"], row["from"]), (book, "setup", "Second"), run.output
            )
            self.assertIn("`Second` declares above its `arta_book`", str(row["message"]))

        for other in ("Chunk", "Result"):
            for modules in ((other, "Second"), ("Second", other)):
                book = "".join(modules)
                self.build(book, _book_citing(book, modules, "Twin.early"), migration=True)
                with self.subTest("dev scope", modules=modules):
                    assert_blames_second(book)
                # `check` reads the source, where Lean's own tables answer for the imports.
                with self.subTest("check", modules=modules):
                    check = _run_tool(
                        self.ws.root, "check", f"{book}.lean", "--json", "--trust-chunks", "Chunk"
                    )
                    self.assertEqual(check.returncode, 1, check.stderr + check.stdout)
                    self.assertIn("`Second` declares above its `arta_book`", check.stdout)
                    self.assertNotIn(f"`{other}` declares above", check.stdout)
            book = f"Only{other}"
            self.build(book, _book_citing(book, (other,), "Twin.early"), migration=True)
            with self.subTest("dev scope", imported=other, assumed="Second"):
                assert_blames_second(book, "--assume", "Second")

    def test_a_theorem_above_the_marker_of_a_book_that_prints_as_another(self) -> None:
        """A row that names `Pieces/«3».lean` is read as naming `Pieces/3.lean`, an accepted book.
        So the run says to rename the file, and prints no row of the book that cites the theorem."""
        self.build("Pieces/3", _refl_book("Piece", LOGIC, "0"))
        self.build("Pieces/«3»", _early("Literal"))
        self.import_both_pieces()
        citing = _book_citing("ViaPieces", ("Pieces",), "Literal.early")
        self.build("ViaPieces", citing, migration=True)
        run = self.ws.scope("Pieces.«3»")
        self.assertEqual((run.exit, run.counted()), (0, [("Pieces.«3»", 1, 0)]), run.output)
        for run in (self.ws.scope("ViaPieces"), self.plain("ViaPieces")):
            self.assertEqual((run.exit, run.rows), (1, []), run.output)
            self.assertIn('["Pieces","«3»"]', run.output)
            self.assertIn("rename its file", run.output)
            self.assertNotIn("Literal.early", run.output)


class BookRecordTests(ScopeVerdictTestCase):
    """The parent takes a whole record, about the book it asked for, or none."""

    def record(self, module: str) -> object:
        """What the process that judges `module` writes."""
        res = self.text("--alone", module)
        self.assertEqual(res.returncode, 0, res.stderr)
        record: object = json.loads(res.stdout)
        return record

    def spoken(self, said: object, book: str, *flags: str) -> subprocess.CompletedProcess[str]:
        """A run on `book` whose process writes `said` for its record. Needs the module `Speaker`."""
        with mock.patch.dict(os.environ, {"SCOPE_RECORD": json.dumps(said)}):
            return self.text(*flags, "--assume", "Speaker", book)

    def assert_not_judged(self, run: ScopeRun, book: str, why: str) -> None:
        self.assertEqual((run.exit, run.rows), (1, []), run.output)
        self.assertRegex(run.output, f"`{book}` could not be judged: .*{why}")
        self.assertNotIn("passes", run.output)

    def test_a_book_replaced_by_an_ordinary_module(self) -> None:
        """After the parent has found `ZRecord`, a refused book, an initializer that
        `ABook` runs puts an ordinary module in its place."""
        swap = """initialize do
  if let some staged := ← IO.getEnv "SCOPE_STAGED" then
    if let some target := ← IO.getEnv "SCOPE_TARGET" then
      IO.FS.rename staged target
"""
        self.build("Swap", swap)
        self.build("ABook", _book_transcribing("ABook", "Swap"))
        target, staged = self.ws.lib / "ZRecord.olean", self.ws.root / "staged.olean"
        for roots in (("ABook", "ZRecord"), ("ZRecord", "ABook")):
            with self.subTest(roots=roots):
                self.build("ZRecord", "def ordinary := 0\n")
                target.rename(staged)
                self.build("ZRecord", _refused_book("ZRecord"), migration=True)
                paths = {"SCOPE_STAGED": str(staged), "SCOPE_TARGET": str(target)}
                with mock.patch.dict(os.environ, paths):
                    run = self.ws.scope(*roots)
                self.assertFalse(staged.exists(), "the initializer did not run")
                self.assert_not_judged(run, "ZRecord", "not a book")

    def test_an_empty_book_is_a_book(self) -> None:
        self.build("EmptyBook", "import ArtaReader\nnamespace EmptyBook\narta_book\nend EmptyBook\n")
        run = self.ws.scope("EmptyBook")
        self.assertEqual((run.exit, run.rows), (0, []), run.output)
        self.assertEqual(run.counted(), [("EmptyBook", 0, 0)], run.output)

    def test_a_record_whose_count_contradicts_its_rows(self) -> None:
        """A record that listed a refusal, or a line that is no row, and counted none."""
        self.build("Regular", _refl_book("Regular", LOGIC, "0"))
        self.build("Speaker", SPEAKER)
        row = json.dumps(
            {"module": "Regular", "decl": "d", "constant": "c", "reason": "outside", "message": "m"}
        )
        for line in (row, "invalid row"):
            with self.subTest(line=line):
                record = {"provenance": [], "lines": [line], "declarations": 1, "refusals": 0}
                with mock.patch.dict(os.environ, {"SCOPE_RECORD": json.dumps(record)}):
                    res = self.text("--json", "--assume", "Speaker", "Regular")
                self.assertEqual((res.returncode, res.stdout), (1, ""), res.stderr + res.stdout)
                self.assertIn("`Regular` could not be judged: ", res.stderr)

    def test_a_record_of_a_check_that_failed(self) -> None:
        """A check that writes an accepted record and then exits 9 has not passed the book."""
        self.build("Regular", _refl_book("Regular", LOGIC, "0"))
        self.build("Speaker", SPEAKER)
        genuine = self.record("Regular")
        passed = self.spoken(genuine, "Regular")
        self.assertEqual(passed.returncode, 0, passed.stderr + passed.stdout)
        with mock.patch.dict(os.environ, {"SCOPE_EXIT": "9"}):
            failed = self.spoken(genuine, "Regular")
        self.assert_not_judged(
            ScopeRun(failed.returncode, [], failed.stderr + failed.stdout), "Regular", "its check exited 9")

    def test_a_record_that_is_not_this_books_verdict(self) -> None:
        """Another module's record, or one with a part that cannot be read. None of
        a refused record is printed. The genuine record, given the same way, is believed."""
        self.build("RefusedBook", _refused_book("RefusedBook"), migration=True)
        self.build("Regular", _refl_book("Regular", LOGIC, "0"))
        self.build("Speaker", SPEAKER)

        genuine = self.record("RefusedBook")
        [refusal] = _items(_at(genuine, "judged", "verdict", "entries"))

        def altered(**parts: object) -> object:
            return _altered(genuine, **parts)

        def without(name: str) -> object:
            row = dict(_fields(_at(refusal, "refusal", "row", "judged")))
            del row[name]
            return {"refusal": {"row": {"judged": row}}}

        def error(module: str) -> object:
            return [{"module": module, "message": "said of it"}]

        def spoken(said: object) -> subprocess.CompletedProcess[str]:
            return self.spoken(said, "RefusedBook", "--json")

        res = spoken(genuine)
        self.assertEqual((res.returncode, res.stdout.count("\n")), (1, 1), res.stderr + res.stdout)
        self.assertIn("1 books, 1 declarations, 1 refusals", res.stderr)
        res = spoken(altered(entries=[refusal, refusal]))
        self.assertIn("1 books, 1 declarations, 2 refusals", res.stderr)
        res = spoken(altered(provenance=error("Speaker")))
        self.assertIn("1 books, 1 declarations, 2 refusals", res.stderr)
        # The reader's consent is the parent's to apply: the child only names the external chunks.
        chunk = altered(externalChunks=["Speaker"])
        res = spoken(chunk)
        self.assertIn("1 books, 1 declarations, 2 refusals", res.stderr)
        self.assertIn("assumes external chunk `Speaker`, which is not trusted", res.stdout)
        res = self.spoken(chunk, "RefusedBook", "--json", "--trust-chunks", "Speaker")
        self.assertIn("1 books, 1 declarations, 1 refusals", res.stderr)
        self.assertIn("RefusedBook:  external chunk trusted: Speaker\n", res.stderr)

        unloaded = "`Regular`, which it does not load"
        cases: list[tuple[str, object, str]] = [
            ("another book", self.record("Regular"), "its check judged `Regular`"),
            ("no book", {"notABook": {"module": "RefusedBook"}}, "not a book"),
            ("ordinary module", self.record("Speaker"), "its check judged `Speaker`"),
            ("no message", altered(entries=[refusal, without("message")]), "cannot be read"),
            ("no reason", altered(entries=[refusal, without("reason")]), "cannot be read"),
            ("text for a row", altered(entries=[refusal, "invalid row"]), "cannot be read"),
            ("no entries", altered(entries=None), "cannot be read"),
            ("no declarations", altered(declarations=None), "cannot be read"),
            ("no external chunks", altered(externalChunks=None), "cannot be read"),
            ("no kind of book", altered(isTranscription=None), "cannot be read"),
            ("chunk not loaded", altered(externalChunks=["Regular"]), unloaded),
            ("module not loaded", altered(provenance=error("Regular")), unloaded),
            ("no encoding", altered(provenance=error("Reg.ular")), "cannot be read"),
        ]
        for label, said, why in cases:
            with self.subTest(record=label):
                res = spoken(said)
                self.assertEqual((res.returncode, res.stdout), (1, ""), res.stderr + res.stdout)
                self.assertRegex(res.stderr, f"`RefusedBook` could not be judged: .*{why}")
                self.assertNotIn("Nat.add_comm", res.stderr)

    def test_refusals_with_one_text(self) -> None:
        """Two rows with one text are two refusals, though a plain report may print it once."""
        self.build("RefusedBook", _refused_book("RefusedBook"), migration=True)
        self.build("Speaker", SPEAKER)
        genuine = self.record("RefusedBook")
        entries = _items(_at(genuine, "judged", "verdict", "entries"))
        twice = _altered(genuine, entries=entries * 2)
        for flags in ((), ("--json",)):
            with self.subTest(flags=flags):
                res = self.spoken(twice, "RefusedBook", *flags)
                self.assertEqual(res.returncode, 1, res.stderr)
                self.assertIn("1 books, 1 declarations, 2 refusals", res.stderr)

    def test_a_setup_row_of_a_module_the_book_does_not_load(self) -> None:
        self.build("Early", _early("Early"))
        citing = _book_citing("UsesEarly", ("Early",), "Early.early")
        self.build("UsesEarly", citing, migration=True)
        self.build("Speaker", SPEAKER)
        said = json.dumps(self.record("UsesEarly"))
        self.assertEqual(self.spoken(json.loads(said), "UsesEarly", "--json").stdout.count("\n"), 1)
        # The declaring module is the one place where the record holds this name by itself.
        self.assertEqual(said.count('"Early"'), 1, said)
        absent = json.loads(said.replace('"Early"', '"Missing"'))
        res = self.spoken(absent, "UsesEarly", "--json")
        run = ScopeRun(res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout)
        self.assert_not_judged(run, "UsesEarly", "`Missing`, which it does not load")

    def test_a_process_that_does_not_end(self) -> None:
        """The bound covers the read and the wait, and the process is stopped at it."""
        source = self.ws.root / "BoundControls.lean"
        source.write_text(BOUND_CONTROLS)
        res = _run_lean([], str(source), cwd=self.ws.root)
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

    def test_a_provenance_error_of_a_module_the_book_does_not_load(self) -> None:
        """An initializer that `Observed` runs refuses `Regular`, which it does not load."""
        self.build("Regular", _refl_book("Regular", LOGIC, "0"))
        self.build("Observer", _provenance_check("Observer", "Regular", loaded="Observed"))
        self.build("Observed", _book_transcribing("Observed", "Observer"))
        for roots in (("Observed",), ("Observed", "Regular"), ("Regular", "Observed")):
            with self.subTest(roots=roots):
                self.assert_not_judged(
                    self.ws.scope(*roots), "Observed", "`Regular`, which .* does not load"
                )

    def test_a_provenance_error_that_two_books_find(self) -> None:
        """A check that only the books' own processes run, since an assumed module's
        initializer registers it, is one row for the run and no book's refusal."""
        for book in ("Another", "Regular"):
            self.build(book, _refl_book(book, LOGIC, "0"))
        self.build("SharedVerify", _provenance_check("SharedVerify", "SharedVerify"))
        for roots in (("Regular",), ("Another", "Regular"), ("Regular", "Another")):
            with self.subTest(roots=roots):
                run = self.ws.scope("--assume", "SharedVerify", *roots)
                self.assertEqual(run.exit, 1, run.output)
                self.assertEqual(
                    [(row["module"], row["reason"], row["message"]) for row in run.rows],
                    [("SharedVerify", "forgedChunk", "leaked")],
                    run.output,
                )
                self.assertEqual(run.counted(), [(book, 1, 0) for book in sorted(roots)], run.output)
                self.assertIn(f"{len(roots)} books, {len(roots)} declarations, 1 refusals", run.output)
                plain = self.text("--assume", "SharedVerify", *roots)
                self.assertEqual(plain.returncode, 1, plain.stderr)
                self.assertEqual(plain.stderr.count("SharedVerify: leaked"), 1, plain.stderr)


if __name__ == "__main__":
    unittest.main()
