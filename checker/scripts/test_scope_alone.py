"""Controls for Arta Lean v0.4.3: `dev scope` judges each book alone.

A book's rows from `dev scope` with other modules named beside it are its rows alone, in every
order, whatever Lean or Arta reads while judging it. Each case names a module that the book does
not import and that changes something Lean reads for the whole environment, or the whole process.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_scope_alone
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import tempfile
from typing import NamedTuple
import unittest

from scripts.external_manifest import init_external_workspace
from scripts.test_external_chunks import (
    _beside,
    _compile_module,
    _parse_json_lines,
    _run_tool,
)

# Compiles a book whose refusals would otherwise stop its build, so that `dev scope` can judge it.
MIGRATION = {"ARTA_SCOPE_MIGRATION": "1"}

SUBTYPE_ALIAS = "def SubAlias : Type := { n : Nat // n = 0 }\n"


def _external_chunk(name: str, *imports: str) -> str:
    lines = "".join(f"import {module}\n" for module in ("ArtaReader.Libraries", *imports))
    return f"{lines}namespace {name}\narta_chunk external\nend {name}\n"


def _mark(imported: str, attribute: str) -> str:
    return (
        f"import {imported}\nset_option allowUnsafeReducibility true in\n"
        f"attribute [{attribute}] SubAlias\n"
    )


def _refl_book(name: str, imported: str, term: str) -> str:
    """A book that says of `term`, declared by a module it imports, that it is itself."""
    return f"""import ArtaReader
import {imported}
namespace {name}
arta_book
Lemma use_it
  {term} = {term}
Proof
  Then {term} = {term}, as desired
    := rfl
end {name}
"""


class ScopeRun(NamedTuple):
    exit: int
    rows: list[dict[str, object]]
    output: str

    def counted(self) -> list[tuple[str, int, int]]:
        """Each book the report says was judged, with its declarations and refusals, in order. They
        are as many as its last line says."""
        books = [
            (book, int(declarations), int(refusals))
            for book, declarations, refusals in re.findall(
                r"^arta-lean dev scope: (.+): (\d+) declarations, (\d+) refusals \(\d+ s\)$",
                self.output,
                re.MULTILINE,
            )
        ]
        [total] = re.findall(
            r"^arta-lean dev scope: (?:passes|fails): (\d+) books, ", self.output, re.MULTILINE
        )
        if len(books) != int(total):
            raise AssertionError(f"read {len(books)} books of {total}:\n{self.output}")
        return books


class Workspace:
    """An external Lake workspace whose modules a test writes and builds one at a time."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.lib = init_external_workspace(root, "scopeAlone")

    def build(self, module: str, source: str, *, migration: bool = False) -> Path:
        path = self.root / f"{module}.lean"
        path.write_text(source)
        _compile_module(
            self.root,
            self.lib,
            f"{module}.lean",
            f"{module}.olean",
            extra_env=MIGRATION if migration else None,
        )
        return path

    def beside(self, module: str) -> str:
        """A group that loads `module`, which holds no book, and an accepted book (`_beside`)."""
        return _beside(self.root, self.lib, module)

    def scope(self, *args: str) -> ScopeRun:
        res = _run_tool(self.root, "dev", "scope", "--json", *args)
        return ScopeRun(res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout)


class ScopeAloneTests(unittest.TestCase):
    def setUp(self) -> None:
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.ws = Workspace(Path(scratch.name).resolve() / "scope_alone_ws")

    def assert_other_root_changes_nothing(
        self, book: str, other: str, alone: ScopeRun, *flags: str
    ) -> None:
        """`other` is a group from `Workspace.beside`, whose own book is judged and accepted. `flags`
        are those that `alone` was run with."""
        # No rows and exit 0 can also mean that no book was judged.
        self.assertEqual([judged for judged, _, _ in alone.counted()], [book], alone.output)
        for roots in ((book, other), (other, book)):
            with self.subTest(roots=roots):
                run = self.ws.scope(*flags, *roots)
                self.assertEqual(run.rows, alone.rows, run.output)
                self.assertEqual(run.exit, alone.exit, run.output)
                judged = [*alone.counted(), (f"{other}.Plain", 1, 0)]
                self.assertEqual(sorted(run.counted()), sorted(judged), run.output)

    def test_the_books_of_a_report_whose_names_hold_a_space(self) -> None:
        """`counted` reads every book of a report, whatever its name."""
        (self.ws.root / "Space").mkdir()
        for book in ("Regular", "Space/Two Words"):
            self.ws.build(book, _refl_book("Spaced", "ArtaReader.Almanac.Logic", "0"))
        run = self.ws.scope("Regular", "Space.«Two Words»")
        self.assertEqual(
            run.counted(), [("Regular", 1, 0), ("Space.«Two Words»", 1, 0)], run.output
        )

    def test_command_elaborator_tagged_by_another_root(self) -> None:
        """`TagCmd` tags a definition of `CmdLib` as a command elaborator. Lean's attribute
        reads every loaded module's tags, and the tag made the reader walk that definition."""
        self.ws.build(
            "CmdLib",
            """import Lean
open Lean Elab Command
def outer : CommandElab := hcongr_cmd
where
  hcongr_cmd : CommandElab := id (α := CommandElab) fun _ => do
    let _ := Nat.add_comm 0 1
    pure ()
""",
        )
        self.ws.build(
            "CmdBook",
            """import ArtaReader
import CmdLib
namespace CmdBook
arta_book transcribing CmdLib
Lemma ref_cmd
  outer.hcongr_cmd = outer.hcongr_cmd
Proof
  Then outer.hcongr_cmd = outer.hcongr_cmd, as desired
    := rfl
end CmdBook
""",
        )
        self.ws.build(
            "TagCmd",
            "import CmdLib\nattribute [command_elab Lean.Parser.Command.check] outer.hcongr_cmd\n",
        )
        alone = self.ws.scope("CmdBook")
        self.assertEqual((alone.exit, alone.rows), (0, []), alone.output)
        self.assert_other_root_changes_nothing("CmdBook", self.ws.beside("TagCmd"), alone)

    def test_type_marked_irreducible_by_another_root(self) -> None:
        """A false acceptance: `MarkIrred` makes `SubAlias` irreducible, so Lean's `whnf`
        no longer saw that `subVal` holds a proof, and the refused book was accepted."""
        self.ws.build("SubLib", SUBTYPE_ALIAS + "def subVal : SubAlias := ⟨0, rfl⟩\n")
        self.ws.build("SubChunk", _external_chunk("SubChunk", "SubLib"))
        self.ws.build("SubBook", _refl_book("SubBook", "SubChunk", "subVal"), migration=True)
        self.ws.build("MarkIrred", _mark("SubLib", "irreducible"))
        consent = ("--trust-chunks", "SubChunk")
        alone = self.ws.scope(*consent, "SubBook")
        self.assertEqual(alone.exit, 1, alone.output)
        self.assertEqual(
            [(row["constant"], row["kind"]) for row in alone.rows], [("subVal", "proofData")]
        )
        self.assert_other_root_changes_nothing(
            "SubBook", self.ws.beside("MarkIrred"), alone, *consent
        )

    def test_type_marked_reducible_by_another_root(self) -> None:
        """A false refusal: `MarkRed` makes `SubAlias` reducible, so Lean's `whnfR` saw
        through it to a proof, and the accepted book was refused."""
        self.ws.build(
            "WrapLib", SUBTYPE_ALIAS + "structure Wrapper : Type where\n  val : SubAlias\n"
        )
        self.ws.build("WrapChunk", _external_chunk("WrapChunk", "WrapLib"))
        self.ws.build(
            "WrapBook",
            """import ArtaReader
import WrapChunk
namespace WrapBook
arta_book
Lemma use_proj
  Let w ∈ Wrapper
  Then w.val = w.val
Proof
  Then w.val = w.val, as desired
    := rfl
end WrapBook
""",
        )
        self.ws.build("MarkRed", _mark("WrapLib", "reducible"))
        consent = ("--trust-chunks", "WrapChunk")
        alone = self.ws.scope(*consent, "WrapBook")
        self.assertEqual((alone.exit, alone.rows), (0, []), alone.output)
        self.assert_other_root_changes_nothing(
            "WrapBook", self.ws.beside("MarkRed"), alone, *consent
        )

    def test_adoption_recorded_by_another_root(self) -> None:
        """`ForgeName` records an adoption under the names of `RefBook`'s two results. The
        refusal messages named the adoption, and the plain report merged two refusals into one."""
        self.ws.build(
            "RefBook",
            "import ArtaReader\nnamespace RefBook\narta_book\n"
            + "".join(
                f"""Lemma {name}
  0 + 1 = 1 + 0
Proof
  Then 0 + 1 = 1 + 0, as desired
    := Nat.add_comm 0 1
"""
                for name in ("bad1", "bad2")
            )
            + "end RefBook\n",
            migration=True,
        )
        self.ws.build(
            "ForgeName",
            """import ArtaReader.IdentificationRegistry
run_meta do
  for name in [`RefBook.bad1, `RefBook.bad2] do
    Lean.modifyEnv (Arta.Identification.adoptionEquations.addEntry · {
      convention := `forged, declaration := name, instanceTheorem := `forged,
      wording := "forged", module := `ForgeName })
""",
        )

        def plain_refusals(*roots: str) -> list[str]:
            res = _run_tool(self.ws.root, "dev", "scope", *roots)
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            # The seconds a book took are the only part of the report that may differ.
            return [
                re.sub(r" \(\d+ s\)$", "", line)
                for line in res.stderr.splitlines()
                if "RefBook" in line
            ]

        alone = self.ws.scope("RefBook")
        self.assertEqual(alone.exit, 1, alone.output)
        self.assertEqual([row["decl"] for row in alone.rows], ["RefBook.bad1", "RefBook.bad2"])
        forge = self.ws.beside("ForgeName")
        self.assert_other_root_changes_nothing("RefBook", forge, alone)
        plain_alone = plain_refusals("RefBook")
        self.assertIn("2 declarations, 2 refusals", plain_alone[-1])
        for roots in (("RefBook", forge), (forge, "RefBook")):
            with self.subTest(plain=roots):
                self.assertEqual(plain_refusals(*roots), plain_alone)

    def test_initializer_run_by_another_root(self) -> None:
        """An `initialize` block runs once in a process and changes state that no environment
        holds, so loading each book's environment afresh in one process would not be enough.
        `InitRoot` registers a provenance check that refuses every module it is shown."""
        self.ws.build(
            "PlainBook", _refl_book("PlainBook", "ArtaReader.Almanac.Logic", "0")
        )
        self.ws.build(
            "InitRoot",
            """import ArtaReader.Libraries
open Arta.Prerequisites
initialize registerProvenanceCheck `InitRoot fun _ _ =>
  #[{ module := `PlainBook, origin := .forbiddenExternalRoot `PlainBook, message := "leaked" }]
""",
        )
        alone = self.ws.scope("PlainBook")
        self.assertEqual((alone.exit, alone.rows), (0, []), alone.output)
        self.assert_other_root_changes_nothing("PlainBook", self.ws.beside("InitRoot"), alone)

    def test_forged_module_that_two_books_load_is_reported_once(self) -> None:
        """What judging alone must not change: a forged module is one row, before the books' rows,
        however many of the books load it."""
        for book in ("BookOne", "BookTwo"):
            self.ws.build(book, _refl_book(book, "ArtaReader.Almanac.Logic", "0"))
        self.ws.build(
            "Forged",
            """import ArtaReader.Libraries
run_meta
  Lean.modifyEnv (Arta.Prerequisites.libraries.addEntry · (`Claimed, .externalChunk))
""",
        )
        run = self.ws.scope("--assume", "Forged", "BookOne", "BookTwo")
        self.assertEqual(run.exit, 1, run.output)
        self.assertEqual(
            [(row["module"], row["reason"]) for row in run.rows],
            [("Forged", "forgedChunk")],
            run.output,
        )
        self.assertIn("2 books, 2 declarations, 1 refusals", run.output)

    def test_type_marked_irreducible_inside_the_books_imports(self) -> None:
        """What judging a book alone does not change: when the module that marks the type is among
        the book's own imports, the mark decides, and `check` and `dev scope` agree."""
        self.ws.build("SubLib", SUBTYPE_ALIAS + "def subVal : SubAlias := ⟨0, rfl⟩\n")
        self.ws.build("MarkIrred", _mark("SubLib", "irreducible"))
        self.ws.build("PlainChunk", _external_chunk("PlainChunk", "SubLib"))
        self.ws.build("MarkedChunk", _external_chunk("MarkedChunk", "MarkIrred"))
        for chunk, accepted in (("PlainChunk", False), ("MarkedChunk", True)):
            with self.subTest(chunk=chunk):
                book = f"{chunk}Book"
                path = self.ws.build(book, _refl_book(book, chunk, "subVal"), migration=True)
                consent = ("--trust-chunks", chunk)
                scope = self.ws.scope(*consent, book)
                self.assertEqual(scope.exit, 0 if accepted else 1, scope.output)
                check = _run_tool(self.ws.root, "check", str(path), "--json", *consent)
                self.assertEqual(check.returncode, scope.exit, check.stderr + check.stdout)
                record = json.loads(check.stdout)
                self.assertEqual(record["status"], "accepted" if accepted else "defective", record)


if __name__ == "__main__":
    unittest.main()
