"""Controls for the module name of a checked file.

A checked file bears the name Lake gives it, not its path from the current directory, and a file
that bears the name of a module its imports load is refused. These controls use no external chunk:
`scripts.test_external_chunks` has those that do.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_checked_file_name
"""
from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import tempfile
from typing import ClassVar
import unittest

from ArtaCore.processes import command_pool, run
from scripts.external_manifest import CHECKER, init_external_workspace

PARITY = "import Mathlib.Algebra.Ring.Parity\n"
EVEN = (
    "Lemma {}\n  Let n ∈ Nat\n  Then 2 ∣ n ⋅ (n + 1)\nProof\n"
    "  Then 2 ∣ n ⋅ (n + 1), as desired\n    := {}"
)
REFLEXIVE = "Lemma one\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n, as desired\n    := rfl"


def library(name: str, src_dir: str, *roots: str) -> str:
    """The lakefile text of a library of the modules `roots`, and those below them, in `src_dir`."""
    return (
        f"\n[[lean_lib]]\nname = {json.dumps(name)}\nsrcDir = {json.dumps(src_dir)}\n"
        f"roots = {json.dumps(list(roots))}\n"
    )


def executable(name: str, src_dir: str, root: str) -> str:
    """The lakefile text of an executable whose root module is `root`, in `src_dir`."""
    return (
        f"\n[[lean_exe]]\nname = {json.dumps(name)}\nsrcDir = {json.dumps(src_dir)}\n"
        f"root = {json.dumps(root)}\n"
    )


def book(name: str, imports: str, body: str, directive: str = "arta_book") -> str:
    return (
        f"import ArtaReader\n{imports}\nnamespace {name}\n\n{directive}\n\n{body}\n\nend {name}\n"
    )


def run_in(directory: Path, *command: str) -> subprocess.CompletedProcess[str]:
    return run(command, cwd=directory, text=True, capture_output=True)


class NamedFilesWorkspace(unittest.TestCase):
    """A Lake project whose `libraries` may have several source directories. It holds no test."""

    libraries: ClassVar[str] = ""
    ws_dir: Path
    lib_dir: Path

    @classmethod
    def setUpClass(cls) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmpdir.cleanup)
        cls.ws_dir = Path(tmpdir.name).resolve() / "names_ws"
        cls.lib_dir = init_external_workspace(cls.ws_dir, "fileNames", cls.libraries)

    @classmethod
    def write(cls, src_dir: str, module: str, source: str) -> Path:
        path = cls.ws_dir / src_dir / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        return path

    @classmethod
    def module(cls, src_dir: str, module: str, source: str) -> Path:
        """Write a module below `src_dir` and have Lake build it."""
        path = cls.write(src_dir, module, source)
        res = cls.run_in_project("lake", "build", f"+{module}")
        if res.returncode != 0:
            raise AssertionError(f"{path} does not build:\n{res.stdout}\n{res.stderr}")
        return path

    @classmethod
    def compiled(cls, src_dir: str, module: str, source: str) -> Path:
        """Write a module that Lake does not build, for an import cycle or because no library has it, and compile it
        under its own name."""
        path = cls.write(src_dir, module, source)
        olean = cls.olean(module)
        olean.parent.mkdir(parents=True, exist_ok=True)
        root = str(cls.ws_dir / src_dir)
        res = cls.run_in_project("lake", "env", "lean", "-R", root, "-o", str(olean), str(path))
        if res.returncode != 0:
            raise AssertionError(f"{path} does not compile:\n{res.stdout}\n{res.stderr}")
        return path

    @classmethod
    def olean(cls, module: str) -> Path:
        return cls.lib_dir / (module.replace(".", "/") + ".olean")

    @classmethod
    def run_in_project(cls, *command: str) -> subprocess.CompletedProcess[str]:
        return run_in(cls.ws_dir, *command)

    @classmethod
    def entry_points(cls, *args: str) -> dict[str, subprocess.CompletedProcess[str]]:
        """What `args` give under each entry point."""
        return {
            "wrapper": cls.run_in_project(str(CHECKER / "arta-lean"), *args),
            "lake exe": cls.run_in_project("lake", "exe", "arta-lean", *args),
        }

    def record(self, code: int, path: Path, *flags: str) -> dict[str, object]:
        """The JSON record of a check that must exit `code`."""
        res = self.run_in_project(str(CHECKER / "arta-lean"), "check", str(path), "--json", *flags)
        self.assertEqual(res.returncode, code, res.stderr + res.stdout)
        record = json.loads(res.stdout)
        assert isinstance(record, dict)
        return record

    def refusal(self, record: dict[str, object], code: str) -> str:
        """The messages of the record's reasons that bear `code`, of which there must be one."""
        reasons = record["reasons"]
        assert isinstance(reasons, list)
        found = [str(reason["message"]) for reason in reasons if reason["code"] == code]
        self.assertTrue(found, record)
        return "\n".join(found)


class CheckedFileNameTests(NamedFilesWorkspace):
    """Lake builds `Parts/Book/X.lean` as the module `Book.X` and `Book/X.lean` as the module `X`,
    whose path from the project spells `Book.X`."""

    libraries = library("Parts", "Parts", "Book") + library("Books", "Book", "Fact", "Helped", "Own")

    @staticmethod
    def _fact(name: str) -> str:
        return (
            f"{PARITY}\nnamespace {name}\n\ntheorem fact (n : Nat) : 2 ∣ n * (n + 1) :=\n"
            f"  Nat.two_dvd_mul_add_one n\n\nend {name}\n"
        )

    def test_path_that_spells_an_imported_module(self) -> None:
        """A theorem of ordinary Lean (A), one behind a lemma of the book (B), or one of Mathlib itself
        (M) is not the book's own because the book's path spells the name of the module that proves
        it. The same text at a path that spells no module's name is refused for the same reasons."""
        self.module("Parts", "Book.Fact", self._fact("Book.Fact"))
        self.module("Parts", "Book.Helped", self._fact("Book.Helped"))
        helped = EVEN.format("helper", "Book.Helped.fact n") + "\n\n" + EVEN.format("one", "helper n")
        for case, path, fact in (
            ("A", self.write("Book", "Fact", book(
                "Fact", "import Book.Fact\n", EVEN.format("one", "Book.Fact.fact n"))),
             "Book.Fact.fact"),
            ("B", self.write("Book", "Helped", book("Helped", "import Book.Helped\n", helped)),
             "Book.Helped.fact"),
            ("M", self.write(".", "Mathlib.Algebra.Ring.Parity", book(
                "Shadow", PARITY, EVEN.format("one", "Nat.two_dvd_mul_add_one n"))),
             "Nat.two_dvd_mul_add_one"),
        ):
            control = self.record(1, self.write("Control", case, path.read_text()))
            with self.subTest(case=case, path="control"):
                self.assertIn(f"uses `{fact}`", self.refusal(control, "scope"))
            for entry_point, res in self.entry_points("check", str(path), "--json").items():
                with self.subTest(case=case, entry_point=entry_point):
                    self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                    record = json.loads(res.stdout)
                    self.assertIn(f"uses `{fact}`", self.refusal(record, "scope"))
                    self.assertEqual(record["reasons"], control["reasons"])

    def test_no_collision_accepted_under_lake_name(self) -> None:
        """Control: a book below a second source directory is accepted. It is `Own.Plain`, Lake's
        name for it: one like it may not transcribe `Own`, which contains it."""
        plain = self.write("Book", "Own.Plain", book("Own.Plain", "", REFLEXIVE))
        with self.subTest(case="accepted"):
            self.assertEqual(self.record(0, plain)["scope"], "book")
        within = self.write(
            "Book", "Own.Within",
            book("Own.Within", "", REFLEXIVE, "arta_book transcribing Own"))
        with self.subTest(case="named by Lake"):
            self.assertIn(
                "`Own.Within` is under `Own`", self.refusal(self.record(1, within), "frontend"))
        # `arta_chunk` says the module's name when it refuses it.
        # Lake alone takes `BookXOwn.lean`, beside the directory `Book`, for `Book/Own.lean`.
        # Nor is a file the library's because the way to it goes through the library's directory.
        for module, way in (("Undeclared", "."), ("BookXOwn", "."), ("Undeclared", "Book/Own/../..")):
            path = self.write(way, module, "import ArtaReader\nnamespace U\narta_chunk\n")
            with self.subTest(case="in no library", module=module, way=way):
                self.assertIn("`_stdin` is not", self.refusal(self.record(1, path), "frontend"))


class FileOfAnImportedNameTests(NamedFilesWorkspace):
    """A file that bears the name of a module its imports load is refused, and both are named."""

    libraries = library("Own", ".", "Own")

    def test_file_that_replaces_a_module_its_import_loads(self) -> None:
        """A module of ordinary Lean becomes a book that imports a book built on the module."""
        fact = self.module(
            ".", "Own.Fact", "theorem Own.fact (n : Nat) : n + 0 = n := Nat.add_zero n\n")
        self.module(".", "Own.Between", "import Own.Fact\n")
        fact.write_text(book("Own.Another", "import Own.Between\n", REFLEXIVE.replace(
            "n = n", "n + 0 = n").replace("rfl", "Own.fact n")))
        olean = str(self.olean("Own.Fact"))
        for flags in ((), ("--not-a-book",)):
            for entry_point, res in self.entry_points("check", str(fact), "--json", *flags).items():
                with self.subTest(flags=flags, entry_point=entry_point):
                    self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                    record = json.loads(res.stdout)
                    [reason] = record["reasons"]
                    self.assertEqual(reason["code"], "ambiguous-module", record)
                    for named in (str(fact), olean, "Own.Between"):
                        self.assertIn(named, reason["message"])
        with self.subTest(command="explain"):
            res = self.run_in_project(str(CHECKER / "arta-lean"), "explain", str(fact))
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            self.assertIn(olean, res.stdout)
        # Compiled over the module it replaces, the file imports itself. Lean's loader would follow
        # that until its stack overflows.
        self.compiled(".", "Own.Fact", book("Own.Another", "import Own.Between\n", REFLEXIVE))
        for form in ((), ("--json",)):
            with self.subTest(command="dev scope", form=form):
                res = self.run_in_project(
                    str(CHECKER / "arta-lean"), "dev", "scope", *form, "Own.Fact")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                said = res.stdout if form else res.stderr
                for named in (olean, str(self.olean("Own.Between"))):
                    self.assertIn(named, said)
                if form:
                    [row] = [json.loads(line) for line in res.stdout.splitlines()]
                    self.assertEqual((row["module"], row["reason"]), ("Own.Fact", "ambiguousModule"))

    def test_module_that_imports_itself(self) -> None:
        """A module compiled with an import of its own name is named once, with its file."""
        self.module(".", "Own.Self", "theorem Own.self (n : Nat) : n = n := rfl\n")
        self.compiled(".", "Own.Self", "import Own.Self\n")
        res = self.run_in_project(str(CHECKER / "arta-lean"), "dev", "scope", "Own.Self")
        self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
        said = f"the module `Own.Self` (`{self.olean('Own.Self')}`) imports itself"
        self.assertIn(said, res.stderr)
        self.assertEqual(res.stderr.count("`Own.Self`"), 1, res.stderr)


class LetterCaseTests(NamedFilesWorkspace):
    """A module has the name that its source has on the disk. A disk that ignores letter case, as a Mac's, opens the
    source for other spellings too. On one that does not, no file opens for them."""

    libraries = library("Shop", ".", "Shop") + library("Shelf", ".", "Book")

    def scope(self, code: int, module: str) -> str:
        """What `dev scope` says of `module`, which must exit `code`."""
        res = self.run_in_project(str(CHECKER / "arta-lean"), "dev", "scope", module)
        self.assertEqual(res.returncode, code, res.stderr + res.stdout)
        return res.stderr

    def test_an_import_in_another_letter_case(self) -> None:
        """`import Shop.Leaf` for `Shop/leaf.lean`, in the file itself and in a module that it imports."""
        self.module(".", "Shop.leaf", book("Shop.leaf", "", REFLEXIVE))
        part = self.write(".", "Shop.Part", book("Shop.Part", "import Shop.Leaf\n", REFLEXIVE))
        whole = self.write(".", "Shop.Whole", book("Shop.Whole", "import Shop.Part\n", REFLEXIVE))
        built = self.run_in_project("lake", "build", "+Shop.Whole")
        if not (self.ws_dir / "Shop/Leaf.lean").exists():
            self.assertNotEqual(built.returncode, 0, "this disk has no file for the import")
            return
        self.assertEqual(built.returncode, 0, built.stderr + built.stdout)
        said = "imports `Shop.Leaf`, whose source has the name `Shop.leaf` on the disk: write `import Shop.leaf`"
        self.assertIn(f"the file {said}", self.refusal(self.record(1, part), "misspelled-import"))
        self.assertIn(f"`Shop.Part` {said}", self.refusal(self.record(1, whole), "misspelled-import"))
        for module in ("Shop.Part", "Shop.Whole"):
            self.assertIn(f"`Shop.Part` {said}", self.scope(1, module))
        # The import is written as the message says. The build may keep the file that it wrote for the other spelling.
        self.module(".", "Shop.Part", book("Shop.Part", "import Shop.leaf\n", REFLEXIVE))
        self.assertEqual(self.record(0, part)["status"], "accepted")
        for module in ("Shop.Part", "Shop.leaf"):
            self.assertIn("passes: 1 books", self.scope(0, module))

    def test_a_folder_that_is_renamed(self) -> None:
        """The build keeps the folder's old name, which is no reason to refuse a book that is built again."""
        self.module(".", "Book.Leaf", book("Book.Leaf", "", REFLEXIVE))
        old = self.olean("Book.Leaf").parent
        (self.ws_dir / "Book").rename(self.ws_dir / "book")
        init_external_workspace(
            self.ws_dir, "fileNames", library("Shop", ".", "Shop") + library("Shelf", ".", "book"))
        opened = self.olean("book.Leaf").exists()
        said = self.scope(1, "book.Leaf")
        self.assertIn(f"Remove `{old}`, and build again" if opened else "does not exist", said)
        built = self.run_in_project("lake", "build", "+book.Leaf")
        self.assertEqual(built.returncode, 0, built.stderr + built.stdout)
        self.assertEqual(self.record(0, self.ws_dir / "book/Leaf.lean")["status"], "accepted")
        self.assertIn("passes: 1 books", self.scope(0, "book.Leaf"))
        if opened:
            self.assertIn("the source of `Book.Leaf` has the name `book.Leaf` on the disk: write `book.Leaf`",
                          self.scope(1, "Book.Leaf"))


NARROW = library("Narrow", "Book", "Own")


class HiddenLibraryTests(NamedFilesWorkspace):
    """Lake takes `BookXOwn.lean` for the module `Own` of the library `Narrow`, whose source is
    `Book/Own.lean`, when it asks `Narrow` before the library that the file is in."""

    libraries = library("RealRoot", ".", "BookXOwn") + NARROW

    def test_false_claim_does_not_hide_the_files_library(self) -> None:
        """A book that transcribes the library it is in is refused with the reason `lake build` gives."""
        self.compiled(".", "BookXOwn.Sub", "theorem BookXOwn.Sub.r : True := trivial\n")
        path = self.write(".", "BookXOwn", book(
            "Again", "import BookXOwn.Sub\n", REFLEXIVE, "arta_book transcribing BookXOwn"))
        reason = "`BookXOwn` is under `BookXOwn`"
        built = self.run_in_project("lake", "build", "+BookXOwn")
        self.assertNotEqual(built.returncode, 0, built.stdout)
        self.assertIn(reason, built.stdout + built.stderr)
        for entry_point, res in self.entry_points("check", str(path), "--json").items():
            with self.subTest(entry_point=entry_point):
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                self.assertIn(reason, self.refusal(json.loads(res.stdout), "frontend"))


class HiddenLibraryDeclaredLastTests(HiddenLibraryTests):
    """The same with the two libraries in the other order, in which Lake asks the right one first."""

    libraries = NARROW + library("RealRoot", ".", "BookXOwn")


class HiddenExecutableTests(HiddenLibraryTests):
    """The same with a file that is an executable's root, which Lake seeks after every library."""

    libraries = NARROW + '\n[[lean_exe]]\nname = "tool"\nroot = "BookXOwn"\n'


@dataclass(frozen=True)
class Layout:
    """A file that Lake builds as `module`, and the ways to name it to `check`."""

    case: str
    module: str
    config: str
    """The lakefile's text for it."""
    source: str
    """The file, from the project's directory."""
    given: tuple[str, ...]
    """The paths that `check` is given for the file, from the project's directory."""
    links: tuple[tuple[str, str], ...] = ()
    """Symbolic links, each with the path it stands for, both from the project's directory."""
    target: str = ""
    """The Lake target that builds the file, where `+module` builds another."""
    within: str = ""
    """The modules that the file's book transcribes, its own among them, if not all of its root."""

    @property
    def transcribed(self) -> str:
        return self.within or self.module.split(".")[0]

    @property
    def reason(self) -> str:
        """Why `lake build` and `check` refuse the book when it bears its module's name."""
        return f"`{self.module}` is under `{self.transcribed}`"

    def is_refused(self, ws: Path, built: subprocess.CompletedProcess[str]) -> bool:
        """Whether `built` is a `lake build` in `ws` that refused this very file for that reason."""
        refused = re.findall(r"^error: (.*\.lean):\d+:\d+: (.*)$", built.stdout + built.stderr, re.M)
        # Lake writes `/X.lean` for the file in a source directory that is spelled as nothing.
        places = [place for path, why in refused if self.reason in why
                  for place in (ws / path, ws / path.lstrip("/")) if place.exists()]
        return built.returncode != 0 and any(place.samefile(ws / self.source) for place in places)


@dataclass(frozen=True)
class Project:
    layouts: tuple[Layout, ...]
    src_dir: str = "."
    """The package's `srcDir`, as the lakefile spells it."""
    directory: str = "."
    """The directory that `src_dir` is."""
    links: tuple[tuple[str, str], ...] = ()

    def write(self, ws: Path) -> None:
        """Write the project at `ws`. Each layout's book transcribes the library it is in and imports
        a module of it, so that nothing but the book's own name stands against it."""
        # The last library, which Lake asks first: a layout's own claims every module below its root.
        parts = library(
            "Parts", "Parts", *sorted({f"{layout.transcribed}.Part" for layout in self.layouts}))
        init_external_workspace(
            ws, "layouts", "".join(layout.config for layout in self.layouts) + parts)
        lakefile = ws / "lakefile.toml"
        lakefile.write_text(f"srcDir = {json.dumps(self.src_dir)}\n{lakefile.read_text()}")
        # `Sub/..` needs the directory.
        (ws / "Sub").mkdir()
        for layout in self.layouts:
            within = layout.transcribed
            part = f"theorem {within}.Part.r : True := trivial\n"
            again = book(
                "Again", f"import {within}.Part\n", REFLEXIVE, f"arta_book transcribing {within}")
            for path, text in (
                (ws / self.directory / "Parts" / within.replace(".", "/") / "Part.lean", part),
                (ws / layout.source, again),
            ):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
        links = [*self.links, *(pair for layout in self.layouts for pair in layout.links)]
        for link, meant in links:
            (ws / link).parent.mkdir(parents=True, exist_ok=True)
            (ws / link).symlink_to(ws / meant)

    def builds(self) -> Iterator[tuple[tuple[str, ...], tuple[Layout, ...]]]:
        """The targets of each `lake build`, with the layouts whose modules they build."""
        named = tuple(layout for layout in self.layouts if not layout.target)
        yield tuple(f"+{layout.module}" for layout in named), named
        for layout in self.layouts:
            if layout.target:
                yield (layout.target,), (layout,)


def spellings(ws: Path, directory: str, ignores_case: bool) -> dict[str, str]:
    """Ways to write the project's `directory` in a lakefile. `Link` needs the symbolic link."""
    spelled = {
        "Plain": directory,
        "Dot": f"./{directory}",
        "Slash": f"{directory}/",
        "Up": f"Sub/../{directory}",
        "Absolute": str(ws / directory),
        "Link": f"{directory}Link",
    }
    return spelled | ({"Case": directory.swapcase()} if ignores_case else {})


def spelled_layouts(ws: Path, ignores_case: bool) -> Iterator[Layout]:
    """A library and an executable in a directory of its own, for each spelling of the directory,
    and in the project's directory, spelled as nothing."""
    for kind, declare in (("library", library), ("executable", executable)):
        for spelling in spellings(ws, "", ignores_case):
            module = f"{kind.capitalize()}{spelling}"
            directory = f"{module}Dir"
            src_dir = spellings(ws, directory, ignores_case)[spelling]
            yield Layout(
                f"{kind}, srcDir {spelling}", module, declare(f"{module}Target", src_dir, module),
                f"{directory}/{module}.lean",
                # The directory as the disk spells it, and as the lakefile does if that is another.
                (f"{directory}/{module}.lean",
                 *((f"{src_dir}/{module}.lean",) if spelling in ("Link", "Case") else ())),
                links=((src_dir, directory),) if spelling == "Link" else ())
        module = f"{kind.capitalize()}Empty"
        yield Layout(
            f"{kind}, srcDir Empty", module, declare(f"{module}Target", "", module),
            f"{module}.lean", (f"{module}.lean",))


def other_case_layout() -> Layout:
    """A library whose root the lakefile writes in another letter case than the disk."""
    return Layout(
        "a root in another letter case", "lowered", library("Lowers", "Lowers", "lowered"),
        "Lowers/Lowered.lean", ("Lowers/Lowered.lean", "Lowers/lowered.lean"))


def other_case_link_layout() -> Layout:
    """A link that `check` is given in another letter case than the disk's."""
    return Layout(
        "a link given in another letter case", "Linking.Inner.Leaf",
        library("Linkings", "Linkings", "Linking"), "Raw/Cased/Leaf.lean",
        ("Linkings/Linking/inner/Leaf.lean",), links=(("Linkings/Linking/Inner", "Raw/Cased"),))


def other_case_below_root_layout() -> Layout:
    """A file whose directory `check` is given in another letter case than the disk's."""
    return Layout(
        "a directory given in another letter case", "Cased.Deep.Leaf",
        library("Cases", "Cases", "Cased"), "Cases/Cased/Deep/Leaf.lean",
        ("Cases/Cased/deep/Leaf.lean",), within="Cased.Deep")


def unused_link_layouts() -> tuple[Layout, ...]:
    """Files with a link beside them that the path given does not take, though Lake would build the
    same file through it under another name, which the transcribed modules do not contain."""
    return (
        Layout(
            "an unused link to the file's directory", "Beside.Deep.Low.Leaf",
            library("Besides", "Besides", "Beside"), "Besides/Beside/Deep/Low/Leaf.lean",
            ("Besides/Beside/Deep/Low/Leaf.lean",),
            links=(("Besides/Beside/Low", "Besides/Beside/Deep/Low"),), within="Beside.Deep"),
        Layout(
            "an unused link to the directory it is in", "Looped.Leaf",
            library("Loops", "Loops", "Looped"), "Loops/Looped/Leaf.lean",
            ("Loops/Looped/Leaf.lean",),
            links=(("Loops/Looped/Looped", "Loops/Looped"),), within="Looped.Leaf"),
        Layout(
            "an unused link that is another root", "Rooted.Leaf",
            library("Roots", "Roots", "Other", "Rooted"), "Roots/Rooted/Leaf.lean",
            ("Roots/Rooted/Leaf.lean",), links=(("Roots/Other", "Roots/Rooted"),)),
    )


def numbered_layouts() -> tuple[Layout, ...]:
    """Files beside a root and an executable with a number in their names, which Lean has no file for."""
    return (
        Layout(
            "a library with a numbered root", "Lettered.Leaf",
            library("Letters", "Letters", "Draft.1", "Lettered"), "Letters/Lettered/Leaf.lean",
            ("Letters/Lettered/Leaf.lean",)),
        Layout(
            "an executable beside a numbered one", "Tool",
            executable("tool", "Tools", "Tool") + executable("draft", "Tools", "Draft.2"),
            "Tools/Tool.lean", ("Tools/Tool.lean",)),
    )


def linked_layouts() -> tuple[Layout, ...]:
    """Files reached through a symbolic link at the file, or at a directory inside the library."""
    return (
        Layout(
            "a link in a library to a file in none", "Linked", library("Links", "Links", "Linked"),
            "Raw/Outside.lean", ("Links/Linked.lean", "Raw/Outside.lean"),
            links=(("Links/Linked.lean", "Raw/Outside.lean"),)),
        # The path spells `Book.Alias`, and the file it stands for is the module `Book.Other`.
        Layout(
            "a link in a library to another library's file", "Alias",
            library("Aliases", "Book", "Alias") + library("Others", "Others", "Book"),
            "Others/Book/Other.lean", ("Book/Alias.lean",),
            links=(("Book/Alias.lean", "Others/Book/Other.lean"),)),
        Layout(
            "a link in no library to a library's file", "Kept", library("Keeps", "Keeps", "Kept"),
            "Keeps/Kept.lean", ("Raw/Pointer.lean",),
            links=(("Raw/Pointer.lean", "Keeps/Kept.lean"),)),
        Layout(
            "a linked directory in a library", "Top.Inner.Leaf", library("Tops", "Tops", "Top"),
            "Raw/Leaves/Leaf.lean",
            # The last is the file's real path, which does not go through the link.
            ("Tops/Top/Inner/Leaf.lean", "Tops/Top/../Top/./Inner/Leaf.lean", "Raw/Leaves/Leaf.lean"),
            links=(("Tops/Top/Inner", "Raw/Leaves"),)),
        Layout(
            "a link with another name than its file", "Under.Linked", library("Unders", "Unders", "Under"),
            "Raw/Named.lean", ("Unders/Under/Linked.lean", "Raw/Named.lean"),
            links=(("Unders/Under/Linked.lean", "Raw/Named.lean"),)),
        # One file that is two modules: the path given says which.
        Layout(
            "a linked directory to another of the library", "Twin.Linked.Leaf",
            library("Twins", "Twins", "Twin"), "Twins/Twin/Own/Leaf.lean",
            ("Twins/Twin/Linked/Leaf.lean",), links=(("Twins/Twin/Linked", "Twins/Twin/Own"),)),
        Layout(
            "the directory it stands for", "Twin.Own.Leaf", "", "Twins/Twin/Own/Leaf.lean",
            ("Twins/Twin/Own/Leaf.lean",)),
    )


def shadowed_layouts() -> Iterator[Layout]:
    """Two libraries of one root, each with a file: `+Shadowed` is the file of the one declared last,
    and the other's target builds its own."""
    for case, name, target in (
        ("a library that another shadows", "First", "First"),
        ("the library that shadows it", "Second", ""),
    ):
        yield Layout(
            case, "Shadowed", library(name, name, "Shadowed"), f"{name}/Shadowed.lean",
            (f"{name}/Shadowed.lean",), target=target)


def package_projects(top: Path, ignores_case: bool) -> Iterator[tuple[Path, Project]]:
    """A project below `top` for each spelling of the package's own source directory."""
    for spelling in ("Empty", *spellings(top, "", ignores_case)):
        ws = top / f"package{spelling}"
        directory = "." if spelling == "Empty" else "source"
        src_dir = "" if spelling == "Empty" else spellings(ws, directory, ignores_case)[spelling]
        path = f"{directory}/Book/Packed.lean"
        yield ws, Project(
            (Layout(f"package, srcDir {spelling}", "Packed", library("Packs", "Book", "Packed"),
                    path, (path,)),),
            src_dir, directory, ((src_dir, directory),) if spelling == "Link" else ())


class GeneratedLayoutTests(unittest.TestCase):
    """`check` gives a file the name of the module that Lake builds from it, however the lakefile
    and the disk spell the way to it."""

    def test_check_gives_a_file_the_name_lake_builds_it_under(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, command_pool(6) as pool:
            top = Path(tmp).resolve()
            (top / "case").mkdir()
            ignores_case = (top / "CASE").exists()
            layouts = top / "layouts"
            projects = {
                layouts: Project((
                    *spelled_layouts(layouts, ignores_case), *linked_layouts(), *unused_link_layouts(),
                    *((other_case_layout(), other_case_below_root_layout(), other_case_link_layout())
                      if ignores_case else ()))),
                top / "shadowed": Project(tuple(shadowed_layouts())),
                top / "numbered": Project(numbered_layouts()),
                **dict(package_projects(top, ignores_case)),
            }
            for ws, project in projects.items():
                project.write(ws)

            def build(ws: Path) -> list[tuple[Layout, subprocess.CompletedProcess[str]]]:
                """Each of the project's layouts, with the `lake build` that builds it."""
                runs = [(run_in(ws, "lake", "build", *targets), built)
                        for targets, built in projects[ws].builds()]
                return [(layout, res) for res, built in runs for layout in built]

            for ws, runs in zip(projects, pool.map(build, projects)):
                for layout, res in runs:
                    with self.subTest("lake build", case=layout.case):
                        self.assertTrue(layout.is_refused(ws, res), res.stdout + res.stderr)

            def check(question: tuple[Path, Layout, str]) -> subprocess.CompletedProcess[str]:
                ws, _, given = question
                return run_in(ws, str(CHECKER / "arta-lean"), "check", given, "--json")

            questions = [(ws, layout, given) for ws, project in projects.items()
                         for layout in project.layouts for given in layout.given]
            for (_, layout, given), res in zip(questions, pool.map(check, questions)):
                with self.subTest("check", case=layout.case, given=given.replace(str(top), "…")):
                    self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                    self.assertIn(layout.reason, "\n".join(
                        str(reason["message"]) for reason in json.loads(res.stdout)["reasons"]))
                    self.assertNotIn("PANIC", res.stderr)


if __name__ == "__main__":
    unittest.main()
