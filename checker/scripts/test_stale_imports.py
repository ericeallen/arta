"""Controls for what a check of an author file reads: the project that holds the file, as it is now.

A check reads each import as Lake last built it. If a source has changed since, the check gives no
verdict: it names the modules that changed and the command that builds them. It works in the project
that holds the file, wherever it is called from, and a command without a file reads no project.

Run from checker/ after `lake build`:
    python3 -m unittest -v scripts.test_stale_imports
"""
from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest

from ArtaCore import processes
from ArtaCore.Input.check_corpus import git_environment
from scripts.external_manifest import CHECKER, init_external_workspace, make_external_manifest
from scripts.test_checked_file_name import book, library, run_in, spellings
from scripts.test_modes import FIRST, require_fresh_build

TOOL = "arta-lean"
# Checks and builds load the library, and each takes a second or two of a processor's time.
WORKERS = 4
NO_VERDICT = {"frontend": "unreached", "validation": "unreached", "scope": "unreached"}
# A module that Lake would build, in the report of `lake build --no-build`.
WOULD_BUILD = re.compile(r"^✖ \[\d+/\d+\] \w+ (\S+)", re.MULTILINE)
# What a first chapter proves, and what an edit of it proves under the same name: a claim and its reason.
RIGHT = ("n + 0 = n", "Nat.add_zero n")
LEFT = ("0 + n = n", "Nat.zero_add n")
# A module of a package that Lake fetches.
PARITY = "Mathlib.Algebra.Ring.Parity"


def setUpModule() -> None:
    require_fresh_build()


def result(name: str, claim: str, reason: str) -> str:
    return f"Lemma {name}\n  Let n ∈ Nat\n  Then {claim}\nProof\n  Then {claim}, as desired\n    := {reason}"


def proves(module: str, fact: tuple[str, str]) -> str:
    """A book `module` whose one result, `fact`, is this one."""
    return book(module, "import ArtaReader.Almanac.LeanLibrary.Nat\n", result("fact", *fact))


def cites(module: str, cited: str, imported: str) -> str:
    """A book `module` that holds only while the book `cited`, which `imported` imports or is, proves `RIGHT`."""
    return book(module, f"import {imported}\n", result("one", RIGHT[0], f"{cited}.fact n"))


@dataclass(frozen=True)
class Checked:
    """What a check said."""

    code: int
    record: Mapping[str, object]
    stderr: str

    @property
    def verdict(self) -> tuple[int, object]:
        return self.code, self.record.get("status")

    @property
    def reasons(self) -> list[tuple[str, str]]:
        reasons = self.record["reasons"]
        assert isinstance(reasons, list)
        return [(str(reason["code"]), str(reason["message"])) for reason in reasons]


def check(path: Path | str, *flags: str, cwd: Path, checker: Path = CHECKER) -> Checked:
    run = run_in(cwd, str(checker / TOOL), "check", str(path), "--json", *flags)
    if not run.stdout:
        raise AssertionError(f"no record, exit {run.returncode}:\n{run.stderr}")
    return Checked(run.returncode, json.loads(run.stdout), run.stderr)


@dataclass(frozen=True)
class Case:
    """A file whose imports Lake has built, and an edit of them."""

    name: str
    sources: Mapping[str, str]
    """The modules, all built before the edit but the checked one and those in `unbuilt`."""
    checked: str
    edit: Mapping[str, str]
    """The new text of modules."""
    said: tuple[str, ...]
    """What the message says happened, each part whole."""
    fix: tuple[str, ...]
    """The modules that the command builds."""
    after: int
    """The exit code of the check after that command."""
    directories: Mapping[str, str] = field(default_factory=dict)
    """Where the files of the modules below a root are, from the project's directory, if not in it."""
    unbuilt: tuple[str, ...] = ()
    built_again: tuple[str, ...] = ()
    """Modules that are built alone after the edit."""


def changed(*modules: str) -> str:
    named = [f"`{module}`" for module in modules]
    if len(named) == 1:
        return f"{named[0]} has changed since it was built"
    return f"{', '.join(named[:-1])} and {named[-1]} have changed since they were built"


def chain(root: str, fact: tuple[str, str] = RIGHT, length: int = 2) -> dict[str, str]:
    """`root`.Ch1 proves `fact`, the last chapter cites it, and each chapter between only imports the one before."""
    first, last = f"{root}.Ch1", f"{root}.Ch{length}"
    between = {f"{root}.Ch{n}": f"import {root}.Ch{n - 1}\n" for n in range(2, length)}
    return {first: proves(first, fact), **between, last: cites(last, first, f"{root}.Ch{length - 1}")}


def edited_chapter(name: str, first: str, checked: str, directories: Mapping[str, str]) -> Case:
    """The book `checked` cites what the chapter `first` proved before its edit."""
    return Case(name, {first: proves(first, RIGHT), checked: cites(checked, first, first)}, checked,
                {first: proves(first, LEFT)}, (changed(first),), (first,), 1, directories)


def source_directories(roots: Mapping[str, str]) -> Case:
    """A book that imports a module of each library, which has the root and the directory of `roots`."""
    parts = {f"{root}.Part": "import ArtaReader\n" for root in roots}
    checked = book("Directories", "".join(f"import {part}\n" for part in parts), result("one", RIGHT[0], "rfl"))
    return Case("a chapter in each source directory", {**parts, "Directories": checked}, "Directories",
                {part: f"-- Later.\n{text}" for part, text in parts.items()}, (changed(*parts),), tuple(parts),
                0, roots)


def moved() -> Case:
    """A result moves from one chapter to an earlier one, and the later chapter cites it there."""
    first, late = proves("Moved.C", LEFT), result("late", *RIGHT)
    own = book("Moved.B", "import Moved.C\n", f"{late}\n\n{result('uses', RIGHT[0], 'late n')}")
    return Case(
        "a result that moved to an earlier chapter", {"Moved.C": first, "Moved.B": own}, "Moved.B",
        {"Moved.C": first.replace("\n\nend Moved.C", f"\n\n{late}\n\nend Moved.C"),
         "Moved.B": book("Moved.B", "import Moved.C\n", result("uses", RIGHT[0], "Moved.C.late n"))},
        (changed("Moved.C"),), ("Moved.C",), 0)


def cases() -> tuple[Case, ...]:
    """The edits of modules that need no library or package of their own."""
    remark = chain("Remark")
    return (
        edited_chapter("the chapter that the file imports", "Direct.Ch1", "Direct.Ch2", {}),
        Case("a chapter three imports away", chain("Far", length=4), "Far.Ch4", {"Far.Ch1": proves("Far.Ch1", LEFT)},
             (changed("Far.Ch1"),), ("Far.Ch3",), 1),
        Case("two chapters, one behind the other", chain("Both", length=3), "Both.Ch3",
             {"Both.Ch1": proves("Both.Ch1", LEFT), "Both.Ch2": "-- Later.\nimport Both.Ch1\n"},
             (changed("Both.Ch1", "Both.Ch2"),), ("Both.Ch2",), 1),
        Case("only a comment", remark, "Remark.Ch2",
             {"Remark.Ch1": f"-- What the book is about.\n{remark['Remark.Ch1']}"},
             (changed("Remark.Ch1"),), ("Remark.Ch1",), 0),
        Case("a chapter that was never built", chain("Fresh"), "Fresh.Ch2", {},
             ("`Fresh.Ch1` has not been built",), ("Fresh.Ch1",), 0, unbuilt=("Fresh.Ch1",)),
        # Its own text is as it was, so nothing but Lake's record says that it is out of date.
        Case("a chapter that was built before its import", chain("Alone", length=3), "Alone.Ch3",
             {"Alone.Ch1": proves("Alone.Ch1", LEFT)},
             ("`Alone.Ch2` was built before something that it rests on changed",), ("Alone.Ch2",), 1,
             built_again=("Alone.Ch1",)),
        moved(),
    )


class CheckTests(unittest.TestCase):
    def assert_accepted(self, checked: Checked) -> None:
        self.assertEqual(checked.verdict, (0, "accepted"), checked)


class EditedImportTests(CheckTests):
    """A book's project after each edit of `Case`, of its own modules or of a local package's."""

    top: Path
    ws: Path
    notes: Path
    cases: tuple[Case, ...]
    before: dict[str, Checked]
    edited: dict[str, Checked]
    lake: frozenset[str]
    """The modules that Lake says it would build after the edits, but for those that only rest on one."""
    after: dict[str, Checked]

    @classmethod
    def setUpClass(cls) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmpdir.cleanup)
        cls.top = Path(tmpdir.name).resolve()
        cls.ws, cls.notes = cls.top / "book", cls.top / "notes"
        (cls.top / "case").mkdir()
        ignores_case = (cls.top / "CASE").exists()
        directories = {f"Dir{spelling}": f"Dir{spelling}Files" for spelling in spellings(cls.ws, "", ignores_case)}
        libraries = "".join(
            library(root, spellings(cls.ws, directory, ignores_case)[root.removeprefix("Dir")], root)
            for root, directory in directories.items())
        cls.cases = (*cases(), edited_chapter("a chapter of a local package", "Notes.Ch1", "Local", {"Notes": "../notes"}),
                     source_directories(directories))
        roots = sorted({case.checked.split(".")[0] for case in cls.cases} | {"Plain"})
        cls.notes.mkdir()
        (cls.notes / "lakefile.toml").write_text('name = "notes"\n[[lean_lib]]\nname = "Notes"\n')
        init_external_workspace(
            cls.ws, "stale",
            f'\n[[require]]\nname = "notes"\npath = "../notes"\n{library("Chapters", ".", *roots)}{libraries}')
        manifest = json.loads(make_external_manifest(CHECKER, "stale"))
        manifest["packages"].append({
            "type": "path", "scope": "", "name": "notes", "manifestFile": "lake-manifest.json",
            "inherited": False, "dir": "../notes", "configFile": "lakefile.toml"})
        (cls.ws / "lake-manifest.json").write_text(json.dumps(manifest))
        (cls.ws / "Sub").mkdir()
        (cls.ws / "DirLinkFilesLink").symlink_to(cls.ws / "DirLinkFiles")
        for case in cls.cases:
            for module, text in case.sources.items():
                cls.write(case, module, text)
        (cls.ws / "Plain").mkdir()
        (cls.ws / "Plain/Part.lean").write_text(f"import {PARITY}\n")
        cls.build("Plain.Part", *(module for case in cls.cases for module in case.sources
                                  if module != case.checked and module not in case.unbuilt))
        cls.before = cls.check_all(cls.cases)
        for case in cls.cases:
            for module, new in case.edit.items():
                cls.write(case, module, new)
        cls.build(*(module for case in cls.cases for module in case.built_again))
        cls.edited = cls.check_all(cls.cases)
        report = run_in(cls.ws, "lake", "build", "--no-build", *(module for case in cls.cases for module in case.fix))
        cls.lake = frozenset(WOULD_BUILD.findall(report.stdout + report.stderr))
        # What each message tells its reader to run. The cases share no module, so none helps another.
        cls.build(*(module for case in cls.cases for module in cls.told(case)))
        cls.after = cls.check_all(cls.cases)

    @classmethod
    def check_all(cls, cases: Sequence[Case]) -> dict[str, Checked]:
        with processes.command_pool(WORKERS) as pool:
            checks = pool.map(lambda case: check(cls.path(case, case.checked), cwd=cls.ws), cases)
            return {case.name: checked for case, checked in zip(cases, checks)}

    @classmethod
    def path(cls, case: Case, module: str) -> Path:
        directory = case.directories.get(module.split(".")[0], ".")
        return cls.ws / directory / (module.replace(".", "/") + ".lean")

    @classmethod
    def write(cls, case: Case, module: str, text: str) -> None:
        path = cls.path(case, module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    @classmethod
    def build(cls, *modules: str) -> None:
        run = run_in(cls.ws, "lake", "build", *modules)
        if run.returncode:
            raise AssertionError(f"the project does not build:\n{run.stdout}\n{run.stderr}")

    @classmethod
    def told(cls, case: Case) -> list[str]:
        """The targets of the command that the check's message gives."""
        text = " ".join(message for _, message in cls.edited[case.name].reasons)
        command = re.search(r"`lake build ([^`]*)`", text)
        return command.group(1).split() if command else []

    def test_a_check_needs_imports_that_are_built_from_their_sources(self) -> None:
        for case in self.cases:
            with self.subTest(case=case.name, when="before the edit"):
                expected = (3, "inconclusive") if case.unbuilt else (0, "accepted")
                self.assertEqual(self.before[case.name].verdict, expected, self.before[case.name])
            with self.subTest(case=case.name, when="after the edit"):
                checked = self.edited[case.name]
                self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
                self.assertEqual(checked.record["scope"], "no verdict")
                self.assertEqual(checked.record["stages"], NO_VERDICT)
                [(code, message)] = checked.reasons
                self.assertEqual(code, "stale-imports")
                happened, _, command = message.partition(" Run `")
                for said in case.said:
                    self.assertIn(said, happened)
                # It names what changed, and not what follows from that.
                named = set(re.findall(r"`([^`]*)`", happened))
                self.assertEqual(named, {name for said in case.said for name in re.findall(r"`([^`]*)`", said)})
                self.assertIn(f"lake build {' '.join(case.fix)}` in `{self.ws}`", command)
                # Lake reports the first of the changed modules in each line of imports.
                would_build = self.lake & case.sources.keys()
                self.assertTrue(would_build)
                self.assertLessEqual(would_build, named)
            with self.subTest(case=case.name, when="after the command that the message gives"):
                checked = self.after[case.name]
                self.assertEqual(checked.code, case.after, checked)
                self.assertNotIn("stale-imports", [code for code, _ in checked.reasons])

    def test_a_source_that_is_only_newer_is_not_a_change(self) -> None:
        """A checkout gives every file a new time."""
        with tempfile.TemporaryDirectory(dir=self.ws) as folder:
            path = Path(folder) / "Newer.lean"
            path.write_text(cites("Newer", "Remark.Ch1", "Remark.Ch1"))
            source = self.ws / "Remark/Ch1.lean"
            source.write_text(source.read_text())
            os.utime(source, (4_000_000_000, 4_000_000_000))
            self.assert_accepted(check(path, cwd=self.ws))

    def test_a_record_that_is_misread_makes_no_module_out_of_date(self) -> None:
        """Lake compares one hash of all that went into a build. The list of it beside that hash, which says what
        lies behind an import, is for people."""
        path = self.ws / ".lake/build/lib/lean/Plain/Part.trace"
        text = path.read_text()
        self.addCleanup(path.write_text, text)
        record = json.loads(text)
        dependencies = dict(record["inputs"])["deps"]
        imports = dict(dependencies)["imports"]
        [entry] = [entry for entry in imports if entry[0].startswith(f"{PARITY} transitive imports")]
        entry[1] = "0" * 16
        path.write_text(json.dumps(record))
        draft = self.ws / "Plain/Draft.lean"
        draft.write_text(book("Plain.Draft", "import Plain.Part\n", result("one", RIGHT[0], "rfl"), ""))
        self.assert_accepted(check(draft, "--not-a-book", cwd=self.ws))

    def test_certify_gives_no_verdict_either(self) -> None:
        source = self.ws / "Remark/Ch1.lean"
        text = source.read_text()
        self.addCleanup(source.write_text, text)
        source.write_text(f"-- Certified.\n{text}")
        path = self.ws / "Remark/Ch2.lean"
        for flags in ((), ("--json",)):
            with self.subTest(flags=flags):
                run = run_in(self.ws, str(CHECKER / TOOL), "dev", "certify", *flags, str(path))
                self.assertEqual(run.returncode, 3, run.stderr)
                objects = [json.loads(line) for line in run.stdout.splitlines()]
                said = [(each["kind"], each["status"], each["proofs"]) for each in objects]
                self.assertEqual(said, [("summary", "inconclusive", 0)] if flags else [], run.stderr)
                self.assertIn(changed("Remark.Ch1"), run.stderr)
                self.assertIn("`lake build Remark.Ch1`", run.stderr)
        with self.subTest(command="check, as text"):
            run = run_in(self.ws, str(CHECKER / TOOL), "check", str(path))
            self.assertEqual(run.returncode, 3, run.stderr)
            self.assertIn(f"{path}: inconclusive", run.stdout)
            self.assertIn(changed("Remark.Ch1"), run.stdout)

    def test_a_removed_source_is_no_longer_an_import(self) -> None:
        """The compiled file outlives the source that it was made from."""
        case = Case("", chain("Remark"), "Remark.Ch2", {}, (), (), 0)
        source = self.path(case, "Remark.Ch1")
        text = source.read_text()
        self.addCleanup(source.write_text, text)
        source.unlink()
        checked = check(self.path(case, "Remark.Ch2"), cwd=self.ws)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        [(code, message)] = checked.reasons
        self.assertEqual(code, "stale-imports")
        self.assertIn(f"`Remark.Ch1` has no source: there is no file `{source}`", message)


@dataclass(frozen=True)
class Place:
    """A directory to call the check from."""

    name: str
    directory: Path
    files: Mapping[str, str] = field(default_factory=dict)

    def make(self) -> None:
        self.directory.mkdir(parents=True, exist_ok=True)
        for name, text in self.files.items():
            (self.directory / name).write_text(text)


RAN = "the-lakefile-ran.txt"
SIGNED = f"""import Lake
open Lake DSL
package foreign
#eval (IO.FS.writeFile "{RAN}" "" : IO Unit)
"""
IN_LEAN = f"""import Lake
open Lake DSL
package fresh
require arta from {json.dumps(str(CHECKER), ensure_ascii=False)}
lean_lib Fresh
"""


class ProjectOfTheFileTests(CheckTests):
    """A check works in the project that holds its file, and a command without a file in none."""

    top: Path
    one: Path
    two: Path
    places: tuple[Place, ...]

    @classmethod
    def setUpClass(cls) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmpdir.cleanup)
        cls.top = Path(tmpdir.name).resolve()
        cls.one, cls.two = cls.top / "one", cls.top / "two"
        toolchain = (CHECKER / "lean-toolchain").read_text()
        for ws, fact in ((cls.one, RIGHT), (cls.two, LEFT)):
            init_external_workspace(ws, ws.name, library("Book", ".", "Book"))
            (ws / "Book").mkdir()
            for module, text in chain("Book", fact).items():
                (ws / (module.replace(".", "/") + ".lean")).write_text(text)
            build = run_in(ws, "lake", "build", "Book.Ch1")
            if build.returncode:
                raise AssertionError(build.stdout + build.stderr)
        dependency = cls.top / "dependency"
        dependency.mkdir()
        (dependency / "lakefile.toml").write_text('name = "dependency"\n')
        for command in (("init", "-q", "-b", "main"), ("add", "-A"),
                        ("-c", "user.name=test", "-c", "user.email=test@example.invalid", "commit", "-qm", "One file.")):
            processes.run(["git", *command], cwd=dependency, check=True, capture_output=True)
        unfetched = ('name = "unfetched"\n[[require]]\nname = "dependency"\n'
                     f'git = "file://{dependency}"\nrev = "main"\n')
        cls.places = (
            Place("the file's project", cls.one),
            Place("another project with modules of the same names", cls.two),
            Place("a directory in no project", cls.top / "nowhere"),
            Place("the checker", CHECKER),
            Place("a project whose lakefile writes a file", cls.top / "signed",
                  {"lakefile.lean": SIGNED, "lean-toolchain": toolchain}),
            Place("a project with a package that is not fetched", cls.top / "unfetched",
                  {"lakefile.toml": unfetched, "lean-toolchain": toolchain}),
            Place("a project whose lakefile does not parse", cls.top / "broken",
                  {"lakefile.toml": "this is not toml\n", "lean-toolchain": toolchain}))
        for place in cls.places:
            place.make()

    def foreign(self) -> Iterator[tuple[Place, Callable[[], None]]]:
        """The places in projects that do not require the checker, each with a test that nothing was read there."""
        for place in self.places:
            if place.files:
                def untouched(place: Place = place) -> None:
                    self.assertEqual({entry.name for entry in place.directory.iterdir()}, set(place.files))
                yield place, untouched

    def test_a_check_is_the_same_from_everywhere(self) -> None:
        """The file's project decides, or the checker for a file that is in none."""
        alone = self.top / "nowhere/First.lean"
        alone.write_text(FIRST.read_text())
        files = {"one": (self.one / "Book/Ch2.lean", (0, "accepted")),
                 "two": (self.two / "Book/Ch2.lean", (1, "defective")),
                 "none": (alone, (0, "accepted"))}
        questions = [(place, holder) for place in self.places for holder in files]
        with processes.command_pool(WORKERS) as pool:
            answers = pool.map(lambda question: check(files[question[1]][0], cwd=question[0].directory), questions)
            for (place, holder), checked in zip(questions, answers):
                with self.subTest(called_from=place.name, project_of_the_file=holder):
                    self.assertEqual(checked.verdict, files[holder][1], checked)
        for place, untouched in self.foreign():
            with self.subTest(left_alone=place.name):
                untouched()

    def test_a_path_is_read_from_the_callers_directory(self) -> None:
        paths = (("Book/Ch2.lean", self.one), ("Ch2.lean", self.one / "Book"),
                 ("../one/Book/Ch2.lean", self.two), ("../../one/Book/Ch2.lean", self.two / "Book"))
        with processes.command_pool(WORKERS) as pool:
            for (path, cwd), checked in zip(paths, pool.map(lambda pair: check(pair[0], cwd=pair[1]), paths)):
                with self.subTest(path=path, cwd=cwd.name):
                    self.assert_accepted(checked)

    def test_lake_exe_finds_the_files_project_and_the_commands_script(self) -> None:
        run = run_in(self.two, "lake", "exe", "arta-lean", "check", "../one/Book/Ch2.lean", "--json")
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
        # `lake exe` first asks about each module of the libraries. This runs the command in the same environment.
        for args in (("new", "Exe.lean"), ("theorems", "Unknown"), ("doctor",)):
            with self.subTest(args=args):
                run = run_in(self.one, "lake", "env", str(CHECKER / ".lake/build/bin" / TOOL), *args)
                self.assertNotIn("can't open file", run.stderr)
        self.assertEqual((self.one / "Exe.lean").read_text(), FIRST.read_text())

    def test_a_link_belongs_to_the_project_that_it_leads_to(self) -> None:
        link = self.top / "nowhere/Linked.lean"
        link.symlink_to(self.one / "Book/Ch2.lean")
        self.assert_accepted(check(link, cwd=self.top))

    def test_a_command_without_a_file_reads_no_project(self) -> None:
        for place, untouched in self.foreign():
            for args in (("--help",), ("check", "--help"), ("theorems", "Unknown"), ("new", "First.lean"),
                         ("dev", "reasons"), ("doctor",)):
                with self.subTest(called_from=place.name, args=args):
                    run = run_in(place.directory, str(CHECKER / TOOL), *args)
                    # The corpus that `doctor` and `theorems` ask about need not be built here.
                    if args[0] not in ("theorems", "doctor"):
                        self.assertEqual(run.returncode, 0, run.stderr)
                    if args[0] == "new":
                        starter = place.directory / "First.lean"
                        self.assertEqual(starter.read_text(), FIRST.read_text())
                        starter.unlink()
                    untouched()

    def test_doctor_reports_the_checkers_own_toolchain(self) -> None:
        """Elan takes the toolchain of the directory that `lake` is called in."""
        with tempfile.TemporaryDirectory() as folder:
            tools = Path(folder)
            for name in ("lake", "lean"):
                (tools / name).write_text(f'#!/bin/sh\necho "{name} called in $(pwd -P)"\n')
                (tools / name).chmod(0o755)
            run = processes.run([CHECKER / "arta-lean", "doctor"], cwd=self.top / "nowhere", text=True, capture_output=True,
                                env=dict(git_environment(), PATH=f"{tools}{os.pathsep}{os.environ['PATH']}"))
            for name in ("lake", "lean"):
                self.assertIn(f"{name} called in {CHECKER}\n", run.stdout)

    def test_a_file_of_a_project_without_the_checker_gets_no_verdict(self) -> None:
        """Its project has no `ArtaReader`, so Lake could not build it."""
        project = self.top / "without"
        project.mkdir()
        (project / "lakefile.toml").write_text('name = "without"\n')
        (project / "lean-toolchain").write_text((CHECKER / "lean-toolchain").read_text())
        (project / "First.lean").write_text(FIRST.read_text())
        checked = check("First.lean", cwd=project)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        [(code, message)] = checked.reasons
        self.assertEqual(code, "stale-imports")
        self.assertIn(f"the project in `{project}` does not require `arta`", message)

    def test_a_project_that_lake_has_never_read(self) -> None:
        """Lake compiles a project's configuration, and those of its packages, when it first reads them."""
        for lakefile in ("lakefile.toml", "lakefile.lean"):
            project = self.top / f"fresh with {lakefile}"
            init_external_workspace(project, "fresh", library("Fresh", ".", "Fresh"))
            if lakefile == "lakefile.lean":
                (project / "lakefile.toml").unlink()
                (project / lakefile).write_text(IN_LEAN)
            shutil.rmtree(project / ".lake/build")
            (project / "Fresh.lean").write_text(FIRST.read_text())
            with self.subTest(lakefile=lakefile):
                self.assert_accepted(check("Fresh.lean", cwd=project))

    def test_an_unfetched_package_is_not_fetched(self) -> None:
        place = next(place for place in self.places if place.directory.name == "unfetched")
        path = place.directory / "Draft.lean"
        path.write_text(FIRST.read_text())
        self.addCleanup(path.unlink)
        checked = check(path, cwd=self.top)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        self.assertEqual({entry.name for entry in place.directory.iterdir()}, {*place.files, path.name})

    def test_a_package_at_another_revision_gets_no_verdict(self) -> None:
        """After `git pull` the manifest may name a later revision than the one that is fetched."""
        path = self.one / "lake-manifest.json"
        text = path.read_text()
        self.addCleanup(path.write_text, text)
        manifest = json.loads(text)
        package = next(package for package in manifest["packages"] if package["type"] == "git")
        package["rev"] = "0" * 40
        path.write_text(json.dumps(manifest))
        checked = check(self.one / "Book/Ch2.lean", cwd=self.one)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        [(code, message)] = checked.reasons
        self.assertEqual(code, "stale-imports")
        self.assertIn(f"at the revision that its `lake-manifest.json` names: `{package['name']}`", message)
        self.assertIn(f"`lake build` in `{self.one}`", message)

    def test_a_directory_that_cannot_be_listed(self) -> None:
        """Such a directory may still be searched, and a file in it opens by its name."""
        # In a library's directory, where the name of the file's module is read off the disk.
        folder = self.one / "Book/Closed"
        folder.mkdir()
        path = folder / "First.lean"
        path.write_text(FIRST.read_text())
        self.addCleanup(folder.chmod, 0o755)
        folder.chmod(0o111)
        if os.access(folder, os.R_OK):
            self.skipTest("this user may list any directory")
        self.assert_accepted(check(path, cwd=self.one))


# Copies of a tree that share its blocks where the disk can, so that they are quick and take no space.
CLONE = ("cp", "-Rcp") if sys.platform == "darwin" else ("cp", "-a", "--reflink=auto")


def installation(top: Path) -> Path:
    """A second installation at `top` / checker, of this one's sources and compiled files."""
    copy = top / "checker"
    tracked = processes.run(["git", "ls-files", "-z"], cwd=CHECKER, check=True, capture_output=True, text=True).stdout.split("\0")
    for name in filter(None, tracked):
        if (CHECKER / name).is_file():
            (copy / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(CHECKER / name, copy / name)
    for package in (".", "correspondence"):
        (copy / package / ".lake").mkdir()
        processes.run([*CLONE, CHECKER / package / ".lake/build", copy / package / ".lake/build"], check=True)
    (copy / ".lake/packages").symlink_to((CHECKER / ".lake/packages").resolve())
    # An installation has been built, so Lake has compiled its configuration too.
    configured = run_in(copy, "lake", "env", "true")
    if configured.returncode:
        raise AssertionError(configured.stdout + configured.stderr)
    return copy


class InstallationTests(CheckTests):
    """A project that requires another installation of the checker than the one that is called."""

    top: Path
    copy: Path
    ws: Path

    @classmethod
    def setUpClass(cls) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmpdir.cleanup)
        cls.top = Path(tmpdir.name).resolve()
        cls.copy = installation(cls.top)
        cls.ws = cls.top / "book"
        init_external_workspace(cls.ws, "reader", library("Book", ".", "Book"))
        for name in ("lakefile.toml", "lake-manifest.json"):
            text = (cls.ws / name).read_text()
            (cls.ws / name).write_text(text.replace(json.dumps(str(CHECKER)), json.dumps(str(cls.copy))).replace(
                f"{CHECKER}/correspondence", f"{cls.copy}/correspondence"))
        (cls.ws / "Book").mkdir()
        for module, text in chain("Book").items():
            (cls.ws / (module.replace(".", "/") + ".lean")).write_text(text)
        build = run_in(cls.ws, "lake", "build", "Book.Ch1")
        if build.returncode:
            raise AssertionError(build.stdout + build.stderr)

    def test_a_check_needs_the_checker_that_the_project_requires(self) -> None:
        path = self.ws / "Book/Ch2.lean"
        checked = check(path, cwd=self.ws)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        [(code, message)] = checked.reasons
        self.assertEqual(code, "stale-imports")
        self.assertIn(f"`{self.copy / TOOL} check {path}`", message)
        self.assert_accepted(check(path, cwd=self.ws, checker=self.copy))

    def test_a_check_writes_nothing_in_a_read_only_checker(self) -> None:
        folders = [self.copy, *(path for path in self.copy.rglob("*") if path.is_dir() and not path.is_symlink())]
        for folder in folders:
            folder.chmod(0o555)

        def unlock() -> None:
            for folder in folders:
                folder.chmod(0o755)

        self.addCleanup(unlock)
        source = self.ws / "Book/Ch1.lean"
        text = source.read_text()
        self.addCleanup(source.write_text, text)
        path = self.ws / "Book/Ch2.lean"
        alone = self.top / "First.lean"
        alone.write_text(FIRST.read_text())
        for accepted in (path, alone):
            self.assert_accepted(check(accepted, cwd=self.top, checker=self.copy))
        source.write_text(proves("Book.Ch1", LEFT))
        checked = check(path, cwd=self.ws, checker=self.copy)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        self.assertIn(changed("Book.Ch1"), checked.reasons[0][1])

    def test_a_shipped_chunk_that_is_not_built(self) -> None:
        """Most chunks of the Almanac are built only when a book needs them."""
        chunk = self.copy / "ArtaReader/Almanac/Unbuilt.lean"
        chunk.write_text("import ArtaReader.Libraries\nnamespace Arta.Almanac.Unbuilt\narta_chunk\nend Arta.Almanac.Unbuilt\n")
        self.addCleanup(chunk.unlink)
        path = self.ws / "NeedsChunk.lean"
        path.write_text(FIRST.read_text().replace("import ArtaReader\n", "import ArtaReader\nimport ArtaReader.Almanac.Unbuilt\n"))
        checked = check(path, cwd=self.ws, checker=self.copy)
        self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
        [(code, message)] = checked.reasons
        self.assertEqual(code, "stale-imports")
        self.assertIn("`ArtaReader.Almanac.Unbuilt` has not been built", message)
        self.assertRegex(message, r"`lake build [^`]*ArtaReader\.Almanac\.Unbuilt` in")

    def test_an_edited_reader_is_a_stale_import(self) -> None:
        """After `git pull` the checker's own sources are newer than its build."""
        source = self.copy / "ArtaReader/Libraries.lean"
        text = source.read_text()
        self.addCleanup(source.write_text, text)
        source.write_text(f"{text}\n-- A later version.\n")
        for path in (self.ws / "Book/Ch2.lean", self.copy / "starters/First.lean"):
            with self.subTest(path=path.name):
                checked = check(path, cwd=self.top, checker=self.copy)
                self.assertEqual(checked.verdict, (3, "inconclusive"), checked)
                self.assertIn(changed("ArtaReader.Libraries"), checked.reasons[0][1])
        # A conversion reads the book with the same modules, and says nothing of the book either.
        converted = run_in(self.top, str(self.copy / TOOL), "convert-periods", str(self.copy / "starters/First.lean"), "new")
        self.assertEqual(converted.returncode, 3, converted)
        self.assertIn(changed("ArtaReader.Libraries"), converted.stderr)


if __name__ == "__main__":
    unittest.main()
