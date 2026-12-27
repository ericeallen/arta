"""The checks of a release notice what is missing, and do not pass on nothing."""
from __future__ import annotations

from collections.abc import Mapping
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Final
import unittest
from unittest.mock import patch

from ArtaCore.processes import output, run
from scripts import build_modules, diagnostics, readme_paths, right_texts, skill_refs

ROOT: Final = Path(__file__).resolve().parents[1]


def tracked_files() -> list[str]:
    return output(["git", "ls-files", "-z"], cwd=ROOT).split("\0")[:-1]


class LeanFiles(unittest.TestCase):
    """Each Lean file of `checker/` is built, or run by a program, or a text that the checker reads."""

    table: Final = ("# a comment\n"
                    "Book/Control.lean\trun-controls\toff\n"
                    "Book/Driver.lean\tdriver.py\t-\n")
    files: Final = {"Book.lean": "", "Book/Control.lean": "", "Book/Driver.lean": "", "correspondence/Corr/Core.lean": "",
                    "lakefile.lean": "", "correspondence/lakefile.lean": "", "starters/First.lean": "", "README.md": "",
                    "run-controls": "read < controls.tsv", "driver.py": "run('Book/Driver.lean')", "controls.tsv": table}

    def plan(self, files: dict[str, str]) -> list[str]:
        with tempfile.TemporaryDirectory() as folder:
            for name, text in files.items():
                path = Path(folder) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            return build_modules.plan(Path(folder), list(files))

    def test_a_file_without_a_row_is_built(self) -> None:
        self.assertEqual(self.plan(self.files), ["Book", "Corr.Core"])
        self.assertEqual(self.plan({**self.files, "Book/Chapter9.lean": ""}), ["Book", "Book.Chapter9", "Corr.Core"])

    def test_a_row_that_is_wrong_is_refused(self) -> None:
        without_control = {name: text for name, text in self.files.items() if name != "Book/Control.lean"}
        for files, message in (
            (without_control, "Book/Control.lean is no tracked Lean file"),
            ({**self.files, "driver.py": "pass"}, "driver.py does not run Book/Driver.lean"),
            ({**self.files, "run-controls": "exit 0"}, "run-controls does not run Book/Control.lean"),
            ({**self.files, "controls.tsv": self.table + "Book/Driver.lean\tdriver.py\t-\n"}, "two rows"),
            ({**self.files, "controls.tsv": self.table + "Book.lean\tdriver.py\n"}, "expected a file, its program"),
            ({**self.files, "controls.tsv": "# nothing\n"}, "no rows"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.plan(files)

    def test_the_files_of_the_checker(self) -> None:
        modules = build_modules.plan(ROOT, tracked_files())
        self.assertLess({"Corpus.Axler.Ch9D", "ArtaReader.Certify.Quote", "ArtaSemantics.Complete"}, set(modules))

    def test_check_controls_runs_each_file_of_the_table(self) -> None:
        rows = [line.split("\t") for line in (ROOT / "controls.tsv").read_text(encoding="utf-8").splitlines()
                if not line.startswith("#")]
        with tempfile.TemporaryDirectory() as folder:
            tree, tools, log = (Path(folder).resolve() / name for name in ("checker", "tools", "log"))
            tree.mkdir()
            tools.mkdir()
            for name in ("check-controls", "controls.tsv"):
                shutil.copy(ROOT / name, tree / name)
            for stub in (tools / "lake", tools / "python3", tools / "bash", tree / "arta-check", tree / "arta-lean"):
                # It reads its input, as Lean may, so that a list on standard input would lose its rows.
                stub.write_text(f"#!/bin/sh\ncat >/dev/null\necho \"${{ARTA_RECORD_FUZZ--}}\t$*\" >> '{log}'\n",
                                encoding="utf-8")
                stub.chmod(0o755)
            environment = {"PATH": f"{tools}{os.pathsep}{os.environ['PATH']}"}
            done = run(["/bin/bash", tree / "check-controls"], cwd=tree, env=environment, capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            commands = [line.split("\t") for line in log.read_text(encoding="utf-8").splitlines()]
            for file, program, fuzz in rows:
                if program == "check-controls":
                    self.assertEqual([mode for mode, command in commands if file in command.split()], [fuzz], file)
                elif program.endswith(".sh"):
                    self.assertEqual(len([command for _, command in commands if program in command.split()]), 1, program)
            for chunk in ("ElementaryFunctions", "IdentificationLaws", "Polynomial"):
                sweep = f"dev junk ArtaReader.Almanac.{chunk}"
                self.assertEqual([command for _, command in commands].count(sweep), 1, sweep)
            (tree / "controls.tsv").write_text("# nothing\n", encoding="utf-8")
            self.assertNotEqual(run(["/bin/bash", tree / "check-controls"], cwd=tree, env=environment,
                                    capture_output=True).returncode, 0, "it passed without a file to check")


class MetatheoryPaths(unittest.TestCase):
    """The build of `metatheory/` reads the files of the package, and not what else lies in its folder."""

    script: Final = "scripts/check_release_paths.py"

    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.package = Path(folder.name).resolve() / "metatheory"
        (self.package / "scripts").mkdir(parents=True)
        shutil.copy(ROOT.parent / "metatheory" / self.script, self.package / self.script)
        for name in ("README.md", "Arta.lean"):
            (self.package / name).write_text("A line.\n", encoding="utf-8")
        self.environment = {"PATH": os.environ["PATH"], "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}

    def git(self, *arguments: str) -> None:
        run(["git", *arguments], cwd=self.package, env=self.environment, check=True)

    def check(self, **variables: str) -> subprocess.CompletedProcess[str]:
        return run([sys.executable, self.script], cwd=self.package, env=self.environment | variables,
                   capture_output=True, text=True)

    def stray(self) -> None:
        (self.package / ".DS_Store").write_bytes(b"\0\0\0\1Bud1\0\xff\xfe")
        (self.package / "mine.txt").write_text("Mine: /" + "Users/reader/proof.lean\n", encoding="utf-8")

    def test_a_stray_file_is_not_read(self) -> None:
        self.git("init", "-q")
        self.git("add", ".")
        self.stray()
        done = self.check()
        self.assertEqual((done.returncode, done.stdout.split()[:2]), (0, ["Checked", "3"]), done.stderr)
        # Lake runs in a hook, too, where these name another repository.
        author = self.package.parent / "author"
        run(["git", "init", "-q", author], env=self.environment, check=True)
        self.assertEqual(self.check(GIT_DIR=str(author / ".git"), GIT_WORK_TREE=str(author)).stdout, done.stdout)

    def test_a_tracked_file_is_read_and_a_missing_one_is_a_failure(self) -> None:
        self.stray()
        self.git("init", "-q")
        self.git("add", ".")
        self.git("rm", "-q", "--cached", ".DS_Store")
        done = self.check()
        self.assertEqual((done.returncode, done.stderr), (1, "mine.txt:1: local filesystem path\n"))
        (self.package / "mine.txt").unlink()
        done = self.check()
        self.assertEqual((done.returncode, done.stderr), (1, "mine.txt: No such file or directory\n"))

    def test_an_unpacked_copy_is_read_whole(self) -> None:
        done = self.check()
        self.assertEqual((done.returncode, done.stdout.split()[:2]), (0, ["Checked", "3"]), done.stderr)
        self.stray()
        done = self.check()
        self.assertEqual((done.returncode, done.stderr),
                         (1, ".DS_Store: not UTF-8 text\nmine.txt:1: local filesystem path\n"))

    def test_an_empty_folder_is_a_failure(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            done = run([sys.executable, self.package / self.script], cwd=folder, env=self.environment,
                       capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stderr), (1, "no files to check here\n"))


class Listed(unittest.TestCase):
    """What a check passes over is listed, and stands in the list no longer than it has to."""

    def test_a_code_without_an_example_is_listed(self) -> None:
        source = diagnostics.TABLE.read_text(encoding="utf-8")
        rows = json.loads(source)
        self.assertEqual(len(diagnostics.read(source)), len(rows))
        just_written = {**rows[0]["example"], "recorded": None}
        for table, message in (
            ([{**row, "example": None} if row["code"] == "admission" else row for row in rows],
             "admission has no example"),
            ([{**row, "example": just_written} if row["code"] == "timeout" else row for row in rows],
             "lists timeout, which has an example"),
            ([row for row in rows if row["code"] != "timeout"], "lists timeout, which has an example or no row"),
        ):
            with self.subTest(message), self.assertRaisesRegex(ValueError, message):
                diagnostics.read(json.dumps(table))

    def test_a_reference_that_no_document_asks_for_is_listed(self) -> None:
        self.assertEqual(skill_refs.unasked(), [])
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            run(["git", "init", "-q", root], check=True)
            (root / "page.md").write_text("\n".join(skill_refs.markers("closers")) + "\n", encoding="utf-8")
            with patch.object(skill_refs, "ROOT", root):
                self.assertEqual(skill_refs.unasked(), ["closers: page.md asks for it, so it leaves WITHOUT_DOCUMENT"])
                with patch.object(skill_refs, "WITHOUT_DOCUMENT", skill_refs.WITHOUT_DOCUMENT - {"closers", "errors"}):
                    self.assertEqual(skill_refs.unasked(), ["errors: no document asks for it"])


class ReadmePaths(unittest.TestCase):
    """A command that a page prints names paths that the reader has, or the page says that they are not public."""

    tree: Final = readme_paths.Tree(
        frozenset({"README.md", "checker/README.md", "checker/run", "checker/cases/one/case.json", "checker/scripts/a.py",
                   "engine/engine/gate.py", "engine/engine/kernel/README.md", "engine/engine/kernel/build.sh",
                   "engine/engine/worker/README.md", "engine/engine/worker/build.sh", "engine/tests/steps.sh"}),
        {"engine/engine/worker/build.sh": ("engine/worker", "Worker/Main.lean")})

    def absent(self, page: str, text: str) -> list[tuple[int, str]]:
        return [(missing.line, missing.path) for missing in readme_paths.check({page: text}, self.tree).missing]

    def test_paths_that_the_reader_has(self) -> None:
        for page, text in (
            ("README.md", "```sh\ngit clone https://github.com/ericeallen/arta\ncd arta/checker\n./run MyBook.lean\n```\n"
                          "Then:\n\n```sh\n./run cases/one\n```\n"),
            ("checker/README.md", "```sh\npython3 scripts/a.py --out=scripts/a.py cases/one/case.json \\\n  > scripts/a.py\n```\n"),
            ("checker/README.md", "```bash\n/path/to/run \"$work/a.json\" $dir/b https://a/b lean/lean4:v4 MyBook/One.lean\n```\n"),
            ("engine/engine/kernel/README.md", "```bash\n(cd engine && engine/gate.py -d engine/kernel) # not/a/path\n```\n"),
            ("checker/README.md", "The file `scripts/gone.py` is a mention.\n\n```text\nscripts/gone.py\n```\n"),
            ("checker/README.md", "```sh\nmkdir -p .cache && ./run .cache/examples/one\n```\n"),
        ):
            with self.subTest(text):
                self.assertEqual(self.absent(page, text), [])

    def test_paths_that_the_reader_lacks(self) -> None:
        for page, text, missing in (
            ("checker/README.md", "```sh\n./run \\\n  --cases cases/two\n```\n", [(2, "cases/two")]),
            ("checker/README.md", "Run it\nwith `python3 scripts/gone.py`.\n", [(2, "scripts/gone.py")]),
            ("checker/README.md", "```sh\n./run .cache/private/one\n```\n", [(2, ".cache/private/one")]),
            ("checker/README.md", "```sh\ncd gone\n```\n", [(2, "gone")]),
            ("README.md", "```sh\n./run\n```\n", [(2, "./run")]),
            ("engine/engine/worker/README.md", "`build.sh SRC OUT` builds it.\n", [(1, "Worker/Main.lean")]),
        ):
            with self.subTest(text):
                self.assertEqual(self.absent(page, text), missing)

    def test_a_page_may_say_that_a_path_is_not_public(self) -> None:
        command = "```bash\nbash engine/kernel/build.sh --chapter tests/private/run.sh\n```\n"
        for sentence, says in (
            ("The public repository does not include `tests/private/run.sh`.", True),
            ("The public\nrepository includes neither `engine/x.sh` nor `tests/private/`.", True),
            ("The public repository does not hold `tests/*/run.sh`.", True),
            ("The public repository does not have it; leave out `--chapter`.", True),
            ("The public repository includes `tests/private/run.sh`.", False),
            ("This is not in the repository: `tests/private/run.sh`.", False),
            ("The public repository does not include `tests/steps.sh`.", False),
            ("The public repository does not have it.\n\nSee `tests/private/run.sh`.", False),
        ):
            with self.subTest(sentence):
                self.assertEqual(self.absent("engine/engine/kernel/README.md", f"{sentence}\n\n{command}"),
                                 [] if says else [(4 + sentence.count("\n"), "tests/private/run.sh")])

    def test_the_pages_of_the_repository(self) -> None:
        pages, tree = readme_paths.read(ROOT.parent)
        self.assertEqual(readme_paths.faults(readme_paths.check(pages, tree), readme_paths.KNOWN), [])
        # Without the list the two pages of the engine are found, and no other.
        found = readme_paths.faults(readme_paths.check(pages, tree), {})
        self.assertEqual({fault.partition(":")[0] for fault in found}, set(readme_paths.KNOWN), found)
        # The sentences that the engine's next export brings end both entries of the list.
        worker, kernel = readme_paths.KNOWN
        said = {**pages,
                worker: pages[worker] + "\nThe public repository does not include the worker's own modules, "
                                        "`ArtaWorker/*.lean`, so the worker cannot be built there.\n",
                kernel: pages[kernel] + "\nThe public repository does not include these files; there, run the suite "
                                        "without `--chapter`.\n"}
        self.assertEqual(readme_paths.faults(readme_paths.check(said, tree), {}), [])
        self.assertEqual(readme_paths.faults(readme_paths.check(said, tree), readme_paths.KNOWN),
                         [f"{page}: it has this fault no longer, so it leaves KNOWN" for page in (worker, kernel)])

    def test_a_check_of_nothing_is_a_failure(self) -> None:
        nothing = readme_paths.check({"README.md": "No command.\n"}, self.tree)
        self.assertIn("no path in any command", readme_paths.faults(nothing, {}))


class RightTexts(unittest.TestCase):
    """The trial of the checks on right texts passes only if each check of each text came to its end."""

    def reported(self, *lines: Mapping[str, object]) -> tuple[int, str]:
        """The exit and the report for what the Lean program writes of some texts."""
        found = [right_texts.read(json.dumps({"form": "cases", "of": "Nat", **line})) for line in lines]
        with redirect_stdout(StringIO()) as shown:
            return right_texts.report(found), shown.getvalue()

    def test_a_text_that_the_reader_refuses_is_none_of_the_checks(self) -> None:
        refused = {"outcome": "refused", "said": ["reader: no such name"], "text": "Theorem refused"}
        self.assertEqual(self.reported({"outcome": "accepted"}, refused)[0], 0)

    def test_an_error_that_ends_a_check_fails_the_run_and_shows_the_text(self) -> None:
        failed = {"outcome": "failed", "said": ["error: the validator leaves terms"], "text": "Theorem ended"}
        code, shown = self.reported({"outcome": "accepted"}, failed)
        self.assertEqual(code, 1)
        self.assertIn("error: the validator leaves terms", shown)
        self.assertIn("Theorem ended", shown)


if __name__ == "__main__":
    unittest.main()
