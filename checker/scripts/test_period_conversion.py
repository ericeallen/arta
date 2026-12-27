"""Controls of `arta-lean convert-periods` and its driver, `scripts/period_conversion.py`.

`Driver` needs no Lean: its books are in a toy language, and a stand-in for the worker reads them
(`Toy`). `Command` converts books and a manuscript with the built checker. Which points are periods
is tested in `ArtaReader/PeriodConversionControls.lean`.

Run from checker/ after building arta-lean and the release corpus:
    python3 -m unittest -v scripts.test_period_conversion
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
import contextlib
import io
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, NamedTuple
import unittest

from ArtaCore.Examples.release_bundles import ROOT
from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run
from scripts import period_conversion
from scripts.period_conversion import Options, WorkerFailed, Workers
from scripts.test_modes import FIRST, HEADING, PROOF, TARGET, require_fresh_build

BINARY = ROOT / ".lake/build/bin/arta-lean"
LAUNCHER = ROOT / "arta-lean"
PERIOD = "⟪.⟫"
"""Marks a period of an old text."""

# What the driver ends with. The command turns these into 0, 1 and 2, and any other into 3.
DONE, REFUSED, UNKNOWN_THEOREM = 0, 10, 12


def old(marked: str) -> str:
    return marked.replace(PERIOD, ".")


def new(marked: str) -> str:
    return marked.replace(PERIOD, "")


def files_under(root: Path) -> dict[str, bytes]:
    return {str(path.relative_to(root)): path.read_bytes() for path in sorted(root.rglob("*")) if path.is_file()}


class Toy:
    """A worker for books in a toy language. After its imports a file has a sentence on each line, and
    loses the point that ends it. A line `! why` is a fault that is no period, and a line `? why`
    stops the conversion. A manuscript's heading ends before the line `Proof`.

    ``change`` is applied to each reply before it is written.
    """

    def __init__(self, change: Callable[[dict[str, Any]], object] = lambda reply: reply) -> None:
        self.asked: list[tuple[str, dict[str, Any]]] = []
        self.jobs: list[str] = []
        self.change = change

    def __call__(self, request: Path, reply: Path) -> None:
        asked = json.loads(request.read_text(encoding="utf-8"))
        [(kind, body)] = asked["body"].items()
        self.asked.append((kind, body))
        self.jobs.append(asked["job"])
        answer = {"inventory": self.inventory, "module": self.module, "heading": self.heading}[kind](body)
        changed = self.change({**asked, "body": answer})
        reply.write_text(changed if isinstance(changed, str) else json.dumps(changed), encoding="utf-8")

    def modules(self) -> list[dict[str, Any]]:
        return [body for kind, body in self.asked if kind == "module"]

    def inventory(self, body: dict[str, Any]) -> dict[str, Any]:
        own = {file["module"] for file in body["files"]}
        imports = []
        for file in body["files"]:
            lines = [line.removeprefix("import ") for line in file["text"].splitlines() if line.startswith("import ")]
            for line in lines:
                if line.startswith("Missing"):
                    byte = len(file["text"].partition(line)[0].encode())
                    return {"refused": {"module": file["module"],
                                        "fault": {"byte": byte, "message": f"no module {line}"}}}
            imports.append([line for line in lines if line in own])
        return {"inventory": {"imports": imports}}

    def module(self, body: dict[str, Any]) -> dict[str, Any]:
        for compiled in body["imports"]:
            if Path(compiled["olean"]).read_text() != compiled["module"]:
                raise AssertionError(f"{compiled['olean']} is not the module {compiled['module']}")
        result = self.converted(body["file"]["text"])
        if body["olean"] is not None and "converted" in result:
            Path(body["olean"]).write_text(body["file"]["module"])
        return result

    def heading(self, body: dict[str, Any]) -> dict[str, Any]:
        heading, opener, proof = body["text"].partition("Proof")
        result = self.converted(heading)
        if "stopped" in result:
            return result
        fields = result["converted"]
        return {"heading": {**fields, "text": fields["text"] + opener + proof,
                            "proof": len(fields["text"].encode())}}

    @staticmethod
    def converted(text: str) -> dict[str, Any]:
        kept, byte = "", 0
        deletions: list[dict[str, int]] = []
        faults: list[dict[str, object]] = []
        for line in text.splitlines(keepends=True):
            sentence = line.rstrip("\n")
            if line.startswith("?"):
                return {"stopped": {"fault": {"byte": byte, "message": line[2:].rstrip("\n")}, "faults": faults}}
            if line.startswith("!"):
                faults.append({"byte": byte, "message": sentence[2:] + "\nand more"})
            if sentence.endswith(".") and not line.startswith("import"):
                deletions.append({"start": byte, "dot": byte + len(sentence.encode()) - 1})
                line = sentence[:-1] + line[len(sentence):]
            byte += len(sentence.encode()) + 1
            kept += line
        return {"converted": {"text": kept, "deletions": deletions, "faults": faults}}


class Outcome(NamedTuple):
    status: int
    report: str
    progress: str
    """What went to standard error: the progress, or why nothing was converted."""
    output: dict[str, bytes] | None
    """The files of the new directory, if there is one."""


class Driver(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory(prefix="arta-periods-test-")
        self.addCleanup(folder.cleanup)
        self.place = Path(folder.name).resolve()
        self.output = self.place / "converted"

    def book(self, files: Mapping[str, str | bytes], name: str = "book") -> Path:
        root = self.place / name
        for path, content in files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_bytes(content if isinstance(content, bytes) else content.encode())
        return root

    def convert(self, source: Path, *, apply: bool = True, theorem: str | None = None,
                worker: Callable[[Path, Path], None] | None = None) -> Outcome:
        chosen = worker or Toy()
        report, progress = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(report), contextlib.redirect_stderr(progress):
            status = period_conversion.run(Options(source, self.output, theorem, apply), Workers(chosen, chosen))
        output = files_under(self.output) if self.output.is_dir() else None
        return Outcome(status, report.getvalue(), progress.getvalue(), output)

    def refused(self, source: Path, *said: str, worker: Callable[[Path, Path], None] | None = None,
                theorem: str | None = None) -> Outcome:
        """A conversion that ends because of its source, with `said` among its reasons."""
        outcome = self.convert(source, worker=worker, theorem=theorem)
        self.assertEqual((outcome.status, outcome.report, outcome.output), (REFUSED, "", None), outcome)
        for part in said:
            self.assertIn(part, outcome.progress)
        return outcome

    # The result

    def test_only_the_periods_go(self) -> None:
        files = {
            "Book.lean": "import Book.One\nLet n ∈ ℕ⟪.⟫\nSuppose 𝕜 = 1.5⟪.⟫\nThen n = n⟪.⟫",
            "Book/One.lean": "Let é ∈ ℝ⟪.⟫\n\n\tThen é = é⟪.⟫\n",
            "Book/None.lean": "no periods . here\n"}
        given = {path: old(text).encode() for path, text in files.items()}
        expected = {path: new(text).encode() for path, text in files.items()}
        # One file as an editor on Windows writes it.
        bom = b"\xef\xbb\xbf"
        given["Book/One.lean"] = bom + given["Book/One.lean"].replace(b"\n", b"\r\n")
        expected["Book/One.lean"] = bom + expected["Book/One.lean"].replace(b"\n", b"\r\n")
        source = self.book(given)
        (source / "Book/One.lean").chmod(0o640)
        outcome = self.convert(source)
        self.assertEqual((outcome.status, outcome.output), (DONE, expected), outcome)
        self.assertEqual(stat.S_IMODE((self.output / "Book/One.lean").stat().st_mode), 0o640)
        self.assertEqual(files_under(source), given)
        self.assertIn("5 periods", outcome.report)
        self.assertIn("3 files", outcome.report)
        self.assertIn(str(self.output), outcome.report)
        # What is converted has nothing left to convert.
        self.output = self.place / "again"
        again = self.convert(self.place / "converted")
        self.assertEqual((again.status, again.output), (DONE, expected), again)
        self.assertIn("0 periods", again.report)

    def test_one_file(self) -> None:
        source = self.book({"First.lean": "Then n = n.\n", "Second.lean": "Then m = m.\n"}) / "First.lean"
        self.assertEqual(self.convert(source).output, {"First.lean": b"Then n = n\n"})

    def test_a_preview_writes_nothing(self) -> None:
        for name, text, status in (("read", "import Book\nThen n = n.\n! a fault\n", DONE),
                                   ("stopped", "Then n = n.\n? a number\n", REFUSED)):
            with self.subTest(name=name):
                source = self.book({"First.lean": text}, name)
                self.output = self.place / f"{name}-output"
                preview = self.convert(source, apply=False)
                self.assertEqual((preview.status, preview.output), (status, None), preview)
                self.assertFalse(self.output.exists())
                applied = self.convert(source)
                self.assertEqual((applied.status, applied.progress), (status, preview.progress))
                if status == DONE:
                    # Only the line that says what was written differs.
                    [differs] = [(was, is_) for was, is_ in zip(preview.report.splitlines(), applied.report.splitlines(),
                                                               strict=True) if was != is_]
                    self.assertIn("--apply", differs[0])
                    self.assertIn("Wrote", differs[1])

    def test_what_is_no_part_of_the_book(self) -> None:
        source = self.book({"First.lean": "Then n = n.\n", "lakefile.lean": "?", ".git/One.lean": "?",
                            ".lake/packages/Two.lean": "?", "Part/.lake/Three.lean": "?", "notes.txt": "1.",
                            "lakefile.toml": "name = 1.", "Part/lakefile.lean": "?"})
        outcome = self.convert(source)
        self.assertEqual((outcome.status, outcome.output), (DONE, {"First.lean": b"Then n = n\n"}), outcome)

    # Its order

    def test_a_file_comes_after_its_imports(self) -> None:
        source = self.book({
            "A.lean": "import B.Left\nimport B.Right\nThen a.\n", "B/Left.lean": "import Z\nThen l.\n",
            "B/Right.lean": "import Z\nThen r.\n", "Z.lean": "Then z.\n", "C.lean": "Then c.\n"})
        toy = Toy()
        self.assertEqual(self.convert(source, worker=toy).status, DONE)
        kinds = [kind for kind, _ in toy.asked]
        self.assertEqual(kinds, ["inventory"] + ["module"] * 5)
        self.assertEqual([file["module"] for file in toy.asked[0][1]["files"]], ["A", "B.Left", "B.Right", "C", "Z"])
        self.assertEqual(len(set(toy.jobs)), 6)
        steps = [(step["file"]["module"], [compiled["module"] for compiled in step["imports"]], step["olean"] is None)
                 for step in toy.modules()]
        self.assertEqual(steps, [("C", [], True), ("Z", [], False), ("B.Left", ["Z"], False), ("B.Right", ["Z"], False),
                                 ("A", ["Z", "B.Left", "B.Right"], True)])
        self.assertEqual(toy.modules()[0]["file"]["path"], str(source / "C.lean"))

    def test_files_that_import_each_other(self) -> None:
        source = self.book({"A.lean": "import B\n", "B.lean": "import C\n", "C.lean": "import B\n", "D.lean": "import D\n"})
        toy = Toy()
        outcome = self.refused(source, worker=toy)
        self.assertRegex(outcome.progress, r"B\.lean.*C\.lean|C\.lean.*B\.lean|D\.lean")
        self.assertEqual(toy.modules(), [])

    # Faults that are no periods

    def test_faults_that_are_no_periods(self) -> None:
        source = self.book({
            "A.lean": "Then a = a.\n! a is unknown\n", "B.lean": "import A\nThen b.\n", "C.lean": "import B\nThen c.\n",
            "D.lean": "Then d.\n\n! d is unknown\n! é\n"})
        toy = Toy()
        outcome = self.convert(source, worker=toy)
        self.assertEqual(outcome.status, DONE)
        self.assertEqual(outcome.output, {
            "A.lean": b"Then a = a\n! a is unknown\n", "B.lean": b"import A\nThen b\n", "C.lean": b"import B\nThen c\n",
            "D.lean": "Then d\n\n! d is unknown\n! é\n".encode()})
        # A file's grammar is known only if no command failed in what it imports, also through others.
        self.assertEqual({step["file"]["module"]: step["grammarIsKnown"] for step in toy.modules()},
                         {"A": True, "B": False, "C": False, "D": True})
        first = f"{source / 'A.lean'}:2:0: a is unknown"
        for line in (first, f"{source / 'D.lean'}:3:0: d is unknown", f"{source / 'D.lean'}:4:0: é"):
            self.assertIn(line + "\n", outcome.report)
        # Nobody takes the end of a conversion for a verdict.
        last = "\n".join(outcome.report.splitlines()[-3:])
        self.assertIn("3 faults", last)
        self.assertIn("2 files", last)
        self.assertIn("arta-lean check", last)
        self.assertIn(first, last)
        self.assertNotIn("fault", self.convert(self.book({"A.lean": "Then a.\n"}, "good"), apply=False).report)

    def test_a_conversion_that_stops(self) -> None:
        source = self.book({"A.lean": "! a is unknown\n", "B.lean": "import A\nThen b.\n! b\n? Write 1.0 é\n",
                            "C.lean": "import B\n"})
        toy = Toy()
        outcome = self.refused(source, f"{source / 'B.lean'}:4:0: Write 1.0 é", f"{source / 'A.lean'}:1:0: a is unknown",
                               f"{source / 'B.lean'}:3:0: b", worker=toy)
        self.assertEqual([step["file"]["module"] for step in toy.modules()], ["A", "B"])
        self.assertIn("nothing was written", outcome.progress.lower())
        alone = self.refused(self.book({"A.lean": "\n  \n? a number\n"}, "alone"), "A.lean:3:0: a number")
        self.assertNotIn("before", alone.progress)

    # What is no source

    def test_sources_that_cannot_be_converted(self) -> None:
        def link(root: Path) -> None:
            (root / "B.lean").symlink_to(root / "A.lean")

        def linked_directory(root: Path) -> None:
            (root / "Part").symlink_to(root.parent)

        def same_file(root: Path) -> None:
            os.link(root / "A.lean", root / "B.lean")

        def pipe(root: Path) -> None:
            os.mkfifo(root / "B.lean")

        cases: tuple[tuple[str, Mapping[str, str | bytes], Callable[[Path], None], str], ...] = (
            ("a symbolic link", {"A.lean": ""}, link, "B.lean"),
            ("a linked directory", {"A.lean": ""}, linked_directory, "Part"),
            ("one file twice", {"A.lean": ""}, same_file, "B.lean"),
            ("a pipe", {"A.lean": ""}, pipe, "B.lean"),
            ("a carriage return", {"A.lean": b"Then n.\nThen\rm.\r\n"}, lambda _: None, "A.lean:2:4"),
            ("bytes that are no text", {"A.lean": b"Then \xff.\n"}, lambda _: None, "A.lean"),
            ("no files", {"notes.txt": ""}, lambda _: None, "no Lean file"),
            ("a point in a name", {"A.b.lean": ""}, lambda _: None, "A.b.lean"),
            ("a point in a directory's name", {"A.b/C.lean": ""}, lambda _: None, "A.b"))
        for name, files, change, said in cases:
            with self.subTest(name=name):
                source = self.book(files, name.replace(" ", "-"))
                change(source)
                toy = Toy()
                self.refused(source, said, worker=toy)
                self.assertEqual(toy.asked, [])

    def test_a_single_source_that_cannot_be_converted(self) -> None:
        root = self.book({"A.lean": "Then a.\n", "notes.txt": "Then a.\n"})
        (root / "Link.lean").symlink_to(root / "A.lean")
        (self.place / "link").symlink_to(root)
        for source in (root / "Link.lean", root / "notes.txt", self.place / "link"):
            with self.subTest(source=source.name):
                self.refused(source, str(source))
        absent = self.convert(root / "Absent.lean")
        self.assertNotIn(absent.status, (DONE, REFUSED, UNKNOWN_THEOREM), absent)

    def test_names_that_differ_only_in_spelling(self) -> None:
        for one, two in (("Part/A", "part/A"), ("A", "a"), ("\u00c9", "E\u0301")):
            with self.subTest(one=one, two=two), self.assertRaisesRegex(period_conversion.Refused, "file system"):
                period_conversion.check_distinct([Path(f"{one}.lean"), Path("B.lean"), Path(f"{two}.lean")])
        period_conversion.check_distinct([Path("A.lean"), Path("A/A.lean"), Path("B/A.lean")])

    def test_a_book_that_the_worker_refuses(self) -> None:
        source = self.book({"A.lean": "Then a.\n", "B.lean": "import A\nimport Missing\n"})
        self.refused(source, f"{source / 'B.lean'}:2:7: no module Missing")

    # The new directory

    def test_the_output_is_a_new_directory(self) -> None:
        source = self.book({"Part/A.lean": "Then a.\n"})
        (self.place / "file").write_text("kept")
        for output in (self.place, source, source / "new", source / "Part/new", self.place / "file",
                       self.place / "absent/new"):
            for apply in (False, True):
                with self.subTest(output=output, apply=apply):
                    self.output = output
                    toy = Toy()
                    before = files_under(self.place)
                    outcome = self.convert(source, apply=apply, worker=toy)
                    self.assertNotIn(outcome.status, (DONE, REFUSED, UNKNOWN_THEOREM))
                    self.assertEqual((outcome.report, toy.asked), ("", []))
                    self.assertEqual(files_under(self.place), before)

    # The worker

    def fails(self, source: Path, worker: Callable[[Path, Path], None], said: str = "",
              theorem: str | None = None) -> None:
        """A conversion that ends because of its worker, which is none of the source's faults."""
        outcome = self.convert(source, worker=worker, theorem=theorem)
        self.assertNotIn(outcome.status, (DONE, REFUSED, UNKNOWN_THEOREM), outcome)
        self.assertEqual((outcome.report, outcome.output), ("", None), outcome)
        self.assertIn(said, outcome.progress)

    def test_replies_that_are_none(self) -> None:
        source = self.book({"A.lean": "Then é.\nThen b.\n! c\n", "B.lean": "import A\n"})

        def of(kind: str, change: Callable[[dict[str, Any]], object]) -> Toy:
            """A worker that changes the first reply of the constructor `kind`."""
            changed = False

            def once(reply: dict[str, Any]) -> object:
                nonlocal changed
                if changed or kind not in reply["body"]:
                    return reply
                changed = True
                return change(reply)
            return Toy(once)

        def with_fields(kind: str, **fields: object) -> Toy:
            return of(kind, lambda reply: {**reply, "body": {kind: {**reply["body"][kind], **fields}}})

        def deletions(*places: tuple[object, object]) -> Toy:
            return with_fields("converted", deletions=[{"start": start, "dot": dot} for start, dot in places])

        self.assertEqual(self.convert(source, apply=False, worker=deletions((0, 7), (9, 15))).status, DONE)
        for name, worker in {
            "another version": of("converted", lambda reply: {**reply, "version": 2}),
            "another job": of("converted", lambda reply: {**reply, "job": "inventory"}),
            "no text": of("converted", lambda reply: ""),
            "half a text": of("converted", lambda reply: json.dumps(reply)[:40]),
            "a list": of("converted", lambda reply: [reply]),
            "no body": of("converted", lambda reply: {"version": 1, "job": reply["job"]}),
            "a field more": of("converted", lambda reply: {**reply, "more": 1}),
            "an unknown answer": of("converted", lambda reply: {**reply, "body": {"skipped": {}}}),
            "two answers": of("converted", lambda reply: {**reply, "body": {**reply["body"], "stopped": {}}}),
            "an answer to another question": of(
                "converted", lambda reply: {**reply, "body": {"inventory": {"imports": [[], []]}}}),
            "a heading": of("converted", lambda reply: {**reply, "body": {"heading": {
                **reply["body"]["converted"], "proof": 0}}}),
            "no deletions": of("converted", lambda reply: {**reply, "body": {"converted": {
                "text": "Then é\nThen b\n! c\n", "faults": []}}}),
            "too few deletions": deletions((0, 7)),
            "deletions out of order": deletions((9, 15), (0, 7)),
            "a deletion twice": deletions((0, 7), (0, 7), (9, 15)),
            "a deletion of a letter": deletions((0, 6), (9, 15)),
            "a deletion inside a letter": deletions((0, 5), (9, 15)),
            "a deletion past the end": deletions((0, 7), (9, 99)),
            "a deletion before its sentence": deletions((8, 7), (9, 15)),
            "a negative place": deletions((-1, 7), (9, 15)),
            "a place that is no number": deletions((False, 7), (9, 15)),
            "another text": with_fields("converted", text="Then é\nThen b\n! d\n"),
            "a fault past the end": with_fields("converted", faults=[{"byte": 99, "message": "far"}]),
            "a fault inside a letter": with_fields("converted", faults=[{"byte": 6, "message": "in é"}]),
            "a fault without a place": with_fields("converted", faults=[{"message": "lost"}]),
            "a file without imports": with_fields("inventory", imports=[[]]),
            "an import that is no file": with_fields("inventory", imports=[["C"], []]),
            "imports that are no names": with_fields("inventory", imports=[[1], []]),
        }.items():
            with self.subTest(name=name):
                self.fails(source, worker)

    def test_a_reply_or_a_compiled_module_that_is_not_there(self) -> None:
        source = self.book({"A.lean": "Then a.\n", "B.lean": "import A\n"})
        self.fails(source, lambda request, reply: None, "reply")

        class NoModule(Toy):
            def module(self, body: dict[str, Any]) -> dict[str, Any]:
                return super().module({**body, "olean": None})
        self.fails(source, NoModule(), "A")

    def test_worker_processes(self) -> None:
        """A worker's process is started once for a step. Its output is shown only if it fails, and its
        time is limited."""
        request, reply = self.place / "request", self.place / "reply"
        request.write_text("asked")

        def python(code: str, seconds: float = 30) -> period_conversion.Process:
            return period_conversion.Process((sys.executable, "-I", "-c", code), self.place, git_environment(), seconds)

        write = "import sys; print('noise'); open(sys.argv[2], 'w').write(open(sys.argv[1]).read() + '!')"
        shown = io.StringIO()
        with contextlib.redirect_stdout(shown), contextlib.redirect_stderr(shown):
            python(write)(request, reply)
        self.assertEqual((reply.read_text(), shown.getvalue()), ("asked!", ""))
        with self.assertRaisesRegex(WorkerFailed, "(?s)7.*the last words"):
            python("import sys; print('noise ' * 5000, flush=True); print('the last words', file=sys.stderr); sys.exit(7)")(
                request, reply)
        with self.assertRaises(WorkerFailed):
            period_conversion.Process((str(self.place / "absent"),), self.place, {}, 30)(request, reply)
        # Its own children end with it.
        started = self.place / "started"
        child = (f"import subprocess, sys, time; p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)']);"
                 f"open({str(started)!r}, 'w').write(str(p.pid)); time.sleep(60)")
        begun = time.monotonic()
        with self.assertRaisesRegex(WorkerFailed, "2 seconds"):
            python(child, seconds=2)(request, reply)
        self.assertLess(time.monotonic() - begun, 20)
        with self.assertRaises(ProcessLookupError):
            os.kill(int(started.read_text()), 0)

    def test_a_conversion_that_is_ended(self) -> None:
        """A signal to the driver ends its worker, and leaves neither a result nor scratch files."""
        source, scratch, started = self.book({"A.lean": "Then a.\n"}), self.place / "scratch", self.place / "started"
        scratch.mkdir()
        endless = f"import os, time; open({str(started)!r}, 'w').write(f'{{os.getpid()}} '); time.sleep(60)"
        program = f"""
import os, sys
from pathlib import Path
from ArtaCore.processes import run_cli
from scripts.period_conversion import Options, Process, Workers, run
worker = Process((sys.executable, "-c", {endless!r}), Path.cwd(), dict(os.environ))
options = Options(Path({str(source)!r}), Path({str(self.output)!r}), None, True)
sys.exit(run_cli(lambda: run(options, Workers(worker, worker))))
"""
        for number in (signal.SIGTERM, signal.SIGINT):
            with self.subTest(signal=number.name):
                started.write_text("")
                driver = subprocess.Popen([sys.executable, "-c", program], cwd=ROOT, stderr=subprocess.PIPE, text=True,
                                          env={**git_environment(), "TMPDIR": str(scratch)})
                deadline = time.monotonic() + 30
                while not started.read_text().endswith(" ") and driver.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.05)
                driver.send_signal(number)
                _, said = driver.communicate(timeout=30)
                self.assertEqual(driver.returncode, -number, said)
                with self.assertRaises(ProcessLookupError):
                    os.kill(int(started.read_text()), 0)
                self.assertEqual(files_under(scratch), {})
                self.assertFalse(self.output.exists())

    # A manuscript's heading

    def test_a_heading(self) -> None:
        marked = "Theorem 1 é\n  For all v ∈ V, v = v⟪.⟫\n"
        body = "Proof\n  Then v = v.\n  Then 1. = 1.\n"
        for name, proof in (("proof", body), ("parts", "Proof of (a)\n  Let v.\n"), ("bare", "Proof"), ("none", "")):
            for raw in ((old(marked) + proof).encode(), b"\xef\xbb\xbf" + (old(marked) + proof).replace("\n", "\r\n").encode()):
                with self.subTest(name=name, first=raw[:3]):
                    source = self.place / f"{name}.arta"
                    source.write_bytes(raw)
                    self.output = Path(tempfile.mkdtemp(dir=self.place)) / "new"
                    toy = Toy()
                    outcome = self.convert(source, theorem=TARGET, worker=toy)
                    self.assertEqual((outcome.status, outcome.output),
                                     (DONE, {source.name: raw.replace(b"v = v.", b"v = v", 1)}), outcome)
                    self.assertEqual([(kind, step["target"], step["declaring"]) for kind, step in toy.asked],
                                     [("heading", TARGET, "Corpus.Axler.Ch1B")])
                    self.assertIn("1 period", outcome.report)

    def test_a_heading_that_is_none(self) -> None:
        source = self.place / "zero_smul.arta"
        source.write_text("Theorem 1\n  Then v.\n? 1.\nProof\n")
        self.refused(source, f"{source}:3:0: 1.", theorem=TARGET)
        source.write_text("Theorem 1\n  Then v.\nProof\n  Then v.\n")

        def heading(**fields: object) -> Toy:
            return Toy(lambda reply: {**reply, "body": {"heading": {**reply["body"]["heading"], **fields}}})

        for name, worker in {
            "a period in the proof": heading(
                text="Theorem 1\n  Then v\nProof\n  Then v\n",
                deletions=[{"start": 12, "dot": 18}, {"start": 28, "dot": 34}]),
            "no place of the proof": heading(proof=None),
            "a proof past the end": heading(proof=99),
            "a book's answer": Toy(lambda reply: {**reply, "body": {"converted": {
                key: value for key, value in reply["body"]["heading"].items() if key != "proof"}}}),
        }.items():
            with self.subTest(name=name):
                self.fails(source, worker, theorem=TARGET)

    def test_a_theorem_that_is_not_indexed(self) -> None:
        source = self.place / "proof.arta"
        source.write_text("Theorem 1\n")
        toy = Toy()
        outcome = self.convert(source, theorem="absent", worker=toy)
        self.assertEqual((outcome.status, outcome.report, toy.asked), (UNKNOWN_THEOREM, "", []))
        self.assertIn("absent", outcome.progress)
        self.refused(self.book({"A.lean": ""}), "book", theorem=TARGET)


def theorem(name: str, *statement: str, formula: str = "n = n") -> str:
    """A theorem with the sentences `statement`, a line each, and a last one for `formula`."""
    lines = "".join(f"  {sentence}\n" for sentence in (*statement, f"Then {formula}{PERIOD}"))
    return f"Theorem {name}\n{lines}Proof\n  Then {formula}, as desired\n    := rfl\n\n"


def chapter(name: str, body: str, *imports: str) -> str:
    lines = "".join(f"import {module}\n" for module in ("ArtaReader", *imports))
    return f"{lines}\nnamespace {name}\n\narta_book\n\n{body}end {name}\n"


def cached_results() -> dict[Path, int]:
    """What the checker's cache holds, and when each entry was written."""
    return {path: path.stat().st_mtime_ns for path in (ROOT / ".lake/arta-cache").rglob("*")}


class Command(unittest.TestCase):
    """The command with the built checker, from another directory than the checker's."""

    @classmethod
    def setUpClass(cls) -> None:
        require_fresh_build()

    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory(prefix="arta-periods-test-")
        self.addCleanup(folder.cleanup)
        self.place = Path(folder.name).resolve()

    def write(self, files: Mapping[str, str | bytes], name: str = "book") -> Path:
        root = self.place / name
        for path, content in files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_bytes(content if isinstance(content, bytes) else old(content).encode())
        return root

    def invoke(self, expected: int, *args: str | Path, program: Path = LAUNCHER,
               env: Mapping[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        print("arta-lean", *args, flush=True)
        done = run([program, *args], cwd=self.place, capture_output=True, text=True,
                   env={**git_environment(), **(env or {})})
        self.assertEqual(done.returncode, expected, f"stdout:\n{done.stdout}\nstderr:\n{done.stderr}")
        return done

    def converts(self, files: Mapping[str, str], name: str = "book") -> subprocess.CompletedProcess[str]:
        """Converts a book, and checks that it loses the marked periods and nothing else."""
        output = self.place / f"{name}-converted"
        done = self.invoke(0, "convert-periods", "--apply", self.write(files, name), output)
        self.assertEqual({path: text.decode() for path, text in files_under(output).items()},
                         {path: new(text) for path, text in files.items()})
        return done

    def test_both_programs(self) -> None:
        """The launcher and the program it starts convert alike, and the caller's Lean and Lake
        settings, its workspace among them, are none of the conversion's."""
        first = FIRST.read_text(encoding="utf-8")
        marked = first.replace("Let n ∈ Nat\n", f"Let n ∈ Nat{PERIOD}\n").replace("  Then n = n\n", f"  Then n = n{PERIOD}\n", 1)
        self.assertEqual(marked.count(PERIOD), 2)
        self.write({"First.lean": marked, "lakefile.toml": "this is no configuration", "lean-toolchain": "none"}, ".")
        astray = {"LEAN_PATH": "/nowhere", "LEAN_SRC_PATH": "/nowhere", "LEAN_SYSROOT": "/nowhere", "LAKE_HOME": "/nowhere",
                  "ELAN_TOOLCHAIN": "none"}
        for name, program in (("launcher", LAUNCHER), ("program", BINARY)):
            with self.subTest(program=name):
                preview = self.invoke(0, "convert-periods", "First.lean", name, program=program, env=astray)
                self.assertIn("2 periods", preview.stdout)
                self.assertIn("cooperative", preview.stderr)
                self.assertFalse((self.place / name).exists())
                self.invoke(0, "convert-periods", "First.lean", name, "--apply", program=program, env=astray)
                self.assertEqual(files_under(self.place / name), {"First.lean": FIRST.read_bytes()})

    def test_files_that_build_on_each_other(self) -> None:
        """Each file is read with the grammar of those it imports, and each command is run once."""
        runs = self.place / "runs"
        log = (f"#eval show IO Unit from do\n  let file ← IO.FS.Handle.mk {json.dumps(str(runs))} .append\n"
               "  file.putStrLn \"{}\"\n\n")
        # With the notation of `Base`, the point after `⁺` belongs to it.
        after = "n⁺. = n⁺."
        self.converts({
            "Sample.lean": chapter("Sample", log.format("last") + theorem("last", f"Let n ∈ Nat{PERIOD}", formula=after),
                                   "Sample.Left", "Sample.Right"),
            "Sample/Left.lean": chapter("Sample", log.format("left") + theorem("left", f"Let n ∈ Nat{PERIOD}", formula=after),
                                        "Sample.Base"),
            "Sample/Right.lean": chapter("Sample", theorem("right", f"Let n ∈ Nat{PERIOD}", f"Suppose {after}{PERIOD}"),
                                         "Sample.Base"),
            "Sample/Base.lean": chapter("Sample", "postfix:max \"⁺\" => Nat.succ\npostfix:max \"⁺.\" => Nat.succ\n\n"
                                        + log.format("base") + theorem("base", f"Let n ∈ Nat{PERIOD}", f"Suppose n = 1{PERIOD}")),
        })
        self.assertEqual(sorted(runs.read_text().split()), ["base", "last", "left"])

    def test_a_book_that_names_a_cache(self) -> None:
        """Lean stores which attempt proves the theorem, and a conversion stores nothing."""
        cache = self.place / "cache"
        text = (f"import ArtaReader\n\nset_option arta.cache {json.dumps(str(cache))}\n\nset_option maxHeartbeats 0 in\n"
                "theorem found (n : Nat) : n = n := by inspection\n")
        self.converts({"Cached.lean": text})
        self.assertFalse(cache.exists())
        run(["lake", "env", "lean", self.place / "book/Cached.lean"], cwd=ROOT, check=True)
        self.assertNotEqual(files_under(cache), {})

    def test_numbers_keep_their_points(self) -> None:
        self.converts({"Decimals.lean": chapter("Decimals", (
            "def half : Float := 1.\n\n"
            "theorem plain (x : Float) (h : x = 2.) : x = 2. := by\n  have a : Float := 2.\n  let _ := a\n  exact h\n\n"
            + theorem("whole", f"Let n ∈ Nat{PERIOD}", f"Suppose n = 2{PERIOD}")
            + theorem("decimal", f"Let x ∈ Float{PERIOD}", f"Suppose x = 2.5{PERIOD}", formula="x = x")
            + "def later : Float × Float := (1., 2.)\n\n"))})

    def test_a_text_that_another_form_reads(self) -> None:
        """Lean's own numbered theorem takes words for names, and reads this old text to its end."""
        done = self.converts({"Numbered.lean": chapter("Numbered", theorem("3.8 sample (a title)", f"Let n : Nat{PERIOD}"))})
        self.assertNotIn("fault", done.stdout)

    def test_faults_that_are_no_periods(self) -> None:
        done = self.converts({"Faulty.lean": chapter("Faulty", (
            "example : (1 : Nat) = 2 := rfl\n\n" + theorem("next", f"Let n ∈ Nat{PERIOD}")))})
        source = self.place / "book/Faulty.lean"
        last = "\n".join(done.stdout.splitlines()[-3:])
        self.assertIn("\n1 fault left in 1 file: ", last)
        self.assertIn("arta-lean check", last)
        self.assertIn(f"{source}:7:", last)
        self.invoke(1, "check", self.place / "book-converted/Faulty.lean")

    def test_a_notation_whose_command_fails(self) -> None:
        """An old text whose early command fails for another cause than a period: the formulas after it
        read otherwise, or not at all, and lose no point that is no period."""
        def book(*formulas: str) -> str:
            # A book may declare no `postfix` now, so that this command is a fault too, but it does its work.
            return chapter("Marks", "postfix:max \"⁺\" => Nat.succ\n\nopen scoped NoSuchNamespace -- for `⁺.`\n\n"
                           + "".join(theorem(f"sample{number}", f"Let n ∈ Nat{PERIOD}", f"Suppose {formula}{PERIOD}")
                                     for number, formula in enumerate(formulas)))

        # Without the notation the formula is about the successor and its field.
        done = self.converts({"Marks.lean": book("n = 1", "n = n⁺.succ")}, "otherwise")
        self.assertIn("\n2 faults left in 1 file: ", done.stdout)
        # Lean reads a point that no name follows, and refuses it when it elaborates the formula.
        done = self.converts({"Marks.lean": book("n = 1", "n⁺. = n")}, "inside")
        self.assertIn("\n3 faults left in 1 file: ", done.stdout)
        self.assertIn(f"{self.place / 'inside/Marks.lean'}:21:", done.stdout)
        # This point ends the sentence once the period is gone, and only the author knows it is none.
        source = self.write({"Marks.lean": book("n = 1", "n = n⁺.")}, "last")
        done = self.invoke(1, "convert-periods", "--apply", source, self.place / "last-converted")
        self.assertFalse((self.place / "last-converted").exists())
        self.assertEqual(done.stdout, "")
        self.assertIn(f"{source / 'Marks.lean'}:21:", done.stderr)
        self.assertIn("NoSuchNamespace", done.stderr)

    def test_books_that_stop_the_conversion(self) -> None:
        cases = {
            "a number": (chapter("Stop", theorem("sample", f"Let x ∈ Float{PERIOD}", "Suppose x = 1..")), ":9:14: Delete the point, or write 1.0."),
            "text after the end": (chapter("Stop", theorem("sample", f"Let n ∈ Nat{PERIOD}")) + "#exit\nThen n = n.\n",
                                   ":15:0: "),
            "a name of the checker's": ("import ArtaReader.NoSuchModule\n", ":1:7: "),
            "a header that is none": ("import\n", ":2:0: "),
            "a module of several files": ("module\n\nimport ArtaReader\n", ":1:0: ")}
        for name, (text, said) in cases.items():
            with self.subTest(name=name):
                source = self.write({"Stop.lean": text}, name)
                done = self.invoke(1, "convert-periods", source, self.place / "new")
                self.assertIn(f"{source / 'Stop.lean'}{said}", done.stderr)
                self.assertNotIn("came before", done.stderr)
                self.assertEqual(done.stdout, "")

    def test_a_chapter_of_the_installed_almanac(self) -> None:
        """A file of the book stands for the installed module of its name, and no installed module that
        loads this one can be beside it."""
        sets = (ROOT / "ArtaReader/Almanac/Sets.lean").read_text(encoding="utf-8")
        changed = {"ArtaReader/Almanac/Sets.lean": sets + "\ntheorem only_in_this_book : True := trivial\n"}
        client = "import {}\n\nexample : True := only_in_this_book\n"
        done = self.converts({**changed, "Client.lean": client.format("ArtaReader.Almanac.Sets")}, "own")
        self.assertNotIn("fault", done.stdout)
        source = self.write({**changed, "Client.lean": client.format("ArtaReader.Almanac.Functions")}, "beside")
        done = self.invoke(1, "convert-periods", source, self.place / "new")
        self.assertIn(f"{source / 'Client.lean'}:1:7: ", done.stderr)
        self.assertIn("`ArtaReader.Almanac.Sets`", done.stderr)

    def test_names_that_no_book_can_have(self) -> None:
        for path in ("Lean/Own.lean", "ArtaReader/Own.lean", "Mathlib.lean", "two-words.lean", "2nd.lean", "«A».lean"):
            with self.subTest(path=path):
                source = self.write({path: "import ArtaReader\n"}, path.replace("/", "-"))
                done = self.invoke(1, "convert-periods", source, self.place / "new")
                self.assertIn(f"{source / path}:1:0: ", done.stderr)

    def test_a_manuscript(self) -> None:
        heading = HEADING.read_text(encoding="utf-8")
        lines = heading.splitlines(keepends=True)
        self.assertEqual((len(lines), lines[-1]), (3, "Proof\n"))
        statement = "".join([lines[0], lines[1].rstrip("\n") + ".\n"])
        given = {
            "proof.arta.lean": (statement + PROOF.read_text(encoding="utf-8").removeprefix("".join(lines[:2])), 0, ""),
            "zero_smul.arta": (statement + "Proof\n", 0, ""),
            "unfinished": (statement + "Proof of nothing yet. 1.", 0, ""),
            "statement": (statement, 0, ""),
            "second": (statement + "  Then 0 = 0.\nProof\n", 1, ":3:"),
            "word": (statement + "Proofread\n", 1, ":3:0"),
            "two": (statement + statement, 1, ":3:0"),
            "number": (statement.replace("0.\n", "0..\n"), 1, ":2:")}
        stored = cached_results()
        for name, (text, status, said) in given.items():
            with self.subTest(name=name):
                source = self.place / name
                source.write_text(text, encoding="utf-8")
                output = self.place / f"{name}-converted"
                done = self.invoke(status, "convert-periods", "--theorem", "zero_smul", "--apply", source, output)
                if status == 0:
                    self.assertEqual(files_under(output), {name: text.replace(".\n", "\n", 1).encode()})
                    self.assertIn("1 period", done.stdout)
                else:
                    self.assertFalse(output.exists())
                    self.assertIn(f"{source}{said}", done.stderr)
        self.assertEqual(cached_results(), stored)

    def test_arguments(self) -> None:
        book = self.write({"A.lean": "import ArtaReader\n"})
        taken = self.write({"kept": "kept"}, "taken")
        usage = "convert-periods [--apply] [--theorem T] SRC OUT"
        misused: tuple[tuple[str | Path, ...], ...] = (
            ("convert-periods",), ("convert-periods", book), ("convert-periods", book, "new", "more"),
            ("convert-periods", book, "new", "--json"), ("convert-periods", "--theorem", book, "new"),
            ("check", book / "A.lean", "--apply"),
            ("check", book / "A.lean", "--worker"), ("dev", "convert-periods", book, "new"),
            ("convert-periods", "--worker", "--apply", book, "new"),
            ("convert-periods", "--theorem", "no_such_theorem", book / "A.lean", "new"))
        failing: tuple[tuple[str | Path, ...], ...] = ((book, "taken"), (book / "Absent.lean", "new"), (book, "absent/new"))
        for program in (LAUNCHER, BINARY):
            self.assertIn(usage, self.invoke(0, "--help", program=program).stdout)
            shown = self.invoke(0, "convert-periods", "--help", program=program).stdout
            self.assertIn(usage, shown)
            self.assertIn("Lean code runs", shown)
            for args in misused:
                with self.subTest(program=program.name, args=args):
                    self.assertEqual(self.invoke(2, *args, program=program).stdout, "")
            for args in failing:
                with self.subTest(program=program.name, args=args):
                    self.assertEqual(self.invoke(3, "convert-periods", "--apply", *args, program=program).stdout, "")
        self.assertEqual(files_under(taken), {"kept": b"kept"})
        self.assertFalse((self.place / "new").exists())


if __name__ == "__main__":
    unittest.main()
