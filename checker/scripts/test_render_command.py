"""`arta-lean render`: what it takes, where it writes, what it asks the checker and in which order, what it says, and when
it writes nothing.

The checker is a stand-in that answers from a file, with documents that the real one wrote
(`render_document_fixtures`), and writes down each question. Node.js is a stand-in too. `test_command.py` runs the real
command.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Final
import unittest

from ArtaCore import processes
from ArtaCore.Input.check_corpus import git_environment
from scripts.test_processes import heed_signals

SCRIPTS: Final = Path(__file__).resolve().parent
CHECKER: Final = SCRIPTS.parent
FIXTURES: Final = SCRIPTS / "render_document_fixtures"
RUN_SECONDS: Final = 60

CHECKER_STAND_IN: Final = f"""#!{sys.executable} -I
import hashlib, json, os, pathlib, subprocess, sys, time
here = pathlib.Path(__file__).resolve().parent
arguments = sys.argv[1:]
with (here / "questions.jsonl").open("a", encoding="utf-8") as log:
    print(json.dumps({{"arguments": arguments, "folder": os.getcwd()}}), file=log)
if arguments == ["dev", "verify-digests"]:
    changed = [row["path"] for row in json.load(sys.stdin)
               if hashlib.sha256(pathlib.Path(row["path"]).read_bytes()).hexdigest() != row["sha256"]]
    print(json.dumps({{"changed": changed}}))
    sys.exit(1 if changed else 0)
answers = json.loads((here / "answers.json").read_text(encoding="utf-8"))
unchecked = [option for option in arguments if option == "--unchecked"]
answer = answers[" ".join([*arguments[:2], *unchecked, os.path.realpath(arguments[-1])])]
if answer["starts"]:
    child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep({10 * RUN_SECONDS})"],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    with open(answer["starts"] + ".part", "w", encoding="utf-8") as processes:
        print(os.getpid(), child.pid, file=processes)
    os.replace(answer["starts"] + ".part", answer["starts"])
if answer["waits_for"]:
    deadline = time.monotonic() + {RUN_SECONDS}
    while not os.path.exists(answer["waits_for"]) and time.monotonic() < deadline:
        time.sleep(0.01)
for path in answer["saves"]:
    with open(path, "a", encoding="utf-8") as source:
        source.write("\\n-- saved while the page was made\\n")
sys.stderr.write(answer["errors"])
sys.stdout.write(answer["says"])
sys.exit(answer["code"])
"""

# Temml under Node.js, by name: a formula with BAD in it is one that Temml cannot read.
NODE_STAND_IN: Final = f"""#!{sys.executable} -I
import html, json, sys
if sys.argv[1:] == ["--version"]:
    print("v24.10.0")
else:
    json.dump([{{"error": "ParseError: no such macro"}} if BAD in formula["tex"] else
               {{"mathml": "<math>" + html.escape(formula["tex"]) + "</math>"}} for formula in json.load(sys.stdin)], sys.stdout)
"""

LUALATEX_STAND_IN: Final = f"""#!{sys.executable} -I
import os, pathlib, sys
if os.environ.get("openin_any") == "p":  # with it, LuaLaTeX before TeX Live 2026 cannot open files of its own
    sys.exit("luaotfload | load : FATAL ERROR")
tex = pathlib.Path("proof.tex").read_bytes()
pathlib.Path("proof.log").write_text("typeset", encoding="utf-8")
pathlib.Path("proof.pdf").write_bytes(b"%PDF-1.7 " + tex)
"""


# What `check` says of a file with nothing but text: always for two reasons, since such a file declares no book either.
TEXT_ONLY: Final = ("book-required", "empty")
TEXT_ONLY_REPORT: Final = """\
Arta Lean · author file · scope unchecked
MyBook/Preface.lean: defective — 2 errors
  line 1: this file is missing a book declaration: declare `arta_book` in its namespace, or check it with `--not-a-book`, \
which labels the draft scope unchecked
  no declarations to check
See checker/README.md for the proof rules and examples."""

PAGELESS: Final = ("No page for what holds only imports and plain comments, /- … -/: MyBook.Preface. "
                   "Text in /-! … -/ makes a page.\n")


@dataclass(frozen=True)
class Done:
    code: int
    out: str
    err: str


class Author:
    """An author's Lake project, the folder they stand in, and the two stand-ins."""

    def __init__(self, scratch: Path) -> None:
        self.project = scratch / "project"
        self.tools = scratch / "tools"
        self.bin = scratch / "bin"
        for folder in (self.project / "MyBook", self.tools, self.bin):
            folder.mkdir(parents=True)
        self.tool = self.program(self.tools / "arta-lean", CHECKER_STAND_IN)
        self.node()
        self.answers: dict[str, dict[str, object]] = {}

    @staticmethod
    def program(path: Path, text: str) -> Path:
        path.write_text(text, encoding="utf-8")
        path.chmod(0o755)
        return path

    def node(self, bad: str = "\0") -> None:
        self.program(self.bin / "node", NODE_STAND_IN.replace("BAD", repr(bad)))

    def answer(self, question: str, says: str, *, code: int = 0, errors: str = "", saves: Sequence[Path] = (),
               starts: Path | None = None, waits_for: Path | None = None) -> None:
        """What the checker says to QUESTION. Before that it adds a line to each file of SAVES, starts a process and writes
        its own number and that one's into the file STARTS, and waits until WAITS_FOR exists."""
        self.answers[question] = {"says": says, "code": code, "errors": errors, "saves": [str(path) for path in saves],
                                  "starts": str(starts or ""), "waits_for": str(waits_for or "")}
        (self.tools / "answers.json").write_text(json.dumps(self.answers), encoding="utf-8")

    def _source(self, name: str, text: str) -> Path:
        source = self.project / "MyBook" / f"{name}.lean"
        source.write_text(text, encoding="utf-8")
        self.answer(f"dev chapters {source.resolve()}", json.dumps({"kind": "chapter"}))
        return source

    def chapter(self, name: str, *, chunks: Sequence[str] = (), **others: object) -> Path:
        """The chapter `MyBook.NAME`, whose text and document are the fixture NAME's; the checker accepts it, and takes
        CHUNKS on trust."""
        source = self._source(name, (FIXTURES / "sources" / f"{name}.lean").read_text(encoding="utf-8"))
        document = json.loads((FIXTURES / f"{name}.json").read_text(encoding="utf-8"))
        self._accept(source, {**document, "module": f"MyBook.{name}"}, chunks, others)
        return source

    def _accept(self, source: Path, document: object, chunks: Sequence[str], others: Mapping[str, object]) -> None:
        check = {"status": "accepted", "scope": "book", "target": str(source), "summary": "2 results checked",
                 "reasons": [], "optOuts": [], "externalChunks": list(chunks), **({"externalChunkWarning": "Inspect them."} if chunks else {})}
        self.answer(f"dev render-document {source.resolve()}", json.dumps({
            "kind": "checked", "leanVersion": "4.36.0", "assumes": [], "supposes": [], "check": check,
            "document": document, **others}))

    def refused(self, name: str, report: str, code: int) -> Path:
        """The chapter `MyBook.NAME`, which the checker does not accept, for the verdict of the exit status CODE."""
        source = self.chapter(name)
        self._refuse(source, report, code, "sentence")
        return source

    def _refuse(self, source: Path, report: str, code: int, *reasons: str) -> None:
        status = {1: "defective", 2: "unsupported", 3: "inconclusive"}[code]
        check = {"status": status, "scope": "no verdict" if code == 3 else "book", "target": str(source),
                 "summary": f"{len(reasons)} error(s)",
                 "reasons": [{"code": reason, "message": "", "span": None} for reason in reasons]}
        self.answer(f"dev render-document {source.resolve()}", json.dumps({
            "kind": "checked", "check": check, "report": report, "sourceSha256": sha256(source), "document": None,
        }), code=code)

    def draft(self, name: str) -> Path:
        """The chapter `MyBook.NAME`, whose document the checker writes without a check."""
        source = self.chapter(name)
        checked = json.loads(str(self.answers[f"dev render-document {source.resolve()}"]["says"]))
        self.unchecked(source, checked["document"])
        return source

    def unchecked(self, source: Path, document: object) -> None:
        """What the checker writes for SOURCE when it is asked for no check."""
        self.answer(f"dev render-document --unchecked {source.resolve()}",
                    json.dumps({"kind": "unchecked", "document": document}))

    def text_only(self, name: str, reasons: Sequence[str] = TEXT_ONLY, command: str = "", tex: Sequence[str] = ()) -> Path:
        """The chapter `MyBook.NAME`: an import, a text, a note to the authors, a comment with each formula of TEX, and
        COMMAND. The checker refuses it for REASONS, accepts it if there are none, as when it declares its book, and writes
        its document when it is asked for no check."""
        document = json.loads((FIXTURES / "quoted_and_proved.json").read_text(encoding="utf-8"))
        elements = document["elements"][:3]

        def add(kind: str, text: str, **fields: object) -> None:
            start = elements[-1]["span"]["end"]
            elements.append({"kind": kind, "text": text, "span": {"start": start, "end": start + len(text)}, **fields})

        add("whitespace", "\n\n")
        start = elements[-1]["span"]["end"]
        add("comment", "-- For us.", commentKind="line", isLicenseHeader=False, inline=[
            {"kind": "commentDelim", "span": {"start": start, "end": start + 2}},
            {"kind": "prose", "span": {"start": start + 2, "end": start + 10}}])
        for formula in tex:
            add("whitespace", "\n\n")
            start = elements[-1]["span"]["end"]
            add("comment", f"-- `{formula}`", commentKind="line", isLicenseHeader=False, inline=[
                {"kind": "commentDelim", "span": {"start": start, "end": start + 2}},
                {"kind": "whitespace", "span": {"start": start + 2, "end": start + 3}},
                {"kind": "commentTex", "span": {"start": start + 3, "end": start + 5 + len(formula)}, "tex": formula}])
        if command:
            add("whitespace", "\n\n")
            line = "".join(element["text"] for element in elements).count("\n") + 1
            add("setup", command, line=line, disclosures=[])
        source = self._source(name, "".join(element["text"] for element in elements))
        document |= {"elements": elements, "module": f"MyBook.{name}", "namespace": None, "sourceLabel": source.name,
                     "sourceBytes": source.stat().st_size, "sourceSha256": sha256(source)}
        self.unchecked(source, document)
        if reasons:
            self._refuse(source, TEXT_ONLY_REPORT, 1, *reasons)
        else:
            self._accept(source, document, (), {})
        return source

    def book(self, *chapters: Path, import_files: Sequence[Path] = (), pageless: Sequence[str] = (),
             elsewhere: Sequence[str] = (), left_out: Mapping[str, Sequence[str]] | None = None) -> Path:
        """The file `MyBook.lean`, which imports CHAPTERS, some through IMPORT_FILES, and ELSEWHERE. PAGELESS names those of
        IMPORT_FILES that lead to no chapter. LEFT_OUT says which modules of the project a chapter imports and the book does
        not."""
        root = self.project / "MyBook.lean"
        root.write_text("".join(f"import MyBook.{path.stem}\n" for path in chapters), encoding="utf-8")
        self.answer(f"dev chapters {root.resolve()}", json.dumps({
            "kind": "book",
            "chapters": [{"module": f"MyBook.{path.stem}", "path": str(path),
                          "leftOut": [f"MyBook.{name}" for name in (left_out or {}).get(path.stem, ())]}
                         for path in chapters],
            "importFiles": [{"path": str(path), "sha256": sha256(path)} for path in (root, *import_files)],
            "pageless": [f"MyBook.{name}" for name in pageless],
            "elsewhere": list(elsewhere)}))
        return root

    def questions(self) -> list[str]:
        """What the checker was asked, in order: `chapters`, `render-document NAME`, `verify-digests`."""
        log = self.tools / "questions.jsonl"
        rows = [json.loads(line)["arguments"] for line in log.read_text(encoding="utf-8").splitlines()] if log.exists() else []
        return [f"render-document {Path(row[-1]).stem}" if row[1] == "render-document" else row[1] for row in rows]

    def folders(self) -> list[str]:
        """The folder in which the checker was asked each question."""
        rows = (self.tools / "questions.jsonl").read_text(encoding="utf-8").splitlines()
        return [json.loads(row)["folder"] for row in rows]

    def asked(self, question: str) -> list[list[str]]:
        rows = (self.tools / "questions.jsonl").read_text(encoding="utf-8").splitlines()
        return [row["arguments"] for row in map(json.loads, rows) if question in row["arguments"]]

    def command(self, *arguments: str | Path) -> list[str]:
        return [sys.executable, "-I", str(SCRIPTS / "render_command.py"), "--tool", str(self.tool), *map(str, arguments)]

    def environment(self, path: Path | None = None) -> Mapping[str, str]:
        return {**git_environment(), "PATH": str(path or self.bin)}

    def render(self, *arguments: str | Path, folder: Path | None = None, path: Path | None = None) -> Done:
        """Run the command in FOLDER, the project's unless given, with the programs of PATH alone."""
        done = processes.run(self.command(*arguments), cwd=folder or self.project, env=self.environment(path),
                             capture_output=True, text=True, timeout=RUN_SECONDS, check=False)
        return Done(done.returncode, done.stdout, done.stderr)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def alive(process: int) -> bool:
    try:
        os.kill(process, 0)
    except ProcessLookupError:
        return False
    return True


def entries(folder: Path) -> list[str]:
    return sorted(str(path.relative_to(folder)) for path in folder.rglob("*"))


class RenderCommand(unittest.TestCase):
    maxDiff = None

    def setUp(self) -> None:
        scratch = tempfile.TemporaryDirectory(prefix="arta-render-command-")
        self.addCleanup(scratch.cleanup)
        self.scratch = Path(scratch.name).resolve()
        self.author = Author(self.scratch)

    def three_chapters(self) -> tuple[Path, Path, Path]:
        return (self.author.chapter("quoted_and_proved"), self.author.chapter("citations"),
                self.author.chapter("supposed"))

    def nothing_new(self, before: list[str]) -> None:
        self.assertEqual(entries(self.author.project), before)

    def wait_until(self, holds: Callable[[], bool], seconds: float = RUN_SECONDS) -> None:
        deadline = time.monotonic() + seconds
        while not holds():
            self.assertLess(time.monotonic(), deadline, "it did not come about in time")
            time.sleep(0.01)

    def none_lives(self, started: Path) -> None:
        """The checker and the process that it started are gone, whose numbers it wrote into STARTED."""
        processes = [int(process) for process in started.read_text(encoding="utf-8").split()]
        self.assertEqual(len(processes), 2)
        try:
            self.wait_until(lambda: not any(map(alive, processes)), seconds=5)
        finally:
            for process in filter(alive, processes):
                os.kill(process, signal.SIGKILL)

    # What is written, and where.

    def test_a_chapter_becomes_a_page_beside_the_author(self) -> None:
        source = self.author.chapter("quoted_and_proved")
        done = self.author.render("MyBook/quoted_and_proved.lean")
        self.assertEqual((done.code, done.out), (
            0, "Wrote quoted_and_proved.html. To read it, open it in a web browser.\n"), done.err)
        page = (self.author.project / "quoted_and_proved.html").read_text(encoding="utf-8")
        self.assertIn("<title>quoted_and_proved</title>", page)
        self.assertIn("Arta checked every step of the two proofs on this page.", page)
        self.assertEqual(self.author.questions(),
                         ["chapters", "render-document quoted_and_proved", "verify-digests"])
        self.assertEqual(self.author.asked("render-document"),
                         [["dev", "render-document", "--junk=fail", str(source)]],
                         "the check is that of `arta-lean check FILE`")

        elsewhere = self.scratch / "elsewhere"
        elsewhere.mkdir()
        done = self.author.render(source, folder=elsewhere)
        self.assertEqual((done.code, entries(elsewhere)), (0, ["quoted_and_proved.html"]), done.err)
        self.assertEqual(self.author.folders(), [str(self.author.project)] * 3 + [str(elsewhere)] * 3,
                         "the checker runs where the author stands, as for `arta-lean check`")
        done = self.author.render(source, "-o", "Two.html", folder=elsewhere)
        self.assertEqual((done.code, done.out), (0, "Wrote Two.html. To read it, open it in a web browser.\n"), done.err)
        self.assertEqual((elsewhere / "Two.html").read_text(encoding="utf-8"), page)

    def test_a_book_becomes_a_folder_in_the_order_of_its_imports(self) -> None:
        self.author.book(*self.three_chapters())
        done = self.author.render("MyBook.lean")
        self.assertEqual((done.code, done.out), (
            0, "Wrote MyBook-html (3 chapters). To read it, open MyBook-html/index.html in a web browser.\n"), done.err)
        book = self.author.project / "MyBook-html"
        self.assertEqual(entries(book), [
            "MyBook.citations.html", "MyBook.quoted_and_proved.html", "MyBook.supposed.html", "index.html"])
        front = (book / "index.html").read_text(encoding="utf-8")
        self.assertIn("<title>MyBook</title>", front)
        listed = re.findall(r'<tr><td><a href="([^"]*)">([^<]*)</a></td><td><code>([^<]*)</code>', front)
        self.assertEqual(listed, [(f"MyBook.{name}.html", name, f"MyBook.{name}")
                                  for name in ("quoted_and_proved", "citations", "supposed")])
        middle = (book / "MyBook.citations.html").read_text(encoding="utf-8")
        self.assertIn('<a href="MyBook.quoted_and_proved.html">← Prev</a>', middle)
        self.assertIn('<a href="MyBook.supposed.html">Next →</a>', middle)
        self.assertEqual(self.author.questions(), [
            "chapters", "render-document quoted_and_proved", "render-document citations", "render-document supposed",
            "verify-digests"])
        done = self.author.render("MyBook.lean", "-o", "Second")
        self.assertEqual((done.code, entries(self.author.project / "Second")), (0, entries(book)), done.err)

    def test_an_import_from_another_project_gets_no_page_and_is_named(self) -> None:
        self.author.book(self.author.chapter("citations"), elsewhere=["OtherBook.Chapter1", "Mathlib.Order.Basic"])
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertIn("No page for what is not in this project: OtherBook.Chapter1, Mathlib.Order.Basic\n", done.err)
        self.assertEqual(entries(self.author.project / "MyBook-html"), ["MyBook.citations.html", "index.html"])

    def test_a_module_that_only_a_chapter_imports_gets_no_page_and_is_named(self) -> None:
        """Such as a chapter that the author has forgotten to import into the book."""
        self.author.book(self.author.chapter("citations"), self.author.chapter("supposed"), left_out={
            "citations": ["Forgotten"], "supposed": ["Forgotten", "Signs"]})
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertTrue(done.err.startswith("No page for what only a chapter imports: MyBook.Forgotten, MyBook.Signs\n["),
                        done.err)

    def preface(self) -> Path:
        """`MyBook.Preface`, whose text is a plain comment."""
        path = self.author.project / "MyBook" / "Preface.lean"
        path.write_text("import ArtaReader\n\n/- # Preface\n\nTo the reader. -/\n", encoding="utf-8")
        return path

    def test_a_preface_in_a_plain_comment_gets_no_page_and_is_named(self) -> None:
        self.author.book(self.author.chapter("citations"), import_files=[self.preface()], pageless=["Preface"])
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertTrue(done.err.startswith(f"{PAGELESS}[1/1] MyBook.citations: checking\n"), done.err)
        self.assertEqual(entries(self.author.project / "MyBook-html"), ["MyBook.citations.html", "index.html"])

    def test_a_draft_is_not_checked_and_every_page_says_so(self) -> None:
        for name in ("quoted_and_proved", "citations"):
            self.author.draft(name)
        self.author.book(*(self.author.project / "MyBook" / f"{name}.lean" for name in ("quoted_and_proved", "citations")))
        done = self.author.render("--draft", "MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertIn("[1/2] MyBook.quoted_and_proved: reading, without a check\n", done.err)
        self.assertRegex(done.err, r"\[1/2\] MyBook\.quoted_and_proved: read \(\d+ s\)\n")
        book = self.author.project / "MyBook-html"
        for name in ("quoted_and_proved", "citations"):
            self.assertIn("A draft. Nothing on this page has been checked.",
                          (book / f"MyBook.{name}.html").read_text(encoding="utf-8"))
        self.assertIn("A draft. No page of this book has been checked.",
                      (book / "index.html").read_text(encoding="utf-8"))
        self.assertEqual([row[2:-1] for row in self.author.asked("render-document")], [["--junk=fail", "--unchecked"]] * 2)

    def test_only_shows_the_results_asked_for(self) -> None:
        self.author.chapter("quoted_and_proved")
        whole, part = (self.author.render("MyBook/quoted_and_proved.lean", *options)
                       for options in ((), ("--only", "2.1", "--only", "2.2", "-o", "part.html")))
        self.assertEqual((whole.code, part.code), (0, 0), whole.err + part.err)
        shown = [set(re.findall(r"Theorem (2\.\d)", (self.author.project / name).read_text(encoding="utf-8")))
                 for name in ("quoted_and_proved.html", "part.html")]
        self.assertTrue({"2.1", "2.2"} <= shown[1] < shown[0], shown)

        before = entries(self.author.project)
        done = self.author.render("MyBook/quoted_and_proved.lean", "--only", "9.9", "-o", "none.html")
        self.assertEqual((done.code, done.out), (1, ""), done.err)
        self.assertIn("9.9", done.err)
        self.assertIn("2.1", done.err, "it names what the chapter has")
        self.nothing_new(before)

    def test_a_chapter_becomes_a_pdf_without_node(self) -> None:
        self.author.chapter("quoted_and_proved")
        programs = self.scratch / "TeX alone"
        programs.mkdir()
        self.author.program(programs / "lualatex", LUALATEX_STAND_IN)
        done = self.author.render("MyBook/quoted_and_proved.lean", "--pdf", "--only", "2.1", path=programs)
        self.assertEqual((done.code, done.out), (
            0, "Wrote quoted_and_proved.pdf. To read it, open it in a PDF viewer.\n"), done.err)
        pdf = (self.author.project / "quoted_and_proved.pdf").read_text(encoding="utf-8")
        self.assertTrue(pdf.startswith("%PDF-1.7 "))
        self.assertIn("Theorem 2.1", pdf)
        self.assertNotIn("Theorem 2.2", pdf)

    def test_a_text_only_chapter_of_a_book_gets_its_page(self) -> None:
        self.author.book(self.author.text_only("Preface"), self.author.chapter("quoted_and_proved"))
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertRegex(done.err, r"\[1/2\] MyBook\.Preface: checking\n\[1/2\] MyBook\.Preface: text only \(\d+ s\)\n")
        book = self.author.project / "MyBook-html"
        page = (book / "MyBook.Preface.html").read_text(encoding="utf-8")
        self.assertIn("This chapter is text only. Arta checked nothing in it.", page)
        self.assertIn("Two theorems quoted from a book", page)
        front = (book / "index.html").read_text(encoding="utf-8")
        self.assertIn("Arta checked every step of the two proofs in this book.", front)
        self.assertIn("<td>text only</td>", front)

    def test_a_text_only_file_is_refused_alone_and_shown_as_a_draft(self) -> None:
        source = self.author.text_only("Preface")
        done = self.author.render("MyBook/Preface.lean")
        self.assertEqual((done.code, done.out), (1, ""), done.err)
        self.assertTrue(done.err.endswith(
            f"{TEXT_ONLY_REPORT}\nMyBook/Preface.lean holds text, so it was taken for a chapter. The file of a book holds only "
            "imports and plain comments, /- … -/.\nNothing is written.\n"), done.err)
        done = self.author.render(source, "--draft")
        self.assertEqual(done.code, 0, done.err)
        self.assertIn("A draft. Nothing on this page has been checked.",
                      (self.author.project / "Preface.html").read_text(encoding="utf-8"))

    def test_a_text_only_chapter_with_another_fault_stops_the_book(self) -> None:
        """The second is not empty, as one with a macro and no theorem. The others hold a command, for which the check has
        no reason of its own."""
        for reasons, command in (((*TEXT_ONLY, "spelling"), ""), (("book-required",), ""), (TEXT_ONLY, "open Nat"),
                                 (TEXT_ONLY, "set_option maxHeartbeats 0"), (TEXT_ONLY, "variable (n : Nat)")):
            with self.subTest(reasons=reasons, command=command):
                self.author.book(self.author.text_only("Preface", reasons, command), self.author.chapter("citations"))
                before = entries(self.author.project)
                done = self.author.render("MyBook.lean")
                self.assertEqual((done.code, done.out), (1, ""), done.err)
                self.assertIn(TEXT_ONLY_REPORT, done.err)
                self.nothing_new(before)

    def test_a_part_with_a_title_cannot_lose_its_chapters(self) -> None:
        """Its title makes a chapter of `Part1`, a file that imports two others: the book would lack the two, whether the
        check accepts such a file, refuses it as text only, or is not asked."""
        for reasons, options in ((TEXT_ONLY, []), ((), []), (TEXT_ONLY, ["--draft"])):
            with self.subTest(reasons=reasons, options=options):
                part = self.author.text_only("Part1", reasons)
                self.author.book(part, left_out={"Part1": ["citations", "supposed"]})
                before = entries(self.author.project)
                done = self.author.render("MyBook.lean", *options)
                self.assertEqual((done.code, done.out), (1, ""), done.err)
                self.assertTrue(done.err.endswith(
                    f"{part} holds only text, and the book has no page of what it imports: MyBook.citations, MyBook.supposed. "
                    "Import them in MyBook.lean too, or put the text in a chapter that does not import them.\n"
                    "Nothing is written.\n"), done.err)
                self.nothing_new(before)

    def test_an_accepted_chapter_of_text_says_that_it_proves_nothing(self) -> None:
        self.author.book(self.author.text_only("Preface", ()), self.author.chapter("quoted_and_proved"))
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        book = self.author.project / "MyBook-html"
        self.assertIn("Nothing is proved on this page.", (book / "MyBook.Preface.html").read_text(encoding="utf-8"))
        self.assertIn("<td>no proof</td>", (book / "index.html").read_text(encoding="utf-8"))

    def test_a_book_of_text_alone_proves_nothing(self) -> None:
        self.author.book(self.author.text_only("Preface"))
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertIn("Nothing is proved in this book.",
                      (self.author.project / "MyBook-html" / "index.html").read_text(encoding="utf-8"))

    def test_a_text_only_chapter_that_changes_between_the_two_questions_stops_the_book(self) -> None:
        source = self.author.text_only("Preface")
        self.author.book(source, self.author.chapter("citations"))
        self.author.unchecked(source, json.loads((FIXTURES / "supposed.json").read_text(encoding="utf-8")))
        before = entries(self.author.project)
        done = self.author.render("MyBook.lean")
        self.assertEqual((done.code, done.out), (1, ""), done.err)
        self.assertTrue(done.err.endswith(f"{source} has changed since it was read.\nRun the command again.\n"
                                          "The later chapter was not checked. Nothing is written.\n"), done.err)
        self.nothing_new(before)

    def test_chunks_on_trust_go_to_the_check_and_stand_on_the_pages(self) -> None:
        trusting, plain = self.author.chapter("quoted_and_proved", chunks=["Mine.Notation"]), self.author.chapter("citations")
        self.author.book(trusting, plain)
        done = self.author.render("MyBook.lean", "--trust-chunks", "Mine", "--trust-chunks=Ours.Words,Ours.Sums")
        self.assertEqual(done.code, 0, done.err)
        self.assertEqual([row[2:-1] for row in self.author.asked("render-document")],
                         [["--junk=fail", "--trust-chunks=Mine,Ours.Words,Ours.Sums"]] * 2)
        said = "The check took on trust one file that this {} may use: Mine.Notation."
        book = self.author.project / "MyBook-html"
        pages = {name: (book / name).read_text(encoding="utf-8") for name in entries(book)}
        self.assertIn(said.format("page"), pages["MyBook.quoted_and_proved.html"])
        self.assertIn("The check says of it: “Inspect them.”", pages["MyBook.quoted_and_proved.html"])
        self.assertIn(said.format("book"), pages["index.html"])
        self.assertIn(", 1 file taken on trust</td>", pages["index.html"])
        self.assertNotIn("on trust", pages["MyBook.citations.html"])

    # What is refused before anything is checked.

    def test_a_chapter_whose_page_would_be_the_front_page_is_refused(self) -> None:
        root = self.author.book(self.author.chapter("citations"))
        answer = json.loads(str(self.author.answers[f"dev chapters {root.resolve()}"]["says"]))
        answer["chapters"][0]["module"] = "Index"
        self.author.answer(f"dev chapters {root.resolve()}", json.dumps(answer))
        done = self.author.render("MyBook.lean")
        self.assertEqual((done.code, done.out), (2, ""), done.err)
        self.assertIn("index.html", done.err)
        self.assertEqual(self.author.questions(), ["chapters"])

    def test_an_existing_destination_is_refused_before_any_check(self) -> None:
        self.author.book(self.author.chapter("citations"))
        project = self.author.project
        (project / "citations.html").write_text("notes", encoding="utf-8")
        (project / "MyBook-html").mkdir()
        (project / "link").symlink_to("nowhere")
        before = entries(project)
        for arguments, name in (
                (["MyBook/citations.lean"], "citations.html"), (["MyBook.lean"], "MyBook-html"),
                (["MyBook.lean", "-o", "citations.html"], "citations.html"),
                (["MyBook/citations.lean", "-o", "MyBook/citations.lean"], "MyBook/citations.lean"),
                (["MyBook/citations.lean", "-o", "link"], "link"),
                (["MyBook/citations.lean", "-o", "absent/page.html"], "absent")):
            with self.subTest(arguments=arguments):
                done = self.author.render(*arguments)
                self.assertEqual((done.code, done.out), (2, ""), done.err)
                self.assertIn(name, done.err)
                self.assertIn("-o", done.err)
        self.assertEqual(set(self.author.questions()), {"chapters"})
        self.nothing_new(before)
        self.assertEqual((project / "citations.html").read_text(encoding="utf-8"), "notes")

    def test_what_is_for_one_chapter_is_refused_for_a_book(self) -> None:
        self.author.book(*self.three_chapters())
        for option in (["--pdf"], ["--only", "2.1"]):
            with self.subTest(option=option):
                done = self.author.render("MyBook.lean", *option)
                self.assertEqual((done.code, done.out), (2, ""), done.err)
                self.assertIn(option[0], done.err)
                self.assertIn("MyBook/quoted_and_proved.lean", done.err, "it names a chapter")
        self.assertEqual(set(self.author.questions()), {"chapters"})

    def test_a_book_without_a_chapter_in_this_project_is_refused(self) -> None:
        def refused(named: str) -> None:
            done = self.author.render("MyBook.lean")
            self.assertEqual((done.code, done.out, done.err), (
                2, "", f"{named}MyBook.lean imports no chapter of its own project, so there is no page to make.\n"))
        self.author.book()
        refused("")
        self.author.book(elsewhere=["OtherBook.Chapter1"])
        refused("No page for what is not in this project: OtherBook.Chapter1\n")
        self.author.book(import_files=[self.preface()], pageless=["Preface"])
        refused(PAGELESS)

    def test_a_chapter_that_is_missing_is_named_before_any_check(self) -> None:
        root = self.author.book(self.author.chapter("citations"))
        said = "MyBook.lean imports MyBook.Chapter9, which cannot be read: no such file or directory"
        self.author.answer(f"dev chapters {root.resolve()}", json.dumps({"error": said}), code=1)
        done = self.author.render("MyBook.lean")
        self.assertEqual((done.code, done.out, done.err), (1, "", f"{said}\n"))
        self.assertEqual(self.author.questions(), ["chapters"])

    def test_without_its_programs_it_says_what_to_install_and_checks_nothing(self) -> None:
        self.author.chapter("citations")
        empty = self.scratch / "empty"
        empty.mkdir()
        for option, program in (([], "https://nodejs.org"), (["--pdf"], "lualatex")):
            with self.subTest(option=option):
                done = self.author.render("MyBook/citations.lean", *option, path=empty)
                self.assertEqual((done.code, done.out), (3, ""), done.err)
                self.assertIn(program, done.err)
        self.assertEqual(set(self.author.questions()), {"chapters"})

    def test_a_draft_takes_nothing_on_trust(self) -> None:
        self.author.draft("citations")
        done = self.author.render("MyBook/citations.lean", "--draft", "--trust-chunks", "Mine")
        self.assertEqual((done.code, done.out, done.err), (
            2, "", "arta-lean render: --trust-chunks goes to the check, and --draft leaves the check out. "
                   "See arta-lean render --help.\n"))
        self.assertEqual(self.author.questions(), [])

    def test_arguments(self) -> None:
        self.author.chapter("citations")
        for arguments in ([], ["MyBook/citations.lean", "--drafts"], ["MyBook/citations.lean", "--dra"],
                          ["MyBook/citations.lean", "MyBook.lean"], ["MyBook/citations.lean", "--only"],
                          ["MyBook/citations.lean", "--prose-strict"]):
            with self.subTest(arguments=arguments):
                done = self.author.render(*arguments)
                self.assertEqual((done.code, done.out), (2, ""), done.err)
                self.assertIn("arta-lean render --help", done.err)
        self.assertEqual(self.author.questions(), [])

    # What is refused after a check.

    def test_a_chapter_that_is_not_accepted_ends_the_book_with_the_words_and_the_code_of_its_check(self) -> None:
        first, last, more = (self.author.chapter(name) for name in ("quoted_and_proved", "supposed", "claims"))
        for code, ended, said in (
                (1, "refused", "book\nMyBook/citations.lean: defective — 1 error\n  line 7: `:=` does not begin its own line"),
                (2, "refused", "book\nMyBook/citations.lean: unsupported — 1 error\n  line 7: this release reads no such form"),
                (3, "no verdict", "no verdict\nMyBook/citations.lean: inconclusive — Could not complete the check.\n"
                                  "  MyBook.supposed has changed since it was built")):
            report = f"Arta Lean · author file · {said}"
            refused = self.author.refused("citations", report, code)
            for chapters, later in (
                    ((first, refused, last, more), "The 2 later chapters were not checked. Nothing is written.\n"),
                    ((first, refused, last), "The later chapter was not checked. Nothing is written.\n"),
                    ((first, refused), "Nothing is written.\n")):
                with self.subTest(code=code, chapters=len(chapters)):
                    self.author.book(*chapters)
                    before = entries(self.author.project)
                    done = self.author.render("MyBook.lean")
                    self.assertEqual((done.code, done.out), (code, ""), done.err)
                    self.assertRegex(done.err, rf"\[2/{len(chapters)}\] MyBook\.citations: {ended} \(\d+ s\)\n")
                    self.assertTrue(done.err.endswith(f"{report}\n{later}"), done.err)
                    self.assertEqual(self.author.questions()[-2:],
                                     ["render-document quoted_and_proved", "render-document citations"])
                    self.nothing_new(before)
            with self.subTest(code=code, alone=True):
                done = self.author.render("MyBook/citations.lean")
                self.assertEqual((done.code, done.out), (code, ""), done.err)
                self.assertTrue(done.err.endswith(f"{report}\nNothing is written.\n"), done.err)

    def test_a_folder_given_for_a_chapter_is_refused_in_the_words_of_its_check(self) -> None:
        for folder in (self.author.project, Path("/")):
            with self.subTest(folder=folder):
                self.author.answer(f"dev chapters {folder}", json.dumps({"kind": "chapter"}))
                self.author.answer(f"dev render-document {folder}", json.dumps(
                    {"kind": "checked", "report": f"cannot read {folder}", "document": None}), code=1)
                done = self.author.render("." if folder == self.author.project else folder)
                self.assertEqual((done.code, done.out), (1, ""), done.err)
                self.assertTrue(done.err.endswith(f"cannot read {folder}\nNothing is written.\n"), done.err)

    def test_a_destination_that_appears_meanwhile_stays_as_it_is(self) -> None:
        source = self.author.chapter("citations")
        question, project = f"dev render-document {source.resolve()}", self.author.project
        for file, out in ((source, "citations.html"), (self.author.book(source), "MyBook-html")):
            with self.subTest(out=out):
                self.author.answer(question, str(self.author.answers[question]["says"]), saves=[project / out])
                done = self.author.render(file)
                self.assertEqual((done.code, done.out), (2, ""), done.err)
                self.assertIn(out, done.err)
                self.assertEqual((project / out).read_text(encoding="utf-8"), "\n-- saved while the page was made\n")

    def test_an_accepted_chapter_without_a_document_is_reported_with_its_reason(self) -> None:
        self.author.chapter("citations", document=None, documentError="line 3 is in no element")
        done = self.author.render("MyBook/citations.lean")
        self.assertEqual((done.code, done.out), (1, ""), done.err)
        self.assertTrue(done.err.endswith("line 3 is in no element\nNothing is written.\n"), done.err)

    def test_a_page_that_cannot_be_made_is_named_with_its_reason(self) -> None:
        self.author.book(self.author.chapter("citations"), self.author.chapter(
            "supposed", assumes=[{"declaration": "Supposed.x", "source": "Book\u202eX", "item": "Theorem 1"}]))
        done = self.author.render("MyBook.lean")
        self.assertEqual((done.code, done.out), (1, ""), done.err)
        self.assertRegex(done.err, r"(?m)^supposed\.lean: .*U\+202E")
        self.assertTrue(done.err.endswith("Nothing is written.\n"), done.err)

    def test_a_checker_that_gives_no_answer_is_no_verdict(self) -> None:
        """A crash, or an answer of another shape, is reported with what the checker wrote, never taken for a page."""
        source = self.author.chapter("citations")
        root = self.author.book(source)
        chapters, document = f"dev chapters {root.resolve()}", f"dev render-document {source.resolve()}"
        sound = {question: str(self.author.answers[question]["says"]) for question in (chapters, document)}
        book = json.loads(sound[chapters])
        before = entries(self.author.project)
        for question, says, code, expected in (
                (chapters, "", 134, 134), (chapters, "[]", 0, 1), (chapters, '{"kind": "novel"}', 0, 1),
                (chapters, '{"error": "no such file"}', 0, 1),
                *((chapters, json.dumps({name: value for name, value in book.items() if name != missing}), 0, 1)
                  for missing in book),
                (chapters, json.dumps({**book, "chapters": [{"module": "MyBook.citations"}]}), 0, 1),
                (chapters, json.dumps({**book, "chapters": [{**book["chapters"][0], "leftOut": [1]}]}), 0, 1),
                (chapters, json.dumps({**book, "surprise": 1}), 0, 1),
                (document, "", 134, 134), (document, "Segmentation fault", 0, 1), (document, "[]", 0, 1),
                (document, "{}", 0, 1), (document, sound[document], 134, 134)):
            with self.subTest(question=question.split()[1], says=says[:60], code=code):
                for each, answer in sound.items():
                    self.author.answer(each, answer)
                self.author.answer(question, says, code=code, errors="stack overflow detected\n")
                done = self.author.render("MyBook.lean")
                self.assertEqual((done.code, done.out), (expected, ""), done.err)
                self.assertIn("stack overflow detected", done.err)
                self.assertNotIn("Traceback", done.err)
                self.nothing_new(before)

    def test_a_check_that_hangs_is_ended_and_is_no_verdict(self) -> None:
        """The checker never ends its answer. Its two hours are over after three seconds, for this one question."""
        source, started = self.author.chapter("citations"), self.scratch / "started"
        self.author.answer(f"dev render-document {source.resolve()}", "", starts=started, waits_for=self.scratch / "never")
        before = entries(self.author.project)
        impatient = """
import sys
sys.path.insert(0, sys.argv.pop(1))
import arta_render, render_command
patient, limit = arta_render.ask, arta_render.CHECK_TIMEOUT_S
def ask(tool, *arguments, **options):
    arta_render.CHECK_TIMEOUT_S = 3 if "render-document" in arguments and limit == 7200 else limit
    return patient(tool, *arguments, **options)
arta_render.ask = ask
sys.exit(render_command.main(sys.argv[1:]))
"""
        done = processes.run([sys.executable, "-I", "-c", impatient, str(SCRIPTS), "--tool", str(self.author.tool),
                              str(source)], cwd=self.author.project, env=self.author.environment(), capture_output=True,
                             text=True, timeout=RUN_SECONDS, check=False)
        self.none_lives(started)
        self.assertEqual((done.returncode, done.stdout), (3, ""), done.stderr)
        self.assertRegex(done.stderr, r"\[1/1\] .*: no answer \(\d+ s\)\n")
        self.assertIn(f"{source}: the checker gave no answer in 3 s\n", done.stderr)
        self.assertTrue(done.stderr.endswith("Nothing is written.\n"), done.stderr)
        self.nothing_new(before)

    def test_a_signal_ends_the_checker_and_what_it_started(self) -> None:
        """Ctrl-C, a request to end, and a closed terminal, while a check runs that has a child of its own."""
        heed_signals(self)
        source = self.author.chapter("citations")
        for each in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.subTest(signal=each.name):
                started = self.scratch / each.name
                self.author.answer(f"dev render-document {source.resolve()}", "", starts=started,
                                   waits_for=self.scratch / "never")
                before = entries(self.author.project)
                with subprocess.Popen(self.author.command(source), cwd=self.author.project,
                                      env=self.author.environment(), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                      text=True) as run:
                    self.wait_until(started.exists)
                    run.send_signal(each)
                    out, err = run.communicate(timeout=RUN_SECONDS)
                self.none_lives(started)
                self.assertEqual((run.returncode, out), (-each, ""), err)
                self.assertNotIn("Traceback", err)
                self.nothing_new(before)

    def test_a_run_that_ignores_a_closed_terminal_goes_on(self) -> None:
        """As under `nohup`, which starts it so."""
        source, started, read = self.author.chapter("citations"), self.scratch / "started", self.scratch / "go on"
        question = f"dev render-document {source.resolve()}"
        self.author.answer(question, str(self.author.answers[question]["says"]), starts=started, waits_for=read)
        with subprocess.Popen(self.author.command(source), cwd=self.author.project, env=self.author.environment(),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                              preexec_fn=lambda: signal.signal(signal.SIGHUP, signal.SIG_IGN)) as run:
            self.wait_until(started.exists)
            run.send_signal(signal.SIGHUP)
            read.touch()
            out, err = run.communicate(timeout=RUN_SECONDS)
        self.none_lives(started)
        self.assertEqual((run.returncode, out), (
            0, "Wrote citations.html. To read it, open it in a web browser.\n"), err)

    def test_a_source_that_changes_meanwhile_stops_the_pages(self) -> None:
        """Each file is saved while a later chapter is checked: a chapter, the book's own file, one that it imports."""
        first, last = self.author.chapter("citations"), self.author.chapter("supposed")
        part = self.author.project / "MyBook" / "Part1.lean"
        part.write_text("import MyBook.citations\n", encoding="utf-8")
        for place in (first, self.author.project / "MyBook.lean", part):
            with self.subTest(place=place.name):
                root = self.author.book(first, last, import_files=[part])
                shutil.copyfile(FIXTURES / "sources" / "citations.lean", first)
                self.author.answer(f"dev render-document {last.resolve()}",
                                   str(self.author.answers[f"dev render-document {last.resolve()}"]["says"]), saves=[place])
                before = entries(self.author.project)
                done = self.author.render(root)
                self.assertEqual((done.code, done.out), (1, ""), done.err)
                self.assertTrue(done.err.endswith(
                    f"{place} has changed since it was read.\nRun the command again.\nNothing is written.\n"), done.err)
                self.nothing_new(before)

    def test_a_formula_that_cannot_be_set_is_named_with_its_line(self) -> None:
        self.author.book(self.author.chapter("citations"), self.author.chapter("quoted_and_proved"))
        self.author.node(bad="=")
        before = entries(self.author.project)
        done = self.author.render("MyBook.lean")
        self.assertEqual((done.code, done.out), (1, ""), done.err)
        for name in ("citations", "quoted_and_proved"):
            self.assertRegex(done.err, rf"MyBook\.{name}, line \d+: .*=.*: ParseError: no such macro\n")
        self.assertTrue(done.err.endswith("Nothing is written.\n"), done.err)
        self.nothing_new(before)

    def test_each_formula_of_a_comment_that_no_typesetter_may_read_is_named_with_its_line(self) -> None:
        """All of them in one run, in every chapter: the author waits for the check of the whole book each time."""
        tex = (r"\input{notes}", r"\alpha", r"\hdashline")
        chapters = [self.author.text_only(name, (), tex=tex) for name in ("One", "Two")]
        self.author.book(*chapters)
        self.author.program(self.author.bin / "lualatex", LUALATEX_STAND_IN)
        before = entries(self.author.project)
        for arguments, of in ((["MyBook.lean"], chapters), (["MyBook/One.lean"], chapters[:1]),
                              (["MyBook/One.lean", "--pdf"], chapters[:1])):
            with self.subTest(arguments):
                done = self.author.render(*arguments)
                self.assertEqual((done.code, done.out), (1, ""), done.err)
                self.assertEqual(re.findall(r"(?m)^MyBook\.(\w+), line (\d+): `(.*)`: comment math is outside .*$", done.err), [
                    (path.stem, str(1 + text[:text.index(formula)].count("\n")), formula)
                    for path in of for text in [path.read_text(encoding="utf-8")] for formula in (tex[0], tex[2])])
                self.assertTrue(done.err.endswith("Nothing is written.\n"), done.err)
                self.nothing_new(before)

    # What it says meanwhile.

    def test_progress_names_each_chapter_as_its_check_starts_and_ends(self) -> None:
        self.author.book(*self.three_chapters())
        done = self.author.render("MyBook.lean")
        self.assertEqual(done.code, 0, done.err)
        self.assertEqual(re.sub(r"\(\d+ s\)", "(T s)", done.err), "".join(
            f"[{k}/3] MyBook.{name}: checking\n[{k}/3] MyBook.{name}: accepted (T s)\n"
            for k, name in enumerate(("quoted_and_proved", "citations", "supposed"), start=1)) + "Making the pages\n")

    def test_progress_arrives_while_the_check_runs(self) -> None:
        """The checker waits until the line that says it has started was read from a pipe."""
        source, read = self.author.chapter("citations"), self.scratch / "the line was read"
        question = f"dev render-document {source.resolve()}"
        self.author.answer(question, str(self.author.answers[question]["says"]), waits_for=read)
        with subprocess.Popen(self.author.command(source), cwd=self.author.project, env=self.author.environment(),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as run:
            assert run.stderr is not None
            line = run.stderr.readline()
            self.assertEqual(line, f"[1/1] {source}: checking\n")
            read.touch()
            _, rest = run.communicate(timeout=RUN_SECONDS)
        self.assertEqual(run.returncode, 0, rest)


class Launcher(unittest.TestCase):
    """`arta-lean render` becomes the script, in the author's folder and with their arguments."""

    def test_render_goes_to_its_script_as_it_was_written(self) -> None:
        with tempfile.TemporaryDirectory(prefix="arta-render-launcher-") as tmp:
            root = Path(tmp).resolve()
            launcher = root / "checker" / "arta-lean"
            binary = root / "checker" / ".lake" / "build" / "bin" / "arta-lean"
            folder, programs = root / "a folder", root / "bin"
            for each in (binary.parent, folder, programs):
                each.mkdir(parents=True)
            shutil.copy(CHECKER / "arta-lean", launcher)
            Author.program(programs / "lake", "#!/bin/sh\nexit 9\n")
            Author.program(programs / "python3", '#!/bin/sh\npwd -P\nfor a in "$@"; do printf "%s\\n" "$a"; done\nexit 5\n')
            environment = {**git_environment(), "PATH": f"{programs}{os.pathsep}/usr/bin{os.pathsep}/bin"}
            arguments = ["render", "My Book.lean", "--only", "a * b", "-o", "$HOME"]

            def launch(arguments: Sequence[str] = arguments) -> subprocess.CompletedProcess[str]:
                return processes.run([str(launcher), *arguments], cwd=folder, env=environment, capture_output=True,
                                     text=True, timeout=RUN_SECONDS, check=False)
            unbuilt = launch()
            self.assertEqual((unbuilt.returncode, unbuilt.stdout), (3, ""))
            self.assertIn("doctor", unbuilt.stderr)
            Author.program(binary, '#!/bin/sh\nfor a in "$@"; do printf "%s\\n" "$a"; done\nexit 6\n')
            done = launch()
            self.assertEqual((done.returncode, done.stdout.splitlines()), (
                5, [str(folder), "-I", str(root / "checker" / "scripts" / "render_command.py"), *arguments[1:]]), done.stderr)
            self.assertEqual(done.stderr, "Arta Lean is for cooperative authors. Checking an author file runs its Lean "
                                          "code. Use only files you trust.\n")
            for asking in (["--help"], ["-h"], ["My Book.lean", "-o", "x", "--help"]):
                with self.subTest(asking=asking):
                    done = launch(["render", *asking])
                    self.assertEqual((done.returncode, done.stdout.splitlines()),
                                     (6, ["--help", "render"]), done.stderr)


if __name__ == "__main__":
    unittest.main()
