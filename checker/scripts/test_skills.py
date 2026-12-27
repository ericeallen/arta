"""Check the skills' examples, their generated references, and that the scripts use no network.

    python3 -m scripts.test_skills [--forbidden-commands FILE]   # from checker/, after the build

Every fenced block of Arta in a skill says what it promises, in one of three forms:

    arta-lean accept [--not-a-book] [--prose-strict]
    arta-lean refuse CODE "TEXT" [--not-a-book] [--prose-strict] [--theorem T]
    arta-lean quote FILE:FIRST-LAST

The check accepts the first with those flags, and nothing in it is switched off or waived. It refuses
the second for a reason that has that code and that text in its message. The third is those lines of a
published file that has the Apache-2.0 license alone. An example without the opening of a file gets the
starter's. Each is checked in a file and a process of its own, so none can use what another declares.

FILE holds names of commands, separated by white space. No string in a script may be one of them, or a
path that ends in one.
"""
from __future__ import annotations

import argparse
import ast
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
import json
from pathlib import Path, PurePosixPath
import re
import sys
import tempfile
from typing import Final, Union
import unittest
from unittest import mock

from ArtaCore import processes
from scripts import diagnostics, skill_refs, tracks
from scripts.test_modes import require_fresh_build

CHECKER: Final = diagnostics.ROOT
ROOT: Final = CHECKER.parent
EXAMPLES: Final = ROOT / "engine/scripts/doc_examples.py"
sys.path.append(str(EXAMPLES.parent))

from doc_examples import Block, fenced_blocks  # noqa: E402

INDEX_BYTES: Final = 2048

FLAGS: Final = r"(?P<flags>(?: --(?:not-a-book|prose-strict))*)"
ACCEPT: Final = re.compile(rf"arta-lean accept{FLAGS}")
REFUSE: Final = re.compile(rf'arta-lean refuse (?P<code>[a-z-]+) "(?P<text>[^"]+)"{FLAGS}'
                           r"(?: --theorem (?P<theorem>[\w.]+))?")
QUOTE: Final = re.compile(r"arta-lean quote (?P<file>[\w./-]+):(?P<first>\d+)-(?P<last>\d+)")
# What a block without Arta may be. An edit of a file is shown only in a generated reference.
PLAIN: Final = ("json", "sh", "text")
ARTA: Final = re.compile(r"^\s*(?::=|import |arta_book|(?:Theorem|Lemma|Definition|Proof|Throughout|Let|Suppose)\b)",
                         re.MULTILINE)


@dataclass(frozen=True)
class Accept:
    flags: tuple[str, ...]


@dataclass(frozen=True)
class Refuse:
    code: str
    text: str
    flags: tuple[str, ...]
    theorem: str | None


@dataclass(frozen=True)
class Quote:
    file: str
    first: int
    last: int


Promise = Union[Accept, Refuse, Quote]


def promise(block: Block, *, generated: bool) -> Promise | None:
    """What ``block`` promises, or None if it holds no Arta. Raises ``ValueError`` for any other block."""
    if match := ACCEPT.fullmatch(block.info):
        return Accept(tuple(match["flags"].split()))
    if match := REFUSE.fullmatch(block.info):
        return Refuse(match["code"], match["text"], tuple(match["flags"].split()), match["theorem"])
    if match := QUOTE.fullmatch(block.info):
        return Quote(match["file"], int(match["first"]), int(match["last"]))
    if generated and block.info in (*PLAIN, "diff") or block.info in PLAIN and not ARTA.search(block.text):
        return None
    raise ValueError(f"the fence {block.info!r} promises nothing that this test can check")


def whole_file(text: str, flags: tuple[str, ...], theorem: str | None) -> str:
    """``text``, with the opening of the starter for its kind of file if it has none."""
    if theorem is not None:
        return text if re.search(r"^Theorem\b", text, re.MULTILINE) else skill_refs.heading(theorem) + text
    if re.search(r"^import ", text, re.MULTILINE):
        return text
    first = (CHECKER / skill_refs.FIRST).read_text(encoding="utf-8")
    opening, closing = first[:first.index("Theorem ")], first[first.index("\nend "):]
    return (opening.replace("arta_book\n", "") if "--not-a-book" in flags else opening) + text + closing


def fault(block: Block, promised: Promise) -> str | None:
    """How ``block`` breaks what it promises, or None if it does not."""
    if isinstance(promised, Quote):
        if promised.file not in diagnostics.BASES:
            return f"{promised.file} is not one of {', '.join(diagnostics.BASES)}"
        lines = (CHECKER / promised.file).read_text(encoding="utf-8").splitlines(keepends=True)
        if not 1 <= promised.first <= promised.last <= len(lines):
            return f"{promised.file} has the lines 1 to {len(lines)}"
        return None if block.text == "".join(lines[promised.first - 1:promised.last]) else "the lines differ"
    theorem = promised.theorem if isinstance(promised, Refuse) else None
    flags = (*promised.flags, *(() if theorem is None else ("--theorem", theorem)))
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Example.lean"
        path.write_text(whole_file(block.text, promised.flags, theorem), encoding="utf-8")
        run = processes.run([CHECKER / "arta-lean", "check", path, "--json", *flags], cwd=CHECKER,
                            capture_output=True, text=True)
    if not run.stdout:
        return f"the check exited {run.returncode} without a record:\n{run.stderr}"
    record = json.loads(run.stdout)
    if isinstance(promised, Accept):
        kept = record["status"] == "accepted" and record["optOuts"] == []
    else:
        kept = record["status"] in ("defective", "unsupported") and any(
            reason["code"] == promised.code and promised.text in reason["message"] for reason in record["reasons"])
    return None if kept else json.dumps({key: record[key] for key in ("status", "optOuts", "reasons")},
                                        ensure_ascii=False)


def generated_lines(text: str, where: str) -> set[int]:
    """The numbers of the lines of ``text`` that hold a generated reference."""
    lines: set[int] = set()
    for markers in ((tracks.BEGIN, tracks.END), *map(skill_refs.markers, skill_refs.REFERENCES)):
        if any(marker in text for marker in markers):
            start, stop = tracks.region(text, where, markers)
            lines.update(range(text.count("\n", 0, start) + 1, text.count("\n", 0, stop) + 1))
    return lines


def faults(root: Path, document: str) -> list[str]:
    """Every block of ``document``, a path from ``root``, that promises nothing or breaks its promise."""
    generated = generated_lines((root / document).read_text(encoding="utf-8"), document)
    found = []
    for block in fenced_blocks(root, document):
        place = f"{document}:{block.line}"
        try:
            promised = promise(block, generated=block.line in generated)
        except ValueError as error:
            found.append(f"{place}: {error}")
            continue
        if promised is not None:
            print(f"{place}: {block.info}", flush=True)
            if message := fault(block, promised):
                found.append(f"{place}: {message}")
    return found


class Fences(unittest.TestCase):
    def read(self, info: str, text: str = "", *, generated: bool = False) -> Promise | None:
        return promise(Block("SKILL.md", 1, info, text, ""), generated=generated)

    def test_a_block_of_arta_has_one_of_three_promises(self) -> None:
        for info, expected in (
            ("arta-lean accept", Accept(())),
            ("arta-lean accept --not-a-book --prose-strict", Accept(("--not-a-book", "--prose-strict"))),
            ('arta-lean refuse spelling "`/\\` is refused"', Refuse("spelling", "`/\\` is refused", (), None)),
            ('arta-lean refuse indexed-grammar "a reason" --theorem zero_smul',
             Refuse("indexed-grammar", "a reason", (), "zero_smul")),
            ("arta-lean quote starters/First.lean:7-12", Quote("starters/First.lean", 7, 12)),
            ("text", None), ("json", None), ("sh", None),
        ):
            with self.subTest(info=info):
                self.assertEqual(self.read(info), expected)
        for info in ("", "lean", "arta", "arta-lean", "diff", "arta-lean accept --json",
                     "arta-lean accept --theorem zero_smul", "arta-lean refuse spelling",
                     'arta-lean refuse spelling ""', "arta-lean quote starters/First.lean"):
            with self.subTest(info=info), self.assertRaises(ValueError):
                self.read(info)
        for text in ("  Let n ∈ Nat\n", "Proof\n", "    := rfl\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.read("text", text)
        self.assertIsNone(self.read("diff", "-Proof\n", generated=True))

    def test_blocks_are_found_by_their_fences(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "SKILL.md"
            path.write_text("```text\none\n```\n- item\n  ~~~~sh `x`\n  ~~~\n    two\n  ~~~~\n```inline``` text\n",
                            encoding="utf-8")
            self.assertEqual([(block.line, block.info, block.text) for block in fenced_blocks(Path(folder), path.name)],
                             [(1, "text", "one\n"), (5, "sh `x`", "~~~\n  two\n")])
            path.write_text("```text\none\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "SKILL.md:1: this fence is never closed"):
                fenced_blocks(Path(folder), path.name)

    def test_a_quotation_has_the_lines_of_a_file_with_the_apache_license_alone(self) -> None:
        for file, lines, text, kept in (
            ("starters/First.lean", "7-7", "Theorem reflexive\n", True),
            ("starters/First.lean", "7-7", "Theorem  reflexive\n", False),
            ("starters/First.lean", "14-15", "end FirstBook\n", False),
            ("starters/zero_smul.arta", "1-1",
             (CHECKER / "starters/zero_smul.arta").read_text(encoding="utf-8").splitlines(keepends=True)[0], False),
        ):
            with self.subTest(file=file, lines=lines, text=text):
                block = Block("SKILL.md", 1, f"arta-lean quote {file}:{lines}", text, "")
                promised = promise(block, generated=False)
                assert promised is not None
                self.assertEqual(fault(block, promised) is None, kept)

    def test_generated_lines_are_those_between_the_markers(self) -> None:
        begin, end = skill_refs.markers("errors")
        self.assertEqual(generated_lines(f"# Title\n{begin}\none\ntwo\n{end}\nafter\n", "test"), {3, 4})
        with self.assertRaises(ValueError):
            generated_lines(f"{begin}\none\n", "test")


class References(unittest.TestCase):
    def test_a_code_shows_its_edits_and_what_the_check_says(self) -> None:
        reasons = diagnostics.Reason("admission", 12, "it holds ```"), diagnostics.Reason("axioms", None, "another")
        example = diagnostics.Example("starters/First.lean", ":= rfl", ":= sorry", ("--prose-strict",),
                                      diagnostics.Recorded("defective", reasons))
        rows = (diagnostics.Row("admission", "A cause.", "A repair.", example),
                diagnostics.Row("timeout", "No edit causes it.", "Another repair.", None))
        page = skill_refs.errors_page([("admission", "A meaning."), ("timeout", "Another meaning.")], rows)
        self.assertEqual(page.partition("## ")[2], """`admission`

A meaning.

`starters/First.lean`, checked with `arta-lean check FILE --prose-strict`:

```diff
-    := rfl
+    := sorry
```

````text
defective
admission, line 12: it holds ```
axioms: another
````

**Cause.** A cause.

**Repair.** A repair.

## `timeout`

Another meaning.

**Cause.** No edit causes it.

**Repair.** Another repair.
""")

    def test_a_document_gets_the_references_it_asks_for(self) -> None:
        begin, end = skill_refs.markers("closers")
        with tempfile.TemporaryDirectory() as folder, \
                mock.patch.object(skill_refs, "ROOT", Path(folder)), \
                mock.patch.object(skill_refs, "REFERENCES", {"closers": lambda: "new\n", "forms": self.fail}):
            processes.run(["git", "init", "-q", folder], check=True)
            page, other = Path(folder) / "page.md", Path(folder) / "other.md"
            page.write_text(f"before\n{begin}\nold\n{end}\nafter\n", encoding="utf-8")
            other.write_text("nothing\n", encoding="utf-8")
            self.assertEqual(skill_refs.differences(), ["page.md: closers"])
            self.assertEqual(skill_refs.differences(write=True), ["page.md: closers"])
            self.assertEqual(page.read_text(encoding="utf-8"), f"before\n{begin}\nnew\n{end}\nafter\n")
            self.assertEqual(skill_refs.differences(), [])

    def test_the_index_has_the_name_and_description_of_each_skill(self) -> None:
        skills = [skill_refs.read_skill(path) for path in skill_refs.documents("plugins/*/skills/*/SKILL.md")]
        self.assertTrue(skills)
        lines = skill_refs.index_page(skills).splitlines()
        for skill, line in zip(skills, lines, strict=True):
            self.assertTrue(line.startswith(f"- **{skill.name}** (`{skill.path}`): "))
            description = line.partition("): ")[2]
            self.assertIn(f"\ndescription: {description}\n", (ROOT / skill.path).read_text(encoding="utf-8"))


# Modules of the standard library that reach the network.
NETWORK: Final = frozenset({"asyncio", "ftplib", "http", "imaplib", "poplib", "smtplib", "socket", "socketserver",
                            "ssl", "urllib", "webbrowser", "xmlrpc"})
# `tomli` is the standard library's `tomllib` before Python 3.11.
PACKAGES: Final = frozenset({"tomli"})
# `pdftotext` reads the pages that the tests print.
PROGRAMS: Final = frozenset({"arta-lean", "bash", "git", "lake", "lean", "lualatex", "pdftotext", "sh"})
# Where a variable holds the program, the code that sets it makes it one of these or a script of this
# folder, REUSE or uv, Node.js for the formulas of a page, Chrome for a page's style, `cp` for a copy of an
# installation, or a built checker that the caller names.
VARIABLES: Final[Mapping[str, frozenset[str]]] = {
    "arta_render.py": frozenset({"tool"}),
    "check_licenses.py": frozenset({"*reuse"}),
    "compare_render_document.py": frozenset({"args"}),
    "installed.py": frozenset({"command"}),
    "migrate_repo_periods.py": frozenset({"cmd", "str(engine_bin)"}),
    "period_conversion.py": frozenset({"*self.command"}),
    "reading_adapter.py": frozenset({"command"}),
    "regenerate_render_fixtures.py": frozenset({"str(TOOL)"}),
    "render/mathml.py": frozenset({"node"}),
    "review_regressions.py": frozenset({"str(tool.resolve())"}),
    "test_checked_file_name.py": frozenset({"command"}),
    "test_command.py": frozenset({"tool"}),
    "test_external_chunks.py": frozenset({"str(TOOL)"}),
    "test_justification_guard.py": frozenset({"cmd"}),
    "test_kernel_check.py": frozenset({"command"}),
    "test_modes.py": frozenset({"args"}),
    "test_period_conversion.py": frozenset({"program"}),
    "test_period_tools.py": frozenset({"str(program)"}),
    "test_processes.py": frozenset({"both", "missing", "name", "self.stubborn('child')",
                                    "self.stubborn('child', 'exit 3')"}),
    "test_reading_adapter.py": frozenset({"ADAPTER"}),
    "test_release_tools.py": frozenset({"*check_licenses.reuse_command()"}),
    "test_render_command.py": frozenset({"self.author.command(source)", "self.command(*arguments)", "str(launcher)"}),
    "test_render_document.py": frozenset({"CHROME"}),
    "test_render_document_bytes.py": frozenset({"str(TOOL)"}),
    "test_render_document_writer.py": frozenset({"str(exe or TOOL)"}),
    "test_render_publish.py": frozenset({"cmd"}),
    "test_riemann_gaps.py": frozenset({"cmd", "str(TOOL)", "str(tool)"}),
    "test_sentence_parts_extractor.py": frozenset({"cmd"}),
    "test_stale_imports.py": frozenset({"*CLONE"}),
    "test_transcribing_plumbing.py": frozenset({"str(TOOL)"}),
    "tracks.py": frozenset({"str(program)"}),
}


def modules(tree: ast.AST) -> Iterator[str]:
    """The top level of each module that a script imports."""
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            yield from (alias.name.partition(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module is not None:
            yield node.module.partition(".")[0]


def programs(tree: ast.AST) -> Iterator[tuple[str, bool]]:
    """Each program that a script starts, and whether it is written there or in a variable. `test_processes` finds the
    scripts that start one in another way."""
    starts = {"processes.run", "processes.output", "subprocess.Popen"}
    starts |= {alias.name for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)
               and node.module == "ArtaCore.processes" for alias in node.names} & {"run", "output"}
    for node in ast.walk(tree):
        if not (isinstance(node, ast.Call) and node.args and ast.unparse(node.func) in starts):
            continue
        first = node.args[0]
        if isinstance(first, (ast.List, ast.Tuple)):
            first = first.elts[0]
        if isinstance(first, ast.BinOp) and isinstance(first.op, ast.Div):
            first = first.right
        if isinstance(first, ast.Constant) and isinstance(first.value, str):
            yield PurePosixPath(first.value).name, True
        elif ast.unparse(first) != "sys.executable":
            yield ast.unparse(first), False


class Scripts(unittest.TestCase):
    forbidden: frozenset[str] = frozenset()

    def test_scripts_run_local_tools_and_use_no_network(self) -> None:
        folder = CHECKER / "scripts"
        for path in (*sorted(folder.rglob("*.py")), EXAMPLES):
            name = path.relative_to(folder).as_posix() if path != EXAMPLES else EXAMPLES.name
            tree = ast.parse(path.read_text(encoding="utf-8"))
            with self.subTest(script=name):
                for module in sorted(set(modules(tree))):
                    local = any((place / module).is_dir() or (place / f"{module}.py").is_file()
                                for place in (CHECKER, folder, EXAMPLES.parent))
                    self.assertTrue(module in PACKAGES or local or module in sys.stdlib_module_names - NETWORK,
                                    f"imports {module}")
                for program, written in sorted(set(programs(tree))):
                    self.assertIn(program, PROGRAMS if written else VARIABLES.get(name, frozenset()))
                strings = {PurePosixPath(node.value).name for node in ast.walk(tree)
                           if isinstance(node, ast.Constant) and isinstance(node.value, str)}
                self.assertEqual(strings & self.forbidden, set())

    def test_the_check_of_scripts_sees_each_program(self) -> None:
        source = ("import subprocess, sys\nfrom ArtaCore import processes\nfrom ArtaCore.processes import run\n"
                  "run(['git', 'status'])\nsubprocess.Popen([ROOT / 'bin/tool'])\n"
                  "run([sys.executable, '-m', 'x'])\nprocesses.run(command)\n"
                  "processes.output([*words, 'lint'])\nfrom urllib.request import urlopen\n")
        tree = ast.parse(source)
        self.assertEqual(list(programs(tree)),
                         [("git", True), ("tool", True), ("command", False), ("*words", False)])
        self.assertEqual(set(modules(tree)), {"ArtaCore", "subprocess", "sys", "urllib"})


JUDGED: Final = '''# An example of each kind

```arta-lean accept
Theorem helper
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
```

This one is wrong, since the example above is not in its file:

```arta-lean accept
Theorem user
  Let n ∈ Nat
  Then n = n
Proof
  By helper, n = n, as desired
    := helper n
```

~~~arta-lean refuse frontend "no result or hypothesis is named `helper`"
Theorem user
  Let n ∈ Nat
  Then n = n
Proof
  By helper, n = n, as desired
    := helper n
~~~

This one is wrong, since the message is another:

```arta-lean refuse frontend "unexpected token"
Theorem user
  Let n ∈ Nat
  Then n = n
Proof
  By helper, n = n, as desired
    := helper n
```

This one is wrong, since it switches a check off:

```arta-lean accept
set_option arta.types "off" in
Theorem helper
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
```

This one is wrong, since the check accepts it:

```arta-lean refuse frontend "no result" --not-a-book
Theorem helper
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
```

```arta-lean refuse indexed-grammar "Because" --theorem scalar_neg_smul
  Because a = a, a = a
    := rfl
```
'''


class Skills(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        require_fresh_build()

    def test_an_example_is_judged_alone_and_by_its_promise(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "SKILL.md").write_text(JUDGED, encoding="utf-8")
            wrong = [int(line.split(":")[1]) for line in faults(Path(folder), "SKILL.md")]
        said = [number for number, line in enumerate(JUDGED.splitlines(), 1) if line.startswith("This one is wrong")]
        self.assertEqual(wrong, [number + 2 for number in said])

    def test_every_example_of_the_skills(self) -> None:
        documents = skill_refs.documents("plugins/*.md")
        self.assertTrue(documents)
        for document in documents:
            with self.subTest(document=str(document)):
                self.assertEqual(faults(ROOT, str(document)), [])

    def test_references_are_in_their_places(self) -> None:
        self.assertEqual(skill_refs.unasked(), [])
        self.assertEqual(skill_refs.differences(), [])

    def test_references_name_no_place_on_this_machine(self) -> None:
        for name, render in skill_refs.REFERENCES.items():
            with self.subTest(reference=name):
                text = render()
                self.assertTrue(text.strip() and text.endswith("\n") and not text.endswith("\n\n"))
                self.assertNotRegex(text, r"(?<![\w./…])/\w+/")

    def test_the_document_with_the_index_stays_short(self) -> None:
        for path in skill_refs.holders("index"):
            self.assertLessEqual((ROOT / path).stat().st_size, INDEX_BYTES, str(path))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                     allow_abbrev=False)
    parser.add_argument("--forbidden-commands", type=Path, metavar="FILE")
    options, rest = parser.parse_known_args()
    if options.forbidden_commands is not None:
        Scripts.forbidden = frozenset(options.forbidden_commands.read_text(encoding="utf-8").split())
    unittest.main(argv=[sys.argv[0], *rest])
