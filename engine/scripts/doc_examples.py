#!/usr/bin/env python3
"""The fenced code blocks of Markdown documents, and the Lean examples of this package's own.

`fenced_blocks` finds every fenced block of a document. What a block's info string asks for is the
business of whoever reads it: this module reads only `lean`, in README.md, in each skills/*/SKILL.md
that is there, and in the other documents that its caller names.

Every ```lean block of those documents is a complete file, which begins with its imports and which
the package's checker must accept, unless the line before its fence is `<!-- fragment -->`: a
proof's body, a heading alone, a lakefile.

    scripts/doc_examples.py --write DIR [DOCUMENT ...]   write each complete example to DIR, one file
                                  each, and print each file's name and where it comes from
    scripts/doc_examples.py --check [DOCUMENT ...]       fail if a block is neither marked nor a
                                  complete file
"""

from __future__ import annotations

import argparse
import re
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The info string of a fence of backticks has no backtick in it. That of a fence of tildes may.
FENCE = re.compile(r"(\s*)(`{3,}(?=[^`]*$)|~{3,})(.*)")
MARKER = "<!-- fragment -->"


@dataclass(frozen=True)
class Block:
    """A fenced block of `document`: the line of its fence, the fence's info string, its text
    without the fence's indentation, and the last line before it that is not blank."""

    document: str
    line: int
    info: str
    text: str
    before: str


@dataclass(frozen=True)
class Example:
    document: str
    line: int
    text: str
    fragment: bool

    @property
    def complete(self) -> bool:
        return self.text.lstrip().startswith("import ")

    @property
    def file_name(self) -> str:
        stem = re.sub(r"\W", "_", self.document)
        return f"DocExample_{stem}_L{self.line}.lean"


def fenced_blocks(root: Path, document: str) -> list[Block]:
    """The fenced blocks of `document`, a path from `root`, in order. Raises `ValueError` for a
    fence that is never closed, since the rest of the document would be its text."""
    lines = (root / document).read_text(encoding="utf-8").split("\n")
    found: list[Block] = []
    i = 0
    while i < len(lines):
        fence = FENCE.fullmatch(lines[i])
        if not fence:
            i += 1
            continue
        indent, mark, info = len(fence.group(1)), fence.group(2), fence.group(3).strip()
        closing = re.compile(rf"\s*{mark[0]}{{{len(mark)},}}\s*")
        end = next((j for j in range(i + 1, len(lines)) if closing.fullmatch(lines[j])), None)
        if end is None:
            raise ValueError(f"{document}:{i + 1}: this fence is never closed")
        body = [line[indent:] if line[:indent].strip() == "" else line for line in lines[i + 1:end]]
        before = next((line.strip() for line in reversed(lines[:i]) if line.strip()), "")
        found.append(Block(document, i + 1, info, "\n".join(body) + "\n", before))
        i = end + 1
    return found


def examples(document: str) -> list[Example]:
    """The ```lean blocks of `document`, each with whether it is marked a fragment."""
    return [Example(block.document, block.line, block.text, block.before == MARKER)
            for block in fenced_blocks(ROOT, document) if block.info == "lean"]


def all_examples(others: Sequence[str] = ()) -> list[Example]:
    """The examples of README.md, of `others` and of the skills, in this order."""
    skills = [path.relative_to(ROOT).as_posix() for path in sorted(ROOT.glob("skills/*/SKILL.md"))]
    return [example for document in ("README.md", *others, *skills) for example in examples(document)]


def unmarked_fragments(others: Sequence[str] = ()) -> list[Example]:
    """The blocks that are neither marked as fragments nor complete files."""
    return [e for e in all_examples(others) if not e.fragment and not e.complete]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", type=Path, metavar="DIR")
    group.add_argument("--check", action="store_true")
    parser.add_argument("documents", nargs="*", metavar="DOCUMENT",
                        help="a document to read besides README.md and the skills")
    arguments = parser.parse_args()
    if arguments.check:
        bad = unmarked_fragments(arguments.documents)
        for example in bad:
            print(f"{example.document}:{example.line}: a ```lean block that is not a complete "
                  f"file (it has no imports) needs `{MARKER}` on the line before its fence",
                  file=sys.stderr)
        return 1 if bad else 0
    arguments.write.mkdir(parents=True, exist_ok=True)
    for example in all_examples(arguments.documents):
        if example.fragment:
            continue
        (arguments.write / example.file_name).write_text(example.text, encoding="utf-8")
        print(f"{example.file_name} {example.document}:{example.line}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
