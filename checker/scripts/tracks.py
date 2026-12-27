"""Generate the two-track block and keep it in each document where readers start.

This module owns the block. It is a sequence of segments: prose, an ``arta-lean`` command given as
its argument words, the engine command, and the warning ``ArtaMain.lean`` defines. Rendering is the
only way text enters the block, so no document is read for the commands it shows. A segment is
refused when it is built if it could carry code or name the program: a command word holds only
characters no shell or Markdown reader changes, and prose is plain ASCII with no backtick,
ampersand, angle bracket or tilde, no indented line, and no ``arta-lean``.

The root README and every target hold the rendering byte for byte between their ``BEGIN ARTA
TRACKS`` and ``END ARTA TRACKS`` markers, followed in a target that ships inside this repository by
a relative link back to the README's section. Any hand edit to a copy therefore fails, whatever it
spells. The check also runs the built command: each ``arta-lean`` command must be an instance of a
usage line of its ``--help``, which must print the engine command and the warning.

    python3 -m scripts.tracks          # from checker/, after the build: fail on any difference
    python3 -m scripts.tracks --write  # write the rendering into the README and every copy
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import textwrap
from typing import Final, Literal, Sequence, Union

from ArtaCore.processes import run

ROOT: Final = Path(__file__).resolve().parents[2]
SOURCE: Final = PurePosixPath("README.md")
SECTION: Final = "arta-lean-and-the-arta-engine"
BEGIN: Final = "<!-- BEGIN ARTA TRACKS -->"
END: Final = "<!-- END ARTA TRACKS -->"
COMMAND: Final = PurePosixPath("checker/ArtaMain.lean")
PROGRAM: Final = PurePosixPath("checker/arta-lean")
ENGINE_WORDS: Final = ("arta", "check", "PAGE", "--theorem", "T", "--export", "FILE")
ENGINE_COMMAND: Final = " ".join(ENGINE_WORDS)
# The README's lines are filled to this width; the block as first written fits it exactly.
WIDTH: Final = 116


@dataclass(frozen=True)
class Target:
    path: PurePosixPath
    # A file that ships outside this repository, such as a skill, cannot link back to it.
    links_back: bool


TARGETS: Final = (
    Target(PurePosixPath("checker/README.md"), True),
    Target(PurePosixPath("semantics/README.md"), True),
    Target(PurePosixPath("metatheory/README.md"), True),
    Target(PurePosixPath("plugins/arta/skills/arta-lean/SKILL.md"), False),
    Target(PurePosixPath("plugins/arta/skills/arta-transcription/SKILL.md"), False),
)

# A command word is one the shell reads as written and Markdown shows as written inside a code span.
COMMAND_WORD: Final = re.compile(r"[A-Za-z0-9_./=:,+@%-]+")
# Prose is ASCII letters, digits, spaces, newlines and the punctuation below. Backticks, ampersands,
# angle brackets and tildes are left out, so prose cannot open code, write an entity or tag, or
# fence a block, and so cannot show a command this module does not check.
PROSE: Final = re.compile(r"[A-Za-z0-9 \n.,;:'*()?!-]*")
INDENTED_LINE: Final = re.compile(r"^(?: {4}|\t)", re.MULTILINE)
# A word that would open a list, a heading underline or a thematic break if filling put it first on
# a line, which would change what the reader sees.
BLOCK_START_WORD: Final = re.compile(r"[^A-Za-z0-9`]+|[0-9]+[.)]")


def prose_problem(text: str) -> str | None:
    """Why ``text`` may not be prose in the block, or ``None`` when it may."""
    if not text.isascii() or PROSE.fullmatch(text) is None:
        bad = sorted({character for character in text if PROSE.fullmatch(character) is None})
        return f"holds {', '.join(repr(character) for character in bad)}, outside plain prose"
    if INDENTED_LINE.search(text):
        return "has a line starting with four spaces or a tab, which Markdown shows as code"
    # In any case: macOS finds the program under any capitalization of its name.
    if "arta-lean" in text.lower():
        return "names arta-lean, which only a command segment may show"
    return None


@dataclass(frozen=True)
class Prose:
    text: str

    def __post_init__(self) -> None:
        problem = prose_problem(self.text)
        if problem is not None:
            raise ValueError(f"the prose {self.text!r} {problem}")


@dataclass(frozen=True)
class Command:
    """``arta-lean`` followed by ``arguments``."""
    arguments: tuple[str, ...]

    def __post_init__(self) -> None:
        if not self.arguments:
            raise ValueError("an arta-lean command needs at least one argument word")
        for word in self.arguments:
            if COMMAND_WORD.fullmatch(word) is None:
                raise ValueError(f"the command word {word!r} is not a run of A-Za-z0-9_./=:,+@%-")

    @property
    def words(self) -> tuple[str, ...]:
        return ("arta-lean", *self.arguments)


@dataclass(frozen=True)
class EngineCommand:
    """The engine command, ``ENGINE_COMMAND``."""


@dataclass(frozen=True)
class MainWarning:
    """The warning ``ArtaMain.lean`` defines, read when the block is rendered."""


Segment = Union[Prose, Command, EngineCommand, MainWarning]


@dataclass(frozen=True)
class Paragraph:
    """A paragraph, or with ``lead`` ``"- "`` a list item, filled to ``WIDTH``. Segments join with no
    separator, so prose carries its own spaces."""
    lead: Literal["", "- "]
    segments: tuple[Segment, ...]


BLOCK: Final = (
    Paragraph("", (Prose("Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors "
                         "you trust. The Arta engine reads the text against a fixed grammar and runs none of the "
                         "author's code, so it is safe for strangers' proofs."),)),
    Paragraph("- ", (Prose("**Arta Lean** checks a file of theorems and proofs that you write, with "),
                     Command(("check", "FILE")),
                     Prose(". It also checks a new proof of an indexed theorem, one whose statement has "
                           "been reviewed, with "),
                     Command(("check", "FILE", "--theorem", "T")),
                     Prose(". "), MainWarning())),
    Paragraph("- ", (Prose("**The Arta engine** checks an exported Lean proof of an indexed theorem against its "
                           "statement page, with "),
                     EngineCommand(),
                     Prose(". It checks no other theorems. It does not read written proofs yet."))),
)

# Joins a command's words while lines are filled, so that no line breaks inside a code span. No
# segment can hold it: command words and prose are ASCII.
UNBREAKABLE_SPACE: Final = "\u00a0"


def code_span(words: Sequence[str]) -> str:
    return "`" + UNBREAKABLE_SPACE.join(words) + "`"


def render_paragraph(paragraph: Paragraph, warning: str) -> str:
    pieces: list[str] = []
    # The prose and warning text since the last code span, checked as one run, so that adjacent
    # segments cannot spell together what each alone may not.
    plain = ""
    for position, segment in enumerate((*paragraph.segments, None)):
        if isinstance(segment, (Prose, MainWarning)):
            text = segment.text if isinstance(segment, Prose) else warning
            plain += text
            pieces.append(text)
            continue
        problem = prose_problem(plain)
        if problem is not None:
            raise ValueError(f"the prose {plain!r} {problem}")
        if segment is None:
            break
        # Two spans with nothing between them would read as one run of two backticks, which closes
        # neither.
        if position > 0 and not plain:
            raise ValueError("two code spans in the two-track block need prose between them")
        plain = ""
        pieces.append(code_span(segment.words if isinstance(segment, Command) else ENGINE_WORDS))
    text = "".join(pieces)
    for word in text.split():
        if BLOCK_START_WORD.fullmatch(word):
            raise ValueError(f"the word {word!r} would start a Markdown block if a line began with it")
    filled = textwrap.fill(text, WIDTH, initial_indent=paragraph.lead, subsequent_indent=" " * len(paragraph.lead),
                           break_long_words=False, break_on_hyphens=False)
    return filled.replace(UNBREAKABLE_SPACE, " ")


def render(block: Sequence[Paragraph], warning: str) -> str:
    """The text between the README's markers. Raises ``ValueError`` when the warning or the prose
    around it is not plain prose."""
    out = ""
    previous: Paragraph | None = None
    for paragraph in block:
        if previous is not None:
            out += "\n" if previous.lead == paragraph.lead == "- " else "\n\n"
        out += render_paragraph(paragraph, warning)
        previous = paragraph
    return out + "\n"


def commands(block: Sequence[Paragraph]) -> list[Command]:
    return [segment for paragraph in block for segment in paragraph.segments if isinstance(segment, Command)]


def region(text: str, where: str, markers: tuple[str, str] = (BEGIN, END)) -> tuple[int, int]:
    """The character range strictly between the one pair of ``markers`` in ``text``."""
    first, last = markers
    if text.count(first) != 1 or text.count(last) != 1:
        raise ValueError(f"{where}: needs exactly one {first} and one {last}")
    begin, stop = text.index(first), text.index(last)
    start = begin + len(first)
    alone = (text[:begin] == "" or text[:begin].endswith("\n")) and text[start:].startswith("\n") \
        and text[:stop].endswith("\n") and text[stop + len(last):][:1] in ("", "\n")
    if stop < start or not alone:
        raise ValueError(f"{where}: each marker must stand on its own line, BEGIN first")
    return start + 1, stop


def copy_for(target: Target, rendering: str) -> str:
    """What ``target`` holds between its markers."""
    if not target.links_back:
        return rendering
    link = PurePosixPath(os.path.relpath(SOURCE, target.path.parent))
    return f"{rendering}\n[How to use each track]({link}#{SECTION})\n"


def spliced(text: str, target: Target, rendering: str) -> str:
    start, stop = region(text, str(target.path))
    return text[:start] + copy_for(target, rendering) + text[stop:]


# Every document that holds the block: the README, which carries no link, then the copies.
HOLDERS: Final = (Target(SOURCE, False), *TARGETS)


# A string literal with no escape, and a body made of such literals joined by `++` and nothing else.
LEAN_LITERAL: Final = r'"([^"\\]*)"'
LEAN_LITERALS: Final = re.compile(rf"\s*{LEAN_LITERAL}(?:\s*\+\+\s*{LEAN_LITERAL})*\s*")


def lean_string(source: str, name: str) -> str:
    """The value of ``def name : String :=`` written as string literals joined by ``++``.

    The body runs from the ``:=`` to the next line that is not indented, and must be that form in
    full: a comment, an escape, a trailing ``++`` or any other term is refused, never read as a
    prefix of the value. Raises ``ValueError`` unless the source has exactly one such definition."""
    headers = list(re.finditer(rf"^def {re.escape(name)} : String :=", source, re.MULTILINE))
    if len(headers) != 1:
        raise ValueError(f"{COMMAND}: {len(headers)} string definitions {name}, not one")
    body_end = re.compile(r"\n(?![ \t])").search(source, headers[0].end())
    body = source[headers[0].end():body_end.start() if body_end else len(source)]
    if LEAN_LITERALS.fullmatch(body) is None:
        raise ValueError(f"{COMMAND}: {name} is not string literals without escapes joined by ++ "
                         "and nothing else, so this check cannot read its whole value")
    return "".join(re.findall(LEAN_LITERAL, body))


def words(text: str) -> str:
    return " ".join(text.split())


# A usage line is a small grammar: words, `[a | b]` for an optional choice, ` | ` at the top for
# alternatives, and `--flag=a|b` for a choice of values. Python's argparse and the PyPI docopt
# parse their own usage notations, not this one, and matching one documented command against it
# needs only the twenty lines below.
@dataclass(frozen=True)
class Word:
    text: str


@dataclass(frozen=True)
class Choice:
    alternatives: tuple[tuple[Node, ...], ...]
    optional: bool


Node = Union[Word, Choice]


def usage_pattern(form: str) -> Choice:
    """Read a usage line such as ``arta-lean new FILE [--theorem T]``."""
    tokens = re.findall(r"\[|\]|(?<!\S)\|(?!\S)|[^\s\[\]]+", form)
    position = 0

    def choice(closing: str | None) -> Choice:
        nonlocal position
        alternatives: list[tuple[Node, ...]] = []
        sequence: list[Node] = []
        while position < len(tokens) and tokens[position] != closing:
            token = tokens[position]
            position += 1
            if token == "|":
                alternatives.append(tuple(sequence))
                sequence = []
            elif token == "[":
                sequence.append(choice("]"))
            elif token == "]":
                raise ValueError(f"unbalanced `]` in usage `{form}`")
            elif "=" in token and "|" in token:
                flag, values = token.split("=", 1)
                sequence.append(Choice(tuple((Word(f"{flag}={value}"),) for value in values.split("|")), False))
            else:
                sequence.append(Word(token))
        if closing is not None:
            if position == len(tokens):
                raise ValueError(f"unclosed `[` in usage `{form}`")
            position += 1
        alternatives.append(tuple(sequence))
        return Choice(tuple(alternatives), closing is not None)

    return choice(None)


def ends(node: Node, command: Sequence[str], starts: frozenset[int]) -> frozenset[int]:
    """Every position in ``command`` where a match of ``node`` begun at one of ``starts`` can end."""
    if isinstance(node, Word):
        return frozenset(i + 1 for i in starts if i < len(command) and command[i] == node.text)
    reached = starts if node.optional else frozenset()
    for sequence in node.alternatives:
        positions = starts
        for part in sequence:
            positions = ends(part, command, positions)
        reached |= positions
    return reached


def instance_of(command: Sequence[str], form: str) -> bool:
    """Whether ``command``, the words of a command written in a document, is an instance of the
    usage line ``form``."""
    return len(command) in ends(usage_pattern(form), command, frozenset({0}))


def usage_forms(help_text: str) -> list[str]:
    """The usage lines of ``arta-lean --help``: the first line after ``usage:`` and each indented
    line that continues it."""
    lines = help_text.splitlines()
    if not lines or not lines[0].startswith("usage: "):
        raise ValueError("arta-lean --help does not begin with `usage: `")
    forms = [lines[0].removeprefix("usage: ").strip()]
    for line in lines[1:]:
        if not line.startswith(" "):
            break
        forms.append(line.strip())
    return forms


def command_problems(block: Sequence[Paragraph], main: str, help_text: str) -> list[str]:
    """Where the block's commands and warning differ from what the built command prints."""
    problems = []
    help_words = words(help_text)
    if words(lean_string(main, "warning")) not in help_words:
        problems.append(f"{COMMAND}: arta-lean --help does not print the warning that {COMMAND} defines")
    if ENGINE_COMMAND not in help_words:
        problems.append(f"arta-lean --help does not show the engine command `{ENGINE_COMMAND}`")
    segments = [segment for paragraph in block for segment in paragraph.segments]
    if not any(isinstance(segment, MainWarning) for segment in segments):
        problems.append(f"the two-track block does not show {COMMAND}'s warning")
    if not any(isinstance(segment, EngineCommand) for segment in segments):
        problems.append(f"the two-track block does not show the engine command `{ENGINE_COMMAND}`")
    forms = usage_forms(help_text)
    for command in commands(block):
        if not any(instance_of(command.words, form) for form in forms):
            problems.append(f"the two-track block shows `{' '.join(command.words)}`, which no usage line "
                            "of arta-lean --help admits")
    return problems


def help_of(program: Path) -> str:
    """What ``program --help`` prints. Raises ``ValueError`` when it cannot run or fails."""
    try:
        done = run([str(program), "--help"], capture_output=True, text=True, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise ValueError(f"{program} --help did not run: {error}") from error
    if done.returncode != 0:
        raise ValueError(f"{program} --help exited {done.returncode}: {done.stderr.strip()}")
    return done.stdout


def read(path: PurePosixPath) -> str:
    """The file's text exactly as stored: no newline translation, so a CRLF copy differs."""
    return (ROOT / path).read_bytes().decode("utf-8")


def write_atomically(path: Path, text: str) -> None:
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", newline="", dir=path.parent, delete=False) as file:
        file.write(text)
    os.replace(file.name, path)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], allow_abbrev=False)
    parser.add_argument("--write", action="store_true", help="write the rendering instead of comparing it")
    parser.add_argument("--arta-lean", type=Path, default=None, metavar="PROGRAM",
                        help=f"the built command whose --help to compare (default: {PROGRAM} in this checkout)")
    args = parser.parse_args(argv)
    problems: list[str] = []
    try:
        main_source = read(COMMAND)
        rendering = render(BLOCK, lean_string(main_source, "warning"))
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    if not args.write:
        try:
            problems += command_problems(BLOCK, main_source, help_of(args.arta_lean or ROOT / PROGRAM))
        except ValueError as error:
            problems.append(str(error))
    for target in HOLDERS:
        path = target.path
        try:
            current = read(path)
            expected = spliced(current, target, rendering)
        except ValueError as error:
            problems.append(str(error))
            continue
        if expected == current:
            continue
        if args.write:
            write_atomically(ROOT / path, expected)
            print(f"Wrote {path}", flush=True)
        else:
            problems.append(f"{path}: the two-track block differs from what {Path(__file__).name} renders; "
                            "edit BLOCK there and run with --write")
    for problem in problems:
        print(problem, file=sys.stderr)
    if not problems:
        print(f"The README and {len(TARGETS)} copies hold the rendered two-track block"
              + ("." if args.write else ", and its commands match arta-lean --help."), flush=True)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
