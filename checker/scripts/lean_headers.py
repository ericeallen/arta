"""A declaration's header as a book's text writes it, for the tools that read the text.

A numbered result's attributes stand on their own line, after its docstring and directly above
the declaration:

    /-- **6.42 Riesz representation theorem** … -/
    @[ref 6.42]
    theorem riesz …

Older text writes them at the start of the declaration's line, `@[number 6.42] theorem riesz …`,
under the attribute's old name.
`header_lines` reads both alike, and recognizes `Theorem 6.42 riesz …`: each line of a file,
with attributes joined to the following declaration and the numbered heading normalized to
`@[ref 6.42] theorem riesz …`. Original line indices are retained. Proof bodies remain original
source; `starts_proof` recognizes `Proof` as well as `:= by`.

`code_lines` masks a file's comments and string/char literals, keeping its lines;
`declaration_lines` also strips each line's attributes and modifiers; and `declaration_at` reads
the declaration, if any, that one of those lines begins.
"""

from __future__ import annotations

import importlib
import re
from collections.abc import Sequence
from dataclasses import dataclass
from types import ModuleType
from typing import Final


def _load_identifier_str(module: ModuleType, name: str) -> str:
    value: object = getattr(module, name)
    if not isinstance(value, str):
        raise TypeError(f"{module.__name__}.{name} must be str")
    return value


def _load_identifier_tuple(module: ModuleType, name: str) -> tuple[str, ...]:
    value: object = getattr(module, name)
    if not isinstance(value, tuple) or not all(isinstance(item, str) for item in value):
        raise TypeError(f"{module.__name__}.{name} must be tuple[str, ...]")
    return tuple(item for item in value if isinstance(item, str))


_IDENTIFIERS = importlib.import_module(
    f"{__package__}.render.identifiers" if __package__ else "render.identifiers"
)
NUMBER_PART: Final[str] = _load_identifier_str(_IDENTIFIERS, "NUMBER_PART")
BOOK_NUMBER: Final[str] = _load_identifier_str(_IDENTIFIERS, "BOOK_NUMBER")
CHAPTER_NUMBER: Final[str] = _load_identifier_str(_IDENTIFIERS, "CHAPTER_NUMBER")
HEADING_WORDS: Final[tuple[str, ...]] = _load_identifier_tuple(_IDENTIFIERS, "HEADING_WORDS")

# A line that holds one attribute list and nothing else, as `@[simp, ref 3.4]`.
ATTRIBUTES_ONLY = re.compile(r"^\s*@\[[^\]]*\]\s*$")
NUMBERED_HEADING = re.compile(
    r"^(\s*)(?:@\[([^\]]*)\]\s*)?"
    r"((?:(?:private|public|protected|noncomputable|meta|unsafe|partial|nonrec)\s+)*)"
    rf"({'|'.join(HEADING_WORDS)})\s+({BOOK_NUMBER})\s+(.*)$")


def normalized_header(line: str) -> str:
    """Expose numbered headings as declarations carrying their complete `@[ref n]`.

    This is text recognition, not Lean parsing or validation. Original source offsets and
    line numbers remain the caller's; the proof text is never rewritten.
    """
    if matched := NUMBERED_HEADING.match(line):
        indent, attributes, modifiers, kind, number, tail = matched.groups()
        if tail.startswith("("):
            return line  # A separated `(b)` is invalid, not a declaration's name.
        if re.match(r"of\s+\S+\s+is\s+proved\s+by\b", tail):
            return line  # A source citation's discharge does not declare a result.
        attributes = f"{attributes}, ref {number}" if attributes else f"ref {number}"
        declaration = "def" if kind in ("Definition", "Conjecture") else "theorem"
        return f"{indent}@[{attributes}] {modifiers}{declaration} {tail}"
    return line


def starts_proof(line: str) -> bool:
    """The line ending a theorem statement in either tactic-block spelling."""
    return line.rstrip().endswith(":= by") or line.strip() == "Proof"


@dataclass(frozen=True)
class HeaderLine:
    """A line as a header reader sees it. `line` is its index (0-based) in the file; `start` is
    where its header begins, the line of its attributes when they stand on the line above, or
    else `line`; `text` is the line, after those attributes and a space when there are any, as
    older text writes them on one line."""
    start: int
    line: int
    text: str


def header_lines(lines: Sequence[str]) -> list[HeaderLine]:
    """Every line of `lines`, each line holding only attributes joined to the line after it,
    which is not blank: that pair is one `HeaderLine`, and every other line is one of its own."""
    found: list[HeaderLine] = []
    i = 0
    while i < len(lines):
        if (ATTRIBUTES_ONLY.match(lines[i]) and i + 1 < len(lines) and lines[i + 1].strip()):
            found.append(HeaderLine(i, i + 1, normalized_header(
                lines[i].rstrip() + " " + lines[i + 1].lstrip())))
            i += 2
        else:
            found.append(HeaderLine(i, i, normalized_header(lines[i])))
            i += 1
    return found


# Source-header recognition, not Lean name resolution or AST extraction.
MODIFIERS = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|local|scoped)\b\s*)*"
)
DECLARATION = re.compile(
    r"^(theorem|lemma|def|abbrev|instance|opaque|structure|class|inductive)\b(.*)"
)
NAME = re.compile(r"^(«[^»]+»|[^\s:({\[⦃]+)")
# Lean's char literal (Lean/Parser/Basic.lean, charLitFnAux): one character, or one escape.
CHAR_LITERAL = re.compile(r"'(?:[^\\'\n]|\\(?:[\\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'")
# Unicode word characters plus Lean's additional identifier ranges (Init/Meta/Defs.lean).
# Be conservative here: an apostrophe following an identifier must not open a char literal.
IDENTIFIER_REST = re.compile(
    r"[\w'!?\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f"
    r"\U0001d49c-\U0001d59f\u2090-\u209c\u1d62-\u1d6a\u2c7c]"
)


@dataclass(frozen=True)
class Declaration:
    name: str
    line: int


def code_text(source: str, *, mask_strings: bool = True) -> str:
    """Mask comments and optionally string/char literals, preserving every source offset and LF.

    Lean escaped identifiers (`«...»`) are preserved verbatim through `»` so comment openers
    and quotes inside them are never mistaken for comments or literals.
    """
    visible: list[str] = []
    index, depth = 0, 0
    quote = ""
    escaped = False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                visible.append("  ")
                index += 2
                continue
        elif quote:
            if char == "\\" and index + 1 < len(source):
                visible.append(" " if mask_strings else char)
                visible.append(("\n" if source[index + 1] == "\n" else " ")
                               if mask_strings else source[index + 1])
                index += 2
                continue
            if char == quote:
                quote = ""
            visible.append(("\n" if char == "\n" else " ") if mask_strings else char)
            index += 1
            continue
        elif escaped:
            if char == "»":
                escaped = False
            visible.append(char)
            index += 1
            continue
        elif pair == "/-":
            depth = 1
            visible.append("  ")
            index += 2
            continue
        elif pair == "--":
            stop = source.find("\n", index)
            stop = len(source) if stop < 0 else stop
            visible.append(" " * (stop - index))
            index = stop
            continue
        elif char == '"':
            quote = char
            visible.append(" " if mask_strings else char)
            index += 1
            continue
        elif char == "«":
            escaped = True
            visible.append(char)
            index += 1
            continue
        elif char == "'" and (index == 0 or IDENTIFIER_REST.fullmatch(source[index - 1]) is None) \
                and (literal := CHAR_LITERAL.match(source, index)) is not None:
            # Exactly Lean's char literal: one character or one escape between quotes. Any other
            # apostrophe is code, as in `∑'`, `f '' S` or `«term_∘'_»`, and masks nothing.
            visible.append(" " * (literal.end() - index) if mask_strings else literal[0])
            index = literal.end()
            continue
        visible.append("\n" if char == "\n" else (" " if depth else char))
        index += 1
    return "".join(visible)


def code_lines(source: str) -> tuple[str, ...]:
    """Mask comments and string/char literals while preserving line positions used by the index."""
    return tuple(code_text(source).splitlines())


def declaration_lines(source: str) -> tuple[str, ...]:
    """Remove leading attributes/modifiers, including standalone attribute lines."""
    lines: list[str] = []
    attribute_depth = 0
    for source_line in code_lines(source):
        line = normalized_header(source_line)
        remaining = line.lstrip()
        while attribute_depth or remaining.startswith("@["):
            if not attribute_depth:
                attribute_depth = 1
                remaining = remaining[2:]
            stop = 0
            for stop, char in enumerate(remaining, 1):
                if char == "[":
                    attribute_depth += 1
                elif char == "]":
                    attribute_depth -= 1
                    if not attribute_depth:
                        break
            remaining = "" if attribute_depth else remaining[stop:].lstrip()
            if attribute_depth:
                break
        lines.append(MODIFIERS.sub("", remaining))
    return tuple(lines)


def declaration_at(lines: tuple[str, ...], index: int) -> Declaration | None:
    matched = DECLARATION.match(lines[index])
    if matched is None:
        return None
    kind, tail = matched.groups()
    tail = tail.lstrip()
    if not tail:
        tail = next((line for line in lines[index + 1:] if line.strip()), "")
    # Lean permits instance priority before the optional source name.
    if kind == "instance" and re.match(r"^\(priority\s*:=", tail):
        depth = 0
        for stop, char in enumerate(tail, 1):
            depth += (char == "(") - (char == ")")
            if depth == 0:
                tail = tail[stop:].lstrip()
                break
    name = NAME.match(tail)
    if name is not None:
        return Declaration(name.group(1), index + 1)
    if kind == "instance":
        return Declaration(f"<anonymous instance:L{index + 1}>", index + 1)
    return None
