"""Lean comments as exact source intervals, for the tools that rewrite a text without Lean.

Comments nest; strings and quoted identifiers may contain their delimiters literally.
Masking preserves character positions and newlines.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Literal


class LexError(ValueError):
    """A preview cannot safely determine the source's lexical structure."""


@dataclass(frozen=True)
class Comment:
    start: int
    end: int
    kind: Literal["line", "block"]
    closed: bool = True


def comment_spans(source: str, *, tokens: tuple[tuple[int, int], ...] | None = None
                  ) -> tuple[Comment, ...]:
    """All outer comments; supplied Lean token spans replace literal lexing entirely."""
    return _scan(source, tokens=tokens)[0]


# A raw-string prefix is a token, not the tail of a qualified identifier.
_RAW_STRING = re.compile(r'(?<![\w\'.?!])r(?P<hashes>#*)"')
_CHARACTER = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\\])'")


def _scan(source: str, *, strict: bool = False, holes: bool = True,
          tokens: tuple[tuple[int, int], ...] | None = None,
          check_ambiguity: bool = False, string_start: int | None = None
          ) -> tuple[tuple[Comment, ...], int, tuple[tuple[int, int], ...]]:
    """Scan literal chunks and comments, recursively entering interpolation holes.

    The unfinished offset is where the reading of the text could change as more text
    follows. A strict scan refuses incomplete constructs instead of concealing the code
    following them.
    """
    spans: list[Comment] = []
    literals: list[tuple[int, int]] = []
    unfinished = len(source)
    protected = iter(tokens or ())
    token = next(protected, None)

    def unclosed(start: int, kind: str) -> None:
        nonlocal unfinished
        unfinished = min(unfinished, start)
        if strict:
            line = source.count("\n", 0, start) + 1
            raise LexError(f"cannot lex Lean source at line {line}: unfinished {kind}")

    def quoted(start: int, closing: str, escapes: bool, holes: bool = False) -> int:
        index = start + 1
        chunk = start
        while index < len(source):
            if escapes and source[index] == "\\":
                index += 2
            elif source[index] == closing:
                literals.append((chunk, index + 1))
                return index + 1
            elif holes and source[index] == '{':
                literals.append((chunk, index + 1))
                index, closed = code(index + 1, hole=True)
                if not closed:
                    unclosed(start, "interpolated string")
                    return index
                chunk = index - 1
            else:
                index += 1
        literals.append((chunk, len(source)))
        unclosed(start, "string" if closing == '"' else "quoted identifier")
        return len(source)

    def code(index: int, *, hole: bool = False) -> tuple[int, bool]:
        nonlocal unfinished, token
        braces = 0
        while index < len(source):
            start = index
            if tokens is not None:
                # Lean's leaf ranges include literal chunks, including chunks
                # after interpolation holes. Only the gaps can contain comments.
                while token is not None and token[1] <= index:
                    token = next(protected, None)
                if token is not None and token[0] <= index:
                    index = token[1]
                    continue
            raw = _RAW_STRING.match(source, index) if source[index] == 'r' else None
            character = _CHARACTER.match(source, index) if source[index] == "'" else None
            if tokens is None and raw is not None:
                closing = '"' + raw['hashes']
                end = source.find(closing, raw.end())
                index = len(source) if end < 0 else end + len(closing)
                literals.append((start, index))
                if end < 0:
                    unclosed(start, "raw string")
            elif tokens is None and character is not None:
                index = character.end()
                literals.append((start, index))
            elif tokens is None and source[index] == '"':
                if check_ambiguity:
                    ends = [_scan(source, holes=reading, string_start=index)[1]
                            for reading in (False, True)]
                    if ends[0] != ends[1]:
                        line = source.count('\n', 0, index) + 1
                        raise LexError(f'ambiguous string interpolation at line {line}; '
                                       'publish with Lean parse trees')
                index = quoted(index, '"', True, holes)
            elif tokens is None and source[index] == "«":
                index = quoted(index, "»", False)
            elif source.startswith("--", index):
                end = source.find("\n", index)
                index = len(source) if end < 0 else end
                spans.append(Comment(start, index, "line"))
                if end < 0:
                    unfinished = min(unfinished, start)
            elif source.startswith("/-", index):
                depth = 1
                index += 2
                while index < len(source) and depth:
                    if source.startswith("/-", index):
                        depth += 1
                        index += 2
                    elif source.startswith("-/", index):
                        depth -= 1
                        index += 2
                    else:
                        index += 1
                spans.append(Comment(start, index, "block", depth == 0))
                if depth:
                    unclosed(start, "block comment")
            else:
                if hole:
                    if source[index] == '{':
                        braces += 1
                    elif source[index] == '}':
                        if not braces:
                            return index + 1, True
                        braces -= 1
                if index == len(source) - 1 and source[index] in "-/":
                    unfinished = min(unfinished, index)
                index += 1
        return index, not hole

    if string_start is not None:
        # Probe exactly one string from the same opening quote in each reading;
        # comparing whole-file inventories can miss mutually compensating errors.
        end = quoted(string_start, '"', True, holes)
        return tuple(spans), end, tuple(literals)
    code(0)
    return tuple(spans), unfinished, tuple(literals)


def mask_comments(source: str, comments: tuple[Comment, ...] | None = None) -> str:
    """Replace comments by whitespace without changing source offsets or line numbers."""
    pieces: list[str] = []
    cursor = 0
    for comment in comment_spans(source) if comments is None else comments:
        pieces.append(source[cursor:comment.start])
        pieces.append("".join("\n" if char == "\n" else " " for char in source[comment.start:comment.end]))
        cursor = comment.end
    return "".join(pieces) + source[cursor:]


def mask_comments_and_literals(source: str, *, strict: bool = False) -> str:
    """Leave only Lean code, preserving offsets and rows for command accounting.

    Strings (including raw strings), characters and quoted identifiers can contain
    command words and comment delimiters without executing them.
    """
    if strict:
        _scan(source, check_ambiguity=True)
        # Interpolated strings are extensible syntax. No preceding-token list can
        # decide which reading applies. Compare code locations, including options
        # after the string, before trusting either reading for a preview.
        readings: list[str] = []
        for holes in (False, True):
            comments, _, literals = _scan(source, holes=holes)
            readings.append(_masked(source, comments, literals))
        commands = [tuple(match.start() for match in re.finditer(r'set_option(?=\s|«)', code))
                    for code in readings]
        if commands[0] != commands[1]:
            different = min(set(commands[0]) ^ set(commands[1]))
            line = source.count('\n', 0, different) + 1
            raise LexError(f'cannot lex Lean source at line {line}: ambiguous string interpolation '
                           'changes set_option commands; publish with Lean parse trees')
        errors: list[LexError] = []
        for holes in (True, False):
            try:
                comments, _, literals = _scan(source, strict=True, holes=holes)
                return _masked(source, comments, literals)
            except LexError as error:
                errors.append(error)
        raise errors[0]
    comments, _, literals = _scan(source)
    return _masked(source, comments, literals)


def _masked(source: str, comments: tuple[Comment, ...], literals: tuple[tuple[int, int], ...]) -> str:
    intervals = sorted((*literals, *((comment.start, comment.end) for comment in comments)))
    pieces: list[str] = []
    cursor = 0
    for start, end in intervals:
        pieces.append(source[cursor:start])
        pieces.append("".join("\n" if char == "\n" else " " for char in source[start:end]))
        cursor = end
    return "".join(pieces) + source[cursor:]
