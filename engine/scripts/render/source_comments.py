# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Lean comments as exact source intervals, shared by parsing and presentation.

Comments nest; strings and quoted identifiers may contain their delimiters literally.
Masking preserves character positions and newlines. Rendering uses the original intervals,
never the mask, so ignoring a comment for parsing cannot silently erase its explanation.
"""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field
import re
from typing import Literal


class LexError(ValueError):
    """A preview cannot safely determine the source's lexical structure."""


class AmbiguousProvenance(ValueError):
    """A published fragment occurs more than once with different comment structure, so its tokens
    cannot be placed; the file is not published rather than published with a guess."""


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

    The unfinished offset lets GrowingComments rescan only the tail whose lexical
    interpretation can change as more editor text arrives. Strict previews refuse
    incomplete constructs instead of concealing the code following them.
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


class GrowingComments:
    """Whether a text read a row at a time ends inside an unclosed comment, as `comment_spans`
    of the whole text would say, scanning only what more text could change: reading n rows
    costs time linear in their length, not quadratic. Mutable, and private to its reader."""

    def __init__(self) -> None:
        self._unfinished = ""
        self._open = False

    def append(self, text: str) -> None:
        tail = self._unfinished + text
        spans, unfinished, _ = _scan(tail)
        self._open = any(not comment.closed for comment in spans)
        self._unfinished = tail[unfinished:]

    @property
    def open(self) -> bool:
        return self._open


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


def literal_spans(source: str, *, interpolated: bool = True) -> tuple[tuple[int, int], ...]:
    """Strings, characters and quoted identifiers as exact source intervals."""
    return _scan(source, holes=interpolated)[2]


def token_comments(source: str, tokens: tuple[tuple[int, int], ...]) -> tuple[Comment, ...]:
    """Comments in token gaps; no literal lexer, including for an unparsed saved-tree tail."""
    spans: list[Comment] = []
    index = 0
    protected = iter(tokens)
    token = next(protected, None)
    while index < len(source):
        while token is not None and token[1] <= index:
            token = next(protected, None)
        if token is not None and token[0] <= index:
            index = token[1]
            continue
        start = index
        if source.startswith('--', index):
            end = source.find('\n', index)
            index = len(source) if end < 0 else end
            spans.append(Comment(start, index, 'line'))
        elif source.startswith('/-', index):
            depth = 1
            index += 2
            while index < len(source) and depth:
                if source.startswith('/-', index):
                    depth += 1
                    index += 2
                elif source.startswith('-/', index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
            spans.append(Comment(start, index, 'block', depth == 0))
        else:
            index += 1
    return tuple(spans)


@dataclass(frozen=True)
class PublicationMask:
    """One file's comments, found only in the gaps between Lean's positioned tokens.

    Readers also ask about trimmed and whitespace-joined source fragments. Map those
    queries back to this inventory, retaining only comments whose opener is in the
    fragment. A fragment inside explanatory prose does not inherit its enclosing
    source comment. Conflicting source occurrences and unlocated comment-bearing
    fragments fail visibly; neither authorizes a new lexical interpretation.
    """
    source: str
    tokens: tuple[tuple[int, int], ...]
    comments: tuple[Comment, ...]
    _fragments: dict[str, tuple[Comment, ...]] = field(default_factory=dict,
                                                     compare=False, repr=False)
    _compact: str = field(init=False, compare=False, repr=False)
    _positions: tuple[int, ...] = field(init=False, compare=False, repr=False)

    def __post_init__(self) -> None:
        positions = tuple(i for i, char in enumerate(self.source) if not char.isspace())
        object.__setattr__(self, '_positions', positions)
        object.__setattr__(self, '_compact', ''.join(self.source[i] for i in positions))

    @classmethod
    def of(cls, source: str, tokens: tuple[tuple[int, int], ...]) -> PublicationMask:
        return cls(source, tokens, token_comments(source, tokens))

    def within(self, text: str) -> tuple[Comment, ...]:
        if text == self.source:
            return self.comments
        if '--' not in text and '/-' not in text:
            return ()
        if text in self._fragments:
            return self._fragments[text]
        positions = tuple(i for i, char in enumerate(text) if not char.isspace())
        compact = ''.join(text[i] for i in positions)
        found: tuple[Comment, ...] | None = None
        start = self._compact.find(compact)
        while start >= 0:
            source_start = self._positions[start]
            source_end = self._positions[start + len(compact) - 1] + 1
            spans: list[Comment] = []
            for comment in self.comments:
                if source_start <= comment.start < source_end:
                    a = bisect_left(self._positions, comment.start, start)
                    b = bisect_left(self._positions, min(comment.end, source_end), a)
                    left = positions[a - start]
                    right = positions[b - start] if b - start < len(positions) else len(text)
                    closed = comment.closed and (comment.kind == 'line' or comment.end <= source_end)
                    spans.append(Comment(left, right, comment.kind, closed))
            candidate = tuple(spans)
            if found is not None and candidate != found:
                raise AmbiguousProvenance('FAILED: ambiguous publication comment provenance; retain source offsets')
            found = candidate
            start = self._compact.find(compact, start + 1)
        if found is None:
            raise ValueError(f'publication fragment has no comment provenance: {text!r}')
        self._fragments[text] = found
        return found


_PUBLICATION_MASK: ContextVar[PublicationMask | None] = ContextVar('publication_mask', default=None)


@contextmanager
def publication_comments(mask: PublicationMask | None) -> Iterator[None]:
    """Share a file's authoritative mask with all publication readers, including formulas."""
    token = _PUBLICATION_MASK.set(mask)
    try:
        yield
    finally:
        _PUBLICATION_MASK.reset(token)


def current_publication_mask() -> PublicationMask | None:
    return _PUBLICATION_MASK.get()


def comments_in(source: str) -> tuple[Comment, ...]:
    mask = _PUBLICATION_MASK.get()
    return mask.within(source) if mask is not None else comment_spans(source)


def without_comments(source: str, comments: tuple[Comment, ...] | None = None) -> str:
    return _masked(source, comments_in(source) if comments is None else comments, ())


class _PublicationComments:
    def __init__(self, mask: PublicationMask) -> None:
        self._mask = mask
        self._source = ''
        self.open = False

    def append(self, text: str) -> None:
        self._source = self._source + text if self.open else text
        self.open = any(not comment.closed for comment in self._mask.within(self._source))


def growing_comments() -> GrowingComments | _PublicationComments:
    mask = _PUBLICATION_MASK.get()
    return GrowingComments() if mask is None else _PublicationComments(mask)
