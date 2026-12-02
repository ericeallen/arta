"""Account for written formula tokens at the typesetter's output boundary."""

from __future__ import annotations

import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from render.lean_terms import Token, tokenize
from render.source_comments import Comment, without_comments


@dataclass(frozen=True)
class TokenEmission:
    """The nonempty TeX contribution of one source token, including layout operators."""
    token: Token
    tex: str

    @property
    def tokens(self) -> tuple[Token, ...]:
        return (self.token,)


@dataclass(frozen=True)
class SourceReplacement:
    """An explicit opt-in notation rule applied to one exact written source interval."""
    start: int
    end: int
    tex: str
    rule: str


@dataclass(frozen=True)
class RuleEmission:
    """An authored notation replacement accounts for the tokens of its matched rule."""
    tokens: tuple[Token, ...]
    tex: str
    rule: str

    @property
    def token(self) -> Token:
        return self.tokens[0]


@dataclass(frozen=True)
class ScriptGroupEmission:
    """The parentheses enclosing a whole script, which the script's own group already shows.

    This is the one written pair the page does not print: it contributes no
    TeX, so it is accounted for by position instead: `check_tokens` requires that it be a matching
    pair directly after the script's operator. An image's operand, `T '' (A ∪ B)`, set as T(A ∪ B),
    is grouped the same way, by the image's own parentheses.
    """
    opening: Token
    closing: Token

    @property
    def tokens(self) -> tuple[Token, ...]:
        return (self.opening, self.closing)


Emission = TokenEmission | RuleEmission | ScriptGroupEmission


class DroppedToken(ValueError):
    """A written token has no contribution to the rendered formula."""

    def __init__(self, source: str, token: Token, reason: str = "dropped token") -> None:
        self.source = source
        self.token = token
        self.reason = reason
        self.line = 1
        self.path = Path("<formula>")
        super().__init__(reason)

    def locate(self, document: str, path: Path) -> None:
        """Locate the failing fragment's tokens in the original, unflattened source."""
        self.path = path
        wanted = tokenize(without_comments(self.source))[:-1]
        parts = []
        for index, token in enumerate(wanted):
            raw = re.escape(self.source[token.start:token.end])
            if token.kind == "ident":
                raw = r"(?<![\w'!?])" + raw + r"(?![\w'!?])"
            parts.append(f"(?P<t{index}>{raw})")
        matches = list(re.finditer(r"\s*".join(parts), without_comments(document)))
        if matches:
            match = min(matches, key=lambda item: abs(
                document.count("\n", 0, item.start()) + 1 - self.line))
            offset = next((i for i, token in enumerate(wanted)
                           if token.start <= self.token.start < token.end), None)
            if offset is not None:
                position = match.start(f"t{offset}") + self.token.start - wanted[offset].start
                self.line = document.count("\n", 0, position) + 1

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: {self.reason} {self.token.text!r} in formula {self.source!r}"


def check_tokens(source: str, emitted: list[Emission], tex: str, *,
                 comments: tuple[Comment, ...] | None = None) -> None:
    """Re-lex the input and consume distinct output contributions for every token.

    Source positions distinguish repeated names and punctuation. TeX control words are
    indivisible, so a variable cannot borrow a letter from a command's name. A script's
    caret and a division sign contribute their respective layout constructions.
    """
    masked = without_comments(source, comments)
    written = tokenize(masked)[:-1]
    numeric_spans = {(token.start, token.end) for token in written if token.kind == "num"}
    # Independently recognize numeric intervals, without the renderer's lexer.
    # A shared lexer defect must not authorize `1.5 e - 3` for `1.5e-3`.
    for literal in _NUMBER_INVENTORY.finditer(masked):
        spelling = literal.group("number")
        if spelling is None:
            continue
        start, end = literal.span()
        if (start, end) not in numeric_spans:
            raise DroppedToken(source, Token("num", spelling, start, end), "split numeric literal")
    contributions = Counter((token.start, token.end, token.text)
                            for item in emitted for token in item.tokens)
    for token in written:
        key = (token.start, token.end, token.text)
        if contributions[key] != 1:
            raise DroppedToken(source, token, "dropped token" if not contributions[key]
                               else "duplicated token")
        del contributions[key]
    if contributions:
        unexpected = next(token for item in emitted for token in item.tokens
                          if (token.start, token.end, token.text) in contributions)
        raise DroppedToken(source, unexpected, "unexpected token")
    for item in emitted:
        if isinstance(item, ScriptGroupEmission):
            _check_script_group(source, written, item)
    output = tex_tokens(tex)
    occupied: set[int] = set()
    # Match the longest contributions first, so `x` cannot borrow a glyph from `x₁`.
    pieces = sorted(((item, tex_tokens(item.tex)) for item in emitted
                     if not isinstance(item, ScriptGroupEmission)),
                    key=lambda pair: len(pair[1]), reverse=True)
    for item, piece in pieces:
        found = next((i for i in range(len(output) - len(piece) + 1)
                      if piece and output[i:i + len(piece)] == piece
                      and not occupied.intersection(range(i, i + len(piece)))), None)
        if found is None:
            raise DroppedToken(source, item.token)
        occupied.update(range(found, found + len(piece)))


# This lexical inventory deliberately does not share _NUMBER or tokenize's numeric
# branch. Quoted text, identifiers and projections cannot lend a numeral a span.
_NUMBER_INVENTORY = re.compile(
    r'ℝ≥0∞?|"(?:\\.|[^"\\])*"|«[^»]*»|\'(?:\\.|[^\'\\])\'|'
    r"[^\W\d][\w'!?]*(?:\.(?:[\w'!?]+|«[^»]*»))*|"
    r"\.[0-9]+|(?P<number>"
    r"0[bB][01_]*[01]|0[oO][0-7_]*[0-7]|0[xX][0-9a-fA-F_]*[0-9a-fA-F]|"
    r"[0-9][0-9_]*(?<!_)(?:\.(?!\.)(?:[0-9][0-9_]*(?<!_))?)?"
    r"(?:[eE][-+]?[0-9][0-9_]*(?<!_))?)|.", re.DOTALL)


def _check_script_group(source: str, written: list[Token], group: ScriptGroupEmission) -> None:
    """An unprinted pair matches, and stands directly after a script's operator or an unprinted pair."""
    first = next(i for i, token in enumerate(written) if token.start == group.opening.start)
    depth = 0
    for token in written[first:]:
        depth += {"(": 1, ")": -1}.get(token.text, 0)
        if depth == 0:
            matches = token.start == group.closing.start
            break
    else:
        matches = False
    before = written[first - 1] if first else None
    after_script = before is not None and before.text in ("^", "_", "''", "(")
    if not matches or not after_script:
        raise DroppedToken(source, group.opening, "unprinted parentheses that group no whole script")


def tex_tokens(tex: str) -> list[str]:
    """Visible glyph/layout atoms in the renderer's TeX vocabulary.

    Grouping, font selection and spacing do not account for a source token. Hidden
    arguments are skipped altogether: neither a phantom nor a kern's unit can lend
    a missing identifier a letter. Fractions and scripts keep their layout atoms.
    """
    atoms = re.findall(r"\\[A-Za-z]+|\\.|[^\s]", tex)
    visible: list[str] = []
    index = 0
    while index < len(atoms):
        atom = atoms[index]
        index += 1
        if atom in _HIDDEN_ARGUMENT:
            index = _argument_end(atoms, index)
        elif atom in _DIMENSION_COMMANDS:
            # TeX dimensions are numbers followed by units, with optional glue.
            # Match the original lexical atoms, never borrow their `e`, `m` or `x`.
            dimension = re.match(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:pt|pc|in|bp|cm|mm|dd|cc|sp|ex|em|mu)",
                                 "".join(atoms[index:]))
            if dimension is not None:
                index += len(dimension[0])
            elif index < len(atoms) and atoms[index] == "{":
                index = _argument_end(atoms, index)
        elif atom in _DELIMITER_SIZE:
            if index < len(atoms) and atoms[index] == ".":
                index += 1  # `\left.` and `\right.` have no written delimiter.
        elif atom not in _INVISIBLE:
            visible.append(atom)
    return visible


def _argument_end(atoms: list[str], index: int) -> int:
    """Skip one TeX argument, respecting nested groups and escaped braces."""
    if index >= len(atoms) or atoms[index] != "{":
        return min(len(atoms), index + 1)
    depth = 1
    index += 1
    while index < len(atoms) and depth:
        depth += (atoms[index] == "{") - (atoms[index] == "}")
        index += 1
    return index


_HIDDEN_ARGUMENT = frozenset({
    r"\artacomment", r"\phantom", r"\hphantom", r"\vphantom",
    r"\hspace", r"\vspace", r"\mspace",
})
_DIMENSION_COMMANDS = frozenset({r"\kern", r"\mkern", r"\hskip", r"\mskip"})
_DELIMITER_SIZE = frozenset({r"\left", r"\right", r"\middle", r"\big", r"\Big",
                             r"\bigg", r"\Bigg", r"\bigl", r"\bigr", r"\Bigl", r"\Bigr"})
_INVISIBLE = frozenset({
    "{", "}", r"\,", r"\!", r"\;", r"\:", r"\ ", r"\quad", r"\qquad",
    r"\enspace", r"\thinspace", r"\negthinspace", r"\allowbreak", r"\nobreak",
    r"\artanobreak", r"\artabreak", r"\artabreakbetween",
    r"\artabreakinside", r"\artabreakname",
    r"\mathrm", r"\mathit", r"\mathbf", r"\mathsf", r"\mathtt", r"\mathbb",
    r"\mathcal", r"\mathfrak", r"\text", r"\texttt", r"\textrm", r"\textsf",
    r"\textit", r"\textbf", r"\operatorname", r"\artaname",
    r"\mathord", r"\mathop", r"\mathbin", r"\mathrel", r"\mathopen", r"\mathclose",
    r"\mathpunct", r"\mathinner", r"\limits", r"\nolimits",
    r"\displaystyle", r"\textstyle", r"\scriptstyle", r"\scriptscriptstyle",
})
