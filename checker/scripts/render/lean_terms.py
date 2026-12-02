"""Lean 4 term notation, read from text into a tree for typesetting.

This is a reader for display, not a second Lean: it knows the core and Mathlib notation that
claims are written in (binders, big operators, the arithmetic and logical operators with Lean's
precedences, set-builder notation, norms and floors, casts, field projections), and anything else
is a `ParseError`, which the renderer shows as monospace source. It never guesses: an operator it
does not know ends the term, and a term that does not end where its text does is refused.

Pattern variables, `#1` … `#9` for terms and `#x` for a bound name, are read only when
`patterns=True`, for the keys of the notation table (`notation.py`).
"""

from __future__ import annotations

import re
import unicodedata
from collections.abc import Iterable, Iterator, Mapping
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from typing import Final, Literal, Union

from render.source_comments import comments_in


class ParseError(Exception):
    """The text is not a term this reader knows."""


# ---------------------------------------------------------------------------------------------
# The tree.


@dataclass(frozen=True)
class Name:
    """An identifier as written, dotted parts and all: `p`, `Real.sqrt`, `J₀`."""
    name: str


@dataclass(frozen=True)
class Num:
    text: str


@dataclass(frozen=True)
class Str:
    text: str


@dataclass(frozen=True)
class Char:
    """A character literal, `'a'`, by its written spelling between the quotes (`\\n` stays
    two characters)."""
    text: str


@dataclass(frozen=True)
class Meta:
    """A pattern variable of the notation table: `#1` matches a term, `#x` a bound name."""
    name: str


@dataclass(frozen=True)
class Hole:
    """`_` or `·`."""
    text: str


@dataclass(frozen=True)
class App:
    """`fn a₁ … aₙ`, its arguments gathered."""
    fn: Term
    args: tuple[Term, ...]


@dataclass(frozen=True)
class Infix:
    op: str
    lhs: Term
    rhs: Term


@dataclass(frozen=True)
class Prefix:
    """`¬ p`, `-x`."""
    op: str
    arg: Term


@dataclass(frozen=True)
class Postfix:
    """`x⁻¹`, `Oˣ`, `sᶜ`, `n !`."""
    op: str
    arg: Term


@dataclass(frozen=True)
class Ascribe:
    """A written type ascription, `(e : T)`, retained with its type."""
    term: Term
    type: Term


@dataclass(frozen=True)
class Coe:
    """A written coercion mark: `↑e`, `⇑e`, or `↥e`."""
    term: Term
    symbol: Literal["↑", "⇑", "↥"] = "↑"


@dataclass(frozen=True)
class Tuple:
    items: tuple[Term, ...]


@dataclass(frozen=True)
class Anon:
    """`⟨a, b⟩`."""
    items: tuple[Term, ...]


@dataclass(frozen=True)
class SetLit:
    """`{a, b}`; `{}` is the empty set."""
    items: tuple[Term, ...]


@dataclass(frozen=True)
class Binder:
    """One group of bound names and what bounds them: `x y : T` (`rel` ":"), `x ∈ s`, `ε > 0`,
    or bare names (`rel` None). `bound` is the type or the bounding term; a congruence
    binder also retains its written modulus kind and value."""
    names: tuple[str, ...]
    rel: str | None
    bound: Term | None
    modulus: tuple[str, Term] | None = None

    def __post_init__(self) -> None:
        if self.modulus is not None and (self.rel not in {"≡", "≢"} or self.bound is None):
            raise ValueError("a modular binder needs a congruence relation and an operand")


@dataclass(frozen=True)
class PatternBinder:
    """A lambda's destructuring tuple pattern, retaining its nested tuple structure."""
    pattern: Tuple


@dataclass(frozen=True)
class DeclarationBinder:
    """A written declaration binder, retaining explicit/implicit/instance delimiters."""
    opening: str
    names: tuple[str, ...]
    type: Term | None
    start: int
    end: int


@dataclass(frozen=True)
class SetBuilder:
    """`{x | p}`, `{x ∈ s | p}`, `{x : T | p}`, and the subtype `{x // p}` (`subtype`)."""
    binder: Binder
    pred: Term
    subtype: bool = False


@dataclass(frozen=True)
class Delim:
    """A term between matched delimiters that mean an operation: `‖x‖`, `|x|`, `⌊x⌋`, `⌈x⌉`,
    `⌊x⌋₊`, `⌈x⌉₊`, `⟪x, y⟫` (`items` the inside, one term except for the inner product)."""
    kind: str
    items: tuple[Term, ...]


@dataclass(frozen=True)
class IfThenElse:
    cond: Term
    then: Term
    else_: Term


@dataclass(frozen=True)
class MatchAlternative:
    """Pattern groups sharing one body: `| p, q | r, s => body`."""
    patterns: tuple[tuple[Term, ...], ...]
    body: Term


@dataclass(frozen=True)
class Match:
    """A match's discriminants and alternatives, retaining their written order; or, `head`
    `fun₀`, Mathlib's finitely supported function by its values, which has no discriminants."""
    discriminants: tuple[Term, ...]
    alternatives: tuple[MatchAlternative, ...]
    head: Literal["match", "fun₀"] = "match"


@dataclass(frozen=True)
class Proj:
    """`e.f`, `h.1`: a field of `e`, generalized field notation."""
    term: Term
    field: str


@dataclass(frozen=True)
class Index:
    """An optional or defaulting indexed access, `xs[i]?` or `xs[i]!`."""
    collection: Term
    index: Term
    suffix: Literal["?", "!"]


@dataclass(frozen=True)
class Quant:
    """A binding construct: `∀`, `∃`, `∃!`, `Σ`, `fun`, `∑`, `∏`, `⋃`, `⋂`, `∫`. `extra` is a big
    operator's `with` filter or an integral's measure (`∂μ`)."""
    kind: str
    binders: tuple[Binder | PatternBinder, ...]
    body: Term
    extra: Term | None = None


@dataclass(frozen=True)
class NamedArg:
    """`(x := t)`, a written argument whose name and value are retained by default."""
    name: str
    value: Term


@dataclass(frozen=True)
class Hom:
    """Bundled maps over a ring, with arrow `→ₗ`, `→ₐ`, `≃ₗ`, or `≃ₐ`."""
    kind: str
    ring: Term
    source: Term
    target: Term


@dataclass(frozen=True)
class ModEq:
    """`a ≡ b [ZMOD n]` or its written negation `a ≢ b [ZMOD n]`."""
    lhs: Term
    rhs: Term
    kind: str
    modulus: Term
    relation: str = "≡"


@dataclass(frozen=True)
class QuotedName:
    """A name literal, `` `this `` or ``` ``Nat.succ ```, its backquotes retained in `text`."""
    text: str


@dataclass(frozen=True)
class StructInst:
    """A structure instance, `{ x := a, y := b }`, or an update, `{ s with x := a }`: its fields
    and values in the written order."""
    base: Term | None
    fields: tuple[tuple[str, Term], ...]


@dataclass(frozen=True)
class Do:
    """A `do` block, as written after its `do`: its `let x ← e`, `guard p`, `match` alternatives
    and its result, each line a program's, which no notation replaces."""
    text: str


@dataclass(frozen=True)
class Quotation:
    """A quoted ArtaReader sentence, `⟪Suppose p⟫`: a value whose text is the sentence written
    between the brackets, retained as written."""
    text: str


Term = Union[Name, Num, Str, Char, Meta, Hole, App, Infix, Prefix, Postfix, Ascribe, Coe, Tuple, Anon,
             SetLit, SetBuilder, Delim, IfThenElse, Match, Proj, Index, Quant, ModEq, NamedArg, Hom,
             QuotedName, StructInst, Quotation, Do]
TERM_CLASSES: Final = (Name, Num, Str, Char, Meta, Hole, App, Infix, Prefix, Postfix, Ascribe, Coe, Tuple,
                       Anon, SetLit, SetBuilder, Delim, IfThenElse, Match, Proj, Index, Quant, ModEq,
                       NamedArg, Hom, QuotedName, StructInst, Quotation, Do)


# ---------------------------------------------------------------------------------------------
# Tokens.

TokenKind = Literal["ident", "num", "str", "char", "sym", "proj", "meta", "name", "eof"]


@dataclass(frozen=True)
class Token:
    kind: TokenKind
    text: str
    start: int
    end: int


# Symbols, longest first when lexing. `−` (U+2212) is read as `-`, as a paper's text writes it.
SYMBOLS: Final = sorted({
    ":=", "=>", "↦", "→", "←", "↔", "≠", "≤", "≥", "<", ">", "=", "∈", "∉", "⊆", "⊂", "⊇", "⊃",
    "⊈", "⊄", "⊉", "⊅", "≰", "≱", "≮", "≯", "≢",
    "∣", "∤", "∧", "∨", "¬", "∀", "∃!", "∃", "∑", "∏", "⋃", "⋂", "∫", "+", "-", "*", "⋅", "/", "%",
    "^", "•", "∘", "⁻¹", "ˣ", "ᶜ", "⧸", "\\", "∪", "∩", "×ˢ", "×", "(", ")", "[", "]", "{", "}",
    "⟨", "⟩", "‹", "›", "‖", "|", "⌊", "⌋₊", "⌋", "⌈", "⌉₊", "⌉", ",", ":", "..", "↑", "⇑", "!", "?", "≡", "∂",
    "≪", "⟪", "⟫", "∞", "·", "@", "∅", "⊤", "⊥", "≃", "≅", "//", "√", "∆", "⊔", "⊓", "<;>", "$",
    "<|", "|>", "∑'", "∏'", "∑ᶠ", "∏ᶠ", "![", "::", "++", "∀ᶠ", "∃ᶠ", "∀ᵐ", "→ₗ[", "→ₐ[",
    "≃ₗ[", "≃ₐ[", "→+*", "→*", "→+", "≃+*", "∗", "∫⁻", "≃ᵢ", "⟂", "''", "⁻¹'", "⟮", "⟯", "↥", "≈", "∼", "⊗", "⊕", "▸", "#", "⦃", "⦄", "↾",
    "∘ₗ", "*ᵥ", "⬝ᵥ", "ᵗ", "ʹ", "⁰", "†", "ᗮ", "Π", "Σ", "⨅", "⋃₀", "…", "⋯",
    # Lean's Boolean and monadic operators, as a program's text writes them.
    "==", "!=", "&&", "||", ">>=", "<$>", "<|>", "←", ";",
    # These are whole Mathlib operator tokens, not equality followed by an indexed name.
    # They remain unsupported by the term reader rather than being misread as `o[l]`.
    "=o[", "=O[", "=Θ[",
}, key=len, reverse=True)

KEYWORDS: Final = frozenset({
    "fun", "λ", "if", "then", "else", "with", "in", "at", "by", "match", "let", "have", "show",
    "from", "do", "using",
})

# Subscripts Lean allows in an identifier after its first character.
_SUBSCRIPTS: Final = frozenset("₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ")
# Letters that are notation, not names: `λ` is `fun`, `Π` and `Σ` are binders.
_NOT_LETTERS: Final = frozenset("λΠΣᗮ")
@dataclass(frozen=True)
class InfixRule:
    prec: int
    rhs: int


@dataclass(frozen=True)
class DeclaredNotation:
    """What the Lean declarations in a file's scope add to what this module reads: each infix
    operator's rule, as its declaration gives it, and the symbols that take no argument. `added`
    is the operators the lexer would not otherwise read; `symbols` every symbol, longest first."""
    infix: Mapping[str, InfixRule]
    nullary: tuple[str, ...]
    added: frozenset[str]
    symbols: tuple[str, ...]


NO_NOTATION: Final = DeclaredNotation({}, (), frozenset(), tuple(SYMBOLS))
_DECLARED: ContextVar[DeclaredNotation] = ContextVar("declared_notation", default=NO_NOTATION)


def notation_of(infix: Mapping[str, InfixRule], nullary: Iterable[str]) -> DeclaredNotation:
    """The notation of these declarations. A word needs nothing, being read as a name already,
    and so does a nullary symbol the lexer reads as written (`-∞`). An indexed operator's `_`
    (`T |_ U`) is the parser's to read, since lexing it would steal a wildcard (`|_ =>`)."""
    operators = {symbol: rule for symbol, rule in infix.items()
                 if not _ident_start(symbol[0]) and not symbol.endswith("_")}
    added = frozenset(operators) - frozenset(SYMBOLS)
    return DeclaredNotation(
        operators, tuple(sorted((symbol for symbol in nullary if not _lexes_as_written(symbol)),
                                key=len, reverse=True)),
        added, tuple(sorted(added | frozenset(SYMBOLS), key=len, reverse=True)))


def _lexes_as_written(symbol: str) -> bool:
    try:
        return all(token.kind != "num" or token.text.isascii() for token in tokenize(symbol))
    except ParseError:
        return False


@contextmanager
def declared_notation(notation: DeclaredNotation) -> Iterator[None]:
    """Read what runs inside as a file with this notation in scope. Which operators a file has
    is the file's, as a Lean parse's is its environment's, so it is scoped, not passed through
    every reader; nothing outside the scope sees it."""
    token = _DECLARED.set(notation)
    try:
        yield
    finally:
        _DECLARED.reset(token)


def infix_rule(symbol: str) -> InfixRule | None:
    """How `symbol` groups: its declaration in scope, else Lean's and Mathlib's, below."""
    declared = _DECLARED.get().infix.get(symbol)
    return declared if declared is not None else INFIX.get(symbol)


def _rule_of(symbol: str) -> InfixRule:
    """`infix_rule` of an operator Lean itself has, so that one exists."""
    return _DECLARED.get().infix.get(symbol, INFIX[symbol])


def added_infix() -> frozenset[str]:
    """The operators in scope that only their declarations make operators."""
    return _DECLARED.get().added


# Mathlib's atomic type notation, longest first, before a leading ℝ is read as a name.
_COMPOSITE_NAMES: Final = ("ℝ≥0∞", "ℝ≥0")


def _ident_start(c: str) -> bool:
    if c == "_":
        return True
    if c in _NOT_LETTERS:
        return False
    return unicodedata.category(c) in ("Lu", "Ll", "Lt", "Lo")


def _ident_rest(c: str) -> bool:
    return (_ident_start(c) or c.isdecimal() or c in "'!?" or c in _SUBSCRIPTS
            or unicodedata.category(c) in ("Mn", "Mc"))


# Lean's character literal: one character or one escape between single quotes.
_CHAR: Final = re.compile(r"'(\\(?:u\{[0-9A-Fa-f]+\}|u[0-9A-Fa-f]{4}|x[0-9A-Fa-f]{2}|[\\'\"ntr])|[^'\\\n])'")

# Lean.Parser.Basic.numberFnAux/takeDigitsFn: separators may repeat, including
# after a base prefix, but every digit sequence must end in a digit.
_NUMBER: Final = re.compile(
    r"(?:0[bB](?:_*[01])+|0[oO](?:_*[0-7])+|0[xX](?:_*[0-9a-fA-F])+|"
    r"[0-9](?:_*[0-9])*(?:\.(?!\.)(?:[0-9](?:_*[0-9])*)?)?"
    r"(?:[eE][+-]?[0-9](?:_*[0-9])*)?)")


def tokenize(text: str, patterns: bool = False) -> list[Token]:
    """The tokens of `text`; a character no token begins with is a `ParseError`."""
    tokens: list[Token] = []
    comments = {comment.start: comment for comment in comments_in(text)}
    declared = _DECLARED.get()
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if (comment := comments.get(i)) is not None:
            if not comment.closed:
                raise ParseError("unterminated comment")
            i = comment.end
            continue
        attached = i > 0 and not text[i - 1].isspace()
        if c == "." and attached and i + 1 < n and tokens and tokens[-1].kind in ("ident", "sym", "meta", "proj") \
                and (tokens[-1].kind != "sym" or tokens[-1].text in (")", "⟩", "]", "}", "?", "!")) \
                and (_ident_start(text[i + 1]) or text[i + 1].isdecimal()):
            j = i + 1
            while j < n and (_ident_rest(text[j]) if _ident_start(text[i + 1]) else text[j].isdecimal()):
                j += 1
            tokens.append(Token("proj", text[i + 1:j], i, j))
            i = j
            continue
        if patterns and c == "#" and i + 1 < n and (text[i + 1].isdigit() or text[i + 1].islower()):
            tokens.append(Token("meta", text[i + 1], i, i + 2))
            i += 2
            continue
        if c == "«":
            end = text.find("»", i)
            if end < 0:
                raise ParseError("unterminated «")
            tokens.append(Token("ident", text[i + 1:end], i, end + 1))
            i = end + 1
            continue
        if composite := next((name for name in (*declared.nullary, *_COMPOSITE_NAMES)
                              if text.startswith(name, i)), None):
            tokens.append(Token("ident", composite, i, i + len(composite)))
            i += len(composite)
            continue
        if _ident_start(c) or (c == "." and i + 1 < n and _ident_start(text[i + 1])):
            j = i + 1
            while True:
                while j < n and _ident_rest(text[j]):
                    j += 1
                # A dotted name continues through `.` and a further part; `h.1` is a projection.
                if j + 1 < n and text[j] == "." and _ident_start(text[j + 1]):
                    j += 1
                    continue
                break
            if text[i:j] in ("Type", "Sort") and text.startswith("*", j):
                j += 1
            tokens.append(Token("ident", text[i:j], i, j))
            i = j
            continue
        if c.isdecimal():
            number = _NUMBER.match(text, i)
            if number is None:
                raise ParseError("non-ASCII numeral")
            j = number.end()
            tokens.append(Token("num", text[i:j], i, j))
            i = j
            continue
        if c == "`":
            # A name literal, `` `x `` or ``` ``x ```: its parts as an identifier's, or `«…»`.
            j = i + 1
            if j < n and text[j] == "`":
                j += 1
            if j < n and text[j] == "«":
                close = text.find("»", j)
                if close < 0:
                    raise ParseError("unterminated «")
                j = close + 1
            elif j < n and _ident_start(text[j]):
                j += 1
                while True:
                    while j < n and _ident_rest(text[j]):
                        j += 1
                    if j + 1 < n and text[j] == "." and _ident_start(text[j + 1]):
                        j += 1
                        continue
                    break
            else:
                raise ParseError("a backquote that begins no name")
            tokens.append(Token("name", text[i:j], i, j))
            i = j
            continue
        if c == "'" and (char := _CHAR.match(text, i)):
            # A name's primes, `x'`, were read with the name; a quote that begins a token
            # begins a character literal.
            tokens.append(Token("char", char[1], i, char.end()))
            i = char.end()
            continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise ParseError("unterminated string")
            tokens.append(Token("str", text[i + 1:j], i, j + 1))
            i = j + 1
            continue
        if c == "−":
            tokens.append(Token("sym", "-", i, i + 1))
            i += 1
            continue
        if text.startswith("[X]", i) and attached:  # the polynomial ring `R[X]`, not a list
            tokens.append(Token("sym", "[X]", i, i + 3))
            i += 3
            continue
        for symbol in declared.symbols:
            if text.startswith(symbol, i):
                tokens.append(Token("sym", symbol, i, i + len(symbol)))
                i += len(symbol)
                break
        else:
            raise ParseError(f"unexpected character {c!r}")
    tokens.append(Token("eof", "", n, n))
    return tokens


# ---------------------------------------------------------------------------------------------
# Precedences, Lean's and Mathlib's: (left binding power, the right operand's, kind).

MAX: Final = 1024


def _left(p: int) -> InfixRule:
    return InfixRule(p, p + 1)


def _right(p: int) -> InfixRule:
    return InfixRule(p, p)


INFIX: Final[dict[str, InfixRule]] = {
    "↔": _left(20), "→": _right(25), "∨": _right(30), "∧": _right(35),
    "=": _left(50), "≠": _left(50), "<": _left(50), ">": _left(50), "≤": _left(50),
    "≥": _left(50), "∈": _left(50), "∉": _left(50), "⊆": _left(50), "⊂": _left(50),
    "⊈": _left(50), "⊄": _left(50), "⊉": _left(50), "⊅": _left(50),
    "≰": _left(50), "≱": _left(50), "≮": _left(50), "≯": _left(50), "≢": _left(50),
    "⊇": _left(50), "⊃": _left(50), "∣": _left(50), "∤": _left(50), "≃": _left(25),
    "≅": _left(25), "≈": _left(50), "∼": _left(50), "≪": _left(50), "≡": _left(50),
    "⧸": _left(35), "×": _right(35), "∪": _left(65), "∩": _left(70), "\\": _left(70),
    "+": _left(65), "-": _left(65), "*": _left(70), "⋅": _left(70), "/": _left(70), "%": _left(70),
    "•": _right(73), "^": _right(75), "×ˢ": _right(82), "∘": _right(90), "⊗": _left(100),
    "⊕": _left(30), "⊔": _left(68), "⊓": _left(69), "∆": _left(100), "::": _right(67),
    "++": _left(65), "''": _left(80), "⁻¹'": _left(80), "≃ᵢ": _left(25), "→+*": _right(25),
    "→*": _right(25), "→+": _right(25), "≃+*": _left(25), "↾": _left(90),
    "∘ₗ": _right(80), "*ᵥ": _right(73), "⬝ᵥ": _left(72),
    "==": _left(50), "!=": _left(50), "&&": _left(35), "||": _left(30), ">>=": _left(55),
    "<$>": _right(100), "<|>": _right(20),
}
# Bundled maps over a ring, `V →ₗ[F] W`: the arrow, then the ring, then `]`.
HOM_ARROWS: Final = {"→ₗ[": "→ₗ", "→ₐ[": "→ₐ", "≃ₗ[": "≃ₗ", "≃ₐ[": "≃ₐ"}

POSTFIX: Final = frozenset({"⁻¹", "ˣ", "ᶜ", "∗", "⟂", "[X]", "ᵗ", "ʹ", "⁰", "†", "ᗮ"})

# Big operators and their bodies' precedence (Mathlib's `notation3` for ∑ reads its body at 67,
# for ⋃ and ⋂ at 60, so that `⋃ i, U i ∧ p` is `(⋃ i, U i) ∧ p`).
BIG_OPERATORS: Final[dict[str, int]] = {"∑": 67, "∏": 67, "∑'": 67, "∏'": 67, "∑ᶠ": 67, "∏ᶠ": 67,
                                        "⋃": 60, "⋂": 60, "∫": 60, "∫⁻": 60}
QUANTIFIERS: Final = frozenset({"∀", "∃", "∃!", "∀ᶠ", "∃ᶠ", "∀ᵐ", "Π", "Σ"})

# Tokens after which a term's argument list cannot continue.
_ARGUMENT_STARTS: Final = frozenset({"(", "⟨", "‹", "{", "‖", "|", "⌊", "⌈", "↑", "⇑", "↥", "@", "·", "∅", "![",
                                     "⊤", "⊥", "∞", "⟪", "√", "⋃₀", "["})

# The prefix negations: a proposition's `¬ p` and Lean's Boolean `!b` (`not b`), a different
# operation, which the page keeps as written.
_NEGATIONS: Final = frozenset({"¬", "!"})


def is_negation(tokens: list[Token], i: int) -> bool:
    """Whether the `!` at `tokens[i]` is Lean's Boolean negation, `!b`, not the factorial `n !`:
    it is written against the operand it negates and apart from what precedes it."""
    if i >= len(tokens) - 1 or tokens[i].kind != "sym" or tokens[i].text != "!":
        return False
    token, following = tokens[i], tokens[i + 1]
    if following.start != token.end or not (
            following.kind in ("ident", "num", "str", "char", "meta", "name")
            or following.text in _ARGUMENT_STARTS or following.text in _NEGATIONS):
        return False
    previous = tokens[i - 1] if i else None
    return previous is None or previous.end < token.start or not _ends_operand(previous) \
        or is_negation(tokens, i - 1)  # `!!b`


def _ends_operand(token: Token) -> bool:
    """Whether `token` can end an operand, so that a `!` written against it is its factorial."""
    return token.kind in ("ident", "num", "proj", "str", "char", "name", "meta") or token.text in (
        ")", "]", "}", "⟩", "›", "⟫", "‖", "|", "⌋", "⌉", "⌋₊", "⌉₊", "?", "!") or token.text in POSTFIX


# Binder predicates: `∀ ε > 0`, `∃ n ≥ N`, `∑ x ∈ s`.
_BINDER_RELATIONS: Final = frozenset({
    "∈", "∉", "<", ">", "≤", "≥", "≠", "⊆", "⊂", "⊇", "⊃",
    "⊈", "⊄", "⊉", "⊅", "≰", "≱", "≮", "≯", "∤", "≢"})


@dataclass(frozen=True)
class TermSpan:
    """A parsed term occurrence and its exact written character range."""
    start: int
    end: int
    term: Term


class _Parser:
    def __init__(self, tokens: list[Token], text: str = "", column: int | None = None,
                 *, record_spans: bool = False) -> None:
        self.tokens = list(tokens)
        self.text = text
        # The source column of `text`'s first character, when `text` is written source with its
        # line breaks and indentation, so that layout can end a match's alternatives.
        self.column = column
        self.i = 0
        self.power_ends: dict[int, int] = {}
        self.postfix_bases: dict[int, int] = {}
        self.divisions: dict[int, tuple[int, int]] = {}
        self.record_spans = record_spans
        self.spans: list[TermSpan] = []

    # -- helpers

    def peek(self, k: int = 0) -> Token:
        return self.tokens[min(self.i + k, len(self.tokens) - 1)]

    def next(self) -> Token:
        token = self.peek()
        self.i += 1
        return token

    def at(self, text: str) -> bool:
        token = self.peek()
        return token.kind in ("sym", "ident") and token.text == text

    def source_column(self, token: Token) -> int:
        assert self.column is not None
        line = self.text.rfind("\n", 0, token.start) + 1
        return token.start - line + (self.column if line == 0 else 0)

    def expect(self, text: str) -> None:
        if not self.at(text):
            raise ParseError(f"expected {text!r}, found {self.peek().text!r}")
        self.i += 1

    # -- terms

    def term(self, prec: int, stops: frozenset[str]) -> Term:
        start = self.i
        term = self._term(prec, stops)
        self.record(term, start)
        return term

    def record(self, term: Term, start: int) -> None:
        if self.record_spans and self.i > start:
            self.spans.append(TermSpan(self.tokens[start].start,
                                       self.tokens[self.i - 1].end, term))

    def _term(self, prec: int, stops: frozenset[str]) -> Term:
        start = self.i
        left = self.leading(stops)
        self.record(left, start)
        while True:
            token = self.peek()
            if token.kind == "eof" or (token.kind in ("sym", "ident") and token.text in stops):
                return left
            # The underscore belongs to this trailing operator only. Lexing `|_` as a
            # token would steal the wildcard in compact match alternatives (`|_ =>`).
            if token.text == "|" and self.peek(1).kind == "ident" \
                    and self.peek(1).text.startswith("_") and token.end == self.peek(1).start:
                power = _rule_of("^")
                if power.prec < prec:
                    return left
                self.i += 1
                indexed = self.peek()
                suffix = indexed.text[1:]
                if suffix:
                    self.tokens[self.i] = Token("num" if suffix.isdecimal() else "ident",
                                                suffix, indexed.start + 1, indexed.end)
                else:
                    self.i += 1
                left = Infix("|_", left, self.term(power.rhs, stops))
                self.record(left, start)
                continue
            rule = infix_rule(token.text) if token.kind == "sym" else None
            if rule is not None:
                if rule.prec < prec:
                    return left
                operator = self.i
                self.i += 1
                rhs = self.term(rule.rhs, stops)
                if token.text == "^":
                    self.power_ends[operator] = self.i
                elif token.text == "/":
                    self.divisions[operator] = (start, self.i)
                modulus = self.congruence_modulus() if token.text in {"≡", "≢"} else None
                if modulus is not None:
                    left = ModEq(left, rhs, modulus[0], modulus[1], token.text)
                else:
                    left = Infix(token.text, left, rhs)
                self.record(left, start)
                continue
            if token.kind == "sym" and token.text in HOM_ARROWS:
                if 25 < prec:
                    return left
                self.i += 1
                ring = self.term(0, frozenset({"]"}))
                self.expect("]")
                left = Hom(HOM_ARROWS[token.text], ring, left, self.term(25, stops))
                self.record(left, start)
                continue
            if token.kind == "sym" and token.text in POSTFIX:
                self.postfix_bases[self.i] = start
                self.i += 1
                left = Postfix(token.text, left)
                self.record(left, start)
                continue
            if token.kind == "sym" and token.text == "!" and not self.negation_at():
                self.i += 1
                left = Postfix("!", left)
                self.record(left, start)
                continue
            if prec <= MAX and self.starts_argument(stops):
                args: list[Term] = []
                while self.starts_argument(stops):
                    args.append(self.argument(stops))
                    if self.record_spans:
                        prefix = App(left.fn, left.args + tuple(args)) if isinstance(left, App) \
                            else App(left, tuple(args))
                        self.record(prefix, start)
                left = App(left.fn, left.args + tuple(args)) if isinstance(left, App) \
                    else App(left, tuple(args))
                continue
            return left

    def negation_at(self) -> bool:
        return is_negation(self.tokens, self.i)

    def starts_argument(self, stops: frozenset[str]) -> bool:
        token = self.peek()
        if token.kind == "sym" and token.text == "!" and token.text not in stops:
            return self.negation_at()
        if token.kind in ("num", "str", "char", "meta", "name"):
            return True
        if token.kind == "ident":
            return token.text not in KEYWORDS or token.text in ("fun", "λ")
        if token.kind == "sym":
            if token.text == "[":
                previous = self.tokens[self.i - 1]
                if self.peek(1).text.endswith("MOD") or previous.end == token.start:
                    return False  # a modulus or adjacent notation (`=o[l]`), not a list argument
            return token.text in _ARGUMENT_STARTS and token.text not in stops
        return False

    def argument(self, stops: frozenset[str]) -> Term:
        start = self.i
        term = self._argument(stops)
        self.record(term, start)
        return term

    def _argument(self, stops: frozenset[str]) -> Term:
        start = self.i
        token = self.peek()
        if (token.kind == "ident" and token.text in ("fun", "λ")) or token.text == "!":
            return self.leading(stops)
        # Lean's `x⁻¹` binds tighter than application: `gaussSum A⁻¹ ψ` is `gaussSum (A⁻¹) ψ`.
        term = self.projections(self.atom(stops))
        while self.peek().kind == "sym" and self.peek().text in POSTFIX:
            self.postfix_bases[self.i] = start
            term = Postfix(self.next().text, term)
        return term

    def projections(self, term: Term) -> Term:
        while self.peek().kind == "proj" or self.at("⟮") or (
                self.at("[") and self.tokens[self.i - 1].end == self.peek().start):
            if self.at("⟮"):  # `p⟮T⟯`: a polynomial evaluated at an operator
                self.i += 1
                term = App(term, self.items("⟯"))
            elif self.at("["):  # attached notation such as `P[U]`, not a separate list argument
                self.i += 1
                items = self.items("]")
                if self.peek().text in ("?", "!") and self.peek().start == self.tokens[self.i - 1].end:
                    if len(items) != 1:
                        raise ParseError("one index before an indexed-access suffix")
                    suffix: Literal["?", "!"] = "?" if self.next().text == "?" else "!"
                    term = Index(term, items[0], suffix)
                else:
                    term = App(term, items)
            else:
                term = Proj(term, self.next().text)
        return term

    def leading(self, stops: frozenset[str]) -> Term:
        token = self.peek()
        if token.kind == "sym":
            if token.text in _NEGATIONS:  # `¬ p`, and Lean's Boolean `!b`: both read their operand at 40
                self.i += 1
                return Prefix(token.text, self.term(40, stops))
            if token.text == "-":
                self.i += 1
                return Prefix("-", self.term(75, stops))
            if token.text in QUANTIFIERS or token.text in BIG_OPERATORS:
                return self.binding(stops)
        if token.kind == "ident" and token.text in ("fun", "λ"):
            return self.binding(stops)
        if token.kind == "ident" and token.text == "do":
            return self.do_block(stops)
        if token.kind == "ident" and token.text in ("match", "fun₀"):
            if "|" in stops and self.column is None:
                # Lean ends a match nested in an alternative by layout, which joined text has lost.
                raise ParseError("parenthesize a nested match to disambiguate its alternatives")
            return self.match_term(stops) if token.text == "match" else self.finsupp(stops)
        if token.kind == "ident" and token.text == "if":
            self.i += 1
            if self.peek().kind == "ident" and self.peek(1).text == ":":
                self.i += 2  # `if h : c then …`: the name is the proof's, not the reader's
            cond = self.term(0, frozenset({"then"}))
            self.expect("then")
            then = self.term(0, frozenset({"else"}))
            self.expect("else")
            return IfThenElse(cond, then, self.term(0, stops))
        return self.projections(self.atom(stops))

    def match_term(self, stops: frozenset[str]) -> Match:
        self.expect("match")
        discriminants: list[Term] = [self.term(0, frozenset({",", "with"}))]
        while self.at(","):
            self.i += 1
            discriminants.append(self.term(0, frozenset({",", "with"})))
        self.expect("with")
        return Match(tuple(discriminants), self.alternatives(len(discriminants), stops))

    def finsupp(self, stops: frozenset[str]) -> Match:
        """Mathlib's `fun₀ | i => a | j => b`: a match's alternatives, with no discriminants."""
        self.expect("fun₀")
        return Match((), self.alternatives(1, stops), "fun₀")

    def alternatives(self, discriminants: int, stops: frozenset[str]) -> tuple[MatchAlternative, ...]:
        """A match's alternatives, each pattern group with one pattern for each of
        `discriminants`."""
        alternatives: list[MatchAlternative] = []
        first = self.peek()
        # Lean's `matchAlts` is `many1Indent`: an alternative begins at or right of the first's
        # column, so a nested match's alternatives end at the first `|` left of its own.
        while self.at("|") and (self.column is None
                                or self.source_column(self.peek()) >= self.source_column(first)):
            groups: list[tuple[Term, ...]] = []
            while self.at("|"):
                self.i += 1
                patterns = [self.term(0, frozenset({",", "|", "=>"}))]
                while self.at(","):
                    self.i += 1
                    patterns.append(self.term(0, frozenset({",", "|", "=>"})))
                if len(patterns) != discriminants:
                    raise ParseError("a match pattern for each discriminant")
                groups.append(tuple(patterns))
            self.expect("=>")
            body = self.term(0, stops | {"|"})
            alternatives.append(MatchAlternative(tuple(groups), body))
        if not alternatives:
            raise ParseError("a match needs an alternative")
        return tuple(alternatives)

    def atom(self, stops: frozenset[str]) -> Term:
        start = self.i
        term = self._atom(stops)
        self.record(term, start)
        return term

    def _atom(self, stops: frozenset[str]) -> Term:
        token = self.next()
        if token.kind == "ident":
            if token.text in KEYWORDS:
                raise ParseError(f"keyword {token.text!r}")
            following = self.peek()
            if following.kind == "sym" and following.text == "(" \
                    and following.start == token.end:
                # Lean applies a function only to an argument after a space, so `ℳ(T, v, w)`
                # is a notation of the file's, its arguments between the brackets.
                self.i += 1
                return App(Name(token.text), self.items(")"))
            return Hole("_") if token.text == "_" else Name(token.text)
        if token.kind == "num":
            return Num(token.text)
        if token.kind == "str":
            return Str(token.text)
        if token.kind == "char":
            return Char(token.text)
        if token.kind == "meta":
            return Meta(token.text)
        if token.kind == "name":
            return QuotedName(token.text)
        if token.kind != "sym":
            raise ParseError(f"unexpected {token.text!r}")
        text = token.text
        if text in ("∅", "⊤", "⊥", "∞", "…", "⋯"):
            return Name(text)
        if text == "·":
            return Hole("·")
        if text == "@":
            return self.atom(stops)
        if text == "↑":
            return Coe(self.argument(stops))
        if text == "⇑":
            return Coe(self.argument(stops), "⇑")
        if text == "↥":
            return Coe(self.argument(stops), "↥")
        if text == "√":
            return App(Name("Real.sqrt"), (self.argument(stops),))
        if text == "⋃₀":
            # Mathlib's prefix:110 includes applications, but excludes infix operators.
            return App(Name("Set.sUnion"), (self.term(110, stops),))
        if text == "(":
            return self.parenthesized()
        if text == "⟨":
            return Anon(self.items("⟩"))
        if text == "‹":
            inner = self.term(0, frozenset({"›"}))
            self.expect("›")
            return Delim(text, (inner,))
        if text == "{":
            return self.braces()
        if text in ("‖", "|"):
            inner = self.term(0, frozenset({text}))
            self.expect(text)
            return Delim(text, (inner,))
        if text in ("⌊", "⌈"):
            close = "⌋" if text == "⌊" else "⌉"
            inner = self.term(0, frozenset({close, close + "₊"}))
            closing = self.next().text
            if closing not in (close, close + "₊"):
                raise ParseError(f"expected {close!r}")
            return Delim(text + ("₊" if closing.endswith("₊") else ""), (inner,))
        if text == "⟪":
            start = self.i
            saved_spans = len(self.spans)
            try:
                return Delim("⟪", self.items("⟫"))
            except ParseError:
                self.i = start
                del self.spans[saved_spans:]
            return self.quotation(token)
        if text in ("![", "["):
            return Delim(text, self.items("]"))
        raise ParseError(f"unexpected {text!r}")

    def do_block(self, stops: frozenset[str]) -> Do:
        """A `do` block: everything after `do` to where the term ends, a bracket closing around it
        or a stop outside its brackets, read as the program it is."""
        start = self.next()
        depth = 0
        end = start.end
        while True:
            token = self.peek()
            if token.kind == "eof" or (not depth and token.kind in ("sym", "ident")
                                       and token.text in stops):
                break
            if token.kind == "sym" and token.text in ("(", "[", "{", "⟨", "⟪", "⦃", "!["):
                depth += 1
            elif token.kind == "sym" and token.text in (")", "]", "}", "⟩", "⟫", "⦄"):
                if not depth:
                    break
                depth -= 1
            end = self.next().end
        if not self.text or end == start.end:
            raise ParseError("a do block needs its text")
        return Do(self.text[start.end:end].strip())

    def quotation(self, opening: Token) -> Quotation:
        """A quoted ArtaReader sentence, `⟪Because p, q := j⟫`: what is written up to its `⟫`, which
        no term between `⟪` and `⟫` reads, as an inner product's pair does."""
        depth = 0
        while True:
            token = self.next()
            if token.kind == "eof" or not self.text:
                raise ParseError("an unclosed ⟪")
            if token.kind == "sym" and token.text == "⟪":
                depth += 1
            elif token.kind == "sym" and token.text == "⟫":
                if not depth:
                    return Quotation(self.text[opening.end:token.start].strip())
                depth -= 1

    def items(self, close: str) -> tuple[Term, ...]:
        found: list[Term] = []
        if self.at(close):
            self.i += 1
            return ()
        while True:
            found.append(self.term(0, frozenset({",", close})))
            if self.at(","):
                self.i += 1
                continue
            self.expect(close)
            return tuple(found)

    def parenthesized(self) -> Term:
        if self.at(")"):
            self.i += 1
            return Name("()")
        if self.peek().kind == "ident" and self.peek(1).text == ":=":
            name = self.next().text
            self.i += 1
            value = self.term(0, frozenset({")"}))
            self.expect(")")
            return NamedArg(name, value)
        inner = self.term(0, frozenset({")", ",", ":"}))
        if self.at(":"):
            self.i += 1
            type_ = self.term(0, frozenset({")"}))
            self.expect(")")
            return Ascribe(inner, type_)
        if self.at(","):
            items = [inner]
            while self.at(","):
                self.i += 1
                items.append(self.term(0, frozenset({")", ","})))
            self.expect(")")
            return Tuple(tuple(items))
        self.expect(")")
        return inner

    def braces(self) -> Term:
        if self.at("}"):
            self.i += 1
            return SetLit(())
        # `{ x := a, y := b }`, a structure instance; `{ s with x := a }`, an update.
        if self.peek().kind == "ident" and self.peek(1).text == ":=":
            return self.struct_fields(None)
        start = self.i
        saved_spans = len(self.spans)
        if self.peek().kind == "ident" and self.peek().text not in KEYWORDS:
            try:
                base = self.term(0, frozenset({"with", ",", "}", "|"}))
            except ParseError:
                base = None
            if base is not None and self.at("with"):
                self.i += 1
                return self.struct_fields(base)
            self.i = start
            del self.spans[saved_spans:]
        # `{x | p}`, `{x ∈ s | p}`, `{x : T | p}`, `{x // p}`: a binder, then `|` or `//`.
        start = self.i
        saved_spans = len(self.spans)
        if self.peek().kind == "ident" and self.peek(1).text in ("|", "//", ":"):
            name = self.next().text
            if self.at(":"):
                self.i += 1
                type_ = self.term(0, frozenset({"|", "//"}))
                binder = Binder((name,), ":", type_)
            else:
                binder = Binder((name,), None, None)
            if self.at("|") or self.at("//"):
                subtype = self.next().text == "//"
                pred = self.term(0, frozenset({"}"}))
                self.expect("}")
                return SetBuilder(binder, pred, subtype)
            self.i = start
            del self.spans[saved_spans:]
        first = self.term(0, frozenset({",", "}", "|"}))
        if self.at("|"):
            self.i += 1
            if isinstance(first, Infix) and first.op in _BINDER_RELATIONS \
                    and isinstance(first.lhs, Name):
                binder = Binder((first.lhs.name,), first.op, first.rhs)
            elif isinstance(first, (Name, Meta)):
                binder = Binder((_bound_name(first),), None, None)
            else:
                raise ParseError("set-builder notation with a compound binder")
            pred = self.term(0, frozenset({"}"}))
            self.expect("}")
            return SetBuilder(binder, pred)
        items = [first]
        while self.at(","):
            self.i += 1
            items.append(self.term(0, frozenset({",", "}"})))
        self.expect("}")
        return SetLit(tuple(items))

    def struct_fields(self, base: Term | None) -> StructInst:
        """A structure instance's fields, `x := a, y := b }`, each a name and its value, the
        fields separated by commas or begun on lines of their own."""
        fields: list[tuple[str, Term]] = []
        while not self.at("}"):
            name = self.next()
            if name.kind != "ident" or not self.at(":="):
                raise ParseError("a structure instance's field is a name and its value")
            self.i += 1
            fields.append((name.text, self.term(0, frozenset({",", "}"}))))
            if self.at(","):
                self.i += 1
            elif not self.at("}") and not (self.peek().kind == "ident" and self.peek(1).text == ":="):
                raise ParseError(f"expected ',' or '}}', found {self.peek().text!r}")
        self.expect("}")
        return StructInst(base, tuple(fields))

    # -- binders

    def binding(self, stops: frozenset[str]) -> Term:
        kind = self.next().text
        if kind == "λ":
            kind = "fun"
        separator = "=>" if kind == "fun" else ","
        binders = self.binders(kind, separator)
        if kind == "fun":
            if not (self.at("=>") or self.at("↦")):
                raise ParseError("expected '=>'")
            self.i += 1
        else:
            self.expect(",")
        if kind in BIG_OPERATORS:
            body = self.term(BIG_OPERATORS[kind], stops | {"∂"})
            extra: Term | None = None
            if kind == "∫" and self.at("∂"):
                self.i += 1
                extra = self.argument(stops)
            return Quant(kind, binders, body, extra)
        return Quant(kind, binders, self.term(0, stops))

    def binders(self, kind: str, separator: str) -> tuple[Binder | PatternBinder, ...]:
        stops = frozenset({separator, "↦", "=>", ","})
        groups: list[Binder | PatternBinder] = []
        while not (self.at(separator) or self.at("↦") or self.peek().kind == "eof"):
            if self.at("(") or self.at("{") or self.at("⦃") or self.at("["):
                start = self.i
                close = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}[self.next().text]
                if close == "]":  # an instance binder: an assumption, not a bound name
                    self.term(0, frozenset({"]"}))
                    self.expect("]")
                    continue
                names = self.names()
                if kind == "fun" and close == ")" and (self.at(",") or self.at("(")):
                    # A comma or nested pattern cannot belong to a group of bound names.
                    # Reuse the tuple term reader, retaining its parentheses at every depth.
                    self.i = start
                    pattern = self.atom(stops)
                    if not isinstance(pattern, Tuple):
                        raise ParseError("expected a tuple pattern")
                    groups.append(PatternBinder(pattern))
                    continue
                bound: Term | None = None
                if self.at(":"):
                    self.i += 1
                    bound = self.term(0, frozenset({close}))
                self.expect(close)
                groups.append(Binder(names, ":" if bound is not None else None, bound))
                continue
            names = self.names()
            if not names:
                raise ParseError(f"expected a bound name, found {self.peek().text!r}")
            if self.at(":"):
                self.i += 1
                groups.append(Binder(names, ":", self.term(0, stops | {"in", "∂"})))
            elif self.peek().kind == "sym" and self.peek().text in _BINDER_RELATIONS:
                rel = self.next().text
                bound = self.term(51, stops | {"with"})
                modulus = self.congruence_modulus() if rel in {"≡", "≢"} else None
                groups.append(Binder(names, rel, bound, modulus))
            elif self.at("in"):  # `∑ x in s`, `∫ x in a..b`
                self.i += 1
                groups.append(Binder(names, "in", self.interval(stops)))
            else:
                groups.append(Binder(names, None, None))
            if self.at("in") and kind in ("∀ᶠ", "∃ᶠ"):  # `∀ᶠ x in F`: the filter
                self.i += 1
                groups.append(Binder((), "in", self.term(0, stops)))
            if self.at("∂"):  # `∀ᵐ x ∂μ`: the measure
                self.i += 1
                groups.append(Binder((), "∂", self.argument(stops)))
            if kind in BIG_OPERATORS and self.at("with"):
                raise ParseError("a big operator's `with` filter")
        return tuple(groups)

    def congruence_modulus(self) -> tuple[str, Term] | None:
        """The written modulus after a congruence, in a formula or a binder."""
        if not (self.at("[") and self.peek(1).kind == "ident"
                and self.peek(1).text.endswith("MOD")):
            return None
        self.i += 1
        kind = self.next().text
        modulus = self.term(0, frozenset({"]"}))
        self.expect("]")
        return kind, modulus

    def interval(self, stops: frozenset[str]) -> Term:
        low = self.term(0, stops | {".."})
        if self.at(".."):
            self.i += 1
            return Infix("..", low, self.term(0, stops))
        return low

    def names(self) -> tuple[str, ...]:
        found: list[str] = []
        while self.peek().kind in ("ident", "meta") and self.peek().text not in KEYWORDS:
            token = self.next()
            found.append("#" + token.text if token.kind == "meta" else token.text)
        return tuple(found)


def _bound_name(term: Term) -> str:
    if isinstance(term, Name):
        return term.name
    if isinstance(term, Meta):
        return "#" + term.name
    raise ParseError("expected a name")


def parse_term(text: str, patterns: bool = False, *, column: int | None = None) -> Term:
    """The term `text` writes, all of it; a `ParseError` if it is not one this reader knows.
    Given `column`, `text` is written source whose first character is at that column, and the
    reader ends a match's alternatives by layout, as Lean does; otherwise it refuses a match
    nested in another's alternative, which only layout disambiguates."""
    parser = _Parser(tokenize(text, patterns), text, column)
    term = parser.term(0, frozenset())
    if parser.peek().kind != "eof":
        raise ParseError(f"unexpected {parser.peek().text!r} after the term")
    return term


def parse_term_spans(text: str, *, column: int | None = None) -> tuple[Term, tuple[TermSpan, ...]]:
    """Read one complete term and retain ranges for explicit notation substitutions.

    Redundant parentheses return their inner term unchanged. Both its inner and outer
    ranges are retained, so callers can preserve grouping around a replacement and within
    an interpolated argument.
    """
    parser = _Parser(tokenize(text), text, column, record_spans=True)
    term = parser.term(0, frozenset())
    if parser.peek().kind != "eof":
        raise ParseError(f"unexpected {parser.peek().text!r} after the term")
    return term, tuple(parser.spans)


def parse_quantifier_header(text: str) -> tuple[str, tuple[Binder, ...]]:
    """A physical row that ends just after a quantifier's binders, as `∀ x : V,`."""
    parser = _Parser(tokenize(text))
    kind = parser.next().text
    if kind not in QUANTIFIERS:
        raise ParseError("expected a quantifier")
    binders = parser.binders(kind, ",")
    parser.expect(",")
    if parser.peek().kind != "eof":
        raise ParseError("a quantifier header with a body")
    ordinary = tuple(b for b in binders if isinstance(b, Binder))
    assert len(ordinary) == len(binders), "quantifiers bind names, not tuple patterns"
    return kind, ordinary


def parse_declaration_binders(text: str) -> tuple[DeclarationBinder, ...]:
    """Read all written binders, including anonymous and named instance assumptions.

    Unlike quantifier binders, none may be omitted or turned into membership prose.
    Unsupported defaults, patterns, or incomplete groups refuse the entire span.
    """
    parser = _Parser(tokenize(text))
    return _declaration_binders(parser)


def _declaration_binders(parser: _Parser) -> tuple[DeclarationBinder, ...]:
    groups: list[DeclarationBinder] = []
    closing = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}
    while parser.peek().kind != "eof":
        first = parser.next()
        opening = first.text
        if opening not in closing:
            raise ParseError("expected a declaration binder")
        close = closing[opening]
        start = parser.i
        names = parser.names()
        bound: Term | None = None
        if parser.at(":") and names:
            parser.i += 1
            bound = parser.term(0, frozenset({close}))
        elif opening == "[":
            parser.i = start
            names = ()
            bound = parser.term(0, frozenset({close}))
        elif not names:
            raise ParseError("expected a bound name")
        end = parser.peek().end
        parser.expect(close)
        groups.append(DeclarationBinder(opening, names, bound, first.start, end))
    return tuple(groups)


def exponent_end(tokens: list[Token], start: int) -> int:
    """Read a power's right operand with its enclosing delimiter context when available."""
    # A closing norm bar also starts a term when read without its enclosing norm. Read
    # the surrounding expression first so `‖x ^ n‖ + y` does not absorb the closing bar,
    # while `x ^ f ‖y‖` still includes the norm supplied as f's argument. A physical row
    # may start with a relation, so try the complete expressions after that prefix too.
    for beginning in range(start):
        enclosing = _Parser(tokens)
        enclosing.i = beginning
        try:
            enclosing.term(0, frozenset())
        except ParseError:
            continue
        if enclosing.peek().kind == "eof" and (end := enclosing.power_ends.get(start - 1)) is not None:
            return end
    parser = _Parser(tokens)
    parser.i = start
    parser.term(_rule_of("^").rhs, frozenset())
    return parser.i


def exponent_base_start(tokens: list[Token], caret: int) -> int:
    """Locate a power's complete left operand without absorbing a lower precedence operator."""
    for start in range(caret):
        parser = _Parser(tokens)
        parser.i = start
        try:
            parser.term(_rule_of("^").prec + 1, frozenset())
        except ParseError:
            continue
        if parser.i == caret:
            return start
    raise ParseError("no complete base for a written power")


def image_bounds(tokens: list[Token], image: int) -> tuple[int, int]:
    """The function's start and the set's exclusive end for a written image, `f x '' s ∪ t`."""
    for start in range(image):
        function = _Parser(tokens)
        function.i = start
        try:
            function.term(_rule_of("''").prec + 1, frozenset())
        except ParseError:
            continue
        if function.i == image:
            operand = _Parser(tokens)
            operand.i = image + 1
            operand.term(_rule_of("''").rhs, frozenset())
            return start, operand.i
    raise ParseError("no complete operands for a written image")


def is_application(source: str) -> bool:
    """Whether `source` applies a function to arguments separated from it by space, `f x` or
    `f (x + 1)`: read beside a script, its last argument would look like the script's base.
    `f(x)` reads as one unit, as a text writes it."""
    try:
        term = parse_term(source)
    except ParseError:
        return False
    if not isinstance(term, App):
        return False
    depth = 0
    open_bars: set[str] = set()
    tokens = tokenize(source)[:-1]
    for i, token in enumerate(tokens):
        if i and not depth and not open_bars and token.start > tokens[i - 1].end:
            return True
        if token.text in ("‖", "|"):
            open_bars ^= {token.text}
        elif token.text in ("(", "[", "{", "⟨", "⟪", "![", "⦃"):
            depth += 1
        elif token.text in (")", "]", "}", "⟩", "⟫", "⦄"):
            depth -= 1
    return False


def division_bounds(tokens: list[Token], slash: int) -> tuple[int, int]:
    """The numerator's start and denominator's exclusive end for a written division.

    Complete enclosing parses distinguish a closing norm bar from a denominator's norm
    argument. Parser-recorded starts also preserve left association: in `a / b / c`,
    the second numerator is `a / b`. A row fragment can instead begin after a relation,
    inside a binder's body, or end before a closing delimiter, provided both operands are
    complete.
    """
    if tokens[slash].kind != "sym" or tokens[slash].text != "/":
        raise ParseError("expected a written division")
    for beginning in range(slash):
        parser = _Parser(tokens)
        parser.i = beginning
        try:
            parser.term(0, frozenset())
        except ParseError:
            continue
        if parser.peek().kind == "eof" and (bounds := parser.divisions.get(slash)) is not None:
            return bounds
    # A physical row may have no complete enclosing term. Read through the slash with a
    # placeholder denominator: the parser then says where this division's numerator starts, so
    # a construct whose body runs over the slash keeps it (`fun d ↦ 1 / x` divides `1`, not
    # `fun d ↦ 1`). Keep lower-precedence context too, so a binary minus before the numerator
    # is not read as prefix negation. Then read the denominator at division's right-operand precedence.
    end = tokens[slash].end
    placeholder = [*tokens[:slash + 1], Token("ident", "x", end, end), Token("eof", "", end, end)]
    for beginning in range(slash):
        numerator = _Parser(placeholder)
        numerator.i = beginning
        try:
            numerator.term(0, frozenset())
        except ParseError:
            continue
        bounds = numerator.divisions.get(slash)
        if numerator.peek().kind == "eof" and bounds is not None:
            denominator = _Parser(tokens)
            denominator.i = slash + 1
            denominator.term(_rule_of("/").rhs, frozenset())
            return bounds[0], denominator.i
    raise ParseError("no complete operands for a written division")


def postfix_base_start(tokens: list[Token], postfix: int) -> int:
    """Locate the actual operand of a written postfix, including application arguments."""
    # Parse through this postfix only. A physical row may start inside an enclosing
    # delimiter or after a relation, but the operand must belong to a complete parse.
    # Recording the actual parser branch distinguishes `f x∗` from `(f x)∗`, and
    # preserves the tighter operand of a postfix inside a coercion or square root.
    end = tokens[postfix].end
    prefix = [*tokens[:postfix + 1], Token("eof", "", end, end)]
    for beginning in range(postfix):
        parser = _Parser(prefix)
        parser.i = beginning
        try:
            parser.term(0, frozenset())
        except ParseError:
            continue
        if parser.peek().kind == "eof" and (base := parser.postfix_bases.get(postfix)) is not None:
            return base
    raise ParseError("no complete operand for a written postfix")
