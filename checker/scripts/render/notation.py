"""Optional traditional notation, selected explicitly with ``--table``.

Without a table (`DEFAULT_TABLE`) a formula is typeset as written. An explicit table maps
formulas with holes to LaTeX templates, with a namespace's entries ahead of the global ones;
`table_check.table_replacements` matches them against the checker's formula trees.

A table's keys are formulas with holes, written as the text writes them: names and literals,
holes (`#1` … `#9`, `#a` … `#z`), fields (`#1.card`, `#1.1`, `(r • v).norm`), postfix scripts
(`σ⁻¹`), prefix operators (`-`, `¬`), words with arguments (`gardenWallTower(#1, #2)`,
`𝓠[#1]`), applications with any atom at the head, every infix sign the checker's trees carry
(refusing unbracketed combinations involving an unlisted sign), brackets (`(…)`, `{…}`, `[…]`,
`‖…‖`), tuples, lists of a fixed length (`![#1, #2]`), ascriptions, functions of one variable
(`fun #x => …` / `fun #x ↦ …`, `fun #x : #1 ↦ …` with its type, `fun _ ↦ …` without a name), big
operators (`∑`, `∏`, `∫`, …), and mixfix notations. This module reads that language and nothing
else; it never reads a formula.
"""

from __future__ import annotations

import re
import sys
import unicodedata
from collections.abc import Iterator, Mapping
from dataclasses import dataclass, field
from itertools import chain
from pathlib import Path
from types import ModuleType
from typing import Final

from render.comment_tex import row_fault
from render.document import Document, ResultElement, SetupElement
from render.levels import (AND, APPLICATION, ATOM, BIG, BINDER, IFF, IMPLIES, LOW, NOT, OR, POWER, PRECEDENCE_NAMES, PRODUCT,
                           RELATION, SMUL, SUM, UNARY, Template, loosest_sign, read_line, read_template, unknown_signs)

TRADITIONAL_TABLE: Final = Path(__file__).with_name("notation.toml")
DEFAULT_TABLE: Final[None] = None

# Listed infix operators with fixed Lean/Arta precedence. Any other infix sign the checker's
# trees carry is also accepted when it stands alone at its unbracketed level.
PATTERN_INFIX: Final[Mapping[str, int]] = {
    "↔": IFF,
    "→": IMPLIES,
    "∨": OR,
    "∧": AND, "×": AND,
    "=": RELATION, "≠": RELATION, "<": RELATION, ">": RELATION, "≤": RELATION, "≥": RELATION,
    "∈": RELATION, "∉": RELATION, "⊆": RELATION, "⊂": RELATION, "⊇": RELATION, "⊃": RELATION,
    "⊈": RELATION, "⊄": RELATION, "⊉": RELATION, "⊅": RELATION,
    "≰": RELATION, "≱": RELATION, "≮": RELATION, "≯": RELATION,
    "≡": RELATION, "≢": RELATION, "∣": RELATION, "∤": RELATION,
    "+": SUM, "-": SUM, "∪": SUM,
    "*": PRODUCT, "⋅": PRODUCT, "/": PRODUCT, "∩": PRODUCT, "\\": PRODUCT,
    "•": SMUL,
    "^": 80,
    "∘": APPLICATION - 1,
}
_RIGHT_ASSOC: Final = frozenset({"→", "∨", "∧", "×", "•", "^", "∘"})
BRACKETS: Final[Mapping[str, str]] = {"(": ")", "{": "}", "[": "]", "![": "]", "‖": "‖"}
_PREFIX_OPS: Final[Mapping[str, int]] = {"¬": NOT, "!": NOT, "-": UNARY, "↑": UNARY, "⇑": UNARY, "↥": UNARY}
_POSTFIX_SCRIPTS: Final = frozenset({"⁻¹", "ˣ", "ᶜ", "ᵀ", "ᴴ", "ᗮ", "∗", "†", "⁰"})
_BIG_OPS: Final = frozenset({"∑", "∑'", "∏", "∏'", "⨁", "∐", "⋃", "⋂", "⨆", "⨅", "∫", "lim"})
_OPERAND_SYMBOLS: Final = frozenset({"∅", "⊤", "⊥", "∞", "…", "⋯", "·"})
_MAPS_TO: Final = frozenset({"=>", "↦"})
_RANGE_STOP: Final = frozenset({",", "with", "of", "in", ":"})


class NotationError(ValueError):
    """A key or row in a notation table that falls outside the key language or table schema."""


# ---------------------------------------------------------------------------------------------
# The key language.


@dataclass(frozen=True)
class PHole:
    """`#1` … `#9`, `#a` … `#z`, any term; `name_only` restricts a binder hole such as `#x`."""
    key: str
    name_only: bool = False


@dataclass(frozen=True)
class PName:
    """A name, numeral or symbol, matched by what is written: `Finset.card`, `ℂ`, `0`."""
    name: str


@dataclass(frozen=True)
class PField:
    """A projection on an atom: `#1.card`, `#1.1`, `w.1`, `(r • v).norm`."""
    base: Pattern
    field: str


@dataclass(frozen=True)
class PPostfix:
    """A postfix script on an atom: `σ⁻¹`, `(σ k)⁻¹`, `replanting(#1, #2)⁻¹`."""
    base: Pattern
    op: str


@dataclass(frozen=True)
class PPrefix:
    """A prefix operator applied to a term: `-(#1 / #2)`, `-#2`, `¬ #1 ≤ #2`."""
    op: str
    operand: Pattern


@dataclass(frozen=True)
class PWord:
    """A word with its arguments, as the text writes it: `gardenWallTower(#1, #2)`, `𝓠[#1]`."""
    name: str
    open: str
    args: tuple[Pattern, ...]
    close: str


@dataclass(frozen=True)
class PApp:
    """An application with any atom at its head: `Finset.card #1`, `(#1 ⋅ #2) #3 #4`, `hop(#1, #2) #3`."""
    head: Pattern
    args: tuple[Pattern, ...]


@dataclass(frozen=True)
class PInfix:
    op: str
    left: Pattern
    right: Pattern


@dataclass(frozen=True)
class PBracket:
    open: str
    inner: Pattern
    close: str


@dataclass(frozen=True)
class PTuple:
    """Terms between commas: a tuple `(#1, #2)`, `(Sum.inr #1, #2)`, or a list `![#1, #2]`, which has that length."""
    open: str
    items: tuple[Pattern, ...]
    close: str


@dataclass(frozen=True)
class PAscribe:
    """A parenthesized type ascription: `(#1 : ℝ≥0)`."""
    term: Pattern
    type: Pattern


@dataclass(frozen=True)
class PFun:
    """A function of one variable: `fun #x ↦ #1`, or `fun _ ↦ #1`, whose binder is None. In `fun #x : #1 ↦ #2` the key
    writes the variable's type; `type` is None in a key that writes none."""
    binder: PHole | None
    type: Pattern | None
    body: Pattern


@dataclass(frozen=True)
class PBigOp:
    """A big operator with its range, body, and optional trailing measure (`∂#2`)."""
    op: str
    range: tuple[Pattern, ...]
    body: Pattern
    tail: tuple[Pattern, ...] = ()


@dataclass(frozen=True)
class PGroup:
    """A mixfix or indexed-operator sequence matched against a checker `group` node."""
    parts: tuple[Pattern, ...]


Pattern = (PHole | PName | PField | PPostfix | PPrefix | PWord | PApp | PInfix
           | PBracket | PTuple | PAscribe | PFun | PBigOp | PGroup)


# ---------------------------------------------------------------------------------------------
# Lexing and parsing a key.


@dataclass(frozen=True)
class _Tok:
    text: str
    spaced: bool


_MULTI_TOKENS: Final = (
    "ℝ≥0∞", "ℝ≥0",
    "→+*", "≃+*", ">>=", "<$>", "<|>",
    "=>", "..", "::", ":=", "++", "==", "!=", "&&", "||", "''", "|_",
    "∑'", "∏'", "⁻¹", "→+", "→*", "≃*", "≃+", "≃ₐ", "≃ᵢ", "∘ₗ", "*ᵥ", "⬝ᵥ", "×ˢ", "∃!", "![",
)
_SINGLE_TOKENS: Final = frozenset("()[]{}‖,↦∂/-:¬↑⇑↥!ˣᶜᵀᴴᗮ∗†⁰")
_SUBSCRIPT_MODS: Final = frozenset("₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜᵢᵣᵤᵥⱼˢ")


def _is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_"


def _is_ident_cont(ch: str) -> bool:
    return ch.isalnum() or ch in "_'′" or ch in _SUBSCRIPT_MODS or unicodedata.category(ch) == "Mn"


def _is_infix_sign(token: str) -> bool:
    if token in PATTERN_INFIX:
        return True
    if not token or token[0] == "#" or token[0].isalpha() or token[0].isdigit() or token[0] == "_":
        return False
    if token in _SINGLE_TOKENS or token in BRACKETS or token in _BIG_OPS or token in _POSTFIX_SCRIPTS \
            or token in _OPERAND_SYMBOLS or token in _MAPS_TO or token in (";", "|", "."):
        return False
    return True


def _tokenize(key: str) -> list[_Tok]:
    tokens: list[_Tok] = []
    i, n = 0, len(key)
    while i < n:
        start = i
        while i < n and key[i].isspace():
            i += 1
        if i >= n:
            break
        spaced = i > start and bool(tokens)

        # Glued word heads with caret before `(` (`e^(...)`, `ℙ^1(...)`).
        if key.startswith("e^(", i):
            tokens.append(_Tok("e^", spaced))
            i += 2
            continue
        if key.startswith("ℙ^1(", i):
            tokens.append(_Tok("ℙ^1", spaced))
            i += 3
            continue

        # Multi-character fixed tokens (longest first).
        matched_multi: str | None = None
        for tok in _MULTI_TOKENS:
            if key.startswith(tok, i):
                # Do not match `ℝ≥0` if followed immediately by identifier chars.
                if tok in ("ℝ≥0", "ℝ≥0∞") and i + len(tok) < n and _is_ident_cont(key[i + len(tok)]):
                    continue
                # In Lean `!![` opens a matrix, and `f![a]` is the name `f!` before `[a]`: neither holds a list.
                if tok == "![" and tokens and not spaced and re.match(r"!$|[\w#]", tokens[-1].text):
                    continue
                matched_multi = tok
                break
        if matched_multi is not None:
            tokens.append(_Tok(matched_multi, spaced))
            i += len(matched_multi)
            continue

        ch = key[i]

        # Holes `#1` … `#9`, `#a` … `#z`.
        if ch == "#":
            m = re.match(r"#[1-9a-z](?![A-Za-z0-9_'#])", key[i:])
            if m is None:
                bad_end = i + 1
                while bad_end < n and not key[bad_end].isspace() and key[bad_end] not in "()[]{}‖,":
                    bad_end += 1
                raise NotationError(f"notation key {key!r}: misplaced hole in {key[i:bad_end]!r}")
            tokens.append(_Tok(m.group(0), spaced))
            i += len(m.group(0))
            continue

        # Standalone single-character punctuation/delimiters/prefix/postfix.
        if ch in _SINGLE_TOKENS:
            tokens.append(_Tok(ch, spaced))
            i += 1
            continue

        # Field projection dot `.` (after hole, closing bracket, postfix, etc.).
        if ch == ".":
            tokens.append(_Tok(".", spaced))
            i += 1
            continue

        # Identifier / word (with optional dotted path, stopping before numeric `.1` projection or `#`).
        if _is_ident_start(ch):
            j = i + 1
            while j < n:
                if key[j] == "#":
                    bad_end = j + 1
                    while bad_end < n and not key[bad_end].isspace() and key[bad_end] not in "()[]{}‖,":
                        bad_end += 1
                    raise NotationError(f"notation key {key!r}: misplaced hole in {key[i:bad_end]!r}")
                if key[j] == ".":
                    if j + 1 < n and key[j + 1] == ".":
                        break
                    if j + 1 < n and _is_ident_start(key[j + 1]):
                        j += 1
                        continue
                    break
                if _is_ident_cont(key[j]):
                    j += 1
                    continue
                break
            tokens.append(_Tok(key[i:j], spaced))
            i = j
            continue

        # Numeral (including mathematical digits such as `𝟙`).
        if ch.isdigit():
            j = i + 1
            while j < n and key[j].isdigit():
                j += 1
            if j < n and key[j] == "#":
                bad_end = j + 1
                while bad_end < n and not key[bad_end].isspace() and key[bad_end] not in "()[]{}‖,":
                    bad_end += 1
                raise NotationError(f"notation key {key!r}: misplaced hole in {key[i:bad_end]!r}")
            tokens.append(_Tok(key[i:j], spaced))
            i = j
            continue

        # Mathematical / operator symbol (optionally carrying subscript/combining marks or `_(` suffix).
        j = i + 1
        while j < n and (key[j] in _SUBSCRIPT_MODS or unicodedata.category(key[j]) in ("Mn", "Lm")):
            j += 1
        if j < n and key[j] == "_" and j + 1 < n and key[j + 1] == "(":
            j += 1
        tokens.append(_Tok(key[i:j], spaced))
        i = j
    return tokens


def _is_word_head(text: str) -> bool:
    """Whether `text` can open a word-call `word(…)` or `word[…]`."""
    if not text or text[0] == "#" or text in _SINGLE_TOKENS or text in _BIG_OPS:
        return False
    return text[0].isalpha() or text[0].isdigit() or text[0] == "_" or text in ("e^", "ℙ^1")


def parse_pattern(key: str) -> Pattern:
    """The pattern a table key writes; `ValueError` names a key outside the language."""
    tokens = _tokenize(key)
    if not tokens:
        raise NotationError(f"notation key {key!r}: empty key")
    position = 0
    closing_norm = False

    def peek(offset: int = 0) -> _Tok | None:
        idx = position + offset
        return tokens[idx] if idx < len(tokens) else None

    def peek_text(offset: int = 0) -> str | None:
        tok = peek(offset)
        return tok.text if tok is not None else None

    def take(expected: str | None = None) -> _Tok:
        nonlocal position
        tok = peek()
        if tok is None or (expected is not None and tok.text != expected):
            got = tok.text if tok is not None else None
            raise NotationError(f"notation key {key!r}: expected {expected or 'a term'} at {got!r}")
        position += 1
        return tok

    def is_indexed_op_at(offset: int = 0) -> bool:
        tok = peek(offset)
        nxt = peek(offset + 1)
        if tok is None or nxt is None or nxt.spaced:
            return False
        if nxt.text == "[" and _is_infix_sign(tok.text):
            return True
        if nxt.text == "(" and tok.text.endswith("_") and _is_infix_sign(tok.text[:-1]):
            return True
        return False

    def starts_atom(tok: _Tok | None, *, stop_words: frozenset[str] = frozenset()) -> bool:
        if tok is None:
            return False
        text = tok.text
        if text in (")", "]", "}", ",", ":", "=>", "↦", "∂") or (text == "‖" and closing_norm):
            return False
        if text in stop_words:
            # With a parenthesis right after it `upTo` is a word with arguments; without one it begins a clause.
            nxt = peek(1)
            if not (text == "upTo" and nxt is not None and nxt.text == "(" and not nxt.spaced):
                return False
        if text == "(" and peek_text(1) == "mod" and "mod" in stop_words:
            return False
        if _is_infix_sign(text) or is_indexed_op_at():
            return False
        if text in _PREFIX_OPS or text in _POSTFIX_SCRIPTS or text in _BIG_OPS or text == ".":
            return False
        return True

    def parse_word_args(open_: str, close: str) -> tuple[Pattern, ...]:
        args: list[Pattern] = [parse_full()]
        while peek_text() == ",":
            take(",")
            args.append(parse_full())
        take(close)
        return tuple(args)

    def atom() -> Pattern:
        nonlocal closing_norm
        tok = take()
        text = tok.text
        if text in BRACKETS:
            close = BRACKETS[text]
            saved, closing_norm = closing_norm, text == "‖"
            try:
                inner = parse_full()
                if text == "(" and peek_text() == ":":
                    take(":")
                    ty = parse_full()
                    take(")")
                    node: Pattern = PAscribe(inner, ty)
                elif text == "![" or text == "(" and peek_text() == ",":
                    items = [inner]
                    while peek_text() == ",":
                        take(",")
                        items.append(parse_full())
                    take(close)
                    node = PTuple(text, tuple(items), close)
                else:
                    node = PBracket(text, inner, take(close).text)
            finally:
                closing_norm = saved
        elif text in ("fun", "λ"):
            variable, after = peek_text() or "", peek_text(1)
            named = variable.startswith("#") and not variable[1:].isdigit()
            if not (named or variable == "_") or after not in (":", *_MAPS_TO):
                raise NotationError(f"notation key {key!r}: `fun` binds one variable, #x or _, without parentheses: "
                                    "write `fun #x ↦ #1`, or `fun #x : #1 ↦ #2` with its type")
            take(variable)
            written_type: Pattern | None = None
            if after == ":":
                take(":")
                written_type = parse_full()
            arrow = peek_text()
            if arrow not in _MAPS_TO:
                raise NotationError(f"notation key {key!r}: expected '=>' or '↦' at {arrow!r}")
            take()
            node = PFun(PHole(variable[1:], name_only=True) if named else None, written_type, parse_full())
        elif text in _BIG_OPS:
            node = parse_big_op(text)
        elif text.startswith("#"):
            node = PHole(text[1:])
        elif _is_infix_sign(text) or text in (")", "]", "}", ",", ":", "=>", "↦", ".", "∂"):
            raise NotationError(f"notation key {key!r}: unexpected {text!r}")
        else:
            nxt = peek()
            if nxt is not None and not nxt.spaced and nxt.text in ("(", "[") and _is_word_head(text):
                open_ = take().text
                close = BRACKETS[open_]
                node = PWord(text, open_, parse_word_args(open_, close), close)
            else:
                node = PName(text)

        # Tight postfix modifiers on any atom: `.field`, `.1`, `⁻¹`, unspaced `(#2)` call…
        while (post := peek()) is not None and not post.spaced:
            if post.text == ".":
                take(".")
                fld = take()
                if not (fld.text.isdigit() or _is_ident_start(fld.text[0])):
                    raise NotationError(f"notation key {key!r}: expected field name after '.' at {fld.text!r}")
                node = PField(node, fld.text)
            elif post.text in _POSTFIX_SCRIPTS:
                node = PPostfix(node, take().text)
            elif post.text == "(":
                node = PApp(node, (atom(),))
            else:
                break
        return node

    def application(stop_words: frozenset[str] = frozenset()) -> Pattern:
        head = atom()
        args: list[Pattern] = []
        while starts_atom(peek(), stop_words=stop_words):
            args.append(atom())
        return PApp(head, tuple(args)) if args else head

    def prefix_or_app(stop_words: frozenset[str] = frozenset()) -> tuple[Pattern, bool]:
        tok = peek()
        if tok is not None and tok.text in _PREFIX_OPS:
            op = take().text
            prec = _PREFIX_OPS[op]
            operand, _, _ = listed_expr(prec, stop_words=stop_words)
            return PPrefix(op, operand), True
        return application(stop_words=stop_words), False

    def listed_expr(
        least: int, *, stop_words: frozenset[str] = frozenset()
    ) -> tuple[Pattern, str | None, str | None]:
        left, saw_prefix = prefix_or_app(stop_words=stop_words)
        prefix_op: str | None = left.op if saw_prefix and isinstance(left, PPrefix) else None
        first_infix: str | None = None
        while (tok := peek()) is not None and tok.text in PATTERN_INFIX and not is_indexed_op_at():
            prec = PATTERN_INFIX[tok.text]
            if prec < least:
                break
            op = take().text
            if first_infix is None:
                first_infix = op
            next_least = prec if op in _RIGHT_ASSOC else prec + 1
            right, _, _ = listed_expr(next_least, stop_words=stop_words)
            left = PInfix(op, left, right)
        return left, first_infix, prefix_op

    def top_expr(*, stop_words: frozenset[str] = frozenset()) -> Pattern:
        left, first_listed, left_prefix = listed_expr(0, stop_words=stop_words)
        tok = peek()
        if tok is None or (not is_indexed_op_at() and not (_is_infix_sign(tok.text) and tok.text not in PATTERN_INFIX)):
            return left
        left_blocker = first_listed or left_prefix
        if is_indexed_op_at():
            op_tok = take().text
            open_ = take().text
            close = BRACKETS[open_]
            idx = parse_full()
            take(close)
            op_label = f"{op_tok}{open_}…{close}"
            if left_blocker is not None:
                raise NotationError(
                    f"notation key {key!r}: unlisted infix sign {op_label!r} with {left_blocker!r} "
                    f"needs brackets"
                )
            right, right_listed, _ = listed_expr(0, stop_words=stop_words)
            if right_listed is not None:
                raise NotationError(
                    f"notation key {key!r}: unlisted infix sign {op_label!r} with {right_listed!r} "
                    f"needs brackets"
                )
            nxt = peek()
            if nxt is not None and (is_indexed_op_at() or _is_infix_sign(nxt.text)):
                raise NotationError(
                    f"notation key {key!r}: unlisted infix signs {op_label!r} and {nxt.text!r} "
                    f"need brackets"
                )
            return PGroup((left, PName(f"{op_tok}{open_}"), idx, PName(close), right))

        # Single unlisted infix sign.
        op = take().text
        if left_blocker is not None:
            raise NotationError(
                f"notation key {key!r}: unlisted infix sign {op!r} with {left_blocker!r} needs brackets"
            )
        right, right_listed, _ = listed_expr(0, stop_words=stop_words)
        if right_listed is not None:
            raise NotationError(
                f"notation key {key!r}: unlisted infix sign {op!r} with {right_listed!r} needs brackets"
            )
        nxt = peek()
        if nxt is not None and (is_indexed_op_at() or _is_infix_sign(nxt.text)):
            raise NotationError(
                f"notation key {key!r}: unlisted infix signs {op!r} and {nxt.text!r} need brackets"
            )
        return PInfix(op, left, right)

    def parse_big_op(op: str) -> PBigOp:
        # Binder variable (usually `#x`), followed by range clauses until `,`, then body and optional `∂#2`.
        var = atom()
        if isinstance(var, PHole):
            var = PHole(var.key, name_only=True)
        range_parts: list[Pattern] = [var]
        while (tok := peek()) is not None and tok.text != ",":
            if tok.text == ":":
                range_parts.append(PName(take(":").text))
                range_parts.append(top_expr(stop_words=_RANGE_STOP))
            elif tok.text == "of":
                range_parts.append(PName(take("of").text))
                range_parts.append(top_expr(stop_words=_RANGE_STOP))
            elif tok.text == "in":
                range_parts.append(PName(take("in").text))
                low = top_expr(stop_words=_RANGE_STOP | {".."})
                if isinstance(low, PInfix) and low.op == "..":
                    range_parts.extend((low.left, PName(".."), low.right))
                else:
                    range_parts.append(low)
            elif tok.text == "with":
                range_parts.append(PName(take("with").text))
                range_parts.append(top_expr(stop_words=_RANGE_STOP))
            elif _is_infix_sign(tok.text):
                rel = take().text
                range_parts.append(PName(rel))
                rhs = top_expr(stop_words=_RANGE_STOP | ({"mod"} if rel in ("≡", "≢") else set()))
                range_parts.append(rhs)
                if rel in ("≡", "≢") and peek_text() == "(" and peek_text(1) == "mod":
                    take("(")
                    take("mod")
                    mod_arg = top_expr()
                    take(")")
                    range_parts.extend((PName("(mod"), mod_arg, PName(")")))
            else:
                raise NotationError(f"notation key {key!r}: unexpected {tok.text!r} in {op} range")
        take(",")
        body = parse_full(stop_words=frozenset({"∂"}))
        tail: list[Pattern] = []
        if peek_text() == "∂":
            tail.append(PName(take("∂").text))
            tail.append(atom())
        return PBigOp(op, tuple(range_parts), body, tuple(tail))

    def parse_full(*, stop_words: frozenset[str] = frozenset()) -> Pattern:
        # A quantifier in words over a name, with or without the set that it ranges over.
        if tuple(peek_text(k) for k in range(4)) == ("all", "but", "finitely", "many"):
            parts: list[Pattern] = [PName(take().text) for _ in range(4)]
            var = atom()
            parts.append(PHole(var.key, name_only=True) if isinstance(var, PHole) else var)
            if peek_text() == "∈":
                parts.append(PName(take("∈").text))
                parts.append(top_expr(stop_words=stop_words | {"satisfy"}))
            parts.append(PName(take("satisfy").text))
            parts.append(parse_full(stop_words=stop_words))
            return PGroup(tuple(parts))

        clause_stops = stop_words | {"upTo", "as", "mod"}
        expr = top_expr(stop_words=clause_stops)

        # Modular congruence `#1 ≡ #2 (mod #3)` / `#1 ≢ #2 (mod #3)`.
        if isinstance(expr, PInfix) and expr.op in ("≡", "≢") \
                and peek_text() == "(" and peek_text(1) == "mod":
            take("(")
            take("mod")
            modulus = parse_full()
            take(")")
            expr = PGroup((expr.left, PName(expr.op), expr.right, PName("(mod"), modulus, PName(")")))

        # A clause that `upTo` begins, after a comparison. An index on its sign makes the comparison a `PGroup`.
        if peek_text() == "upTo" and isinstance(expr, (PInfix, PGroup)):
            nxt = peek(1)
            if not (nxt is not None and nxt.text == "(" and not nxt.spaced):
                take("upTo")
                delta = top_expr(stop_words=stop_words)
                base_parts = (expr.left, PName(expr.op), expr.right) if isinstance(expr, PInfix) else expr.parts
                expr = PGroup((*base_parts, PName("upTo"), delta))

        # Limit clause `#1 → #2 as #x → #3`.
        if isinstance(expr, PInfix) and expr.op == "→" and peek_text() == "as":
            take("as")
            var = atom()
            bound = PHole(var.key, name_only=True) if isinstance(var, PHole) else var
            take("→")
            target = top_expr(stop_words=stop_words)
            expr = PGroup((expr.left, PName("→"), expr.right, PName("as"), bound, PName("→"), target))

        return expr

    pattern = parse_full()
    if (extra := peek()) is not None:
        raise NotationError(f"notation key {key!r}: unexpected {extra.text!r}")
    return pattern


def _holes_in(pattern: Pattern) -> Iterator[PHole]:
    match pattern:
        case PHole():
            yield pattern
        case PName():
            return
        case PField(part, _) | PPostfix(part, _) | PPrefix(_, part) | PBracket(_, part, _):
            yield from _holes_in(part)
        case PWord(_, _, parts, _) | PTuple(_, parts, _) | PGroup(parts):
            yield from chain.from_iterable(map(_holes_in, parts))
        case PApp(head, args):
            yield from chain.from_iterable(map(_holes_in, (head, *args)))
        case PInfix(_, first, second) | PAscribe(first, second):
            yield from _holes_in(first)
            yield from _holes_in(second)
        case PFun(binder, ty, body):
            yield from chain.from_iterable(_holes_in(part) for part in (binder, ty, body) if part is not None)
        case PBigOp(_, rng, body, tail):
            yield from chain.from_iterable(map(_holes_in, (*rng, body, *tail)))


def pattern_holes(pattern: Pattern) -> frozenset[str]:
    return frozenset(hole.key for hole in _holes_in(pattern))


def pattern_size(pattern: Pattern) -> int:
    match pattern:
        case PHole() | PName():
            return 1
        case PField(base, _) | PPostfix(base, _):
            return 1 + pattern_size(base)
        case PPrefix(_, operand):
            return 1 + pattern_size(operand)
        case PWord(_, _, args, _):
            return 2 + sum(pattern_size(arg) for arg in args)
        case PApp(head, args):
            return 1 + pattern_size(head) + sum(pattern_size(arg) for arg in args)
        case PInfix(_, left, right):
            return 1 + pattern_size(left) + pattern_size(right)
        case PBracket(_, inner, _):
            return 1 + pattern_size(inner)
        case PTuple(_, items, _) | PGroup(items):
            return 1 + sum(pattern_size(item) for item in items)
        case PAscribe(term, ty):
            return 1 + pattern_size(term) + pattern_size(ty)
        case PFun(_, ty, body):
            return 2 + (pattern_size(ty) if ty is not None else 0) + pattern_size(body)
        case PBigOp(_, rng, body, tail):
            return 2 + sum(pattern_size(p) for p in rng) + pattern_size(body) + sum(pattern_size(p) for p in tail)


def _default_prec(pattern: Pattern) -> int:
    match pattern:
        case PInfix(op, _, _):
            return PATTERN_INFIX.get(op, LOW)
        case PPrefix(op, _):
            return _PREFIX_OPS.get(op, UNARY)
        case PPostfix():
            return POWER
        case PFun():
            return BINDER
        case PBigOp():
            return BIG
        case PBracket() | PTuple() | PAscribe():
            return ATOM
        case PName() | PHole():
            return ATOM
        case PApp() | PWord() | PField():
            return APPLICATION
        case PGroup():
            return RELATION


# ---------------------------------------------------------------------------------------------
# The table.


@dataclass(frozen=True)
class Rule:
    """One entry of the table: a pattern, its template, and the template's precedence."""
    key: str
    pattern: Pattern
    template: Template
    prec: int


@dataclass(frozen=True)
class Table:
    """The entries that apply in one file: names, leaf patterns, and patterns most specific first."""
    names: Mapping[str, Rule]
    patterns: tuple[Rule, ...]
    source_faithful: bool = False
    leaf_rules: Mapping[str, Rule] = field(default_factory=dict)


def _toml_module() -> ModuleType:
    if sys.version_info >= (3, 11):
        import tomllib
    else:  # Python 3.10
        try:
            import tomli as tomllib
        except ModuleNotFoundError as error:
            raise ModuleNotFoundError(
                "loading a custom notation table (--table) on Python 3.10 requires `tomli`"
            ) from error
    return tomllib


def _sole_path(mapping: object) -> tuple[str, ...]:
    path: list[str] = []
    cur = mapping
    while isinstance(cur, dict) and len(cur) == 1:
        k, cur = next(iter(cur.items()))
        path.append(str(k))
    return tuple(path)


def _split_key_eq(line: str) -> str | None:
    in_q: str | None = None
    esc = False
    for i, ch in enumerate(line):
        if in_q == '"':
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_q = None
        elif in_q == "'":
            if ch == "'":
                in_q = None
        else:
            if ch in ('"', "'"):
                in_q = ch
            elif ch == "#":
                return None
            elif ch == "=":
                return line[:i]
    return None


def _scan_toml_value(chunk: str, in_ml: str | None, depth: int) -> tuple[str | None, int]:
    i, n = 0, len(chunk)
    in_q: str | None = None
    esc = False
    while i < n:
        if in_ml is not None:
            if in_ml == '"""':
                if chunk[i] == "\\":
                    i += 2
                    continue
                if chunk.startswith('"""', i):
                    in_ml = None
                    i += 3
                    continue
            else:
                if chunk.startswith("'''", i):
                    in_ml = None
                    i += 3
                    continue
            i += 1
            continue
        ch = chunk[i]
        if in_q == '"':
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_q = None
            i += 1
        elif in_q == "'":
            if ch == "'":
                in_q = None
            i += 1
        else:
            if chunk.startswith('"""', i):
                in_ml = '"""'
                i += 3
            elif chunk.startswith("'''", i):
                in_ml = "'''"
                i += 3
            elif ch in ('"', "'"):
                in_q = ch
                i += 1
            elif ch == "#":
                break
            elif ch in "{[":
                depth += 1
                i += 1
            elif ch in "}]":
                depth = max(0, depth - 1)
                i += 1
            else:
                i += 1
    return in_ml, depth


def _index_toml_lines(source: str) -> dict[tuple[str, ...], int]:
    """Map each parsed TOML key path to its 1-based source line number."""
    tomllib = _toml_module()
    lines: dict[tuple[str, ...], int] = {}
    section: tuple[str, ...] = ()
    in_ml: str | None = None
    depth = 0
    for lineno, line in enumerate(source.splitlines(), 1):
        if in_ml is not None or depth > 0:
            in_ml, depth = _scan_toml_value(line, in_ml, depth)
            continue
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if stripped.startswith("[") and not stripped.startswith("[["):
            section = _sole_path(tomllib.loads(stripped))
            lines.setdefault(section, lineno)
            continue
        lhs = _split_key_eq(line)
        if lhs is not None:
            key_path = _sole_path(tomllib.loads(lhs + " = 0"))
            lines.setdefault(section + key_path, lineno)
            in_ml, depth = _scan_toml_value(line[len(lhs) + 1:], None, 0)
    return lines


def _load_toml(path: Path) -> tuple[dict[str, object], dict[tuple[str, ...], int]]:
    tomllib = _toml_module()
    text = path.read_text(encoding="utf-8")
    loaded: dict[str, object] = tomllib.loads(text)
    return loaded, _index_toml_lines(text)


def _rule(key: str, value: object) -> Rule:
    prec_name: object = None
    if isinstance(value, str):
        tex = value
    elif isinstance(value, dict):
        unknown = sorted(str(k) for k in value if k not in ("tex", "prec"))
        if unknown:
            raise NotationError(
                f"notation entry {key!r}: unknown setting {', '.join(repr(k) for k in unknown)}"
            )
        if not isinstance(value.get("tex"), str):
            raise NotationError(f"notation entry {key!r}: expected a string or {{ tex = …, prec = … }}")
        tex = str(value["tex"])
        prec_name = value.get("prec")
    else:
        raise NotationError(f"notation entry {key!r}: expected a string or {{ tex = …, prec = … }}")
    if not tex.strip():
        raise NotationError(f"notation entry {key!r}: an empty template would drop its written tokens")
    pattern, template = parse_pattern(key), read_template(tex)
    if isinstance(pattern, PHole):
        raise NotationError(f"notation entry {key!r}: a hole alone would match every term")
    written, filled = pattern_holes(pattern), frozenset(hole.key for hole in template.holes)
    if "#" in filled:
        raise NotationError(f"notation entry {key!r}: its template {tex!r} has a # that begins no hole; "
                            r"write \# for the sign")
    if left_out := [f"#{hole}" for hole in sorted(written - filled)]:
        raise NotationError(f"notation entry {key!r}: its template {tex!r} leaves out {', '.join(left_out)}")
    if unknown := [f"#{hole}" for hole in sorted(filled - written)]:
        raise NotationError(f"notation entry {key!r}: its template {tex!r} has {', '.join(unknown)}, "
                         "which the key does not")
    if prec_name is None:
        return Rule(key, pattern, template, min(_default_prec(pattern), loosest_sign(template)))
    if not isinstance(prec_name, str) or prec_name not in PRECEDENCE_NAMES:
        raise NotationError(f"notation entry {key!r}: unknown precedence {prec_name!r}")
    return Rule(key, pattern, template, PRECEDENCE_NAMES[prec_name])


def _leaf_key(rule: Rule) -> str | None:
    """The single-leaf spelling `rule` matches directly on an `IdentNode` or `SymbolNode`, if any."""
    if isinstance(rule.pattern, PName):
        return rule.pattern.name
    if isinstance(rule.pattern, PWord) and not pattern_holes(rule.pattern):
        return rule.key
    return None


def _section_line(prefix: tuple[str, ...], line_map: Mapping[tuple[str, ...], int]) -> int:
    """The earliest 1-based line for TOML path `prefix`, including dotted subtables under it."""
    if prefix in line_map:
        return line_map[prefix]
    nested = [line for path, line in line_map.items() if path[:len(prefix)] == prefix]
    if nested:
        return min(nested)
    return line_map.get(prefix[:-1], 0) if prefix else 0


def _section_rules(
    section: object,
    where: str,
    prefix: tuple[str, ...],
    line_map: Mapping[tuple[str, ...], int],
    errors: list[tuple[int, str]],
    *,
    allowed: tuple[str, ...] = ("names", "patterns"),
) -> tuple[dict[str, Rule], list[Rule], dict[str, Rule]]:
    names: dict[str, Rule] = {}
    patterns: list[Rule] = []
    leaf_rules: dict[str, Rule] = {}
    if not isinstance(section, dict):
        errors.append((_section_line(prefix, line_map), f"{where} must be a table"))
        return names, patterns, leaf_rules
    for raw_key, value in section.items():
        key = str(raw_key)
        if key not in allowed:
            line = _section_line((*prefix, key), line_map)
            what = "section" if isinstance(value, dict) else "setting"
            errors.append((line, f"{where}: unknown {what} {key!r}"))
    for kind in ("names", "patterns"):
        entries = section.get(kind, {})
        if not isinstance(entries, dict):
            line = _section_line((*prefix, kind), line_map)
            errors.append((line, f"{where}.{kind} must be a table"))
            continue
        for raw_key, value in entries.items():
            key = str(raw_key)
            line = line_map.get((*prefix, kind, key), _section_line((*prefix, kind), line_map))
            try:
                rule = _rule(key, value)
                if kind == "names":
                    if not isinstance(rule.pattern, PName):
                        raise NotationError(f"{where}.names: {key!r} is not a name")
                    names[key] = rule
                    leaf_rules[key] = rule
                else:
                    patterns.append(rule)
                    leaf = _leaf_key(rule)
                    if leaf is not None:
                        leaf_rules[leaf] = rule
            except NotationError as err:
                errors.append((line, str(err)))
    return names, patterns, leaf_rules


def load_table(namespace: str | None, path: Path | None = DEFAULT_TABLE) -> Table:
    """The table for a file in `namespace`: its namespace's sections, innermost first, ahead of
    the global entries. No path is the source-faithful default, which replaces nothing. Every
    refused row, section or setting across the table is reported at once with its 1-based line."""
    if path is None:
        return Table({}, (), source_faithful=True)
    raw, line_map = _load_toml(path)
    errors: list[tuple[int, str]] = []
    names, patterns, leaf_rules = _section_rules(
        raw, "notation", (), line_map, errors, allowed=("names", "patterns", "namespace")
    )

    # Validate every namespace section in the file so every refused row is reported at once,
    # while keeping only the rules active for `namespace` in the returned `Table`.
    sections = raw.get("namespace", {})
    parsed_sections: dict[str, tuple[dict[str, Rule], list[Rule], dict[str, Rule]]] = {}
    if isinstance(sections, dict):
        for ns_key, sec in sections.items():
            ns_name = str(ns_key)
            parsed_sections[ns_name] = _section_rules(
                sec, f"namespace.{ns_name}", ("namespace", ns_name), line_map, errors
            )
    elif sections is not None:
        errors.append((_section_line(("namespace",), line_map), "notation.namespace must be a table"))

    if errors:
        errors.sort(key=lambda item: item[0])
        formatted = [f"line {line}: {msg}" if line else msg for line, msg in errors]
        raise NotationError("\n".join(formatted))

    if namespace:
        parts = namespace.split(".")
        for prefix in (".".join(parts[:k]) for k in range(1, len(parts) + 1)):  # innermost last wins
            if prefix in parsed_sections:
                local_names, local_patterns, local_leaves = parsed_sections[prefix]
                names = {**names, **local_names}
                leaf_rules = {**leaf_rules, **local_leaves}
                patterns = local_patterns + patterns

    # Most specific first (larger pattern, then fewer holes); among equals, namespace before global.
    ordered = tuple(sorted(patterns, key=lambda rule: (-pattern_size(rule.pattern), len(pattern_holes(rule.pattern)))))
    return Table(names, ordered, leaf_rules=leaf_rules)


def sign_notes(table: Table) -> tuple[str, ...]:
    """A note for each row that sets a hole beside something that may leave a loose argument bare
    (`levels.unknown_signs`)."""
    def beside(rule: Rule) -> dict[str, None]:
        names = frozenset(hole.key for hole in _holes_in(rule.pattern) if hole.name_only)
        return dict.fromkeys(rule.template.tex[item.start:item.stop] for item in unknown_signs(read_line(rule.template.tex), names))

    return tuple(f"notation entry {rule.key!r}: a loose argument beside {' or '.join(signs)} may take no parentheses; "
                 "write #^ to give it some" for rule in (*table.names.values(), *table.patterns) if (signs := beside(rule)))


def check_print(table: Table) -> None:
    """Refuse `table` for print if a row's template does more than set mathematics. A web page needs no such rule: Temml
    opens no file, and LuaLaTeX does."""
    def without_holes(template: Template) -> str:
        tex = template.tex
        for hole in reversed(template.holes):
            tex = f"{tex[:hole.start]} {tex[hole.stop:]}"
        return tex

    faults = [f"notation entry {rule.key!r} cannot be printed: {fault}" for rule in (*table.names.values(), *table.patterns)
              if (fault := row_fault(without_holes(rule.template)))]
    if faults:
        raise NotationError("\n".join([
            *faults, "In print a row may use only commands that set mathematics. Write a sign that it may not name as itself."]))


def table_namespace(document: Document) -> str | None:
    """The innermost namespace of `document`, joining nested `namespace` declarations such as
    `namespace Garden.Walk` followed by `namespace Hedgeplants`."""
    for elem in document.elements:
        if isinstance(elem, ResultElement):
            full = elem.metadata.full_name
            short = elem.metadata.short_name
            suffix = "." + short
            if full.endswith(suffix):
                return full[:-len(suffix)]
    stack: list[str] = []
    deepest: list[str] = []
    for elem in document.elements:
        if isinstance(elem, SetupElement):
            stripped = elem.text.strip()
            m_ns = re.match(r"^namespace\s+([^\s]+)\s*$", stripped)
            if m_ns:
                stack.extend(m_ns.group(1).split("."))
                if len(stack) > len(deepest):
                    deepest = list(stack)
                continue
            m_end = re.match(r"^end\s+([^\s]+)\s*$", stripped)
            if m_end:
                closing = m_end.group(1).split(".")
                if len(closing) <= len(stack) and stack[-len(closing):] == closing:
                    del stack[-len(closing):]
    return ".".join(deepest) if deepest else document.namespace
