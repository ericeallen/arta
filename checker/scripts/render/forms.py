"""What a sign or a word opens in a formula, and where a claim stands.

A reader of "for every x, P and Q" takes both claims to be said of every x: what a word opens goes on to the end of
the brackets that hold it. `forms` finds each part of the checker's tree that opens so, a quantifier or a form of words
that a book declares, with its own words and the terms between them. `source_math` closes such a part by it. Nothing
here reads Lean text.
"""

from __future__ import annotations

import re
from collections.abc import Collection, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from itertools import groupby
from typing import Final, TypeGuard

from render.document import ByteSpan, CompoundNode, FormulaNode, SymbolNode
from render.leaf_tex import LOGIC_TEX, WORD
from render.levels import HOLDERS
from render.token_check import is_trivia, only_groups, significant, writes

_QUANTIFIERS: Final = frozenset({"∀", "∃", "∃!", "∀ᶠ", "∃ᶠ"})
SIGNS_OF_LOGIC: Final = frozenset({"¬", "∧", "∨", "→", "↔"}) | _QUANTIFIERS
# The signs whose body goes on as far as it can. That of a sum, `∑ i, f i`, ends before the next sign of its level.
_OPENING_SIGNS: Final = _QUANTIFIERS | {"fun", "λ", "Σ", "Π"}
# The signs that, like a word, part the terms of a form.
_DIVIDERS: Final = frozenset({",", ";", ":=", "↦", "=>"})
# The words that a term must follow, as it must a sign that parts two.
_BEFORE_A_TERM: Final = frozenset({"if", "that", "then", "else"})
_ARTICLES: Final = frozenset({"a", "an", "the"})
# The words before the last term of a claim that leave no doubt that the claim ends there, as in `f sends S to T`.
_PREPOSITIONS: Final = frozenset({
    "along", "at", "by", "for", "from", "in", "into", "of", "off", "on", "onto", "over", "through", "to", "under",
    "with", "within"})
# The words that join a claim to another claim, or to a thing that it speaks of.
_CONJUNCTIONS: Final = frozenset({
    "after", "although", "as", "because", "before", "but", "once", "provided", "since", "so", "that", "though", "till",
    "unless", "until", "when", "whenever", "where", "whereas", "wherever", "whether", "which", "while", "who", "whom",
    "whose"})
# The words that signs of logic print. A book's notation may have them too, and a reader cannot tell the two apart.
WORDS_OF_LOGIC: Final = frozenset({"and", "or", "nor", "either", "neither", "both", "if", "then", "iff", "not"})
_SIGNS_IN_TEX: Final = frozenset(tex for sign, tex in LOGIC_TEX.items() if sign in SIGNS_OF_LOGIC)
# What a sign of logic may put on the line of a page: also the "such" of "there is x such that P", and a list's comma.
LOGIC_ON_THE_LINE: Final = WORDS_OF_LOGIC | _SIGNS_IN_TEX | {"such", ","}
# The TeX of a rule of notation: its words, a comment, a name in braces, a bracket or another brace, and any other sign.
_TEX: Final = re.compile(r"""
    \\(?:text[a-z]*|mbox)\{(?P<words>(?:[^{}]|\{[^{}]*\})*)\} | \\artacomment\{(?:\\.|\{\}|[^{}\\])*\}
    | \{\s*(?P<name>[A-Za-z]+)\s*\}
    | (?P<opens> [(\[{] | \\\{ | \\left(?![A-Za-z])\s*(?:\\[A-Za-z]+|\\?.)
                 | \\(?:begin|langle|lbrace|lbrack|lceil|lfloor|lvert|lVert)\b)
    | (?P<closes> [)\]}] | \\\} | \\right(?![A-Za-z])\s*(?:\\[A-Za-z]+|\\?.)
                  | \\(?:end|rangle|rbrace|rbrack|rceil|rfloor|rvert|rVert)\b)
    | \\[A-Za-z]+ | \\. | \S""", re.VERBOSE)
# What a book declares to stand by itself is a symbol to the checker, as each word of a phrase is, but it is spelled as
# a name: `bareShelf`, `P₀` or `e`. One that is not, as `top`, is told from a word only by its place.
_NAME: Final = re.compile(r"[^\W\d_](?:\w*[A-Z\d⁰-⁹¹²³₀-₉_'][\w']*)?")
# Symbols that are whole terms: `flip x ∅ i` applies flip to three arguments.
OPERAND_SYMBOLS: Final = frozenset({"∅", "⊤", "⊥", "∞"})
CLOSING_BRACKETS: Final = frozenset(")]}⟩⟫⦄⌋⌉›")
BRACKETS: Final = CLOSING_BRACKETS | frozenset("([{⟨⟪⦃⌊⌈‹")


@dataclass(frozen=True)
class Replacement:
    """An explicit notation rule's TeX for one whole subtree (`--table`)."""
    tex: str
    rule: str


@dataclass(frozen=True)
class Slot:
    """The terms between two marks of a form."""
    terms: tuple[FormulaNode, ...]


@dataclass(frozen=True)
class Form:
    """A part of a formula that a sign or a word of its own, `first`, opens, as `for every x ∈ S, P`. The `rest` are its
    other words, the signs that part its terms, and the slots between them: here `every`, x ∈ S, the comma and P. It
    ends in a slot, which goes on to the end of the brackets that hold the form."""
    first: SymbolNode
    rest: tuple[SymbolNode | Slot, ...]


def _text(node: FormulaNode, raw: bytes) -> str:
    return raw[node.span.start:node.span.stop].decode("utf-8")


def words_in(text: str) -> list[str]:
    return re.findall(r"[^\W\d_]+", text)


def is_word(node: FormulaNode, raw: bytes) -> TypeGuard[SymbolNode]:
    """Whether `node` is a word. The `trays(` of `trays(M)` is none, but the name of a function."""
    return isinstance(node, SymbolNode) and not _is_term(node, raw) \
        and (WORD.match(text := _text(node, raw)) is not None or text in _ARTICLES) and BRACKETS.isdisjoint(text)


def _is_term(node: FormulaNode, raw: bytes) -> bool:
    """Whether `node` is a term, and no sign or word between terms. The symbols `ℝ`, `Ω` and `bareShelf` are terms."""
    if not isinstance(node, SymbolNode):
        return not is_trivia(node)
    text = _text(node, raw)
    return text in OPERAND_SYMBOLS or text == "_" or _NAME.fullmatch(text) is not None and text not in _ARTICLES or (
        text[0].isalpha() and not text[0].isascii() and WORD.search(text) is None and BRACKETS.isdisjoint(text))


def pieces(node: CompoundNode, raw: bytes) -> tuple[FormulaNode, ...]:
    """The terms, signs and words of `node`, in order. The words after a term, as `is a basis of U`, `∈ S` and
    `such that P`, are pieces of the form that the term stands in, though the checker writes them as a group of their
    own; so are the pieces of `x ↦ f x` after `fun`, and `is a field` in `K, with the sum of R, is a field`. No rule of
    notation sets any of them by itself."""
    def goes_on(child: FormulaNode, before: Sequence[FormulaNode]) -> TypeGuard[CompoundNode]:
        if not isinstance(child, CompoundNode) or not (held := significant(child)):
            return False
        if child.node_kind == "quant":
            return writes(before[-1], raw, "fun", "λ")
        ends_a_clause = writes(before[-1], raw, ",") and [_text(part, raw) for part in before[1:3]] == [",", "with"]
        return child.node_kind == "group" and (_is_term(before[-1], raw) or ends_a_clause) \
            and not _is_term(held[0], raw) and BRACKETS.isdisjoint(_text(held[0], raw))

    found: list[FormulaNode] = []
    for child in significant(node):
        if found and goes_on(child, found):
            found.extend(pieces(child, raw))
        else:
            found.append(child)
    return tuple(found)


def _form(node: CompoundNode, parts: Sequence[FormulaNode], raw: bytes, *, claim: bool, named: bool) -> Form | None:
    """`node`, whose pieces are `parts`, as a form, if its first word or sign opens it. Words alone may only name a
    function, as `dim V` does: they open a form of two slots, or one that stands where a `claim` does or ends in one, as
    `the claim that P` does. In a slot of a form, where it is `named`, `a map f from X to Y` is a thing that the next
    word of that form ends. A form of words may also end in a word of its own, as `the map is injective` does. Then it
    opens nothing."""
    if len(parts) < 2 or not isinstance(parts[0], SymbolNode):
        return None
    is_built_in = writes(parts[0], raw, *_OPENING_SIGNS) or node.node_kind in ("letExpr", "matchExpr")
    if not (is_built_in or _is_term(parts[-1], raw) or writes(parts[-2], raw, *_DIVIDERS, *_BEFORE_A_TERM)):
        return None

    def is_mark(part: FormulaNode) -> bool:
        return part is not parts[-1] and (writes(part, raw, *_DIVIDERS) or is_word(part, raw))

    rest: list[SymbolNode | Slot] = []
    for are_marks, run in groupby(parts[1:], is_mark):
        rest += [part for part in run if isinstance(part, SymbolNode)] if are_marks else [Slot(tuple(run))]
    in_words = node.node_kind in ("group", "prefix") and is_word(parts[0], raw) \
        and not (named and _text(parts[0], raw) in _ARTICLES) \
        and (claim or sum(isinstance(piece, Slot) for piece in rest) > 1 or writes(parts[-2], raw, *_BEFORE_A_TERM))
    return Form(parts[0], tuple(rest)) if is_built_in or in_words else None


def _is_loose(words: Sequence[str], *, end_it: bool) -> bool:
    """Whether a claim in these `words` of its own, which `end_it` or not, does not show where it begins and ends. What
    follows `x satisfies P` may seem to go on with P, and what comes before `P holds whenever Q` to go with P. Both may
    seem so of `P holds unless Q fails`, and neither of `f sends S to T` or `x occurs once`."""
    return not end_it and words[-1] not in _PREPOSITIONS or not _CONJUNCTIONS.isdisjoint(words[:-1])


def loose_word(node: FormulaNode, raw: bytes) -> SymbolNode | None:
    """The first word of the claim `node`, if a book's words make it and do not show where it begins and ends."""
    if not isinstance(node, CompoundNode) or node.node_kind not in ("group", "prefix", "infix"):
        return None
    parts = pieces(node, raw)
    said = [part for part in parts if is_word(part, raw)]
    if not said or _form(node, parts, raw, claim=True, named=False) is not None:
        return None
    end_it = not _is_term(parts[-1], raw) and WORD.search(_text(parts[-1], raw)) is not None
    return said[0] if _is_loose([word for part in said for word in words_in(_text(part, raw))], end_it=end_it) else None


def on_the_line(tex: str) -> tuple[str, ...]:
    """What a rule of notation sets on the line, by its `tex`: each of its words, commas and signs of logic, and "" for
    any other sign. What stands in brackets, in a script or on a side of a fraction belongs to the sign before it.
    Braces that only group, as in `\\mathrel{\\text{meets}}` and `\\mathit{x, y}`, keep nothing off the line."""
    said: list[str] = []
    around: list[bool] = []  # whether each bracket that is open keeps what it holds off the line
    takes = False  # whether a brace holds an argument of what stands before it
    for token in _TEX.finditer(tex):
        if token["closes"] is not None:
            takes = bool(around) and around.pop() and token[0] in ("}", r"\end")
            continue
        held = takes and token[0].startswith("{")
        if not any(around) and not held and token[0] != "{":
            text = token["words"]
            said += re.findall(r"[^\W\d_]+|,", text) if text is not None else \
                [sign if (sign := token["name"] or token[0]) in LOGIC_ON_THE_LINE else ""]
        if token["opens"] is not None:
            around.append(held or token[0] != "{")
        takes = held and token["name"] is not None or token[0] in HOLDERS or token[0] in ("_", "^")
    return tuple(said)


def set_form(node: CompoundNode, raw: bytes) -> Form | None:
    """The set that `node` writes, `{x ∈ S | P}` or, after a name, `span{b j | P}`, as a form that the first brace opens
    and the last one ends: x ∈ S, the bar, and the claim P."""
    parts = significant(node)
    for start, brace in enumerate(parts):
        if isinstance(brace, SymbolNode) and _text(brace, raw).endswith("{") and writes(parts[-1], raw, "}"):
            for bar, divider in enumerate(parts[:-2]):
                if bar > start + 1 and writes(divider, raw, "|", "//"):
                    return Form(brace, (Slot(tuple(parts[start + 1:bar])), divider, Slot(tuple(parts[bar + 1:-1]))))
    return None


def range_comma(node: CompoundNode, raw: bytes) -> SymbolNode | None:
    """The comma that ends the range of a sign such as ∑ᶠ, as in `∑ᶠ i, f i`. It parts no claims. After the range of `∑`
    itself, which stands at the sign, a page shows none."""
    match significant(node):
        case [SymbolNode() as sign, *rest] if not (
                _is_term(sign, raw) or is_word(sign, raw) or writes(sign, raw, *_OPENING_SIGNS)
                or not BRACKETS.isdisjoint(_text(sign, raw))):
            return next((part for part in rest if writes(part, raw, ",")), None)
    return None


def _claims(node: CompoundNode, parts: Sequence[FormulaNode], raw: bytes, *, claim: bool, form: bool) -> Iterator[bool]:
    """Whether a claim stands at each of `parts`, the pieces of `node`, itself a `claim` or not and a `form` or not."""
    joins_claims = node.node_kind == "propArrow" and claim \
        or any(writes(part, raw, "¬", "∧", "∨", "↔") for part in parts)

    def is_case(part: FormulaNode) -> bool:
        """Whether `part` is a case of a `match`, `| 0 => P`."""
        return isinstance(part, CompoundNode) and any(writes(first, raw, "|") for first in significant(part)[:1])

    in_a_set = set_form(node, raw)
    # The body of an `∃` is a claim wherever it stands, and that of a `Σ` or a `Π` is a type.
    says_a_claim = form and (claim and not writes(parts[0], raw, "Σ", "Π")
                             or writes(parts[0], raw, "∃", "∃!", "∀ᶠ", "∃ᶠ"))

    def opens_a_claim(place: int) -> bool:
        """Whether the word or sign at `place` stands before a claim, as `if` does, the bar of a set, or the `with` of
        `∑ i ∈ S with P, f i`."""
        return writes(parts[place], raw, "if", "that", "‹") or claim and writes(parts[place], raw, "=>") \
            or node.node_kind == "bigOperator" and writes(parts[place], raw, "with") \
            or in_a_set is not None and parts[place] is in_a_set.rest[1]

    for place, part in enumerate(parts):
        last = place == len(parts) - 1
        yield joins_claims or claim and (only_groups(node, raw) or is_case(part)) \
            or place > 0 and opens_a_claim(place - 1) or last and says_a_claim


def _parts(tree: FormulaNode, raw: bytes, whole: Collection[ByteSpan], *, claim: bool = True, named: bool = False,
           ) -> Iterator[tuple[FormulaNode, Form | None, bool]]:
    """Each part of `tree` but the leaves, with the form that it is, if it is one, and whether a claim stands there.
    What is in `whole`, which a rule of notation sets, is no form and has no parts."""
    if tree.span in whole:
        yield tree, None, claim
        return
    if not isinstance(tree, CompoundNode):
        return
    parts = pieces(tree, raw)
    form = _form(tree, parts, raw, claim=claim, named=named)
    yield tree, form, claim
    for part, stands in zip(parts, _claims(tree, parts, raw, claim=claim, form=form is not None), strict=True):
        yield from _parts(part, raw, whole, claim=stands, named=form is not None and not stands)


def forms(tree: FormulaNode, raw: bytes, whole: Collection[ByteSpan] = ()) -> Mapping[ByteSpan, Form]:
    """The forms in `tree`, each by where it stands."""
    return {node.span: form for node, form, _ in _parts(tree, raw, whole) if form is not None}


def loose_claims(tree: FormulaNode, raw: bytes, rules: Mapping[ByteSpan, Replacement]) -> Mapping[ByteSpan, int]:
    """The claims in `tree` whose words do not show where they begin and end, each by where it stands, with the place of
    its first word. Of a claim that one of `rules` sets it is the place of its first leaf, and a comma in it does not
    show its end."""
    def at(node: FormulaNode) -> int | None:
        if (rule := rules.get(node.span)) is None:
            return None if (word := loose_word(node, raw)) is None else word.span.start
        said = on_the_line(rule.tex)
        words = [piece for piece in said if piece.isalpha()]
        is_loose = "," in said or words and _is_loose(words, end_it=said[-1].isalpha())
        return node.span.start if is_loose else None

    return {node.span: place for node, _, claim in _parts(tree, raw, rules)
            if claim and (place := at(node)) is not None}


def signs_of_types(tree: FormulaNode, raw: bytes, whole: Collection[ByteSpan] = (), *, claim: bool = True,
                   ) -> frozenset[ByteSpan]:
    """The signs `∀` and `→` in `tree`, itself a `claim` or not, that stand where no claim does: in the type of a
    variable, beside an arrow of types, in a sum or a product of types, in an argument or in a side of an equation. Both
    also make types, and there nothing says that they do not."""
    return frozenset(part.span for node, _, stands in _parts(tree, raw, whole, claim=claim)
                     if not stands and isinstance(node, CompoundNode) and node.node_kind in ("quant", "propArrow")
                     for part in significant(node) if writes(part, raw, "∀", "→"))


def with_types(tree: FormulaNode, signs: Collection[ByteSpan]) -> FormulaNode:
    """`tree`, with what each of `signs`, its `signs_of_types`, makes as the checker writes a type that Lean has read: a
    `∀` as a group and an arrow as an infix."""
    if not signs or not isinstance(tree, CompoundNode):
        return tree
    kind = tree.node_kind
    if any(child.span in signs for child in tree.children):
        kind = "group" if kind == "quant" else "infix"
    return replace(tree, node_kind=kind, children=tuple(with_types(child, signs) for child in tree.children))
