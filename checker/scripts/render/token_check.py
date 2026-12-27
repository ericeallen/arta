"""Account for every written leaf of a formula at the typesetter's output boundary.

The rule: every sign that the author typed shows on the page, as itself, as its symbol, or as a place
(`Place`), as `^` shows as a raised one. The checker's formula tree (`render.document.FormulaNode`) names
every written token as a leaf. `source_math.formula_tex` records, as it writes, what each leaf contributed
(`Emission`, `Placed`); `check_tokens` then requires that every leaf but whitespace was accounted for
exactly once, that each prints in the words of its row (`WORDS`, `_run_words`) or as itself (`leaf_tex`), and
that the TeX is the contributions, in the order written, and nothing more. What the typesetter adds of its own,
such as the parentheses around a power's base, is a place too. Nothing here reads Lean text.
"""

from __future__ import annotations

from collections.abc import Callable, Collection, Iterator, Sequence
import re
from dataclasses import dataclass
from typing import Final, Literal, TypeGuard

from render.document import (ByteSpan, CommentNode, CompoundNode, FormulaNode, IdentNode, LeafNode, SymbolNode,
                             WhitespaceNode, formula_leaves)
from render.identifiers import NUMBER_SETS
from render.leaf_tex import LOGIC_TEX, SLASHED_RELATIONS, WRITTEN_SCRIPTS, leaf_tex


@dataclass(frozen=True)
class Place:
    """A place on the page that stands for typed signs: the signs it may stand for, and the TeX that opens
    and closes it."""
    name: str
    signs: frozenset[str]
    opens: str
    closes: str


EUCLIDEAN_TUPLE: Final = frozenset({"EuclideanTuple", "Corpus.Axler.EuclideanTuple"})
_PARENTHESES: Final = frozenset("()")
# The one table of places. Parentheses in a row are those around all that stands in the place, which
# shows what they group. A sign that is not in its place's row fails the check.
RAISED: Final = Place("raised", frozenset({"^"}) | _PARENTHESES, "^{", "}")
POWER_OF_A_FIELD: Final = Place("raised, the length of a tuple", EUCLIDEAN_TUPLE | _PARENTHESES, "^{", "}")
LOWERED: Final = Place("lowered, a restriction's set", frozenset({"|_", "|", "_"}) | _PARENTHESES, r"\vert _{", "}")
IMAGE: Final = Place("the argument of a set's image", frozenset({"''"}) | _PARENTHESES, "( ", " )")
# A big operator's range stands beneath its sign in a display and beside it in a line of text, as TeX sets it.
RANGE: Final = Place("the range of a big operator", frozenset({","}), "_{", "}")
NEXT_ROW: Final = Place("the next row of a range", frozenset({"with"}), r"\\ ", "")
LOWER_LIMIT: Final = Place("the lower limit of an integral, or its domain", frozenset({"in", ":"}) | _PARENTHESES,
                           "_{", "}")
UPPER_LIMIT: Final = Place("the upper limit of an integral", frozenset({".."}) | _PARENTHESES, "^{", "}")
DIFFERENTIAL: Final = Place("the differential that ends an integral", frozenset({","}), r"\, d ", "")
SIDE_OF_A_BAR: Final = Place("above or below the bar of a fraction", _PARENTHESES, "{", "}")
# Bracketed logical connectives replace grouping parentheses around a nested conjunction or disjunction.
BOTH_AND: Final = Place("a bracketed conjunction", _PARENTHESES, r"\text{both }", "")
EITHER_OR: Final = Place("a bracketed disjunction", _PARENTHESES, r"\text{either }", "")
# `A → B` between propositions prints "if A, then B": the place opens with "if ",
# and `→` is accounted for by `THEN_TEX` (", then "). Arrows between types stay `→`.
THEN_TEX: Final = r"\text{, then }"
IMPLICATION: Final = Place("an implication", frozenset(), r"\text{if }", "")
SLASHED_RELATION: Final = Place("a negated relation", frozenset({"¬"}) | _PARENTHESES, "", "")
# A copula in a phrase takes "not" after it when negated: `¬ (f is integrable)` -> `f is not integrable`.
COPULA_NEGATIONS: Final[dict[str, str]] = {
    "is": r"\text{ is not }",
    "are": r"\text{ are not }",
}
COPULA_NEGATION: Final = Place("a negated copula phrase", frozenset({"¬"}) | _PARENTHESES, "", "")
# `¬ ∃ x, φ` prints "there is no x such that φ": the place accounts for `¬`, `∃` and grouping parens,
# and the comma is accounted for by `SUCH_THAT_TEX`.
SUCH_THAT_TEX: Final = r"\text{ such that }"
NEGATED_EXISTENTIAL: Final = Place("a negated existential", frozenset({"¬", "∃"}) | _PARENTHESES,
                                   r"\text{there is no }", "")
NEGATED_EXISTENTIAL_OF_SEVERAL: Final = Place("a negated existential over several variables",
                                              frozenset({"¬", "∃"}) | _PARENTHESES, r"\text{there are no }", "")
# `∃ x, φ` prints "there is x such that φ", `∃ x y, φ` "there exist x, y such that φ", and `∀ x, φ` "for every x, φ".
FOR_ALL_COMMA_TEX: Final = r"\text{, }"
EXISTENTIAL: Final = Place("an existential quantifier", frozenset({"∃"}),
                           r"\text{there is }", "")
EXISTENTIAL_OF_SEVERAL: Final = Place("an existential quantifier over several variables", frozenset({"∃"}),
                                      r"\text{there exist }", "")
UNIVERSAL: Final = Place("a universal quantifier", frozenset({"∀"}),
                         r"\text{for every }", "")
# Inside a quantifier or set-builder, a typed binder `x : T` prints `x ∈ T`. A function type keeps its colon,
# `f : ℕ → ℕ`. The parentheses of a binder `(x y : T)` drop, as do those around a type that is one name, and the
# library's names of the number sets print in the type as those sets, never `Nat`.
TYPED_BINDER_IN_TEX: Final = LOGIC_TEX["∈"]
TYPED_BINDER: Final = Place("a typed binder", _PARENTHESES, "", "")
BINDER: Final = Place("a binder", _PARENTHESES, "", "")
BINDER_TYPE: Final = Place("the type of a bound variable", _PARENTHESES, "", "")
# `¬ (P ∨ Q)` prints "neither P nor Q": the place accounts for `¬` and grouping parens,
# and each `∨` sign is accounted for by `NOR_TEX` / `COMMA_NOR_TEX`.
NOR_TEX: Final = r"\text{ nor }"
COMMA_NOR_TEX: Final = r"\text{, nor }"
NEITHER_NOR: Final = Place("a negated disjunction", frozenset({"¬"}) | _PARENTHESES,
                           r"\text{neither }", "")
# Any other negation (non-copular word phrases like `¬ (g sends S to T)`, compounds,
# already-slashed relations, atomic predicates, `¬∀`, …) prints "it is not the case that φ".
NOT_THE_CASE: Final = Place("a prose negation", frozenset({"¬"}) | _PARENTHESES,
                            r"\text{it is not the case that }", "")
# What the typesetter adds for no written sign: the parentheses around a claim, a body or a base, the script that a mark
# such as `⁻¹` stands in, and the comma between two bound variables.
ADDED_PARENTHESES: Final = Place("parentheses that nobody typed", frozenset(), "( ", " )")
MARK: Final = Place("a raised mark", frozenset(), "^{", "}")
NEXT_VARIABLE: Final = Place("one more bound variable", frozenset(), r"\text{, } ", "")
_PLACES: Final = {place.name: place for place in (
    RAISED, POWER_OF_A_FIELD, LOWERED, IMAGE, RANGE, NEXT_ROW, LOWER_LIMIT, UPPER_LIMIT, DIFFERENTIAL, SIDE_OF_A_BAR,
    BOTH_AND, EITHER_OR, IMPLICATION, SLASHED_RELATION, COPULA_NEGATION, NEGATED_EXISTENTIAL,
    NEGATED_EXISTENTIAL_OF_SEVERAL, EXISTENTIAL, EXISTENTIAL_OF_SEVERAL, UNIVERSAL, TYPED_BINDER, BINDER, BINDER_TYPE,
    NEITHER_NOR, NOT_THE_CASE, ADDED_PARENTHESES, MARK, NEXT_VARIABLE)}

# What the signs of a run print (`_run_words`). The right half of a divided `↔` begins with its words.
LIST_COMMA_TEX: Final = r"\text{, }"
CONNECTIVE_TEX: Final[dict[str, str]] = {
    "∧": r"\text{ and }",
    "∨": r"\text{ or }",
    "↔": r"\text{ if and only if }",
}
COMMA_CONNECTIVE_TEX: Final[dict[str, str]] = {"∧": r"\text{, and }", "∨": r"\text{, or }"}
LEADING_IFF_TEX: Final = r"\text{if and only if }"


@dataclass(frozen=True)
class Worded:
    """A row of `WORDS`: the words that one sign of a place may print, each time the sign and a TeX for it, and what the
    check says of any other TeX."""
    prints: frozenset[tuple[str, str]]
    fault: str


# The one table from each written sign that stands directly in a place to the words that it prints there. The place
# opens with the words of the signs that it stands for.
WORDS: Final[dict[str, Worded]] = {place.name: Worded(frozenset(prints.items()), fault) for place, prints, fault in (
    (IMPLICATION, {"→": THEN_TEX}, "implication did not emit ', then ' for its arrow"),
    (SLASHED_RELATION, SLASHED_RELATIONS, "negation did not slash its relation"),
    (COPULA_NEGATION, COPULA_NEGATIONS, "negation did not insert 'not' after its copula"),
    *((place, {",": SUCH_THAT_TEX}, f"{kind} did not emit 'such that' for its comma") for place, kind in (
        (NEGATED_EXISTENTIAL, "negated existential"), (NEGATED_EXISTENTIAL_OF_SEVERAL, "negated existential"),
        (EXISTENTIAL, "existential quantifier"), (EXISTENTIAL_OF_SEVERAL, "existential quantifier"))),
    (UNIVERSAL, {",": FOR_ALL_COMMA_TEX}, "universal quantifier did not emit a prose comma"),
    (TYPED_BINDER, {":": TYPED_BINDER_IN_TEX}, "typed binder did not emit '∈' for its colon"))}
# The places that bracket a run: its sign, and what the check says of any words but the run's own (`_run_words`).
_BRACKETS: Final = {
    NEITHER_NOR.name: ("∨", "negated disjunction did not emit 'nor' for its disjunction sign"),
    BOTH_AND.name: ("∧", "bracketed conjunction did not emit 'and'"),
    EITHER_OR.name: ("∨", "bracketed disjunction did not emit 'or'")}


@dataclass(frozen=True)
class Emission:
    """What written leaves contributed: one leaf's own TeX, or a notation rule's TeX for all the leaves
    it matched (`rule` names it)."""
    leaves: tuple[ByteSpan, ...]
    tex: str
    rule: str | None = None


@dataclass(frozen=True)
class Placed:
    """A place that stands for written signs, and what was set in it. A side of a fraction that was typed
    without parentheses stands for no sign, and still says where the side ends."""
    place: Place
    signs: tuple[ByteSpan, ...]
    held: tuple[Emission | Placed, ...]


class DroppedToken(ValueError):
    """A written leaf has no contribution to the rendered formula, a second one, or one that is not its own."""

    def __init__(self, span: ByteSpan, written: str, reason: str) -> None:
        super().__init__(f"{reason}: {written!r} at bytes {span.start}-{span.stop}")
        self.span = span
        self.written = written
        self.reason = reason


ProsePieceKind = Literal["plain", "defined", "iff"]


@dataclass(frozen=True)
class ProsePiece:
    """One accounted slice of a statement/definition `ProseInline`:
    - `plain`: unchanged written prose;
    - `defined`: the new words of a property definition inside a block headed Definition (set in italics);
    - `iff`: a written `iff` or `if and only if`, printed as `if` only for a Definition's own iff inside
      a block headed Definition and `if and only if` everywhere else."""
    span: ByteSpan
    kind: ProsePieceKind
    text: str


_IFF_WRITTEN: Final = re.compile(r"^(?:iff|if\s+and\s+only\s+if)$")


def check_prose_iff(
    span: ByteSpan,
    raw: bytes,
    pieces: Sequence[ProsePiece],
    rendered: str,
    *,
    allow_definition_if: bool,
    italic_open: str,
    italic_close: str,
    escape: Callable[[str], str],
) -> None:
    """Verify that `pieces` partition `span` once in byte order, that defined-word italics and `"if"`
    appear only when `allow_definition_if` holds (at most one `"if"`), and that each piece's rendered
    text appears in `rendered` in order."""
    at = span.start
    cursor = 0
    if_count = 0
    for piece in pieces:
        if piece.span.start != at or piece.span.stop <= piece.span.start or piece.span.stop > span.stop:
            bad = ByteSpan(min(at, span.stop), max(at, min(piece.span.stop, span.stop)))
            written = raw[bad.start:bad.stop].decode("utf-8", errors="replace")
            raise DroppedToken(bad, written, "prose iff pieces do not partition span in order")
        written = raw[piece.span.start:piece.span.stop].decode("utf-8")
        if piece.kind == "plain":
            if piece.text != written:
                raise DroppedToken(piece.span, written, "plain prose piece altered written text")
            expected = escape(written)
        elif piece.kind == "defined":
            if not allow_definition_if:
                raise DroppedToken(piece.span, written, "defined-word italics outside a Definition block")
            if piece.text != written or not written.strip():
                raise DroppedToken(piece.span, written, "defined-word piece altered or empty")
            expected = italic_open + escape(written) + italic_close
        else:
            if not _IFF_WRITTEN.fullmatch(written):
                raise DroppedToken(piece.span, written, "non-iff text rewritten as iff")
            if piece.text == "if":
                if not allow_definition_if:
                    raise DroppedToken(piece.span, written, "definition 'if' printed outside a Definition block")
                if_count += 1
                if if_count > 1:
                    raise DroppedToken(piece.span, written, "more than one definition 'if' in one prose span")
            elif piece.text != "if and only if":
                raise DroppedToken(piece.span, written, f"unexpected iff wording {piece.text!r}")
            expected = escape(piece.text)
        found = rendered.find(expected, cursor)
        if found < 0:
            raise DroppedToken(piece.span, written, f"prose piece {expected!r} missing from rendered output")
        cursor = found + len(expected)
        at = piece.span.stop
    if at != span.stop:
        tail = ByteSpan(at, span.stop)
        raise DroppedToken(tail, raw[at:span.stop].decode("utf-8"), "dropped prose bytes")


def is_trivia(node: FormulaNode) -> TypeGuard[WhitespaceNode | CommentNode]:
    return isinstance(node, (WhitespaceNode, CommentNode))


def significant(node: CompoundNode) -> list[FormulaNode]:
    """The children of `node` that are not blanks or comments."""
    return [child for child in node.children if not is_trivia(child)]


def writes(node: FormulaNode, raw: bytes, *signs: str) -> TypeGuard[SymbolNode]:
    """Whether `node` is a sign, one of `signs`."""
    return isinstance(node, SymbolNode) and raw[node.span.start:node.span.stop].decode("utf-8") in signs


def _accounted(emitted: Sequence[Emission | Placed]) -> Iterator[tuple[ByteSpan, Place | None]]:
    """Each leaf that `emitted` accounts for, with the place that stands for it, if one does."""
    for item in emitted:
        if isinstance(item, Emission):
            yield from ((span, None) for span in item.leaves)
        else:
            yield from ((span, item.place) for span in item.signs)
            yield from _accounted(item.held)


def _contributions(emitted: Sequence[Emission | Placed]) -> Iterator[tuple[ByteSpan, str]]:
    """The TeX that `emitted` says was written, in order, each piece with a leaf it is for."""
    for item in emitted:
        if isinstance(item, Emission):
            yield item.leaves[0], item.tex
        else:
            first, _ = next(_accounted((item,)))
            if item.place.opens:
                yield first, item.place.opens
            yield from _contributions(item.held)
            if item.place.closes:
                yield first, item.place.closes


def _emissions(emitted: Sequence[Emission | Placed]) -> Iterator[Emission]:
    for item in emitted:
        if isinstance(item, Emission):
            yield item
        else:
            yield from _emissions(item.held)


def _places(emitted: Sequence[Emission | Placed]) -> Iterator[Placed]:
    for item in emitted:
        if isinstance(item, Placed):
            yield item
            yield from _places(item.held)


def only_groups(node: FormulaNode, raw: bytes) -> TypeGuard[CompoundNode]:
    """Whether `node` is a term in parentheses (`Lean.Parser.Term.paren`) that only group it. A tuple and an ascription
    are nodes of other kinds, and the parentheses around `· + 1` make a function of it."""
    return isinstance(node, CompoundNode) and node.node_kind == "paren" and not any(
        _makes_function(child, raw) for child in node.children[1:-1])


def _makes_function(node: FormulaNode, raw: bytes) -> bool:
    """Whether the parentheses around `node` make a function of it, as they do of `· + 1`. A dot inside parentheses of
    its own is theirs, as Lean reads it, and the dot of `.zero` is part of a name."""
    match node:
        case CompoundNode(node_kind="group", children=(dot, IdentNode())) if writes(dot, raw, "."):
            return False
        case CompoundNode(children=children):
            return not writes(children[0], raw, "(") and any(_makes_function(child, raw) for child in children)
    return writes(node, raw, "·", ".")


def _grouping_pairs(node: FormulaNode, raw: bytes) -> Iterator[tuple[int, int]]:
    """Where each pair of parentheses of `node` that only groups begins and ends, in bytes. A notation whose token
    ends in a caret and a parenthesis, `e^(u)`, has such a pair around its last term."""
    if not isinstance(node, CompoundNode):
        return
    if only_groups(node, raw):
        yield node.children[0].span.start, node.children[-1].span.start
    if node.node_kind == "quant" and writes(node.children[0], raw, "∀", "∃"):
        comma = next((k for k, child in enumerate(node.children) if writes(child, raw, ",")), len(node.children))
        yield from _binder_pairs(node.children[1:comma], raw)
    match significant(node):
        case [*_, SymbolNode(span), _, closing] if raw[span.start:span.stop].endswith(b"^(") \
                and writes(closing, raw, ")"):
            yield span.stop - 1, closing.span.start
    for child in node.children:
        yield from _grouping_pairs(child, raw)


def number_set(node: FormulaNode) -> str | None:
    """The number set that the name `node` is in the type of a bound variable, if it is known to be one."""
    return NUMBER_SETS.get(node.name) if isinstance(node, IdentNode) and node.library else None


def is_bound_name(node: FormulaNode, raw: bytes) -> bool:
    return isinstance(node, IdentNode) or writes(node, raw, "_")


def binder_pieces(nodes: Sequence[FormulaNode], raw: bytes,
                  whole: Collection[ByteSpan] = ()) -> tuple[FormulaNode, ...]:
    """The pieces of a binder side by side, out of the groups that only hold several of them, or a comment: the checker
    writes `x y : T` as `[[x y] [: T]]`. What begins with a sign, `(x : T)`, `: T` or `< n`, is one piece, and so are
    the type after a colon and a group in `whole`, which a rule of notation sets."""
    pieces: list[FormulaNode] = []
    for place, node in enumerate(nodes):
        if writes(node, raw, ":"):
            return (*pieces, *nodes[place:])
        if isinstance(node, CompoundNode) and node.node_kind == "group" and node.span not in whole and (
                not (held := significant(node)) or not isinstance(held[0], SymbolNode) or is_bound_name(held[0], raw)):
            pieces.extend(binder_pieces(node.children, raw, whole))
        else:
            pieces.append(node)
    return tuple(pieces)


def is_binder_in_brackets(node: FormulaNode, raw: bytes) -> TypeGuard[CompoundNode]:
    """Whether `node`, a piece of a binder, is a binder in brackets of its own: `(x : T)`, `{x : T}`, `⦃x : T⦄` or
    `[Add T]`. The tuple `(x, y)` is none."""
    if not isinstance(node, CompoundNode) or node.node_kind != "group":
        return False
    match significant(node):
        case [opening, _, *_, closing]:
            return any(writes(opening, raw, left) and writes(closing, raw, right) for left, right in _BINDER_BRACKETS) \
                and not any(writes(piece, raw, ",") for piece in binder_pieces(node.children, raw))
    return False


_BINDER_BRACKETS: Final = (("(", ")"), ("{", "}"), ("⦃", "⦄"), ("[", "]"))


def _binder_pairs(nodes: Sequence[FormulaNode], raw: bytes) -> Iterator[tuple[int, int]]:
    """Where the parentheses of each binder `(x : T)` among a quantifier's binders `nodes` begin and end."""
    for piece in binder_pieces(nodes, raw):
        if is_binder_in_brackets(piece, raw):
            opening, *_, closing = significant(piece)
            if writes(opening, raw, "("):
                yield opening.span.start, closing.span.start


def binder_groups(nodes: Sequence[FormulaNode], raw: bytes,
                  whole: Collection[ByteSpan] = ()) -> Iterator[tuple[FormulaNode, ...]]:
    """What the binder `nodes` of a quantifier bind: the names that share a type together with it, as `x y : T`, and a
    name without a type by itself. A binder in brackets shares nothing with the names before it, and is a group without
    them if they are parentheses."""
    def shared(pieces: Sequence[FormulaNode]) -> Iterator[tuple[FormulaNode, ...]]:
        if all(is_bound_name(piece, raw) for piece in pieces):
            yield from ((name,) for name in pieces)
        else:
            yield tuple(pieces)

    group: list[FormulaNode] = []
    for piece in binder_pieces(nodes, raw, whole):
        if piece.span not in whole and is_binder_in_brackets(piece, raw):
            yield from shared(group)
            group = []
            opening, *inside, _ = significant(piece)
            yield from binder_groups(inside, raw, whole) if writes(opening, raw, "(") else ((piece,),)
        elif not is_trivia(piece):
            group.append(piece)
    yield from shared(group)


def only_names(node: FormulaNode, raw: bytes, whole: Collection[ByteSpan] = ()) -> bool:
    """Whether `node`, a piece of a binder, is a name or names in parentheses, `(x y)`, without a type."""
    return all(len(group) == 1 and is_bound_name(group[0], raw) for group in binder_groups((node,), raw, whole))


def next_variables(nodes: Sequence[FormulaNode], raw: bytes) -> Iterator[int]:
    """Where each bound name, or binder in brackets, of the binder `nodes` begins that stands right after another."""
    after = False
    for piece in binder_pieces(nodes, raw):
        if is_trivia(piece):
            continue
        variable = is_bound_name(piece, raw)
        if is_binder_in_brackets(piece, raw):
            yield from next_variables(significant(piece)[1:-1], raw)
            variable = True
        if after and variable:
            yield piece.span.start
        after = variable


def binds_several(nodes: Sequence[FormulaNode], raw: bytes) -> bool:
    """Whether the binder `nodes` has more than one variable."""
    return next(next_variables(nodes, raw), None) is not None


def _binders(node: FormulaNode, raw: bytes) -> dict[int, tuple[FormulaNode, ...]]:
    """What each `∀`, `∃` and set `{x : T | P}` in `node` binds, by where its first sign begins."""
    found: dict[int, tuple[FormulaNode, ...]] = {}
    ends: tuple[str, ...]
    for part in compounds(node):
        match part.node_kind, significant(part):
            case "quant", [sign, *rest] if writes(sign, raw, "∀", "∃"):
                ends = (",",)
            case "setBuilder", [sign, *rest]:
                ends = ("|", "//")
            case _:
                continue
        stop = next((k for k, child in enumerate(rest) if writes(child, raw, *ends)), len(rest))
        found[sign.span.start] = tuple(rest[:stop])
    return found


def _types(nodes: Sequence[FormulaNode], raw: bytes) -> Iterator[FormulaNode]:
    """The type `T` of each binder `x y : T` among `nodes`."""
    pieces = [piece for piece in binder_pieces(nodes, raw) if not is_trivia(piece)]
    yield from (type_ for colon, type_ in zip(pieces, pieces[1:]) if writes(colon, raw, ":"))
    for piece in pieces:
        if is_binder_in_brackets(piece, raw):
            yield from _types(significant(piece)[1:-1], raw)
        elif isinstance(piece, CompoundNode):
            match significant(piece):
                case [colon, type_] if writes(colon, raw, ":"):
                    yield type_


def compounds(node: FormulaNode) -> Iterator[CompoundNode]:
    """`node` and what stands in it, but for the leaves."""
    if isinstance(node, CompoundNode):
        yield node
        for child in node.children:
            yield from compounds(child)


_Extent = tuple[int, int]  # where the first and the last leaf of a term begin, its comments aside


def _extent(node: FormulaNode) -> _Extent | None:
    """Where `node` stands."""
    written = [leaf.span.start for leaf in formula_leaves(node) if not isinstance(leaf, CommentNode)]
    return (written[0], written[-1]) if written else None


@dataclass(frozen=True)
class _Run:
    """A run of one connective, as `P ∨ Q ∨ R`, or an `↔`: where it stands, and its signs, each with where the part
    before it stands. No part stands before an `↔` that begins half of a divided formula."""
    sign: str
    extent: _Extent
    signs: tuple[tuple[ByteSpan, _Extent | None], ...]


def _run_pieces(node: FormulaNode, raw: bytes, sign: str) -> Iterator[FormulaNode]:
    """The parts and the signs of a run of `sign`, in order. What stands in parentheses is a part."""
    if isinstance(node, CompoundNode) and node.node_kind == "infix" and node.op == sign:
        for child in significant(node):
            yield from _run_pieces(child, raw, sign)
    else:
        yield node


def _runs(node: FormulaNode, raw: bytes, within: str | None = None) -> Iterator[_Run]:
    """Each run in `node`, but for the rest of a run `within` which it stands."""
    if not isinstance(node, CompoundNode):
        return
    op = node.op if node.node_kind == "infix" and node.op in ("∧", "∨") else None
    if (extent := _extent(node)) is not None:
        if op is not None and op != within:
            pieces = list(_run_pieces(node, raw, op))
            yield _Run(op, extent, tuple((sign.span, _extent(before)) for before, sign in zip(pieces, pieces[1:])
                                         if writes(sign, raw, op)))
        match significant(node):
            case [left, sign, _] if writes(sign, raw, "↔"):
                yield _Run("↔", extent, ((sign.span, _extent(left)),))
            case [sign, _] if writes(sign, raw, "↔"):
                yield _Run("↔", extent, ((sign.span, None),))
    for child in node.children:
        yield from _runs(child, raw, op)


def _run_words(signs: Sequence[str], place: str | None, *, leads: bool, comma: bool) -> list[str]:
    """What `signs`, those of one run, print, each in its turn, in the `place` that brackets it: "P, Q and R",
    "both P and Q", "neither P, nor Q, nor R". An `↔` that `leads` begins half of a divided formula. With `comma` one
    stands before the last word."""
    if signs[-1] == "↔":
        return [LEADING_IFF_TEX if leads else CONNECTIVE_TEX["↔"]]
    if place == NEITHER_NOR.name:
        return [COMMA_NOR_TEX if comma or len(signs) > 1 else NOR_TEX for _ in signs]
    return [*(LIST_COMMA_TEX for _ in signs[1:]), (COMMA_CONNECTIVE_TEX if comma else CONNECTIVE_TEX)[signs[-1]]]


def _check_words(node: FormulaNode, raw: bytes, emitted: Sequence[Emission | Placed],
                 comments: frozenset[int]) -> None:
    """Of each place with a row of `WORDS`, one sign that stands directly in it prints by that row. The signs of a run
    print its words (`_run_words`) or, where no place brackets it, each as itself. Any other leaf prints as itself. What
    a rule of notation set is its author's to say."""
    def written(span: ByteSpan) -> str:
        return raw[span.start:span.stop].decode("utf-8")

    def extent(items: Sequence[Emission | Placed]) -> _Extent | None:
        """Where the leaves that `items` account for stand."""
        at = [span.start for span, _ in _accounted(items) if span.start not in comments]
        return (min(at), max(at)) if at else None

    def fault(placed: Placed, reason: str) -> DroppedToken:
        first = next(_accounted((placed,)))[0]
        return DroppedToken(first, written(first), reason)

    leaves = {leaf.span: leaf for leaf in formula_leaves(node)}
    types = {_extent(type_) for binder in _binders(node, raw).values() for type_ in _types(binder, raw)}
    printed = {item.leaves[0]: item.tex for item in _emissions(emitted) if item.rule is None}
    runs = {run.extent: run for run in _runs(node, raw)}
    joined = {at: [(span, before) for span, before in run.signs if span in printed] for at, run in runs.items()}
    bracketed: dict[_Extent, str] = {}  # the place that brackets a run, by where the run stands
    pairs: set[_Extent | None] = set()  # where "both … and …" and "either … or …" stand, and what they replace
    in_words: set[ByteSpan] = set()
    for placed in _places(emitted):
        name = placed.place.name
        held = extent(placed.held)
        if name in _BRACKETS:
            sign, reason = _BRACKETS[name]
            # What the place holds is no run, or a part of one, or another place brackets it already.
            if held is None or held not in runs or held in bracketed or runs[held].sign != sign \
                    or name != NEITHER_NOR.name and len(joined[held]) != 1:
                raise fault(placed, reason)
            bracketed[held] = name
            if name != NEITHER_NOR.name:
                pairs.add(extent((placed,)))
        elif name == MARK.name:
            for item in placed.held:
                if not isinstance(item, Emission) or WRITTEN_SCRIPTS.get(written(item.leaves[0])) != item.tex:
                    raise fault(placed, "no mark that stands raised")
                in_words.add(item.leaves[0])
        elif (row := WORDS.get(name)) is not None:
            worded = [item for item in placed.held
                      if isinstance(item, Emission) and (written(item.leaves[0]), item.tex) in row.prints]
            if len(worded) != 1:
                raise fault(placed, row.fault)
            in_words.add(worded[0].leaves[0])
        elif name == BINDER_TYPE.name:
            if extent((placed,)) not in types:
                raise fault(placed, "no type of a bound variable")
            for item in _emissions(placed.held):
                span = item.leaves[0]
                if item.rule is None and span in leaves and (set_tex := number_set(leaves[span])) is not None:
                    if item.tex != set_tex:
                        raise DroppedToken(span, written(span), f"the type of a variable did not print as {set_tex!r}")
                    in_words.add(span)
    arrows = {_extent(part): sign.span for part in compounds(node) for sign in significant(part)[1:2]
              if writes(sign, raw, "→")}
    for placed in _places(emitted):
        if placed.place.name == NOT_THE_CASE.name and len(placed.signs) > 1 and (
                (held := extent(placed.held)) in runs and held not in bracketed
                or arrows.get(held) in printed.keys() - in_words):
            raise fault(placed, "negation dropped the parentheses of a run that no words bracket")

    def shows_itself(span: ByteSpan) -> bool:
        # A piece of a leaf, as the `e` of `e^(`, is a sign of its own.
        leaf = leaves.get(span, SymbolNode(span, "other", None))
        return tex_tokens(printed[span]) == tex_tokens(leaf_tex(leaf, raw, script=False))

    for at, signs in joined.items():
        place = bracketed.get(at)
        if place is None and all(shows_itself(span) for span, _ in signs):
            continue
        _, before = signs[-1]
        words = _run_words([written(span) for span, _ in signs], place, leads=before is None, comma=before in pairs)
        for (span, _), word in zip(signs, words, strict=True):
            if printed[span] != word:
                raise DroppedToken(span, written(span),
                                   "connective did not emit its word" if place is None else _BRACKETS[place][1])
            in_words.add(span)
    bars = {significant(part)[1].span for part in compounds(node) if part.node_kind == "div"}
    for span, tex in printed.items():
        if span not in in_words and not shows_itself(span) and not (tex == r"\frac" and span in bars):
            raise DroppedToken(span, written(span), f"no row lets it print {tex!r}")


def _check_binders(node: FormulaNode, raw: bytes, emitted: Sequence[Emission | Placed]) -> None:
    """A comma that nobody typed stands only before a bound variable that follows another, and before each such variable
    of a quantifier in words. "There exist" and "there are" are said of several variables, "there is" of one."""
    def written(span: ByteSpan) -> str:
        return raw[span.start:span.stop].decode("utf-8")

    after = {sign: frozenset(next_variables(binder, raw)) for sign, binder in _binders(node, raw).items()}
    commas = {span.start: span for placed in _places(emitted) if placed.place == NEXT_VARIABLE
              for span, _ in [next(_accounted((placed,)))]}
    by_a_rule = {span.start for item in _emissions(emitted) if item.rule is not None for span in item.leaves}
    for span in commas.values():
        if not any(span.start in variables for variables in after.values()):
            raise DroppedToken(span, written(span), "no bound variable that follows another")
    for placed in _places(emitted):
        for sign in placed.signs:
            variables = after.get(sign.start, frozenset())
            if missing := variables - commas.keys() - by_a_rule:
                span = next(leaf.span for leaf in formula_leaves(node) if leaf.span.start == min(missing))
                raise DroppedToken(span, written(span), "no comma between two bound variables")
            if placed.place in (EXISTENTIAL, NEGATED_EXISTENTIAL) and variables \
                    or placed.place in (EXISTENTIAL_OF_SEVERAL, NEGATED_EXISTENTIAL_OF_SEVERAL) \
                    and written(sign) == "∃" and not variables:
                raise DroppedToken(sign, written(sign), "one variable takes 'is', and several 'exist' or 'are'")


def check_tokens(node: FormulaNode, raw: bytes, emitted: Sequence[Emission | Placed], tex: str) -> None:
    """Every non-whitespace leaf of `node` accounted for once, whole or in pieces that cover it (`e^(` as its
    e, its caret and its parenthesis), a sign by its place only if the place's row has it, a parenthesis only
    as one of a pair that groups all that stands in the place but its comments and does no more, each leaf
    printed by its row of `WORDS` or as itself, what the typesetter adds only where it may, and `tex` just the
    contributions' visible atoms in emission order."""
    def written(span: ByteSpan) -> str:
        return raw[span.start:span.stop].decode("utf-8")

    pieces: dict[int, list[ByteSpan]] = {}
    for span, place in _accounted(emitted):
        pieces.setdefault(span.start, []).append(span)
        if place is not None and written(span) not in place.signs:
            raise DroppedToken(span, written(span), f"no sign of the place {place.name!r}")
    for leaf in formula_leaves(node):
        at = leaf.span.start
        while at < leaf.span.stop:
            here = pieces.pop(at, [])
            if not here:
                raise DroppedToken(ByteSpan(at, leaf.span.stop), written(ByteSpan(at, leaf.span.stop)), "dropped token")
            if len(here) > 1:
                raise DroppedToken(here[0], written(here[0]), "token emitted twice")
            at = here[0].stop
        if at > leaf.span.stop:
            raise DroppedToken(here[0], written(here[0]), "emission for no written leaf")
    if pieces:
        span = next(iter(pieces.values()))[0]
        raise DroppedToken(span, written(span), "emission for no written leaf")
    pairs = tuple(_grouping_pairs(node, raw))
    comments = frozenset(leaf.span.start for leaf in formula_leaves(node) if isinstance(leaf, CommentNode))
    for placed in _places(emitted):
        place, accounted = placed.place, next(_accounted((placed,)), None)
        if accounted is None:
            raise DroppedToken(node.span, written(node.span), f"the place {place.name!r} holds nothing")
        first, _ = accounted
        signs = {span.start for span in placed.signs}
        held = {span.start for span, _ in _accounted(placed.held)} - comments
        around = {at for start, stop in pairs if {start, stop} <= signs and all(start < k < stop for k in held)
                  for at in (start, stop)}
        for span in placed.signs:
            if written(span) in _PARENTHESES and span.start not in around:
                raise DroppedToken(span, written(span), f"no pair that only groups all of the place {place.name!r}")
        if place != (row := _PLACES[place.name]):
            words = re.sub(r"\\text\{([^}]*)\}", r"\1", row.opens).strip()
            raise DroppedToken(first, written(first), f"{place.name} did not emit {words!r}")
        if place.signs - _PARENTHESES and not signs - around:
            raise DroppedToken(first, written(first), f"the place {place.name!r} stands for no sign")
        by_a_rule = any(item.rule is not None for item in _emissions(placed.held))
        if place == ADDED_PARENTHESES and not (len(held) == 1 and by_a_rule) and not any(
                held == {leaf.span.start for leaf in formula_leaves(part)} - comments for part in compounds(node)):
            raise DroppedToken(first, written(first), "the added parentheses do not hold one whole term")
        logic = sorted(sign for sign in map(written, placed.signs) if sign in LOGIC_TEX)
        if logic != sorted(place.signs & LOGIC_TEX.keys()):
            raise DroppedToken(first, written(first),
                               f"{place.name} stands for {logic}, not for one of each of its signs")
    _check_words(node, raw, emitted, comments)
    _check_binders(node, raw, emitted)
    atoms = iter(_atoms_and_group_ends(tex))
    for span, contribution in _contributions(emitted):
        visible = _atoms_and_group_ends(contribution)
        if not visible:
            raise DroppedToken(span, written(span), "token typeset as nothing")
        for atom in visible:
            if (found := next(atoms, None)) != atom:
                raise DroppedToken(span, written(span), f"the TeX has {found!r} where {contribution!r} should stand")
    if (extra := next(atoms, None)) is not None:
        raise DroppedToken(node.span, written(node.span), f"the TeX has {extra!r} at its end, for no written sign")


def tex_tokens(tex: str) -> list[str]:
    """Visible glyph/layout atoms in the renderer's TeX vocabulary.

    Grouping, font selection and spacing do not account for a source token. Hidden
    arguments are skipped altogether: neither a phantom nor a kern's unit can lend
    a missing identifier a letter. Fractions and scripts keep their layout atoms.
    """
    return [atom for atom in _atoms_and_group_ends(tex) if atom not in ("{", "}")]


# What a brace opens, by what stands before it. After the top of a fraction comes its bottom.
_GROUPS: Final = {"^": "script", "_": "script", r"\frac": "top", "top": "bottom"}


def _atoms_and_group_ends(tex: str) -> list[str]:
    """The visible atoms, and the braces around each script and each side of a fraction: what stands after
    them is not raised or lowered, and not above or below the bar. The two halves of such a pair may come
    alone, as a place's marks."""
    atoms = re.findall(r"\\[A-Za-z]+|\\.|[^\s]", tex)
    visible: list[str] = []
    groups: list[str | None] = []  # for each open brace, what it opens, if its ends count
    before = ""  # the atom before this one, or the group that ended there
    index = 0
    while index < len(atoms):
        atom = atoms[index]
        index += 1
        previous, before = before, atom
        if atom == "{":
            groups.append(_GROUPS.get(previous))
            if groups[-1] is not None or index == len(atoms):
                visible.append(atom)
        elif atom == "}":
            group = groups.pop() if groups else "script"
            if group is not None:
                visible.append(atom)
                before = group
        elif atom in _HIDDEN_ARGUMENT:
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
    r"\phantom", r"\hphantom", r"\vphantom",
    r"\hspace", r"\vspace", r"\mspace",
})
_DIMENSION_COMMANDS = frozenset({r"\kern", r"\mkern", r"\hskip", r"\mskip"})
_DELIMITER_SIZE = frozenset({r"\left", r"\right", r"\middle", r"\big", r"\Big",
                             r"\bigg", r"\Bigg", r"\bigl", r"\bigr", r"\Bigl", r"\Bigr"})
_INVISIBLE = frozenset({
    r"\,", r"\!", r"\;", r"\:", r"\ ", r"\quad", r"\qquad",
    r"\enspace", r"\thinspace", r"\negthinspace", r"\allowbreak", r"\nobreak",
    r"\artanobreak", r"\artabreak", r"\artabreakbetween",
    r"\artabreakinside", r"\artabreakname",
    r"\mathrm", r"\mathit", r"\mathbf", r"\mathsf", r"\mathtt", r"\mathbb",
    r"\mathcal", r"\mathfrak", r"\text", r"\texttt", r"\textrm", r"\textsf",
    r"\textit", r"\textbf", r"\operatorname", r"\artaname", r"\artacomment",
    r"\mathord", r"\mathop", r"\mathbin", r"\mathrel", r"\mathopen", r"\mathclose",
    r"\mathpunct", r"\mathinner", r"\limits", r"\nolimits", r"\substack",
    r"\displaystyle", r"\textstyle", r"\scriptstyle", r"\scriptscriptstyle",
})
