"""Account for every written leaf of a formula at the typesetter's output boundary.

The rule: every sign that the author typed shows on the page, as itself, as its symbol, or as a place
(`Place`), as `^` shows as a raised one. The checker's formula tree (`render.document.FormulaNode`) names
every written token as a leaf. `source_math.formula_tex` records, as it writes, what each leaf contributed
(`Emission`, `Placed`); `check_tokens` then requires that every leaf but whitespace was accounted for
exactly once and that the contributions appear, in the order written, in the TeX. Nothing here reads Lean
text.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
import re
from dataclasses import dataclass
from typing import Final, TypeGuard

from render.document import (ByteSpan, CommentNode, CompoundNode, FormulaNode, LeafNode, SymbolNode,
                             WhitespaceNode)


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
    """A written leaf has no contribution, or a second one, to the rendered formula."""

    def __init__(self, span: ByteSpan, written: str, reason: str) -> None:
        super().__init__(f"{reason}: {written!r} at bytes {span.start}-{span.stop}")
        self.span = span
        self.written = written
        self.reason = reason


def formula_leaves(node: FormulaNode) -> list[LeafNode]:
    """The written leaves of `node` in order, whitespace excluded."""
    if isinstance(node, CompoundNode):
        return [leaf for child in node.children for leaf in formula_leaves(child)]
    if isinstance(node, WhitespaceNode):
        return []
    return [node]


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
            yield first, item.place.opens
            yield from _contributions(item.held)
            if item.place.closes:
                yield first, item.place.closes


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
    its own is theirs, as Lean reads it."""
    if isinstance(node, CompoundNode):
        return not _is_sign(node.children[0], raw, b"(") and any(_makes_function(child, raw) for child in node.children)
    return _is_sign(node, raw, "·".encode(), b".")


def _is_sign(node: FormulaNode, raw: bytes, *signs: bytes) -> bool:
    return isinstance(node, SymbolNode) and raw[node.span.start:node.span.stop] in signs


def _grouping_pairs(node: FormulaNode, raw: bytes) -> Iterator[tuple[int, int]]:
    """Where each pair of parentheses of `node` that only groups begins and ends, in bytes. A notation whose token
    ends in a caret and a parenthesis, `e^(u)`, has such a pair around its last term."""
    if not isinstance(node, CompoundNode):
        return
    if only_groups(node, raw):
        yield node.children[0].span.start, node.children[-1].span.start
    match [child for child in node.children if not isinstance(child, (WhitespaceNode, CommentNode))]:
        case [*_, SymbolNode(span), _, closing] if raw[span.start:span.stop].endswith(b"^(") and _is_sign(closing, raw, b")"):
            yield span.stop - 1, closing.span.start
    for child in node.children:
        yield from _grouping_pairs(child, raw)


def check_tokens(node: FormulaNode, raw: bytes, emitted: Sequence[Emission | Placed], tex: str) -> None:
    """Every non-whitespace leaf of `node` accounted for once, whole or in pieces that cover it (`e^(` as its
    e, its caret and its parenthesis), a sign by its place only if the place's row has it, a parenthesis only
    as one of a pair that groups all that stands in the place but its comments and does no more, and each
    contribution's visible atoms found in `tex` in emission order."""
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
    comments = {leaf.span.start for leaf in formula_leaves(node) if isinstance(leaf, CommentNode)}
    for placed in _places(emitted):
        signs = {span.start for span in placed.signs}
        held = {span.start for span, _ in _accounted(placed.held)} - comments
        around = {at for start, stop in pairs if {start, stop} <= signs and all(start < k < stop for k in held)
                  for at in (start, stop)}
        for span in placed.signs:
            if written(span) in _PARENTHESES and span.start not in around:
                raise DroppedToken(span, written(span), f"no pair that only groups all of the place {placed.place.name!r}")
    atoms = _atoms_and_group_ends(tex)
    cursor = 0
    for span, contribution in _contributions(emitted):
        visible = _atoms_and_group_ends(contribution)
        if not visible:
            raise DroppedToken(span, written(span), "token typeset as nothing")
        for atom in visible:
            try:
                cursor = atoms.index(atom, cursor) + 1
            except ValueError:
                raise DroppedToken(span, written(span),
                                   f"contribution {contribution!r} missing from the formula's TeX") from None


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
