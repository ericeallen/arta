"""What a sentence says around each of its formulas.

A formula whose logic prints in words may seem to go on with the words of its sentence: `p → q and r`, two claims, would
be "if p, then q and r". `around` finds what stands beside each formula of a sentence, and `source_math.formula_tex`
keeps the signs of one that would go on. Nothing here looks into a formula.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import re
from typing import Final

from render.document import CommentDelimInline, CommentInline, FormulaInline, Inline, ProseInline, WhitespaceInline


@dataclass(frozen=True)
class Beside:
    """What stands beside a formula: whether its sentence `goes_on` after it with "and", "or" or a comma to something
    else that it names, and whether one of the three has `joined` the formula to such a thing, before it or after."""
    goes_on: bool
    joined: bool


ALONE: Final = Beside(goes_on=False, joined=False)
# What a sentence says of its own claim: the claim's name, what the claim uses, its reason, its ending. An "and since"
# begins the reason of another claim.
_SAID_OF_IT: Final = r"(?:(?:,\s*)?(?:and\s+)?(?:call|using|as\s+(?:desired|required|claimed)|completing|proving" \
                     r"|a\s+contradiction|which\s+contradicts|contradicting)|,\s*since)\b"
# Its author's next act. Without the comma, "and we have r" may seem to be part of the claim before it.
_NEXT_ACT: Final = r",\s*(?:and\s+)?(?:we|let|define|suppose|assume|choose|take)\b"
_GOES_ON: Final = re.compile(rf"\s*(?!{_SAID_OF_IT}|{_NEXT_ACT})(?:,|and\b|or\b)")
_JOINS: Final = re.compile(r"\s*(?:,|(?:,\s*)?(?:and|or)\b)\s*")
_ENDS: Final = re.compile(r"[.;:?!](?:\s|$)")
# The first words of a clause that the next comma ends. That comma joins nothing.
_CLAUSE: Final = re.compile(r"\b(?:because|since|for\s+(?:all|any|each|every))\b[^,.;:]*$", re.IGNORECASE)


def around(inlines: Sequence[Inline], raw: bytes) -> tuple[Beside, ...]:
    """What stands beside each of `inlines`, which make a sentence or a remark of the text `raw`. A remark inside a
    sentence is no part of it."""
    named: list[int] = []  # the places of what the sentence names: a formula, a result that it cites, or code
    said = [""]  # the words before each of them, and after the last one
    for place, inline in enumerate(inlines):
        if isinstance(inline, (ProseInline, WhitespaceInline)):
            said[-1] += raw[inline.span.start:inline.span.stop].decode("utf-8")
        elif not isinstance(inline, (CommentInline, CommentDelimInline)):
            named.append(place)
            said.append("")

    def joined(k: int) -> bool:
        """Whether the words before the k-th of `named` join it to the one before."""
        if not 0 < k < len(named) or _JOINS.fullmatch(said[k]) is None:
            return False
        return said[k].strip() != "," or isinstance(inlines[named[k - 1]], FormulaInline) \
            and _CLAUSE.search(" … ".join(said[:k])) is None

    found = [ALONE] * len(inlines)
    for k, place in enumerate(named):
        if isinstance(inlines[place], FormulaInline):
            after = said[k + 1] if k + 1 < len(named) else ""
            goes_on = _GOES_ON.match(after) is not None and _ENDS.search(after) is None
            found[place] = Beside(goes_on, joined(k) or joined(k + 1))
    return tuple(found)
