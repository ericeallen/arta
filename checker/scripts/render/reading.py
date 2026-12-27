"""Read a printed formula back: what stands on the page, all that it can say, and what Lean parsed.

A formula stands in words only where they have exactly one reading and that is the formula (`confirmed`). `printed` is
what a reader sees, by the typesetter's own record, which `token_check` has matched with the page. `readings` are what
it can say by the rules of the pages' words. `meant` is what Lean parsed. The reader knows how each form of words goes,
such as `for every x ∈ S, P`, but not where its parts end. Nothing here reads Lean text.
"""

from __future__ import annotations

import re
from collections.abc import Collection, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import cache, cached_property, reduce
from itertools import islice, pairwise, product
from typing import Final

from render.document import (ByteSpan, CommentNode, CompoundNode, FormulaNode, IdentNode, LeafNode, SymbolNode,
                             formula_leaves)
from render.forms import (BRACKETS, CLOSING_BRACKETS, Form, Replacement, Slot, WORDS_OF_LOGIC, forms, is_word,
                          loose_claims, on_the_line, pieces, range_comma, set_form, words_in)
from render.leaf_tex import SLASHED_RELATIONS
from render.token_check import (COPULA_NEGATIONS, Emission, Placed, binder_groups, compounds, significant, writes)


@dataclass(frozen=True)
class Claim:
    """What a sign of logic says of its parts, or a form of words, whose `sign` is its first word. The parts of `∀` and
    `∃` are what they bind, one for each group of variables that share a type, and the claim after them."""
    sign: str
    parts: tuple[Reading, ...]


@dataclass(frozen=True)
class Thing:
    """A term, by where its leaves stand, and the claims that it holds, as `{x ∈ S | P ∧ Q}` holds one."""
    leaves: frozenset[int]
    holds: frozenset[Claim]


Reading = Claim | Thing
_NOTHING: Final = Thing(frozenset(), frozenset())


def _one_thing(parts: Iterable[Reading], leaves: Iterable[int] = ()) -> Thing:
    """The term that `leaves` and `parts` make."""
    things = [Thing(frozenset(), frozenset({part})) if isinstance(part, Claim) else part for part in parts]
    return Thing(frozenset(leaves).union(*(thing.leaves for thing in things)),
                 frozenset(claim for thing in things for claim in thing.holds))


# What Lean parsed.

@dataclass(frozen=True)
class _Stretch:
    """What stands before a `word` of a form, or at its end: the terms of no slot, of one, or of two that a comma of the
    form parts, as x ∈ S and P in `for every x ∈ S, P`."""
    slots: tuple[tuple[FormulaNode, ...], ...]
    word: SymbolNode | None


def _stretches(form: Form, raw: bytes) -> Iterator[_Stretch]:
    """`form` after its first word. A comma right before a word goes with it, as in `if A, then B`."""
    def stretch(held: Sequence[SymbolNode | Slot], word: SymbolNode | None) -> _Stretch:
        comma = max((k for k, piece in enumerate(held) if isinstance(piece, SymbolNode)), default=len(held))
        slots = (tuple(node for piece in part for node in (piece.terms if isinstance(piece, Slot) else (piece,)))
                 for part in (held[:comma], held[comma + 1:]))
        return _Stretch(tuple(slot for slot in slots if slot), word)

    held: list[SymbolNode | Slot] = []
    for piece in form.rest:
        if isinstance(piece, Slot) or writes(piece, raw, ","):
            held.append(piece)
        else:
            yield stretch(held, piece)
            held = []
    yield stretch(held, None)


def _text(node: LeafNode, raw: bytes) -> str:
    return raw[node.span.start:node.span.stop].decode("utf-8")


def meant(tree: FormulaNode, raw: bytes, opened: Mapping[ByteSpan, Form], whole: Collection[ByteSpan] = ()) -> Reading:
    """What `tree` says, whose forms are `opened`. What is in `whole`, which a rule of notation sets, is a term. Nothing
    here asks how a sign prints."""
    def read(node: FormulaNode) -> Reading:
        if not isinstance(node, CompoundNode) or node.span in whole:
            return Thing(frozenset(leaf.span.start for leaf in formula_leaves(node) if not writes(leaf, raw, "(", ")")),
                         frozenset())
        if (form := opened.get(node.span)) is not None:
            return claim(form, binds=node.node_kind == "quant" and writes(form.first, raw, "∀", "∃"))
        parts = [part for part in significant(node) if not writes(part, raw, "(", ")")]
        if (form := set_form(node, raw)) is not None:
            return _one_thing((claim(form), read(parts[-1]), *map(read, parts[:parts.index(form.first) + 1])))
        match parts:
            case [part]:
                return read(part)
            case [sign, part] if writes(sign, raw, "¬"):
                return Claim("¬", (read(part),))
            case [sign, right] if writes(sign, raw, "↔"):  # half of a divided formula
                return Claim("↔", (_NOTHING, read(right)))
            case [left, sign, right] if writes(sign, raw, "∧", "∨", "↔"):
                return Claim(_text(sign, raw), (read(left), read(right)))
            case [left, sign, right] if node.node_kind == "propArrow":
                return Claim("→", (read(left), read(right)))
        return _one_thing(map(read, parts))

    def claim(form: Form, *, binds: bool = False) -> Claim:
        """A form says what it says of its slots, the first of them its variables if it `binds` some. Several terms side
        by side in a slot, as `x` and `∈ S`, are one term."""
        slots = [slot for stretch in _stretches(form, raw) for slot in stretch.slots]
        if binds:
            slots[:1] = binder_groups(slots[0], raw, whole)
        return Claim(_text(form.first, raw), tuple(read(slot[0]) if len(slot) == 1 else _one_thing(map(read, slot))
                                                   for slot in slots))

    return read(tree)


# What stands on the page.

# What opens a quantifier that a book declares.
_QUANTIFIERS: Final = frozenset({"for", "there", "every", "each", "all", "some", "any", "no", "almost", "infinitely"})


def _known_words(form: Form, raw: bytes) -> Iterator[SymbolNode]:
    """The words of logic of a book's `form` that a reader knows for its own: those of `if A, then B`, and each "and"
    between the variables of `for every x ∈ S and every y ∈ T, P`, which end at the first comma or at "such"."""
    marks = {k: piece for k, piece in enumerate(form.rest) if isinstance(piece, SymbolNode)}
    if writes(form.first, raw, "if"):
        yield from (word for word in (form.first, *marks.values()) if writes(word, raw, "if", "then", "else"))
    elif not _QUANTIFIERS.isdisjoint(_text(form.first, raw).split()[:1]):
        for piece in form.rest[:next((k for k, mark in marks.items() if writes(mark, raw, ",", "such")), 0)]:
            for term in piece.terms if isinstance(piece, Slot) else (piece,):
                listed = pieces(term, raw) if isinstance(term, CompoundNode) and term.node_kind == "group" else (term,)
                words = [part for part in listed if is_word(part, raw)]
                if all(writes(word, raw, "and") for word in words):
                    yield from words


@dataclass(frozen=True)
class Term:
    """A sign or a name that is no word of logic, or all that a rule of notation sets, by where it was typed. It is
    `denied` where it prints with a slash, or with "not", and `loose` where it is a word of a claim that does not show
    where it begins and ends, as in "P holds whenever Q"."""
    leaves: frozenset[int]
    denied: bool = False
    loose: bool = False


@dataclass(frozen=True)
class Comma:
    """A comma, and where it was typed, if anyone typed it."""
    typed: int | None


@dataclass(frozen=True)
class Word:
    """The words that a sign of logic prints, or the sign itself where it stays."""
    text: str


@dataclass(frozen=True)
class Opening:
    """The first word of a form, or a sign such as `fun`. A reader knows the form by its `name`: its other `words`, by
    where they stand, and before which of them, or its end, a comma of the form parts two slots."""
    name: str
    words: tuple[int, ...]
    has_comma: tuple[bool, ...]


@dataclass(frozen=True)
class NextWord:
    """Another word of a form, by where it stands."""
    at: int


@dataclass(frozen=True)
class Brackets:
    """What stands between two brackets, in a script, or on one side of a bar."""
    held: tuple[Item, ...]

    @cached_property
    def says(self) -> tuple[Reading, ...]:
        """All that it can say (`readings`)."""
        return readings(self.held)


Item = Term | Comma | Word | Opening | NextWord | Brackets
_OPEN: Final = Word("(")
_CLOSE: Final = Word(")")


def _words(tex: str) -> str:
    r"""The words that `tex` prints, if it prints nothing else: `\text{ and }` prints "and"."""
    match = re.fullmatch(r"\\text\{([^}]*)\}\s*", tex)
    return match[1].strip() if match is not None else ""


def _is_same_word(tex: str, typed: str) -> bool:
    """Whether `tex` prints the word `typed`, in whatever font."""
    match = re.fullmatch(r"\\(?:text|mathrm|operatorname)\{([^{}]*)\}", tex)
    return match is not None and match[1].strip() == typed


def _nested(items: Iterable[Item]) -> tuple[Item, ...]:
    """`items`, with what stands between two brackets as one. Nothing reads a bracket that lacks its partner."""
    levels: list[list[Item]] = [[]]
    for item in items:
        if item == _OPEN:
            levels.append([])
        elif item == _CLOSE and len(levels) > 1:
            held = levels.pop()
            levels[-1].append(Brackets(tuple(held)))
        else:
            levels[-1].append(item)
    return tuple(item for k, level in enumerate(levels) for item in ((_OPEN, *level) if k else level))


def _brackets(text: str) -> tuple[int, int]:
    """How many brackets the sign `text` closes, and how many it opens: `card(` opens one, and `[X]` none."""
    closes = opens = 0
    for character in text:
        if character in CLOSING_BRACKETS:
            closes, opens = (closes, opens - 1) if opens else (closes + 1, 0)
        elif character in BRACKETS:
            opens += 1
    return closes, opens


def printed(emitted: Sequence[Emission | Placed], tree: FormulaNode, raw: bytes, opened: Mapping[ByteSpan, Form],
            loose: Collection[int]) -> tuple[Item, ...]:
    """What a reader sees of `tree`, whose forms are `opened`, where the typesetter recorded `emitted`. The claims that
    do not show where they begin and end are known by a place in each, one of `loose`."""
    leaves: dict[int, LeafNode] = {leaf.span.start: leaf for leaf in formula_leaves(tree)}
    arrows: set[int] = set()  # between claims
    in_terms: set[int] = set()  # the comma after the range of a sum
    marks: dict[int, Opening | NextWord] = {}
    sets: dict[int, Opening] = {}
    known: set[int] = set()  # words of logic that are a form's own
    for node in compounds(tree):
        if node.node_kind == "propArrow":
            arrows |= {part.span.start for part in significant(node) if writes(part, raw, "→")}
        if (comma := range_comma(node, raw)) is not None:
            in_terms.add(comma.span.start)
        for form, openings in ((opened.get(node.span), marks), (set_form(node, raw), sets)):
            if form is not None:
                stretches = tuple(_stretches(form, raw))
                words = tuple(stretch.word.span.start for stretch in stretches if stretch.word is not None)
                openings[form.first.span.start] = Opening(
                    _text(form.first, raw), words, tuple(len(stretch.slots) == 2 for stretch in stretches))
                marks.update((at, NextWord(at)) for at in words)
                known.update(word.span.start for word in _known_words(form, raw))

    def leaf_of(piece: ByteSpan) -> LeafNode:
        """The leaf that `piece` is a piece of: of `e^(` the page sets the `e`, the caret and the parenthesis."""
        return leaves.get(piece.start) or next(leaf for leaf in leaves.values()
                                               if leaf.span.start < piece.start < leaf.span.stop)

    def term(pieces: Iterable[ByteSpan], *, denied: bool = False, loose: bool = False) -> Term:
        return Term(frozenset(leaf_of(piece).span.start for piece in pieces
                              if raw[piece.start:piece.stop] not in (b"(", b")")), denied, loose)

    def is_of_logic(node: LeafNode, text: str) -> bool:
        """Whether `node` is a word that a sign of logic prints, or a symbol that holds one."""
        return isinstance(node, SymbolNode) and not WORDS_OF_LOGIC.isdisjoint(words_in(text)) \
            or isinstance(node, IdentNode) and text in WORDS_OF_LOGIC

    def leaf(piece: ByteSpan, tex: str) -> Iterator[Item]:
        node, text = leaf_of(piece), raw[piece.start:piece.stop].decode("utf-8")
        at = node.span.start
        if isinstance(node, CommentNode):
            return
        if text in ("∧", "∨", "↔") or at in arrows:
            words = _words(tex)
            yield Comma(None) if words == "," else Word(words or text)
        elif text == "," and at not in in_terms:
            yield Word("such that") if _words(tex) == "such that" else Comma(at)
        elif at not in known and is_of_logic(node, text):
            yield Word(text)
        elif at in marks:
            yield marks[at]
        else:
            closes, opens = _brackets(text)
            yield from [_CLOSE] * closes
            if text not in ("(", ")"):
                yield term((piece,), denied=tex in (SLASHED_RELATIONS.get(text), COPULA_NEGATIONS.get(text)),
                           loose=at in loose)
            yield from [_OPEN] * opens
            if at in sets:
                yield sets[at]

    def by_a_rule(leaves: Sequence[ByteSpan], tex: str) -> Iterator[Item]:
        """What a rule of notation sets: one term, or two sides of a comma that a reader cannot tell from the page's
        own, both of them that term. A rule for a name that a form has as a word leaves it that word."""
        first = leaves[0]
        if first.start in marks and _is_same_word(tex, raw[first.start:first.stop].decode("utf-8")):
            yield marks[first.start]
            return
        whole = term(leaves, loose=first.start in loose)
        yield from (whole, Comma(min(whole.leaves)), whole) if "," in on_the_line(tex) else (whole,)

    def items(record: Sequence[Emission | Placed]) -> Iterator[Item]:
        for item in record:
            if isinstance(item, Emission):
                yield from leaf(item.leaves[0], item.tex) if item.rule is None else by_a_rule(item.leaves, item.tex)
                continue
            words = _words(item.place.opens)
            if item.place.opens and not words:
                yield from (*(term((sign,)) for sign in item.signs), _OPEN, *items(item.held), _CLOSE)
            else:
                yield from (*([Comma(None) if words == "," else Word(words)] if words else ()), *items(item.held))

    return _nested(items(emitted))


# All that it can say.

# How tightly Lean reads each sign, and what may stand on its left and on its right without parentheses.
_LEVELS: Final = {"↔": (20, 21, 21), "→": (25, 26, 25), "∨": (30, 31, 30), "∧": (35, 36, 35)}
_JOINING: Final = {"and": "∧", "or": "∨"}
_PAIRS: Final = {"both": "and", "either": "or"}


def _two(found: Iterator[Reading]) -> tuple[Reading, ...]:
    """The first two of `found` that differ, or all if there are fewer. Of a part of a sentence no more are needed: each
    of its readings makes another reading of the whole, and two of the whole are too many."""
    kept: dict[Reading, None] = {}
    for reading in found:
        kept[reading] = None
        if len(kept) == 2:
            break
    return tuple(kept)


def _things(run: Sequence[Item], more: Iterable[tuple[Reading, ...]] = ()) -> Iterator[Thing]:
    """`run`, in which no word of logic stands, and `more` that it ends in, as one term."""
    commas = {item.typed for item in run if isinstance(item, Comma) and item.typed is not None}
    leaves = commas.union(*(item.leaves for item in run if isinstance(item, Term)))
    for inside in product(*(item.says for item in run if isinstance(item, Brackets)), *more):
        yield _one_thing(inside, leaves)


def _variables(items: Sequence[Item]) -> Iterator[tuple[Reading, ...]]:
    """What a quantifier binds, a term for each group of variables that share a type, as x and y do in "x, y ∈ S, z". A
    name that no type follows stands alone. What stands in brackets shares nothing with the names before it."""
    if not all(isinstance(item, (Term, Comma, Brackets)) for item in items):
        return

    def one(*run: Item) -> Iterable[tuple[Reading, ...]]:
        return [(thing,) for thing in _things(run)]

    said: list[Iterable[tuple[Reading, ...]]] = []
    names: list[Item] = []  # those whose type may still come
    commas = (k for k, item in enumerate(items) if isinstance(item, Comma))
    for before, after in pairwise((-1, *commas, len(items))):
        match items[before + 1:after]:
            case [Term() as name]:
                names.append(name)
                continue
            case [Term(), Term(), *_] as typed:
                said.append(one(*names, *typed))
            case [Brackets(binder)]:  # (y ∈ S), after a name without a type
                said += [*map(one, names), _variables(binder)]
            case [Term(), Brackets(), Term()] as in_brackets:  # {y ∈ S}
                said += [*map(one, names), one(*in_brackets)]
            case _:
                return
        names = []
    for groups in product(*said, *map(one, names)):
        yield tuple(part for group in groups for part in group)


def readings(items: Sequence[Item]) -> tuple[Reading, ...]:
    """What `items` can say: nothing, one thing, or two, which stand for any number. The rules of the pages:

    - What a word opens, "for every x, …" or "it is not the case that …", goes on to the end of the brackets that hold
      it, and so does the right side of "if and only if". It cannot end before.
    - "And" and "or" join parts, and no rule says which of them joins first. "Both P and Q" and "either P or Q" are one
      part each. A comma stands before the next "and", "or" or "nor" after such a pair, and in a list.
    - Signs of logic that stay join before any word does, by Lean's levels.
    - The variables of "for every x, …" end at the last comma before the next word of logic. A condition on them, as in
      "for every x such that P, …", may end at any comma.
    - A claim in a book's words that do not show where it begins and ends, "P holds whenever Q", stands alone in its
      brackets, or right after what a word opens.
    - A comma that an author typed may part a list, or belong to a term."""
    if not items:
        return (_NOTHING,)
    end = len(items)
    places: dict[str, list[int]] = {}  # where each word stands, and under "," each comma
    for k, item in enumerate(items):
        if isinstance(item, (Word, Comma)):
            places.setdefault(item.text if isinstance(item, Word) else ",", []).append(k)

    def says(k: int, *texts: str) -> bool:
        return any(k in places.get(text, ()) for text in texts)

    def where(start: int, stop: int, *texts: str) -> list[int]:
        return sorted(k for text in texts for k in places.get(text, ()) if start <= k < stop)

    def next_word(start: int, stop: int) -> int:
        """Where the first word or sign of logic from `start` on stands, or `stop` if there is none."""
        return next((k for k in range(start, stop) if not isinstance(items[k], (Term, Brackets, Comma))), stop)

    @cache
    def sentence(start: int, stop: int, equivalence: bool = True) -> tuple[Reading, ...]:
        """All from `start` to `stop` as one claim or one term. Only an `equivalence` may hold "if and only if"."""
        def found() -> Iterator[Reading]:
            for k in where(start, stop, "if and only if") if equivalence and stop == end else ():
                left = sentence(start, k, False) if k > 0 else (_NOTHING,)  # half of a divided formula has no left side
                yield from (Claim("↔", sides) for sides in product(left, sentence(k + 1, stop, False)))
            for word in _JOINING:
                yield from joined(start, stop, word, equivalence)
            yield from by_signs(start, stop, 0)
        return _two(found())

    @cache
    def joined(start: int, stop: int, word: str, equivalence: bool) -> tuple[Reading, ...]:
        """`P and Q`, or a list, `P, Q and R`, which says P ∧ (Q ∧ R)."""
        def found() -> Iterator[Reading]:
            for k in where(start, stop, word, ","):
                rest = joined(k + 1, stop, word, equivalence) if isinstance(items[k], Comma) else \
                    sentence(k + 1, stop, equivalence)
                yield from (Claim(_JOINING[word], sides) for sides in product(sentence(start, k, False), rest))
        return _two(found())

    @cache
    def by_signs(start: int, stop: int, level: int) -> tuple[Reading, ...]:
        """One part, or parts that signs of at least `level` join."""
        def found() -> Iterator[Reading]:
            for sign, (own, left, right) in _LEVELS.items():
                for k in where(start, stop, sign) if own >= level else ():
                    yield from (Claim(sign, sides) for sides in
                                product(by_signs(start, k, left), by_signs(k + 1, stop, right)))
            yield from part(start, stop)
        return _two(found())

    @cache
    def part(start: int, stop: int) -> tuple[Reading, ...]:
        """What "and" joins: a term, a claim in brackets, "both P and Q", or what a word opens."""
        def found() -> Iterator[Reading]:
            for pair, word in _PAIRS.items():
                if says(start, pair):
                    for k in where(start, stop, f", {word}" if says(start + 1, *_PAIRS) else word):
                        yield from (Claim(_JOINING[word], sides) for sides in
                                    product(part(start + 1, k), part(k + 1, stop)))
            first = next_word(start, stop)
            if first == stop:
                yield from term(start, stop, ())
            elif stop == end:  # a term may end in what a word opens, as `f = fun x ↦ …` does
                yield from opened(first) if first == start else term(start, first, (opened(first),))
        return _two(found())

    def term(start: int, stop: int, more: tuple[tuple[Reading, ...], ...]) -> Iterator[Reading]:
        """What stands from `start` to `stop`, and `more` that it ends in, as one term, or as the claim in brackets that
        stands there alone. One leaf that is denied denies the whole."""
        run = items[start:stop]
        if not run or any(isinstance(item, Comma) and item.typed is None for item in run):
            return
        is_loose = any(isinstance(item, Term) and item.loose for item in run)
        if is_loose and not stands_alone(start, end if more else stop):
            return
        denied = sum(isinstance(item, Term) and item.denied for item in run)
        if len(run) == 1 and not more and isinstance(run[0], Brackets):
            yield from run[0].says
        elif denied < 2:
            yield from (Claim("¬", (thing,)) if denied else thing for thing in _things(run, more))

    def stands_alone(start: int, stop: int) -> bool:
        """Whether only a word that opens it stands beside what stands from `start` to `stop`."""
        before = items[start - 1] if start else None
        return stop == end and (not isinstance(before, Word) or before.text in ("such that", ", then"))

    def variables(start: int, stop: int) -> tuple[Reading, ...]:
        """What a form binds, with every comma between two variables, as one term."""
        return _two(_things(items[start:stop])) if start < stop and next_word(start, stop) == stop else ()

    def last_comma(start: int, stop: int) -> int:
        """Where the variables that begin at `start` end, or `start` if no comma ends them."""
        return max(where(start, next_word(start, stop), ","), default=start)

    def bound(sign: str, start: int, comma: int) -> Iterator[Claim]:
        """What a quantifier says of its variables, which stand from `start` to `comma`."""
        yield from (Claim(sign, (*groups, claim)) for groups in _variables(items[start:comma])
                    for claim in sentence(comma + 1, end))

    def existing(start: int) -> Iterator[Claim]:
        """`x such that P`."""
        yield from (claim for k in where(start, end, "such that") for claim in bound("∃", start, k))

    @cache
    def opened(start: int) -> tuple[Reading, ...]:
        """What the word at `start` opens, up to the end of the brackets."""
        def found() -> Iterator[Reading]:
            after = start + 1
            match items[start]:
                case Word("it is not the case that"):
                    yield from (Claim("¬", (denied,)) for denied in part(after, end))
                case Word("for every"):
                    yield from bound("∀", after, last_comma(after, end))
                case Word("there is" | "there exist"):
                    yield from existing(after)
                case Word("there is no" | "there are no"):
                    yield from (Claim("¬", (claim,)) for claim in existing(after))
                case Word("if"):
                    yield from (Claim("→", sides) for k in where(after, end, ", then")
                                for sides in product(sentence(after, k), sentence(k + 1, end)))
                case Word("neither"):
                    yield from neither(after)
                case Opening() as opening:
                    yield from form(start, opening)
        return _two(found())

    def neither(start: int) -> Iterator[Claim]:
        """`P nor Q`, or a list, `P, nor Q, nor R`, up to the end."""
        found = where(start, end, "nor", ", nor")
        for nors in (found[:n + 1] for n in range(len(found))):  # the others stand in the last part
            nor = ", nor" if len(nors) > 1 or says(start, *_PAIRS) else "nor"
            if all(says(k, nor) for k in nors):
                for parts in product(*(part(k + 1, stop) for k, stop in pairwise((start - 1, *nors, end)))):
                    yield Claim("¬", (reduce(lambda rest, left: Claim("∨", (left, rest)), reversed(parts)),))

    def form(start: int, opening: Opening) -> Iterator[Claim]:
        """What a form says of its slots, each a claim or a term."""
        words = [k for k, item in enumerate(items) if isinstance(item, NextWord) and item.at in opening.words]
        if len(words) != len(opening.words):
            return
        said: list[list[tuple[Reading, ...]]] = []  # what the slots before each word can say, side by side
        for (word, stop), has_comma in zip(pairwise((start, *words, end)), opening.has_comma, strict=True):
            at = word + 1
            if isinstance(items[stop - 1], Comma):  # which goes with the next word
                stop -= 1
            if has_comma and not said:
                comma = last_comma(at, stop)
                said.append(list(product(variables(at, comma), sentence(comma + 1, stop))))
            elif has_comma:
                said.append([sides for k in where(at, stop, ",")
                             for sides in product(sentence(at, k), sentence(k + 1, stop))])
            elif at < stop:
                said.append([(reading,) for reading in sentence(at, stop)])
        yield from (Claim(opening.name, tuple(part for sides in parts for part in sides)) for parts in product(*said))

    return sentence(0, end)


def confirmed(emitted: Sequence[Emission | Placed], tree: FormulaNode, raw: bytes,
              rules: Mapping[ByteSpan, Replacement]) -> bool:
    """Whether what the typesetter recorded for `tree`, some of it set by `rules` of notation, says what `tree` says and
    nothing else. Not if it is too deep to read, some eighty claims one in another: then the formula costs its words,
    and never the page."""
    opened, loose = forms(tree, raw, rules), {*loose_claims(tree, raw, rules).values()}
    try:
        return readings(printed(emitted, tree, raw, opened, loose)) == (meant(tree, raw, opened, rules),)
    except RecursionError:
        return False
