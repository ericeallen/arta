"""How tightly a print holds together, and how tightly the place around it holds.

With `--table` a term is printed as its row says, and Lean's own parentheses no longer show what belongs together.
Every pair that the table adds comes from one comparison, `Place.holds`: the level that a place asks for against the
level that the print in it has. Levels are on Lean's scale.

A place is what stands on each side of a term, a sign of Lean's text or a sign of a row's template, and one function,
`place`, says what it asks for. A print has the level that its row states (`printed_ends`), or that of the term as
Lean reads it (`written_ends`). One table, `SIGNS`, has the level of each sign on the page, whoever writes it there.
A reader takes some of them otherwise than Lean: `×` stands just below a product, `⊕` and `⊔` among the sums, and
`mod` below them.
"""

from __future__ import annotations

import re
from collections.abc import Iterator, Mapping, Sequence, Set
from dataclasses import dataclass, replace
from functools import cache
from typing import Final, Literal

from render.document import CompoundNode, FormulaNode, ProjNode, SymbolNode, WhitespaceNode
from render.identifiers import GREEK_NAMES
from render.source_math import SYMBOLS

LOW: Final = 0
BINDER: Final = 10
IFF: Final = 20
IMPLIES: Final = 25
OR: Final = 30
AND: Final = 35
NOT: Final = 40
RELATION: Final = 50
MOD: Final = 60
SUM: Final = 65
BIG: Final = 67
TIMES: Final = 69
PRODUCT: Final = 70
SMUL: Final = 73
UNARY: Final = 75
POWER: Final = 85
APPLICATION: Final = 90
ATOM: Final = 1024
# The levels that a row can state, by their names.
PRECEDENCE_NAMES: Final[Mapping[str, int]] = {
    "low": LOW, "binder": BINDER, "iff": IFF, "implies": IMPLIES, "or": OR, "and": AND,
    "not": NOT, "relation": RELATION, "sum": SUM, "big": BIG, "product": PRODUCT,
    "unary": UNARY, "power": POWER, "application": APPLICATION, "atom": ATOM,
}


# ---------------------------------------------------------------------------------------------
# Prints, signs and places.


@dataclass(frozen=True)
class Ends:
    """The level at each end of a print: how tight a sign there may be and still leave the print whole.

    The ends differ where a print is closed on one side only. A sign before `∑ i, f i` cannot take it apart, but one
    after it joins the body: `a ⋅ ∑ i, f i` needs no parentheses and `(∑ i, f i) ⋅ a` does. A call `f(x)` is closed by
    its own bracket, where a script after `f x` would raise x alone."""
    left: int
    right: int


WHOLE: Final = Ends(ATOM, ATOM)
# A call that no row prints. `#^1` keeps its parentheses, since `\dim x(t)` could be read as a function's value at t.
CALL: Final = Ends(APPLICATION - 1, ATOM)


@dataclass(frozen=True)
class Sign:
    """What stands beside a term, by the level that it asks of the term before it and of the term after it; and the
    level of a print that it holds together, which is as loose as its loosest sign."""
    before: int
    after: int
    level: int = LOW


def infix(level: int, regrouped: Literal["left", "right", "both", ""] = "") -> Sign:
    """A sign between two terms. `regrouped` is the side on which a term as loose as the sign would be regrouped: the
    right of a minus, since a - (b + c) is not a - b + c; the left of an arrow, since arrows are read from the right;
    and both sides of ×, since neither (A × B) × C nor A × (B × C) is A × B × C. It is neither side where both
    readings have the same value."""
    return Sign(level + (regrouped in ("left", "both")), level + (regrouped in ("right", "both")), level)


# A comma, or the name of a function: nothing there asks for a level.
EDGE: Final = Sign(LOW, LOW)
# A script, or the parenthesis that a function's argument stands in, takes the last thing before it that is whole.
POSTFIX: Final = Sign(APPLICATION + 1, LOW)
# A number or a letter right before a term multiplies it. A term with a minus in front takes brackets too, since `2-k` is
# a difference.
FACTOR: Final = Sign(PRODUCT, UNARY + 1, PRODUCT)
# Before words, ` at late stages`, a quantifier would take them into its body.
WORDS: Final = Sign(BINDER + 1, BINDER + 1)
# A big operator's sign, any of them: what is tighter than a sum is read into its body, and a sum or what is looser
# ends it.
OPERATOR: Final = Sign(LOW, SUM + 1, SUM)


@dataclass(frozen=True)
class Place:
    """Where a term is printed: the level asked at each of its ends, the scripts that follow it (`Item`), and whether it
    is an argument set beside its function. Such an argument that a row prints has to be as whole as the function
    (`FUNCTION`); one that Lean writes, as `fun x ↦ x + 1`, has the parentheses that it needs."""
    left: int
    right: int
    scripts: str = ""
    argument: bool = False

    def holds(self, ends: Ends) -> bool:
        return ends.left >= self.left and ends.right >= self.right


# By itself, as within a bracket, a script or a side of a fraction: nothing there asks for a level.
ALONE: Final = Place(LOW, LOW)
# Before the arguments of an application, or the parenthesis that they stand in.
FUNCTION: Final = Place(APPLICATION, POSTFIX.before)


def place(before: Sign | None, after: Sign | None, outer: Place, *, least: int = LOW, scripts: str = "") -> Place:
    """The place between the sign `before` it and the sign `after` it, for a term of level `least` or tighter.
    A term at an end of the whole that it belongs to has no sign there (None): it stands beside what the whole does,
    whose place is `outer`."""
    left = outer.left if before is None else before.after
    right = outer.right if after is None else after.before
    return Place(max(least, left), max(least, right), scripts)


# ---------------------------------------------------------------------------------------------
# The line that a template sets.


def _all(sign: Sign, names: str) -> dict[str, Sign]:
    return dict.fromkeys(names.split(), sign)


# The signs that stand between two terms, each by the names that TeX and Unicode have for it. One that is missing here
# asks for nothing in a template, where `unknown_signs` names it, and has Lean's level in Lean's text.
SIGNS: Final[Mapping[str, Sign]] = {
    r"\mapsto": Sign(IMPLIES, LOW),
    **_all(infix(IFF), r"\leftrightarrow \Leftrightarrow \iff"),
    **_all(infix(IMPLIES, "left"), r"\to \rightarrow \Rightarrow \implies \hookrightarrow \leftarrow \gets \uparrow"
                                   r" \downarrow"),
    **_all(infix(OR), r"\lor"),
    **_all(infix(AND), r"\land"),
    **_all(infix(RELATION), r"= < > \le \leq \ge \geq \ne \neq \nleq \ngeq \nless \ngtr \in \notin \ni \subset \subseteq"
                            r" \supset \supseteq \nsubseteq \equiv ≡ ≢ \approx ≈ \sim ∼ \simeq ≃ \cong ≅ \doteq ≐ \mid"
                            r" \nmid \prec ≺ \preceq ⪯ \preccurlyeq ≼ \succ ≻ \succeq ⪰ \triangleleft ◁ \trianglelefteq"
                            r" ⊴ \perp ⟂ \parallel ∥ :="),
    **_all(infix(MOD, "right"), r"\bmod \mathrm{mod}"),
    **_all(infix(SUM), r"+ \cup \sqcup ⊔ \oplus ⊕ \boxplus ⊞ \dotplus ∔"),
    **_all(infix(SUM, "right"), r"- \ominus ⊖ \pm ± \mp ∓"),
    **_all(infix(BIG, "left"), "∷ ::"),
    **_all(infix(TIMES, "both"), r"\times ×"),
    **_all(infix(PRODUCT), r"* \cdot \ast ∗ \star ⋆ \cap \sqcap ⊓ \wedge \vee \otimes ⊗ \odot ⊙ \boxtimes ⊠ \ltimes ⋉"
                           r" \rtimes ⋊"),
    **_all(infix(PRODUCT, "right"), r"/ ⧸ \div ÷ \mathrm{div} \% \setminus \smallsetminus"),
    **_all(infix(SMUL), r"\bullet"),
    **_all(infix(APPLICATION - 1), r"\circ"),
    "|_": POSTFIX,
}
# The signs that stand before one term. A minus there takes the product after it, -(a b) being (-a) b, and nothing
# looser.
_PREFIXES: Final[Mapping[str, Sign]] = {
    **_all(Sign(LOW, NOT, NOT), r"\neg \lnot"),
    **_all(Sign(LOW, PRODUCT, PRODUCT), r"- \pm ± \mp ∓"),
}
# The signs of the big operators, among them the integrals, whose body can end at a `dt` (`_ended`).
_INTEGRALS: Final = frozenset(r"\int \iint \iiint \oint".split())
_OPERATORS: Final = _INTEGRALS | frozenset(
    r"\sum \prod \coprod \bigcup \bigcap \bigsqcup \bigsqcap \bigoplus \bigotimes \bigwedge \bigvee \lim \limsup \liminf"
    r" \max \min \sup \inf \mathop \mathbb{E}".split())
_SEPARATORS: Final = frozenset(r", ; : . & \\ \colon".split())
_LETTERS: Final = frozenset("\\" + name for name in (
    *GREEK_NAMES, *"varkappa varpi varrho varsigma aleph beth ell hbar imath jmath wp partial nabla".split()))
_ACCENTS: Final = frozenset(r"\hat \widehat \tilde \widetilde \bar \overline \underline \dot \ddot \vec \check \breve".split())
# Commands that set a letter, a name, or a term that they hold. A command that no table here has is read as a sign of
# unknown level, so that its row is named.
_TERMS: Final = _LETTERS | _ACCENTS | frozenset("\\" + name for name in r"""
    Re Im infty emptyset varnothing top bot prime dagger ddagger dots ldots cdots vdots ddots forall exists # $ _ operatorname
    overbrace underbrace overset underset stackrel
    frac dfrac tfrac binom sqrt substack
    sin cos tan cot sec csc arcsin arccos arctan sinh cosh tanh coth log ln exp det dim ker hom gcd Pr arg deg
    """.split())
# Commands that set what they hold in another font. Like braces, they group it for TeX and not for the reader.
_FONTS: Final = frozenset(r"\mathrm \mathit \mathbf \mathbb \mathcal \mathscr \mathfrak \mathsf \mathtt \boldsymbol \bm"
                          r" \pmb".split())

Kind = Literal["hole", "sign", "operator", "words", "separator", "bracket", "braces", "term"]


@dataclass(frozen=True)
class Item:
    """One thing that a line of TeX sets: its text, by which the tables above know it; the kinds of the scripts on it
    in order (`^`, `_`, `'` or `!`); and the lines that it holds, a bracket's, a command's arguments or its scripts.
    `spaced` tells whether a space is set before it, and `bare` whether it is an argument without braces, as the 2 of
    `x^2` is."""
    kind: Kind
    text: str
    start: int
    stop: int
    lines: tuple[tuple[Item, ...], ...]
    scripts: str
    spaced: bool
    bare: bool = False


Line = tuple[Item, ...]

_TOKEN: Final = re.compile(r"\\(?:left|right)(?![A-Za-z])\s*(?:\\[A-Za-z]+|\\.|.)|\\[A-Za-z]+|\\.|#\^?[1-9a-z]|::|:="
                           r"|\s+|.", re.S)
_SPACES: Final = frozenset({r"\,", r"\;", r"\:", r"\!", r"\ ", "~", r"\quad", r"\qquad"})
_UNSEEN: Final = frozenset(r"\limits \nolimits \displaystyle \textstyle \scriptstyle \not \big \Big \bigl \bigr \Bigl"
                           r" \Bigr".split())
_OPENING: Final = frozenset(r"( [ \{ \langle \lfloor \lceil \lvert \lVert".split())
_CLOSING: Final = frozenset(r") ] \} \rangle \rfloor \rceil \rvert \rVert".split())
_BARS: Final = frozenset(r"| \| \vert \Vert".split())
_TEXT: Final = frozenset(r"\text \textit \textbf \mbox".split())


class _Reader:
    """The items of one line of TeX. A bracket that nothing closes ends with the group that it stands in."""

    def __init__(self, tex: str) -> None:
        self.tex = tex
        self.tokens = [m for m in _TOKEN.finditer(tex) if not m[0].isspace() and m[0] not in _UNSEEN]
        self.at = 0

    def peek(self) -> str:
        return self.tokens[self.at][0] if self.at < len(self.tokens) else ""

    def take(self) -> re.Match[str]:
        self.at += 1
        return self.tokens[self.at - 1]

    def line(self, closing: frozenset[str] = frozenset()) -> Line:
        """What stands before a token of `closing`, or before the end of the group; the closing token is taken."""
        items: list[Item] = []
        spaced = False
        while text := self.peek():
            if text in closing or r"\right" in closing and re.match(r"\\right(?![A-Za-z])", text):
                self.take()
                break
            if text == "}" and closing:
                break
            if text in _SPACES:
                self.take()
                spaced = True
            elif text in ("^", "_", "'", "!"):
                mark = self.take()
                held = (self.argument(),) if text in "^_" else ()
                base = items.pop() if items else Item("term", "", mark.start(), mark.start(), (), "", spaced)
                items.append(replace(base, lines=base.lines + held, scripts=base.scripts + text))
            else:
                items.append(self.item(spaced))
                spaced = False
        # A group that holds nothing, `{}`, is nobody's neighbor, unless a script stands on it.
        items = [item for item in items if item.scripts or item.kind not in ("braces", "words") or any(item.lines)]
        if items and items[0].kind == "sign" and items[0].scripts and items[0].text in SIGNS:
            # `\boxtimes_{k} T_k`: the big operator that joins terms with this sign.
            items[0] = replace(items[0], kind="operator")
        return tuple(items)

    def argument(self) -> Line:
        if self.peek() == "{":
            self.take()
            return self.line(frozenset({"}"}))
        return (replace(self.item(False), bare=True),) if self.peek() else ()

    def arguments(self) -> tuple[Line, ...]:
        lines: list[Line] = []
        while self.peek() == "{":
            lines.append(self.argument())
        return tuple(lines)

    def closes_later(self, bar: str) -> bool:
        """Whether another `bar` stands ahead in the same group."""
        depth = 0
        for token in self.tokens[self.at:]:
            if token[0] == bar and not depth:
                return True
            depth += (token[0] == "{" or token[0] in _OPENING) - (token[0] == "}" or token[0] in _CLOSING)
            if depth < 0:
                return False
        return False

    def item(self, spaced: bool) -> Item:
        token = self.take()
        text, start = token[0], token.start()

        def made(kind: Kind, name: str, *lines: Line) -> Item:
            return Item(kind, name, start, self.tokens[self.at - 1].end(), lines, "", spaced)

        if text.startswith("#"):
            return made("hole", text)
        if text == "{":
            held = self.line(frozenset({"}"}))
            return made("sign", held[0].text, held) if _is_sign(held) else made("braces", text, held)
        if text in _OPENING:
            return made("bracket", text, self.bracketed(_CLOSING))
        if re.match(r"\\left(?![A-Za-z])", text):
            return made("bracket", text[5:].strip(), self.bracketed(frozenset({r"\right"})))
        if text in _BARS and self.peek() == "_":
            return made("sign", "|_")
        if text in _BARS:
            return made("bracket", text, self.bracketed(frozenset({text}))) if self.closes_later(text) \
                else made("separator", text)
        if text == r"\begin":
            self.argument()
            cells = self.line(frozenset({r"\end"}))
            self.argument()
            return made("bracket", text, cells)
        if text in _TEXT:
            return made("words", text, self.argument())
        starred = text == r"\operatorname" and self.peek() == "*" and self.take()[0]
        alone = text in SIGNS or text in _PREFIXES or text in _SEPARATORS or text in _LETTERS \
            or text in _OPERATORS and text != r"\mathop"
        # A class of spacing, a font and an accent take one argument, and a group after it stands beside them.
        single = text in (r"\mathbin", r"\mathrel") or (text in _FONTS or text in _ACCENTS) and self.peek() == "{"
        lines = (self.argument(),) if single else self.arguments() if text.startswith("\\") and not alone else ()
        if lines and text != r"\mathop" and _is_sign(lines[-1]):
            # An accent, a label or a class of spacing on a sign: `\dot{+}`, `\overset{\sim}{\to}`, `\mathbin{+}`.
            return made("sign", lines[-1][0].text, *lines)
        name = text if text == r"\mathop" else self.tex[start:self.tokens[self.at - 1].end()]
        kind: Kind = "operator" if starred or name in _OPERATORS else "sign" if name in SIGNS or name in _PREFIXES \
            else "separator" if name in _SEPARATORS | _CLOSING else "braces" if text in _FONTS and lines \
            else "term" if text in _TERMS | _FONTS or text.isalnum() else "sign"
        return made(kind, name, *lines)

    def bracketed(self, closing: frozenset[str]) -> Line:
        """The line within a bracket, where a bar in the middle reads "such that" or "given"."""
        return tuple(replace(item, kind="separator") if item.kind == "sign" and item.text == r"\mid" else item
                     for item in self.line(closing))


def _is_sign(line: Line) -> bool:
    return len(line) == 1 and line[0].kind == "sign" and not line[0].scripts


def read_line(tex: str) -> Line:
    """What `tex` sets in its line. A closing bracket that nothing opened only separates."""
    return _Reader(tex).line()


# ---------------------------------------------------------------------------------------------
# A term that a row prints.


@dataclass(frozen=True)
class Hole:
    """A hole of a template, `#k` or `#^k` at `start:stop`, and its place. A `#` that begins no hole has the key `#`,
    which no row may use. A `bare` hole is an argument without braces, of which TeX would take the first letter alone,
    so it gets braces when it is filled."""
    key: str
    caret: bool
    start: int
    stop: int
    place: Place
    bare: bool


@dataclass(frozen=True)
class Template:
    """A row's TeX, read once: its line, and its holes from left to right."""
    tex: str
    line: Line
    holes: tuple[Hole, ...]


def read_template(tex: str) -> Template:
    line = read_line(tex)
    return Template(tex, line, tuple(sorted(_holes(line, ALONE), key=lambda hole: hole.start)))


def _ended(line: Line, index: int) -> bool:
    """Whether the row sets a term after the body of the big operator at `index` of `line`, as an integral's `dt`."""
    return line[index].text in _INTEGRALS and len(line) > index + 2 \
        and line[index + 2].kind not in ("sign", "operator", "separator", "words")


def _multiplies(item: Item) -> bool:
    """Whether what follows `item` is multiplied by it: it sets a number or one letter, in any font, under any accent."""
    command = re.match(r"\\[A-Za-z]+", item.text)
    if item.kind != "braces" and not (item.lines and command and command[0] in _ACCENTS):
        return item.kind == "term" and (item.text.isalnum() or item.text in _LETTERS)
    match item.lines[0]:
        case ():
            return False
        case (held,):
            return _multiplies(held)
    return all(part.text.isdigit() for part in item.lines[0])


def _before(line: Line, index: int) -> Sign | None:
    """What stands before item `index` of `line`, None at its beginning."""
    if index == 0:
        return None
    item = line[index - 1]
    if item.kind == "sign":
        alone = index == 1 or line[index - 2].kind in ("sign", "operator", "separator", "words")
        return alone and _PREFIXES.get(item.text) or SIGNS.get(item.text, EDGE)
    if item.kind == "operator":
        return EDGE if _ended(line, index - 1) else OPERATOR
    return FACTOR if _multiplies(item) else WORDS if item.kind == "words" else EDGE


def _after(line: Line, index: int) -> Sign | None:
    """What stands after item `index` of `line`, None at its end."""
    if line[index].scripts:
        return POSTFIX
    if index + 1 == len(line):
        return None
    item = line[index + 1]
    if item.kind == "bracket" and item.text in ("(", "[") and not item.spaced:
        return POSTFIX
    return SIGNS.get(item.text, EDGE) if item.kind == "sign" else WORDS if item.kind == "words" else EDGE


def _holes(line: Line, outer: Place) -> Iterator[Hole]:
    for index, item in enumerate(line):
        caret = item.text.startswith("#^")
        here = place(_before(line, index), _after(line, index), outer, least=APPLICATION if caret else LOW,
                     scripts=item.scripts)
        if item.kind == "hole":
            yield Hole(item.text[-1], caret, item.start, item.stop, here, item.bare)
        for number, inner in enumerate(item.lines):
            # Braces group for TeX and not for the reader, so what they hold stands where they do.
            grouped = item.kind == "braces" and not number
            yield from _holes(inner, Place(here.left, here.right) if grouped else ALONE)


def unknown_signs(line: Line, names: Set[str]) -> Iterator[Item]:
    """What stands beside a hole and may leave a loose argument there without brackets: a sign that no table here has,
    words, and a big operator after the hole. A hole `#^k` gives such an argument brackets, and one of `names`, by its
    key, holds nothing but a name."""
    for index, item in enumerate(line):
        if item.kind == "hole" and not item.text.startswith("#^") and item.text[-1] not in names:
            before, after = line[max(index - 1, 0):index], line[index + 1:index + 2]
            yield from (near for near in before + after if near.kind == "words"
                        or near.kind == "sign" and near.text not in SIGNS and near.text not in _PREFIXES)
            yield from (near for near in after if near.kind == "operator")
        for inner in item.lines:
            yield from unknown_signs(inner, names)


def _innermost(line: Line, end: Literal[0, -1]) -> Item:
    """The item at an end of `line`, within any braces that only group."""
    item = line[end]
    while item.kind == "braces" and not item.scripts and item.lines[0]:
        item = item.lines[0][end]
    return item


def _open_operator(line: Line) -> bool:
    """Whether the body of a big operator runs to the end of `line`, where a product that follows is read into it. A
    `dt` ends an integral's, and a bracket ends at its own end, `\\max(#1, #2)`; a body that is asked for an application,
    `\\sup #^1`, can hold no product."""
    operators = [index for index, item in enumerate(line) if item.kind == "operator"]
    if not operators or _ended(line, operators[-1]):
        return False
    match line[operators[-1] + 1:]:
        case ():
            return False
        case (body,):
            return body.kind != "bracket" and not body.text.startswith("#^")
    return True


def printed_ends(template: Template, stated: int, held: Mapping[int, Ends]) -> Ends:
    """The ends of a term that a row prints: the level that the row states, and no more than what stands at an end;
    `held` has the ends of the print in each hole, by the hole's start. Where a sign at the top of the row has a level
    that no `prec` names, as `mod`, × and ∘ have, the row is as loose as that sign, whatever it states, and where the
    body of a big operator runs on, as loose there as a sum. A row that prints only its argument has the argument's
    level; one of a big operator's level that begins with the operator is closed there."""
    line = template.line
    if not line:
        return WHOLE
    first, last = _innermost(line, 0), _innermost(line, -1)
    # A sign before a minus in front takes the minus with no more than the first part of the term after it.
    begun = _innermost(line[1:], 0) if first.text in _PREFIXES and len(line) > 1 else first
    left = held[begun.start].left if begun.kind == "hole" else ATOM
    right = held[last.start].right if last.kind == "hole" and not last.scripts else ATOM
    if first is last and first.kind == "hole" and not first.scripts:
        return Ends(left, right)
    levels = [SIGNS[item.text].level for item in line if item.kind == "sign" and item.text in SIGNS]
    own = min([stated, *(level for level in levels if level not in PRECEDENCE_NAMES.values())])
    opened = own == BIG and first.kind == "operator"
    closed = own == APPLICATION and (len(line) == 1 or last.kind == "bracket")
    return Ends(min(ATOM if opened else own, left),
                min(ATOM if closed else SUM if own > SUM and _open_operator(line) else own, right))


def _scripts_clash(tex: str, scripts: str) -> bool:
    """Whether TeX refuses `scripts` after `tex`, which may end in scripts of its own: a term has one below it and one
    above. Primes are one above, together with an exponent that follows them at once."""
    line = read_line(tex)
    marks = (line[-1].scripts if line else "") + scripts
    return marks.count("_") > 1 or len(re.findall(r"'+\^?|\^", marks)) > 1


def _taken_apart(tex: str) -> bool:
    """Whether a function before `tex` would take its first bracket alone: `f (a + b)(t)` is f(a + b) at t."""
    line, goes_on = read_line(tex), False
    # The reader sees no braces, so what stands after them or on them stands after a bracket at their beginning.
    while line:
        first = line[0]
        goes_on = goes_on or len(line) > 1 or first.scripts != ""
        if first.kind != "braces":
            return goes_on and first.text in ("(", "[")
        line = first.lines[0]
    return False


def set_in(here: Place, tex: str, ends: Ends) -> tuple[str, Ends]:
    """The print `tex` as it stands in the place `here`, and its ends there: in parentheses if it is looser than the
    place asks, or in braces if TeX would refuse the scripts that follow it."""
    if not here.holds(ends) or here.argument and (not FUNCTION.holds(ends) or _taken_apart(tex)):
        return r"\left(" + tex + r"\right)", WHOLE
    if here.scripts and _scripts_clash(tex, here.scripts):
        return "{" + tex + "}", ends
    return tex, ends


# ---------------------------------------------------------------------------------------------
# A term of Lean's text.


def written_terms(node: CompoundNode) -> list[FormulaNode]:
    return [child for child in node.children if not isinstance(child, WhitespaceNode)]


# What a kind of node with no level of its own is on the page.
_KINDS: Final[Mapping[str, Ends]] = {
    "app": Ends(APPLICATION, APPLICATION), "image": Ends(APPLICATION, ATOM), "paren": WHOLE, "delim": WHOLE,
    "setBuilder": WHOLE, "ascribe": WHOLE, "coe": Ends(UNARY, UNARY), "postfixScript": Ends(POWER, POWER),
    "letExpr": Ends(LOW, LOW), "matchExpr": Ends(LOW, LOW), "tacticBlock": Ends(LOW, LOW),
}


@cache
def _on_the_page(sign: str) -> Sign | None:
    """The entry in `SIGNS` of what the page sets for Lean's `sign`."""
    line = read_line(SYMBOLS.get(sign, sign))
    return SIGNS.get(line[0].text) if _is_sign(line) else None


def _as_set(sign: str, stated: int | None) -> Sign | None:
    """What Lean's `sign` asks where the page sets it; `stated` is its level in Lean, if the checker gives one. Where Lean
    reads a sign at another level than `SIGNS` does, as ⊔, each term keeps the brackets that either reading calls for.
    `×` alone is not read as Lean reads it."""
    on_page = _on_the_page(sign)
    if stated is None or on_page is not None and on_page.level == TIMES:
        return on_page
    in_lean = infix(min(stated, APPLICATION - 1), "left" if stated == IMPLIES else "")
    if on_page is None:
        return in_lean
    return Sign(max(in_lean.before, on_page.before), max(in_lean.after, on_page.after), min(in_lean.level, on_page.level))


def _written_sign(node: CompoundNode, *, solidus: bool = False) -> Sign | None:
    """The sign that the page sets between the first and the last term of `node`, or before the last one. A division
    has one only where it is set with a `solidus`."""
    stated = IMPLIES if node.node_kind == "ringArrow" else node.prec
    if stated is None or node.node_kind not in ("infix", "group", "ringArrow", "prefix", *(["div"] if solidus else [])):
        return None
    return _as_set("" if node.node_kind == "prefix" else node.op or "", stated)


def _beside(part: FormulaNode, raw: bytes) -> Sign:
    """What a part of a notation asks of the term beside it: a sign its level, the parenthesis of a call that its
    function be whole, and anything else nothing."""
    if not isinstance(part, SymbolNode) or part.role not in ("infixRel", "infixOp", "openDelim", "other"):
        return EDGE
    return POSTFIX if part.role == "openDelim" else _as_set(raw[part.span.start:part.span.stop].decode(), part.prec) or EDGE


def written_ends(node: CompoundNode, places: Sequence[Place], held: Sequence[Ends]) -> Ends:
    """The ends of a term that no row prints; `places` are those of its written terms and `held` their ends there. The
    page sets Lean's own text as written, `a × b + c` for a × (b + c), so a term may stand bare where its place asks
    for more, and then leaves the whole as loose as itself."""
    ends = _ends(node, held)
    bare = [level for where, stood in zip(places, held) if not where.holds(stood) for level in (stood.left, stood.right)]
    return Ends(min(ends.left, *bare), min(ends.right, *bare)) if bare else ends


def _ends(node: CompoundNode, held: Sequence[Ends]) -> Ends:
    """The ends of a term each of whose terms has what its place asks for."""
    if (sign := _written_sign(node)) is not None:
        return Ends(min(sign.level, held[0].left), min(sign.level, held[-1].right))
    terms = written_terms(node)
    first, last = terms[0], terms[-1]
    if node.node_kind in ("bigOperator", "quant"):
        level = OPERATOR.level if node.node_kind == "bigOperator" else BINDER
        return Ends(ATOM if isinstance(first, SymbolNode) else level, min(level, held[-1].right))
    if node.prec is not None:
        return Ends(node.prec, node.prec)
    if node.node_kind in _KINDS:
        return _KINDS[node.node_kind]
    if len(terms) == 1:
        return held[0]
    if isinstance(last, ProjNode) and len(terms) == 2:
        return WHOLE
    if isinstance(last, SymbolNode) and last.role in ("closeDelim", "other") \
            and isinstance(first, SymbolNode) and first.role == "openDelim":
        return WHOLE
    if isinstance(last, SymbolNode) and last.role == "closeDelim":
        return CALL
    return Ends(LOW, LOW)


def written_place(node: CompoundNode, terms: Sequence[FormulaNode], index: int, outer: Place, raw: bytes, *,
                  solidus: bool, ended: bool) -> Place:
    """The place of `terms[index]`, a term of `node`, which no row prints and which stands in `outer`. `ended` says of
    a big operator that the page shows where its body ends, as an integral's `dt` does."""
    kind, first, last = node.node_kind, index == 0, index == len(terms) - 1
    before, after = None if first else _beside(terms[index - 1], raw), None if last else _beside(terms[index + 1], raw)
    if (sign := _written_sign(node, solidus=solidus)) is not None:
        return place(before and sign, after and sign, outer) if first or last else ALONE
    if kind in ("pow", "postfixScript", "image", "restriction") or isinstance(terms[-1], ProjNode):
        # The typesetter braces a base of more than one leaf.
        raised = kind in ("pow", "postfixScript") and not isinstance(terms[0], CompoundNode)
        return place(before, POSTFIX, outer, scripts="^" if raised else "") if first else ALONE
    if kind == "div" or kind == "bigOperator" and last and ended:
        return ALONE
    if kind == "bigOperator" and last:
        return place(OPERATOR, after, outer)
    if kind == "coe" and last:
        return place(infix(UNARY), after, outer)
    if kind == "app" and first:
        return place(before, POSTFIX, outer, least=APPLICATION)
    return replace(place(before, after, outer), argument=kind == "app")
