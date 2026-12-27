"""How tightly a print holds together, and how tightly the place around it holds.

With `--table` a term is printed as its row says, and Lean's own parentheses no longer show what belongs together.
Every pair that the table adds comes from one comparison, `Place.holds`: the level that a place asks for against the
level that the print in it has. Levels are on Lean's scale. Where the two are the same, the signs decide (`End.meets`).

A place is what stands on each side of a term, a sign of Lean's text or a sign of a row's template, and one function,
`place`, says what it asks for. A print has the level that its row states (`printed_ends`), or that of the term as
Lean reads it (`written_ends`). A reader sees no braces, and a row is read as its line stands on the page
(`_on_the_line`). One table, `SIGNS`, has the level of each sign on the page, whoever writes it there.
A reader takes some of them otherwise than Lean: `×` stands just below a product and keeps the brackets of one beside
it, `⊕` and `⊔` stand among the sums, and `mod` below them.
"""

from __future__ import annotations

import re
from collections.abc import Iterator, Mapping, Sequence, Set
from dataclasses import dataclass, replace
from functools import cache
from typing import Final, Literal

from render.document import CompoundNode, FormulaNode, ProjNode, SymbolNode, WhitespaceNode
from render.identifiers import GREEK_NAMES
from render.leaf_tex import SYMBOLS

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
class End:
    """One end of a print, or what a place asks of it: a level, which is how tight a sign may be there and still leave
    the print whole, and the names (`Sign.name`) of the signs that have this level. It names none where no sign could be
    taken for another, as at a script or a fraction's bar."""
    level: int
    signs: frozenset[str] = frozenset()

    def meets(self, asked: End) -> bool:
        """Whether a print that ends so may stand bare where `asked` is asked. The page does not show which of two signs
        of one level holds more tightly, so c + (x ⊔ u) and (c + x) ⊔ u both keep their brackets."""
        return self.level > asked.level \
            or self.level == asked.level and (not asked.signs or self.signs <= asked.signs)


def _loosest(*ends: End) -> End:
    level = min(end.level for end in ends)
    return End(level, frozenset(sign for end in ends if end.level == level for sign in end.signs))


@dataclass(frozen=True)
class Ends:
    """The two ends of a print. They differ where it is closed on one side only. A sign before `∑ i, f i` cannot take it
    apart, but one after it joins the body: `a ⋅ ∑ i, f i` needs no parentheses and `(∑ i, f i) ⋅ a` does. A call
    `f(x)` is closed by its own bracket, where a script after `f x` would raise x alone."""
    left: End
    right: End


def _ends_at(left: int, right: int) -> Ends:
    return Ends(End(left), End(right))


WHOLE: Final = _ends_at(ATOM, ATOM)
# A call that no row prints. `#^1` keeps its parentheses, since `\dim x(t)` could be read as a function's value at t.
CALL: Final = _ends_at(APPLICATION - 1, ATOM)


@dataclass(frozen=True)
class Sign:
    """What stands beside a term, by the level that it asks of the term before it and of the term after it; the level of
    a print that it holds together, which is as loose as its loosest sign; its name, which it shares with each sign that
    may stand beside it at that level (`_ALIKE`); and the names of the others that may stand before it (`_FOLLOWS`)."""
    before: int
    after: int
    level: int = LOW
    name: str = ""
    follows: frozenset[str] = frozenset()

    def _at(self, level: int, others: frozenset[str] = frozenset()) -> End:
        """`level`, one of the three above, with the names of the signs that may have it there, if it is the sign's own."""
        return End(level, others | {self.name} if self.name and level == self.level else frozenset())

    @property
    def own(self) -> End:
        """The end of a print that the sign holds together."""
        return self._at(self.level)

    @property
    def asks_before(self) -> End:
        """What the sign asks of the term before it."""
        return self._at(self.before, self.follows)

    @property
    def asks_after(self) -> End:
        """What the sign asks of the term after it."""
        return self._at(self.after)


def infix(level: int, regrouped: Literal["left", "right", "both", ""] = "", name: str = "") -> Sign:
    """A sign between two terms. `regrouped` is the side on which a term with the same sign would be regrouped: the right
    of a minus, since a - (b + c) is not a - b + c; the left of an arrow, since arrows are read from the right; and both
    sides of a relation, since neither (p = q) = r nor p = (q = r) is p = q = r. It is neither side where both readings
    have the same value."""
    return Sign(level + (regrouped in ("left", "both")), level + (regrouped in ("right", "both")), level, name)


# A comma, or the name of a function: nothing there asks for a level.
EDGE: Final = Sign(LOW, LOW)
# What `for every x`, `∀ x` or `fun x ↦` opens goes on to the end of the brackets that hold it, and takes in what follows
# a comma. So a term that ends in it is closed there, as `source_math` closes it in Lean's text.
COMMA: Final = Sign(BINDER + 1, LOW)
# A script, or the parenthesis that a function's argument stands in, takes the last thing before it that is whole.
POSTFIX: Final = Sign(APPLICATION + 1, LOW)
# A number or a letter right before a term multiplies it. A term with a minus in front takes brackets too, since `2-k` is
# a difference.
FACTOR: Final = Sign(PRODUCT, UNARY + 1, PRODUCT)
# Words such as ` before sunset` would be read with the last claim before them alone, and a quantifier or a negation
# there would take them into its body.
WORDS: Final = Sign(NOT + 1, NOT + 1)
# A big operator's sign, any of them: what is tighter than a sum is read into its body, and + or what is looser ends it.
OPERATOR: Final = Sign(LOW, SUM + 1, SUM, "+")


@dataclass(frozen=True)
class Place:
    """Where a term is printed: the level asked at each of its ends, the scripts that follow it (`Item`), and whether it
    is an argument set beside its function. Such an argument that a row prints has to be as whole as the function
    (`FUNCTION`); one that Lean writes, as `fun x ↦ x + 1`, has the parentheses that it needs."""
    left: End
    right: End
    scripts: str = ""
    argument: bool = False

    def holds(self, ends: Ends) -> bool:
        return ends.left.meets(self.left) and ends.right.meets(self.right)


# By itself, as within a bracket, a script or a side of a fraction: nothing there asks for a level.
ALONE: Final = Place(End(LOW), End(LOW))
# Before the arguments of an application, or the parenthesis that they stand in.
FUNCTION: Final = Place(End(APPLICATION), End(POSTFIX.before))


def place(before: Sign | None, after: Sign | None, outer: Place, *, least: int = LOW, scripts: str = "") -> Place:
    """The place between the sign `before` it and the sign `after` it, for a term of level `least` or tighter.
    A term at an end of the whole that it belongs to has no sign there (None): it stands beside what the whole does,
    whose place is `outer`."""
    def asked(end: End) -> End:
        return end if end.level >= least else End(least)

    return Place(asked(outer.left if before is None else before.asks_after),
                 asked(outer.right if after is None else after.asks_before), scripts)


# ---------------------------------------------------------------------------------------------
# The line that a template sets.


# The signs of one level that may stand side by side without brackets, since a reader takes them from the left and
# a + (b - c) has the value of a + b - c; and the names of one sign. Beside any other sign of its level a term takes
# brackets.
_ALIKE: Final[Mapping[str, str]] = {name: names.split()[0] for names in (
    r"+ - \pm ± \mp ∓", r"/ \div ÷",
    r"\leftrightarrow \Leftrightarrow \iff", r"\to \rightarrow", r"\Rightarrow \implies", r"\leftarrow \gets",
    r"\bmod \mathrm{mod}", r"\sqcup ⊔", r"\oplus ⊕", r"\boxplus ⊞", r"\dotplus ∔", r"\ominus ⊖", "∷ ::", r"* \ast ∗",
    r"\star ⋆", r"\sqcap ⊓", r"\otimes ⊗", r"\odot ⊙", r"\boxtimes ⊠", r"\ltimes ⋉", r"\rtimes ⋊") for name in names.split()}
# The names of other signs of its level that a sign may follow without brackets, a / b ⋅ c, but not come before: in ℕ,
# 2 ⋅ (1 / 2) is 0 and 2 ⋅ 1 / 2 is 1.
_FOLLOWS: Final[Mapping[str, frozenset[str]]] = {r"\cdot": frozenset({"/"}), "/": frozenset({r"\cdot"})}


def _all(sign: Sign, names: str) -> dict[str, Sign]:
    of = {name: sign.name or _ALIKE.get(name, name) for name in names.split()}
    return {name: replace(sign, name=shared, follows=_FOLLOWS.get(shared, frozenset())) for name, shared in of.items()}


# The signs that stand between two terms, each by the names that TeX and Unicode have for it. One that is missing here
# asks for nothing in a template, where `unknown_signs` names it, and has Lean's level in Lean's text.
SIGNS: Final[Mapping[str, Sign]] = {
    **_all(Sign(IMPLIES, LOW, BINDER), r"\mapsto"),
    **_all(infix(IFF), r"\leftrightarrow \Leftrightarrow \iff"),
    **_all(infix(IMPLIES, "left"), r"\to \rightarrow \Rightarrow \implies \hookrightarrow \leftarrow \gets \uparrow"
                                   r" \downarrow"),
    **_all(infix(OR), r"\lor"),
    **_all(infix(AND), r"\land"),
    **_all(infix(RELATION, "both"), r"= < > \le \leq \ge \geq \ne \neq \nleq \ngeq \nless \ngtr \in \notin \ni \subset"
                                    r" \subseteq \supset \supseteq \nsubseteq \equiv ≡ ≢ \approx ≈ \sim ∼ \simeq ≃"
                                    r" \cong ≅ \doteq ≐ \mid \nmid \prec ≺ \preceq ⪯ \preccurlyeq ≼ \succ ≻ \succeq ⪰"
                                    r" \triangleleft ◁ \trianglelefteq ⊴ \perp ⟂ \parallel ∥ :="),
    **_all(infix(MOD, "right"), r"\bmod \mathrm{mod}"),
    **_all(infix(SUM), r"+ \cup \sqcup ⊔ \oplus ⊕ \boxplus ⊞ \dotplus ∔"),
    **_all(infix(SUM, "right"), r"- \ominus ⊖ \pm ± \mp ∓"),
    **_all(infix(BIG, "left"), "∷ ::"),
    # No reader knows whether × or another sign of a product holds more tightly. And neither (A × B) × C nor A × (B × C) is
    # A × B × C.
    **_all(Sign(PRODUCT + 1, PRODUCT + 1, TIMES), r"\times ×"),
    **_all(infix(PRODUCT), r"* \cdot \ast ∗ \star ⋆ \cap \sqcap ⊓ \wedge \vee \otimes ⊗ \odot ⊙ \boxtimes ⊠ \ltimes ⋉"
                           r" \rtimes ⋊"),
    **_all(infix(PRODUCT, "right"), r"/ ⧸ \div ÷ \mathrm{div} \% \setminus \smallsetminus"),
    **_all(infix(SMUL), r"\bullet"),
    **_all(infix(APPLICATION - 1), r"\circ"),
    "|_": POSTFIX,
}
# The signs that stand before one term. A minus there takes the product after it, -(a b) being (-a) b, and nothing
# looser, nor another sign of a product's level: in ℤ, -(1 / 2) is 0 and (-1) / 2 is -1.
_PREFIXES: Final[Mapping[str, Sign]] = {
    **_all(Sign(LOW, NOT, NOT, r"\neg"), r"\neg \lnot"),
    **_all(Sign(LOW, PRODUCT, PRODUCT, r"\cdot"), r"- \pm ± \mp ∓"),
}
# The signs of the big operators, among them the integrals, whose body can end at a `dt` (`_ended`): all that Temml sets as
# one, each by its command and as a character, and the words that it sets as `\lim`. It sets `\det`, `\gcd` and `\Pr` so
# too, but these are names of functions.
_INTEGRALS: Final = frozenset(r"""
    \int ∫ \iint ∬ \iiint ∭ \iiiint ⨌ \idotsint \oint ∮ \oiint ∯ \oiiint ∰ \intclockwise ∱ \varointclockwise ∲ \intbar ⨍
    \intBar ⨎ \fint ⨏ \rppolint ⨒ \scpolint ⨓ \pointint ⨕ \sqint ⨖ \intlarhk ⨗ \intx ⨘ \intcap ⨙ \intcup ⨚ \intop \smallint
    """.split())
_OPERATORS: Final = _INTEGRALS | frozenset(r"""
    \sum ∑ \prod ∏ \coprod ∐ \bigcup ⋃ \bigcap ⋂ \bigsqcup ⨆ \bigsqcap ⨅ \bigoplus ⨁ \bigotimes ⨂ \bigodot ⨀ \bigtimes ⨉
    \bigwedge ⋀ \bigvee ⋁ \bigdoublewedge ⨈ \bigdoublevee ⨇ \biguplus \bigcupplus ⨄ \bigcupdot ⨃
    \lim \limsup \liminf \varlimsup \varliminf \injlim \projlim \varinjlim \varprojlim \plim
    \max \min \sup \inf \argmax \argmin \mathbb{E}
    """.split())
_SEPARATORS: Final = frozenset(r", ; : . & \\ \colon".split())
_LETTERS: Final = frozenset("\\" + name for name in (
    *GREEK_NAMES, *"varkappa varpi varrho varsigma aleph beth ell hbar imath jmath wp partial nabla".split()))
_ACCENTS: Final = frozenset(r"""
    \hat \widehat \tilde \widetilde \bar \overline \underline \dot \ddot \dddot \ddddot \vec \check \widecheck \breve \acute
    \grave \mathring""".split())
# Commands that make what they hold a part of a sign: under or over it, on a side of it, or in it. Whatever another command
# holds stands on the line, as in braces: that of a font, or of the space of a sign.
# The first ones here take two arguments.
_PAIRING: Final = frozenset("\\" + name for name in
                            "overset underset stackrel frac dfrac tfrac cfrac binom dbinom tbinom".split())
HOLDERS: Final = _ACCENTS | _PAIRING | frozenset("\\" + name for name in """
    overbrace underbrace overbracket underbracket overparen underparen overleftarrow overrightarrow overleftrightarrow
    overleftharpoon overrightharpoon underleftarrow underrightarrow underleftrightarrow sqrt substack boxed
    """.split())
# Commands that set a letter or a name, and those that set a term that they hold. Any other command that no table here has
# is read as a sign of unknown level, so that its row is named.
_NAMES: Final = _LETTERS | frozenset("\\" + name for name in r"""
    Re Im infty emptyset varnothing top bot prime dagger ddagger dots ldots cdots vdots ddots forall exists # $ _
    sin cos tan cot sec csc arcsin arccos arctan sinh cosh tanh coth log ln exp det dim ker hom gcd Pr arg deg
    """.split())
_TERMS: Final = _NAMES | HOLDERS | {r"\operatorname"}
# Commands that set what they hold in another font, and those that set it with the space of a sign or a letter, or as if
# it had no height. Like braces, they group it for TeX and not for the reader.
_FONTS: Final = frozenset(r"\mathrm \mathit \mathbf \mathbb \mathcal \mathscr \mathfrak \mathsf \mathtt \mathnormal"
                          r" \boldsymbol \bm \pmb".split())
_AS_SIGNS: Final = frozenset(r"\mathop \mathbin \mathrel \mathpunct".split())
_GROUPS: Final = _AS_SIGNS | frozenset(r"\mathord \mathinner \mathopen \mathclose \smash \ensuremath".split())

# `braces` are also such a command, unless `_grouped` says otherwise. `unknown` is a command that no table above has, with
# what it holds, of which a reader may see an end or none.
Kind = Literal["hole", "sign", "operator", "words", "separator", "bracket", "braces", "term", "unknown"]


@dataclass(frozen=True)
class Item:
    """One thing that a line of TeX sets: its text, by which the tables above know it; the lines that it holds, a
    bracket's or a command's arguments; the kinds of the scripts that TeX sets on it in order (`^`, `_`, `'` or `!`); and
    the line of each script that the page shows on it, which is empty for `'` and `!`. `spaced` tells whether a space is
    set before it, `bare` whether it is an argument without braces, as the 2 of `x^2` is, `ended`, of an integral, whether
    its `dt` follows, and `operates` whether a command sets the sign as a big operator, which it is before a term and not
    between two (`_on_the_line`)."""
    kind: Kind
    text: str
    start: int
    stop: int
    lines: tuple[tuple[Item, ...], ...]
    scripts: str
    spaced: bool
    bare: bool = False
    raised: tuple[tuple[Item, ...], ...] = ()
    ended: bool = False
    operates: bool = False


Line = tuple[Item, ...]

_TOKEN: Final = re.compile(r"\\(?:left|right)(?![A-Za-z])\s*(?:\\[A-Za-z]+|\\.|.)|\\[A-Za-z]+|\\.|#\^?[1-9a-z]|::|:="
                           r"|\s+|.", re.S)
_SPACES: Final = frozenset({r"\,", r"\;", r"\:", r"\!", r"\ ", "~", r"\quad", r"\qquad"})
_UNSEEN: Final = frozenset(r"\limits \nolimits \displaystyle \textstyle \scriptstyle \not \big \Big \bigl \bigr \Bigl"
                           r" \Bigr".split())
_OPENING: Final = frozenset(r"( [ \{ \langle \lfloor \lceil \lvert \lVert".split())
_CLOSING: Final = frozenset(r") ] \} \rangle \rfloor \rceil \rvert \rVert".split())
_BARS: Final = frozenset(r"| \| \vert \Vert".split())
_TEXT: Final = frozenset(r"\text \textnormal \textrm \textit \textbf \textsf \texttt \emph \mbox".split())
# The environments whose brackets a page shows.
_BRACKETED: Final = frozenset("pmatrix bmatrix Bmatrix vmatrix Vmatrix cases".split())


def _arity(text: str) -> int | None:
    """How many groups after `text` are its own arguments, for a font if it has one: None for a command that no table here
    has. Any other group stands beside it, `\\dim {x}`."""
    if text in _PAIRING:
        return 2
    if text in _TERMS - _NAMES or text in _FONTS:
        return 1
    known = text in SIGNS or text in _PREFIXES or text in _SEPARATORS or text in _NAMES or text in _OPERATORS
    return 0 if known or not text.startswith("\\") else None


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
                held = self.argument() if text in "^_" else ()
                base = items.pop() if items else _nothing(mark.start(), spaced)
                items.append(replace(base, raised=(*base.raised, held), scripts=base.scripts + text))
            else:
                items.append(self.item(spaced))
                spaced = False
        # A group that holds nothing, `{}`, is nobody's neighbor, unless a script stands on it.
        return tuple(item for item in items if item.scripts or item.kind not in ("braces", "words") or any(item.lines))

    def argument(self) -> Line:
        if self.peek() == "{":
            self.take()
            return self.line(frozenset({"}"}))
        return (replace(self.item(False), bare=True),) if self.peek() else ()

    def arguments(self, most: int | None) -> tuple[Line, ...]:
        """The groups that follow, `most` of them if that is known."""
        lines: list[Line] = []
        while self.peek() == "{" and len(lines) != most:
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

        def made(kind: Kind, name: str, *lines: Line, operates: bool = False) -> Item:
            return Item(kind, name, start, self.tokens[self.at - 1].end(), lines, "", spaced, operates=operates)

        if text.startswith("#"):
            return made("hole", text)
        if text == "{":
            line = self.line(frozenset({"}"}))
            held = _parting(line)
            return made(held.kind, held.text, line, operates=held.operates) if held else made("braces", text, line)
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
            named = self.at
            self.argument()
            environment = "".join(token[0] for token in self.tokens[named + 1:self.at - 1])
            cells = self.line(frozenset({r"\end"}))
            self.argument()
            return made("bracket" if environment in _BRACKETED else "unknown", text, cells)
        if text in _TEXT:
            return made("words", text, self.argument())
        command = text
        if text == r"\operatornamewithlimits" or text == r"\operatorname" and self.peek() == "*" and self.take():
            text, command = r"\operatorname", r"\operatorname*"
        lines = (self.argument(),) if text in _GROUPS else self.arguments(_arity(text))
        if text == r"\operatorname":
            lines = tuple(map(_as_name, lines))
        operates = command in (r"\mathop", r"\operatorname*")
        if lines and (held := _parting(lines[-1], scripted=text in HOLDERS)):
            # An accent, a label, a font or a space leaves a sign what it is, and a comma and a big operator too: `\dot{+}`,
            # `\overset{\sim}{\to}`, `\mathbin{+}`, `\operatorname{,}`, `\dot{\bigcup}`.
            return made(held.kind, held.text, *lines, operates=operates or held.operates)
        name = self.tex[start:self.tokens[self.at - 1].end()]
        kind: Kind = "operator" if name in _OPERATORS else "sign" if name in SIGNS or name in _PREFIXES \
            else "separator" if name in _SEPARATORS | _CLOSING \
            else _grouped(command, lines[0]) if lines and (text in _FONTS | _GROUPS or text == r"\operatorname") \
            else "term" if text in _TERMS | _FONTS or text.isalnum() else "unknown" if lines else "sign"
        return made(kind, name, *lines, operates=operates)

    def bracketed(self, closing: frozenset[str]) -> Line:
        """The line within a bracket, where a bar in the middle reads "such that" or "given"."""
        return tuple(replace(item, kind="separator") if item.kind == "sign" and item.text == r"\mid" else item
                     for item in self.line(closing))


def _parting(line: Line, *, scripted: bool = False) -> Item | None:
    """The sign, the comma or the big operator that `line` holds, if it holds nothing else, and no script on it unless it may
    be `scripted`."""
    match line:
        case (Item(kind="sign" | "separator" | "operator") as item,) if scripted or not item.scripts:
            return item
    return None


def _as_name(line: Line) -> Line:
    """`line` as `\\operatorname` sets it: a hyphen, a star or a solidus beside a letter belongs to a name, `ess-sup`, `C*`
    and `#1-Mod`, and is no sign."""
    def named(index: int, item: Item) -> bool:
        return item.kind == "sign" and item.text in ("-", "*", "/") and any(
            near.kind in ("term", "words") for near in line[max(index - 1, 0):index + 2])

    return tuple(replace(item, kind="term") if named(index, item) else item for index, item in enumerate(line))


def _grouped(command: str, line: Line) -> Kind:
    """What `command`, a font or one that sets a space, makes of `line`: a name or an operator of letters alone,
    `\\mathrm{dim}`, `\\operatorname{supp}` and `\\mathop{res}`, and `\\operatorname*{#1-lim}`, whose letters a hole may hold;
    a sign that no table here has, if the space of a sign goes around none, `\\mathrel{R}`; and else no more than braces do."""
    kinds = {"term" if item.text == "." else item.kind for item in _ungrouped(line)}
    if command == r"\mathop" and kinds <= {"term", "words", "operator"} \
            or command == r"\operatorname*" and not kinds & {"sign", "separator"}:
        return "operator"
    if command in _FONTS and kinds == {"term"} \
            or command == r"\operatorname" and "term" in kinds and kinds <= {"term", "words"}:
        return "term"
    return "unknown" if command in _AS_SIGNS and kinds <= {"term", "hole", "bracket"} else "braces"


def _nothing(at: int, spaced: bool) -> Item:
    """What a script stands on that has nothing before it."""
    return Item("term", "", at, at, (), "", spaced)


def read_line(tex: str) -> Line:
    """What `tex` sets in its line, as TeX groups it. A closing bracket that nothing opened only separates."""
    return _Reader(tex).line()


def _ended(line: Line, index: int) -> bool:
    """Whether the row sets a term after the body of the big operator at `index` of `line`, as an integral's `dt`."""
    return line[index].text in _INTEGRALS and len(line) > index + 2 \
        and line[index + 2].kind not in ("sign", "operator", "separator", "words", "unknown")


def _ungrouped(line: Line) -> Line:
    """`line` without its braces: what they hold stands in the line itself, and a script on them on the last of it. Only
    where an integral's body ends, the braces around that tell."""
    items: list[Item] = []
    for index, item in enumerate(line):
        if item.kind != "braces":
            items.append(replace(item, ended=_ended(line, index)))
            continue
        held = _ungrouped(item.lines[0])
        if item.operates and all(part.kind == "sign" for part in held):
            held = tuple(replace(part, operates=True) for part in held)
        items += [replace(held[0], spaced=held[0].spaced or item.spaced), *held[1:]] if held else []
        if item.raised:
            base = items.pop() if items else _nothing(item.start, item.spaced)
            items.append(replace(base, raised=base.raised + item.raised))
    return tuple(items)


def _begins(line: Line, index: int) -> bool:
    """Whether item `index` of `line` has no term before it, which a sign there would join to the next one."""
    return index == 0 or line[index - 1].kind in ("sign", "operator", "separator", "words")


def _on_the_line(line: Line) -> Line:
    """`line` as the page shows it: nobody sees its braces. A sign with a script that begins it, `\\boxtimes_{k} T_k`, is the
    big operator that joins terms with this sign, and so is one that `\\mathop` sets where no term stands before it,
    `= \\mathop{\\sqcup} S`. Between two terms it is no more than the sign, and a minus in front of one is no operator."""
    shown = _ungrouped(line)

    def is_operator(index: int, item: Item) -> bool:
        return item.kind == "sign" and item.text not in _PREFIXES and (
            item.operates and _begins(shown, index) or index == 0 and item.raised != () and item.text in SIGNS)

    return tuple(replace(item, kind="operator") if is_operator(index, item) else item for index, item in enumerate(shown))


# ---------------------------------------------------------------------------------------------
# A term that a row prints.


@dataclass(frozen=True)
class Hole:
    """A hole of a template, `#k` or `#^k` at `start:stop`, and its place. A `#` that begins no hole has the key `#`,
    which no row may use. A `bare` hole is an argument without braces, of which TeX would take the first letter alone,
    so it gets braces when it is filled. A comma or a semicolon parts a `listed` hole from other terms of its line."""
    key: str
    caret: bool
    start: int
    stop: int
    place: Place
    bare: bool
    listed: bool


@dataclass(frozen=True)
class Template:
    """A row's TeX, read once: its line as the page shows it, and its holes from left to right."""
    tex: str
    line: Line
    holes: tuple[Hole, ...]


def read_template(tex: str) -> Template:
    line = read_line(tex)
    return Template(tex, _on_the_line(line), tuple(sorted(_holes(line, ALONE), key=lambda hole: hole.start)))


def _multiplies(item: Item) -> bool:
    """Whether what follows `item` is multiplied by it: it sets a number or one letter, in any font, under any accent."""
    command = re.match(r"\\[A-Za-z]+", item.text)
    if not (item.lines and command and command[0] in _ACCENTS | _FONTS):
        return item.kind == "term" and (item.text.isalnum() or item.text in _LETTERS)
    match _on_the_line(item.lines[0]):
        case ():
            return False
        case (held,):
            return _multiplies(held)
        case several:
            return all(part.text.isdigit() for part in several)


def _sign(line: Line, index: int) -> Sign | None:
    """The sign at `index` of `line`, before one term or between two, None if no table here has it."""
    return _begins(line, index) and _PREFIXES.get(line[index].text) or SIGNS.get(line[index].text)


def _top_signs(line: Line) -> Iterator[tuple[str, Sign | None]]:
    """What parts the terms of `line`, each with its name: signs, and words and separators, which no table here has. A
    sign by itself, `\\star`, parts nothing, and neither does the bar of `f|_U`, which is a script. A command that no
    table here has counts as such a sign, and what parts its arguments may part the line too."""
    for index, item in enumerate(line):
        if item.kind == "unknown":
            yield item.text, None
            for argument in item.lines:
                # What stands before it tells a minus between two terms from one in front.
                yield from _top_signs(line[max(index - 1, 0):index] + _on_the_line(argument))
        elif item.kind in ("sign", "words", "separator") and len(line) > 1:
            sign = _sign(line, index)
            if sign != POSTFIX:
                yield sign.name if sign else item.text, sign


def loosest_sign(template: Template) -> int:
    """The level of the loosest sign at the top of a row, ATOM if no table here has one that stands there."""
    return min((sign.level for _, sign in _top_signs(template.line) if sign), default=ATOM)


def _before(line: Line, index: int) -> Sign | None:
    """What stands before item `index` of `line`, None at its beginning."""
    if index == 0:
        return None
    item = line[index - 1]
    if item.kind == "sign":
        return _sign(line, index - 1) or EDGE
    if item.kind == "operator":
        return EDGE if item.ended else OPERATOR
    return FACTOR if _multiplies(item) else WORDS if item.kind == "words" else EDGE


def _after(line: Line, index: int) -> Sign | None:
    """What stands after item `index` of `line`, None at its end."""
    if line[index].raised:
        return POSTFIX
    if index + 1 == len(line):
        return None
    item = line[index + 1]
    if item.kind == "bracket" and item.text in ("(", "[") and not item.spaced:
        return POSTFIX
    if item.kind == "separator" and item.text in (",", ";"):
        return COMMA
    return SIGNS.get(item.text, EDGE) if item.kind == "sign" else WORDS if item.kind == "words" else EDGE


def _is_list(line: Line) -> bool:
    """Whether a comma or a semicolon parts what `line` sets."""
    return any(item.kind == "separator" and item.text in (",", ";") for item in line)


def _holes(line: Line, outer: Place, listed: bool = False) -> Iterator[Hole]:
    line = _on_the_line(line)
    listed = listed or _is_list(line)
    for index, item in enumerate(line):
        caret = item.text.startswith("#^")
        here = place(_before(line, index), _after(line, index), outer, least=APPLICATION if caret else LOW,
                     scripts=item.scripts)
        if item.kind == "hole":
            yield Hole(item.text[-1], caret, item.start, item.stop, here, item.bare, listed)
        # What a command that no table here has holds may stand where the command does.
        shown = item.kind == "unknown"
        for inner in item.lines:
            yield from _holes(inner, Place(here.left, here.right) if shown else ALONE, shown and listed)
        for script in item.raised:
            yield from _holes(script, ALONE)


def unknown_signs(line: Line, names: Set[str]) -> Iterator[Item]:
    """What stands beside a hole of `line`, a row as TeX groups it, and may leave a loose argument there without brackets:
    a sign that no table here has, words, and a big operator after the hole. A hole `#^k` gives such an argument brackets,
    one of `names`, by its key, holds nothing but a name, and whoever writes `{#k}` wants no note."""
    def braced(line: Line) -> Iterator[int]:
        """Where each hole that has braces of its own begins."""
        for item in line:
            match item.lines[0] if item.kind == "braces" else ():
                case (Item(kind="hole", start=start),) if item.text == "{":
                    yield start
                case held:
                    yield from braced(held)

    shown, unnamed = _on_the_line(line), frozenset(braced(line))
    for index, item in enumerate(shown):
        if item.kind == "hole" and item.start not in unnamed and not item.text.startswith("#^") and item.text[-1] not in names:
            before, after = shown[max(index - 1, 0):index], shown[index + 1:index + 2]
            yield from (near for near in before + after if near.kind in ("words", "unknown")
                        or near.kind == "sign" and near.text not in SIGNS and near.text not in _PREFIXES)
            yield from (near for near in after if near.kind == "operator")
    for item in line:
        for inner in item.lines + item.raised:
            yield from unknown_signs(inner, names)


def _open_operator(line: Line) -> bool:
    """Whether the body of a big operator runs to the end of `line`, where a product that follows is read into it, however
    tight that body is. A `dt` ends an integral's, and a bracket ends at its own end, `\\max(#1, #2)`. A command that no
    table here has may show the operator that it holds."""
    def operates(item: Item) -> bool:
        return item.kind == "operator" or item.kind == "unknown" and any(
            operates(held) for argument in item.lines for held in _on_the_line(argument))

    operators = [index for index, item in enumerate(line) if operates(item)]
    if not operators or line[operators[-1]].ended:
        return False
    match line[operators[-1] + 1:]:
        case ():
            return False
        case (body,) if line[operators[-1]].kind == "operator":
            return body.kind != "bracket"
    return True


def printed_ends(template: Template, stated: int, held: Mapping[int, Ends]) -> Ends:
    """The ends of a term that a row prints: the level that the row states, and no more than what stands at an end;
    `held` has the ends of the print in each hole, by the hole's start. Where a sign at the top of the row has a level
    that no `prec` names, as `mod`, × and ∘ have, the row is as loose as that sign, whatever it states, and where the
    body of a big operator runs on, as loose there as a sum. The signs that are as loose as the row stand at each end,
    also those that no table here has. A row that prints only its argument has the argument's level; one of a big
    operator's level that begins with the operator is closed there."""
    return _row_ends(template.line, stated, held) if template.line else WHOLE


def _row_ends(line: Line, stated: int, held: Mapping[int, Ends]) -> Ends:
    """`printed_ends` of a row whose line is `line`."""
    def ends_of(item: Item) -> Ends:
        """The ends of the print in a hole. Each argument of a command that no table here has may be all that it shows."""
        if item.kind == "hole":
            return held[item.start]
        shown = [_row_ends(_on_the_line(argument), stated, held) for argument in item.lines if argument] \
            if item.kind == "unknown" else []
        return Ends(_loosest(WHOLE.left, *(ends.left for ends in shown)), _loosest(WHOLE.right, *(ends.right for ends in shown)))

    first, last = line[0], line[-1]
    # A sign before a minus in front takes the minus with no more than the first part of the term after it.
    left = ends_of(line[1] if first.text in _PREFIXES and len(line) > 1 else first).left
    right = WHOLE.right if last.raised else ends_of(last).right
    if len(line) == 1 and first.kind == "hole" and not first.raised:
        return Ends(left, right)
    signs = tuple(_top_signs(line))
    level = min([stated, *(sign.level for _, sign in signs if sign and sign.level not in PRECEDENCE_NAMES.values())])
    own = End(level, frozenset(name for name, sign in signs if sign is None or sign.level <= level))
    opened = level == BIG and first.kind == "operator"
    closed = level == APPLICATION and (len(line) == 1 or last.kind == "bracket")
    body = OPERATOR.own if _open_operator(line) else own
    return Ends(_loosest(WHOLE.left if opened else own, left), _loosest(*([WHOLE.right] if closed else [own, body]), right))


def _scripts_clash(tex: str, scripts: str) -> bool:
    """Whether TeX refuses `scripts` after `tex`, which may end in scripts of its own: a term has one below it and one
    above. Primes are one above, together with an exponent that follows them at once."""
    line = read_line(tex)
    marks = (line[-1].scripts if line else "") + scripts
    return marks.count("_") > 1 or len(re.findall(r"'+\^?|\^", marks)) > 1


def _taken_apart(tex: str) -> bool:
    """Whether a function before `tex` would take its first bracket alone: `f (a + b)(t)` is f(a + b) at t."""
    line = _on_the_line(read_line(tex))
    return bool(line) and line[0].text in ("(", "[") and (len(line) > 1 or line[0].raised != ())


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
    "app": _ends_at(APPLICATION, APPLICATION), "image": _ends_at(APPLICATION, ATOM), "paren": WHOLE, "delim": WHOLE,
    "setBuilder": WHOLE, "ascribe": WHOLE, "coe": _ends_at(UNARY, UNARY), "postfixScript": _ends_at(POWER, POWER),
    "letExpr": _ends_at(LOW, LOW), "matchExpr": _ends_at(LOW, LOW), "tacticBlock": _ends_at(LOW, LOW),
}


@cache
def _on_the_page(sign: str) -> Sign | None:
    """The entry in `SIGNS` of what the page sets for Lean's `sign`."""
    shown = _parting(read_line(SYMBOLS.get(sign, sign)))
    return SIGNS.get(shown.text) if shown else None


def _as_set(sign: str, stated: int | None) -> Sign | None:
    """What Lean's `sign` asks where the page sets it; `stated` is its level in Lean, if the checker gives one. Where Lean
    reads a sign at another level than `SIGNS` does, as ⊔, each term keeps the brackets that either reading calls for.
    `×` alone is not read as Lean reads it."""
    on_page = _on_the_page(sign)
    if stated is None or on_page is not None and on_page.level == TIMES:
        return on_page
    in_lean = infix(min(stated, APPLICATION - 1), "left" if stated == IMPLIES else "", sign)
    if on_page is None:
        return in_lean
    return replace(on_page, before=max(in_lean.before, on_page.before), after=max(in_lean.after, on_page.after),
                   level=min(in_lean.level, on_page.level))


def _written_sign(node: CompoundNode, *, solidus: bool = False) -> Sign | None:
    """The sign that the page sets between the first and the last term of `node`, or before the last one. A division
    has one only where it is set with a `solidus`."""
    stated = IMPLIES if node.node_kind == "ringArrow" else node.prec
    if stated is None or node.node_kind not in ("infix", "group", "ringArrow", "propArrow", "prefix",
                                                *(["div"] if solidus else [])):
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
    bare = [end for where, stood in zip(places, held) if not where.holds(stood) for end in (stood.left, stood.right)]
    return Ends(_loosest(ends.left, *bare), _loosest(ends.right, *bare))


def _ends(node: CompoundNode, held: Sequence[Ends]) -> Ends:
    """The ends of a term each of whose terms has what its place asks for."""
    if (sign := _written_sign(node)) is not None:
        return Ends(_loosest(sign.own, held[0].left), _loosest(sign.own, held[-1].right))
    terms = written_terms(node)
    first, last = terms[0], terms[-1]
    if node.node_kind in ("bigOperator", "quant"):
        own = OPERATOR.own if node.node_kind == "bigOperator" else End(BINDER)
        return Ends(End(ATOM) if isinstance(first, SymbolNode) else own, _loosest(own, held[-1].right))
    if node.prec is not None:
        return _ends_at(node.prec, node.prec)
    if node.node_kind == "app" and held[-1].right.level <= NOT:
        # `f fun x ↦ a` and `f ¬p` end in an argument that Lean lets run on, so what follows would be read into it.
        return Ends(End(APPLICATION), held[-1].right)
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
    return _ends_at(LOW, LOW)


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
