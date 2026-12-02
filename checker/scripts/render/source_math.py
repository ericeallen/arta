"""Typeset written Lean mathematics without replacing it by equivalent notation.

Both publication and preview typeset the written tokens, including every type ascription,
coercion and cast. Parsing never authorizes deleting tokens or renaming constants.
Explicit notation tables remain opt-in. Layout may add what a written group needs to read as it
parses: the parentheses of a set's image, `T '' E` as T(E), and of a power's applied base, `f x ^ n`
as (f x)ⁿ, or numeric projection, `p.1 ^ 2` as (p.1)², each around the same written tokens.
One constant is displayed by rule rather than by name: `EuclideanTuple n F` as Fⁿ
(`euclidean_tuple_replacements`).
"""

from __future__ import annotations

import re
import unicodedata
from dataclasses import dataclass, field
from typing import Final

from render.lean_terms import (INFIX, ParseError, Token, added_infix, division_bounds,
                               exponent_base_start, exponent_end, image_bounds, infix_rule,
                               is_application, is_negation, parse_declaration_binders, parse_term,
                               postfix_base_start, tokenize)
from render.source_comments import Comment, comments_in, without_comments
from render.identifiers import GREEK_NAMES
from render.token_check import (Emission, RuleEmission, ScriptGroupEmission, SourceReplacement,
                               TokenEmission, check_tokens)


# A chain's later link, `= c`: a relation, then the side it relates to the link before.
CHAIN_LINK: Final = re.compile(r"^(=|≠|<|>|≤|≥|∈|∉|⊆|⊂|∣|≡|→|↔|⇒|⇔)\s+(.*)$", re.DOTALL)


def _read_side(formula: str) -> str:
    """What the term reader reads of a formula slot: a chain's later link has no left side to
    read, so its right side stands for it; any other formula is its whole self."""
    link = CHAIN_LINK.match(formula)
    return link.group(2) if link else formula


def reads_as_written(layout: str, formula: str) -> bool:
    """Whether the text reader reads `formula` where `layout`, the written source holding it with
    its line breaks and indentation, writes it: a match nested in an alternative is ended by
    layout, which `formula`, its rows joined, has lost."""
    try:
        written = [t for t in tokenize(layout) if t.kind != "eof"]
        wanted = [(t.kind, t.text) for t in tokenize(formula) if t.kind != "eof"]
    except ParseError:
        return False
    for i in range(len(written) - len(wanted) + 1):
        if wanted and [(t.kind, t.text) for t in written[i:i + len(wanted)]] == wanted:
            start, end = written[i].start, written[i + len(wanted) - 1].end
            column = start - (layout.rfind("\n", 0, start) + 1)
            try:
                parse_term(layout[start:end], column=column)
            except ParseError:
                return False
            return True
    return False


@dataclass(frozen=True)
class SourceContext:
    """Recognized formulas and comments, before physical layout splits their text.

    Its queries are pure functions of the fields and the fragment, and a page asks them again
    for each repetition of a fragment: a chain's every `= x` link. Each is answered once per
    instance, and each recognized formula tokenized at most once, so that a page costs time
    linear in its formulas' lengths, not cubic. The memos live and die with the instance."""
    source: str
    formulas: tuple[tuple[int, int], ...] = ()
    comments: tuple[Comment, ...] = ()
    _bounds: dict[tuple[int, int], tuple[frozenset[int], frozenset[int]]] = field(
        default_factory=dict, init=False, repr=False, compare=False)
    _recognized: dict[str, bool] = field(default_factory=dict, init=False, repr=False,
                                         compare=False)
    _comment_fragments: dict[str, tuple[Comment, ...] | None] = field(
        default_factory=dict, init=False, repr=False, compare=False)

    @staticmethod
    def of(source: str, formulas: tuple[str, ...], *, binders: str = "",
           layout: str = "") -> SourceContext:
        """`source`'s `formulas`, recognized where the text reader reads them; `layout` is the
        same text as written, with its line breaks and indentation, for a formula only layout
        disambiguates."""
        recognized: list[tuple[int, int]] = []
        cursor = 0
        for formula in formulas:
            start = source.find(formula, cursor)
            if start < 0:
                # Grammar readers can retain line breaks where the proof reader joined
                # rows. Whitespace inside strings is significant: require equal tokens.
                pattern = r"\s+".join(re.escape(word) for word in formula.split())
                match = re.search(pattern, source[cursor:]) if pattern else None
                if match is None:
                    continue
                start = cursor + match.start()
                written = match.group()
                try:
                    if [(t.kind, t.text) for t in tokenize(written)] != [
                            (t.kind, t.text) for t in tokenize(formula)]:
                        continue
                except ParseError:
                    continue
            else:
                written = formula
            try:
                parse_term(_read_side(written))
                recognized.append((start, start + len(written)))
            except ParseError:
                if reads_as_written(layout, _read_side(written)):
                    recognized.append((start, start + len(written)))
                # Unsupported syntax remains unread.
            cursor = start + len(written)
        if binders and (start := source.find(binders)) >= 0:
            try:
                parse_declaration_binders(binders)
                recognized.append((start, start + len(binders)))
            except ParseError:
                pass
        return SourceContext(source, tuple(recognized), comments_in(source))

    def token_bounds(self, a: int, b: int) -> tuple[frozenset[int], frozenset[int]]:
        """Where the tokens of the formula `source[a:b]` begin and end, relative to `a`."""
        if (bounds := self._bounds.get((a, b))) is None:
            tokens = tokenize(self.source[a:b])
            bounds = (frozenset(token.start for token in tokens),
                      frozenset(token.end for token in tokens))
            self._bounds[(a, b)] = bounds
        return bounds

    def recognizes(self, source: str) -> bool:
        """A whole token range inside a recognized formula remains math across line breaks."""
        if (known := self._recognized.get(source)) is not None:
            return known
        if not source:
            return False
        matches: list[bool] = []
        cursor = 0
        while (start := self.source.find(source, cursor)) >= 0:
            end = start + len(source)
            belongs = False
            for a, b in self.formulas:
                if a <= start < end <= b:
                    starts, ends = self.token_bounds(a, b)
                    belongs = ((start - a in starts
                                or any(c.start <= start < c.end for c in self.comments))
                               and (end - a in ends
                                    or any(c.start < end <= c.end for c in self.comments)))
                    if belongs:
                        break
            matches.append(belongs)
            cursor = end
        recognized = bool(matches) and all(matches)
        self._recognized[source] = recognized
        return recognized

    def comment_fragment(self, source: str) -> tuple[Comment, ...] | None:
        """Keep the known comment boundary when a physical row cuts through its prose."""
        if source in self._comment_fragments:
            return self._comment_fragments[source]
        # An ambiguous boundary raises, and is not remembered: asked again, it raises again.
        projected = self._comment_fragment(source)
        self._comment_fragments[source] = projected
        return projected

    def _comment_fragment(self, source: str) -> tuple[Comment, ...] | None:
        choices: list[tuple[Comment, ...]] = []
        cursor = 0
        while source and (start := self.source.find(source, cursor)) >= 0:
            end = start + len(source)
            choices.append(tuple(Comment(max(c.start, start) - start, min(c.end, end) - start,
                                         c.kind, c.closed) for c in self.comments
                                 if c.start < end and c.end > start))
            cursor = end
        if not choices:
            return None
        if not all(spans == choices[0] for spans in choices):
            raise ParseError("ambiguous source comment boundary")
        return choices[0]


# A dependent sum's sign is an operator like ∑, `Σ m : ℕ, F m`: the thin space it brings keeps it
# from reading as the letter Σ multiplying its bound name.
DEPENDENT_SUM: Final = r"\mathop{\Sigma}"
# A conjunction and a disjunction take a relation's thick space on each side, not a binary
# operator's medium one, which sets them too close to the formulas they join.
LOGICAL_OPERATORS: Final = {"∧": r"\mathrel{\land}", "∨": r"\mathrel{\lor}"}
# TeX and Temml give a relation in a script no space at all, so there the space is explicit.
_SCRIPT_LOGICAL_OPERATORS: Final = {"∧": r"\;\mathord{\land}\;", "∨": r"\;\mathord{\lor}\;"}
_SYMBOLS: Final = {
    "{": r"\{", "}": r"\}", "⦃": r"\{\!\{", "⦄": r"\}\!\}",
    "⟨": r"\langle", "⟩": r"\rangle", "⟪": r"\langle\!\langle", "⟫": r"\rangle\!\rangle",
    "‹": r"\mathopen{\text{‹}}", "›": r"\mathclose{\text{›}}",
    "\\": r"\setminus", "%": r"\%", "#": r"\#", "&": r"\&", "_": r"\_",
    "→": r"\to", "↔": r"\leftrightarrow", "⇒": r"\Rightarrow", "⇔": r"\Leftrightarrow",
    "→+*": r"\mathrel{\mathord{\to}\mathord{+}\mathord{*}}",
    "→+": r"\mathrel{\mathord{\to}\mathord{+}}", "→*": r"\mathrel{\mathord{\to}\mathord{*}}",
    "≃+*": r"\mathrel{\mathord{\simeq}\mathord{+}\mathord{*}}",
    "=>": r"\mathrel{\text{=>}}", ":=": r"\mathrel{:=}", "↦": r"\mapsto",
    "::": r"\mathbin{::}", "++": r"\mathbin{++}", "==": r"\mathrel{==}", "!=": r"\mathrel{!=}",
    "&&": r"\mathbin{\&\&}", "||": r"\mathbin{||}", ">>=": r"\mathbin{>>=}", "<$>": r"\mathbin{<\$>}",
    "<|>": r"\mathbin{<|>}", "←": r"\leftarrow",
    **LOGICAL_OPERATORS, "¬": r"\neg", "∀": r"\forall", "∃": r"\exists", "Π": r"\Pi",
    "Σ": DEPENDENT_SUM,
    "∃!": r"\exists!", "∈": r"\in", "∉": r"\notin", "≠": r"\ne", "≤": r"\le", "≥": r"\ge",
    "⊆": r"\subseteq", "⊂": r"\subset", "⊇": r"\supseteq", "⊃": r"\supset",
    "∑": r"\sum", "∏": r"\prod", "∫": r"\int", "⋃": r"\bigcup", "⋂": r"\bigcap",
    "⨅": r"\bigsqcap", "⋃₀": r"\bigcup_{0}",
    "⊈": r"\nsubseteq", "⊄": r"\nsubset", "⊉": r"\nsupseteq", "⊅": r"\nsupset",
    # Temml decomposes \not\equiv; the literal keeps the written ≢ as one relation glyph.
    "≰": r"\nleq", "≱": r"\ngeq", "≮": r"\nless", "≯": r"\ngtr", "≢": r"\mathrel{≢}",
    "∣": r"\mid", "∤": r"\nmid", "∪": r"\cup", "∩": r"\cap", "∅": r"\emptyset",
    "∘": r"\circ", "∘ₗ": r"\mathbin{\circ_{l}}", "*ᵥ": r"\mathbin{*_{v}}",
    "⬝ᵥ": r"\mathbin{\cdot_{v}}", "•": r"\mathbin{\bullet}", "*": r"\mathbin{*}", "⋅": r"\cdot",
    "↾": r"\mathbin{\upharpoonright}", "↥": "↥", "↑": r"\uparrow", "⇑": r"\Uparrow",
    "‖": r"\Vert", "⌊": r"\lfloor", "⌋": r"\rfloor", "⌈": r"\lceil", "⌉": r"\rceil",
    "→ₗ[": r"\to_{l}[", "→ₐ[": r"\to_{a}[", "≃ₗ[": r"\simeq_{l}[", "≃ₐ[": r"\simeq_{a}[",
    "![": "![", "[X]": "[X]", "⊤": r"\top", "⊥": r"\bot", "∞": r"\infty",
    # A list's low dots are an item among commas: as an inner atom, TeX would put a thin space
    # between them and the comma after (`f 0, … , f m`).
    "…": r"\mathord{\ldots}", "⋯": r"\cdots",
}
_WRITTEN_SCRIPTS: Final = {
    "⁻¹": "-1", "⁻¹'": r"-1\prime", "ˣ": r"\times", "ᶜ": "c", "∗": "*",
    "⟂": r"\perp", "ᗮ": r"\perp", "ᵗ": "t", "ʹ": r"\prime", "⁰": "0", "†": r"\dagger",
}
_PRIMES: Final = frozenset({"ʹ"})
_OPENING_BRACKETS: Final = frozenset("([{⟨")
_CLOSING_BRACKETS: Final = frozenset(")]}⟩")
_SETS: Final = {"ℕ": "N", "ℤ": "Z", "ℚ": "Q", "ℝ": "R", "ℂ": "C"}
_SUBSCRIPTS: Final = str.maketrans("₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎", "0123456789+-=()")
_ACCENTS: Final = {"\u0300": "grave", "\u0301": "acute", "\u0302": "hat", "\u0303": "tilde",
                  "\u0304": "bar", "\u0306": "breve", "\u0307": "dot", "\u0308": "ddot",
                  "\u030a": "mathring", "\u030c": "check"}


def _escape(text: str) -> str:
    return "".join({"\\": r"\backslash", "{": r"\{", "}": r"\}", "_": r"\_",
                    "%": r"\%", "#": r"\#", "&": r"\&", "$": r"\$",
                    "^": r"\textasciicircum{}", "~": r"\textasciitilde{}"}.get(c, c) for c in text)


def _escape_text(text: str) -> str:
    """A literal's characters inside `\\text`, where TeX's `\\backslash` is math only."""
    return _escape(text).replace(r"\backslash", r"\textbackslash{}")


def char_tex(text: str) -> str:
    """A character literal as written, `'a'`, its quotes straight: `\\artaquote` is defined
    for LuaLaTeX (markup.py) and Temml (tex_to_mathml.mjs), whose text mode would curl them."""
    return r"{\artaquote\text{" + _escape_text(text) + r"}\artaquote}"


# Fortress's rule makes a name that spells a Greek letter that letter, and the letter's own glyph:
# `epsilon` beside a written `ε` is one symbol, though TeX's `\\epsilon` is the lunate ϵ.
_SPELLED_GREEK: Final = {"epsilon": r"\varepsilon", "phi": r"\varphi"}


def _upright(text: str, rendered: str) -> str:
    """The name `text`, already `rendered` to TeX, as an upright word."""
    if name_breaks(text):
        # Each part its own upright run, a candidate break after each dot.
        return r"\mathrm{" + rendered.replace(".", ".}" + BREAK_NAME + r"\mathrm{") + "}"
    return r"\mathrm{" + rendered + "}"


def _code_name(text: str) -> str:
    """A name that is code, a tactic's or a field's: its letters as written, neither a Greek letter
    nor a subscript. A single letter stays a variable's."""
    if len(text) == 1 and text.isalpha():
        return text
    return _upright(text, _escape(text))


def _variable(tex: str) -> bool:
    """Whether a name's TeX is a variable's: set as a letter, not as an upright word."""
    return r"\mathrm" not in tex


def _name(text: str) -> str:
    if text in _SETS:
        return rf"\mathbb{{{_SETS[text]}}}"
    if text in ("ℝ≥0", "ℝ≥0∞"):
        # One type token: keep its written baseline, without relation spacing or breaks.
        return r"\mathbb{R}\mathord{\ge}0" + (r"\infty" if text.endswith("∞") else "")
    # Fortify typography changes glyphs and digit placement, never a name to a synonym.
    if text in _SPELLED_GREEK:
        return _SPELLED_GREEK[text]
    if text in GREEK_NAMES:
        return "\\" + text
    # A projection's variable is that variable, `z.re` as z in `z = 0`; what follows it is a field.
    # A capitalized word before a dot is a namespace, whatever it spells: `Pi.single`. A letter with
    # a prime or a subscript is no word: `Q'.map` is the map of the Q' beside it, set as that Q'.
    head, dot, field_path = text.partition(".")
    if dot and head and field_path \
            and not (head[0].isupper() and len(head.rstrip("'₀₁₂₃₄₅₆₇₈₉")) > 1) \
            and _variable(variable := _name(head)):
        # One group, so that a script after it sits on the whole projection.
        return "{" + variable + "." + _code_name(field_path) + "}"
    # A prime marks a variant of its name, `v'` of v (Fortress, as `notation.identifier`): the
    # name is set as it would be alone, the primes after it.
    primes = len(text) - len(text.rstrip("'"))
    if primes and text.rstrip("'"):
        return _name(text.rstrip("'")) + "'" * primes
    # An unused binder, `∑ _k`: the variable it would be, after its mark.
    if len(text) > 1 and text[0] == "_" and text[1:].isalpha():
        return r"\_" + _name(text[1:])
    # Written subscripts are subscripts. A digit is one only on a variable's name: `Fin.elim0` and
    # `pow_two2` are a library's names, whose digits are spelling.
    script = re.search(r"[₀-₉₊₋₌₍₎]+$", text) or (
        re.search(r"[0-9₀-₉₊₋₌₍₎]+$", text) if not re.search(r"[._]", text) else None)
    if script and script.start():
        return _name(text[:script.start()]) + "_{" + script[0].translate(_SUBSCRIPTS) + "}"
    letters: list[str] = []
    for char in text:
        if char in _ACCENTS and letters:
            letters[-1] = "\\" + _ACCENTS[char] + "{" + letters[-1] + "}"
        else:
            letters.append(_escape(char))
    rendered = "".join(letters)
    bases = [char for char in text if not unicodedata.combining(char)]
    if len(bases) == 1 and bases[0].isalpha():
        return rendered
    return _upright(text, rendered)


# No line break here: `\\nobreak` in print and no HTML chunk boundary (markup.py).
NOBREAK: Final = r"\artanobreak"
# A line may break here, its end ragged in print or between HTML MathML chunks (markup.py).
# Print penalties prefer an operator or relation outside brackets, then an application's
# argument boundary, then an operator, comma or argument inside a bracketed group. HTML
# uses the same boundaries where each resulting chunk remains balanced TeX.
BREAK: Final = r"\artabreak"
BREAK_BETWEEN: Final = r"\artabreakbetween"
BREAK_INSIDE: Final = r"\artabreakinside"
# A line may break after a dot of a qualified name longer than LONG_NAME
# characters, `Corpus.Semantics.Term.Plan.eval_bindAll`, which no line may otherwise hold.
BREAK_NAME: Final = r"\artabreakname"
LONG_NAME: Final = 24
PRINT_MARKS: Final = (NOBREAK, BREAK, BREAK_BETWEEN, BREAK_INSIDE, BREAK_NAME)
# A qualified name: dotted parts, each an identifier's.
QUALIFIED_NAME: Final = re.compile(r"(?<![\w.'])[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)+")


def name_breaks(text: str) -> frozenset[int]:
    """The positions of the dots in `text` after which a line may break: those of each
    qualified name longer than LONG_NAME characters."""
    return frozenset(match.start() + i for match in QUALIFIED_NAME.finditer(text)
                     if len(match[0]) > LONG_NAME for i, c in enumerate(match[0]) if c == ".")
# A formula or bracketed group longer than this may not fit its available width. This
# exposes candidate breaks; the typesetter measures the actual line. Nested scopes and
# calculation cells can be far narrower than a page, so groups need the same candidates
# as whole formulas. Small atoms such as `(ℓ + 1)` remain indivisible.
LONG_FORMULA: Final = 40
# A group this short fits any cell, so a function and its argument in it stay whole: `(d j)`.
SHORT_GROUP: Final = 20
# What a line may break after: the binary operators and relations, a function's `↦`, a field's
# `:=`, an alternative's `=>`.
_BREAK_AFTER: Final = frozenset(INFIX) | {"↦", ":=", "=>"}


_PRINT_MARK: Final = re.compile("|".join(re.escape(mark) + r"(?![A-Za-z]) ?" for mark in PRINT_MARKS))


def without_print_marks(tex: str) -> str:
    """`tex` without layout marks, for a converter that consumes complete formulas."""
    return _PRINT_MARK.sub("", tex)
# Brackets, to find the bracket a bar stands directly inside.
_OPENERS: Final = frozenset({"(", "[", "{", "⟨", "![", "⦃", "⟪"})
_CLOSERS: Final = frozenset({")", "]", "}", "⟩", "⦄", "⟫"})


def alternative_bars(tokens: list[Token]) -> frozenset[int]:
    """The indices of the bars that begin a match's alternatives or separate their patterns,
    `| .a .. | .b .. => t`, which a text sets as a relation, as it does a set-builder's bar: the
    bars outside brackets from the formula's start, if it begins with one, or from a `with`, up to
    the alternative's `=>`; and, in an alternative's body, a bar outside brackets after an
    operand, with no absolute value open, that a later `=>` follows. None without a `=>`."""
    depth = 0
    at_depth: list[int] = []
    for i, token in enumerate(tokens):
        sym = token.text if token.kind == "sym" else None
        if sym in _CLOSERS:
            depth = max(0, depth - 1)
        if not depth:
            at_depth.append(i)
        if sym in _OPENERS:
            depth += 1
    arrows = [j for j in at_depth if tokens[j].kind == "sym" and tokens[j].text == "=>"]
    if not arrows:
        return frozenset()
    bars: set[int] = set()
    patterns = tokens[0].kind == "sym" and tokens[0].text == "|"
    absolute = False
    closed: int | None = None  # the bar that closed an absolute value, itself an operand's end
    for i in at_depth:
        token = tokens[i]
        if token.kind == "ident" and token.text == "with":
            patterns = True
        elif token.kind == "sym" and token.text == "=>":
            patterns, absolute = False, False
        elif token.kind == "sym" and token.text == "|":
            after_operand = i > 0 and (_operand_end(tokens[i - 1]) or closed == i - 1)
            if patterns:
                bars.add(i)
            elif absolute:
                absolute, closed = False, i
            elif after_operand and any(j > i for j in arrows):
                bars.add(i)
                patterns = True
            else:
                absolute = True
    return frozenset(bars)


def set_builder_bars(tokens: list[Token]) -> frozenset[int]:
    """The indices of the bars that separate a set-builder's binder from its condition,
    `{u : V | p}`, which a text sets as a relation (LaTeX's `\\mid`). Every other bar belongs
    to an absolute value: it closes one if one is open at its bracket depth, and opens one
    otherwise. A set-builder bar is the first bar directly inside `{` that follows an operand,
    so `|x|` in `{x | |x| < 1}` is an absolute value."""
    bars: set[int] = set()
    alternatives = alternative_bars(tokens)
    # Per open bracket: the bracket, whether an absolute value is open, whether its bar is seen.
    frames: list[tuple[str, bool, bool]] = [("", False, False)]
    after_operand = False
    for i, token in enumerate(tokens):
        if i in alternatives:
            after_operand = False
            continue
        sym = token.text if token.kind == "sym" else None
        if sym in _OPENERS:
            frames.append((token.text, False, False))
        elif sym in _CLOSERS and len(frames) > 1:
            frames.pop()
        elif sym == "|":
            bracket, open_abs, seen = frames[-1]
            if open_abs:
                frames[-1] = (bracket, False, seen)
                after_operand = True  # `|x|` is an operand, as in `{|x| | p}`
                continue
            if bracket == "{" and not seen and after_operand:
                bars.add(i)
                frames[-1] = (bracket, False, True)
            else:
                frames[-1] = (bracket, True, seen)
        after_operand = token.kind in ("ident", "num", "proj", "str", "char", "name") or sym in _CLOSERS
    return frozenset(bars)


def bracketed_operators(tokens: list[Token]) -> frozenset[int]:
    """The indices of the infix operators inside brackets, after which a line must not break:
    a text breaks `u (ℓ + 1) ≤ …` after a relation or a sum's `+`, never inside `(ℓ + 1)`."""
    operators: set[int] = set()
    depth = 0
    for i, token in enumerate(tokens):
        if token.kind != "sym":
            continue
        if token.text in _OPENERS:
            depth += 1
        elif token.text in _CLOSERS:
            depth = max(0, depth - 1)
        elif depth and infix_rule(token.text) is not None:
            operators.add(i)
    return frozenset(operators)


def enclosing_groups(tokens: list[Token], end: int) -> list[tuple[int, int] | None]:
    """For each token, the source range of the innermost bracketed group it is inside, or None at
    the top: an opening bracket is outside its group, a closing one inside. A group the text
    leaves open, as a physical row of a longer formula does, runs to `end`."""
    stack: list[int] = []
    opened: list[int | None] = []
    closes: dict[int, int] = {}
    for i, token in enumerate(tokens):
        sym = token.text if token.kind == "sym" else None
        if sym in _CLOSERS and stack:
            opened.append(stack[-1])
            closes[stack.pop()] = token.end
            continue
        opened.append(stack[-1] if stack else None)
        if sym in _OPENERS:
            stack.append(i)
    return [None if o is None else (tokens[o].start, closes.get(o, end)) for o in opened]


def _operand_end(token: Token) -> bool:
    """Whether `token` ends an operand, so that an operator after it is binary, not prefix."""
    return token.kind in ("ident", "num", "proj", "str", "char", "name") or token.text in _CLOSERS \
        or token.text in _WRITTEN_SCRIPTS or token.text in ("!", "?")


def break_after(tokens: list[Token], i: int, group: tuple[int, int] | None,
                long_formula: bool) -> str | None:
    """The candidate after operator, relation or comma `i`: an outer break in a long
    formula, or a costlier inner break in a long group. Short bracketed atoms such as
    `(ℓ + 1)` stay together. The typesetter, not source length, decides whether to break."""
    token = tokens[i]
    if token.kind != "sym" or i == 0 or not _operand_end(tokens[i - 1]):
        return None
    long = group is not None and group[1] - group[0] > LONG_FORMULA
    if token.text in _BREAK_AFTER or token.text in added_infix():
        if group is None:
            return BREAK if long_formula else None
        return BREAK_INSIDE if long else NOBREAK
    if token.text == "," and long:
        return BREAK_INSIDE
    return None


def quoted_name_tex(text: str) -> str:
    """A name literal, `` `this ``, as written, backquotes and all, in the typewriter face: each
    backend's `\\artaname` keeps the backquote a backquote (markup.py)."""
    return r"\artaname{" + _escape(text) + "}"


def is_restriction(tokens: list[Token], i: int) -> bool:
    """Whether `tokens[i]` is the bar of a restriction, `T|_U` or `T |_ U`: a `|` after an
    operand, an identifier beginning with `_` written against it, as the term reader reads it,
    and not a match's wildcard `|_ =>`."""
    if not (0 < i and i + 1 < len(tokens) and tokens[i].kind == "sym" and tokens[i].text == "|"):
        return False
    marker, previous = tokens[i + 1], tokens[i - 1]
    if marker.kind != "ident" or not marker.text.startswith("_") or marker.start != tokens[i].end:
        return False
    if marker.text == "_" and (i + 2 >= len(tokens) or tokens[i + 2].text in ("=>", "eof")):
        return False
    return previous.kind in ("ident", "num") and previous.text != "with" or previous.text in (")", "]", "}")


def _token(token: Token, source: str) -> str:
    if token.kind == "name":
        return quoted_name_tex(token.text)
    if token.kind == "ident":
        if source[token.start:token.start + 1] == "«":
            return r"\text{" + _escape(source[token.start:token.end]) + "}"
        return _name(token.text)
    if token.kind == "proj":
        # A field's name is a library's, whatever it spells: `.re`, `.epsilon`, `.elim0`.
        return "." + _code_name(token.text)
    if token.kind == "str":
        return r'\text{"' + _escape_text(token.text) + '"}'
    if token.kind == "char":
        return char_tex(token.text)
    if token.kind == "num":
        return number_tex(token.text)
    if token.text in added_infix():
        return _declared_operator(token.text)
    return _SYMBOLS.get(token.text, _escape(token.text))


def number_tex(spelling: str) -> str:
    """Keep bases, separators and scientific exponents literal, without math operators
    or italic letters inside the number. Ordinary decimals keep their existing face."""
    if re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", spelling):
        return spelling
    return r"\text{\texttt{" + _escape_text(spelling) + "}}"


# Lean's relations stand at 50 and looser, its operations tighter (Lean's `Notation.lean`).
_LOOSEST_OPERATION: Final = 51


def _declared_operator(symbol: str) -> str:
    """An operator's own glyph, spaced as its declared precedence says it is: a relation or an
    operation."""
    rule = infix_rule(symbol)
    operation = rule is not None and rule.prec >= _LOOSEST_OPERATION
    return (r"\mathbin{" if operation else r"\mathrel{") + _escape(symbol) + "}"


def source_tex(source: str, *, comments: tuple[Comment, ...] | None = None,
               replacements: tuple[SourceReplacement, ...] = ()) -> str:
    """Typeset every written token and independently check its emitted contribution."""
    comments = comments_in(source) if comments is None else comments
    if any(not comment.closed for comment in comments):
        raise ParseError("unterminated comment")
    tokens = tokenize(without_comments(source, comments))[:-1]
    emitted: list[Emission] = []
    tex = _tokens_tex(tokens, source, comments, 0, len(source), emitted=emitted, replacements=replacements)
    check_tokens(source, emitted, tex, comments=comments)
    return tex


def let_body_starts(tokens: list[Token], source: str, column: int = 0) -> tuple[int, ...]:
    """The tokens that begin a `let`'s body on a later row of `source`, whose first character is at
    `column`: `let a := f x`, then `g y` at or left of that `let`. Lean's application stops there
    (`checkColGt`: an argument lies right of the position the formula saved), so the row is no
    argument of the value. Reading tokens without their rows, a text reader would take it for one."""
    starts: list[int] = []
    pending: list[tuple[int, int]] = []  # each open `let`: its bracket depth and its column
    depth = 0
    for i, token in enumerate(tokens):
        line = source.rfind("\n", 0, token.start) + 1
        if line and i and source.rfind("\n", tokens[i - 1].end, token.start) >= 0 and pending \
                and tokens[i - 1].text != ":=" and pending[-1] == (depth, pending[-1][1]) \
                and token.start - line <= pending[-1][1]:
            starts.append(i)
            pending.pop()
        if token.kind == "sym" and token.text in _OPENERS:
            depth += 1
        elif token.kind == "sym" and token.text in _CLOSERS:
            depth = max(0, depth - 1)
            pending = [opened for opened in pending if opened[0] <= depth]
        elif token.kind == "ident" and token.text == "let":
            pending.append((depth, token.start - line + (column if not line else 0)))
    return tuple(starts)


def script_spans(source: str, *, column: int = 0) -> tuple[tuple[int, int], ...]:
    """Written powers, fractions, images and postfix marks kept with their complete operands.
    `column` is where `source` begins in its row: a `let`'s value is an operand no further than
    its row, whatever could read as its argument after it (`let_body_starts`)."""
    tokens = tokenize(without_comments(source))
    starts = let_body_starts(tokens, source, column)
    spans: list[tuple[int, int]] = []
    for first_token, stop_token in zip((0, *starts), (*starts, len(tokens) - 1)):
        end = tokens[stop_token].start
        region = [*tokens[first_token:stop_token], Token("eof", "", end, end)]
        for i, token in enumerate(region):
            if token.kind != "sym":
                continue
            if token.text == "^":
                first = exponent_base_start(region, i)
                stop = exponent_end(region, i + 1)
                spans.append((region[first].start, region[stop - 1].end))
            elif token.text == "/":
                first, stop = division_bounds(region, i)
                spans.append((region[first].start, region[stop - 1].end))
            elif token.text == "''":
                first, stop = image_bounds(region, i)
                spans.append((region[first].start, region[stop - 1].end))
            elif token.text in _WRITTEN_SCRIPTS:
                first = postfix_base_start(region, i)
                spans.append((region[first].start, token.end))
    return tuple(spans)


def _comments_tex(comments: tuple[Comment, ...], source: str, start: int, end: int) -> str:
    """Comments remain unchecked text beside the written mathematics."""
    return " ".join(r"\artacomment{" + _escape(source[comment.start:comment.end]).replace(
        r"\backslash", r"\textbackslash{}").replace("-", "-{}").replace("'", "'{}").replace("`", "`{}")
        + "}" for comment in comments
        if start <= comment.start < comment.end <= end)


def _encloses_whole_script(script: list[Token]) -> bool:
    """Whether the script is one parenthesized term: not a tuple, not `()`, not `(a) ^ (b)`."""
    if len(script) < 3 or script[0].text != "(" or script[-1].text != ")":
        return False
    depth = 0
    for position, token in enumerate(script):
        if token.text in _OPENING_BRACKETS:
            depth += 1
        elif token.text in _CLOSING_BRACKETS:
            depth -= 1
            if depth == 0 and position < len(script) - 1:
                return False
        elif token.text == "," and depth == 1:
            return False
    return depth == 0


def _without_script_group(script: list[Token], emitted: list[Emission]) -> list[Token]:
    """A superscript or subscript already groups, so a pair around all of it is not printed: `T ^ (n + 1)` sets T^{n + 1}. An image's operand is grouped by the parentheses
    the page sets for it: `T '' (A ∪ B)` sets T(A ∪ B)."""
    while _encloses_whole_script(script):
        emitted.append(ScriptGroupEmission(script[0], script[-1]))
        script = script[1:-1]
    return script


# Symbols that are whole operands: `flip x ∅ i` applies flip to three arguments.
_OPERAND_SYMBOLS: Final = frozenset({"∅", "⊤", "⊥", "∞"})
# What may end an operand and what may begin an argument after it, with space between them.
_ENDS_OPERAND: Final = frozenset({")", "]", "}", "⟩", "⟫", "..", *_OPERAND_SYMBOLS})
_BEGINS_ARGUMENT: Final = frozenset({"(", "[", "{", "⟨", "⟪", "![", "..", *_OPERAND_SYMBOLS})
_TERM_KINDS: Final = frozenset({"ident", "num", "proj", "name", "str", "char"})


def _cut_by_prose(tokens: list[Token]) -> bool:
    """Whether a formula closes a bracket it never opened: prose interrupts the group."""
    depth = 0
    for token in tokens:
        if token.kind == "sym" and token.text in _OPENERS:
            depth += 1
        elif token.kind == "sym" and token.text in _CLOSERS:
            depth -= 1
            if depth < 0:
                return True
    return False


_RING_ARROWS: Final = {"→ₗ[": r"\mathord{\to}_{l}[", "→ₐ[": r"\mathord{\to}_{a}[",
                       "≃ₗ[": r"\mathord{\simeq}_{l}[", "≃ₐ[": r"\mathord{\simeq}_{a}["}


def _closing_bracket(tokens: list[Token], opening: int) -> int | None:
    """The index of the bracket that closes the one `tokens[opening]` opens, if this slot holds it."""
    depth = 1
    for index in range(opening + 1, len(tokens)):
        if tokens[index].kind == "sym" and (tokens[index].text in _OPENERS
                                            or tokens[index].text in _RING_ARROWS):
            depth += 1
        elif tokens[index].kind == "sym" and tokens[index].text in _CLOSERS:
            depth -= 1
            if depth == 0:
                return index
    return None


def _numeric_projection(token: Token) -> bool:
    """Whether `token` is a tuple's index, `.1`: an exponent beside it would read as part of a
    number, `bc.1²` as bc.12."""
    return token.kind == "proj" and token.text.isdigit()


def _keyword(token: Token) -> bool:
    """A conditional's words, which read as words in a formula: `if j < k then s j else 0`."""
    return token.kind == "ident" and token.text in ("if", "then", "else")


def _written_space(previous: Token, token: Token) -> str | None:
    """The space that a written gap between two tokens is on the page, if any. `if` and `then`
    are words and take a word's space, not an application's thin one; so does a hole, since
    `_ _` with a thin space between reads as one token."""
    if _keyword(previous):
        return r"\;"
    if previous.text in ("∑", "∏", "Σ") and token.text.startswith("_"):
        # `∑ _k`: a low line against the sign would read as a script on it.
        return r"\,"
    if _keyword(token):
        # After a bar too: a bar before `then` can only close, and an opening one holds no keyword.
        return r"\;" if _operand_end(previous) or previous.text in ("‖", "|") else None
    if (previous.kind in _TERM_KINDS or previous.text in _ENDS_OPERAND) and (
            (token.kind in _TERM_KINDS and token.kind != "proj") or token.text in _BEGINS_ARGUMENT):
        return r"\;" if "_" in (previous.text, token.text) else r"\,"
    return None


def tactic_tokens(tokens: list[Token]) -> frozenset[int]:
    """The tokens of a `by` block: from `by` to the end of its bracket, or of the formula. A
    tactic's name is Lean's, whatever it spells: `by omega` is no ω."""
    inside: set[int] = set()
    depth = 0
    start_depth: int | None = None
    for i, token in enumerate(tokens):
        if token.kind == "sym" and token.text in _OPENERS:
            depth += 1
        elif token.kind == "sym" and token.text in _CLOSERS:
            depth = max(0, depth - 1)
            if start_depth is not None and depth < start_depth:
                start_depth = None
        if start_depth is None and token.kind == "ident" and token.text == "by":
            start_depth = depth
        if start_depth is not None:
            inside.add(i)
    return frozenset(inside)


# Axler's coordinate space 𝐅ⁿ with its Euclidean inner product.
# The Axler corpus states it with the book synonym `EuclideanTuple n F` (Corpus/Axler/
# InnerCarriers.lean), and the page shows it as the book writes it, F with a superscript n. This is
# the renderer's display of one constant, in HTML and print alike; the language is unchanged. The
# constant's token is accounted for by the rule (`RuleEmission`), and each argument is typeset from
# its own written tokens and checked as its own formula.
EUCLIDEAN_TUPLE: Final = frozenset({"EuclideanTuple", "Corpus.Axler.EuclideanTuple"})
EUCLIDEAN_TUPLE_RULE: Final = "EuclideanTuple n F displayed as Fⁿ"


def _argument_end(tokens: list[Token], i: int) -> int | None:
    """The index after the argument beginning at token `i`: a name, a numeral, or a parenthesized
    group; None if no such argument begins there."""
    if i >= len(tokens):
        return None
    if tokens[i].kind in ("ident", "num") and tokens[i].text not in EUCLIDEAN_TUPLE:
        return i + 1
    if tokens[i].text == "(":
        close = _closing_bracket(tokens, i)
        return None if close is None else close + 1
    return None


def _span_tex(source: str, span: list[Token]) -> str:
    """The written tokens of `span` typeset and checked as a formula of their own."""
    return source_tex(source[span[0].start:span[-1].end])


def euclidean_tuple_replacements(tokens: list[Token], source: str) -> tuple[SourceReplacement, ...]:
    """Each `EuclideanTuple n F` among `tokens`, set as F with the superscript n. A whole
    parenthesized exponent is grouped by the script itself, as a power's is; a parenthesized base
    keeps its parentheses. An occurrence without both arguments is set as written."""
    found: list[SourceReplacement] = []
    i = 0
    while i < len(tokens):
        exponent_end = (_argument_end(tokens, i + 1)
                        if tokens[i].kind == "ident" and tokens[i].text in EUCLIDEAN_TUPLE else None)
        base_end = _argument_end(tokens, exponent_end) if exponent_end is not None else None
        if exponent_end is None or base_end is None:
            i += 1
            continue
        exponent, base = tokens[i + 1:exponent_end], tokens[exponent_end:base_end]
        if len(exponent) > 1:
            exponent = exponent[1:-1]
        tex = "{" + _span_tex(source, base) + "}^{" + _span_tex(source, exponent) + "}"
        found.append(SourceReplacement(tokens[i].start, base[-1].end, tex, EUCLIDEAN_TUPLE_RULE))
        i = base_end
    return tuple(found)


def _tokens_tex(tokens: list[Token], source: str, comments: tuple[Comment, ...], start: int, end: int,
                *, emitted: list[Emission], replacements: tuple[SourceReplacement, ...] = (),
                script: bool = False) -> str:
    """`script` is an exponent's, where TeX breaks no line anyway."""
    with_eof = [*tokens, Token("eof", "", end, end)]
    bars = set_builder_bars(tokens) | alternative_bars(tokens)
    tactics = tactic_tokens(tokens)
    groups = enclosing_groups(tokens, end)
    long_formula = bool(tokens) and tokens[-1].end - tokens[0].start > LONG_FORMULA
    pieces: list[str] = []
    starts: dict[int, int] = {}
    cursor = start

    def applied(first: int, stop: int) -> bool:
        """Whether the tokens from `first` before `stop` are a function applied to arguments."""
        return is_application(without_comments(source, comments)[tokens[first].start:tokens[stop - 1].end])

    substitutions = {replacement.start: replacement for replacement in replacements}
    for display in euclidean_tuple_replacements(tokens, source):
        # An explicitly selected notation rule over the same written tokens takes precedence.
        if not any(other.start < display.end and display.start < other.end
                   for other in replacements):
            substitutions[display.start] = display
    # The index of the token after the last superscript set, written or raised: a script on the
    # operand that ends there would otherwise merge with it.
    superscript_end = -1
    i = 0
    while i < len(tokens):
        token = tokens[i]
        note = _comments_tex(comments, source, cursor, token.start)
        if note:
            pieces.append(note)
        starts[i] = len(pieces)
        if replacement := substitutions.get(token.start):
            stop = i
            while stop < len(tokens) and tokens[stop].end <= replacement.end:
                starts[stop] = len(pieces)
                stop += 1
            if stop == i or tokens[stop - 1].end != replacement.end or not replacement.rule:
                raise ValueError("notation replacement must consume complete written tokens")
            pieces.append(replacement.tex)
            emitted.append(RuleEmission(tuple(tokens[i:stop]), replacement.tex, replacement.rule))
            cursor = replacement.end
            i = stop
            continue
        if token.kind == "sym" and token.text in _WRITTEN_SCRIPTS:
            superscripted = superscript_end == i
            if (note or superscripted) and i:
                # The comment belongs between the written base and its postfix mark.
                # Invisible grouping keeps that mark attached across the prose. A base that
                # already ends in a superscript shows its group: `a⁻¹⁻¹` is (a⁻¹)⁻¹, since
                # a^{-1 -1} reads as a⁻².
                first = starts[postfix_base_start(with_eof, i)]
                inner = " ".join(pieces[first:])
                pieces[first:] = ["{( " + inner + " )}" if superscripted else "{" + inner + "}"]
                starts = {index: min(position, first) for index, position in starts.items()}
            # Only a run of primes shares one script, as f″ does; any other mark is its own.
            scripts: list[str] = []
            while (i < len(tokens) and tokens[i].kind == "sym"
                   and tokens[i].text in _WRITTEN_SCRIPTS):
                if scripts and (_comments_tex(comments, source, cursor, tokens[i].start)
                                or not (tokens[i].text in _PRIMES and tokens[i - 1].text in _PRIMES)):
                    break
                scripts.append(_WRITTEN_SCRIPTS[tokens[i].text])
                emitted.append(TokenEmission(tokens[i], scripts[-1]))
                cursor = tokens[i].end
                i += 1
            pieces.append("^{" + " ".join(scripts) + "}")
            superscript_end = i
            continue
        if is_restriction(tokens, i):
            # Axler's restriction `T|_U` (the term reader's `|_`): its operand is a subscript to
            # the bar, as LADR sets T|_U. Lexing `|_` as one token would steal a match's wildcard.
            marker = tokens[i + 1]
            pieces.append(r"\vert")
            emitted.append(TokenEmission(token, r"\vert"))
            if marker.text != "_":
                # `T|_U`: the operand is the rest of the identifier the underscore begins.
                piece = "_{" + _name(marker.text[1:]) + "}"
                pieces.append(piece)
                emitted.append(TokenEmission(marker, piece))
                cursor = marker.end
                i += 2
            else:
                # `T |_ U`: the operand is the complete term after it, as a power's exponent is.
                stop = exponent_end(with_eof, i + 2)
                cursor = tokens[stop - 1].end
                pieces.append("_{" + _tokens_tex(_without_script_group(tokens[i + 2:stop], emitted),
                                                 source, comments, marker.end, cursor,
                                                 emitted=emitted, replacements=replacements,
                                                 script=True) + "}")
                emitted.append(TokenEmission(marker, "_{"))
                i = stop
            continue
        if token.kind == "sym" and token.text in ("^", "/") and len(tokens) == 1 and not script:
            # An operator named alone, Axler's `grouping as ^ does`: its character, as written,
            # since there is no operand to raise or to set over another.
            piece = r"\text{\textasciicircum}" if token.text == "^" else "/"
            pieces.append(piece)
            emitted.append(TokenEmission(token, piece))
            cursor = token.end
            i += 1
            continue
        if token.kind == "sym" and token.text == "/":
            try:
                base, stop = division_bounds(with_eof, i)
            except ParseError:
                if not _cut_by_prose(tokens):
                    raise
                # `⟪(the list e 0, …) k, f j⟫ / c`: the family's words are prose, so this formula
                # holds only part of the numerator, and no fraction can be built around them.
                pieces.append("/")
                emitted.append(TokenEmission(token, "/"))
                cursor = token.end
                i += 1
                continue
            first = starts[base]
            numerator = " ".join(pieces[first:])
            cursor = tokens[stop - 1].end
            denominator = _tokens_tex(tokens[i + 1:stop], source, comments, token.end, cursor,
                                      emitted=emitted, replacements=replacements, script=True)
            pieces[first:] = [r"\frac{" + numerator + "}{" + denominator + "}"]
            starts = {index: min(position, first) for index, position in starts.items()}
            emitted.append(TokenEmission(token, r"\frac"))
            i = stop
            continue
        if token.kind == "sym" and token.text in _RING_ARROWS \
                and (close := _closing_bracket(tokens, i)) is not None:
            # The ring is the arrow's, `≃ₐ[ℂ]`: set apart from it, as a relation's space would, it
            # reads as a bracket beginning the next operand. So the whole is the relation, and the
            # arrow inside it an ordinary symbol, which brings no space of its own.
            ring = _tokens_tex(tokens[i + 1:close], source, comments, token.end, tokens[close].start,
                               emitted=emitted, replacements=replacements, script=True)
            arrow = _RING_ARROWS[token.text]
            pieces.append(r"\mathrel{" + arrow + " " + ring + " ]}")
            emitted.append(TokenEmission(token, arrow))
            emitted.append(TokenEmission(tokens[close], "]"))
            cursor = tokens[close].end
            i = close + 1
            continue
        if token.kind == "sym" and token.text == "''" and i:
            # A set's image, `T '' E`, as the books write it, T(E) (Axler 7.99): two primes on T
            # would read as a second derivative.
            base, stop = image_bounds(with_eof, i)
            if applied(base, i):
                first = starts[base]
                pieces[first:] = ["( " + " ".join(pieces[first:]) + " )"]
                starts = {index: min(position, first) for index, position in starts.items()}
            cursor = tokens[stop - 1].end
            pieces.append("(")
            emitted.append(TokenEmission(token, "("))
            pieces.append(_tokens_tex(_without_script_group(tokens[i + 1:stop], emitted), source,
                                      comments, token.end, cursor, emitted=emitted,
                                      replacements=replacements, script=script))
            pieces.append(")")
            i = stop
            continue
        if token.kind == "sym" and token.text == "^":
            # Invisible grouping preserves the actual base. An application's grouping shows: in
            # `f x ^ n`, f applied to x is raised, which set as f xⁿ would read as f applied to xⁿ.
            # So does a numeric projection's: `bc.1 ^ 2` is (bc.1)², since bc.1² reads as one
            # number. So does a base ending in a superscript: `a⁻¹ ^ 2` is (a⁻¹)², since a⁻¹²
            # reads as one script, and `S + T∗ ^ n` is S + (T∗)ⁿ.
            base = exponent_base_start(with_eof, i)
            # A primed name's prime is already a superscript, which Temml refuses a second of.
            if i - base > 1 or note or pieces[-1].endswith("'"):
                first = starts[base]
                inner = " ".join(pieces[first:])
                grouped = applied(base, i) or _numeric_projection(tokens[i - 1]) \
                    or superscript_end == i
                pieces[first:] = ["{( " + inner + " )}" if grouped else "{" + inner + "}"]
                starts = {index: min(position, first) for index, position in starts.items()}
            # Applications and grouped/nested exponents keep their complete written operand.
            stop = exponent_end(with_eof, i + 1)
            cursor = tokens[stop - 1].end
            pieces.append("^{" + _tokens_tex(_without_script_group(tokens[i + 1:stop], emitted),
                                             source, comments, token.end, cursor,
                                             emitted=emitted, replacements=replacements, script=True) + "}")
            emitted.append(TokenEmission(token, "^{"))
            i = stop
            superscript_end = i
            continue
        if i:
            previous = tokens[i - 1]
            gap = source[previous.end:token.start]
            space = _written_space(previous, token) if gap and gap.isspace() else None
            if space is not None:
                pieces.append(space)
                # Scripts never break. A group that fits the full page may exceed a calculation
                # cell or an indented scope, so a group's argument boundaries are a last resort;
                # TeX measures the actual width and prefers outer breaks. A short group stays
                # whole, a function with its argument.
                group = groups[i]
                if script or not long_formula or _keyword(previous):
                    pass
                elif _keyword(token):
                    # A conditional's clause, `then a`, breaks before its word.
                    pieces.append(BREAK if group is None else BREAK_INSIDE)
                elif group is None:
                    pieces.append(BREAK_BETWEEN)
                elif group[1] - group[0] > SHORT_GROUP:
                    pieces.append(BREAK_INSIDE)
        # Lean's Boolean `!b` is set as an ordinary symbol, as `¬` is: TeX's `!` is a closing
        # one, after which `a && !b` would lose the space around `&&`.
        # A tactic block's names are Lean's, not mathematics.
        piece = (r"\mid" if i in bars else r"\mathord{!}" if is_negation(tokens, i)
                 else _code_name(token.text) if i in tactics and token.kind == "ident"
                 and source[token.start:token.start + 1] != "«"
                 else _SCRIPT_LOGICAL_OPERATORS[token.text]
                 if script and token.kind == "sym" and token.text in _SCRIPT_LOGICAL_OPERATORS
                 else _token(token, source))
        pieces.append(piece)
        emitted.append(TokenEmission(token, piece))
        if not script and i not in bars and i + 1 < len(tokens) \
                and (mark := break_after(tokens, i, groups[i], long_formula)) is not None:
            pieces.append(mark)
        cursor = token.end
        i += 1
    if note := _comments_tex(comments, source, cursor, end):
        pieces.append(note)
    return " ".join(pieces)
