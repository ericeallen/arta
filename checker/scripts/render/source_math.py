"""Typeset the checker's formula trees without replacing written mathematics by equivalent notation.

`formula_tex` walks a `FormulaNode` (`render.document`): every leaf's spelling is the source's own
bytes, sliced by its span, and every structural decision comes from the node kind the checker
assigned from Lean's syntax kind. Nothing here tokenizes or parses Lean. Every written token is set,
including every type ascription, coercion and cast. Layout adds only what a written group needs
to read as it parses, around the same written tokens: the parentheses of a set's image, `T '' E`
as T(E); of a power's applied base, `f x ^ n` as (f x)ⁿ; of a numeric projection's, `p.1 ^ 2` as
(p.1)²; of a base that already carries a script, `a⁻¹ ^ 2` as (a⁻¹)²; and of a big operator or its
body, where a reader could not see how far the body goes (`added_brackets`). It drops only the
parentheses that group a whole exponent, image operand, restriction operand or limit, or the whole
top or bottom of a fraction: the script, the image's own parentheses or the bar shows what they
group. A big operator's range stands at its sign, and an integral ends in dt: `token_check` has the
table of the places that stand for signs. One constant is displayed by rule:
`EuclideanTuple n F` as Fⁿ. An explicit notation table (`--table`) replaces matched subtrees
(`table_check.table_replacements`).

Each node kind on which layout may add or drop a parenthesis or reorder is assigned by an exact
Lean syntax kind in the writer (`ArtaCli/RenderDocument.lean`): `pow`, `image`, `postfixScript`,
`restriction`, `app` (for `EuclideanTuple`), `paren`, and a numeric `proj`. A `bigOperator` alone is
known by the tokens of its notation, since books declare ranges of their own.
"""

from __future__ import annotations

import re
import unicodedata
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Final

from render.document import (BigOperator, ByteSpan, CharNode, CommentNode, CompoundNode, FormulaNode, IdentNode,
                             NumNode, ProjNode, QuotedNameNode, RawSourceNode, StrNode, SymbolNode,
                             WhitespaceNode, big_operator)
from render.identifiers import GREEK_NAMES
from render.token_check import (DIFFERENTIAL, EUCLIDEAN_TUPLE, IMAGE, LOWER_LIMIT, LOWERED, NEXT_ROW, POWER_OF_A_FIELD,
                                RAISED, RANGE, SIDE_OF_A_BAR, UPPER_LIMIT, Emission, Place, Placed, check_tokens,
                                only_groups)

# A dependent sum's sign is an operator like ∑, `Σ m : ℕ, F m`: the thin space it brings keeps it
# from reading as the letter Σ multiplying its bound name.
DEPENDENT_SUM: Final = r"\mathop{\Sigma}"
# A conjunction and a disjunction take a relation's thick space on each side, not a binary
# operator's medium one, which sets them too close to the formulas they join.
LOGICAL_OPERATORS: Final = {"∧": r"\mathrel{\land}", "∨": r"\mathrel{\lor}"}
# TeX and Temml give a relation in a script no space at all, so there the space is explicit.
_SCRIPT_LOGICAL_OPERATORS: Final = {"∧": r"\;\mathord{\land}\;", "∨": r"\;\mathord{\lor}\;"}
SYMBOLS: Final = {
    "{": r"\{", "}": r"\}", "⦃": r"\{\!\{", "⦄": r"\}\!\}",
    "⟨": r"\langle", "⟩": r"\rangle", "⟪": r"\langle\!\langle", "⟫": r"\rangle\!\rangle",
    "‹": r"\mathopen{\text{‹}}", "›": r"\mathclose{\text{›}}",
    "\\": r"\setminus", "%": r"\%", "#": r"\#", "&": r"\&", "_": r"\_",
    "→": r"\to", "↔": r"\leftrightarrow", "⇒": r"\Rightarrow", "⇔": r"\Leftrightarrow",
    "↪": r"\hookrightarrow",
    "→+*": r"\mathrel{\mathord{\to}\mathord{+}\mathord{*}}",
    "→+": r"\mathrel{\mathord{\to}\mathord{+}}", "→*": r"\mathrel{\mathord{\to}\mathord{*}}",
    "≃+*": r"\mathrel{\mathord{\simeq}\mathord{+}\mathord{*}}",
    "≃*": r"\mathrel{\mathord{\simeq}\mathord{*}}", "≃+": r"\mathrel{\mathord{\simeq}\mathord{+}}",
    "=>": r"\mathrel{\text{=>}}", ":=": r"\mathrel{:=}", "↦": r"\mapsto",
    "::": r"\mathbin{::}", "++": r"\mathbin{++}", "==": r"\mathrel{==}", "!=": r"\mathrel{!=}",
    "&&": r"\mathbin{\&\&}", "||": r"\mathbin{||}", ">>=": r"\mathbin{>>=}", "<$>": r"\mathbin{<\$>}",
    "<|>": r"\mathbin{<|>}", "←": r"\leftarrow",
    **LOGICAL_OPERATORS, "¬": r"\neg", "∀": r"\forall", "∃": r"\exists", "Π": r"\Pi",
    "Σ": DEPENDENT_SUM,
    "∃!": r"\exists!", "∈": r"\in", "∉": r"\notin", "≠": r"\ne", "≤": r"\le", "≥": r"\ge",
    "⊆": r"\subseteq", "⊂": r"\subset", "⊇": r"\supseteq", "⊃": r"\supset",
    "∑": r"\sum", "∏": r"\prod", "∫": r"\int", "⋃": r"\bigcup", "⋂": r"\bigcap",
    "⨆": r"\bigsqcup", "⨅": r"\bigsqcap", "lim": r"\lim", "⋃₀": r"\bigcup_{0}",
    # The prime belongs to the sign, so that a range in a display stands beneath both.
    "∑'": r"\mathop{{\sum}'}", "∏'": r"\mathop{{\prod}'}",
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


def _escape_symbol(text: str) -> str:
    """A symbol's characters in mathematics, where TeX has a caret and a tilde only as text, shows no
    blank, and would read a letter after `\\backslash` as part of its name."""
    return r" \; ".join(re.split(r"\s+", _escape(text))).replace(
        r"\textasciicircum{}", r"\text{\textasciicircum}").replace(
        r"\textasciitilde{}", r"\text{\textasciitilde}").replace(r"\backslash", r"\backslash ")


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


def quoted_name_tex(text: str) -> str:
    """A name literal, `` `this ``, as written, backquotes and all, in the typewriter face: each
    backend's `\\artaname` keeps the backquote a backquote (markup.py)."""
    return r"\artaname{" + _escape(text) + "}"



def number_tex(spelling: str) -> str:
    """Keep bases, separators and scientific exponents literal, without math operators
    or italic letters inside the number. Ordinary decimals keep their existing face."""
    if re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", spelling):
        return spelling
    return r"\text{\texttt{" + _escape_text(spelling) + "}}"




# A formula or bracketed group longer than this may not fit its available width, so it offers
# candidate breaks; the typesetter measures the actual line. Small atoms such as `(ℓ + 1)` stay whole.
LONG_FORMULA: Final = 40
# A group this short fits any cell, so a function and its argument in it stay whole: `(d j)`.
SHORT_GROUP: Final = 20
# Symbols that are whole operands: `flip x ∅ i` applies flip to three arguments.
_OPERAND_SYMBOLS: Final = frozenset({"∅", "⊤", "⊥", "∞"})
_CLOSERS: Final = frozenset({")", "]", "}", "⟩", "⦄", "⟫", ".."})
_OPENERS: Final = frozenset({"(", "[", "{", "⟨", "⟪", "![", "⦃", ".."})
# What a line may break after besides an infix operator: a function's `↦`, a field's `:=`, an
# alternative's `=>`.
_BREAK_AFTER: Final = frozenset({"↦", ":=", "=>"})
_SUBSCRIPT_CHARACTERS: Final = "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎"
_BRACKETED: Final = frozenset({"paren", "delim", "setBuilder"})
_KEYWORDS: Final = frozenset({"if", "then", "else"})
# A word in a symbol: two or more Latin letters, several runs of them joined by hyphens, or one letter
# a space away from another word, as in `is a prime`.
_LATIN: Final = "[A-Za-zÀ-ÖØ-öø-ɏ]"
_WORD: Final = re.compile(f"({_LATIN}+(?:-{_LATIN}+)+|{_LATIN}{{2,}}"
                          f"|(?<={_LATIN} ){_LATIN}|(?<!{_LATIN}){_LATIN}(?= {_LATIN}))")
_ENDS_IN_WORD: Final = re.compile(_WORD.pattern + "$")
# ASCII symbols TeX itself spaces as the operators, relations and punctuation they are.
_TEX_NATIVE: Final = frozenset("=+-<>/:|,;.!?'()[]")


@dataclass(frozen=True)
class Replacement:
    """An explicit notation rule's TeX for one whole subtree (`--table`)."""
    tex: str
    rule: str


def _comment_tex(text: str) -> str:
    """A comment inside a formula stays unchecked text beside the written mathematics."""
    return r"\artacomment{" + _escape(text).replace(r"\backslash", r"\textbackslash{}").replace(
        "-", "-{}").replace("'", "'{}").replace("`", "`{}") + "}"


def _symbol_word(word: str) -> str:
    """A word of a symbol, upright. A hyphen is one only in text: in mathematics
    `finite-dimensional` would have a minus sign."""
    return r"\text{" + word + "}" if "-" in word else _upright(word, word)


def _symbol_tex(text: str, node: SymbolNode, *, script: bool) -> str:
    if script and text in _SCRIPT_LOGICAL_OPERATORS:
        return _SCRIPT_LOGICAL_OPERATORS[text]
    if text == "!" and node.role == "prefixOp":
        # Lean's Boolean `!b` is set as an ordinary symbol, as `¬` is: TeX's `!` is a closing one.
        return r"\mathord{!}"
    if text in SYMBOLS:
        return SYMBOLS[text]
    if text in _TEX_NATIVE:
        return _escape_symbol(text)
    if text in _SETS or text in ("ℝ≥0", "ℝ≥0∞"):
        return _name(text)
    base = text.rstrip(_SUBSCRIPT_CHARACTERS)
    if base != text and base in SYMBOLS:
        # A symbol with a written subscript, `⌋₊`: the symbol, then its script.
        return SYMBOLS[base] + "_{" + text[len(base):].translate(_SUBSCRIPTS) + "}"
    if node.role in ("infixOp", "infixRel") and node.prec is not None:
        # A declared operator's own glyph, spaced as its precedence says: Lean's relations stand at
        # 50 and looser, its operations tighter.
        return (r"\mathbin{" if node.prec >= 51 else r"\mathrel{") + _escape_symbol(text) + "}"
    if node.role == "keyword":
        # A word of the form, whatever its length: `is`, and the article of `v is a basis`.
        return _upright(text, _escape(text))
    if re.fullmatch(r"[^\W\d][\w']*", text) and len(text) > 1:
        # One letter with its marks is a variable, `χ₀`; more letters are a word, `fun`.
        return _name(text) if sum(char.isalpha() for char in text) == 1 else _upright(text, _escape(text))
    # The signs written against a word stand outside it: `(mod`.
    return "".join(_symbol_word(piece) if index % 2 else _escape_symbol(piece)
                   for index, piece in enumerate(_WORD.split(text)))


def _is_trivia(node: FormulaNode) -> bool:
    return isinstance(node, (WhitespaceNode, CommentNode))


def _significant(node: CompoundNode) -> list[FormulaNode]:
    return [child for child in node.children if not _is_trivia(child)]


def _first_leaf(node: FormulaNode) -> FormulaNode:
    while isinstance(node, CompoundNode) and node.children:
        node = node.children[0]
    return node


def _last_leaf(node: FormulaNode) -> FormulaNode:
    while isinstance(node, CompoundNode) and node.children:
        node = node.children[-1]
    return node


def _ungrouped(nodes: Sequence[FormulaNode], raw: bytes) -> tuple[Sequence[FormulaNode], tuple[FormulaNode, ...]]:
    """`nodes` without each pair of parentheses that only groups all of them, and those parentheses: `((a + b))` as
    a + b and four signs."""
    written = [k for k, node in enumerate(nodes) if not _is_trivia(node)]
    if len(written) == 1 and only_groups(term := nodes[written[0]], raw):
        held, parentheses = _ungrouped([*nodes[:written[0]], *term.children[1:-1], *nodes[written[0] + 1:]], raw)
        return held, (term.children[0], *parentheses, term.children[-1])
    return nodes, ()


def _as_power(node: CompoundNode, raw: bytes) -> CompoundNode | None:
    """`node` as a power, if its notation writes a caret before its last term: a book's `e^(u)`, whose one token
    `e^(` holds the base, the caret and the parenthesis that opens the exponent. A caret raises what follows it,
    whoever declares it."""
    def written(nodes: Sequence[FormulaNode]) -> list[FormulaNode]:
        return [child for child in nodes if not _is_trivia(child)]

    def piece(start: int, stop: int) -> SymbolNode:
        return SymbolNode(ByteSpan(start, stop), "other", None)

    carets = [k for k, child in enumerate(node.children)
              if isinstance(child, SymbolNode) and b"^" in raw[child.span.start:child.span.stop]]
    if len(carets) != 1:
        return None
    sign, before, after = node.children[carets[0]].span, node.children[:carets[0]], node.children[carets[0] + 1:]
    base, _, opens = raw[sign.start:sign.stop].partition(b"^")
    caret = sign.start + len(base)
    if len(written(before)) + bool(base) != 1:
        return None
    match opens, written(after):
        case b"", [_]:
            exponent = after
        case b"(", [_, SymbolNode() as closing] if _writes(closing, raw, ")"):
            exponent = (CompoundNode(ByteSpan(caret + 1, node.span.stop), "paren", None, None,
                                     (piece(caret + 1, caret + 2), *after)),)
        case _:
            return None
    return CompoundNode(node.span, "pow", None, None, (
        *before, *([piece(sign.start, caret)] if base else []), piece(caret, caret + 1), *exponent))


# A big operator's sign with nothing at it. Temml, as TeX does not, gives an operator that begins its row no
# space, so where one begins a place it takes an empty operand before it, one that adds no space in print.
_BARE_SIGN: Final = re.compile(r"\\(?:sum|prod|int|bigcup|bigcap|bigsqcup|bigsqcap|mathop)(?![A-Za-z]|\s*_)")


def _numeric_projection_end(node: FormulaNode) -> bool:
    """Whether `node` ends in a tuple's index, `p.1`: an exponent beside it would read as part of
    a number, `p.1²` as p.12."""
    last = node
    while isinstance(last, CompoundNode) and last.node_kind == "group" and last.children:
        last = last.children[-1]
    return isinstance(last, ProjNode) and last.numeric


# Nodes whose children `join` sets one after another, with no bracket, script or fraction around
# them: only between such children may a formula be divided.
_DIVISIBLE: Final = frozenset({"infix", "quant"})


def divisions(tree: FormulaNode) -> list[SymbolNode]:
    """The relations before which `tree` may be divided, in the order written."""
    if isinstance(tree, CompoundNode) and tree.node_kind in _DIVISIBLE:
        return [relation for child in tree.children for relation in divisions(child)]
    return [tree] if isinstance(tree, SymbolNode) and tree.role == "infixRel" else []


def divide(tree: FormulaNode, at: int) -> tuple[FormulaNode, FormulaNode]:
    """`tree` as two formulas, what it writes before byte `at` and what it writes from there on,
    where `at` is the start of one of its `divisions` with something before it."""
    def halves(node: FormulaNode) -> tuple[list[FormulaNode], list[FormulaNode]]:
        if node.span.stop <= at:
            return [node], []
        if node.span.start >= at or not isinstance(node, CompoundNode):
            return [], [node]
        parts = [halves(child) for child in node.children]
        return [n for before, _ in parts for n in before], [n for _, after in parts for n in after]

    def whole(nodes: list[FormulaNode]) -> FormulaNode:
        written = [k for k, node in enumerate(nodes) if not isinstance(node, WhitespaceNode)]
        nodes = nodes[written[0]:written[-1] + 1]
        return nodes[0] if len(nodes) == 1 else \
            CompoundNode(ByteSpan(nodes[0].span.start, nodes[-1].span.stop), "group", None, None, tuple(nodes))

    before, after = halves(tree)
    return whole(before), whole(after)


def application_arguments(node: CompoundNode) -> list[FormulaNode]:
    """An application's arguments, as the writer gives Lean's `app` (function, argument list):
    a single argument stands alone, and two or more are a `group` of terms with trivia between
    each pair, as Lean's argument list is."""
    significant = _significant(node)
    if len(significant) != 2:
        return significant[1:]
    args = significant[1]
    if isinstance(args, CompoundNode) and args.node_kind == "group":
        inner = _significant(args)
        separated = all(any(_is_trivia(c) for c in args.children[args.children.index(a) + 1:
                                                                args.children.index(b)])
                        for a, b in zip(inner, inner[1:]))
        if len(inner) >= 2 and separated:
            return inner
    return [args]


def _writes(node: FormulaNode, raw: bytes, *signs: str) -> bool:
    return isinstance(node, SymbolNode) and raw[node.span.start:node.span.stop].decode("utf-8") in signs


def _opened(nodes: Sequence[FormulaNode], raw: bytes, sign: str) -> Sequence[FormulaNode]:
    """`nodes`, with the group at their end that begins with `sign` taken apart: Mathlib parses `: ℝ` after a
    name, and `with p n` after a range, as a node of its own."""
    last = nodes[-1] if nodes else None
    if not isinstance(last, CompoundNode) or last.node_kind != "group":
        return nodes
    if _writes(last.children[0], raw, sign):
        return (*nodes[:-1], *last.children)
    inner = _opened(last.children, raw, sign)
    return nodes if inner is last.children else (*nodes[:-1], *inner)


@dataclass(frozen=True)
class IntegralRange:
    """`t`, `t : T`, `t in s` or `t in a..b`: the one name that an integral ranges over, and each limit with
    the sign that opens it."""
    variable: IdentNode
    lower: tuple[SymbolNode, FormulaNode] | None
    upper: tuple[SymbolNode, FormulaNode] | None


def integral_range(operator: BigOperator, raw: bytes) -> IntegralRange | None:
    """The range of `∫`, or None for any other sign and for a range of another shape, as over two names."""
    if not _writes(operator.sign, raw, "∫"):
        return None
    match [child for child in _opened(operator.range, raw, ":") if not isinstance(child, WhitespaceNode)]:
        case [IdentNode() as variable]:
            return IntegralRange(variable, None, None)
        case [IdentNode() as variable, SymbolNode() as opens, domain] if _writes(opens, raw, "in", ":"):
            return IntegralRange(variable, (opens, domain), None)
        case [IdentNode() as variable, SymbolNode() as opens, lower, SymbolNode() as dots, upper] \
                if _writes(opens, raw, "in") and _writes(dots, raw, ".."):
            return IntegralRange(variable, (opens, lower), (dots, upper))
    return None


def added_brackets(tree: FormulaNode, raw: bytes, *, solidus: bool) -> frozenset[ByteSpan]:
    """The terms that take parentheses nobody typed, for a big operator to read as Lean parsed it.

    A reader takes the operations tighter than the operator's own level into its body and leaves the looser
    ones out; at the level itself readers differ. So these take parentheses: a body that is an operation no
    tighter than the level, `⋃ i, A i ∪ B` as ⋃ (A ∪ B), and an operator that an operation no looser than the
    level follows, `∑ n ≤ z, a n + b` as (∑ a) + b. An integral ends at its dt, and a fraction at its bar."""
    def operation(node: FormulaNode) -> int | None:
        """The precedence of an operation written on one line, 0 where the checker gives none."""
        written = isinstance(node, CompoundNode) and (node.node_kind == "infix" or node.node_kind == "div" and solidus)
        return (node.prec or 0) if written and isinstance(node, CompoundNode) else None

    def unended(node: FormulaNode) -> BigOperator | None:
        """`node` as a big operator, if nothing on the page shows where its body ends."""
        operator = big_operator(node, raw) if isinstance(node, CompoundNode) and node.node_kind == "bigOperator" else None
        return operator if operator is not None and integral_range(operator, raw) is None else None

    def at_right_edge(node: FormulaNode) -> list[CompoundNode]:
        """The big operators whose bodies end where `node` ends, the outermost first."""
        if isinstance(node, CompoundNode) and unended(node) is not None:
            return [node, *at_right_edge(node.children[-1])]
        if isinstance(node, CompoundNode) and (operation(node) is not None or node.node_kind == "prefix"):
            return at_right_edge(node.children[-1])
        return []

    def bracketed(node: FormulaNode) -> list[ByteSpan]:
        if not isinstance(node, CompoundNode):
            return []
        found = [span for child in node.children for span in bracketed(child)]
        operator, precedence = unended(node), operation(node)
        if operator is not None:
            body = operation(operator.body)
            return [operator.body.span, *found] if body is not None and body <= (node.prec or 0) else found
        if precedence is not None:
            before = at_right_edge(_significant(node)[0])
            return [before[0].span, *found] if any((o.prec or 0) <= precedence for o in before) else found
        return found

    return frozenset(bracketed(tree))


class _Typesetter:
    """One formula's TeX, written from its tree, recording each leaf's contribution."""

    def __init__(self, raw: bytes, replacements: Mapping[ByteSpan, Replacement], brackets: frozenset[ByteSpan],
                 long: bool, solidus: bool) -> None:
        self.raw = raw
        self.replacements = replacements
        self.brackets = brackets
        self.long = long
        self.solidus = solidus
        self.emitted: list[Emission | Placed] = []

    def text(self, node: FormulaNode) -> str:
        return self.raw[node.span.start:node.span.stop].decode("utf-8")

    def leaf(self, node: FormulaNode, tex: str) -> str:
        self.emitted.append(Emission((node.span,), tex))
        return tex

    def place(self, place: Place, signs: Sequence[FormulaNode], write: Callable[[], str]) -> str:
        """What `write` sets, in `place`, which stands for `signs`."""
        outer, self.emitted = self.emitted, []
        tex = write()
        outer.append(Placed(place, tuple(sign.span for sign in signs), tuple(self.emitted)))
        self.emitted = outer
        return place.opens + tex + place.closes

    def term_in_place(self, place: Place, signs: Sequence[FormulaNode], term: FormulaNode, *, script: bool = True,
                      group: ByteSpan | None = None) -> str:
        """`term` in `place`, which stands for `signs` and for the parentheses that group all of `term`."""
        inside, parentheses = _ungrouped([term], self.raw)

        def write() -> str:
            tex = self.join(inside, script=script, group=group)
            return r"\mathopen{} " + tex if _BARE_SIGN.match(tex) else tex

        return self.place(place, [*signs, *parentheses], write)

    def tex(self, node: FormulaNode, *, script: bool = False, group: ByteSpan | None = None) -> str:
        replacement = self.replacements.get(node.span)
        if replacement is not None and not isinstance(node, (WhitespaceNode, CommentNode)):
            from render.token_check import formula_leaves
            self.emitted.append(Emission(tuple(leaf.span for leaf in formula_leaves(node)), replacement.tex,
                                         replacement.rule))
            return replacement.tex
        text = self.text(node)
        if isinstance(node, IdentNode):
            if node.quoted or text.startswith("«"):
                return self.leaf(node, r"\text{" + _escape(text) + "}")
            if node.in_tactic:
                return self.leaf(node, _code_name(text))
            if text in _KEYWORDS:
                return self.leaf(node, _name(text))
            return self.leaf(node, _name(text))
        if isinstance(node, ProjNode):
            # A field's name is a library's, whatever it spells: `.re`, `.epsilon`, `.elim0`.
            return self.leaf(node, "." + _code_name(node.field))
        if isinstance(node, NumNode):
            return self.leaf(node, number_tex(text))
        if isinstance(node, StrNode):
            return self.leaf(node, r'\text{"' + _escape_text(node.value) + '"}')
        if isinstance(node, CharNode):
            return self.leaf(node, char_tex(node.value))
        if isinstance(node, QuotedNameNode):
            return self.leaf(node, quoted_name_tex(text))
        if isinstance(node, SymbolNode):
            return self.leaf(node, _symbol_tex(text, node, script=script))
        if isinstance(node, CommentNode):
            return self.leaf(node, _comment_tex(text))
        if isinstance(node, RawSourceNode):
            return self.leaf(node, r"\text{\texttt{" + _escape_text(text) + "}}")
        if isinstance(node, WhitespaceNode):
            return ""
        if node.span in self.brackets:
            return "( " + self.compound(node, script=script, group=node.span) + " )"
        return self.compound(node, script=script, group=group)

    def compound(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        kind = node.node_kind
        if kind == "pow":
            return self.power(node, script=script, group=group)
        if kind in ("group", "infix", "prefix") and (power := _as_power(node, self.raw)) is not None:
            return self.power(power, script=script, group=group)
        if kind == "postfixScript":
            return self.postfix(node, script=script, group=group)
        if kind == "image":
            return self.image(node, script=script, group=group)
        if kind == "restriction" and node.op == "|_":
            return self.restriction(node, script=script, group=group)
        if kind == "div" and not self.solidus:
            return self.division(node, script=script, group=group)
        if kind == "bigOperator":
            return self.big_operator(node, script=script, group=group)
        if kind == "app":
            head = _significant(node)[0]
            args = application_arguments(node)
            if isinstance(head, IdentNode) and head.name in EUCLIDEAN_TUPLE and len(args) == 2:
                return self.euclidean_tuple(node, head, args, script=script, group=group)
        if kind in _BRACKETED:
            group = node.span
        return self.join(node.children, script=script, group=group)

    def join(self, children: Sequence[FormulaNode], *, script: bool, group: ByteSpan | None) -> str:
        """Children in order, a written gap between an operand and an argument a thin space, and
        a candidate break after an operator where a long formula or group allows one."""
        pieces: list[str] = []
        previous: FormulaNode | None = None
        gap = False
        for child in children:
            if isinstance(child, WhitespaceNode):
                gap = True
                continue
            first = _first_leaf(child)
            if previous is not None and gap:
                space = self.written_space(_last_leaf(previous), first)
                if space is not None:
                    pieces.append(space)
                    if not script and self.long and not self.is_keyword(_last_leaf(previous)):
                        if self.is_keyword(first):
                            pieces.append(BREAK if group is None else BREAK_INSIDE)
                        elif group is None:
                            pieces.append(BREAK_BETWEEN)
                        elif group.stop - group.start > SHORT_GROUP:
                            pieces.append(BREAK_INSIDE)
            piece = self.tex(child, script=script, group=group)
            if piece:
                pieces.append(piece)
            if isinstance(child, CommentNode):
                gap = True
                continue
            if not script and previous is not None and isinstance(child, SymbolNode) \
                    and self.ends_operand(_last_leaf(previous)):
                mark = self.break_after(child, group)
                if mark is not None:
                    pieces.append(mark)
            previous = child
            gap = False
        return " ".join(pieces)

    def break_after(self, symbol: SymbolNode, group: ByteSpan | None) -> str | None:
        text = self.text(symbol)
        operator = symbol.role in ("infixOp", "infixRel") or text in _BREAK_AFTER
        long_group = group is not None and group.stop - group.start > LONG_FORMULA
        if operator:
            if group is None:
                return BREAK if self.long else None
            return BREAK_INSIDE if long_group else NOBREAK
        if text == "," and long_group:
            return BREAK_INSIDE
        return None

    def is_keyword(self, leaf: FormulaNode) -> bool:
        """A word of the formula: a listed keyword, a symbol that the checker calls one (`is`, and the
        article of `v is a basis`), or a symbol spelled in letters (`fun`, `let`, `for all`,
        `sufficiently large`) or ending in a word (`(mod`, `self-adjoint`), which TeX would otherwise
        run into the next token."""
        if not isinstance(leaf, (IdentNode, SymbolNode)):
            return False
        text = self.text(leaf)
        return text in _KEYWORDS or isinstance(leaf, SymbolNode) and (
            leaf.role == "keyword" or len(text) > 1 and text.isalpha() or _ENDS_IN_WORD.search(text) is not None)

    def ends_operand(self, leaf: FormulaNode) -> bool:
        if isinstance(leaf, (IdentNode, NumNode, ProjNode, StrNode, CharNode, QuotedNameNode, RawSourceNode)):
            return True
        if isinstance(leaf, SymbolNode):
            text = self.text(leaf)
            return leaf.role in ("closeDelim", "postfixOp") or text in _CLOSERS or text in _OPERAND_SYMBOLS \
                or text in _WRITTEN_SCRIPTS or text in ("!", "?") or (leaf.role == "other" and text != "''")
        return False

    def begins_argument(self, leaf: FormulaNode) -> bool:
        if isinstance(leaf, (IdentNode, NumNode, StrNode, CharNode, QuotedNameNode, RawSourceNode)):
            return True
        if isinstance(leaf, SymbolNode):
            text = self.text(leaf)
            return leaf.role == "openDelim" or text in _OPENERS or text in _OPERAND_SYMBOLS \
                or (leaf.role == "other" and text != "''")
        return False

    def written_space(self, previous: FormulaNode, leaf: FormulaNode) -> str | None:
        """The space a written gap between two leaves is on the page, if any. `if` and `then` are
        words and take a word's space, not an application's thin one; so does a hole."""
        prev_text, text = self.text(previous), self.text(leaf)
        if self.is_keyword(previous):
            return r"\;"
        if text.startswith("_") and (isinstance(previous, SymbolNode) and previous.role == "binderOp" or prev_text == "Σ"):
            # `Σ _k`: a low line against the sign would read as a script on it.
            return r"\,"
        if self.is_keyword(leaf):
            return r"\;" if self.ends_operand(previous) or prev_text in ("‖", "|") else None
        if self.ends_operand(previous) and self.begins_argument(leaf):
            return r"\;" if "_" in (prev_text, text) else r"\,"
        return None

    def base(self, node: FormulaNode, tex: str, *, shown_group: bool) -> str:
        """A script's base: its written group shown in parentheses when `shown_group`, otherwise an
        invisible group around anything longer than one leaf or ending in a prime."""
        if shown_group:
            return "{( " + tex + " )}"
        if isinstance(node, CompoundNode) or tex.endswith("'"):
            return "{" + tex + "}"
        return tex

    def operator_and_operands(self, node: CompoundNode) -> tuple[FormulaNode, SymbolNode, FormulaNode]:
        """A binary layout node's left operand, operator and right operand."""
        significant = _significant(node)
        if len(significant) != 3 or not isinstance(significant[1], SymbolNode):
            raise ValueError(f"{node.node_kind} node without operand, operator, operand")
        return significant[0], significant[1], significant[2]

    def comments(self, *nodes: FormulaNode) -> list[str]:
        """The comments between the parts of `nodes`, for a layout that sets those parts one by one. The check
        reads what is set in the order in which it was asked for, so ask where they are to stand."""
        return [self.tex(child) for node in nodes if isinstance(node, CompoundNode)
                for child in node.children if isinstance(child, CommentNode)]

    def power(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # An application's grouping shows: in `f x ^ n`, f applied to x is raised, which set as
        # f xⁿ would read as f applied to xⁿ. So does a numeric projection's, `bc.1 ^ 2` as (bc.1)²,
        # and a base already carrying a script, `a⁻¹ ^ 2` as (a⁻¹)², since a⁻¹² reads as one script.
        left, caret, right = self.operator_and_operands(node)
        shown = isinstance(left, CompoundNode) and (
            left.node_kind in ("app", "postfixScript", "pow") or _numeric_projection_end(left))
        base = self.base(left, self.tex(left, script=script, group=group), shown_group=shown)
        return " ".join([base, *self.comments(node), self.term_in_place(RAISED, [caret], right)])

    def postfix(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        significant = _significant(node)
        mark = significant[-1]
        if len(significant) != 2 or not isinstance(mark, SymbolNode) or self.text(mark) not in _WRITTEN_SCRIPTS:
            return self.join(node.children, script=script, group=group)
        # Only a run of primes shares one script, as f″ does; any other mark is its own.
        primes: list[SymbolNode] = []
        left: FormulaNode = node
        while isinstance(left, CompoundNode) and left.node_kind == "postfixScript":
            inner = _significant(left)
            if len(inner) != 2 or not isinstance(inner[1], SymbolNode) or self.text(inner[1]) not in _PRIMES \
                    or any(isinstance(c, CommentNode) for c in left.children):
                break
            primes.insert(0, inner[1])
            left = inner[0]
        if primes and left is not node:
            base_tex = self.tex(left, script=script, group=group)
            scripts = [self.leaf(p, _WRITTEN_SCRIPTS[self.text(p)]) for p in primes]
            return self.base(left, base_tex, shown_group=False) + "^{" + " ".join(scripts) + "}"
        operand = significant[0]
        # A base that already ends in a superscript shows its group: `a⁻¹⁻¹` is (a⁻¹)⁻¹.
        shown = isinstance(operand, CompoundNode) and operand.node_kind in ("postfixScript", "pow")
        base_tex = " ".join([self.tex(operand, script=script, group=group), *self.comments(node)])
        script_tex = self.leaf(mark, _WRITTEN_SCRIPTS[self.text(mark)])
        return self.base(operand, base_tex, shown_group=shown) + "^{" + script_tex + "}"

    def image(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # A set's image, `T '' E`, as the books write it, T(E) (Axler 7.99): two primes on T would
        # read as a second derivative. An applied function shows its group: `f x '' E` as (f x)(E).
        left, mark, right = self.operator_and_operands(node)
        function = self.tex(left, script=script, group=group)
        if isinstance(left, CompoundNode) and left.node_kind == "app":
            function = "( " + function + " )"
        return " ".join([function, *self.comments(node),
                         self.term_in_place(IMAGE, [mark], right, script=script, group=node.span)])

    def restriction(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # Axler's restriction `T |_ U`: its operand a subscript to the bar, as LADR sets T|_U.
        # The checker may write the operator as one symbol or as `|` and `_` (Ch5A's notation).
        significant = _significant(node)
        left, right, bar = significant[0], significant[-1], significant[1:-1]
        if len(significant) < 3 or not all(isinstance(leaf, SymbolNode) for leaf in bar):
            raise ValueError("restriction node without operand, operator, operand")
        operator = self.tex(left, script=script, group=group)
        return " ".join([operator, *self.comments(node), self.term_in_place(LOWERED, bar, right)])

    def division(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        # Only Lean's core division is a fraction; a declared slash, `V / U`, is `infix` and written.
        left, slash, right = self.operator_and_operands(node)
        notes = self.comments(node)
        bar = self.leaf(slash, r"\frac")
        top = self.term_in_place(SIDE_OF_A_BAR, [], left, script=script, group=group)
        bottom = self.term_in_place(SIDE_OF_A_BAR, [], right)
        return " ".join([*notes, bar + top + bottom])

    def euclidean_tuple(self, node: CompoundNode, head: IdentNode, args: list[FormulaNode], *, script: bool,
                        group: ByteSpan | None) -> str:
        power = "{" + self.tex(args[1], script=script, group=group) + "}" \
            + self.term_in_place(POWER_OF_A_FIELD, [head], args[0])
        listed = _significant(node)[1]
        return " ".join([power, *(self.comments(node) if listed is args[0] else self.comments(node, listed))])

    def big_operator(self, node: CompoundNode, *, script: bool, group: ByteSpan | None) -> str:
        """The sign with its range, which the comma ends, then the body. An integral over one name has its limits
        at the sign and ends in dt; over anything else, as over two names, it is set as written."""
        operator = big_operator(node, self.raw)
        if operator is None:
            raise ValueError("bigOperator node without a sign, a range, a comma and a body")

        integral = integral_range(operator, self.raw)
        if integral is None and _writes(operator.sign, self.raw, "∫"):
            return self.join(node.children, script=script, group=group)
        pieces = [self.tex(operator.sign, script=script)]
        if integral is None:
            pieces.append(self.place(RANGE, [operator.comma], lambda: self.rows(operator.range)))
        else:
            limits = ((LOWER_LIMIT, integral.lower), (UPPER_LIMIT, integral.upper))
            pieces += [self.term_in_place(place, [limit[0]], limit[1]) for place, limit in limits if limit is not None]
        # No line can break inside a range, so after a long one it may, as before an argument.
        if not script and self.long and operator.comma.span.start - operator.sign.span.stop > SHORT_GROUP:
            pieces.append(BREAK_BETWEEN if group is None else BREAK_INSIDE)
        pieces.append(self.join(operator.rest, script=script, group=group))
        if integral is not None:
            pieces.append(self.place(DIFFERENTIAL, [operator.comma], lambda: self.tex(integral.variable, script=script)))
        return " ".join(pieces)

    def rows(self, range_: Sequence[FormulaNode]) -> str:
        """A big operator's range: one row, and the condition after `with` as a second."""
        nodes = _opened(range_, self.raw, "with")
        condition = next((k for k, node in enumerate(nodes) if _writes(node, self.raw, "with")), None)
        if condition is None:
            return self.join(nodes, script=True, group=None)
        return r"\substack{" + self.join(nodes[:condition], script=True, group=None) + " " + self.place(
            NEXT_ROW, [nodes[condition]], lambda: self.join(nodes[condition + 1:], script=True, group=None)) + "}"


def formula_tex(tree: FormulaNode, raw: bytes,
                replacements: Mapping[ByteSpan, Replacement] | None = None, *, solidus: bool = False) -> str:
    """The TeX of the checker's formula `tree`, whose leaves slice `raw`, with every written leaf
    accounted for (`token_check.check_tokens`); `replacements` are `--table`'s matched subtrees.
    With `solidus`, as running text writes a formula quoted in prose, a division keeps its slash."""
    written = raw[tree.span.start:tree.span.stop].decode("utf-8")
    typesetter = _Typesetter(raw, replacements or {}, added_brackets(tree, raw, solidus=solidus),
                             len(written) > LONG_FORMULA, solidus)
    tree_tex = typesetter.tex(tree)
    if isinstance(tree, SymbolNode) and written in ("^", "/"):
        # An operator named alone, Axler's `grouping as ^ does`: its character, as written.
        tree_tex = r"\text{\textasciicircum}" if written == "^" else "/"
        typesetter.emitted = [Emission((tree.span,), tree_tex)]
    check_tokens(tree, raw, typesetter.emitted, tree_tex)
    return tree_tex
