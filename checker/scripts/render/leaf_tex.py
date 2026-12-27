"""The TeX of one written leaf of a formula: a name, a number, a sign, a literal, a comment.

The typesetter (`source_math`) sets every leaf by `leaf_tex`, but for a sign of logic that prints as a word and a mark
that stands raised, and `token_check` holds it to that. Nothing here reads Lean text: the checker's tree says what kind
of leaf a spelling is.
"""

from __future__ import annotations

import re
import unicodedata
from typing import Final

from render.document import (CharNode, CommentNode, IdentNode, LeafNode, NumNode, ProjNode, QuotedNameNode,
                             RawSourceNode, StrNode, SymbolNode, WhitespaceNode)
from render.identifiers import GREEK_NAMES

# A relation whose negation has a slashed sign of its own, and that sign's TeX.
# Never an equivalent statement: `¬ (a < b)` is `a ≮ b`, never `a ≥ b`.
SLASHED_RELATIONS: Final[dict[str, str]] = {
    "=": r"\ne",
    "∈": r"\notin",
    "∣": r"\nmid",
    "⊆": r"\nsubseteq",
    "⊇": r"\nsupseteq",
    "⊂": r"\nsubset",
    "⊃": r"\nsupset",
    "<": r"\nless",
    ">": r"\ngtr",
    "≤": r"\nleq",
    "≥": r"\ngeq",
}
# The signs of logic and the negated relations, with the TeX that shows each. No other leaf shows one, unless its row
# says so, as a binder's colon shows `∈`.
LOGIC_TEX: Final[dict[str, str]] = {
    "∧": r"\land", "∨": r"\lor", "↔": r"\leftrightarrow", "→": r"\to", "¬": r"\neg", "∀": r"\forall", "∃": r"\exists",
    "∈": r"\in",
    **{unicodedata.normalize("NFC", relation + "\u0338"): tex for relation, tex in SLASHED_RELATIONS.items()},
}
# A dependent sum's sign is an operator like ∑, `Σ m : ℕ, F m`: the thin space it brings keeps it
# from reading as the letter Σ multiplying its bound name.
DEPENDENT_SUM: Final = r"\mathop{\Sigma}"
# A conjunction and a disjunction take a relation's thick space on each side, not a binary
# operator's medium one, which sets them too close to the formulas they join. These signs remain
# only when a nesting has no unambiguous reading in words, or when a sign stands alone.
LOGICAL_OPERATORS: Final = {sign: rf"\mathrel{{{LOGIC_TEX[sign]}}}" for sign in ("∧", "∨")}
# TeX and Temml give a relation in a script no space at all, so there the space is explicit.
_SCRIPT_LOGICAL_OPERATORS: Final = {sign: rf"\;\mathord{{{LOGIC_TEX[sign]}}}\;" for sign in ("∧", "∨")}
SYMBOLS: Final = {
    "{": r"\{", "}": r"\}", "⦃": r"\{\!\{", "⦄": r"\}\!\}",
    "⟨": r"\langle", "⟩": r"\rangle", "⟪": r"\lAngle", "⟫": r"\rAngle",
    "‹": r"\mathopen{\text{‹}}", "›": r"\mathclose{\text{›}}",
    "\\": r"\setminus", "%": r"\%", "#": r"\#", "&": r"\&", "_": r"\_",
    **LOGIC_TEX, "⇒": r"\Rightarrow", "⇔": r"\Leftrightarrow",
    "↪": r"\hookrightarrow",
    "→+*": r"\mathrel{\mathord{\to}\mathord{+}\mathord{*}}",
    "→+": r"\mathrel{\mathord{\to}\mathord{+}}", "→*": r"\mathrel{\mathord{\to}\mathord{*}}",
    "≃+*": r"\mathrel{\mathord{\simeq}\mathord{+}\mathord{*}}",
    "≃*": r"\mathrel{\mathord{\simeq}\mathord{*}}", "≃+": r"\mathrel{\mathord{\simeq}\mathord{+}}",
    "=>": r"\mathrel{\text{=>}}", ":=": r"\mathrel{:=}", "↦": r"\mapsto",
    "::": r"\mathbin{::}", "++": r"\mathbin{++}", "==": r"\mathrel{==}", "!=": r"\mathrel{!=}",
    "&&": r"\mathbin{\&\&}", "||": r"\mathbin{||}", ">>=": r"\mathbin{>>=}", "<$>": r"\mathbin{<\$>}",
    "<|>": r"\mathbin{<|>}", "←": r"\leftarrow",
    **LOGICAL_OPERATORS, "Π": r"\Pi",
    "Σ": DEPENDENT_SUM,
    "∃!": r"\exists!", "≤": r"\le", "≥": r"\ge",
    "⊆": r"\subseteq", "⊂": r"\subset", "⊇": r"\supseteq", "⊃": r"\supset",
    "∑": r"\sum", "∏": r"\prod", "∫": r"\int", "⋃": r"\bigcup", "⋂": r"\bigcap",
    "⨆": r"\bigsqcup", "⨅": r"\bigsqcap", "⨁": r"\bigoplus", "∐": r"\coprod", "lim": r"\lim", "⋃₀": r"\bigcup_{0}",
    # The prime belongs to the sign, so that a range in a display stands beneath both.
    "∑'": r"\mathop{{\sum}'}", "∏'": r"\mathop{{\prod}'}",
    # Temml decomposes \not\equiv; the literal keeps the written ≢ as one relation glyph.
    "≢": r"\mathrel{≢}", "∣": r"\mid", "∪": r"\cup", "∩": r"\cap", "∅": r"\emptyset",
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
WRITTEN_SCRIPTS: Final = {
    "⁻¹": "-1", "⁻¹'": r"-1\prime", "ˣ": r"\times", "ᶜ": "c", "∗": "*",
    "⟂": r"\perp", "ᗮ": r"\perp", "ᵗ": "t", "ʹ": r"\prime", "⁰": "0", "†": r"\dagger",
}
_SETS: Final = {"ℕ": "N", "ℤ": "Z", "ℚ": "Q", "ℝ": "R", "ℂ": "C"}
_SUBSCRIPTS: Final = str.maketrans("₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎", "0123456789+-=()")
_ACCENTS: Final = {"\u0300": "grave", "\u0301": "acute", "\u0302": "hat", "\u0303": "tilde",
                  "\u0304": "bar", "\u0306": "breve", "\u0307": "dot", "\u0308": "ddot",
                  "\u030a": "mathring", "\u030c": "check"}
_SUBSCRIPT_CHARACTERS: Final = "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎"
KEYWORDS: Final = frozenset({"if", "then", "else"})
# A word in a symbol: two or more Latin letters, several runs of them joined by hyphens, or one letter
# a space away from another word, as in `is a prime`.
_LATIN: Final = "[A-Za-zÀ-ÖØ-öø-ɏ]"
WORD: Final = re.compile(f"({_LATIN}+(?:-{_LATIN}+)+|{_LATIN}{{2,}}"
                         f"|(?<={_LATIN} ){_LATIN}|(?<!{_LATIN}){_LATIN}(?= {_LATIN}))")
ENDS_IN_WORD: Final = re.compile(WORD.pattern + "$")
# ASCII symbols TeX itself spaces as the operators, relations and punctuation they are.
_TEX_NATIVE: Final = frozenset("=+-<>/:|,;.!?'()[]")
# A line may break after a dot of a qualified name longer than LONG_NAME
# characters, `Corpus.Semantics.Term.Plan.eval_bindAll`, which no line may otherwise hold.
BREAK_NAME: Final = r"\artabreakname"
LONG_NAME: Final = 24
# A qualified name: dotted parts, each an identifier's.
QUALIFIED_NAME: Final = re.compile(r"(?<![\w.'])[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)+")


def name_breaks(text: str) -> frozenset[int]:
    """The positions of the dots in `text` after which a line may break: those of each
    qualified name longer than LONG_NAME characters."""
    return frozenset(match.start() + i for match in QUALIFIED_NAME.finditer(text)
                     if len(match[0]) > LONG_NAME for i, c in enumerate(match[0]) if c == ".")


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
                   for index, piece in enumerate(WORD.split(text)))


def leaf_tex(node: LeafNode, raw: bytes, *, script: bool) -> str:
    """The TeX that shows the leaf `node` as it is written, in a script or on the line. Whitespace shows as nothing."""
    text = raw[node.span.start:node.span.stop].decode("utf-8")
    match node:
        case WhitespaceNode():
            return ""
        case CommentNode():
            return _comment_tex(text)
        case IdentNode(quoted=quoted, in_tactic=in_tactic):
            if quoted or text.startswith("«"):
                return r"\text{" + _escape(text) + "}"
            return _code_name(text) if in_tactic else _name(text)
        case ProjNode(field=field):
            # A field's name is a library's, whatever it spells: `.re`, `.epsilon`, `.elim0`.
            return "." + _code_name(field)
        case NumNode():
            return number_tex(text)
        case StrNode(value=value):
            return r'\text{"' + _escape_text(value) + '"}'
        case CharNode(value=value):
            return char_tex(value)
        case QuotedNameNode():
            return quoted_name_tex(text)
        case SymbolNode():
            return _symbol_tex(text, node, script=script)
        case RawSourceNode():
            return r"\text{\texttt{" + _escape_text(text) + "}}"
