"""A ArtaReader file as HTML or LaTeX that reads as a mathematics text.

The source supplies every word: its documentation, declaration binders and statement, and
proof sentences remain in order. Formulas are typeset; theorem binders are never paraphrased
into invented prose. Each justification and each result's raw Lean can be opened on demand.
The page has no script and loads nothing: its toggles are checkboxes and
CSS, and its formulas MathML, so it reads in a sandboxed frame, a VS Code webview, or a phone.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import Final

from lean_headers import BOOK_NUMBER
from render.comment_tex import validate_comment_math
from render.identifiers import GREEK_NAMES
from render.lean_terms import (
    added_infix,
    Infix,
    Name,
    ParseError,
    Quant,
    Term,
    parse_declaration_binders,
    parse_quantifier_header,
    parse_term,
    tokenize,
)
from render.markup import (BLOCK_STEP, MOST_ROWS_KEPT_TOGETHER, HtmlMarkup, LatexMarkup, Markup,
                           ProofRow, Typeset, _math_scripts)
from render.mathml import Request
from render.notation import (
    AND,
    BINDER,
    IFF,
    IMPLIES,
    OR,
    QUANTIFIER_SYMBOLS,
    RELATION,
    RELATIONS,
    Table,
    Typesetter,
)
from render.proof_text import (
    PART_LABEL,
    WAIVER,
    Adaptor,
    Document,
    OptOut,
    Other,
    ProofItem,
    ProofLine,
    Prose,
    Quote,
    Result,
    Sentence,
    Setup,
    Standing,
    closes_argument,
    text_option_settings,
    is_empty_case_analysis,
    opens_argument,
    setup_runs,
    split_opt_outs,
    statement_sentences,
)
from render.sentences import Binding, Formula, Segment, Words, segments
from render.source_math import CHAIN_LINK, LOGICAL_OPERATORS, SourceContext, script_spans, source_tex
from render.options import OptionKey, OptionReader
from render.surface import Surface
from render.table_check import table_replacements
from render.token_check import DroppedToken, SourceReplacement

_BIG: Final = (r"\sum", r"\prod", r"\int", r"\frac", r"\begin{cases}", r"\bigcup", r"\bigcap")
DISPLAY_LENGTH: Final = 34
CHAIN_RELATIONS: Final = {**RELATIONS, "→": r"\to", "↔": r"\iff",
                         "⇒": r"\Rightarrow", "⇔": r"\Leftrightarrow"}
# Operators and relations that are never prefix or postfix: with an operand only on one side, a
# formula still sets them infix. `+` and `-` are excluded, being also signs.
_INFIX_ONLY: Final = frozenset("∧∨⋅*×∘∪∩=≠<>≤≥∈∉⊆⊂⊇⊃→↔⇒⇔∣≡↦⊈⊄⊉⊅≰≱≮≯≢∤")


def infix_edges(source: str) -> tuple[bool, bool]:
    """Whether a formula begins, and whether it ends, with an infix-only operator that has an
    operand on its other side: the prose beside it is then that operator's missing operand."""
    stripped = source.strip()
    operators = (*_INFIX_ONLY, *added_infix())
    return (any(stripped.startswith(op) and stripped[len(op):].strip() for op in operators),
            any(stripped.endswith(op) and stripped[:-len(op)].strip() for op in operators))


LINE_OPERATORS: Final = {**CHAIN_RELATIONS, **LOGICAL_OPERATORS,
                        "+": "+", "-": "-", "*": r"\cdot", "⋅": r"\cdot"}


@dataclass
class Formulas:
    """The page's formulas, typeset together at the end: each is a placeholder until then.
    `read` reads a formula's text as a term: from Lean's parse when the page is published
    (`lean_syntax.LeanFormulas`), by the text reader in the live preview."""
    typesetter: Typesetter
    read: Callable[[str], Term] = parse_term
    split: Callable[[str, int], list[Segment]] = lambda text, line: segments(text)
    markup: Markup = field(default_factory=HtmlMarkup)
    requests: list[Request] = field(default_factory=list)
    sources: list[str] = field(default_factory=list)
    unparsed: list[str] = field(default_factory=list)
    context: SourceContext | None = None
    source_line: int = 1
    surface: Surface = field(default_factory=Surface)
    matched_selectors: frozenset[str] = frozenset()
    available_selectors: frozenset[str] = frozenset()
    option_disclosures: dict[str, tuple[OptionKey, ...]] = field(default_factory=dict)
    read_options: OptionReader = text_option_settings

    def replacements(self, source: str) -> tuple[SourceReplacement, ...]:
        """The table's explicit rules, and each slash Lean's parse says is not division."""
        table = table_replacements(source, self.typesetter.table)
        covered = [(r.start, r.end) for r in table]
        return table + tuple(r for r in self.surface.written_slashes(source)
                             if not any(a <= r.start < b for a, b in covered))

    def tex(self, tex: str, source: str, display: bool, *, written: bool = True,
            pad: tuple[bool, bool] = (False, False)) -> str:
        if written:
            try:
                comments = self.context.comment_fragment(source) if self.context else None
                tex = source_tex(source, comments=comments,
                                 replacements=self.replacements(source))
            except DroppedToken as error:
                error.line = self.source_line
                raise
            except ParseError:
                self.unparsed.append(source)
                return self.markup.fallback(source)
        tex = ("{}" if pad[0] else "") + tex + ("{}" if pad[1] else "")
        self.requests.append(Request(tex, display))
        self.sources.append(source)
        return f"\x00{len(self.requests) - 1}\x00"

    def lean(self, source: str, display: bool | None = None,
             pad: tuple[bool, bool] = (False, False)) -> str:
        """A formula in Lean's notation, typeset; its complete source if it cannot be read.
        Besides a term, a slot may hold names, `x, y`, names and what bounds them, `U, W ∈ S`,
        and a chain's later link, `= c`, which begins with its relation."""
        mixed = self.surface.formula(source)
        if mixed is not None and not re.search(r"\bby\b|‹", source):
            return self.surface_parts(mixed, display=display, pad=pad)
        if self.context and self.context.recognizes(source):
            return self.tex("", source, display=False, pad=pad)
        try:
            return self.term(self.read(source), source, display, pad=pad)
        except ParseError:
            pass
        tex = self.slot_tex(source)
        if tex is None:
            self.unparsed.append(source)
            return self.markup.fallback(source)
        return self.tex(tex, source, should_display(tex) if display is None else display, pad=pad)

    def surface_parts(self, parts: tuple[Formula | Words, ...],
                      display: bool | None = None, pad: tuple[bool, bool] = (False, False)) -> str:
        """Classified source slots may be partial formulas (a binder before `such that`).
        Token typography preserves those slots without inventing a lowered Lean term.
        Long formulas and their operator continuations display by default. Unfinished
        binders stay beside their bodies; an explicit choice preserves the caller's row
        layout.
        """
        out: list[str] = []
        joined_right = False
        for index, part in enumerate(parts):
            if isinstance(part, Words):
                out.append(self.markup.escape(part.text.lstrip() if joined_right else part.text))
                joined_right = False
                continue
            text = part.source
            stripped = text.strip()
            leading = text[:len(text) - len(text.lstrip())]
            trailing = text[len(text.rstrip()):]
            if not stripped:
                out.append(self.markup.escape(text))
                continue
            try:
                comments = self.context.comment_fragment(stripped) if self.context else None
                tex = source_tex(stripped, comments=comments,
                                 replacements=self.replacements(stripped))
                show_display = display
                if show_display is None:
                    show_display = should_display(tex)
                    if show_display:
                        try:
                            self.read(stripped)
                        except ParseError:
                            show_display = self.slot_tex(stripped) is not None
                # A slot that prose interrupts, `{p : F → F | p` and `∧ degree p ≤ m}` around
                # `is a polynomial`, keeps its operator infix: an empty operand on the prose
                # side, else TeX and MathML set a leading or trailing ∧ with no space.
                # The operator's own space then stands for the word space beside it. An operator
                # named alone, `grouping as ⋅ does`, has neither operand.
                left, right = infix_edges(stripped)
                if left and (index > 0 or pad[0]):
                    tex = "{}" + tex
                    leading = ""
                    if out:
                        out[-1] = out[-1].rstrip()
                if right and (index + 1 < len(parts) or pad[1]):
                    tex = tex + "{}"
                    trailing = ""
                    joined_right = True
                rendered = self.tex(tex, stripped, show_display, written=False)
            except DroppedToken as error:
                error.line = self.source_line
                raise
            except ParseError:
                self.unparsed.append(stripped)
                rendered = self.markup.fallback(stripped)
            out.append(self.markup.escape(leading) + rendered + self.markup.escape(trailing))
        return "".join(out)

    def slot_tex(self, source: str) -> str | None:
        tex, read = self.typesetter.tex, self.read
        try:
            # A statement-local let can put its value on the following physical row.
            # Its typed header is a binder, not an incomplete ordinary term.
            if local := re.fullmatch(r"let\s+(.+?)\s*:=", source, re.DOTALL):
                groups = parse_declaration_binders("(" + local[1] + ")")
                if len(groups) == 1 and (bound := groups[0].type) is not None:
                    names_tex = r"\ ".join(tex(Name(name)) for name in groups[0].names)
                    return r"\mathrm{let}\ " + names_tex + " : " + tex(bound) + r"\mathrel{:=}"
            # A typed local or the first physical row of a multiline definition.
            unfinished = source.endswith(" =")
            binding = source[:-2] if unfinished else source
            if " : " in binding:
                try:
                    groups = parse_declaration_binders("(" + binding + ")")
                except ParseError:
                    groups = ()
                if len(groups) == 1:
                    group = groups[0]
                    if group.type is not None:
                        names_tex = r"\ ".join(tex(Name(name)) for name in group.names)
                        return names_tex + " : " + tex(group.type) + (" =" if unfinished else "")
            if link := CHAIN_LINK.match(source):
                return f"{CHAIN_RELATIONS[link.group(1)]} {tex(read(link.group(2)))}"
            continued = re.match(r"^(.+)\s+([=≠<>≤≥∈∉⊆⊂∣≡→↔⇒⇔∧∨+*\-])$", source, re.DOTALL)
            if continued:
                return f"{tex(read(continued.group(1)))} {LINE_OPERATORS[continued.group(2)]}"
            # A list's row that the next row continues, `both_sound, require_sound,`.
            if list_row := re.fullmatch(r"([^\s,]+(?:,\s*[^\s,]+)*),", source):
                return ", ".join(tex(read(n.strip())) for n in list_row[1].split(",")) + ","
            names = re.match(r"^([^\s,]+(?:,\s*[^\s,]+)+)(?:\s+(∈|∉|:|<|>|≤|≥|≠|⊆)\s+(.*))?$", source, re.DOTALL)
            if names:
                listed = ", ".join(tex(read(n.strip())) for n in names.group(1).split(","))
                if names.group(2) is None:
                    return listed
                rel = r"\in" if names.group(2) == ":" else RELATIONS[names.group(2)]
                return f"{listed} {rel} {tex(read(names.group(3)))}"
        except ParseError:
            return None
        return None

    def term(self, term: Term, source: str, display: bool | None = None,
             pad: tuple[bool, bool] = (False, False)) -> str:
        return self.tex("", source, display=False, pad=pad)

    def paper(self, span: str, *, allow_paper: bool = True) -> str:
        """Backquoted mathematics uses the same notation as statements and proof formulas.

        Only comments admit fortick's explicit TeX/paper convention. Source titles and
        convention strings use checked Lean typography, or literal code if unsupported.
        """
        if span.strip() == "^":
            # An exponent operator quoted without operands is a character, not a TeX script.
            return self.markup.code(span)
        if re.search(r"\.(?:lean|py|toml|json|html|tex|md)(?:$|:)", span) or \
                re.fullmatch(r"(?:~/|/)?(?:[\w.-]+/)+", span):
            # A trailing slash explicitly marks a directory, not a division formula.
            return self.markup.code(span)
        if allow_paper and _names_code(span):
            return self.markup.code(span)
        if not allow_paper:
            try:
                self.read(span)
            except ParseError:
                if self.slot_tex(span) is None:
                    # A quoted operator has no operands, but still has its checked
                    # written glyph. Other incomplete syntax remains literal code.
                    try:
                        tokens = tokenize(span)
                    except ParseError:
                        return self.markup.code(span)
                    if not (len(tokens) == 2 and tokens[0].kind == "sym"
                            and tokens[0].text in LINE_OPERATORS.keys() | {"&&", "||", "¬"}):
                        return self.markup.code(span)
            return self.tex("", span, display=False)
        if re.search(r"\\[A-Za-z]+|\bmod\b|…", span):
            return self.tex(_paper_tex(span, latex=isinstance(self.markup, LatexMarkup)),
                            span, display=False, written=False)
        pieces = segments(span)
        if any(isinstance(piece, Words) for piece in pieces):
            return "".join(segment_markup(piece, self, inline=True) for piece in pieces)
        try:
            return self.term(self.read(span), span, display=False)
        except ParseError:
            if (tex := self.slot_tex(span)) is not None:
                return self.tex(tex, span, display=False)
            if not re.search(r"[A-Za-z]{3,}|[A-Za-z]\.[A-Za-z]", span):
                # Not TeX, so TeX's specials are characters: a docstring's `&&`, Lean's Boolean
                # conjunction, once stopped LuaLaTeX.
                return self.tex(_paper_tex(re.sub(r"([&%#$])", r"\\\1", span),
                                           latex=isinstance(self.markup, LatexMarkup)), span,
                                display=False, written=False)
            return self.markup.fallback(span)

    def binders(self, source: str) -> str:
        """Typeset declaration syntax without paraphrasing or dropping instance assumptions."""
        try:
            groups = parse_declaration_binders(source)
        except ParseError:
            if self.context and self.context.recognizes(source):
                return self.tex("", source, False)
            self.unparsed.append(source)
            return self.markup.fallback(source)
        return " ".join(self.tex("", source[g.start:g.end], False) for g in groups)

    def line(self, source: str) -> str:
        """Typeset a written declaration row, retaining open delimiters and continuation marks.

        Only unmatched brackets are separated from their terms. Balanced expressions still
        go through the ordinary reader, so an unsupported proof argument is never shortened.
        """
        if self.context and self.context.recognizes(source):
            return self.tex("", source, display=False)
        tex = self.fragment_tex(source)
        if tex is None:
            self.unparsed.append(source)
            return self.markup.fallback(source)
        return self.tex(tex, source, display=False)

    def fragment_tex(self, source: str) -> str | None:
        try:
            self.read(source)
            return ""
        except ParseError:
            pass
        if (tex := self.slot_tex(source)) is not None:
            return tex
        try:
            kind, binders = parse_quantifier_header(source)
            return QUANTIFIER_SYMBOLS[kind] + " " + r",\ ".join(
                self.typesetter.binder(b) for b in binders) + ","
        except ParseError:
            pass
        # A sentence/list separator at a row's end is retained after its complete term.
        if source.endswith(","):
            tex = self.fragment_tex(source[:-1].rstrip())
            return None if tex is None else tex + ","
        for op, symbol in LINE_OPERATORS.items():
            if source.startswith(op + " "):
                tex = self.fragment_tex(source[len(op):].lstrip())
                return None if tex is None else symbol + " " + tex
        pairs = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
        try:
            tokens = tokenize(source)
        except ParseError:
            return None
        stack: list[int] = []
        unmatched: list[int] = []
        for index, token in enumerate(tokens):
            if token.text in pairs:
                stack.append(index)
            elif token.text in pairs.values():
                if stack and pairs[tokens[stack[-1]].text] == token.text:
                    stack.pop()
                else:
                    unmatched.append(index)
        unmatched = sorted(unmatched + stack)
        if not unmatched:
            return None
        brackets = {"{": r"\{", "}": r"\}", "⟨": r"\langle", "⟩": r"\rangle",
                    "⦃": r"\{\!\{", "⦄": r"\}\!\}"}
        pieces: list[str] = []
        start = 0
        for index in unmatched:
            token = tokens[index]
            if part := source[start:token.start].strip():
                tex = self.fragment_tex(part)
                if tex is None:
                    return None
                pieces.append(tex)
            pieces.append(brackets.get(token.text, token.text))
            start = token.start + len(token.text)
        if part := source[start:].strip():
            tex = self.fragment_tex(part)
            if tex is None:
                return None
            pieces.append(tex)
        return " ".join(pieces)

    def resolve(self, page: str) -> str:
        return self.markup.resolve(page, Typeset(tuple(self.requests), tuple(self.sources),
                                                 self.unparsed))


def visible_length(tex: str) -> int:
    """About how many symbols `tex` sets: its characters less commands, braces, and scripts'
    marks, a command counting as one."""
    tex = re.sub(r"\\(implies|iff|mapsto|Longrightarrow)\b", "xxxx", tex)
    # A relation is set with thick space on each side: count it as two symbols.
    tex = re.sub(r"\\mathrel\{\\(?:land|lor)\}|\\(neq|in|notin|le|ge|mid|nmid|subseteq|subset|equiv|to)\b|[=<>]",
                 "xx", tex)
    return len(re.sub(r"\\[A-Za-z]+", "x", re.sub(r"\\(left|right|mathrm|mathit|mathcal|mathbb|"
                                                  r"operatorname|text|,|;|!| )", "", tex)).replace(
        "{", "").replace("}", "").replace("_", "").replace("^", "").replace(" ", ""))


NARROW: Final = 28  # about what a phone's column holds, in symbols
WIDE: Final = 58  # about what the page's column holds
_CHAINS: Final[dict[str, tuple[str, int]]] = {
    "→": (r"\implies", IMPLIES), "∧": (r"\land", AND), "∨": (r"\lor", OR), "↔": (r"\iff", IFF)}


def broken_lines(typesetter: Typesetter, term: Term, depth: int = 0) -> list[tuple[int, str]]:
    """A long formula as lines for a narrow screen, each with its indentation: a quantifier's
    binders, then its body indented; a chain of implications or conjunctions, one part a line,
    each after the first led by its connective; an equation, its right side on the next line."""
    rendered = typesetter.render(term)
    if visible_length(rendered.tex) <= NARROW:
        return [(depth, rendered.tex)]
    if isinstance(term, Quant) and term.kind in QUANTIFIER_SYMBOLS:
        symbol = QUANTIFIER_SYMBOLS[term.kind]
        binders = r",\ ".join(typesetter.binder(b) for b in term.binders)
        return [(depth, f"{symbol} {binders},")] + broken_lines(typesetter, term.body, depth + 1)
    if isinstance(term, Infix) and term.op in _CHAINS:
        connective, prec = _CHAINS[term.op]
        parts: list[Term] = []
        rest: Term = term
        while isinstance(rest, Infix) and rest.op == term.op:
            parts.append(rest.lhs)
            rest = rest.rhs
        parts.append(rest)
        found: list[tuple[int, str]] = []
        for index, part in enumerate(parts):
            last = index == len(parts) - 1
            inner = typesetter.render(part)
            if inner.prec < prec + 1 and not (last and inner.prec == BINDER):
                part_lines = [(depth, typesetter.at(part, prec + 1))]
            else:
                part_lines = broken_lines(typesetter, part, depth)
            if index > 0:
                first_depth, first_tex = part_lines[0]
                part_lines[0] = (first_depth, f"{connective} {first_tex}")
            found += part_lines
        return found
    if isinstance(term, Infix) and term.op in RELATIONS:
        lhs = typesetter.at(term.lhs, RELATION + 1)
        rhs_lines = broken_lines(typesetter, term.rhs, depth + 1)
        rhs_depth, rhs_tex = rhs_lines[0]
        return [(depth, lhs), (rhs_depth, f"{RELATIONS[term.op]} {rhs_tex}")] + rhs_lines[1:]
    return [(depth, rendered.tex)]


def aligned(lines: list[tuple[int, str]]) -> str:
    # \iff/\implies insert leading glue, and TeX spaces relation and binary atoms
    # differently after an alignment tab. Start each connective as one ordinary atom
    # with explicit trailing space, so its visible left edge shares the same column.
    connectives = {"iff": "Longleftrightarrow", "implies": "Longrightarrow",
                   "land": "land", "lor": "lor"}

    def ordinary(match: re.Match[str]) -> str:
        return "\\mathord{\\" + connectives[match[1]] + r"}\;"

    rows = [("\\quad " * depth) + re.sub(r"^\\(iff|implies|land|lor)\b", ordinary, tex)
            for depth, tex in lines]
    return r"\begin{aligned} " + r" \\ ".join("& " + row for row in rows) + r" \end{aligned}"


def should_display(tex: str) -> bool:
    """A formula is displayed, on a line of its own, when it is long or has a big operator."""
    return visible_length(tex) > DISPLAY_LENGTH or any(b in tex for b in _BIG if b != r"\frac")


# A control word directly before a non-ASCII character. TeX ends a control word at the first
# character that is not a letter, and LuaLaTeX's letters include combining marks and code points
# newer than Python's Unicode database. A space, which TeX skips, ends it there whatever the
# character: `\alpha²` stays `\alpha` squared, and `\inͯ` can never read as one undefined name.
# It starts only after an even run of backslashes: in `\\café`, `\\` is TeX's row break.
_CONTROL_WORD_BEFORE_NON_ASCII: Final = re.compile(
    r"(?<!\\)((?:\\\\)*\\[A-Za-z]+)(?=[^\x00-\x7f])")


def _paper_tex(span: str, *, latex: bool) -> str:
    tex = re.sub(r"\(mod ([^()]*(?:\([^()]*\)[^()]*)*)\)", r"\\pmod{\1}", span)
    tex = re.sub(r"\bmod\b", r"\\bmod", tex)
    tex = tex.replace("√", r"\surd ").replace("…", r"\dots ")
    if latex:
        tex = _CONTROL_WORD_BEFORE_NON_ASCII.sub(r"\1 ", tex)
        validate_comment_math(tex)
        # The print backend positions scripts too; check the exact tokens it emits.
        validate_comment_math(_math_scripts(tex))
    return tex


# ---------------------------------------------------------------------------------------------
# Prose.


def _names_code(span: str) -> bool:
    """Whether a comment's backquoted span names code, not mathematics: one qualified or snake_case
    name (`ArtaReader.Counterparts`, `norm_one`), a tool's command (`arta citations Corpus.Axler`),
    or one name that spells a Greek letter (the tactic `omega`), since a comment that means the
    letter writes `ω`. `Nat.succ n` is an application, and remains a formula."""
    if re.match(r"(?:arta|lake|python3?|git) \S", span):
        return True
    if not re.fullmatch(r"[^\W\d][\w.']*", span):
        return False
    return bool(re.search(r"[._]", span)) or span in GREEK_NAMES


def prose_markup(text: str, formulas: Formulas, *, allow_paper: bool = True) -> str:
    """Docstring markdown: paragraphs, headings, lists, `**bold**`, `*italic*`, and backquoted
    spans typeset as formulas."""
    blocks = re.split(r"\n\s*\n", text.strip())
    out: list[str] = []
    for block in blocks:
        lines = block.strip().split("\n")
        heading = re.match(r"^(#{1,4})\s+(.*)", lines[0])
        if heading:
            level = min(len(heading.group(1)) + 1, 5)
            out.append(formulas.markup.heading(
                level, inline_markup(heading.group(2), formulas, allow_paper=allow_paper)))
            # A heading's words may run straight on to its paragraph, with no blank line between.
            lines = lines[1:]
        if not lines:
            continue
        if all(re.match(r"^\s*>", line) for line in lines):
            quoted = "\n".join(re.sub(r"^\s*> ?", "", line) for line in lines)
            out.append(quotation_markup(quoted, formulas, allow_paper=allow_paper))
        elif all(re.match(r"^\s*[-*]\s", line) for line in lines):
            items = [inline_markup(re.sub(r'^\s*[-*]\s', '', line), formulas,
                                   allow_paper=allow_paper) for line in lines]
            out.append(formulas.markup.bullets(items))
        else:
            out.append(formulas.markup.paragraph(
                inline_markup(' '.join(line.strip() for line in lines), formulas,
                              allow_paper=allow_paper)))
    return formulas.markup.prose(out)


def quotation_markup(text: str, formulas: Formulas, *, allow_paper: bool = True) -> str:
    """Keep a quotation's written lines, aligning only chains aligned in its source."""
    lines = tuple(ProofLine(line.lstrip(" "), len(line) - len(line.lstrip(" ")), 0)
                  for line in text.split("\n"))
    blocks: list[str] = []
    start = 0
    while start < len(lines):
        end = start + 1
        if end < len(lines):
            column = lines[end].column
            while end < len(lines) and lines[end].column == column \
                    and lines[end].text[:1] in CHAIN_RELATIONS:
                end += 1
        if aligned_relation_column(lines[start:end]) is None:
            end = start + 1
        blocks.append(proof_lines_markup(lines[start:end], formulas,
                                          lambda source, _row, _offset: inline_markup(
                                              source, formulas, allow_paper=allow_paper)))
        start = end
    return formulas.markup.quotation(formulas.markup.block(blocks))


def inline_markup(text: str, formulas: Formulas, *, allow_paper: bool = False) -> str:
    parts = re.split(r"(`[^`]+`)", text)
    out: list[str] = []
    for part in parts:
        if part.startswith("`") and part.endswith("`") and len(part) > 1:
            out.append(formulas.paper(part[1:-1], allow_paper=allow_paper))
        else:
            out.append(formulas.markup.emphasis(formulas.markup.escape(part)))
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# Results.


def _statement_rows(item: ProofItem) -> str:
    """A statement sentence's written rows, with those the proof reader nests under it: `(a) …`
    under `Then the following hold:` is the statement's own list, not a proof's block."""
    if not isinstance(item, Sentence):
        return "\n".join("-- " + row for row in item.text.split("\n"))
    own = "\n".join(" " * row.column + row.text + (
        " -- " + row.note.replace("\n", "\n" + " " * row.column + "-- ")
        if row.note is not None else "")
                    for row in item.layout) if item.layout else item.text
    return "\n".join((own, *map(_statement_rows, item.block)))


def statement_markup(result: Result, formulas: Formulas) -> str:
    """Typeset the written conclusion, retaining every binder without guessing its role."""
    if result.arta:
        # A noted fact renders as a proof's sentence does, its justification opened on demand; the
        # statement's other sentences as before.
        noted = statement_sentences(result.source, result.statement, result.line)
        if noted is None:
            # The document reader trims the header's outer whitespace. Restore the
            # first row's column before measuring its continuations against it.
            start = result.source.find(result.statement)
            line_start = result.source.rfind("\n", 0, start) + 1 if start >= 0 else 0
            leading = result.source[line_start:start] if start >= 0 else ""
            source = leading + result.statement if not leading.strip() else result.statement
            return formulas.markup.statement("", form_markup(source, formulas))
        return formulas.markup.statement("", formulas.markup.block([
            formulas.markup.comment(inline_markup(item.text, formulas, allow_paper=True), item.quoted)
            if isinstance(item, Quote) else noted_markup(item, formulas)
            if isinstance(item, Sentence) and item.justification is not None
            else form_markup(_statement_rows(item), formulas)
            for item in noted]))
    formulas = replace(formulas, context=SourceContext.of(
        result.declaration, (result.statement,), binders=result.binders))
    if "\n" in result.declaration:
        # The statement is the header's suffix. Keep its original rows, including the
        # colon's position, instead of reflowing a flattened string into a giant display.
        statement_start = result.declaration.rfind(result.statement)
        rows: list[ProofRow] = []
        offset = 0
        for line in result.declaration.splitlines():
            split = max(0, min(len(line), statement_start - offset))
            before, after = line[:split].strip(), line[split:].strip()
            parts: list[str] = []
            colon = before.endswith(":")
            binders = before[:-1].rstrip() if colon else before
            if binders:
                parts.append(formulas.binders(binders))
            if colon:
                parts.append(":")
            if after:
                mixed = formulas.surface.formula(after)
                parts.append(formulas.surface_parts(mixed, display=False)
                             if mixed and any(isinstance(part, Words) for part in mixed)
                             else formulas.line(after))
            if parts:
                rows.append(ProofRow(0, len(line) - len(line.lstrip()), "", " ".join(parts), None, None))
            offset += len(line) + 1
        return formulas.markup.statement("", formulas.markup.proof_rows(rows, False))
    binders = formulas.binders(result.binders) + " :" if result.binders else ""
    return formulas.markup.statement(binders, formulas.lean(result.statement))


@dataclass(frozen=True)
class Heading:
    """A result's heading in its source's order around its Lean name: `lead` (kind and number,
    `Theorem 6.26`) before the name, `title` (`(Bessel’s inequality)`, or empty) after it."""
    lead: str
    title: str


# A docstring title's opening kind and number, `Lemma 1.2`, which go before the name.
_TITLE_LEAD: Final = re.compile(
    rf"^((?:Theorem|Lemma|Proposition|Corollary|Example)\b(?:\s+{BOOK_NUMBER}(?=[\s.]|$))?)\.?\s*",
    re.IGNORECASE)


def _heading(result: Result) -> tuple[Heading, str | None]:
    """The result's heading, from its ArtaReader heading line or its docstring's bold opening, and
    the rest of the docstring."""
    keyword = result.keyword.capitalize()
    lead = keyword + (" " + result.ref if result.ref else "")
    if result.arta:
        return Heading(lead, result.title), result.doc
    if result.doc:
        match = re.match(r"^\*\*(.+?)\*\*\s*", result.doc, re.DOTALL)
        if match:
            title = match.group(1).rstrip(".")
            if result.ref and not re.match(
                    r"^(?:(?:Theorem|Lemma|Proposition|Corollary|Example)\s+)?" +
                    re.escape(result.ref) + r"(?:\b|\s|$)", title, re.IGNORECASE):
                title = f"{result.ref} {title}"
            if not re.match(r"^(Theorem|Lemma|Proposition|Corollary|Example)\b", title, re.IGNORECASE):
                title = f"{keyword} {title}"
            opening = _TITLE_LEAD.match(title)
            assert opening is not None  # the title opens with a kind, added above if missing
            return (Heading(opening.group(1), title[opening.end():]),
                    result.doc[match.end():].strip() or None)
    return Heading(lead, ""), result.doc


def result_markup(result: Result, formulas: Formulas) -> str:
    heading, rest = _heading(result)
    preamble = prose_markup(rest, formulas) if rest else ""
    if result.setup:
        preamble += setup_markup(result.setup, formulas)
    statement = convention_markup(result.setup, formulas) + statement_markup(result, formulas)
    allow_paper = not result.arta
    return formulas.markup.result(
        result.name or str(result.line), inline_markup(heading.lead, formulas, allow_paper=allow_paper),
        result.name,
        inline_markup(heading.title, formulas, allow_paper=allow_paper) if heading.title else "",
        statement, preamble or None,
        block_markup(result.proof, formulas) if result.proof is not None else None,
        result.line, result.source, proof_headed=bool(result.proof and
            isinstance(result.proof[0], Sentence) and result.proof[0].heading))


def block_markup(items: tuple[ProofItem, ...], formulas: Formulas) -> str:
    sentences = [index for index, item in enumerate(items) if isinstance(item, Sentence)]
    first_sentence = sentences[0] if sentences else -1
    next_text = {index: following.text for index, next_index in zip(sentences, sentences[1:])
                 if isinstance(following := items[next_index], Sentence)}
    empty_analyses = {index for index in sentences if isinstance(item := items[index], Sentence)
                      and not item.block and is_empty_case_analysis(item.text, next_text.get(index))}
    # An opening and its first sibling need two following rows between them. A
    # multirow first sibling already keeps those rows; a one-row sibling needs
    # the next one. A Case or a sentence with a block keeps its own body.
    argument_starts = {index for index in sentences
                       if isinstance(item := items[index], Sentence)
                       and not item.block and opens_argument(item.text) and index not in empty_analyses}
    first_followers = {following for index, following in zip(sentences, sentences[1:])
                       if index in argument_starts}
    closings = {index for index in sentences if isinstance(item := items[index], Sentence)
                and not item.block and (index == sentences[-1] or closes_argument(item.text)
                                        or index in empty_analyses)}
    before_closings = {index for index, following in zip(sentences, sentences[1:])
                       if following in closings}
    parts = [
        formulas.markup.comment(inline_markup(item.text, formulas, allow_paper=True), item.quoted)
        if isinstance(item, Quote) else sentence_markup(
            item, formulas, keep_opening=index + 1 < len(items) and (
                index == first_sentence or index in first_followers
                or bool(PART_LABEL.match(item.text))))
        for index, item in enumerate(items)]
    kept = formulas.markup.keep_with_next()
    return formulas.markup.block([
        # A closing sentence stays with its predecessor even when it has written
        # continuations, or closes one obligation before a sibling argument.
        part + kept if index + 1 < len(items) and not part.endswith(kept) and (
            isinstance(items[index], Quote)
            or index in argument_starts or index in before_closings) else part
        for index, part in enumerate(parts)])


def segment_markup(segment: Segment, formulas: Formulas, *, inline: bool = False,
                   pad: tuple[bool, bool] = (False, False)) -> str:
    if isinstance(segment, Words):
        return formulas.markup.escape(segment.text)
    if isinstance(segment, Formula):
        if segment.surface:
            return formulas.surface_parts((segment,), display=False if inline else None, pad=pad)
        return formulas.lean(segment.source, display=False if inline else None, pad=pad)
    return binding_markup(segment, formulas, inline=inline)


def segments_markup(segments: list[Segment], formulas: Formulas) -> str:
    """A row's words and formulas, inline. A formula that prose interrupts, `q is monic` then
    `∧ q`, keeps its operator infix, the operator's space standing for the word space beside it
    (as `Formulas.surface_parts` does within one formula)."""
    pads = [(False, False)] * len(segments)
    texts = [s.text if isinstance(s, Words) else "" for s in segments]
    for i, segment in enumerate(segments):
        if not isinstance(segment, Formula):
            continue
        left, right = infix_edges(segment.source)
        left = left and i > 0 and isinstance(segments[i - 1], Words)
        right = right and i + 1 < len(segments) and isinstance(segments[i + 1], Words)
        pads[i] = (left, right)
        if left:
            texts[i - 1] = texts[i - 1].rstrip()
        if right:
            texts[i + 1] = texts[i + 1].lstrip()
    return "".join(formulas.markup.escape(texts[i]) if isinstance(s, Words)
                   else segment_markup(s, formulas, inline=True, pad=pads[i])
                   for i, s in enumerate(segments))


def _binding_source(binding: Binding) -> str:
    return binding.names + (f" {binding.relation} {binding.type}" if binding.type else "") \
        + (f" = {binding.value}" if binding.value else "")


def binding_markup(binding: Binding, formulas: Formulas, *, inline: bool = False) -> str:
    """Keep a written binding's order; traditional notation is an explicit table choice."""
    source = _binding_source(binding)
    if formulas.context is None:
        parts = tuple(part for part in (binding.type, binding.value) if part is not None)
        formulas = replace(formulas, context=SourceContext.of(source, parts))
    return formulas.tex("", source, display=False)


@dataclass(frozen=True)
class _WrittenSegment:
    start: int
    end: int
    segment: Segment


def _written_segments(source: str, parts: list[Segment]) -> tuple[_WrittenSegment, ...] | None:
    """Locate a complete sentence's classified slots without guessing across missing text.

    Readers may normalize whitespace. Every other written character must be accounted for
    in order before their classifications can be projected onto the original physical rows.
    """
    found: list[_WrittenSegment] = []
    cursor = 0
    for part in parts:
        if isinstance(part, Words):
            text = part.text
        elif isinstance(part, Formula):
            text = part.source
        else:
            text = _binding_source(part)
        pattern = r"\s+".join(re.escape(word) for word in text.split())
        if not pattern:
            continue
        start = cursor + len(source[cursor:]) - len(source[cursor:].lstrip())
        match = re.compile(pattern).match(source, start)
        if match is None:
            return None
        if match.start() > cursor:
            found.append(_WrittenSegment(cursor, match.start(), Words(source[cursor:match.start()])))
        found.append(_WrittenSegment(match.start(), match.end(), part))
        cursor = match.end()
    if source[cursor:].strip():
        return None
    if cursor < len(source):
        found.append(_WrittenSegment(cursor, len(source), Words(source[cursor:])))
    return tuple(found)


def _row_starts(source: str, layout: tuple[ProofLine, ...]) -> tuple[int, ...] | None:
    starts: list[int] = []
    cursor = 0
    for row in layout:
        start = source.find(row.text, cursor)
        if start < 0 or source[cursor:start].strip():
            return None
        starts.append(start)
        cursor = start + len(row.text)
    return tuple(starts) if not source[cursor:].strip() else None


def proof_part_words(text: str, formulas: Formulas) -> str:
    """Declared names stay prose; explicit part formulas keep mathematical typography."""
    if re.fullmatch(r"[A-Za-z ,()-]+", text):
        return formulas.markup.escape(text)
    return formulas.lean(text, display=False)


def noted_markup(sentence: Sentence, formulas: Formulas) -> str:
    """A statement's noted fact as a proof's sentence: its period, which ends a statement's
    sentence and no proof's, set as words after its last row's text."""
    last = sentence.layout[-1] if sentence.layout else None
    if last is None or not last.text.rstrip().endswith("."):
        return sentence_markup(sentence, formulas)
    stripped = last.text.rstrip()[:-1].rstrip()
    layout = sentence.layout[:-1] + (replace(last, text=stripped),)
    text = sentence.text.rstrip()
    text = text[:-1].rstrip() if text.endswith(".") else text
    return sentence_markup(replace(sentence, text=text, layout=layout), formulas, period=True)


def sentence_markup(sentence: Sentence, formulas: Formulas, *, period: bool = False,
                    keep_opening: bool = False) -> str:
    formulas = replace(formulas, source_line=sentence.line)
    if sentence.heading:
        text = sentence.text
        prefix = next((p for p in ("Proof of ", "Proof that ") if text.startswith(p)), "")
        heading_body = (formulas.markup.escape(prefix) + proof_part_words(text[len(prefix):], formulas)) if prefix else formulas.markup.escape(text)
        note = formulas.markup.comment(inline_markup(sentence.note, formulas, allow_paper=True),
                                       sentence.note.startswith('"')) if sentence.note else ""
        return (formulas.markup.proof_heading(heading_body) + note
                + formulas.markup.indented(block_markup(sentence.block, formulas), BLOCK_STEP))
    layout = sentence.layout or (ProofLine(sentence.text, 0, sentence.line,
                                          sentence.note, sentence.justification),)
    # The text reader needs the physical-line boundary of Claims.consequence;
    # Lean's token-based lookup still recognizes this as the complete sentence.
    parts = formulas.split("\n".join(row.text for row in layout), sentence.line)
    layout = joined_script_rows(layout, parts)
    complete: list[str] = []
    for segment in parts:
        if isinstance(segment, Formula):
            complete.append(segment.source)
        elif isinstance(segment, Binding):
            complete.extend(part for part in (segment.type, segment.value) if part is not None)
    context = SourceContext.of(sentence.text, tuple(complete), layout="\n".join(
        " " * row.column + row.text for row in layout))
    bindings = tuple(_binding_source(part) for part in parts if isinstance(part, Binding))
    if bindings:
        # A continued binding's first row includes its names and relation, before its
        # type/value slot. Recognize that whole math range across physical rows.
        binding_ranges = SourceContext.of(sentence.text, bindings).formulas
        context = replace(context, formulas=context.formulas + binding_ranges)
    formulas = replace(formulas, context=context)
    column = layout[0].column
    written = _written_segments(sentence.text, parts) if len(layout) > 1 else None
    if written is not None and formulas.context is not None:
        written_ranges: list[tuple[int, int]] = []
        for part in written:
            if not isinstance(part.segment, Binding):
                continue
            binding = part.segment
            try:
                for field_source in (binding.names, binding.type, binding.value):
                    if field_source is not None:
                        parse_term(field_source)
            except ParseError:
                continue
            written_ranges.append((part.start, part.end))
        formulas = replace(formulas, context=replace(
            formulas.context, formulas=formulas.context.formulas + tuple(written_ranges)))
    starts = _row_starts(sentence.text, layout) if written is not None else None

    def body(text: str, row: int, offset: int) -> str:
        if written is not None and starts is not None:
            start = starts[row] + offset
            end = start + len(text)
            pieces: list[Segment] = []
            for part in written:
                left, right = max(start, part.start), min(end, part.end)
                if left >= right:
                    continue
                fragment = sentence.text[left:right]
                # A partial binding is still its exact written math; its complete type
                # and value already supplied the annotation context above.
                piece: Segment = Words(fragment) if isinstance(part.segment, Words) else Formula(
                    fragment, surface=isinstance(part.segment, Formula) and part.segment.surface)
                pieces.append(piece)
            return segments_markup(pieces, formulas)
        return segments_markup(formulas.split(text, layout[row].line), formulas)

    def ended(text: str, row: int, offset: int) -> str:
        written = body(text, row, offset)
        return written + formulas.markup.escape(".") if row == len(layout) - 1 else written

    result = proof_lines_markup(layout, formulas, ended if period else body)
    if sentence.block:
        child_columns = [item.layout[0].column for item in sentence.block
                         if isinstance(item, Sentence) and item.layout]
        indentation = max(0, min(child_columns) - column) if child_columns else 2
        result += formulas.markup.keep_with_next() + formulas.markup.indented(
            block_markup(sentence.block, formulas), indentation)
    elif keep_opening and len(layout) == 1:
        # An opening stays with two body rows. Multirow sentences already keep their first
        # two together; a single row needs the next sentence, including when a fraction or
        # power has merged its physical source lines into one mathematical row. A part label
        # shares its first body row, so it too needs one more at the same source margin.
        result += formulas.markup.keep_with_next()
    return result


def joined_script_rows(layout: tuple[ProofLine, ...], parts: list[Segment]) -> tuple[ProofLine, ...]:
    """A fraction or power spans its complete operands even across physical source rows.

    The merged mathematical row retains its first column and the final row's justification.
    A source row with its own note or justification remains an independent attachment.
    """
    if len(layout) < 2:
        return layout
    # Each row at its written column: a `let`'s value ends by layout (`let_body_starts`).
    written_rows = [" " * row.column + row.text for row in layout]
    source = "\n".join(written_rows)
    written = _written_segments(source, parts)
    if written is None:
        return layout
    ranges: list[tuple[int, int]] = []
    for part in written:
        if isinstance(part.segment, Words):
            continue
        try:
            ranges.extend((part.start + a, part.start + b) for a, b in script_spans(
                source[part.start:part.end], column=part.start - (source.rfind("\n", 0, part.start) + 1)))
        except ParseError:
            continue
    rows: list[ProofLine] = []
    cursor = 0
    for row, text in zip(layout, written_rows):
        if rows and any(a < cursor - 1 < b for a, b in ranges) \
                and rows[-1].note is None and rows[-1].justification is None:
            previous = rows.pop()
            rows.append(replace(previous, text=previous.text + " " + row.text,
                                note=row.note, justification=row.justification,
                                justification_indent=row.column - previous.column + row.justification_indent))
        else:
            rows.append(row)
        cursor += len(text) + 1
    return tuple(rows)


def proof_lines_markup(layout: tuple[ProofLine, ...], formulas: Formulas,
                       body: Callable[[str, int, int], str]) -> str:
    column = layout[0].column
    chain = aligned_chain(layout)
    if chain is None:
        return formulas.markup.proof_rows([
            ProofRow(written.line, written.column - column, "", body(written.text, index, 0),
                     written.note, written.justification, written.justification_indent)
            for index, written in enumerate(layout)], False)
    first, relation_column = chain
    # The rows before the one the relations line up under, `By 3.1,`, are ordinary rows.
    rows = [ProofRow(written.line, written.column - column, "", body(written.text, index, 0),
                     written.note, written.justification, written.justification_indent)
            for index, written in enumerate(layout[:first])]
    calculation: list[ProofRow] = []
    for index, written in enumerate(layout[first:], first):
        left = ""
        text = written.text
        offset = 0
        if index == first:
            offset = relation_column - written.column
            left = body(text[:offset].rstrip(), index, 0)
            text = text[offset:]
        # A row right of the relations continues the one before it, inside its cell.
        calculation.append(ProofRow(written.line, written.column - column, left,
                                    body(text, index, offset), written.note,
                                    written.justification, written.justification_indent,
                                    max(0, written.column - relation_column)))
    calculated = formulas.markup.proof_rows(calculation, True)
    return formulas.markup.block([
        formulas.markup.proof_rows(rows, False) + formulas.markup.keep_with_next(),
        calculated]) if rows else calculated


def aligned_chain(lines: tuple[ProofLine, ...]) -> tuple[int, int] | None:
    """Align only relations that the author aligned at the same source column: the row whose
    relation the later rows' relations sit under, and that column. Rows further right continue
    the relation's side, as `= a +` then `b`, so a chain's rows need not all begin with one."""
    for first in range(len(lines) - 1):
        later = lines[first + 1:]
        column = min(line.column for line in later)
        offset = column - lines[first].column
        if offset <= 0 or lines[first].text[offset:offset + 1] not in CHAIN_RELATIONS:
            continue
        if all(line.text[:1] in CHAIN_RELATIONS for line in later if line.column == column):
            return first, column
    return None


def aligned_relation_column(lines: tuple[ProofLine, ...]) -> int | None:
    """The column a sentence's relations line up at, when its first row holds the first of them."""
    chain = aligned_chain(lines)
    return chain[1] if chain is not None and chain[0] == 0 else None


# A junk-value convention a declaration cites by attribute, where no clause of its statement fits.
_CONVENTION_ATTRIBUTE: Final = re.compile(r'\bjunk_convention\s+"([^"]+)"')


def setup_markup(setup: Setup, formulas: Formulas) -> str:
    """A declaration's attributes: folded away, unless they waive a check, which is shown."""
    if WAIVER.search(setup.source):
        return formulas.markup.opt_out(setup.source, setup.line, "waiver")
    # Recover only the missed commands, with their own rows and strictness tags.
    # A setup run may also contain imports and scopes that stay folded away.
    if formulas.read_options(setup.source, setup.line):
        return "\n".join(option_markup(item, formulas) if isinstance(item, OptOut)
                         else formulas.markup.setup(item.source, item.line)
                         for item in split_opt_outs(setup.source, setup.line, formulas.read_options))
    return formulas.markup.setup(setup.source, setup.line)


def option_markup(option: OptOut, formulas: Formulas) -> str:
    """Record commands only when emitting their visible option disclosure."""
    rendered = formulas.markup.opt_out(option.source, option.line, option.tag)
    if rendered:
        formulas.option_disclosures[rendered] = tuple(setting.key for setting in formulas.read_options(option.source, option.line))
    return rendered


def convention_markup(setup: Setup | None, formulas: Formulas) -> str:
    """The conventions a result cites by attribute (`@[junk_convention "…"]`), where no clause of
    its statement fits: part of what it says, so shown with its statement, as its words, `Under
    total polynomial degree.`, in the checked style, as a statement's clause is."""
    names = _CONVENTION_ATTRIBUTE.findall(setup.source) if setup else []
    if not names:
        return ""
    return formulas.markup.paragraph(inline_markup("Under " + " and ".join(names) + ".", formulas))


def other_markup(item: Other, formulas: Formulas) -> str:
    preamble = prose_markup(item.doc, formulas) if item.doc else ""
    if item.setup:
        preamble += setup_markup(item.setup, formulas)
    return formulas.markup.other(item.keyword, item.name,
                                preamble or None, item.source)


def form_rows(source: str, parts: tuple[Formula | Words, ...]) -> tuple[str, ...]:
    """Keep physical rows except where a break would detach a mathematical script."""
    protected: list[tuple[int, int]] = []
    cursor = 0
    for part in parts:
        text = part.text if isinstance(part, Words) else part.source
        if isinstance(part, Formula):
            try:
                column = cursor - (source.rfind("\n", 0, cursor) + 1)
                protected.extend((cursor + a, cursor + b)
                                 for a, b in script_spans(text, column=column))
            except ParseError:
                pass  # Unsupported syntax keeps the existing rows and their visible fallback.
        cursor += len(text)
    rows: list[str] = []
    cursor = 0
    for newline in re.finditer("\n", source):
        if any(a < newline.start() < b for a, b in protected):
            continue
        rows.append(source[cursor:newline.start()])
        cursor = newline.end()
    if cursor < len(source):
        rows.append(source[cursor:])
    return tuple(rows)


def form_markup(source: str, formulas: Formulas) -> str:
    """Keep source rows and their columns, scripts whole, and labelled clauses as a list."""
    parts = formulas.surface.form(source, read=formulas.read)
    # Recognize complete formulas before splitting their physical source rows.
    formulas = replace(formulas, context=SourceContext.of(
        source, tuple(part.source for part in parts if isinstance(part, Formula))))
    words: list[tuple[int, int]] = []
    cursor = 0
    for part in parts:
        text = part.text if isinstance(part, Words) else part.source
        if isinstance(part, Words):
            words.append((cursor, cursor + len(text)))
        cursor += len(text)
    rows: list[str] = []
    clauses: list[list[ProofRow]] = []
    cursor = 0
    margin = len(source) - len(source.lstrip())
    labels = {start for start, _ in formulas.surface.labels(source)}
    for row in form_rows(source, parts):
        fragments: list[Formula | Words] = []
        start = cursor
        for left, right in words:
            left, right = max(left, cursor), min(right, cursor + len(row))
            if left >= right:
                continue
            if left > start:
                fragments.append(Formula(source[start:left]))
            fragments.append(Words(source[left:right]))
            start = right
        if start < cursor + len(row):
            fragments.append(Formula(source[start:cursor + len(row)]))
        body = formulas.surface_parts(tuple(fragments), display=False).strip()
        column = len(row) - len(row.lstrip())
        first = cursor + column
        written = ProofRow(0, column - margin, "", body, None, None)
        if first in labels:
            clauses.append([written])
        elif clauses:
            clauses[-1].append(written)
        else:
            rows.append(formulas.markup.proof_rows([written], False))
        cursor += len(row) + 1
    written_rows = len(rows) + sum(map(len, clauses))
    rows = [row + formulas.markup.between_rows(index, written_rows) if index + 1 < len(rows)
            else row for index, row in enumerate(rows)]
    if clauses:
        if rows:
            rows[-1] += formulas.markup.keep_with_next()  # the line that introduces the list
        rows.append(formulas.markup.labelled_items([
            formulas.markup.paragraph(clause[0].body)
            + (formulas.markup.keep_with_next() if len(clause) > 1 else "")
            + formulas.markup.proof_rows([
                replace(row, indent=row.indent - clause[0].indent) for row in clause[1:]], False)
            for clause in clauses], keep_together=written_rows <= MOST_ROWS_KEPT_TOGETHER))
    return formulas.markup.block(rows)


# ---------------------------------------------------------------------------------------------
# The page.


def sections_with_text(document: Document, read_options: OptionReader = text_option_settings) -> bool:
    """Whether the page has text or visible options beyond its folded Lean setup."""
    return any(not isinstance(item, Setup) or read_options(item.source, item.line)
               for item in document.items)


def document_selectors(document: Document) -> frozenset[str]:
    """The written declaration names and references accepted by a result selection."""
    return frozenset(selector for item in document.items
                     if isinstance(item, (Result, Other))
                     for selector in (item.name, item.ref if isinstance(item, Result) else None)
                     if selector)


def render_page(document: Document, table: Table, title: str,
                only: frozenset[str] = frozenset(), standalone: bool = True,
                read: Callable[[str], Term] = parse_term,
                split: Callable[[str, int], list[Segment]] | None = None, *,
                show_justifications: bool = False, surface: Surface | None = None,
                read_options: OptionReader = text_option_settings) -> tuple[str, Formulas]:
    """The page for `document`, or for the results named in `only`, its formulas read by `read`;
    and its formulas, whose `unparsed` and typesetter's `unknown` say what the reader and the
    table did not cover. Its `matched_selectors` and `available_selectors` report the selection."""
    return _render(document, table, title, only, standalone, read, split, HtmlMarkup(),
                   surface, read_options)


def render_latex(document: Document, table: Table, title: str,
                 only: frozenset[str] = frozenset(), standalone: bool = True,
                 read: Callable[[str], Term] = parse_term,
                 split: Callable[[str, int], list[Segment]] | None = None, *,
                 show_justifications: bool = False, surface: Surface | None = None,
                 read_options: OptionReader = text_option_settings) -> tuple[str, Formulas]:
    """The same proof as `render_page`, typeset through LaTeX for print."""
    return _render(document, table, title, only, standalone, read, split, LatexMarkup(show_justifications=show_justifications),
                   surface, read_options)


def _render(document: Document, table: Table, title: str, only: frozenset[str], standalone: bool,
            read: Callable[[str], Term], split: Callable[[str, int], list[Segment]] | None,
            markup: Markup, surface: Surface | None, read_options: OptionReader) -> tuple[str, Formulas]:
    typesetter = Typesetter(table)
    formulas = Formulas(typesetter, read, markup=markup) if split is None \
        else Formulas(typesetter, read, split, markup=markup)
    formulas.read_options = read_options
    formulas.available_selectors = document_selectors(document)
    formulas.matched_selectors = only & formulas.available_selectors
    if surface is not None:
        formulas.surface = surface
        original_split = formulas.split

        def split_surface(text: str, line: int) -> list[Segment]:
            return [part for segment in original_split(text, line) for part in (
                surface.formula(segment.source) or (segment,)
                if isinstance(segment, Formula) else (segment,))]

        formulas.split = split_surface
    sections: list[str] = []
    for item in setup_runs(document.items):
        formulas = replace(formulas, source_line=getattr(item, "line", 1))
        if only and not (isinstance(item, OptOut)
                         or isinstance(item, Setup) and read_options(item.source, item.line)
                         or isinstance(item, (Result, Other)) and (item.name in only or
                                                                  getattr(item, "ref", None) in only)):
            continue
        if isinstance(item, Prose):
            prose = prose_markup(item.text, formulas, allow_paper=item.from_comment)
            sections.append(markup.comment(prose, False) if item.quiet
                            else markup.prose_section(prose))
        elif isinstance(item, Setup):
            sections.append(setup_markup(item, formulas))
        elif isinstance(item, OptOut):
            sections.append(option_markup(item, formulas))
        elif isinstance(item, Result):
            sections.append(result_markup(item, formulas))
        elif isinstance(item, Standing):
            sections.append(markup.standing(form_markup(item.source, formulas), item.line))
        elif isinstance(item, Adaptor):
            sections.append(markup.paragraph(markup.escape(item.source)))
        else:
            sections.append(other_markup(item, formulas))
    if not only and not sections_with_text(document, read_options):
        # A file of imports alone, such as one that gathers a chapter's support: say so, since a
        # reader who opens its page would otherwise find nothing.
        sections.append(markup.paragraph(markup.escape(
            "This file only imports other files; it states nothing of its own.")))
    body = "\n".join(sections)
    return formulas.resolve(markup.document(title, body, standalone)), formulas
