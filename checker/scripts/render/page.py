"""One page from the checker's render document, as HTML or LaTeX.

`build_page` walks `document.Document` element by element and closes every unit of it through
`ElementEmitter`: each is emitted visibly, treated as layout, or omitted for a stated reason, and
every container is checked to hold what its children emitted. Formulas are typeset from the
checker's trees (`source_math.formula_tex`) and left as placeholders for `Markup.resolve`, which
typesets them all at once. Nothing here reads a `.lean` file or parses Lean: where the document
gives source text (a definition's body, a raw proof, a command), the page shows it as code.

Comment prose has Markdown's block structure, read from the comment's own text: paragraphs,
list items (a line that wraps in the source stays in its item), tables, headings and block
quotations. A formula, citation or code span inside it is never split by that structure.
"""

from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Final

from render import links, sentence
from render.comment_tex import CommentMathError, validate_comment_math
from render.document import (
    AttributesPart,
    BodyPart,
    ByteSpan,
    CitationInline,
    CodeInline,
    CommandCodeElement,
    CommandPrefixInline,
    CommandPrefixPart,
    CommentDelimInline,
    CommentElement,
    CommentInline,
    CommentPart,
    CommentTexInline,
    ConventionElement,
    DischargeElement,
    DocCommentPart,
    Document,
    Element,
    ElementEmitter,
    EmittedFragment,
    FormulaInline,
    FormulaNode,
    HeaderItemElement,
    HeadingCitationPart,
    HeadingPart,
    Inline,
    ModuleDocElement,
    OptOutElement,
    OptOutNote,
    OtherDeclElement,
    OtherPart,
    ProofHeaderPart,
    ProofStepPart,
    ProofSuffixPart,
    ProseInline,
    RawProofPart,
    RefusedSentencePart,
    ResolvedTarget,
    ResultElement,
    ResultPart,
    SetupElement,
    StandingElement,
    StatementClausePart,
    UnitId,
    WhitespaceElement,
    WhitespaceInline,
    WhitespacePart,
    disclosures_of,
    formula_leaves,
)
from render.forms import (LOGIC_ON_THE_LINE, SIGNS_OF_LOGIC, WORDS_OF_LOGIC, Replacement, on_the_line, signs_of_types,
                          with_types, words_in)
from render.markup import Language, LatexMarkup, Markup, ProofRow, Typeset
from render.mathml import Request
from render.notation import Rule, Table, check_print
from render.provenance import CheckClaim, Conjecture, Contents, Link, Quoted, head_of, quoted_from
from render.sentence import ALONE, Beside
from render.source_math import decide_definition_iff, divide, divisions, formula_tex
from render.table_check import table_replacements
from render.token_check import ProsePiece, check_prose_iff, compounds, writes

Cite = Callable[[str, tuple[links.ResolvedTarget, ...]], str]
_TARGET_KINDS: Final[Mapping[str, links.TargetKind]] = {
    "decl": "decl", "localDisplay": "local_display", "localHyp": "local_hyp"}


def link_targets(targets: Sequence[ResolvedTarget]) -> tuple[links.ResolvedTarget, ...]:
    """The document's citation targets in `links`' vocabulary."""
    return tuple(links.ResolvedTarget(_TARGET_KINDS[t.kind], t.name, t.module) for t in targets)


@dataclass(frozen=True)
class PageOptions:
    """What a page shows: the notation `table`, the declarations `only` selects (empty: all),
    and whether print shows justifications (the HTML page always has them behind a toggle)."""
    table: Table
    only: frozenset[str] = frozenset()
    show_justifications: bool = False


@dataclass(frozen=True)
class PageBody:
    """A page's body with each formula a placeholder, the formulas' requests in order, the reasons against those that
    no typesetter may read, and the emitter that must see the final page (`ElementEmitter.finalize`) before it is resolved."""
    body: str
    requests: tuple[Request, ...]
    sources: tuple[str, ...]
    lines: tuple[int, ...]
    refused: Mapping[int, str]
    emitter: ElementEmitter


def selectors(document: Document) -> frozenset[str]:
    """The names and references `--only` may select in `document`."""
    found: set[str] = set()
    for element in document.elements:
        if isinstance(element, ResultElement):
            found.update(element.metadata.selectors)
        elif isinstance(element, OtherDeclElement) and element.name:
            found.add(element.name)
    return frozenset(found)


def _selected(element: Element, only: frozenset[str]) -> bool:
    """Whether `--only` shows ELEMENT: what it names and what bears on that, the sentences that hold throughout,
    which are a part of every statement after them, and the changes to the check's settings."""
    if not only:
        return True
    if isinstance(element, ResultElement):
        return bool(only & set(element.metadata.selectors))
    if isinstance(element, OtherDeclElement):
        return element.name in only
    return isinstance(element, (StandingElement, ConventionElement, OptOutElement)) or bool(disclosures_of(element))


def _proof_start(parts: Sequence[ResultPart]) -> int:
    """Where a result's proof begins, or past its parts if it has none: at its header or, unheaded, at raw proof
    text after the last clause; raw text before a clause belongs to the statement."""
    last_clause = max((k for k, part in enumerate(parts) if isinstance(part, StatementClausePart)), default=-1)
    return next((k for k, part in enumerate(parts) if isinstance(part, ProofHeaderPart)
                 or isinstance(part, RawProofPart) and k > last_clause), len(parts))


def _language(parts: Sequence[ResultPart]) -> Language:
    """What a result is written in: a numbered theorem may have the signature and the proof of Lean's own."""
    return "Arta" if any(isinstance(part, (StatementClausePart, ProofHeaderPart)) for part in parts) else "Lean"


def contents_of(document: Document, only: frozenset[str] = frozenset()) -> Contents:
    """What the page of `document` shows under `--only`, so far as it speaks of its own check."""
    shown = [element for element in document.elements if _selected(element, only)]
    results = [element for element in shown if isinstance(element, ResultElement)]
    quoted: list[Quoted] = []
    conjectures: list[Conjecture] = []
    for meta in (result.metadata for result in results):
        label, href = meta.ref or meta.title or meta.short_name, f"#{meta.anchor}"
        if meta.cited_premise is not None:
            quoted.append(Quoted(label, meta.decl_kind, meta.cited_premise.source, meta.cited_premise.item, href))
        elif meta.decl_kind == "conjecture":
            conjectures.append(Conjecture(label, meta.full_name, href))
    lines = dict.fromkeys(note.line for element in shown for note in disclosures_of(element))
    worded = [result for result in results if _language(result.parts) == "Arta"]
    return Contents(
        proofs=sum(_proof_start(result.parts) < len(result.parts) for result in worded), quoted=tuple(quoted),
        conjectures=tuple(conjectures), definitions=sum(r.metadata.decl_kind == "definition" for r in results),
        code=len(worded) < len(results) or any(
            isinstance(element, (OtherDeclElement, DischargeElement, CommandCodeElement)) for element in shown),
        opt_outs=tuple(Link(f"line {line}", f"#L{line}") for line in lines),
        hidden=frozenset(_declared(element) for element in document.elements if not _selected(element, only)) - {""})


def _declared(element: Element) -> str:
    """The Lean name that an element declares, or nothing."""
    if isinstance(element, ResultElement):
        return element.metadata.full_name
    return element.name if isinstance(element, OtherDeclElement) else ""


# ---------------------------------------------------------------------------------------------
# Markdown blocks in comment prose.

_LIST_ITEM: Final = re.compile(r"[ \t]*(?:[-*+]|\d{1,3}[.)])[ \t]+")
_HEADING: Final = re.compile(r"[ \t]*(#{1,6})[ \t]+")
_QUOTE: Final = re.compile(r"[ \t]*>[ \t]?")
_TABLE_ROW: Final = re.compile(r"[ \t]*\|")
_TABLE_RULE: Final = re.compile(r"[ \t]*\|?(?:[ \t]*:?-+:?[ \t]*\|)+[ \t]*(?::?-+:?[ \t]*)?")
_ATOM: Final = "\x02"


@dataclass
class _Text:
    """A comment's text with each formula, citation or code span one atom character, and for each
    character the index of the leaf it came from (-1 for a comment delimiter, shown as nothing)."""
    chars: list[str] = field(default_factory=list)
    owner: list[int] = field(default_factory=list)

    def add(self, text: str, leaf: int) -> None:
        self.chars.extend(text)
        self.owner.extend([leaf] * len(text))


@dataclass(frozen=True)
class _Block:
    kind: str                    # "p", "li", "h1".."h6", "quote", "table"
    lines: tuple[tuple[tuple[int, int], ...], ...]   # per line, its content ranges in _Text

    @property
    def stretches(self) -> list[tuple[int, int]]:
        """What an emphasis may not leave: each cell of a table, any other block as a whole."""
        ranges = [cell for line in self.lines for cell in line]
        return ranges if self.kind == "table" else [(ranges[0][0], ranges[-1][1])]


def _blocks(text: _Text) -> list[_Block]:
    """Markdown's blocks over `text`'s lines; each line's markers are left out of its ranges."""
    joined = "".join(text.chars)
    starts = [0] + [i + 1 for i, c in enumerate(joined) if c == "\n"]
    lines = [(a, (starts[k + 1] - 1) if k + 1 < len(starts) else len(joined)) for k, a in enumerate(starts)]
    blocks: list[_Block] = []
    current: tuple[str, list[tuple[tuple[int, int], ...]]] | None = None

    def close() -> None:
        nonlocal current
        if current is not None:
            blocks.append(_Block(current[0], tuple(current[1])))
            current = None

    def trimmed(a: int, b: int) -> tuple[int, int]:
        while a < b and joined[a].isspace():
            a += 1
        while b > a and joined[b - 1].isspace():
            b -= 1
        return a, b

    for a, b in lines:
        line = joined[a:b]
        if not line.strip():
            close()
            continue
        if (m := _TABLE_ROW.match(line)) is not None:
            if _TABLE_RULE.fullmatch(line):
                if current is None or current[0] != "table":
                    close()
                    current = ("table", [])
                current[1].append(())   # the rule between head and body
                continue
            cells: list[tuple[int, int]] = []
            cell_start = a + m.end()
            for i in range(a + m.end(), b):
                if joined[i] == "|":
                    cells.append(trimmed(cell_start, i))
                    cell_start = i + 1
            if joined[cell_start:b].strip():
                cells.append(trimmed(cell_start, b))
            if current is None or current[0] != "table":
                close()
                current = ("table", [])
            current[1].append(tuple(cells))
            continue
        if (m := _HEADING.match(line)) is not None:
            close()
            blocks.append(_Block(f"h{len(m.group(1))}", ((trimmed(a + m.end(), b),),)))
            continue
        if (m := _LIST_ITEM.match(line)) is not None:
            close()
            current = ("li", [(trimmed(a + m.end(), b),)])
            continue
        if (m := _QUOTE.match(line)) is not None:
            if current is None or current[0] != "quote":
                close()
                current = ("quote", [])
            current[1].append((trimmed(a + m.end(), b),))
            continue
        if current is None or current[0] in ("table", "quote"):
            close()
            current = ("p", [])
        current[1].append((trimmed(a, b),))   # a list item's wrapped line stays in its item
    close()
    return blocks


# An asterisk with a blank beside it, or with a letter on each side, is a sign of its own: `2 * 3`.
_STRONG: Final = re.compile(r"\*\*(.+?)\*\*", re.S)
_EMPHASIS: Final = re.compile(r"(?<![*\w])\*(?!\s)(.+?)(?<!\s)\*(?![*\w])", re.S)


def _emphases(text: str) -> list[tuple[int, int, bool]]:
    """Where Markdown's `*emphasis*` and `**strong emphasis**` stand in `text`, which may run over several
    lines and hold formulas: the start and the stop of each, its asterisks left out, and whether it is strong."""
    return [*((m.start(1), m.end(1), True) for m in _STRONG.finditer(text)),
            *((m.start(1), m.end(1), False)
              for m in _EMPHASIS.finditer(_STRONG.sub("\x00\x00\\1\x00\x00", text)))]


# ---------------------------------------------------------------------------------------------
# The page.


_CODE_SPAN: Final = re.compile(r"(`+)(.*?)\1", re.S)


def _code_span_text(written: str) -> str:
    """A Markdown code span's text without its backtick delimiters, and without the one space
    CommonMark strips inside each when both are there; other code as written."""
    match = _CODE_SPAN.fullmatch(written)
    if match is None:
        return written
    text = match.group(2)
    if len(text) > 2 and text[0] == " " and text[-1] == " " and text.strip():
        return text[1:-1]
    return text


# What a claim opens with, after the label of the part that it proves: `We claim that p`, `(b) We claim p`,
# `(closed under addition) We claim p`.
_CLAIM: Final = re.compile(r"(?:\([^()]+\)\s+)?[Ww]e\s+claim\b")


def _sentences(parts: Sequence[ResultPart]) -> int:
    """How many sentences PARTS hold, at every depth. A calculation is one."""
    return sum((not part.aligned) + _sentences(part.children) for part in parts if isinstance(part, ProofStepPart))


def _all_read(parts: Sequence[ResultPart]) -> bool:
    """Whether the checker read every sentence among PARTS, at every depth."""
    return all(isinstance(part, (CommentPart, WhitespacePart)) or
               isinstance(part, ProofStepPart) and _all_read(part.children) for part in parts)


def _calculation(parts: Sequence[ResultPart], first: int) -> list[tuple[int, ProofStepPart]]:
    """The step `parts[first]` and the aligned steps right after it, with their indices; none for
    another part. A step with a proof of its own stands alone."""
    steps: list[tuple[int, ProofStepPart]] = []
    for k in range(first, len(parts)):
        part = parts[k]
        if isinstance(part, ProofStepPart) and not part.children and (part.aligned or not steps):
            steps.append((k, part))
        elif not steps or not isinstance(part, WhitespacePart):
            break
    return steps


def _in_logic(table: Table) -> Table:
    """The rules of `table` for a formula with signs of logic: a reader could not tell the "and" of a rule that prints
    "f and g split H" from one that a sign prints."""
    def is_plain(rule: Rule) -> bool:
        return WORDS_OF_LOGIC.isdisjoint(words_in(re.sub(r"\\[A-Za-z]+", " ", rule.template.tex)))

    def plain(rules: Mapping[str, Rule]) -> Mapping[str, Rule]:
        return {name: rule for name, rule in rules.items() if is_plain(rule)}

    return replace(table, names=plain(table.names), leaf_rules=plain(table.leaf_rules),
                   patterns=tuple(filter(is_plain, table.patterns)))


def _uses(tree: FormulaNode, raw: bytes, table: Table, *, solidus: bool) -> Iterator[Replacement]:
    """Each use of a rule of `table` in `tree`, and in the terms that another one sets."""
    nodes = {part.span: part for part in compounds(tree)}
    for span, replacement in table_replacements(tree, raw, table, solidus=solidus).items():
        yield replacement
        for child in nodes[span].children if span in nodes else ():
            yield from _uses(child, raw, table, solidus=False)


def _logic_on_the_line(tex: str) -> Counter[str]:
    return Counter(piece for piece in on_the_line(tex) if piece in LOGIC_ON_THE_LINE)


def _clear_in_logic(table: Table, trees: Sequence[FormulaNode], raw: bytes, *, solidus: bool) -> Table:
    """The rules of `table` for `trees`, a formula with signs of logic or its halves, but those that set the logic of
    one of their terms there outside all brackets: "P and Q for every large n" may say P ∧ (Q for every large n) too."""
    own = {rule.key: _logic_on_the_line(rule.template.tex) for rule in reversed(table.patterns)}
    unclear = {use.rule for tree in trees for use in _uses(tree, raw, table, solidus=solidus)
               if use.rule in own and _logic_on_the_line(use.tex) - own[use.rule]}
    if not unclear:
        return table
    clear = tuple(rule for rule in table.patterns if rule.key not in unclear)
    return _clear_in_logic(replace(table, patterns=clear), trees, raw, solidus=solidus)


class _Page:
    """One page under construction; its formula requests and emitter belong to it alone."""

    def __init__(self, document: Document, markup: Markup, options: PageOptions, cite: Cite) -> None:
        self.doc = document
        self.markup = markup
        self.options = options
        self.table_in_logic = _in_logic(options.table)
        self.cite = cite
        self.latex = isinstance(markup, LatexMarkup)
        if self.latex:
            check_print(options.table)
        self.emitter = ElementEmitter.of_document(document, latex=self.latex)
        self.requests: list[Request] = []
        self.sources: list[str] = []
        self.lines: list[int] = []
        self.refused: dict[int, str] = {}

    def text(self, span: ByteSpan) -> str:
        return self.doc.slice(span)

    def line(self, span: ByteSpan) -> int:
        return self.doc.line_of(span.start)

    def formula(self, tex: str, source: str, display: bool, line: int) -> str:
        self.requests.append(Request(tex, display))
        self.sources.append(source)
        self.lines.append(line)
        return f"\x00{len(self.requests) - 1}\x00"

    def typeset(self, inline: FormulaInline, *parts: FormulaNode, quoted: bool = False,
                around: Beside = ALONE) -> list[str]:
        """The placeholders of `parts`: all of `inline`'s formula, or the halves that it is divided into. Its sentence
        says what is `around` it."""
        raw, claim = self.doc.raw, inline.role != "type"
        # A rule sets each of its terms alone, where nothing shows that a `∀` or an arrow in it makes a type.
        types = signs_of_types(inline.tree, raw, claim=claim)
        trees = [with_types(part, types) for part in parts]
        has_logic = any(writes(leaf, raw, *SIGNS_OF_LOGIC) for leaf in formula_leaves(inline.tree))
        table = _clear_in_logic(self.table_in_logic, trees, raw, solidus=quoted) if has_logic else self.options.table
        replacements = {span: replacement for tree in trees
                        for span, replacement in table_replacements(tree, raw, table, solidus=quoted).items()}
        try:
            texs = [formula_tex(part, raw, replacements, solidus=quoted, whole=inline.tree, claim=claim, around=around)
                    for part in parts]
        except ValueError as error:
            raise ValueError(f"{self.doc.source_label}:{self.line(inline.span)}: {error}") from error
        return [self.formula(tex, self.text(part.span), bool(inline.display), self.line(inline.span))
                for part, tex in zip(parts, texs, strict=True)]

    def comment_formula(self, inline: CommentTexInline, written: str) -> str:
        """The placeholder of TeX that an author wrote in a comment. TeX that `comment_tex.py` refuses goes to no
        typesetter; the run names it with its reason, and makes no page."""
        tex = inline.tex
        try:
            validate_comment_math(tex)
        except CommentMathError as error:
            self.refused[len(self.requests)] = str(error)
            tex = ""
        return self.formula(tex, written, False, self.line(inline.span))

    # Inline content.

    def leaf(
        self,
        uid: UnitId,
        inline: Inline,
        around: Beside,
        *,
        quoted: bool = False,
        prose_pieces: Sequence[ProsePiece] | None = None,
        allow_definition_if: bool = False,
    ) -> tuple[str, EmittedFragment | None]:
        """One inline unit closed, and what it contributes to its container; `quoted`: inside a
        comment, whose formulas are running text."""
        written = self.text(inline.span)
        if isinstance(inline, (WhitespaceInline, CommentDelimInline)):
            self.emitter.layout(uid, "whitespace" if isinstance(inline, WhitespaceInline) else "comment delimiter")
            return (" " if isinstance(inline, WhitespaceInline) else ""), None
        if isinstance(inline, ProseInline):
            if prose_pieces is not None:
                open_it, close_it = self.markup.emphasis(strong=False)
                fragment = "".join(
                    open_it + self.markup.escape(piece.text) + close_it if piece.kind == "defined"
                    else self.markup.escape(piece.text)
                    for piece in prose_pieces
                )
                try:
                    check_prose_iff(inline.span, self.doc.raw, prose_pieces, fragment,
                                    allow_definition_if=allow_definition_if,
                                    italic_open=open_it, italic_close=close_it, escape=self.markup.escape)
                except ValueError as error:
                    raise ValueError(f"{self.doc.source_label}:{self.line(inline.span)}: {error}") from error
            else:
                fragment = self.markup.escape(written)
        elif isinstance(inline, FormulaInline):
            [fragment] = self.typeset(inline, inline.tree, quoted=quoted, around=around)
        elif isinstance(inline, CitationInline):
            fragment = self.cite(written, link_targets(inline.targets))
        elif isinstance(inline, CommentTexInline):
            fragment = self.comment_formula(inline, written)
        elif isinstance(inline, CodeInline):
            fragment = self.markup.code(_code_span_text(written))
        elif isinstance(inline, CommandPrefixInline):
            fragment = self.markup.code(written)
        else:
            assert isinstance(inline, CommentInline)
            inner, children = self.inlines(uid, inline.inline, quoted=True)
            if self.emitter.unit(uid).may_layout:
                self.emitter.layout(uid, "an empty comment")
                return "", None
            emitted = self.emitter.wrap(uid, self.markup.comment(inner, False, inline=True), children)
            return emitted.fragment, emitted
        emitted = self.emitter.emit(uid, fragment)
        return emitted.fragment, emitted

    def inlines(
        self,
        path: UnitId,
        inlines: Sequence[Inline],
        *,
        quoted: bool = False,
        rewrite_iff: bool = False,
        headed_definition: bool = False,
        is_definition_body: bool = False,
    ) -> tuple[str, list[EmittedFragment]]:
        rewritten = (
            decide_definition_iff(inlines, self.doc.raw, headed_definition=headed_definition,
                                  is_definition_body=is_definition_body)
            if rewrite_iff else {}
        )
        allow_def_if = headed_definition and is_definition_body
        around = sentence.around(inlines, self.doc.raw)
        pieces: list[str] = []
        children: list[EmittedFragment] = []
        for index, inline in enumerate(inlines):
            piece, emitted = self.leaf(
                (*path, index), inline, around[index], quoted=quoted,
                prose_pieces=rewritten.get(index), allow_definition_if=allow_def_if,
            )
            pieces.append(piece)
            if emitted is not None:
                children.append(emitted)
        return "".join(pieces).strip(), children

    def prose(self, path: UnitId, inlines: Sequence[Inline]) -> tuple[str, list[EmittedFragment]]:
        """Comment prose with its Markdown blocks; every leaf closed once."""
        text = _Text()
        leaves: list[tuple[UnitId, Inline]] = []
        atoms: dict[int, tuple[str, EmittedFragment | None]] = {}

        def collect(prefix: UnitId, items: Sequence[Inline]) -> None:
            around = sentence.around(items, self.doc.raw)
            for index, inline in enumerate(items):
                uid = (*prefix, index)
                if isinstance(inline, (ProseInline, WhitespaceInline)):
                    leaves.append((uid, inline))
                    text.add(self.text(inline.span), len(leaves) - 1)
                elif isinstance(inline, CommentDelimInline):
                    self.emitter.layout(uid, "comment delimiter")
                    text.add(" " * len(self.text(inline.span)), -1)
                else:
                    leaves.append((uid, inline))
                    atoms[len(leaves) - 1] = self.leaf(uid, inline, around[index], quoted=True)
                    text.add(_ATOM, len(leaves) - 1)

        collect(path, inlines)
        blocks = _blocks(text)
        written = "".join(text.chars)
        marks: dict[int, str] = {}   # what stands on the page for each asterisk of an emphasis
        for a, b in (stretch for block in blocks for stretch in block.stretches):
            for start, stop, strong in _emphases(written[a:b]):
                opening, closing = self.markup.emphasis(strong=strong)
                marks |= {a + start - 1: "", a + stop + 1: ""} if strong else {}
                marks |= {a + start - (2 if strong else 1): opening, a + stop: closing}
        pieces: dict[int, list[str]] = {}

        def render(a: int, b: int) -> str:
            out: list[str] = []
            run: list[str] = []
            run_owner = -2

            def flush() -> None:
                if run:
                    piece = "".join(run)
                    out.append(self.markup.escape(piece))
                    if run_owner >= 0 and isinstance(leaves[run_owner][1], ProseInline):
                        pieces.setdefault(run_owner, []).append(piece)
                    run.clear()

            for i in range(a, b):
                owner = text.owner[i]
                if i in marks:
                    flush()
                    out.append(marks[i])
                    continue
                if text.chars[i] == _ATOM and owner in atoms:
                    flush()
                    out.append(f"\x01{owner}\x01")
                    run_owner = -2
                    continue
                if owner != run_owner:
                    flush()
                    run_owner = owner
                run.append(text.chars[i])
            flush()
            pieces.setdefault(run_owner, []).append(" ")   # the leaf may go on in the next line
            return " ".join("".join(out).split())

        written_blocks: list[str] = []
        for block in blocks:
            if block.kind == "table":
                rows = [[render(a, b) for a, b in cells] for cells in block.lines if cells]
                rule = next((k for k, cells in enumerate(block.lines) if not cells), None)
                written_blocks.append(self.markup.table(rows[:rule] if rule else [], rows[rule or 0:] if rule else rows))
                continue
            content = " ".join(render(a, b) for line in block.lines for a, b in line).strip()
            if not content:
                continue
            if block.kind == "li":
                if written_blocks and written_blocks[-1].startswith("\x03"):
                    written_blocks[-1] += "\x04" + content
                else:
                    written_blocks.append("\x03" + content)
            elif block.kind.startswith("h"):
                written_blocks.append(self.markup.heading(min(6, int(block.kind[1]) + 2), content))
            elif block.kind == "quote":
                written_blocks.append(self.markup.quotation(self.markup.paragraph(content)))
            else:
                written_blocks.append(self.markup.paragraph(content))
        listed = [self.markup.bullets(block[1:].split("\x04")) if block.startswith("\x03") else block
                  for block in written_blocks]
        body = re.sub("\x01([0-9]+)\x01", lambda m: atoms[int(m.group(1))][0], self.markup.prose(listed))
        children: list[EmittedFragment] = []
        for index, (uid, inline) in enumerate(leaves):
            if index in atoms:
                emitted = atoms[index][1]
                if emitted is not None:
                    children.append(emitted)
            elif isinstance(inline, WhitespaceInline):
                self.emitter.layout(uid, "whitespace")
            else:
                shown = " ".join("".join(pieces.get(index, [])).split())
                if shown:
                    children.append(self.emitter.emit(uid, self.markup.escape(shown)))
                else:
                    self.emitter.marks(uid, self.text(inline.span))
        return body, children

    # Elements.

    def disclosures(self, index: int, notes: Sequence[OptOutNote]) -> tuple[str, list[EmittedFragment]]:
        out: list[str] = []
        children: list[EmittedFragment] = []
        for n, note in enumerate(notes):
            emitted = self.emitter.emit((index, -1 - n), self.markup.opt_out(self.text(note.span), note.line, note.tag))
            out.append(emitted.fragment)
            children.append(emitted)
        return "\n".join(out), children

    def element(self, index: int, element: Element) -> str:
        uid: UnitId = (index,)
        if not _selected(element, self.options.only):
            self.emitter.omit(uid, "not selected")
            return ""
        if isinstance(element, (WhitespaceElement, HeaderItemElement)):
            self.emitter.layout(uid, "whitespace" if isinstance(element, WhitespaceElement) else "file header")
            return ""
        notes_html, notes = self.disclosures(index, disclosures_of(element))
        if isinstance(element, CommentElement):
            if self.emitter.unit(uid).may_layout:
                self.emitter.layout(uid, "license header" if element.is_license_header else "empty comment")
                for k, inline in enumerate(element.inline):
                    self.close_quietly((index, 0, k), inline)
                return ""
            body, children = self.prose((index, 0), element.inline)
            return self.emitter.wrap(uid, self.markup.comment(body, False), children).fragment
        if isinstance(element, ModuleDocElement):
            body, children = self.prose((index, 0), element.inline)
            return self.emitter.wrap(uid, self.markup.prose_section(body), children).fragment
        if isinstance(element, SetupElement):
            if self.latex:  # print omits setup, and shows what it discloses
                if not notes:
                    self.emitter.layout(uid, "setup, omitted from print")
                    return ""
                return self.emitter.wrap(uid, notes_html, notes).fragment
            shown = self.markup.setup(element.text.strip("\n"), element.line) + notes_html
            return self.emitter.wrap(uid, shown, notes).fragment
        if isinstance(element, OptOutElement):
            note = element.note
            return self.emitter.emit(uid, self.markup.opt_out(element.text.strip(), note.line, note.tag)).fragment
        if isinstance(element, CommandCodeElement):
            shown = self.markup.command(element.text.strip("\n"), element.line) + notes_html
            return self.emitter.wrap(uid, shown, notes).fragment
        if isinstance(element, (StandingElement, ConventionElement)):
            body, children = self.inlines((index, 0), element.inline, rewrite_iff=True)
            shown = self.markup.standing(self.markup.paragraph(body), element.line) + notes_html
            return self.emitter.wrap(uid, shown, [*children, *notes]).fragment
        if isinstance(element, DischargeElement):
            body, children = self.inlines((index, 0), element.inline, rewrite_iff=True)
            prover = self.cite(element.proved_by_full_name,
                               (links.ResolvedTarget("decl", element.proved_by_full_name, element.proved_by_module),))
            label = self.markup.escape(f"{element.premise.source}: {element.premise.item} → ")
            shown = self.markup.standing(self.markup.paragraph(f"{body} ({label}{prover})"), element.line)
            return self.emitter.wrap(uid, shown + notes_html, [*children, *notes]).fragment
        if isinstance(element, ResultElement):
            return self.result(index, element, notes_html, notes)
        assert isinstance(element, OtherDeclElement)
        return self.other(index, element, notes_html, notes)

    def close_quietly(self, uid: UnitId, inline: Inline) -> None:
        self.emitter.layout(uid, "inside a license header or an empty comment")
        if isinstance(inline, CommentInline):
            for k, child in enumerate(inline.inline):
                self.close_quietly((*uid, k), child)

    def comment_part(self, uid: UnitId, part: DocCommentPart | CommentPart) -> EmittedFragment | None:
        if self.emitter.unit(uid).may_layout:
            self.emitter.layout(uid, "an empty comment")
            for k, inline in enumerate(part.inline):
                self.close_quietly((*uid, k), inline)
            return None
        body, children = self.prose(uid, part.inline)
        return self.emitter.wrap(uid, self.markup.comment(body, False), children)

    def justification(self, uid: UnitId, part: StatementClausePart | ProofStepPart,
                      children: list[EmittedFragment]) -> str | None:
        if part.justification is None:
            return None
        just_uid = (*uid, len(part.inline))
        written = self.text(part.justification.span)
        if self.latex and not self.options.show_justifications:
            self.emitter.omit(just_uid, "justifications hidden")
            return None
        children.append(self.emitter.emit(just_uid, self.markup.escape(written)))
        return written

    def row(self, uid: UnitId, part: StatementClausePart | ProofStepPart, indent: int, *,
            headed_definition: bool = False) -> EmittedFragment:
        is_def_body = isinstance(part, StatementClausePart) and part.clause_kind == "definitionBody"
        body, children = self.inlines(uid, part.inline, rewrite_iff=True,
                                      headed_definition=headed_definition, is_definition_body=is_def_body)
        justification = self.justification(uid, part, children)
        row = ProofRow(self.line(part.span), max(0, indent), "", body, None, justification)
        proof = part.children if isinstance(part, ProofStepPart) else ()
        steps = self.proof_parts((*uid, len(part.inline) + 1), proof)
        under = "\n".join(step.fragment for step in steps)
        said = "".join(self.text(inline.span) for inline in part.inline if isinstance(inline, ProseInline))
        # A claim with nothing under it has nothing to open, and in a draft a reader must see at once what was not read.
        if (sentences := _sentences(proof)) and _all_read(proof) and _CLAIM.match(said):
            written = self.markup.claim(row, under, sentences)
        else:
            written = self.markup.proof_row(row) + ("\n" + under if steps else "")
        return self.emitter.wrap(uid, written, [*children, *steps])

    def proof_parts(self, path: UnitId, parts: Sequence[ResultPart], first: int = 0) -> list[EmittedFragment]:
        """A proof's parts from `first` on, each closed; those that show something, in order. The
        steps of a calculation that stand in one group are one fragment."""
        closed: list[EmittedFragment | None] = []
        calculated: set[int] = set()
        for k in range(first, len(parts)):
            if k in calculated:
                continue
            steps = _calculation(parts, k)
            if len(steps) > 1:
                closed += self.calculation([((*path, i), step) for i, step in steps])
                calculated.update(i for i, _ in steps)
            else:
                closed.append(self.part((*path, k), parts[k], in_proof=True))
        return [emitted for emitted in closed if emitted is not None]

    def calculation(self, steps: Sequence[tuple[UnitId, ProofStepPart]]) -> list[EmittedFragment]:
        """The steps of a calculation, each closed by a row of its own, in one group with their relations
        under one another: the first step is divided before the relation that the others continue. If that
        relation begins its own source line, as under a long left side, or the page cannot divide there,
        there is no group and the rows are the source's lines at their own columns."""
        (_, first), *aligned = steps
        column = min(step.indent for _, step in aligned)
        relation = self.dividing_relation(first, column)
        in_line = relation is not None and bool(self.doc.line_before(relation).strip())
        left_side = ""
        rows: list[EmittedFragment] = []
        for uid, step in steps:
            line, indent, left, above = self.line(step.span), step.indent, "", ""
            if step is first and relation is not None:
                left, body, children = self.divided(uid, step.inline, relation)
                left_side = left
                if left and not in_line:
                    above = self.markup.proof_row(ProofRow(line, indent, "", left, None, None)) \
                        + self.markup.keep_with_next() + "\n"
                    line, indent, left = self.doc.line_of(relation), column, ""
            else:
                body, children = self.inlines(uid, step.inline, rewrite_iff=True)
            justification = self.justification(uid, step, children)
            margin = first.indent if in_line else indent
            row = ProofRow(line, indent, left, body, None, justification,
                           step.justification.indent - margin if step.justification else 0,
                           0 if step is first else indent - column)
            written = self.markup.calculation_row(row) if in_line else self.markup.proof_row(row)
            rows.append(self.emitter.wrap(uid, above + written, children))
        if not in_line:
            return rows
        group = self.markup.calculation([row.fragment for row in rows], left_side, first.indent)
        return [self.emitter.joined(group, rows)]

    def dividing_relation(self, first: ProofStepPart, column: int) -> int | None:
        """Where the relation that `first`'s links continue begins, if a formula may be divided before it
        and the links stand under it, at `column`."""
        relation = first.relation
        divisible = [sign.span for inline in first.inline if isinstance(inline, FormulaInline)
                     for sign in divisions(inline.tree)]
        if relation is None or relation not in divisible or len(self.doc.line_before(relation.start)) != column:
            return None
        return relation.start

    def divided(self, path: UnitId, inlines: Sequence[Inline], at: int) -> tuple[str, str, list[EmittedFragment]]:
        """`inlines`, closed, as what stands before byte `at`, where a relation begins, and the rest."""
        before: list[str] = []
        after: list[str] = []
        children: list[EmittedFragment] = []
        around = sentence.around(inlines, self.doc.raw)
        for index, inline in enumerate(inlines):
            uid = (*path, index)
            if isinstance(inline, FormulaInline) and inline.span.start < at < inline.span.stop:
                left, right = self.emitter.emit_pieces(
                    uid, self.typeset(inline, *divide(inline.tree, at), around=around[index]))
                before.append(left.fragment)
                after.append(right.fragment)
                children += [left, right]
                continue
            piece, emitted = self.leaf(uid, inline, around[index])
            (before if inline.span.start < at else after).append(piece)
            if emitted is not None:
                children.append(emitted)
        return "".join(before).strip(), "".join(after).strip(), children

    def part(self, uid: UnitId, part: ResultPart, *, in_proof: bool,
             headed_definition: bool = False) -> EmittedFragment | None:
        """One statement or proof part closed; None for layout."""
        if isinstance(part, (WhitespacePart, AttributesPart, CommandPrefixPart)):
            self.emitter.layout(uid, type(part).__name__)
            return None
        if isinstance(part, (DocCommentPart, CommentPart)):
            return self.comment_part(uid, part)
        if isinstance(part, StatementClausePart):
            return self.row(uid, part, part.indent if in_proof else part.indent - 2,
                            headed_definition=headed_definition and not in_proof)
        if isinstance(part, RefusedSentencePart):
            tag = f"not read as a sentence ({part.reason})"
            return self.emitter.emit(uid, self.markup.opt_out(self.text(part.span), self.line(part.span), tag))
        if in_proof and isinstance(part, ProofStepPart):
            return self.row(uid, part, part.indent)
        if in_proof and isinstance(part, ProofHeaderPart):
            body, inner = self.inlines(uid, part.inline)
            return self.emitter.wrap(uid, self.markup.proof_heading(body), inner)
        if isinstance(part, RawProofPart) or in_proof and isinstance(part, ProofSuffixPart):
            return self.emitter.emit(uid, self.markup.command(self.text(part.span).strip(), self.line(part.span)))
        raise ValueError(f"{self.doc.source_label}:{self.line(part.span)}: {type(part).__name__} "
                         f"{'in a proof' if in_proof else 'before a proof'}")

    def result(self, index: int, element: ResultElement, notes_html: str, notes: list[EmittedFragment]) -> str:
        meta = element.metadata
        parts = element.parts
        proof_start = _proof_start(parts)
        headed_definition = meta.decl_kind == "definition" and any(
            isinstance(part, HeadingPart) and part.lead == "Definition" for part in parts[:proof_start]
        )
        heading = ""
        lead = ""
        docs: list[EmittedFragment] = []
        statement: list[EmittedFragment] = []
        headings: list[EmittedFragment] = []
        # The citation after a heading is the rest of the heading as written.
        tail = [self.emitter.wrap((index, 0, k), *self.inlines((index, 0, k), part.inline))
                for k, part in enumerate(parts) if isinstance(part, HeadingCitationPart)]
        for k, part in enumerate(parts[:proof_start]):
            uid = (index, 0, k)
            if isinstance(part, HeadingCitationPart):
                continue
            if isinstance(part, HeadingPart):
                body, inner = self.inlines(uid, part.inline)
                lead = part.lead
                written = " ".join([body, *(f.fragment for f in tail)])
                # The page shows the number and title; the heading as written, with the Lean name and
                # any citation, sits behind the justifications' toggle. Print shows it as written.
                emitted = self.emitter.wrap(uid, written if self.latex else
                                            f'<span class="heading-source">{written}</span>', [*inner, *tail])
                heading = emitted.fragment
                headings.append(emitted)
                continue
            emitted_part = self.part(uid, part, in_proof=False, headed_definition=headed_definition)
            if emitted_part is not None:
                (docs if isinstance(part, DocCommentPart) else statement).append(emitted_part)
        proof = self.proof_parts((index, 0), parts, proof_start)
        proof_html = "\n".join(f.fragment for f in proof) if proof_start < len(parts) else None
        stated = [f.fragment for f in statement]
        if meta.cited_premise is not None:
            stated.append(self.markup.quoted(quoted_from(meta.cited_premise.source, meta.cited_premise.item)))
        statement_html = self.markup.statement("", "\n".join(stated))
        doc_html = "\n".join(f.fragment for f in docs) or None
        if self.latex:
            shown = self.markup.result(meta.anchor, heading, "", "", statement_html, doc_html, proof_html,
                                       meta.line, element.text, _language(parts), proof_headed=True)
        else:
            number = " ".join(p for p in (lead, meta.ref or "") if p)
            title = f"({meta.title})" if meta.title else ""
            # A heading with neither number nor title keeps its name, or it would say only "Theorem".
            name = "" if meta.ref or meta.title else meta.short_name
            shown = self.markup.result(meta.anchor, self.markup.escape(number), name, self.markup.escape(title),
                                       statement_html, doc_html, proof_html, meta.line, element.text,
                                       _language(parts), proof_headed=True, heading_source=heading)
        return self.emitter.wrap((index,), notes_html + shown,
                                 [*notes, *headings, *docs, *statement, *proof]).fragment

    def other(self, index: int, element: OtherDeclElement, notes_html: str, notes: list[EmittedFragment]) -> str:
        doc_html: list[str] = []
        children: list[EmittedFragment] = []
        body_children: list[EmittedFragment] = []
        for k, part in enumerate(element.parts):
            uid = (index, 0, k)
            if isinstance(part, (WhitespacePart, AttributesPart, CommandPrefixPart)):
                self.emitter.layout(uid, type(part).__name__)
            elif isinstance(part, (DocCommentPart, CommentPart)):
                maybe = self.comment_part(uid, part)
                if maybe is not None:
                    doc_html.append(maybe.fragment)
                    children.append(maybe)
            else:
                assert isinstance(part, BodyPart)
                written = self.text(part.span)
                body_children.append(self.emitter.emit(uid, self.markup.command(written, self.line(part.span))
                                                       if self.latex else self.markup.escape(written)))
        # The page folds the declaration's whole source under its name; print sets its body as code.
        source = "\n".join(f.fragment for f in body_children) if self.latex else element.text.strip("\n")
        shown = self.markup.other(element.keyword, element.name, "\n".join(doc_html) or None, source)
        if element.anchor:
            shown = shown.replace('<section class="other">',
                                  f'<section class="other" id="{element.anchor}">', 1)
        return self.emitter.wrap((index,), notes_html + shown, [*notes, *children, *body_children]).fragment


def build_page(document: Document, markup: Markup, options: PageOptions, cite: Cite | None = None) -> PageBody:
    """The page's body for `document`: every element in order, each formula a placeholder."""
    page = _Page(document, markup, options, cite or (lambda written, _targets: markup.escape(written)))
    sections = [page.element(index, element) for index, element in enumerate(document.elements)]
    body = "\n".join(section for section in sections if section)
    return PageBody(body, tuple(page.requests), tuple(page.sources), tuple(page.lines), page.refused, page.emitter)


def page_head(document: Document, markup: Markup, only: frozenset[str], claim: CheckClaim | None) -> str:
    """What the page says of its own check, on the strength of CLAIM; nothing without one."""
    return "" if claim is None else markup.page_head(head_of(
        claim, contents_of(document, only), source_label=document.source_label, source_sha256=document.source_sha256))


def cannot_be_set(document: Document, line: int, source: str, reason: str) -> str:
    """What an error says of the formula SOURCE of DOCUMENT."""
    place = document.source_label if document.module == "_stdin" else document.module
    return f"{place}, line {line}: {source}: {reason}"


def render_standalone(document: Document, markup: Markup, options: PageOptions, title: str,
                      claim: CheckClaim | None = None) -> str:
    """A whole page for one document: every unit accounted for in the page as written, then its formulas typeset."""
    built = build_page(document, markup, options)
    if built.refused:
        raise ValueError("\n".join(cannot_be_set(document, built.lines[slot], built.sources[slot], reason)
                                   for slot, reason in built.refused.items()))
    head = page_head(document, markup, options.only, claim)
    page = markup.document(title, f"{head}\n{built.body}" if head else built.body, True)
    built.emitter.finalize(page)
    return markup.resolve(page, Typeset(built.requests, built.sources, [], built.lines))
