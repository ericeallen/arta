"""The two formats a rendered ArtaReader file is written in: an HTML page and a LaTeX document.

`page.py` decides what a page says, a result's title, its written declaration, its
proof's sentences, the words and formulas of each; a `Markup` says how that is written. Both
formats set a formula from the same LaTeX, the table's (`notation.py`): the HTML page through
Temml as MathML, which needs no script or font, and the LaTeX document by TeX itself, for print


Both formats retain the source's prose, proof lines, and indentation. HTML folds each
justification under the line it justifies, the proof of each claim under the claim, and each
declaration's source under a disclosure; print shows the proof of every claim, omits justifications
by default and can include them beneath their lines. Neither format rewrites the source's prose.
"""

from __future__ import annotations

import html
import re
import unicodedata
from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import Final, Literal

from render.fallbacks import FallbackLedger, FallbackToken, verify_fallback_token
from render.mathml import Converted, Request, temml_css, to_mathml
from render.leaf_tex import BREAK_NAME, name_breaks
from render.provenance import Head, Line
from render.source_math import BREAK, BREAK_BETWEEN, BREAK_INSIDE
from render.token_check import tex_tokens

# Source columns a statement or a proof sits under its heading, the source's own step: the page is
# laid out as the source is.
BLOCK_STEP: Final = 2
PLACEHOLDER: Final = re.compile("\x00([0-9]+)\x00")
Language = Literal["Arta", "Lean"]  # what the source of a result is written in
# A name literal as `leaf_tex.quoted_name_tex` writes it, `\artaname{`this}`, its text
# escaped for TeX.
_QUOTED_NAME: Final = re.compile(
    r"\\artaname\{((?:\\textasciicircum\{\}|\\textasciitilde\{\}|\\backslash|\\.|[^{}\\])*)\}")
_UNESCAPED: Final = {r"\textasciicircum{}": "^", r"\textasciitilde{}": "~", r"\backslash": "\\"}


def joined_names(tex: str) -> str:
    """Join name pieces that remain in one MathML chunk after choosing HTML break points."""
    return tex.replace(".}" + BREAK_NAME + r"\mathrm{", ".")


def verbatim_names(tex: str) -> str:
    """Each `\\artaname{…}` as Temml's verbatim text, so that a backquote stays a backquote
    in MathML; Temml's text mode would set it as an opening quotation mark."""
    def verbatim(match: re.Match[str]) -> str:
        written = re.sub(r"\\textasciicircum\{\}|\\textasciitilde\{\}|\\backslash|\\(.)",
                         lambda m: _UNESCAPED.get(m[0], m[1] or ""), match[1])
        delimiter = next(c for c in "|!+=;:/" if c not in written)
        return r"\verb" + delimiter + written + delimiter
    return _QUOTED_NAME.sub(verbatim, tex)


@dataclass(frozen=True)
class Typeset:
    """The formulas a page asked for, in order: each one's LaTeX, whether it is displayed, and
    the source it was read from; and `unread`, the page's list of formulas not typeset, which a
    formula the typesetter refuses joins, so that its source is never shown silently.
    `lines` and `ledger` carry the structured `(line, source, stage, reason)` FallbackLedger."""
    requests: tuple[Request, ...]
    sources: tuple[str, ...]
    unread: list[str] = field(default_factory=list)
    lines: tuple[int, ...] = ()
    ledger: FallbackLedger | None = None


@dataclass(frozen=True)
class ProofRow:
    """A written line, optionally split at its source-aligned relation. A calculation stands at its
    first row's `indent`."""
    line: int
    indent: int
    left: str
    body: str
    note: str | None
    justification: str | None
    justification_indent: int = 2
    # In a calculation, how far right of the relations a row that continues the one before sits.
    cell_indent: int = 0


class Markup(ABC):
    """How a rendered file is written. Text given to a method is already written in the format,
    except where a parameter's name says `plain`."""

    @abstractmethod
    def escape(self, plain: str) -> str: ...

    @abstractmethod
    def code(self, plain: str) -> str:
        """Lean source, shown as it is written."""

    def fallback(self, plain: str, token: FallbackToken) -> str:
        """Unsupported notation, kept complete rather than partially typeset.
        Requires a `FallbackToken` minted by `FallbackLedger.record()`."""
        verify_fallback_token(token)
        return self.code(plain)

    @abstractmethod
    def emphasis(self, *, strong: bool) -> tuple[str, str]:
        """What opens and what closes an emphasis in prose, or a strong one."""

    @abstractmethod
    def heading(self, level: int, text: str) -> str: ...

    @abstractmethod
    def bullets(self, items: list[str]) -> str: ...

    @abstractmethod
    def labelled_items(self, items: list[str], *, keep_together: bool = False) -> str:
        """A list each of whose items opens with its own label, `(a)`, so it has no bullet.
        KEEP_TOGETHER asks that a page not divide it."""

    @abstractmethod
    def paragraph(self, text: str) -> str: ...

    @abstractmethod
    def prose(self, blocks: list[str]) -> str: ...

    @abstractmethod
    def prose_section(self, text: str) -> str:
        """Prose that stands between results, a module's documentation."""

    @abstractmethod
    def standing(self, body: str, line: int) -> str: ...

    @abstractmethod
    def setup(self, plain_source: str, line: int) -> str:
        """Setup from `line` on, collapsed in the interactive preview and omitted from print."""

    @abstractmethod
    def command(self, plain_source: str, line: int) -> str:
        """An unfamiliar top-level command, shown as code where it stands."""

    @abstractmethod
    def opt_out(self, plain_source: str, line: int, tag: str) -> str:
        """An option or waiver that changes one of the reader's checks, shown where it is as
        unchecked text, in the interactive preview and in print alike."""

    @abstractmethod
    def statement(self, lead: str, body: str) -> str:
        """A declaration's written binders and its typeset conclusion."""

    @abstractmethod
    def quoted(self, plain: str) -> str:
        """Beneath a statement that has no proof here, whose it is."""

    @abstractmethod
    def page_head(self, head: Head) -> str:
        """What the page says of its own check, before all else on it."""

    @abstractmethod
    def quotation(self, text: str) -> str:
        """A Markdown block quotation, retained at its position in the source prose."""

    @abstractmethod
    def result(self, anchor: str, lead: str, name: str, title: str, statement: str, doc: str | None,
               proof: str | None, line: int, plain_source: str, language: Language, *, proof_headed: bool = False,
               heading_source: str = "") -> str:
        """A result headed by `lead`, its kind and number (`Theorem 6.26`), then its Lean name in
        monospace, then `title` (`(Bessel’s inequality)`), each absent when empty. On the page,
        `heading_source`, the heading as written, sits behind the justifications' toggle, and the whole
        source, written in `language`, folds under it."""

    @abstractmethod
    def comment(self, text: str, quoted: bool, *, inline: bool = False) -> str:
        """Unchecked text, explicitly labelled as a comment or a source quotation."""

    @abstractmethod
    def block(self, items: list[str]) -> str: ...

    @abstractmethod
    def indented(self, body: str, columns: int) -> str: ...

    @abstractmethod
    def proof_heading(self, body: str) -> str: ...

    def keep_with_next(self) -> str:
        """Written between two pieces a page must not divide. Only print has pages."""
        return ""

    @abstractmethod
    def proof_row(self, row: ProofRow) -> str:
        """A written line at its own column, its justification under it."""

    def claim(self, row: ProofRow, proof: str, sentences: int) -> str:
        """A claim's ROW and the PROOF of it that stands under it, SENTENCES long. A page can close it."""
        return self.proof_row(row) + "\n" + proof

    @abstractmethod
    def calculation_row(self, row: ProofRow) -> str:
        """A step of a calculation, divided at its relation, its justification under it. The
        justification's column counts from the calculation's."""

    @abstractmethod
    def calculation(self, rows: list[str], left: str, indent: int) -> str:
        """The ROWS that `calculation_row` wrote, their relations under one another. LEFT is the first
        step's left side, the only one with something in it; INDENT is the calculation's column."""

    @abstractmethod
    def sentence(self, line: int, body: str, plain_note: str | None,
                 plain_justification: str | None, block: str | None) -> str: ...

    @abstractmethod
    def other(self, plain_keyword: str, plain_name: str, doc: str | None,
              plain_source: str) -> str:
        """A declaration that is not a result: a definition, an instance."""

    @abstractmethod
    def table(self, head: list[list[str]], body: list[list[str]]) -> str:
        """A Markdown table from comment prose: its head rows, then its body rows."""

    @abstractmethod
    def alternatives(self, wide: str, narrow: str) -> str:
        """A display written two ways, on one line and broken into lines for a narrow column."""

    @abstractmethod
    def document(self, plain_title: str, body: str, standalone: bool) -> str: ...

    @abstractmethod
    def resolve(self, text: str, typeset: Typeset) -> str:
        """`text` with each formula's placeholder replaced by the formula, typeset."""


# ---------------------------------------------------------------------------------------------
# HTML.


_HTML_TEX_TOKEN: Final = re.compile(r"\\(?:[A-Za-z]+|.)|[{}()\[\]]")
_HTML_BREAKS: Final = frozenset({BREAK, BREAK_BETWEEN, BREAK_INSIDE, BREAK_NAME})
_HTML_OPENING: Final = frozenset({"(", "[", r"\langle", r"\lAngle", r"\{"})
_HTML_CLOSING: Final = frozenset({")", "]", r"\rangle", r"\rAngle", r"\}"})
# A browser breaks at the last opportunity that fits, with no penalty to prefer one over another,
# so a page offers an application's argument boundary only where the text between operators is
# longer than this many symbols, and no column may hold it. Print's penalties do the same by weight.
_HTML_ARGUMENT_BREAK_LENGTH: Final = 40
# A qualified name stays whole unless it is longer than this, about what a phone's column holds.
_HTML_NAME_BREAK_LENGTH: Final = 32
_NAME_DEPTH: Final = 1 << 20  # deeper than any bracket


def _symbols(pieces: list[tuple[str, int]]) -> int:
    return len(tex_tokens(" ".join(text for text, _ in pieces)))


def _fitted_arguments(run: list[tuple[str, int]]) -> list[str]:
    """A run between operators as chunks that fit, each piece with its argument boundary's bracket
    depth: it breaks at its outermost boundaries, and at deeper ones only if a part still does
    not fit, so that `(self := e n) (d j)` keeps its groups."""
    outermost = min((depth for _, depth in run[1:]), default=0)
    limit = _HTML_NAME_BREAK_LENGTH if outermost == _NAME_DEPTH else _HTML_ARGUMENT_BREAK_LENGTH
    if len(run) == 1 or _symbols(run) <= limit:
        return [" ".join(text for text, _ in run)]
    parts: list[list[tuple[str, int]]] = []
    for index, piece in enumerate(run):
        if index and piece[1] == outermost:
            parts.append([piece])
        elif parts:
            parts[-1].append(piece)
        else:
            parts.append([piece])
    chunks: list[str] = []
    for part in parts:
        for chunk in _fitted_arguments(part):
            if chunks and len(tex_tokens(chunks[-1] + " " + chunk)) <= limit:
                chunks[-1] += " " + chunk
            else:
                chunks.append(chunk)
    return chunks


def _html_math_chunks(tex: str) -> tuple[str, ...]:
    """Split only at declared breaks outside TeX groups and paired sizing commands.

    Ordinary source parentheses can cross a line; a scripted base, exponent, or
    command argument cannot. Traditional notation has no source break marks. A function
    stays with its argument unless the run between operators cannot fit otherwise.
    """
    groups = 0
    sized = 0
    brackets = 0
    start = 0
    runs: list[list[tuple[str, int]]] = [[]]
    argument: int | None = None  # the bracket depth of the argument boundary before this piece
    previous = ""

    def close_piece(text: str) -> None:
        if argument is None and runs[-1]:
            runs.append([])
        runs[-1].append((text, argument if argument is not None else 0))

    for token in _HTML_TEX_TOKEN.finditer(tex):
        command = token[0]
        if command == "{":
            groups += 1
        elif command == "}":
            groups -= 1
        elif command == r"\left":
            sized += 1
        elif command == r"\right":
            sized -= 1
        elif command in _HTML_OPENING:
            brackets += 1
        elif command in _HTML_CLOSING:
            brackets -= 1
        elif command in _HTML_BREAKS and groups == 0 and sized == 0:
            chunk = tex[start:token.start()].strip()
            if chunk:
                close_piece(chunk)
                # An application's mark follows its thin space, an operator's its operator. A name
                # breaks only if nothing else can.
                at_argument = command == BREAK_BETWEEN or (command == BREAK_INSIDE and previous == r"\,")
                argument = _NAME_DEPTH if command == BREAK_NAME else brackets if at_argument else None
                start = token.end()
        previous = command
    tail = tex[start:].strip()
    if not runs[0] or not tail:
        return (tex,)
    close_piece(tail)
    chunks = [chunk for run in runs for chunk in _fitted_arguments(run)]
    # An empty final atom preserves the space after a binary operator or relation that would
    # otherwise become the end of a formula. An empty group would be a space to MathML, which
    # gives a sum followed only by spaces no space of its own.
    return (*(chunk + r" \mathinner{}" for chunk in chunks[:-1]), chunks[-1])




class HtmlMarkup(Markup):
    """A page with no script that loads nothing: it opens and closes by checkboxes, disclosures and CSS,
    and its formulas are MathML, so it reads in a sandboxed frame, a VS Code webview, or a phone."""

    def table(self, head: list[list[str]], body: list[list[str]]) -> str:
        def row(cells: list[str], tag: str) -> str:
            return "<tr>" + "\n".join(f"<{tag}>{cell}</{tag}>" for cell in cells) + "</tr>"
        thead = "<thead>" + "\n".join(row(r, "th") for r in head) + "</thead>\n" if head else ""
        return (f'<table class="prose-table">{thead}<tbody>' + "\n".join(row(r, "td") for r in body)
                + "</tbody></table>")

    def escape(self, plain: str) -> str:
        return html.escape(plain)

    def code(self, plain: str) -> str:
        return f'<code class="lean">{html.escape(plain)}</code>'

    def _fallback_html(self, plain: str, token: FallbackToken) -> str:
        verify_fallback_token(token)
        return ('<span class="lean-fallback" title="Notation shown as written; '
                'not yet supported by the typesetter">' + html.escape(plain) + '</span>')

    def fallback(self, plain: str, token: FallbackToken) -> str:
        return self._fallback_html(plain, token)

    def emphasis(self, *, strong: bool) -> tuple[str, str]:
        return ("<strong>", "</strong>") if strong else ("<em>", "</em>")

    def heading(self, level: int, text: str) -> str:
        return f"<h{level}>{text}</h{level}>"

    def bullets(self, items: list[str]) -> str:
        return "<ul>" + "".join(f"<li>{item}</li>" for item in items) + "</ul>"

    def labelled_items(self, items: list[str], *, keep_together: bool = False) -> str:
        return self.bullets(items)  # the page's style takes a statement's list's bullets away

    def paragraph(self, text: str) -> str:
        return f"<p>{text}</p>"

    def prose(self, blocks: list[str]) -> str:
        return "\n".join(blocks)

    def prose_section(self, text: str) -> str:
        return f'<section class="prose">{text}</section>'

    def standing(self, body: str, line: int) -> str:
        return f'<section class="standing" id="L{line}">{body}</section>'

    def setup(self, plain_source: str, line: int) -> str:
        last = line + plain_source.count("\n")
        lines = f"line {line}" if last == line else f"lines {line}–{last}"
        return (f'<details class="src setup"><summary>Setup ({lines})</summary>'
                f'<pre>{html.escape(plain_source)}</pre></details>')

    def command(self, plain_source: str, line: int) -> str:
        return f'<div class="command" id="L{line}"><pre>{self.code(plain_source)}</pre></div>'

    def opt_out(self, plain_source: str, line: int, tag: str) -> str:
        return (f'<div class="unchecked" id="L{line}"><span class="unchecked-tag">'
                f'{html.escape(tag)}, line {line}</span> {self.code(plain_source)}</div>')

    def statement(self, lead: str, body: str) -> str:
        return f'<div class="stmt">{lead} {body}</div>'

    def quoted(self, plain: str) -> str:
        return f'<p class="quoted">{html.escape(plain)}</p>'

    def page_head(self, head: Head) -> str:
        meaning = "".join(f"<p><b>{html.escape(heading)}</b> {self.line(text)}</p>\n"
                          for heading, text in head.explained)
        read = " read" if head.read else ""
        return (f'<aside class="check {head.tone}{read}" role="note">\n<p class="said">{self.line(head.line)}</p>\n'
                + (f'<details class="meaning"><summary>What does that mean?</summary>\n{meaning}</details>\n' if meaning
                   else "")
                + f'<p class="record">{html.escape(head.record)}</p>\n</aside>')

    def line(self, line: Line) -> str:
        return "".join(html.escape(piece) if isinstance(piece, str) else
                       f'<a href="{html.escape(piece.href)}">{html.escape(piece.text)}</a>' for piece in line)

    def quotation(self, text: str) -> str:
        return f"<blockquote>{text}</blockquote>"

    def result(self, anchor: str, lead: str, name: str, title: str, statement: str, doc: str | None,
               proof: str | None, line: int, plain_source: str, language: Language, *, proof_headed: bool = False,
               heading_source: str = "") -> str:
        shown_name = f'<span class="lean-name">{html.escape(name)}</span>' if name else ""
        heading = " ".join(part for part in (lead, shown_name, title) if part)
        source = f" {heading_source}" if heading_source else ""
        parts = [f'<section class="result" id="{html.escape(anchor)}">',
                 f'<h2><span class="title">{heading}</span>{source}</h2>']
        if doc:
            parts.append(f'<div class="doc">{doc}</div>')
        parts.append(statement)
        if proof is not None:
            if proof_headed:
                parts.append('<div class="proof">')
            else:
                parts.append('<div class="proof"><p class="proof-head">Proof</p>')
            parts.append(proof if proof_headed else self.indented(proof, BLOCK_STEP))
            parts.append('<p class="qed">∎</p></div>')
        parts.append(f'<details class="src"><summary>{language} source (line {line})</summary>'
                     f'<pre>{html.escape(plain_source)}</pre></details></section>')
        return "\n".join(parts)

    def comment(self, text: str, quoted: bool, *, inline: bool = False) -> str:
        element = "span" if inline else "div"
        layout = " comment-inline" if inline else ""
        tag = '<span class="unchecked-tag">source</span> ' if quoted else ""
        return f'<{element} class="comment{layout}">{tag}{text}</{element}>'

    def block(self, items: list[str]) -> str:
        return "\n".join(items)

    def indented(self, body: str, columns: int) -> str:
        return f'<div class="blk" style="margin-left: {columns}ch">{body}</div>'

    def proof_heading(self, body: str) -> str:
        return f'<p class="proof-head">{body}</p>'

    def proof_row(self, row: ProofRow) -> str:
        body = self.sentence(row.line, row.body, row.note, row.justification, None)
        return f'<div class="proof-line" style="margin-left: {row.indent}ch">{body}</div>'

    def claim(self, row: ProofRow, proof: str, sentences: int) -> str:
        count = f'<span class="count">{sentences} sentence{"" if sentences == 1 else "s"}</span>'
        body = self.sentence(row.line, f"{row.body} {count}", row.note, row.justification, None)
        return (f'<details class="claim" style="margin-left: {row.indent}ch; --column: {row.indent}ch">'
                f'<summary class="proof-line">{body}</summary>\n<div class="steps">\n{proof}\n</div></details>')

    def calculation_row(self, row: ProofRow) -> str:
        body = self.sentence(row.line, row.body, row.note, row.justification, None)
        margin = f' style="margin-left: {row.cell_indent}ch"' if row.cell_indent else ""
        return (f'<div class="calc-row"><div class="calc-left"><span class="calc-lhs">{row.left}</span></div>'
                f'<div class="calc-right"{margin}>{body}</div></div>')

    def calculation(self, rows: list[str], left: str, indent: int) -> str:
        return f'<div class="calculation" style="margin-left: {indent}ch">' + "".join(rows) + '</div>'

    def sentence(self, line: int, body: str, plain_note: str | None,
                 plain_justification: str | None, block: str | None) -> str:
        anchor = f' id="L{line}"' if line > 0 else ""
        parts = [f'<div class="s"{anchor}>']
        if plain_justification is not None:
            parts.append(f'<input type="checkbox" class="jt" id="j{line}" '
                         f'aria-label="Justification for line {line}">'
                         f'<label class="jl" for="j{line}" title="Show the justification">⊢</label>')
        parts.append(f'<span class="txt">{body}</span>')
        if plain_note:
            parts.append(f'<span class="note">'
                         f'{self.comment(html.escape(plain_note), False, inline=True)}</span>')
        if plain_justification is not None:
            parts.append(f'<pre class="just">{html.escape(plain_justification)}</pre>')
        parts.append("</div>")
        if block:
            parts.append(f'<div class="blk">{block}</div>')
        return "".join(parts)

    def other(self, plain_keyword: str, plain_name: str, doc: str | None,
              plain_source: str) -> str:
        shown = f'<div class="doc">{doc}</div>' if doc else ""
        return (f'<section class="other">{shown}<details class="src"><summary>'
                f'{html.escape(plain_keyword)} <code>{html.escape(plain_name)}</code></summary>'
                f'<pre>{html.escape(plain_source)}</pre></details></section>')

    def alternatives(self, wide: str, narrow: str) -> str:
        return f'<span class="wide">{wide}</span><span class="narrow">{narrow}</span>'

    def document(self, plain_title: str, body: str, standalone: bool, *,
                 extra_css: str = "", nav_html: str = "") -> str:
        if not standalone:
            return body
        return _PAGE.format(title=html.escape(plain_title), css=_CSS + extra_css + temml_css(),
                            nav=nav_html + "\n" if nav_html else "", body=body)

    @staticmethod
    def prepare_requests(requests_in: tuple[Request, ...]) -> tuple[list[Request], list[tuple[int, int]]]:
        """Expand formula TeX into breakable Temml requests with comment macro and verbatim names."""
        macro = r"\def\artacomment#1{\fcolorbox{gray}{##f2f2f2}{\text{#1}}}"
        requests: list[Request] = []
        ranges: list[tuple[int, int]] = []
        for request in requests_in:
            chunks = _html_math_chunks(request.tex)
            first = len(requests)
            for chunk in chunks:
                marked = macro + chunk if r"\artacomment{" in chunk else chunk
                if request.display and len(chunks) > 1:
                    marked = r"\displaystyle " + marked
                requests.append(Request(joined_names(verbatim_names(marked)),
                                        request.display and len(chunks) == 1))
            ranges.append((first, len(requests)))
        return requests, ranges

    def format_converted_slot(
        self,
        source: str,
        request: Request,
        results: list[Converted],
        *,
        line: int,
        ledger: FallbackLedger,
        unread: list[str] | None = None,
    ) -> str:
        """Render one formula slot from its Temml `Converted` chunks, recording any error in `ledger`. The span names the
        text that the author wrote, and the TeX that it was set by, for programs that read the page."""
        fragments: list[str] = []
        multi = len(results) > 1
        for result in results:
            if result.mathml is None:
                reason = result.error or "Temml conversion failed"
                token = ledger.record(line, source, "mathml", reason)
                if unread is not None:
                    unread.append(source)
                return self._fallback_html(source, token)
            mathml = re.sub(r'<mrow mathbackground="#f2f2f2" style="[^"]*">',
                            '<mrow class="comment comment-math">', result.mathml)
            fragments.append(f'<span class="math-chunk">{mathml}</span>' if multi else mathml)
        kind = "md" if request.display else "m"
        if len(fragments) > 1:
            kind += " math-wrap"
        return (f'<span class="{kind}" title="{html.escape(source)}" data-tex="{html.escape(request.tex)}">'
                + "<wbr/>".join(fragments) + "</span>")

    def resolve(self, text: str, typeset: Typeset) -> str:
        requests, ranges = self.prepare_requests(typeset.requests)
        converted = to_mathml(requests)
        ledger = typeset.ledger if typeset.ledger is not None else FallbackLedger()

        def substitute(match: re.Match[str]) -> str:
            index = int(match.group(1))
            first, stop = ranges[index]
            source = typeset.sources[index]
            line = typeset.lines[index] if index < len(typeset.lines) else 1
            return self.format_converted_slot(
                source,
                typeset.requests[index],
                converted[first:stop],
                line=line,
                ledger=ledger,
                unread=typeset.unread,
            )
        return PLACEHOLDER.sub(substitute, text)


# ---------------------------------------------------------------------------------------------
# LaTeX.

_LATEX_SPECIALS: Final = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$",
                          "&": r"\&", "#": r"\#", "%": r"\%", "_": r"\_", "~": r"\textasciitilde{}",
                          "^": r"\textasciicircum{}"}


def _is_math_character(c: str) -> bool:
    """A character prose writes that is mathematics, set by the math font: `∈`, `𝐅`, `≤`."""
    return unicodedata.category(c) == "Sm" or 0x1D400 <= ord(c) <= 0x1D7FF \
        or 0x2100 <= ord(c) <= 0x214F or 0x2190 <= ord(c) <= 0x22FF or 0x27C0 <= ord(c) <= 0x2BFF


def _script(c: str) -> tuple[str, str] | None:
    decomposition = unicodedata.decomposition(c).split()
    if decomposition and decomposition[0] in {"<sub>", "<super>"}:
        return ("_" if decomposition[0] == "<sub>" else "^",
                "".join(chr(int(part, 16)) for part in decomposition[1:]))
    return None


_TEX_COMMAND: Final = re.compile(r"\\(?:[A-Za-z]+|.)")


def _math_scripts(tex: str) -> str:
    """Position Unicode scripts, including those inside a formula's text arguments."""
    out: list[str] = []
    math_groups = [True]
    argument_math: bool | None = None
    index = 0
    while index < len(tex):
        if command := _TEX_COMMAND.match(tex, index):
            name = command.group()
            # Every text command the comment grammar admits, and the page's own.
            if name in {r"\text", r"\texttt", r"\textrm", r"\textsf", r"\textbf", r"\textit",
                        r"\textnormal", r"\emph", r"\artacomment", r"\artaname"}:
                argument_math = False
            elif name == r"\ensuremath":
                argument_math = True
            else:
                argument_math = None
            out.append(name)
            index = command.end()
            continue
        if tex[index] == "{":
            math_groups.append(math_groups[-1] if argument_math is None else argument_math)
            argument_math = None
        elif tex[index] == "}" and len(math_groups) > 1:
            math_groups.pop()
        elif not tex[index].isspace():
            argument_math = None
        script = _script(tex[index])
        if script is None:
            char = tex[index]
            out.append(f"\\ensuremath{{{char}}}" if not math_groups[-1] and
                       not char.isascii() and _is_math_character(char) else char)
            index += 1
            continue
        kind, body = script
        index += 1
        while index < len(tex) and (following := _script(tex[index])) and following[0] == kind:
            body += following[1]
            index += 1
        positioned = f"{kind}{{{body}}}"
        out.append(positioned if math_groups[-1] else rf"\ensuremath{{{positioned}}}")
    return "".join(out)


# Reserve a heading plus the beginning of its framed documentation. mdframed can eject
# a page despite the heading's nobreak; reserving eight lines before the heading keeps
# that start together without making a long comment unbreakable.
_DOCUMENTED_RESULT_SPACE: Final = r"\Needspace{8\baselineskip}"

# Only the certain penalty holds. This body has no stretch, so to TeX's page builder every page
# short of full costs the same whatever the penalty at its break: a smaller penalty changes
# nothing, and the page breaks at the last legal place.
NO_PAGE_BREAK: Final = 10000
KEEP_WITH_NEXT: Final = "\n\\nopagebreak[4]\n"
_UNDER_ITS_ROW: Final = "\n\\nopagebreak[4]"  # opens a justification, which a page keeps with its row
# Where a page may divide a long sentence, a list of many hypotheses. The PDF finds this penalty in
# `\\outputpenalty`, and so can say which pages a long sentence divides.
LONG_SENTENCE_BREAK_PENALTY: Final = 1
DIVIDED_PAGES_KEY: Final = "ArtaLongSentenceDividesPage"


# How much TeX a note may hold and still be one box: about twenty lines of its small type.
MOST_NOTE_CHARACTERS_KEPT_TOGETHER: Final = 1500


def _is_short_note(text: str) -> bool:
    return len(text) <= MOST_NOTE_CHARACTERS_KEPT_TOGETHER


def leaves_a_row_alone(row: int, rows: int) -> bool:
    """Whether a page that ended between row number ROW (from 0) and the next, of ROWS, would leave
    the first alone at its foot or the last alone at the top of the next page."""
    return row == 0 or row == rows - 2


class LatexMarkup(Markup):
    """A document for LuaLaTeX with unicode-math, so that the table's LaTeX, which writes some
    symbols as themselves (`ℳ`, `𝒪`), is set by the math font as it stands."""

    def __init__(self, show_justifications: bool = False) -> None:
        self.show_justifications = show_justifications

    def table(self, head: list[list[str]], body: list[list[str]]) -> str:
        columns = max((len(r) for r in [*head, *body]), default=1)
        rows = [" & ".join(r) + r" \\" for r in head]
        if head:
            rows.append(r"\hline")
        rows.extend(" & ".join(r) + r" \\" for r in body)
        return ("\\begin{tabular}{" + "l" * columns + "}\n" + "\n".join(rows) + "\n\\end{tabular}\\par")

    def escape(self, plain: str) -> str:
        out: list[str] = []
        breaks = name_breaks(plain)
        for i, c in enumerate(plain):
            if c in _LATEX_SPECIALS:
                out.append(_LATEX_SPECIALS[c])
            elif script := _script(c):
                out.append(f"\\ensuremath{{{script[0]}{{{script[1]}}}}}")
            elif _is_math_character(c):
                out.append(f"\\ensuremath{{{c}}}")
            else:
                out.append(c)
            if i in breaks:  # a long qualified name, `Corpus.Semantics.Term.Plan.eval_bindAll`
                out.append(BREAK_NAME + "{}")
        return "".join(out)

    def code(self, plain: str, *, emergency_breaks: bool = False) -> str:
        pieces: list[str] = []
        for index, char in enumerate(plain):
            pieces.append(self.escape(char))
            if char in "_./":
                pieces.append(r"\allowbreak{}")
            elif emergency_breaks and index + 1 < len(plain) \
                    and not char.isspace() and not plain[index + 1].isspace() \
                    and not unicodedata.combining(plain[index + 1]):
                # A deeply indented source row may leave less than one identifier
                # segment's width. Prefer its ordinary spaces/dots/underscores, but
                # permit a last-resort break between complete escaped glyphs.
                pieces.append(r"\penalty9000{}")
        return r"\texttt{" + "".join(pieces) + "}"

    def emphasis(self, *, strong: bool) -> tuple[str, str]:
        return (r"\textbf{" if strong else r"\emph{", "}")

    def heading(self, level: int, text: str) -> str:
        command = {2: "section*", 3: "subsection*"}.get(level, "subsubsection*")
        return f"\\{command}{{{text}}}"

    def bullets(self, items: list[str]) -> str:
        # A labelled statement has the same bounded, ragged line breaking as a
        # source row. Itemize already hangs continuations after the bullet.
        return (f"\\begin{{itemize}}[beginpenalty={NO_PAGE_BREAK}]\\raggedright\n"
                + "".join(f"\\item {item}\n" for item in items) + "\\end{itemize}")

    def labelled_items(self, items: list[str], *, keep_together: bool = False) -> str:
        # The clause's own label opens each item. A list stays with the line that introduces it,
        # one clause is one source row, and a short list is one sentence's rows.
        middle = NO_PAGE_BREAK if keep_together else LONG_SENTENCE_BREAK_PENALTY
        return (f"\\begin{{itemize}}[beginpenalty={NO_PAGE_BREAK},midpenalty={middle}]"
                "\\renewcommand{\\labelitemi}{}\\raggedright"
                f"\\interlinepenalty={NO_PAGE_BREAK}\n"
                + "".join(f"\\item {item}\n" for item in items) + "\\end{itemize}")

    def paragraph(self, text: str) -> str:
        return text + r"\par"

    def prose(self, blocks: list[str]) -> str:
        return "\n\n".join(blocks)

    def prose_section(self, text: str) -> str:
        return "\\begingroup\\raggedright\n" + text + "\n\\par\\endgroup\n"

    def standing(self, body: str, line: int) -> str:
        return "\\begin{quote}\n" + body + "\n\\end{quote}"

    def setup(self, plain_source: str, line: int) -> str:
        return ""

    def command(self, plain_source: str, line: int) -> str:
        lines: list[str] = []
        for source in plain_source.split("\n"):
            indent = len(source) - len(source.lstrip(" "))
            if not source.strip():
                lines.append(r"\vspace{\baselineskip}")
                continue
            parts = re.split(r"( {2,})", source[indent:])
            code = "".join(r"\hspace{" + str(len(part)) + r"\fontdimen2\font}\allowbreak{}"
                           if part.startswith("  ") else self.code(part)
                           for part in parts)
            row = r"\begingroup\artahang\noindent{}" + code + r"\par\endgroup"
            if indent:
                row = (r"\begin{artascope}{" + str(indent) + r"\fontdimen2\font}"
                       + row + r"\end{artascope}")
            lines.append(row)
        return ("\\begingroup\\footnotesize\\ttfamily\\setlength{\\parskip}{0pt}\n"
                + "\n".join(lines) + "\n\\endgroup\n")

    def opt_out(self, plain_source: str, line: int, tag: str) -> str:
        # A setup run can contain blank lines. TeX's inline \texttt command
        # cannot contain paragraphs, so close it at each paragraph boundary.
        source = "\n\n".join(self.code(part) for part in re.split(r"\n[ \t]*\n", plain_source))
        return (f"\\begin{{unchecked}}{{{self.escape(tag)}, line {line}}}\n"
                f"{source}\n\\end{{unchecked}}")

    def statement(self, lead: str, body: str) -> str:
        return f"{lead} {body}"

    def quoted(self, plain: str) -> str:
        return (f"\\par\\nopagebreak[4]\\smallskip\\noindent"
                f"{{\\normalfont\\sffamily\\footnotesize\\raggedright {self.escape(plain)}\\par}}")

    def page_head(self, head: Head) -> str:
        # Paper has nothing to open: it shows the line and the record behind it. A draft stands in a frame.
        said = "".join(self.escape(piece if isinstance(piece, str) else piece.text) for piece in head.line)
        record = f"{{\\scriptsize {self.escape(head.record)}\\par}}"
        if head.tone == "draft":
            return f"\\begin{{unchecked}}{{}}\n\\textbf{{{said}}}\\par{record}\n\\end{{unchecked}}"
        return f"{{\\normalfont\\sffamily\\footnotesize\\raggedright {said}\\par{record}}}\\medskip"

    def quotation(self, text: str) -> str:
        return "\\begin{quote}\n" + text + "\n\\end{quote}"

    def result(self, anchor: str, lead: str, name: str, title: str, statement: str, doc: str | None,
               proof: str | None, line: int, plain_source: str, language: Language, *, proof_headed: bool = False,
               heading_source: str = "") -> str:
        parts = [_DOCUMENTED_RESULT_SPACE] if doc else []
        heading = " ".join(part for part in (
            f"\\textbf{{{lead}}}", self.code(name) if name else "",
            f"\\textbf{{{title}}}" if title else "") if part)
        header_line = f"\\result{{{heading}}}"
        if doc:
            parts.append(header_line)
            parts.append(doc + (KEEP_WITH_NEXT if _is_short_note(doc) else ""))
        else:
            parts.append(header_line)
        parts.append(self.indented(statement, BLOCK_STEP))
        if proof is not None:
            environment = "proofparts" if proof_headed else "proof"
            body = proof if proof_headed else self.indented(proof, BLOCK_STEP)
            parts.append(f"\\begin{{{environment}}}\\nopagebreak[4]\n{body}\n"
                         f"\\nopagebreak[4]\n\\end{{{environment}}}")
        return "\n\n".join(parts) + "\n"

    def comment(self, text: str, quoted: bool, *, inline: bool = False) -> str:
        tag = r"{\scriptsize\bfseries source}\enspace " if quoted else ""
        if inline:
            return f"\\artanoteinline{{{tag}{text}}}"
        environment = "artanote" if _is_short_note(text) else "artalongnote"
        return f"\\begin{{{environment}}}\n{tag}{text}\n\\end{{{environment}}}"

    def block(self, items: list[str]) -> str:
        return "\n".join(item for item in items if item)

    def indented(self, body: str, columns: int) -> str:
        return f"\\begin{{artascope}}{{{columns * .5}em}}\n{body}\n\\end{{artascope}}"

    def proof_heading(self, body: str) -> str:
        return (f"\\par\\noindent{{\\interlinepenalty={NO_PAGE_BREAK}\\textbf{{{body}}}\\par}}"
                + self.keep_with_next())

    def keep_with_next(self) -> str:
        return KEEP_WITH_NEXT

    def justification(self, plain: str | None, columns: int = 2) -> str:
        """Lean beneath its sentence, with physical rows and source indentation retained.

        Each physical line remains a paragraph so long tactics can wrap inside the column;
        only those typesetter-added continuation lines receive the hanging indent.
        """
        if not self.show_justifications or plain is None:
            return ""
        lines: list[str] = []
        for source in plain.split("\n"):
            indent = len(source) - len(source.lstrip(" "))
            if not source.strip():
                lines.append(r"\vspace{\baselineskip}")
                continue
            # A run of spaces in Lean remains the same run, even inside a string.
            parts = re.split(r"( {2,})", source[indent:])
            code = "".join(r"\hspace{" + str(len(part)) + r"\fontdimen2\font}\allowbreak{}"
                           if part.startswith("  ") else self.code(part, emergency_breaks=True)
                           for part in parts)
            line = r"\begingroup\artahang\noindent{}" + code + r"\par\endgroup"
            # Leading and interior code spaces must have the same monospaced width,
            # so continuations aligned to an earlier token stay aligned in print.
            if indent:
                line = (r"\begin{artascope}{" + str(indent) + r"\fontdimen2\font}"
                        + line + r"\end{artascope}")
            lines.append(self.indented(line, columns))
        return (_UNDER_ITS_ROW + "\\begingroup\\footnotesize\\ttfamily"
                "\\setlength{\\parskip}{0pt}\n" + self.divisible(lines) + "\n\\endgroup\n")

    def divisible(self, rows: list[str]) -> str:
        """ROWS one under another. A page may end between any two of them, but for the first two
        and the last two."""
        return "".join(row + ("" if index == len(rows) - 1 else
                              KEEP_WITH_NEXT if leaves_a_row_alone(index, len(rows)) else "\n")
                       for index, row in enumerate(rows))

    def proof_row(self, row: ProofRow) -> str:
        line = (r"\noindent{}" + row.body + r"\par"
                + (self.comment(self.escape(row.note), False) if row.note else "")
                + self.justification(row.justification, row.justification_indent))
        line = "\\begingroup\\artahang\n" + line + "\n\\endgroup"
        # A margin must reduce the available width too, so a trailing comment
        # wraps inside its proof's column rather than running past the page.
        return self.indented(line, row.indent) if row.indent else line

    def calculation_row(self, row: ProofRow) -> str:
        margin = rf"\hspace*{{{row.cell_indent * .5}em}}" if row.cell_indent else ""
        return (rf"\artastep{{{row.left}}}{{{margin}{row.body}}}"
                + (self.comment(self.escape(row.note), False) if row.note else "")
                + self.justification(row.justification, row.justification_indent))

    def calculation(self, rows: list[str], left: str, indent: int) -> str:
        # Each step is a line of its own and not a row of one table, inside which TeX could end no page.
        steps = (r"\par\begingroup\settowidth{\artaleftwidth}{" + left + "}\n"
                 r"\ifdim\artaleftwidth>.45\linewidth\artaleftwidth=.45\linewidth\fi" "\n"
                 + self.divisible(rows) + r"\par\endgroup")
        return self.indented(steps, indent) if indent else steps

    def sentence(self, line: int, body: str, plain_note: str | None,
                 plain_justification: str | None, block: str | None) -> str:
        if plain_note:
            note_out = self.comment(self.escape(plain_note), False)
            sep = "" if body.endswith("\n") else "\n"
            body += sep + note_out
        just_out = self.justification(plain_justification)
        if just_out:
            sep = "" if (not body or body.endswith("\n") or just_out.startswith("\n")) else "\n"
            body += sep + just_out
        if block:
            sep = "" if body.endswith("\n") else "\n"
            return f"{body}{sep}\\begin{{steps}}\n{block}\n\\end{{steps}}\n"
        return body

    def other(self, plain_keyword: str, plain_name: str, doc: str | None,
              plain_source: str) -> str:
        # Print heads a definition with its keyword and name; its body follows as code.
        heading = r"\noindent\textbf{" + self.escape(plain_keyword) + "} " + self.code(plain_name) + r"\par"
        return (self.prose_section(doc) if doc else "") + heading + "\n" + plain_source

    def alternatives(self, wide: str, narrow: str) -> str:
        return wide  # a printed column is the page's wide one

    def document(self, plain_title: str, body: str, standalone: bool) -> str:
        if not standalone:
            return body
        return _LATEX.replace("@TITLE@", self.escape(plain_title)).replace("@BODY@", body)

    def resolve(self, text: str, typeset: Typeset) -> str:
        def substitute(match: re.Match[str]) -> str:
            request = typeset.requests[int(match.group(1))]
            punctuation = match.group(2) or ""
            if request.display:  # a display's punctuation goes inside it, as a text sets it
                tex = _math_scripts(request.tex)
                if tex.endswith(r"\end{aligned}"):
                    tex = tex[:-len(r"\end{aligned}")] + punctuation + r"\end{aligned}"
                else:
                    tex += punctuation
                return f"\n\\[ \\fitmath{{{tex}}} \\]\n"
            return f"${_math_scripts(request.tex)}${punctuation}"
        return re.sub("\x00([0-9]+)\x00([.,;:](?![0-9]))?", substitute, text)


_LATEX: Final = r"""% Written by scripts/arta_render.py --latex; typeset with lualatex.
\documentclass[11pt,fleqn]{article}
\usepackage[margin=1.1in]{geometry}
\usepackage{amsmath,amsthm}
\setlength{\mathindent}{0pt}
% A fraction without written delimiters begins at its source row's margin.
\nulldelimiterspace=0pt
\usepackage{graphicx}
\usepackage[shortlabels]{enumitem}
\usepackage{fontspec}
\usepackage{unicode-math}
\usepackage{mdframed}
\usepackage{varwidth}
% Script variants represent the same Unicode character as their OpenType substitution
% source. Derive PDF text mappings from that source, rather than variant glyph names:
% installed math fonts can contain malformed names even when their glyphs are correct.
\directlua{
  luatexbase.add_to_callback('luaotfload.patch_font', function(fontdata)
    if not fontdata.mathparameters then return end
    for _, sequence in ipairs(fontdata.resources.sequences or {}) do
      if sequence.features and sequence.features.ssty then
        for _, step in ipairs(sequence.steps or {}) do
          for unicode, variants in pairs(step.coverage or {}) do
            local mapped = fonts.mappings.tounicode(unicode)
            if mapped ~= 'FFFD' then
              local original = fontdata.characters[unicode]
              if original then
                original.tounicode = mapped
                original.unicode = unicode
              end
              for _, variant in ipairs(variants) do
                local character = fontdata.characters[variant]
                if character then
                  character.tounicode = mapped
                  character.unicode = unicode
                end
              end
            end
          end
        end
      end
    end
  end, 'arta.script_unicode')
}
% Every character prints as written: fontspec's default TeX mapping would turn a source's
% straight " into ”, -- into –, and ` and ' into curly quotes.
\setmainfont{STIXTwoText}[Extension=.otf, UprightFont=*-Regular, ItalicFont=*-Italic,
  BoldFont=*-Bold, BoldItalicFont=*-BoldItalic, Ligatures=TeXOff]
\setmathfont{STIXTwoMath-Regular.otf}
% Words that a comment's TeX may use (comment_tex.py) and that no package here defines.
\providecommand{\lt}{<}
\providecommand{\gt}{>}
\providecommand{\coloneqq}{\coloneq}
\providecommand{\square}{\mdlgwhtsquare}
\setmonofont{DejaVuSansMono.ttf}[Scale=MatchLowercase]
\setsansfont{DejaVuSans.ttf}[Scale=MatchLowercase, BoldFont=DejaVuSans-Bold.ttf,
  ItalicFont=DejaVuSans-Oblique.ttf, BoldItalicFont=DejaVuSans-BoldOblique.ttf, Ligatures=TeXOff]
% A check switched off stays identifiable in grayscale and across page breaks.
\definecolor{uncheckedbackground}{gray}{.95}
\definecolor{uncheckedrule}{gray}{.5}
\newenvironment{unchecked}[1]{\begin{mdframed}[
  leftline=true,rightline=false,topline=false,bottomline=false,
  linecolor=uncheckedrule,linewidth=1.5pt,backgroundcolor=uncheckedbackground,
  innerleftmargin=8pt,innerrightmargin=8pt,innertopmargin=5pt,innerbottommargin=5pt,
  skipabove=6pt,skipbelow=6pt,frametitle={#1},repeatframetitle=true,
  frametitlefont=\normalfont\sffamily\scriptsize\bfseries]
  \normalfont\sffamily\raggedright}{\end{mdframed}}
% The author's comments: small sans-serif type beside a thin rule, in grayscale too.
% A note a page may divide, too long to hold whole, stays with what it follows. mdframed offers a
% page break at its top whatever the penalties around it, so a shorter note is one box.
\makeatletter
\newenvironment{artalongnote}{\@beginparpenalty=\@M\begin{mdframed}[
  leftline=true,rightline=false,topline=false,bottomline=false,
  linecolor=uncheckedrule,linewidth=.4pt,
  innerleftmargin=6pt,innerrightmargin=0pt,innertopmargin=1pt,innerbottommargin=1pt,
  skipabove=3pt,skipbelow=3pt]
  \normalfont\sffamily\footnotesize\raggedright}{\end{mdframed}}
\makeatother
\newsavebox{\artanotebox}
\newlength{\artanoteafter}
\newenvironment{artanote}{\par\nopagebreak[4]\vskip-5.4pt\nopagebreak[4]\noindent
  \begin{lrbox}{\artanotebox}%
  \begin{minipage}[t]{\dimexpr\linewidth-6.4pt\relax}\setlength{\parskip}{4pt}%
  \normalfont\sffamily\footnotesize\raggedright\rule{0pt}{7.5pt}\ignorespaces}%
  {\ifvmode\global\artanoteafter=10.6pt \else\global\artanoteafter=3pt \fi
  \par\kern 1pt\end{minipage}\end{lrbox}%
  \mbox{{\color{uncheckedrule}\vrule width .4pt}\hspace{6pt}\usebox{\artanotebox}}\par
  \kern\artanoteafter}
% Emitted inside formulas too, so it leaves math mode, as a box does.
\newcommand{\artanoteinline}[1]{\mbox{%
  \vrule width .4pt\hspace{.4em}%
  \begin{varwidth}[t]{\dimexpr\linewidth-.4pt-.4em\relax}
  \normalfont\sffamily\footnotesize\raggedright #1%
  \end{varwidth}}}
\newcommand{\artacomment}[1]{\artanoteinline{#1}}
% Break long formulas first; a notation the reader cannot break must still fit on the page.
\newsavebox{\artamathbox}
\newcommand{\fitmath}[1]{\sbox{\artamathbox}{$\displaystyle #1$}%
  \ifdim\wd\artamathbox>\linewidth
    \resizebox{\linewidth}{!}{\usebox{\artamathbox}}%
  \else\usebox{\artamathbox}\fi}
% A result's heading, set as its source line reads: kind and number, Lean name, title. It wraps
% as a ragged paragraph, the name breaking only where `\texttt` code allows it.
\newcommand{\result}[1]{\par\bigskip\noindent{\raggedright\interlinepenalty=10000 #1\par}%
  \nobreak\smallskip\nobreak\noindent}
% A proof is laid out as its source is: `Proof` on its own line, the proof a step under it. Under
% part headings, `Proof of (a)`, each heading is that line for its own block.
\newenvironment{proofparts}{\par\medskip\pushQED{\qed}}{\popQED\par}
\renewenvironment{proof}{\begin{proofparts}\noindent\textbf{Proof}\par}{\end{proofparts}}
% Proof scopes use a list's paragraph geometry rather than LaTeX's depth-limited list
% environments. Displays, framed comments and tables inside a scope read its margin from
% \@totalleftmargin, \linewidth and \parshape. TeX resets \parshape after every paragraph, so a
% scope ends each paragraph inside a group, as a list does, and the reset is undone for the next
% one; otherwise only a scope's first paragraph is indented where no enclosing list does this,
% as under a proof's part headings. \leftskip would survive the reset, but a display ignores it
% and a quotation or list inside the scope resets it.
\makeatletter
% A physical source row starts at its written margin. Only a typesetter's continuation
% hangs; its width shrinks by the same amount, including inside nested source scopes.
% A page never divides one row between its wrapped lines, or a row from a display it holds.
\newcommand{\artahang}{\raggedright\interlinepenalty=\@M\postdisplaypenalty=\@M\parshape 2 \@totalleftmargin \linewidth
  \dimexpr\@totalleftmargin+1em\relax \dimexpr\linewidth-1em\relax}
% However deep its source column, a scope leaves room to read: a column narrower than a letter and
% its hanging indent would run past the page's edge.
\newlength{\artascopestep}
\newenvironment{artascope}[1]{\par\begingroup
  \setlength{\artascopestep}{#1}%
  \ifdim\dimexpr\linewidth-\artascopestep\relax<6em
    \setlength{\artascopestep}{\dimexpr\linewidth-6em\relax}%
    \ifdim\artascopestep<0pt \setlength{\artascopestep}{0pt}\fi
  \fi
  \addtolength{\@totalleftmargin}{\artascopestep}\addtolength{\linewidth}{-\artascopestep}%
  \parshape 1 \@totalleftmargin \linewidth\relax
  \@setpar{{\@@par}}}{\par\endgroup}
\makeatother
\newlength{\artaleftwidth}
% A calculation keeps its relation column while both cells wrap within the text column.
\newcommand{\artacell}{\raggedright\parshape 0\hangindent=1em\hangafter=1\relax}
% One step of a calculation: what stands left of its relation, then the relation and what follows.
% The relation follows the last line of a wrapped left side: a box on its bottom baseline at the
% left and one on its top baseline at the right keep that order even when both wrap. An empty left
% side keeps its width. The steps after the first stand as close as lines of one paragraph.
\newcommand{\artastep}[2]{\noindent\strut
  \makebox[\artaleftwidth][l]{\parbox[b]{\artaleftwidth}{\artacell{}#1}}\hspace{.3em}%
  \parbox[t]{\dimexpr\linewidth-\artaleftwidth-.3em\relax}{\artacell{}#2\strut}\par
  \parskip=0pt\lineskip=0pt\lineskiplimit=0pt\relax}
\newenvironment{steps}{\begin{artascope}{1.5em}}{\end{artascope}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{4pt}
\setlength{\emergencystretch}{2em}
% No paragraph leaves one line alone at the foot or the top of a page.
% The pages that a long sentence divides (markup.LONG_SENTENCE_BREAK_PENALTY), listed in the PDF's
% metadata: an open line at such a page's foot is the rule's, not a fault.
\gdef\artadividedpages{}
\AddToHook{shipout/before}{\ifnum\outputpenalty=1
  \xdef\artadividedpages{\artadividedpages\space\number\value{page}}\fi}
\AtEndDocument{\clearpage\pdfextension info{/ArtaLongSentenceDividesPage (\artadividedpages)}}
\clubpenalty=10000
\widowpenalty=10000
\displaywidowpenalty=10000
% Short bracketed atoms stay together (source_math.NOBREAK).
\newcommand{\artanobreak}{\nobreak}
% Where a justified line cannot be set, a formula's line may end ragged: after an operator or a
% relation outside brackets, then between an application's operands, then inside a bracketed
% group that may exceed its available width (source_math.BREAK, BREAK_BETWEEN, BREAK_INSIDE). Each penalty
% exceeds what any justified line within \tolerance costs, so a justified paragraph is unchanged.
% Unbroken, the two glues cancel.
\newcommand{\artabreak}{\hskip 0pt plus 1fil\penalty 300\hskip 0pt plus -1fil\relax}
\newcommand{\artabreakbetween}{\hskip 0pt plus 1fil\penalty 600\hskip 0pt plus -1fil\relax}
\newcommand{\artabreakinside}{\hskip 0pt plus 1fil\penalty 2000\hskip 0pt plus -1fil\relax}
% A long qualified name may break after a dot, last of all, in a formula or in prose
% (leaf_tex.BREAK_NAME).
\newcommand{\artabreakname}{\hskip 0pt plus 1fil\penalty 2500\hskip 0pt plus -1fil\relax}
% A character literal's quote, 'a', as written: the text face would curl it (leaf_tex.char_tex).
\newcommand{\artaquote}{\text{\textquotesingle}}
% A name literal, `this, as written: the typewriter face keeps its backquote, which the text
% face would set as an opening quotation mark.
\newcommand{\artaname}[1]{\texttt{#1}}
% A binary operator keeps its space. LaTeX's default lets a tight justified line shrink it to
% nothing, as it once did to `(1 + ε) ∗ U ℓ + 3 ∗ V ℓ`; relations already never shrink.
\medmuskip=4mu plus 2mu
\begin{document}
\section*{@TITLE@}
@BODY@
\end{document}
"""


_PAGE: Final = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="generator" content="arta-render">
<title>{title}</title>
<style>{css}</style>
</head>
<body>
<input type="checkbox" id="t-args" class="toggle">
<input type="checkbox" id="t-just" class="toggle">
<header>
<h1>{title}</h1>
<nav>
{nav}<label for="t-args">Arguments</label>
<label for="t-just">Justifications</label>
</nav>
</header>
<main>
{body}
</main>
</body>
</html>
"""


_SITE_EXTRA_CSS: Final = """
.book-nav { display: flex; flex-wrap: wrap; align-items: baseline; gap: .6rem;
  font: 14px/1.4 var(--sans); }
.book-nav a { color: var(--accent); text-decoration: none; border: 1px solid var(--rule);
  border-radius: 999px; padding: .15rem .7rem; }
.book-nav a:hover { background: var(--soft); border-color: var(--accent); }
.book-nav-footer { display: flex; justify-content: space-between; align-items: baseline;
  margin-top: 2.5rem; padding-top: 1rem; border-top: 1px solid var(--rule);
  font: 14px/1.4 var(--sans); }
.book-nav-footer a { color: var(--accent); text-decoration: none; }
.book-nav-footer a:hover { text-decoration: underline; }
/* What the page says of its own check. The mark stands only where something was checked. */
.check { margin: .8rem 0 1.4rem; color: var(--muted); font: .8em/1.5 var(--sans); }
.check p { margin: .4rem 0; }
.check a { color: var(--accent); text-decoration: none; }
.check a:hover { text-decoration: underline; }
.check > .said { color: var(--ink); }
.check.checked > .said::before { content: "✓ "; content: "✓ " / ""; color: var(--accent); font-weight: 700; }
.check.partly { padding-left: .8rem; border-left: 3px solid var(--tag); }
.check.draft { padding: .4rem .85rem; border-left: 4px solid var(--unchecked-rule); background: var(--unchecked-bg); }
.check.draft > .said { font-weight: 600; }
/* Only the claim of a check gives a page the line beside what Lean has read. A draft's is gray: Lean has not read it. */
:is(.check.read, .check.draft) ~ * { --line: 2px; }
.check.draft ~ * { --read: var(--unchecked-rule); }
.meaning > summary { cursor: pointer; color: var(--accent); }
.record { font-size: .87em; overflow-wrap: anywhere; }
.meaning:not([open]) + .record { display: none; }
.cite-link { color: var(--blue); text-decoration: none; text-underline-offset: 2px; }
.cite-link:hover { text-decoration: underline solid; }
.cite-ext { color: var(--blue); cursor: help; }
.cite-local { font-style: inherit; }
.index-table { width: 100%; border-collapse: collapse; margin: .8rem 0 1.6rem;
  font: 15px/1.45 var(--sans); }
.index-table th, .index-table td { text-align: left; padding: .4rem .6rem;
  border-bottom: 1px solid var(--rule); vertical-align: top; }
.index-table th { font-weight: 600; color: var(--muted); }
.index-table a { color: var(--accent); text-decoration: none; }
.index-table a:hover { text-decoration: underline; }
@page { margin: 0.75in; }
@media print {
  :root { --paper: white; --ink: #000; --muted: #333; --rule: #bbb; --soft: #f5f5f5;
    --tag: #333; --tag-bg: #eee; --code: #f5f5f5; --unchecked-bg: #f0f0f0; --unchecked-rule: #555;
    --row: 16pt; }
  body { font-size: 11pt; background: white; color: #000; }
  header { position: static; border-bottom: 1px solid #999; padding: 0 0 .4rem; margin-bottom: .8rem; }
  header nav, .book-nav, .book-nav-footer, .jl, .jt, .toggle, details.src:not([open]) {
    display: none !important; }
  main { max-width: none; margin: 0; padding: 0 0 0 1px; } /* a comment covers the line beside it, and this pixel */
  .s { padding-right: 0; }
  .proof > :nth-last-child(2) .s { padding-right: 1.8rem; } /* the end mark's room */
  a, .cite-link, .cite-ext { color: inherit; text-decoration: none; }
  .check.draft, .unchecked { print-color-adjust: exact; -webkit-print-color-adjust: exact;
    break-inside: avoid; page-break-inside: avoid; }
  .check.draft { border: 1.5pt solid #333; border-left-width: 4pt; }
  .meaning:not([open]) { display: none; }
  .meaning:not([open]) + .record { display: block; }
  .result > h2 .title { font-weight: 700; } /* a printer leaves out the band behind it */
  h1, h2, h3, h4, .proof-head, main > .comment { break-after: avoid; page-break-after: avoid; }
  .stmt, .standing, blockquote { break-inside: avoid; page-break-inside: avoid; }
}
"""


def site_css() -> str:
    """Additional CSS for `arta-lean render` / shared `site.render()` pages and `@media print`."""
    return _SITE_EXTRA_CSS


_CSS: Final = """
/* Secondary text is the ink around it, thinned: it stays readable on whatever that ink is read on
   (WCAG AA), so nothing here is a gray of its own. */
:root { color-scheme: light dark; --muted: color-mix(in srgb, currentColor 72%, transparent);
  --ink: #1d232b; --rule: #dde1e6; --paper: #fbfbf9; --accent: #2c5aa0;
  --blue: #3770b0; --band: #cfe0f3; --panel: #ebf2fa;
  --soft: #eef2f8; --pale: color-mix(in srgb, var(--soft) 50%, var(--paper)); --tag: #8a5a00; --tag-bg: #f6ecd8;
  --code: #f1f3f5;
  --row: 27px; /* from one line of text to the next */
  --column: 0ch; /* where the claim stands whose proof this is */
  --read: var(--blue); --line: 0px; /* the line beside what Lean has read: none until the page's claim gives it one */
  --inset: 0em; --ground: var(--paper); /* how far from that line a comment's block begins, and what color it has */
  --serif: "Not Equal", "STIX Two Text", "Iowan Old Style", "Palatino Linotype", Palatino, "Source Serif 4",
    Georgia, serif;
  --mono: "SF Mono", Menlo, "JetBrains Mono", Consolas, monospace;
  --unchecked-bg: #f2f2f2; --unchecked-rule: #808080; --sans: system-ui, sans-serif; }
@media screen and (prefers-color-scheme: dark) { :root { --ink: #e4e7eb; --rule: #2d343d;
  --paper: #15191e; --accent: #8fb0ec; --soft: #1e2632; --tag: #e0b04a; --tag-bg: #2c2412;
  --blue: #86b4ea; --band: #2b3f58; --panel: #1d2733;
  --code: #1d2228; --unchecked-bg: #242a31; --unchecked-rule: #9aa3ae; } }
/* STIX Two Text has no ≠: a browser would draw it as = with a stroke beside it. The math font on the
   reader's machine has one. */
@font-face { font-family: "Not Equal"; src: local("STIX Two Math"), local("STIXTwoMath-Regular");
  unicode-range: U+2260; }
* { box-sizing: border-box; }
body { margin: 0; background: var(--paper); color: var(--ink); font: 19px/var(--row) var(--serif);
  -webkit-text-size-adjust: 100%; }
header { position: sticky; top: 0; z-index: 2; color: var(--ink); background: var(--paper);
  border-bottom: 1px solid var(--rule); padding: .5rem 1rem; display: flex; flex-wrap: wrap;
  align-items: baseline; gap: .25rem 1rem; }
header h1 { font-size: 1rem; font-weight: 600; margin: 0; flex: 1 1 auto; }
nav { display: flex; flex-wrap: wrap; align-items: baseline; gap: .5rem; font: 14px/1.4 system-ui, sans-serif; }
nav label { border: 1px solid var(--rule); border-radius: 999px; padding: .15rem .7rem;
  cursor: pointer; user-select: none; color: var(--muted); }
/* Clipping keeps the native checkboxes in the Tab order; display:none would disable keyboard
   access. Their associated visible labels carry the focus ring. */
.toggle, .jt { position: absolute; width: 1px; height: 1px; padding: 0; margin: -1px;
  overflow: hidden; clip-path: inset(50%); white-space: nowrap; border: 0; }
#t-args:focus-visible ~ header label[for="t-args"], #t-just:focus-visible ~ header label[for="t-just"],
.jt:focus-visible + .jl { outline: 2px solid var(--accent); outline-offset: 2px; }
#t-args:checked ~ header label[for="t-args"], #t-just:checked ~ header label[for="t-just"] {
  background: var(--soft); color: var(--accent); border-color: var(--accent); }
main { max-width: 44rem; margin: 0 auto; padding: 1rem 1.1rem 4rem; }
h2 { font-size: 1.15rem; margin: 2.2rem 0 .6rem; display: flex; flex-wrap: wrap;
  align-items: baseline; gap: .2rem .8rem; }
/* The bar, which is higher where it is narrow, covers no place that a link leads to, and the place is marked. */
html { scroll-padding-top: 5rem; }
@media (max-width: 640px) { html { scroll-padding-top: 9rem; } }
.result:target > h2, :is(.other, .standing, .command, .unchecked, .s):target {
  --ground: var(--tag-bg); background: var(--tag-bg); box-shadow: -.35rem 0 0 var(--accent); }
/* A result stands in a box: its heading in the band, its documentation and statement in the panel. */
.result > h2 { --ground: var(--band); margin: 1.6rem 0 0; padding: 6px 15px 5px 1em; background: var(--band);
  border-radius: 0 9px 0 0; font-size: 1em; line-height: 1.3; }
.result > h2 .title { font-weight: 500; }
.result > .doc { display: flow-root; padding: 3px 15px 0; background: var(--panel); }
:is(.result > .doc, .stmt) { --ground: var(--panel); }
/* One line runs along what Lean has read: a result from below its heading, whose title is prose, to the end of its
   proof, a standing sentence, a line of code. No other text has a line at its side. A heading, a comment and the copy of
   a result's source cover this one, and a pixel on either side, in the color of the ground. Each is a border, since a
   printer leaves out backgrounds. */
:is(.result, .standing, main > .command, .other > details) { border-left: var(--line) solid var(--read); }
:is(.standing, main > .command, .other > details) { padding-left: 1em; }
:is(.result > h2, .result > .doc, .result > details.src, .stmt > .comment, .proof .comment:not(.comment-inline)) {
  margin-left: calc(-1 * (var(--inset) + var(--line) + 1px));
  border-left: calc(var(--line) + 2px) solid var(--ground); }
:is(.result > h2, .result > .doc, .stmt > .comment) { padding-left: calc(1em - 1px); }
.proof .comment:not(.comment-inline) { padding-left: calc(var(--inset) + var(--column) + 2ch - 1px); }
.lean-name { font: .9em var(--mono); overflow-wrap: anywhere; }
/* A heading's number and title show; the heading as written, with its Lean name and any
   citation, shows with the justifications. */
.heading-source { display: none; font-weight: normal; }
#t-just:checked ~ main .heading-source { display: inline; }
.prose-table { border-collapse: collapse; margin: .5rem 0; }
.prose-table th, .prose-table td { border: 1px solid var(--rule, #bbb); padding: .2rem .5rem; text-align: left; }
.stmt { --inset: 1em; padding: 8px 15px 11px 1em; background: var(--panel); border-radius: 0 0 9px 0; }
.stmt math { font-style: normal; }
.stmt p { margin: 0; padding-left: 1.25em; text-indent: -1.25em; }
.stmt ul, .standing ul { list-style: none; padding-left: 0; }
/* A statement that is only quoted says so where its proof would stand. */
.stmt > .quoted { margin-top: 8px; padding-left: .8em; border-left: 3px double var(--muted); color: var(--muted);
  font: .8em/1.5 var(--sans); text-indent: 0; }
.standing p { margin: 0; }
/* A proof stands under its box: its steps are written two columns in, and what has no column of its own, its
   heading or a comment, starts where they do. */
:is(.proof, .steps) > :not([style*="margin-left"]) { margin-left: calc(var(--column) + 2ch); }
.proof-head { margin: 10px 0 0; font: .82em/var(--row) var(--sans); color: var(--blue); }
/* A little air where the proof of a case opens and closes; in print around a claim's too. */
.proof > [style*="margin-left: 4ch"] + [style*="margin-left: 2ch"],
.proof > [style*="margin-left: 2ch"]:has(+ [style*="margin-left: 4ch"]) { margin-top: 7px; }
/* The proof of a claim stays closed until a click, or until a link or a search leads into it, and one button
   opens all. Its steps stand at the columns of their source, as every row does. */
.claim > summary { position: relative; display: block; cursor: pointer; }
.claim > summary::-webkit-details-marker { display: none; }
.claim > summary::before { content: ""; position: absolute; left: -.6em; top: calc(var(--row) / 2 - .25em);
  border: .25em solid transparent; border-left: .35em solid var(--blue); }
.claim > summary > .s { padding-right: 0; } /* no justification, so no mark for one */
.steps { margin-left: calc(-1 * var(--column)); }
.count { margin-left: .4em; color: var(--muted); font: .72em var(--sans); white-space: nowrap; user-select: none; }
#t-args:checked ~ main .claim::details-content { content-visibility: visible; }
@media screen {
  :is(.claim[open], #t-args:checked ~ main .claim) { background: var(--pale);
    box-shadow: -.9em 0 var(--pale), .4em 0 var(--pale); }
  :is(.claim[open], #t-args:checked ~ main .claim) > summary { background: var(--soft);
    box-shadow: -.9em 0 var(--soft), .4em 0 var(--soft); }
  :is(.claim[open], #t-args:checked ~ main .claim) > summary::before { left: -.7em; margin-top: .1em;
    border: .25em solid transparent; border-top: .35em solid var(--blue); }
  .steps { padding-bottom: .3em; }
  .proof > .claim > .steps { --row: 25px; font-size: .9em; line-height: var(--row);
    --inset: calc(var(--column) / 9); } /* so far does .9 of a column fall short of a column, in its own measure */
}
body:not(:has(.claim)) :is(#t-args, label[for="t-args"]) { display: none; }
@supports not selector(::details-content) { :is(#t-args, label[for="t-args"]) { display: none; } }
/* Paper shows every proof, and where a browser cannot open them it says how much stays closed. */
@supports selector(::details-content) { @media print { .count, .claim > summary::before { display: none; } } }
@media print { .claim::details-content { content-visibility: visible; }
  .proof > .claim[style*="margin-left: 2ch"], .proof > .claim + [style*="margin-left: 2ch"] { margin-top: 7px; } }
/* What continues a sentence hangs twice as deep as a step of a claim's own proof. */
.s { position: relative; padding-right: 1.8rem; padding-left: 2.6em; text-indent: -2.6em; }
.blk { margin-top: .2rem; margin-bottom: .5rem; }
.calculation { display: grid; grid-template-columns: fit-content(45%) minmax(0, 1fr);
  max-width: 100%; align-items: baseline; column-gap: .3em;
  container-type: inline-size; }
.calc-row { display: contents; }
.calc-right { min-width: 0; }
/* An inline block's baseline is its last line: a left side that wraps keeps its relation beside
   its last line, not its first, where `(fun z ↦` would seem to be followed by `= 1`.
   WebKit sizes the row from that baseline as the left side lies before its column is resolved,
   across the calculation's whole width, so a left side that wraps only in its column rose over
   the line above. Its width is therefore its column's own, fit-content(45%), stated against the
   calculation (`cqw`), and it breaks into the same lines in both layouts. */
.calc-lhs { display: inline-block; max-width: 45cqw; min-width: min-content; }
.proof-line .txt { white-space: pre-wrap; }
/* The end mark stands on the proof's last line when that is a sentence, which leaves it room, and no
   justification is open. On a phone it has a line of its own. */
.qed { text-align: right; margin: 0; color: var(--blue); }
@media (min-width: 640px) { :is(.proof-line, .calculation) + .qed { margin-top: calc(-1 * var(--row)); }
  #t-just:checked ~ main .qed, .proof:has(.s .jt:checked) > .qed { margin-top: 0; } }
/* No mark at rest: it comes when its sentence is pointed at or focused, and stays, faint, where
   nothing can point. */
.jl { position: absolute; right: 0; top: .05rem; width: 1.4rem; text-align: center;
  color: var(--blue); cursor: pointer; font: 13px/1.6 var(--mono); border-radius: 4px;
  user-select: none; text-indent: 0; opacity: 0; }
.s:hover > .jl, .jt:focus-visible + .jl, .jt:checked + .jl { opacity: 1; }
@media (hover: none) { .jl { opacity: .45; } }
.jl:hover, .jt:checked + .jl { color: var(--accent); background: var(--soft); }
.just { display: none; margin: .3rem 0 .5rem; padding: .5rem .7rem; background: var(--code);
  border-radius: 6px; font: 12.5px/1.45 var(--mono); white-space: pre-wrap; overflow-x: auto;
  color: var(--ink); text-indent: 0; }
.jt:checked ~ .just, #t-just:checked ~ main .just { display: block; }
.note { margin-left: .6em; white-space: pre-wrap; }
.unchecked { margin: .6rem 0; padding: .4rem .7rem; color: var(--ink);
  font-family: var(--sans); font-style: normal; border-left: 3px solid var(--unchecked-rule);
  background: var(--unchecked-bg); overflow-wrap: anywhere; text-indent: 0; }
.unchecked-tag { display: block; font: 700 .65rem/1.4 var(--sans); letter-spacing: .04em; }
/* The author's comments: quiet, and in grayscale still not the mathematics. One between results
   stands over the result it introduces, one beside the standing conventions reads on with them. */
.comment { margin: .3rem 0; color: var(--muted); font: italic 1em/var(--row) var(--serif);
  overflow-wrap: anywhere; text-indent: 0; }
.comment p { margin: 0; }
main > .comment { margin: 1.9rem 0 .5rem; }
main > .comment + .comment { margin-top: -.5rem; }
main > .comment + .result > h2 { margin-top: 0; }
main > .standing + .comment, main > .comment:has(+ .standing) { margin: 0; }
.comment > .unchecked-tag { display: inline; }
.comment-inline { display: inline-block; max-width: 100%; margin: .1rem 0; vertical-align: baseline;
  white-space: normal; }
.comment-math { margin: 0; padding: 0 .3em; }
.prose p { margin: .6rem 0; }
.prose h2, .prose h3, .prose h4, .prose h5 { display: block; margin: 2.2rem 0 .5rem; line-height: 1.25; }
.prose h2 { font-size: 1.6rem; }
.prose h3 { font-size: 1.45rem; }
.prose h4 { font-size: 1.3rem; }
.prose h5 { font-size: 1.2rem; }
blockquote { margin: .7rem 0; padding-left: 1rem; white-space: normal; }
.md { display: block; margin: .35rem 0; overflow-x: auto; overflow-y: hidden; }
.md math[display="block"] { text-align: left; margin-left: 0; margin-right: 0; }
.md.math-wrap { padding-left: 1.25em; text-indent: -1.25em; overflow: visible; }
.math-chunk { display: inline-block; text-indent: 0; }
.narrow { display: none; }
@media (max-width: 640px) { .wide { display: none; } .narrow { display: block; }
  body { font-size: 17px; } main { padding: .8rem .8rem 3rem; } }
.m math { white-space: nowrap; }
code.lean { font: .82em var(--mono); color: var(--ink); background: var(--code); border-radius: 4px;
  padding: 0 .25rem; white-space: pre-wrap; }
.lean-fallback { font: .9em var(--mono); white-space: pre-wrap;
  overflow-wrap: anywhere; }
/* The program's own rows, the setup and each result's source, show with the justifications. A
   declaration written in Lean keeps its row: its name stands nowhere else on the page. */
.setup, .result > details.src { display: none; }
#t-just:checked ~ main :is(.setup, .result > details.src) { display: block; }
details.src { margin: 1rem 0 0; font: 13px system-ui, sans-serif; color: var(--muted); }
.result > details.src { margin-top: 0; padding-top: 1rem; } /* the line ends where the proof does */
details.src summary { cursor: pointer; }
details.src pre { font: 12px/1.45 var(--mono); background: var(--code); padding: .6rem .8rem;
  border-radius: 6px; overflow-x: auto; color: var(--ink); }
section.other { margin: 1rem 0; }
@media print { :root { --paper: white; }
  .result > h2 { --ground: var(--paper); } /* a printer leaves out the band */
  .unchecked { print-color-adjust: exact; -webkit-print-color-adjust: exact; } }
"""
