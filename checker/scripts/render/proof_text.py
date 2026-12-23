"""A ArtaReader file's text, read into what a rendering shows: its prose, its results, and each proof's
sentences with their justifications, quotes, and blocks.

The reader works from the layout that `arta check` verifies:
a justification begins a line of its own with `:=`, indented more deeply than its sentence, and
every line of it stays indented more deeply than its `:=`; a sentence's block (`We claim p`,
`Case p`) is indented under it, and a sentence's own continuation lines more deeply than its
block. So on a checked file the sentences and justifications found here are exactly the
erasure's. A line that begins a sentence is told from a formula's continuation by its first
word, one of the sentence words (`SENTENCE_STARTS`).
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

from lean_headers import BOOK_NUMBER, HEADING_WORDS

from render.lean_terms import ParseError, parse_declaration_binders
from render.options import OptionReader, OptionSetting
from render.source_comments import (Comment, PublicationMask, comments_in, current_publication_mask,
                                    growing_comments, literal_spans, mask_comments_and_literals,
                                    publication_comments, without_comments)

# The words a sentence of a proof can begin with.
SENTENCE_STARTS: Final = frozenset({
    "Let", "Suppose", "Assume", "Then", "Hence", "Thus", "So", "Therefore", "We", "Note", "Also",
    "Furthermore", "Moreover", "But", "Yet", "However", "Indeed", "Of", "Conversely", "Now",
    "Finally", "Consequently", "It", "In", "This", "The", "Clearly", "Recall", "That", "Our",
    "Choose", "There", "Because", "By", "Define", "Take", "Case", "First", "Without", "To",
    "Remark:", "Similarly,", "Likewise,", "Substituting", "Applying", "Apply", "Adding",
    "Multiplying", "Dividing", "Taking", "Replacing", "Unfolding", "If", "Throughout", "Similarly",
    "Likewise", "Remark", "Since", "As",
})
PART_LABEL: Final = re.compile(r"^\((?:[a-z]|[ivx]+|\d+(?:\.\d+)*)\)(\s|$)")
_DECLARATION: Final = re.compile(
    r"^(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(Theorem|Lemma|Proposition|Corollary|Example|Exercise|Conjecture|Definition|"
    r"theorem|lemma|example|def|abbrev|instance|structure|inductive|class|opaque|axiom)\b")
ADAPTOR: Final = re.compile(
    rf"\s*{BOOK_NUMBER}\s+of\s+(?:«[^»]+»|[\w']+)"
    r"(?:\.(?:«[^»]+»|[\w']+))*\s+is\s+proved\s+by\b")
# These openings can introduce sibling sentences rather than an indented block.
# A reduction may precede them: `Unfolding f, we consider the cases of f x`.
_ARGUMENT_OPENING: Final = re.compile(
    r"(?:^|,\s+)(?:[Ww]e (?:consider (?:the cases\b|how\b)|use (?:strong )?induction\b)"
    r"|[Ss]uppose for a contradiction\b)")
_CASE_ANALYSIS: Final = re.compile(r"(?:^|,\s+)[Ww]e consider (?:the cases\b|how\b)")
_EXPLICIT_CLOSING: Final = re.compile(
    r"\b(?:[Tt]he desired result (?:holds|follows)|[Tt]his completes the proof)\b"
    r"|,\s*(?:as desired|a contradiction|completing the proof)\b")


def opens_argument(text: str) -> bool:
    """An introduction whose argument or cases may follow at its own margin."""
    return _ARGUMENT_OPENING.search(PART_LABEL.sub("", text)) is not None


def closes_argument(text: str) -> bool:
    """A sentence explicitly stating that it closes its current obligation."""
    return _EXPLICIT_CLOSING.search(text) is not None


def is_empty_case_analysis(text: str, following: str | None) -> bool:
    """An analysis with no case in its scope closes the current obligation.

    FOLLOWING is the next sentence in that scope, or None at the scope's end.
    """
    return _CASE_ANALYSIS.search(PART_LABEL.sub("", text)) is not None and (
        following is None or re.match(
            r"^(?:Case\b|In (?:each(?: remaining)? case|the cases?)\b)", following) is None)


_SETUP_COMMAND: Final = re.compile(
    r"^(import|open|namespace|end|section|noncomputable|set_option|variable|universe|"
    r"prerequisite_modules|attribute|local|scoped|omit|include|mutual|export)\b|^#")


@dataclass(frozen=True)
class Prose:
    """Reader-facing prose, with comment provenance for backquoted paper notation. A run of `--`
    lines is `quiet`: the author's aside, in small type, where a doc comment is on the page."""
    text: str
    from_comment: bool = True
    quiet: bool = False


@dataclass(frozen=True)
class Setup:
    """Lean commands or declaration attributes, retained verbatim in source order."""
    source: str
    line: int


@dataclass(frozen=True)
class Quote:
    """A comment in a proof that quotes the source, `-- "Let k = 𝒪/(p) …"`, or another comment."""
    text: str
    quoted: bool
    line: int


@dataclass(frozen=True)
class ProofLine:
    """One written proof line, with its own indentation, note, and justification."""
    text: str
    column: int
    line: int
    note: str | None = None
    justification: str | None = None
    justification_indent: int = 2


@dataclass(frozen=True)
class Sentence:
    """A proof sentence and its nested block. `layout` retains every physical line and its
    own note and justification; `text` is the joined sentence used by syntax readers."""
    text: str
    note: str | None
    justification: str | None
    line: int
    block: tuple[ProofItem, ...]
    layout: tuple[ProofLine, ...] = ()
    heading: bool = False


@dataclass(frozen=True)
class StatementSentence:
    """One laid-out sentence of an Arta statement, keeping its written rows and indentation."""
    source: str
    line: int


class UnsupportedStatement(ValueError):
    """A statement or standing preamble uses a construct outside the shapes `scripts/render`
    reads with certainty. Lane R (`arta-lean render`) reads Lean's own parse."""

    def __init__(self, line: int, reason: str, path: Path | None = None) -> None:
        self.line = line
        self.reason = reason
        self.path = path
        super().__init__(self._format())

    def _format(self) -> str:
        prefix = f"{self.path}: " if self.path is not None else ""
        return f"{prefix}line {self.line}: {self.reason}"

    def locate(self, path: Path) -> None:
        self.path = path
        self.args = (self._format(),)

    def __str__(self) -> str:
        return self._format()


ProofItem = Sentence | Quote
StatementItem = StatementSentence | Sentence | Quote


@dataclass(frozen=True)
class Result:
    """A theorem, lemma, or example: its docstring, the number it is cited by (`@[ref 4.2]`), its
    name, its binders and statement as written, and its proof's sentences, or `None` when its
    proof is not a ArtaReader proof, whose text is then `proof_source`."""
    keyword: str
    name: str
    ref: str | None
    doc: str | None
    binders: str
    statement: str
    proof: tuple[ProofItem, ...] | None
    source: str
    line: int
    setup: Setup | None = None
    declaration: str = ""  # written binder/statement rows after the name, including their colon
    arta: bool = False
    title: str = ""


@dataclass(frozen=True)
class OptOut:
    """A `set_option arta.…` that switches one of the reader's checks off or changes it, or a
    waiver of a check, `@[degenerate_witness "…"]` or `@[junk_ok "…"]`: shown where it is, as
    unchecked text, never folded away with the Lean setup."""
    source: str
    line: int
    tag: str


# A `set_option` of one of ArtaReader's options, at the start of a line.
_ARTA_NAME = r"(?:arta|«arta»)\.(?:[\w']+|«[^»]+»)(?:\.(?:[\w']+|«[^»]+»))*"
_ARTA_OPTION = re.compile(rf'^\s*set_option(?:\s+|(?=«))({_ARTA_NAME})')
_ARTA_KEYWORD = re.compile(r'set_option(?=\s|«)')
_OPTION_NAME = re.compile(rf'(?:\s+|(?=«))({_ARTA_NAME})')
_OPTION_LITERAL = re.compile(r'\s*("(?:\\.|[^"\\])*"|true\b|false\b|[0-9][\w.]*)', re.S)
_OPTION_VALUE = re.compile(r'(?:true|false)\b|(?:r#*)?"|[0-9]')
# A waiver of a check, among a declaration's attributes.
WAIVER = re.compile(r'\b(?:degenerate_witness|junk_ok)\b')


def text_option_settings(source: str, line: int = 1) -> tuple[OptionSetting, ...]:
    """The preview's lexical inventory; publication supplies Lean's inventory instead."""
    code = mask_comments_and_literals(source)
    names = without_comments(source)
    found: list[OptionSetting] = []
    for keyword in _ARTA_KEYWORD.finditer(code):
        # Test the keyword's context after masking literals, then recover its name
        # from the comment-only mask: a quoted identifier may name an option.
        before = re.search(r"[\w'.]+\Z", code[:keyword.start()])
        if before and not before[0][0].isdigit():
            continue
        name = _OPTION_NAME.match(names, keyword.end())
        if name is None:
            continue
        value = _OPTION_LITERAL.match(names, name.end())
        end = value.end() if value else name.end()
        found.append(OptionSetting(keyword.start(), end,
                                   line + source.count("\n", 0, keyword.start()), name[1],
                                   "option" if value and value[1] == '\"error\"' else "opt-out",
                                   source[keyword.start():end]))
    return tuple(found)


def arta_options(source: str, line: int = 1) -> tuple[tuple[int, str], ...]:
    """Preview ArtaReader options, identified by their command row and written name."""
    return tuple((setting.line, setting.name) for setting in text_option_settings(source, line))


def opt_out_tag(source: str) -> str | None:
    """The tag a `set_option arta.…` command is shown with: `option` where it sets a check's
    strict default, `"error"`, and `opt-out` otherwise; None for any other line."""
    code = without_comments(source)
    match = _ARTA_OPTION.match(code)
    if not match:
        return None
    value = code[match.end():].split()
    return "option" if value and value[0] == '"error"' else "opt-out"


def _option_value_end(code: Sequence[str], start: int) -> int:
    """The row after an option's value, which Lean allows at any column after comments."""
    if not re.match(r'^\s*set_option\b', code[start]):
        return start + 1
    # Read across comment-only and blank rows before both the name and value.
    command = "\n".join(code[start:])
    match = _ARTA_OPTION.match(command)
    if match is None:
        return start + 1
    name_row = start + command.count("\n", 0, match.end())
    if command[match.end():].split("\n", 1)[0].strip():
        return name_row + 1
    value = name_row + 1
    while value < len(code) and not code[value].strip():
        value += 1
    # An incomplete editor buffer must not consume the following command as a value.
    return value + 1 if value < len(code) and _OPTION_VALUE.match(code[value].lstrip()) else name_row + 1


def split_opt_outs(source: str, line: int,
                   read_options: OptionReader = text_option_settings) -> list[Setup | OptOut]:
    """Expose every option separately, retaining surrounding Lean setup in source order."""
    settings = read_options(source, line)
    if not settings:
        return [Setup(source, line)] if source.strip() else []
    items: list[Setup | OptOut] = []
    cursor = 0
    for index, setting in enumerate(settings):
        if setting.start < cursor:
            continue
        prefix = source[cursor:setting.start]
        if prefix.strip():
            items.append(Setup(prefix.rstrip(), line + source.count("\n", 0, cursor)))
        # Keep the old visible local body, but stop before the next option even
        # when an `in` chain puts both keywords on one physical row.
        end = source.find("\n", setting.end)
        end = len(source) if end < 0 else end
        margin_start = source.rfind("\n", 0, setting.start) + 1
        margin = _indent(source[margin_start:setting.start])
        while end < len(source):
            following = source.find("\n", end + 1)
            following = len(source) if following < 0 else following
            row = source[end + 1:following]
            if row.strip() and _indent(row) <= margin:
                break
            end = following
        if index + 1 < len(settings):
            end = min(end, settings[index + 1].start)
        items.append(OptOut(source[setting.start:end].strip(), setting.line, setting.tag))
        cursor = end
    if source[cursor:].strip():
        items.append(Setup(source[cursor:].strip(), line + source.count("\n", 0, cursor)
                           + (1 if source[cursor:].startswith("\n") else 0)))
    return items


@dataclass(frozen=True)
class Standing:
    """A visible standing preamble, rather than unchecked commentary."""
    source: str
    line: int


@dataclass(frozen=True)
class Adaptor:
    source: str
    line: int


@dataclass(frozen=True)
class Other:
    """Any other declaration, shown as its docstring and its Lean source."""
    keyword: str
    name: str
    doc: str | None
    source: str
    line: int
    setup: Setup | None = None


DocumentItem = Prose | Setup | OptOut | Result | Other | Standing | Adaptor


@dataclass(frozen=True)
class Document:
    namespace: str | None
    items: tuple[DocumentItem, ...]


# What opens a file's license or copyright header, which is the lawyers', not the reader's.
_LICENSE_HEADER: Final = re.compile(
    r"\s*(?:copyright\b|©|\(c\)\s*\d|spdx-|licen[sc]ed\s+under\b|released\s+under\b)", re.I)


def setup_runs(items: tuple[DocumentItem, ...]) -> tuple[DocumentItem, ...]:
    """`items` with each run of consecutive `Setup`s joined into one, its lines in source order
    and the blank lines between them kept, so that a page shows one fold per run of setup lines,
    not one per line (audit SP-11: nine folds before Ch1B's first definition)."""
    joined: list[DocumentItem] = []
    for item in items:
        previous = joined[-1] if joined else None
        if isinstance(item, Setup) and isinstance(previous, Setup):
            last = previous.line + previous.source.count("\n")
            gap = "\n" * max(1, item.line - last)
            joined[-1] = Setup(previous.source + gap + item.source, previous.line)
        else:
            joined.append(item)
    return tuple(joined)


def _indent(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def _code_and_comment(line: str, prefix: str = "") -> tuple[str, str | None]:
    """A line split at a comment that ends it, outside strings and `«»`."""
    for comment in comments_in(prefix + line):
        if comment.kind == "line" and comment.start >= len(prefix):
            start = comment.start - len(prefix)
            return line[:start].rstrip(), line[start + 2:].strip()
    return line.rstrip(), None


def starts_sentence(code: str) -> bool:
    first = code.split(" ", 1)[0].rstrip(",")
    return first in SENTENCE_STARTS or bool(PART_LABEL.match(code))


# ---------------------------------------------------------------------------------------------
# Proofs.


@dataclass
class _Lines:
    lines: list[str]
    first: int  # the file's line number of lines[0], 1-based


def _left_of_later_row(source: _Lines, j: int, column: int) -> bool:
    """Whether a later row of the sentence at `column` is left of row `j`, which then continues
    the sentence rather than beginning its block, as `(a) for h` continuing a cited list above
    its `:=` row does (ArtaReader's `readScopedFn`: a block begins at the first row that may begin
    one with no later row of the sentence left of it)."""
    for line in source.lines[j + 1:]:
        stripped = line.strip()
        if not stripped or stripped.startswith("--"):
            continue
        if _indent(line) <= column:
            return False
        if _indent(line) < _indent(source.lines[j]):
            return True
    return False


def _skip_blank(source: _Lines, i: int) -> int:
    while i < len(source.lines) and not source.lines[i].strip():
        i += 1
    return i


def read_block(source: _Lines, i: int, column: int) -> tuple[tuple[ProofItem, ...], int]:
    """The sentences and comments from line `i` that stand at `column`, with their blocks; and
    the index of the first line after them."""
    items: list[ProofItem] = []
    while True:
        i = _skip_blank(source, i)
        if i >= len(source.lines) or _indent(source.lines[i]) < column:
            return tuple(items), i
        line = source.lines[i]
        stripped = line.strip()
        if _indent(line) > column:
            # Text deeper than the block that no sentence owns: keep it, as a sentence's would be.
            items.append(Sentence(stripped, None, None, source.first + i, (),
                                  (ProofLine(stripped, _indent(line), source.first + i),)))
            i += 1
            continue
        if stripped.startswith("--"):
            start, texts = i, []
            while i < len(source.lines) and source.lines[i].strip().startswith("--") \
                    and _indent(source.lines[i]) == column:
                texts.append(source.lines[i].strip()[2:].strip())
                i += 1
            text = " ".join(texts)
            items.append(Quote(text, text.startswith('"'), source.first + start))
            continue
        if stripped.startswith("/-"):
            start = i
            text, i, remaining = _docstring(source.lines, i, "/-")
            source = _Lines(remaining, source.first)
            items.append(Quote(text, False, source.first + start))
            continue
        sentence, i = _read_sentence(source, i, column)
        items.append(replace(sentence, heading=is_proof_heading(sentence.text)))


def _read_sentence(source: _Lines, i: int, column: int) -> tuple[Sentence, int]:
    start = i
    code, note = _code_and_comment(source.lines[i].strip())
    first = _proof_line(code, note, column, source.first + i)
    layout = [first]
    parts = [first.text]
    # The rows so far, `"\n".join(parts) + "\n"`, scanned as they are read.
    comments = growing_comments()
    comments.append(first.text + "\n")
    i += 1
    justification = first.justification
    block: tuple[ProofItem, ...] = ()
    while True:
        i = _skip_blank(source, i)
        if i >= len(source.lines):
            break
        line = source.lines[i]
        stripped = line.strip()
        if comments.open:
            # A comment may cross a physical row containing sentence words or `:=`.
            # Those characters remain prose until the already-open comment closes.
            prefix = "\n".join(parts) + "\n"
            more, comment = _code_and_comment(stripped, prefix)
            written = _proof_line(more, comment, _indent(line), source.first + i, prefix)
            layout.append(written)
            parts.append(written.text)
            comments.append(written.text + "\n")
            if written.justification is not None:
                justification = written.justification
            i += 1
            continue
        if _indent(line) <= column:
            break
        if stripped.startswith(":="):
            justification_column = _indent(line)
            justification, i = _read_justification(source, i)
            owner = next(k for k in range(len(layout) - 1, -1, -1) if layout[k].text)
            layout[owner] = replace(
                layout[owner], justification=justification,
                justification_indent=max(0, justification_column - layout[owner].column))
            continue
        if stripped.startswith("--") or starts_sentence(_code_and_comment(stripped)[0]):
            # A block under the sentence: it begins at its first sentence's column.
            j = i
            while j < len(source.lines) and (not source.lines[j].strip()
                                             or source.lines[j].strip().startswith("--")):
                j += 1
            if j < len(source.lines) and _indent(source.lines[j]) > column \
                    and starts_sentence(_code_and_comment(source.lines[j].strip())[0]) \
                    and not _left_of_later_row(source, j, column):
                block_column = min(_indent(source.lines[k]) for k in range(i, j + 1)
                                   if source.lines[k].strip())
                block, i = read_block(source, i, block_column)
                continue
            if stripped.startswith("--"):
                parts_note = stripped[2:].strip()
                note = f"{note}; {parts_note}" if note else parts_note
                layout.append(ProofLine("", _indent(line), source.first + i, parts_note))
                i += 1
                continue
        if stripped.startswith("/-"):
            start = i
            block_comment, i, remaining = _docstring(source.lines, i, "/-")
            source = _Lines(remaining, source.first)
            layout.append(ProofLine("", _indent(line), source.first + start, block_comment))
            continue
        more, comment = _code_and_comment(stripped)
        # The rows before give the brackets still open, as a record's `{ pair with` leaves
        # its fields' `:=` inside it.
        written = _proof_line(more, comment, _indent(line), source.first + i, "\n".join(parts) + "\n")
        layout.append(written)
        parts.append(written.text)
        comments.append(written.text + "\n")
        if written.justification is not None:
            justification = written.justification
        if comment and not note:
            note = comment
        i += 1
    text = " ".join(p for p in parts if p)
    return Sentence(text, note, justification, source.first + start, block, tuple(layout)), i


# Brackets, within which a `:=` or a `:` is a term's own: a structure's `{ x := 1 }`, a quoted
# sentence's `⟪Because p, q := j⟫`.
_OPENING: Final = "([{⟨⦃⟪"
_CLOSING: Final = ")]}⟩⦄⟫"


def _proof_line(code: str, note: str | None, column: int, line: int, prefix: str = "") -> ProofLine:
    inline = _inline_justification(code, prefix)
    if inline is None:
        return ProofLine(code, column, line, note)
    return ProofLine(code[:inline].rstrip(), column, line, note, code[inline:].strip())


def _inline_justification(text: str, prefix: str = "") -> int | None:
    """Where a justification written on its sentence's line begins, `p := j`: the first `:=`
    outside brackets, so that a structure's `{ x := 1 }` is not one. `prefix` is the sentence's
    rows before this one, whose comments and open brackets this row continues."""
    masked = without_comments(prefix + text)
    depth = sum(1 if c in _OPENING else -1 if c in _CLOSING else 0 for c in masked[:len(prefix)])
    for k, c in enumerate(masked[len(prefix):]):
        if c in _OPENING:
            depth += 1
        elif c in _CLOSING:
            depth -= 1
        elif c == ":" and depth == 0 and text.startswith(":=", k):
            return k
    return None


def _read_justification(source: _Lines, i: int) -> tuple[str, int]:
    """A justification from its `:=` line through the last line indented more deeply than it."""
    column = _indent(source.lines[i])
    lines = [source.lines[i]]
    i += 1
    while i < len(source.lines) and (not source.lines[i].strip() or _indent(source.lines[i]) > column):
        lines.append(source.lines[i])
        i += 1
    while lines and not lines[-1].strip():
        lines.pop()
    text = "\n".join(line[column:] if len(line) >= column else line.strip() for line in lines)
    return text, i


# ---------------------------------------------------------------------------------------------
# A file.


def _docstring(lines: list[str], i: int, opener: str) -> tuple[str, int, list[str]]:
    """Read a nested comment, retaining any following code in a new working line buffer.

    Physical line numbers stay unchanged. A suffix resumes at the comment's indentation,
    as Lean permits a declaration or sentence after its comment on the same line.
    """
    column = _indent(lines[i])
    depth = 1
    text_lines: list[str] = []
    line = lines[i].strip()[len(opener):]
    while True:
        for match in re.finditer(r"/-|-/", line):
            depth += 1 if match[0] == "/-" else -1
            if depth == 0:
                text_lines.append(line[:match.start()])
                text = "\n".join(text_lines).strip()
                suffix = line[match.end():].lstrip()
                if suffix:
                    remaining = lines[:i] + [" " * column + suffix] + lines[i + 1:]
                    return text, i, remaining
                return text, i + 1, lines
        text_lines.append(line)
        i += 1
        if i == len(lines):
            return "\n".join(text_lines).strip(), i, lines
        line = lines[i]


def _numbered_header(line: str) -> bool:
    match = _DECLARATION.match(line.lstrip())
    return match is not None and match.group(1) in HEADING_WORDS


@dataclass(frozen=True)
class _CommentLayout:
    code: tuple[str, ...]
    continuations: frozenset[int]

    @staticmethod
    def of(text: str) -> _CommentLayout:
        spans = comments_in(text)
        # Publication uses only Lean's byte-positioned leaves, converted to
        # character offsets. The preview has already refused ambiguous strings.
        mask = current_publication_mask()
        literals = literal_spans(text) if mask is None else mask.tokens
        continuations = _literal_continuations(text, spans, literals)
        return _CommentLayout(tuple(without_comments(text, spans).split("\n")), continuations)


def _literal_continuations(text: str, spans: tuple[Comment, ...],
                           literals: tuple[tuple[int, int], ...]) -> frozenset[int]:
    intervals = iter(sorted([(span.start, span.end) for span in spans if span.kind == "block"]
                            + list(literals)))
    interval = next(intervals, None)
    continuations: set[int] = set()
    offset = 0
    for index, line in enumerate(text.split("\n")):
        while interval is not None and interval[1] <= offset:
            interval = next(intervals, None)
        if interval is not None and interval[0] < offset < interval[1]:
            continuations.add(index)
        offset += len(line) + 1
    return frozenset(continuations)


def _declaration_end(lines: list[str], i: int, comments: _CommentLayout) -> int:
    """The next nonblank line at this declaration's indentation (or farther left)."""
    column = _indent(lines[i])
    j = i + 1
    while j < len(lines) and (not lines[j].strip() or _indent(lines[j]) > column
                              or lines[j].lstrip().startswith(")")
                              or re.match(r'^\s*\|(?![|>])', comments.code[j])
                              or j in comments.continuations
                              or (_numbered_header(lines[i]) and (comments.code[j].strip() == "Proof"
                                  or is_proof_heading(comments.code[j].strip())))):
        j += 1
    return j


def _setup_end(lines: list[str], i: int, comments: _CommentLayout) -> int:
    """Keep command continuations, without swallowing an indented scope's declarations."""
    end = _declaration_end(lines, i, comments)
    for j in range(i + 1, end):
        if j in comments.continuations:
            continue
        stripped = lines[j].strip()
        if (stripped.startswith(("--", "/-", "@[")) or _DECLARATION.match(stripped)
                or _SETUP_COMMAND.match(stripped) or starts_sentence(stripped)):
            return j
    return end


_REF: Final = re.compile(r"\bref\s+([^\s,\]]+)")


def _split_header(text: str, *, anonymous: bool = False) -> tuple[str, str, str, str] | None:
    """`name binders : statement` from a declaration's header, up to its `:=`: the colon that
    ends the binders is the first outside brackets."""
    code = without_comments(text)
    if anonymous:
        text, code = "_ " + text, "_ " + code
    depth = 0
    for i, c in enumerate(code):
        if c in _OPENING:
            depth += 1
        elif c in _CLOSING:
            depth -= 1
        elif c == ":" and depth == 0 and text[i + 1:i + 2] != "=":
            head = text[:i].strip()
            name = re.match(r"\S+", head)
            if name is None:
                return None
            binders = head[name.end():].strip()
            return name[0], binders, text[i + 1:].strip(), text[name.end():].lstrip(" ")
    return None


def is_proof_heading(text: str) -> bool:
    """A written proof-part heading, at the proof's outer level or, an induction's case, inside it."""
    return text.startswith(("Proof of ", "Proof that "))


def _code_column(line: str) -> int:
    """Column of the first code token on a comment-masked line (`2-concrete-syntax.md:100`)."""
    return len(line) - len(line.lstrip(" \t"))


def _strip_noted_justifications(masked_lines: Sequence[str]) -> tuple[list[str], frozenset[int]]:
    """Return `masked_lines` without noted-fact (`By …` / `Note …`) justifications, and the row
    indices belonging to those justifications, using the shared `_declaration_assign` rule."""
    kept: list[str] = [masked_lines[0]] if masked_lines else []
    just_rows: set[int] = set()
    noted_col: int | None = None
    in_just = False
    noted_prefix = ""
    for index in range(1, len(masked_lines)):
        code = masked_lines[index]
        stripped = code.strip()
        if not stripped:
            kept.append("")
            continue
        col = _code_column(code)
        if noted_col is not None and col <= noted_col:
            noted_col = None
            in_just = False
            noted_prefix = ""
        if noted_col is None:
            if re.match(r"^(?:By|Note)\b", stripped):
                noted_col = col
                inline = _statement_inline_justification(code, "", already_masked=True)
                if inline is not None:
                    kept.append(code[:inline].rstrip())
                    just_rows.add(index)
                    in_just = True
                else:
                    kept.append(code)
                    noted_prefix = code + "\n"
            else:
                kept.append(code)
            continue
        if in_just:
            kept.append("")
            just_rows.add(index)
            continue
        inline = _statement_inline_justification(code, noted_prefix, already_masked=True)
        if inline is not None:
            kept.append(code[:inline].rstrip())
            just_rows.add(index)
            in_just = True
        else:
            kept.append(code)
            noted_prefix += code + "\n"
    return kept, frozenset(just_rows)


def _body_start(lines: list[str], start: int, end: int) -> tuple[str, int, str] | None:
    """The header, following line, and comments after the written proof introducer."""
    masked = without_comments("\n".join(lines[start:end])).split("\n")
    numbered = _numbered_header(lines[start])
    header_code_lines, noted_just_rows = (
        _strip_noted_justifications(masked) if numbered else (masked, frozenset()))
    for k in range(start, end):
        idx = k - start
        code = masked[idx]
        if is_proof_heading(code.strip()) and numbered:
            header = "\n".join(lines[start:k]).strip()
            return header, k, ""
        proof_word = code.strip() == "Proof" and numbered
        proof_term = None if idx in noted_just_rows else re.search(r"(:=\s*by)\s*$", code)
        if proof_word or proof_term:
            last = [] if proof_word or proof_term is None else [lines[k][:proof_term.start()]]
            header = "\n".join(lines[start:k] + last).strip()
            # Statement-local lets can themselves use `:= by`; only the declaration's
            # assignment introduces its proof, not one inside a let, a noted fact, or a term proof.
            introducer_end = code.index("Proof") + len("Proof") if proof_word else (
                proof_term.end(1) if proof_term is not None else len(code))
            if proof_word:
                # A statement's noted fact carries its justification inline or on deeper lines,
                # `:= j`, as a proof's sentence does: not the declaration's assignment.
                assigned = _declaration_assign("\n".join(header_code_lines[:idx]), already_masked=True)
                return (header, k + 1, lines[k][introducer_end:]) if assigned is None else None
            assert proof_term is not None
            prefix_code = "\n".join(header_code_lines[:idx] + [code[:proof_term.start()]])
            assignment = _declaration_assign(prefix_code + "\n" + proof_term.group(1), already_masked=True)
            if assignment is not None:
                return (header, k + 1, lines[k][introducer_end:]) if assignment == len(prefix_code) + 1 else None
    return None


def _statement_region(source: str, statement: str, first_line: int) -> tuple[list[str], int]:
    """The statement's written rows with opening indentation restored, and its 1-based start line."""
    if not statement.strip():
        return [], first_line + 1
    first_nl = source.find("\n")
    search_from = first_nl + 1 if first_nl >= 0 else 0
    while True:
        start = source.find(statement, search_from)
        if start < 0:
            return statement.split("\n"), first_line + 1
        line_start = source.rfind("\n", 0, start) + 1
        leading = source[line_start:start]
        if not leading.strip():
            offset_lines = source.count("\n", 0, line_start)
            return (leading + statement).split("\n"), first_line + offset_lines
        search_from = start + 1


def _statement_inline_justification(text: str, prefix: str = "", *, already_masked: bool = False) -> int | None:
    """First top-level `:=` in `text` outside brackets, quotes and `let … := …` formula bindings."""
    found = _declaration_assign(prefix + text, after=len(prefix), already_masked=already_masked)
    return None if found is None else found - len(prefix)


def _read_inline_justification(source: _Lines, i: int, head: str, column: int) -> tuple[str, int]:
    """An inline justification `head` starting at `column` on row `i`, plus any following lines
    indented more deeply than `column`."""
    lines = [head]
    j = i + 1
    while j < len(source.lines) and (not source.lines[j].strip() or _indent(source.lines[j]) > column):
        lines.append(source.lines[j])
        j += 1
    while len(lines) > 1 and not lines[-1].strip():
        lines.pop()
    if len(lines) == 1:
        return head, i + 1
    tail = [row[column:] if len(row) >= column else row.strip() for row in lines[1:]]
    return "\n".join([head, *tail]), j


_NOTED_GUARD_TOKENS: Final = re.compile(
    r'"(?:\\.|[^"\\])*"|«[^»]*»|(?<![\w\'.])(?:let|have|letI|haveI|let_fun|suffices)(?![\w\'.])'
    r'|:=|[()[\]{}⟨⟩⦃⦄⟪⟫]'
)
_ASSIGN_GUARD_TOKENS: Final = re.compile(
    r'"(?:\\.|[^"\\])*"|«[^»]*»|:=|[()[\]{}⟨⟩⦃⦄⟪⟫]'
)
_STATEMENT_BINDING_KEYWORDS: Final = frozenset(("let", "have", "letI", "haveI", "let_fun", "suffices"))
_OTHER_BINDING_KEYWORD: Final = re.compile(r"(?<![\w'.])(?:have|letI|haveI|let_fun|suffices)(?![\w'.])")


def check_statement_assigns(source: str, line: int, *, standing: bool = False) -> None:
    """Refuse top-level `:=` in a non-noted statement or standing outside handled single-line `let`."""
    masked = without_comments(source)
    depth = 0
    for token in _ASSIGN_GUARD_TOKENS.finditer(masked):
        value = token[0]
        if value in _OPENING:
            depth += 1
        elif value in _CLOSING:
            depth = max(0, depth - 1)
        elif depth == 0 and value == ":=":
            assign_line = line + masked.count("\n", 0, token.start())
            if standing:
                raise UnsupportedStatement(
                    assign_line,
                    "assignment `:=` in standing preamble is not supported by scripts/render",
                )
            line_start = masked.rfind("\n", 0, token.start()) + 1
            line_end = masked.find("\n", token.end())
            before = masked[line_start:token.start()]
            after = masked[token.end():(len(masked) if line_end < 0 else line_end)]
            let_match = re.search(r"(?<![\w'.])let(?![\w'.])", before)
            if (let_match is None
                    or _OTHER_BINDING_KEYWORD.search(before[let_match.end():]) is not None
                    or re.match(r"\s*by\b", after) is not None):
                raise UnsupportedStatement(
                    assign_line,
                    "statement assignment `:=` outside single-line `let` or brackets is not supported by scripts/render",
                )


def _check_noted_sentence_supported(rows: Sequence[str], comments: _CommentLayout,
                                    first: int, end: int, base_line: int) -> None:
    """Refuse noted statement sentences outside the shapes scripts/render reads with certainty."""
    for k in range(first, end):
        code = comments.code[k]
        if code.strip() and _code_column(code) > _indent(rows[k]):
            raise UnsupportedStatement(
                base_line + k,
                "leading block comment in a noted statement sentence is not supported by scripts/render",
            )
    masked_joined = "\n".join(comments.code[k] for k in range(first, end))
    depth = 0
    has_justification = False
    for token in _NOTED_GUARD_TOKENS.finditer(masked_joined):
        value = token[0]
        if value in _OPENING:
            depth += 1
        elif value in _CLOSING:
            depth = max(0, depth - 1)
        elif depth == 0 and value == ":=":
            has_justification = True
            break
        elif depth == 0 and value in _STATEMENT_BINDING_KEYWORDS:
            kw_line = base_line + first + masked_joined.count("\n", 0, token.start())
            raise UnsupportedStatement(
                kw_line,
                f"formula-local `{value}` inside a noted statement sentence is not supported by scripts/render",
            )
    if not has_justification:
        raise UnsupportedStatement(
            base_line + first,
            "noted statement sentence without a justification is not supported by scripts/render",
        )


def _read_noted_sentence(rows: list[str], first_line: int) -> Sentence:
    """Read one layout-bounded noted-fact statement sentence with its justification attached."""
    source = _Lines(list(rows), first_line)
    layout: list[ProofLine] = []
    parts: list[str] = []
    comments = growing_comments()
    justification: str | None = None
    note: str | None = None
    i = 0
    while i < len(source.lines):
        if not source.lines[i].strip():
            i += 1
            continue
        if justification is not None:
            raise UnsupportedStatement(
                source.first + i,
                "comment or trailing code after noted statement justification is not supported by scripts/render",
            )
        line = source.lines[i]
        stripped = line.strip()
        prefix = ("\n".join(parts) + "\n") if parts else ""
        if comments.open:
            more, comment = _code_and_comment(stripped, prefix)
            inline = _statement_inline_justification(more, prefix)
            if inline is None:
                written = ProofLine(more, _indent(line), source.first + i, comment)
                next_i = i + 1
            else:
                just_text, next_i = _read_inline_justification(
                    source, i, more[inline:].strip(), _indent(line) + inline)
                written = ProofLine(more[:inline].rstrip(), _indent(line), source.first + i,
                                    comment, just_text)
            layout.append(written)
            parts.append(written.text)
            comments.append(written.text + "\n")
            if written.justification is not None:
                justification = written.justification
            i = next_i
            continue
        if i > 0 and stripped.startswith(":="):
            justification_column = _indent(line)
            justification, i = _read_justification(source, i)
            owner = next(k for k in range(len(layout) - 1, -1, -1) if layout[k].text)
            layout[owner] = replace(
                layout[owner], justification=justification,
                justification_indent=max(0, justification_column - layout[owner].column))
            continue
        if stripped.startswith("--"):
            parts_note = stripped[2:].strip()
            note = f"{note}; {parts_note}" if note else parts_note
            layout.append(ProofLine("", _indent(line), source.first + i, parts_note))
            i += 1
            continue
        if stripped.startswith("/-"):
            start = i
            block_comment, i, remaining = _docstring(source.lines, i, "/-")
            source = _Lines(remaining, source.first)
            layout.append(ProofLine("", _indent(line), source.first + start, block_comment))
            continue
        more, comment = _code_and_comment(stripped)
        inline = _statement_inline_justification(more, prefix)
        if inline is None:
            written = ProofLine(more, _indent(line), source.first + i, comment)
            next_i = i + 1
        else:
            just_text, next_i = _read_inline_justification(
                source, i, more[inline:].strip(), _indent(line) + inline)
            written = ProofLine(more[:inline].rstrip(), _indent(line), source.first + i,
                                comment, just_text)
        layout.append(written)
        parts.append(written.text)
        comments.append(written.text + "\n")
        if written.justification is not None:
            justification = written.justification
        if comment and not note:
            note = comment
        i = next_i
    text = " ".join(p for p in parts if p)
    return Sentence(text, note, justification, first_line, (), tuple(layout))


def _line_offset(source: str, line_number: int) -> int | None:
    """Character offset of 1-based `line_number` in `source`, or `None` if out of range."""
    if line_number < 1:
        return None
    offset = 0
    for _ in range(line_number - 1):
        nl = source.find("\n", offset)
        if nl < 0:
            return None
        offset = nl + 1
    return offset


def _statement_comment_layout(region_text: str, base_line: int) -> _CommentLayout:
    """Comment mask and multiline continuations for a statement slice starting at `base_line`."""
    spans = comments_in(region_text)
    mask = current_publication_mask()
    if mask is None:
        literals = literal_spans(region_text)
    else:
        base_offset = _line_offset(mask.source, base_line)
        end_offset = base_offset + len(region_text) if base_offset is not None else -1
        if base_offset is not None and mask.source[base_offset:end_offset] == region_text:
            literals = tuple(
                (max(0, a - base_offset), min(len(region_text), b - base_offset))
                for a, b in mask.tokens if b > base_offset and a < end_offset
            )
        else:
            literals = literal_spans(region_text)
    continuations = _literal_continuations(region_text, spans, literals)
    return _CommentLayout(tuple(without_comments(region_text, spans).split("\n")), continuations)


def statement_sentences(source: str, statement: str, first_line: int) -> tuple[StatementItem, ...]:
    """Split an Arta statement into its laid-out sentences, keeping aligned `such that` clauses
    within their structure sentence and attaching justifications only to noted facts."""
    rows, base_line = _statement_region(source, statement, first_line)
    if not any(row.strip() for row in rows):
        return ()
    comments = _statement_comment_layout("\n".join(rows), base_line)
    items: list[StatementItem] = []
    i = 0
    while i < len(rows):
        while i < len(rows) and not rows[i].strip():
            i += 1
        if i >= len(rows):
            break
        line = rows[i]
        stripped = line.strip()
        if stripped.startswith("--"):
            comment_col = _indent(line)
            start, texts = i, []
            while i < len(rows) and rows[i].strip().startswith("--") and _indent(rows[i]) == comment_col:
                texts.append(rows[i].strip()[2:].strip())
                i += 1
            text = " ".join(texts)
            items.append(Quote(text, text.startswith('"'), base_line + start))
            continue
        if stripped.startswith(("/--", "/-!")) or (
                stripped.startswith("/-") and not comments.code[i].strip()):
            opener = "/--" if stripped.startswith("/--") else "/-!" if stripped.startswith("/-!") else "/-"
            start = i
            text, next_i, remaining = _docstring(rows, i, opener)
            items.append(Quote(text, False, base_line + start))
            if remaining is not rows:
                rows = remaining
                comments = _statement_comment_layout("\n".join(rows), base_line)
            i = next_i
            continue
        first = i
        sent_col = _code_column(comments.code[first]) if comments.code[first].strip() else _indent(line)
        first_code = comments.code[first].lstrip()
        is_structure = bool(re.match(r"^(?:A|An)\s+(?!is\b)", first_code))
        is_noted = bool(re.match(r"^(?:By|Note)\b", first_code))
        last_code = first
        j = first + 1
        while j < len(rows):
            if not rows[j].strip():
                j += 1
                continue
            if j not in comments.continuations and rows[j].lstrip().startswith(("/--", "/-!")):
                break
            code = comments.code[j]
            if not code.strip():
                # Ordinary comment-only lines play no part in layout (2-concrete-syntax.md:99-100).
                j += 1
                continue
            if j in comments.continuations:
                last_code = j
                j += 1
                continue
            col = _code_column(code)
            if col > sent_col:
                last_code = j
                j += 1
                continue
            if col == sent_col and is_structure and re.match(r"^such\s+that(?:\s|$)", code.lstrip()):
                last_code = j
                j += 1
                continue
            break
        sent_end = last_code + 1
        while sent_end < j and sent_end in comments.continuations:
            sent_end += 1
        sentence_rows = rows[first:sent_end]
        if is_noted:
            _check_noted_sentence_supported(rows, comments, first, sent_end, base_line)
            items.append(_read_noted_sentence(sentence_rows, base_line + first))
        else:
            if re.match(r"^(?:such\s+that|together\s+with|where)\b", first_code):
                raise UnsupportedStatement(
                    base_line + first,
                    f"standalone `{first_code.split()[0]}` clause in statement is not supported by scripts/render",
                )
            sentence_text = "\n".join(sentence_rows)
            check_statement_assigns(sentence_text, base_line + first)
            items.append(StatementSentence(sentence_text, base_line + first))
        i = sent_end
    return tuple(items)


_HEADER_TOKENS: Final = re.compile(
    r'"(?:\\.|[^"\\])*"|«[^»]*»|(?<![\w\'.])let(?![\w\'.])|:=|[()[\]{}⟨⟩⦃⦄⟪⟫]|(?m:^[ \t]*\|(?![|>]))')


def _declaration_assign(text: str, *, equations: bool = False, after: int = 0,
                        already_masked: bool = False) -> int | None:
    """The first top-level `:=` at or after `after`, excluding brackets, quotes, and formula-local
    `let … := …` bindings; optionally the first equation `|` when recovering the header of a
    declaration with no assignment."""
    masked = text if already_masked else without_comments(text)
    depth = 0
    lets = 0
    for token in _HEADER_TOKENS.finditer(masked):
        value = token[0]
        if value in _OPENING:
            depth += 1
        elif value in _CLOSING:
            depth -= 1
        elif depth == 0 and value == "let":
            lets += 1
        elif equations and depth == 0 and value.lstrip().startswith("|") and token.start() >= after:
            return token.start()
        elif depth == 0 and value == ":=":
            if lets:
                lets -= 1
            elif token.start() >= after:
                return token.start()
    return None


_ATTRIBUTE_TOKENS: Final = re.compile(
    r'(?<![\w\'])r(?P<hashes>#*)"|"(?:\\.|[^"\\])*"|«[^»]*»|\'(?:\\.|[^\'\\])\'|'
    r'--[^\n]*|/-|[\[\]"«]', re.DOTALL)


_ATTRIBUTE_COMMENTS: Final = re.compile(r"/-|-/")


@dataclass
class _AttributeScanner:
    """Resume at each new row, retaining nesting and unfinished lexical tokens."""
    depth: int = 0
    comment_depth: int = 0
    closing: str | None = None
    escaped: bool = False
    raw: bool = False

    def end(self, source: str) -> int | None:
        index = 0
        while index < len(source):
            if self.comment_depth:
                delimiter = _ATTRIBUTE_COMMENTS.search(source, index)
                if delimiter is None:
                    return None
                self.comment_depth += 1 if delimiter[0] == "/-" else -1
                index = delimiter.end()
            elif self.closing is not None:
                if self.closing == '"' and not self.raw:
                    # Ordinary strings may continue across rows, including an escape.
                    char = source[index]
                    if self.escaped:
                        self.escaped = False
                    elif char == "\\":
                        self.escaped = True
                    elif char == '"':
                        self.closing = None
                    index += 1
                else:
                    end = source.find(self.closing, index)
                    if end < 0:
                        return None
                    index = end + len(self.closing)
                    self.closing = None
            else:
                token = _ATTRIBUTE_TOKENS.search(source, index)
                if token is None:
                    return None
                index = token.end()
                if token.group("hashes") is not None:
                    self.closing = '"' + token.group("hashes")
                    self.raw = True
                elif token[0] == "/-":
                    self.comment_depth = 1
                elif token[0] in ('"', '«'):
                    self.closing = '"' if token[0] == '"' else '»'
                    self.raw = False
                elif token[0] == "[":
                    self.depth += 1
                elif token[0] == "]":
                    self.depth -= 1
                    if self.depth == 0:
                        return index
        return None


def _attribute_end(source: str) -> int | None:
    """End of one attribute, or None if it is unfinished."""
    return _AttributeScanner().end(source)


# Incomplete ordinary attributes in editor buffers must not hide an entire file.
_INCOMPLETE_ATTRIBUTE_ROWS: Final = 32


def _unattached_attributes(source: str, line: int) -> Setup | OptOut:
    # A failed declaration classification must not turn its waiver into hidden setup.
    return OptOut(source, line, "waiver") if WAIVER.search(source) else Setup(source, line)


def read_document(text: str, *, read_options: OptionReader = text_option_settings,
                  tokens: tuple[tuple[int, int], ...] | None = None) -> Document:
    if tokens is not None and current_publication_mask() is None:
        with publication_comments(PublicationMask.of(text, tokens)):
            return _read_document(text, read_options=read_options, tokens=tokens)
    return _read_document(text, read_options=read_options, tokens=tokens)


def _read_document(text: str, *, read_options: OptionReader,
                   tokens: tuple[tuple[int, int], ...] | None) -> Document:
    lines = text.split("\n")
    original_lines = lines
    comments = _CommentLayout.of(text)
    items: list[DocumentItem] = []
    namespace: str | None = None
    doc: str | None = None
    attributes = ""
    attribute_line = 0
    i = 0
    while i < len(lines):
        line = lines[i]
        stripped = line.strip()
        if not stripped:
            i += 1
            continue
        # A comment between a docstring/attribute and a declaration must not vanish or
        # move across that attribute. Flush the pending prefix before showing it.
        if stripped.startswith(("--", "/-")) and not stripped.startswith("/--"):
            if doc is not None:
                items.append(Prose(doc))
                doc = None
            if attributes:
                items.append(_unattached_attributes(attributes, attribute_line))
                attributes = ""
            first = i
            quiet = stripped.startswith("--")
            if quiet:
                texts = []
                while i < len(lines) and lines[i].strip().startswith("--"):
                    texts.append(lines[i].strip()[2:].lstrip())
                    i += 1
                prose = "\n".join(texts)
            else:
                prose, i, lines = _docstring(lines, i, "/-!" if stripped.startswith("/-!") else "/-")
            # Only setup comes before a file's header: its imports, in a file that has them first.
            if _LICENSE_HEADER.match(prose) and all(isinstance(item, Setup) for item in items):
                items.append(Setup("\n".join(original_lines[first:i]).rstrip(), first + 1))
            else:
                items.append(Prose(prose, quiet=quiet))
            continue
        if stripped.startswith("/--"):
            if doc is not None:
                items.append(Prose(doc))
            if attributes:
                items.append(_unattached_attributes(attributes, attribute_line))
                attributes = ""
            doc, i, lines = _docstring(lines, i, "/--")
            continue
        while stripped.startswith("@["):
            # An attribute list, which may run over several lines and may precede the
            # declaration on its own line.
            if not attributes:
                attribute_line = i + 1
            first = i
            scanner = _AttributeScanner()
            rows = [stripped]
            close = scanner.end(stripped)
            while close is None and i + 1 < len(lines):
                i += 1
                row = "\n" + lines[i]
                close = scanner.end(row)
                rows.append(row)
            if close is None:
                if any(WAIVER.search(row) for row in rows):
                    raise ParseError(f"unterminated attribute at line {attribute_line}")
                # Scan to EOF to detect a waiver, but fold only a bounded prefix.
                limit = min(first + _INCOMPLETE_ATTRIBUTE_ROWS, len(lines))
                i = next((row for row in range(first + 1, limit)
                          if _DECLARATION.match(lines[row].strip())), limit) - 1
                stripped = "".join(rows[:i - first + 1])
                close = len(stripped)
            else:
                offset = sum(map(len, rows[:-1]))
                stripped = "".join(rows)
                close += offset
            attributes += ("\n" if attributes else "") + stripped[:close]
            stripped = stripped[close:].strip()
        if not stripped:
            i += 1
            continue
        if stripped.startswith("#guard_msgs") and stripped.endswith(" in"):
            # The following declaration is the test command's argument, often
            # deliberately invalid. Keep that whole command in Lean setup.
            first = _skip_blank_list(lines, i + 1, len(lines))
            end = _declaration_end(lines, first, comments) if first < len(lines) else first
            if doc is not None:
                items.append(Prose(doc))
            if attributes:
                items.append(_unattached_attributes(attributes, attribute_line))
            items.append(Setup("\n".join(lines[i:end]).rstrip(), i + 1))
            doc, attributes, i = None, "", end
            continue
        match = _DECLARATION.match(stripped)
        if match:
            setup = Setup(attributes, attribute_line) if attributes else None
            written_keyword = match.group(1)
            # The declaration may follow the final row of a multiline attribute.
            # Read its header from the suffix, retaining physical source line numbers.
            declaration_lines = lines if lines[i].strip() == stripped else (
                lines[:i] + [" " * _indent(line) + stripped] + lines[i + 1:])
            end = _declaration_end(declaration_lines, i, comments)
            # Preserve verbatim comments unless this row still contains an attribute tail.
            source_row = declaration_lines[i] if lines[i].strip() != stripped else original_lines[i]
            source = "\n".join([source_row, *original_lines[i + 1:end]]).rstrip()
            declaration = without_comments("\n".join(declaration_lines[i:end])).lstrip()
            if written_keyword in HEADING_WORDS and ADAPTOR.match(declaration[match.end():]):
                if attributes:
                    items.append(_unattached_attributes(attributes, attribute_line))
                items.append(Adaptor(source, i + 1))
                doc, attributes, i = None, "", end
                continue
            keyword = written_keyword.lower()
            rest = stripped[match.end():].strip()
            numbered = re.match(rf"({BOOK_NUMBER})\s+", rest) if written_keyword in HEADING_WORDS else None
            if numbered:
                rest = rest[numbered.end():]
            name = rest.split(" ", 1)[0] if keyword != "example" else ""
            ref_match = _REF.search(attributes)
            ref = numbered[1] if numbered else ref_match.group(1) if ref_match else None
            # ArtaReader 2 headings have no colon at declaration level. The legacy numbered
            # form still has one; keep its existing reader and proof layout unchanged.
            heading_line = rest.split("\n", 1)[0]
            heading_name = re.match(r"(?:«[^»]+»|[^\s(]+)", heading_line)
            after_name = rest[heading_name.end():] if heading_name else rest
            body = _body_start(declaration_lines, i, end) if written_keyword in HEADING_WORDS else None
            header_end = (body[1] if is_proof_heading(lines[body[1]].strip()) else body[1] - 1) if body is not None else end
            header_source = "\n".join(lines[i + 1:header_end]).strip()
            signature_source = after_name + "\n" + header_source
            signature = _split_header(signature_source, anonymous=True)
            legacy = False
            if signature is not None:
                try:
                    parse_declaration_binders(signature[1])
                    legacy = True
                except ParseError:
                    pass
            c2 = written_keyword in HEADING_WORDS and not legacy
            if c2:
                if body is None:
                    decl_col = _indent(declaration_lines[i])
                    for k in range(i + 1, end):
                        if k in comments.continuations:
                            continue
                        row_code = comments.code[k]
                        row_stripped = row_code.strip()
                        if _code_column(row_code) <= decl_col and (
                                row_stripped == "Proof" or is_proof_heading(row_stripped)):
                            check_statement_assigns("\n".join(declaration_lines[i + 1:k]), i + 2)
                            raise UnsupportedStatement(
                                k + 1,
                                "unexpected statement construct prevented splitting `Proof` section",
                            )
                title = after_name.strip()
                # A citation may stand on the next line and belongs to the heading.
                citation = re.match(r"^\(cited:[^\n]+\)\s*", header_source)
                if citation:
                    title += (" " if title else "") + citation[0].strip()
                    header_source = header_source[citation.end():].lstrip()
                first = body[1] if body is not None else end
                proof_lines = lines[first:end]
                blank = _skip_blank_list(proof_lines, 0, len(proof_lines))
                proof_lines = proof_lines[blank:]
                c2_proof: tuple[ProofItem, ...] | None = None
                if proof_lines:
                    c2_proof, _ = read_block(_Lines(proof_lines, first + blank + 1), 0,
                                          _indent(proof_lines[0]))
                items.append(Result(keyword, heading_name[0] if heading_name else name, ref, doc,
                                    "", header_source, c2_proof, source, i + 1, setup,
                                    arta=True, title=title))
                doc, attributes, i = None, "", end
                continue
            body = _body_start(declaration_lines, i, end) if keyword in ("theorem", "lemma", "example") else None
            if body is not None:
                header, first, opening = body
                while header.startswith("@["):
                    attribute_end = _attribute_end(header)
                    if attribute_end is None:
                        raise ParseError(f"unterminated attribute at line {attribute_line}")
                    header = header[attribute_end:].lstrip()
                keyword_match = _DECLARATION.match(header)
                header = header[keyword_match.end():].strip() if keyword_match else header
                if numbered:
                    header = header[numbered.end():]
                split = _split_header(header, anonymous=keyword == "example")
                proof_lines = lines[first:end]
                if opening.strip():
                    # Comments after `by`/`Proof` belong to the proof, including a block
                    # continuing onto later rows. Keep their original line number.
                    masked_proof = without_comments(opening + "\n" + "\n".join(proof_lines)).split("\n")
                    column = next((_indent(line) for line in masked_proof if line.strip()), 0)
                    proof_lines = [" " * column + opening.lstrip()] + proof_lines
                    first -= 1
                blank = _skip_blank_list(proof_lines, 0, len(proof_lines))
                proof_lines = proof_lines[blank:]
                first += blank
                proof: tuple[ProofItem, ...] | None = None
                if split is not None and proof_lines and (
                        starts_sentence(proof_lines[0].strip())
                        or proof_lines[0].strip().startswith(("--", "/-"))):
                    proof, _ = read_block(_Lines(proof_lines, first + 1), 0, _indent(proof_lines[0]))
                if split is not None:
                    _, binders, statement, declaration = split
                    items.append(Result(keyword, name, ref, doc, binders, statement, proof,
                                        source, i + 1, setup, declaration))
                else:
                    items.append(Other(keyword, name, doc, source, i + 1, setup))
            else:
                # A proof's layout does not decide whether its declaration is visible.
                # Term proofs and same-row tactics have no ArtaReader proof sentences,
                # but retain the same header as a multiline `:= by` declaration.
                declaration_source = "\n".join(declaration_lines[i:end]).strip()
                assignment = _declaration_assign(declaration_source)
                if assignment is None:
                    assignment = _declaration_assign(declaration_source, equations=True)
                header = declaration_source[:assignment].strip() if assignment is not None else ""
                keyword_match = _DECLARATION.match(header)
                header = header[keyword_match.end():].strip() if keyword_match else header
                if numbered:
                    header = header[numbered.end():]
                split = _split_header(header, anonymous=keyword == "example") if keyword in ("theorem", "lemma", "example") else None
                if split is not None:
                    _, binders, statement, declaration = split
                    items.append(Result(keyword, name, ref, doc, binders, statement, None,
                                        source, i + 1, setup, declaration))
                else:
                    items.append(Other(keyword, name, doc, source, i + 1, setup))
            doc, attributes = None, ""
            i = end
            continue
        if stripped.startswith("namespace ") and namespace is None:
            namespace = stripped.split()[1]
        if doc is not None:
            items.append(Prose(doc))
        if attributes:
            items.append(_unattached_attributes(attributes, attribute_line))
        if stripped.startswith("Throughout,"):
            end = _declaration_end(lines, i, comments)
            items.append(Standing("\n".join(lines[i:end]).rstrip(), i + 1))
            i = end
        elif starts_sentence(stripped):
            # ArtaReader context declarations such as `Throughout, V is a vector space
            # over F` are part of the written mathematics, even outside a theorem.
            items.append(Prose(stripped, from_comment=False))
            i += 1
        else:
            end = max(_setup_end(lines, i, comments), _option_value_end(comments.code, i))
            items.extend(split_opt_outs("\n".join(lines[i:end]).rstrip(), i + 1, read_options))
            i = end
        doc, attributes = None, ""
    if doc is not None:
        items.append(Prose(doc))
    if attributes:
        items.append(_unattached_attributes(attributes, attribute_line))
    return Document(namespace, tuple(items))


def _skip_blank_list(lines: list[str], i: int, end: int) -> int:
    while i < end and not lines[i].strip():
        i += 1
    return i
