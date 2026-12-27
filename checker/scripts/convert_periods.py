"""Repository-only text period remover (left out of v0.4.2's CLI: it can alter a number).

This is the repository's own tool, not a command for external authors, who have
`arta-lean convert-periods` (`scripts/period_conversion.py`), which reads the book with Lean. Its output is
trusted only where `migrate_repo_periods.py` has compared every removal with v0.4.1's
reading. Three books are known in which it removes a decimal point without a flag, because
it reads text and does not parse Lean.

Runs statically without Lean under `python3 -I`, reusing `scripts/render/source_comments.py`
and `scripts/period_rewriter.py`.
"""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import period_rewriter, publish
from scripts.period_rewriter import (
    ApplyStats,
    ConflictError,
    DotEdit,
    NormalizedSource,
    PlannedOutput,
    SentenceRegion,
)
from scripts.render import source_comments


USAGE_LINE = (
    "python3 -m scripts.convert_periods "
    "[--mode auto | --mode book | --mode manuscript | --mode engine] "
    "[--apply] SRC OUT"
)
VALID_MODES = ("auto", "book", "manuscript", "engine")
EXIT_OK = 0
EXIT_USAGE = 2
EXIT_IO_OR_CONFLICT = 3
EXIT_UNCERTAIN = 4

HEADING_WORDS = (
    "Theorem",
    "Lemma",
    "Proposition",
    "Corollary",
    "Example",
    "Exercise",
    "Conjecture",
    "Definition",
)
ASSUMPTION_TEXT = (
    "The command assumes that the book does not use a heading word ("
    + ", ".join(f"`{word}`" for word in HEADING_WORDS)
    + ") as a Lean identifier at the start of a line. "
    "In such a book it can remove a period that is not a sentence's."
)
RESULT_WORDS = HEADING_WORDS[:-1]
_HEADING_WORD_RE = re.compile(
    r"^(Theorem|Lemma|Proposition|Corollary|Example|Exercise|Conjecture|Definition)\b"
)
_THROUGHOUT_RE = re.compile(r"^Throughout\s*,")
_ADAPTOR_REST_RE = re.compile(
    r"^\d+(?:\.\d+)?(?:\([a-z]+\))?\s+of\s+\S+\s+is\s+proved\s+by\b"
)
_ADAPTOR_FULL_RE = re.compile(
    r"^(?:Theorem|Lemma|Proposition|Corollary|Example|Exercise|Conjecture)\s+"
    r"\d+(?:\.\d+)?(?:\([a-z]+\))?\s+of\s+(\S+)\s+is\s+proved\s+by\s+(.+)$"
)
_ADAPTOR_NUMBERED_REF_RE = re.compile(
    r"^(?:Theorem|Lemma|Proposition|Corollary|Example|Exercise|Conjecture)\s+"
    r"\d+\.\d+(?:\([a-z]+\))?$"
)
_BOOK_NUMBER_RE = re.compile(r"^\d+\.\d+(?:\([a-z]+\))?$")
_LEAN_BINDER_GROUP_RE = re.compile(
    r"^\(\s*[A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*\s+:\s+\S"
)
_HEADING_OR_THROUGHOUT_RE = re.compile(
    r"(?:(?:Theorem|Lemma|Proposition|Corollary|Example|Exercise|Conjecture|Definition)\b|Throughout\s*,)"
)
_IN_WRAPPER_STARTER_RE = re.compile(
    r"^(?:(?:local|scoped)\s+)?(?:open|set_option|attribute|variable|universe|include|omit|notation|macro|syntax|elab)\b"
)
_NON_WRAPPER_CMD_RE = re.compile(
    r"^(?:import|namespace|section|end|arta_book|arta_chunk|compass_book|"
    r"Proof|Theorem|Lemma|Proposition|Corollary|Example|Exercise|Conjecture|Definition|"
    r"Throughout\s*,|def|theorem|lemma|structure|inductive|class|instance|axiom|opaque|abbrev|"
    r"example|deriving|mutual)\b"
)
_TRAILING_IN_RE = re.compile(r"(?:^|\s)in$")
_BARE_MODIFIER_WORDS = frozenset({"private", "protected", "noncomputable", "local", "scoped"})
_TRAILING_ATTR_OR_MOD_RE = re.compile(
    r"(?:^|[ \t]+)(?:@\[[^\]]*\]|private|protected|noncomputable|local|scoped)$"
)
_UNIV_PARAMS_RE = re.compile(r"^[A-Za-z_][\w']*(?:(?:\s*,\s*|\s+)[A-Za-z_][\w']*)*$")
_FORBIDDEN_IDENT_CHARS = frozenset("()[]{}.,;:=<>+-*/\\|&^%$#@~`\" \t\r\n⟨⟩⦃⦄⟪⟫⌊⌈⌋⌉‹›")


def _strip_leading_attributes(text: str) -> str:
    lead = text
    while lead.startswith("@["):
        close_idx = _scan_balanced_group(lead, 1)
        if close_idx is None:
            break
        lead = lead[close_idx:].lstrip(" \t")
    return lead


def _is_lean_ident(tok: str) -> bool:
    """Return True iff `tok` is a dot-separated Lean identifier without brackets or universe params."""
    if not tok or tok.startswith(".") or tok.endswith(".") or ".." in tok:
        return False
    for part in tok.split("."):
        if not part or part[0].isdigit():
            return False
        if any(ch in _FORBIDDEN_IDENT_CHARS for ch in part):
            return False
    return True


def _validate_adaptor_group(grp: Sequence[_LineInfo], *, period_free: bool) -> bool:
    """Validate full adaptor syntax `resultWord sourceNumber of ident is proved by provingReference`."""
    joined = " ".join(ln.stripped for ln in grp if ln.stripped)
    if not joined:
        return False
    body = joined
    if not period_free and body.endswith("."):
        body = body[:-1].rstrip(" \t")
    m = _ADAPTOR_FULL_RE.fullmatch(body)
    if m is None:
        return False
    source_tok = m.group(1)
    ref_str = m.group(2).strip(" \t")
    if not _is_lean_ident(source_tok):
        return False
    if _ADAPTOR_NUMBERED_REF_RE.fullmatch(ref_str) is not None:
        return True
    return _is_lean_ident(ref_str)


def _has_preceding_in_wrapper_starter(lines: Sequence[_LineInfo], end_idx: int) -> bool:
    """Walk upward from `end_idx` across lines independently of indentation to locate a `... in` wrapper opener."""
    k = end_idx
    while k >= 0:
        ln = lines[k]
        if not ln.stripped:
            k -= 1
            continue
        lead = _strip_leading_attributes(ln.stripped)
        if _IN_WRAPPER_STARTER_RE.match(lead):
            return True
        if k < end_idx:
            if _NON_WRAPPER_CMD_RE.match(lead):
                return False
            if lead.startswith("#") or lead.endswith("."):
                return False
        k -= 1
    return False


def _has_same_line_prefix(
    stripped: str,
    *,
    lines: Sequence[_LineInfo] | None = None,
    idx: int | None = None,
) -> bool:
    """Detect same-line attribute, modifier, macro, or `... in` (including multi-line split) prefixing a heading or `Throughout,`."""
    if _HEADING_WORD_RE.match(stripped) or _THROUGHOUT_RE.match(stripped):
        return False
    for match in _HEADING_OR_THROUGHOUT_RE.finditer(stripped):
        start = match.start()
        if start == 0:
            return False
        prev_ch = stripped[start - 1]
        if prev_ch not in (" ", "\t", "]"):
            continue
        prefix = stripped[:start].rstrip(" \t")
        if not prefix:
            continue
        stripped_mod = False
        cur = prefix
        while cur:
            m_tail = _TRAILING_ATTR_OR_MOD_RE.search(cur)
            if m_tail is None:
                break
            stripped_mod = True
            cur = cur[:m_tail.start()].rstrip(" \t")
        if not cur:
            if stripped_mod:
                return True
            continue
        if cur.startswith("#"):
            return True
        if cur == "in":
            return True
        if _TRAILING_IN_RE.search(cur):
            lead = _strip_leading_attributes(cur)
            if _IN_WRAPPER_STARTER_RE.match(lead):
                return True
            if lines is not None and idx is not None and _has_preceding_in_wrapper_starter(lines, idx):
                return True
    return False
_SAME_LINE_OPENER_RE = re.compile(
    r"[ \t]+(?:"
    r"Let\b|Suppose\b|Then\b|Under\b|By\b|Note[ \t]+that\b|Define\b|Throughout,"
    r"|Proof\b|Theorem\b|Lemma\b|Proposition\b|Corollary\b|Example\b|Exercise\b|Conjecture\b|Definition\b"
    r")"
)
_LEAN_PREAMBLE_RE = re.compile(
    r"^(?:import|namespace|section|end|open|variable|universe|def|theorem|lemma|"
    r"structure|inductive|class|instance|axiom|opaque|abbrev|set_option|attribute|"
    r"macro|elab|syntax|declare_syntax_cat)\b"
)
_ARTA_IMPORT_RE = re.compile(r"^import\s+ArtaReader(?:\.|\b)")
_ARTA_BOOK_RE = re.compile(r"^(?:arta_book|arta_chunk)\b")
_ENGINE_BOOK_RE = re.compile(r"^compass_book\b")
_SUCH_THAT_RE = re.compile(r"^such\s+that\b")
_STRUCTURE_HEAD_RE = re.compile(r"^(?:A|An)\s+(?!is\b).+?\bis\s+(?:a|an)\b")
_IFF_RE = re.compile(r"\b(?:iff|if\s+and\s+only\s+if)\b")
_NOTED_OPEN_RE = re.compile(r"^(?:By\b|Note\s+that\b)")


def _is_structure_head(first_stripped: str) -> bool:
    """Match Arta.Structures.structureSentence (`A/An <noun> is a/an <carrier>...`), never `A ... iff`."""
    return bool(_STRUCTURE_HEAD_RE.match(first_stripped)) and not bool(_IFF_RE.search(first_stripped))
_SKIP_DIR_NAMES = frozenset({".git", ".lake"})
_OPEN_BRACKETS = frozenset("([{⟨⦃⟪⌊⌈‹")
_CLOSE_BRACKETS = frozenset(")]}⟩⦄⟫⌋⌉›")


@dataclass(frozen=True)
class Flag:
    """One reported line-level uncertainty where no edit was made."""

    file: str
    line: int
    reason: str
    scope: str  # "sentence", "block", or "file"

    def format(self) -> str:
        return f"{self.file}:{self.line}: {self.reason}"


@dataclass(frozen=True)
class FilePlan:
    """Analysis result for one file."""

    file: str
    mode: str
    original_bytes: bytes
    rewritten_bytes: bytes
    regions: tuple[SentenceRegion, ...]
    edits: tuple[DotEdit, ...]
    flags: tuple[Flag, ...]
    file_uncertain: bool


@dataclass(frozen=True)
class _LineInfo:
    index: int
    line_no: int
    start: int
    end: int
    raw_line: str
    masked_line: str
    stripped: str
    first_col: int | None
    last_code_char: int | None
    begins_doc_comment: bool


@dataclass(frozen=True)
class _MaskedReading:
    masked: str
    doc_comment_lines: frozenset[int]


def _lex_error_line(error: Exception) -> int:
    match = re.search(r"at line (\d+)", str(error))
    return int(match.group(1)) if match else 1


def _is_doc_comment(source: str, comment: source_comments.Comment) -> bool:
    if comment.kind != "block":
        return False
    if comment.end - comment.start < 4:
        return False
    if source.startswith("/--/", comment.start):
        return False
    return source.startswith("/--", comment.start) or source.startswith("/-!", comment.start)


def _doc_opener_lines(
    source: str,
    comments: Sequence[source_comments.Comment],
    excluded_ranges: Sequence[tuple[int, int]] = (),
) -> frozenset[int]:
    lines: set[int] = set()
    for comment in comments:
        if not _is_doc_comment(source, comment):
            continue
        if any(start <= comment.start < end for start, end in excluded_ranges):
            continue
        # A doc comment begins a line if only whitespace precedes it on its opening line.
        line_start = source.rfind("\n", 0, comment.start) + 1
        if source[line_start:comment.start].strip(" \t") == "":
            lines.add(source.count("\n", 0, comment.start) + 1)
    return frozenset(lines)


def _outer_quoted_regions(
    source: str,
    literals_interp: Sequence[tuple[int, int]],
) -> tuple[tuple[int, int], ...]:
    """Whole outer double-quoted string spans under the interpolated reading."""
    regions: list[tuple[int, int]] = []
    covered_until = 0
    for start, _end in literals_interp:
        if start < covered_until:
            continue
        if source[start:start + 1] == '"':
            _, outer_end, _ = source_comments._scan(source, holes=True, string_start=start)
            regions.append((start, outer_end))
            covered_until = outer_end
    return tuple(regions)


def _merge_intervals(intervals: Sequence[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    if not intervals:
        return ()
    ordered = sorted(intervals)
    merged: list[tuple[int, int]] = [ordered[0]]
    for start, end in ordered[1:]:
        prev_start, prev_end = merged[-1]
        if start <= prev_end:
            merged[-1] = (prev_start, max(prev_end, end))
        else:
            merged.append((start, end))
    return tuple(merged)


def _mask_comments_and_literals_with_tokens(
    source: str,
    comments: Sequence[source_comments.Comment],
    literals: Sequence[tuple[int, int]],
) -> str:
    """Replace comments with spaces and masked literals with non-whitespace token placeholders.

    Preserves exact character offsets and newlines while keeping quoted identifiers (`«…»`) and
    literals visible as tokens so adjacent qualifier dots (e.g. `Nat.«zero»`) are never misread as
    trailing statement periods.
    """
    merged_literals = _merge_intervals(literals)
    spans: list[tuple[int, int, str]] = [(s, e, "literal") for s, e in merged_literals]
    for comment in comments:
        # Comments inside an outer quoted string span are already covered as part of that literal.
        if any(ls <= comment.start and comment.end <= le for ls, le in merged_literals):
            continue
        spans.append((comment.start, comment.end, "comment"))
    spans.sort(key=lambda item: (item[0], item[1]))

    pieces: list[str] = []
    cursor = 0
    for start, end, kind in spans:
        if end <= cursor:
            continue
        if start < cursor:
            start = cursor
        if start > cursor:
            pieces.append(source[cursor:start])
        seg = source[start:end]
        if kind == "comment":
            pieces.append("".join("\n" if ch == "\n" else " " for ch in seg))
        else:
            token = "_" if source[start:start + 1] == "«" else "□"
            if "\n" not in seg:
                pieces.append(token * len(seg))
            else:
                first_nl = seg.index("\n")
                last_nl = seg.rindex("\n")
                head = token * first_nl
                middle = "".join("\n" if ch == "\n" else " " for ch in seg[first_nl:last_nl + 1])
                tail_len = len(seg) - (last_nl + 1)
                tail = (" " * (tail_len - 1) + token) if tail_len > 0 else ""
                pieces.append(head + middle + tail)
        cursor = end
    if cursor < len(source):
        pieces.append(source[cursor:])
    return "".join(pieces)


def _scan_both_readings(text: str, file: str) -> tuple[_MaskedReading, _MaskedReading] | Flag:
    """Reuse `source_comments` under both non-interpolated and interpolated string readings.

    Runs the public strict check (`mask_comments_and_literals(..., strict=True)`) first,
    then protects whole quoted regions across both readings while retaining a token
    placeholder for every masked literal.
    """
    try:
        source_comments.mask_comments_and_literals(text, strict=True)
        comments_plain, _, literals_plain = source_comments._scan(text, strict=True, holes=False)
        comments_interp, _, literals_interp = source_comments._scan(text, strict=True, holes=True)
    except source_comments.LexError as exc:
        return Flag(file=file, line=_lex_error_line(exc), reason=str(exc), scope="file")

    masked_plain = _mask_comments_and_literals_with_tokens(text, comments_plain, literals_plain)
    doc_plain = _doc_opener_lines(text, comments_plain)

    outer_quoted = _outer_quoted_regions(text, literals_interp)
    interp_literals = _merge_intervals((*literals_interp, *outer_quoted))
    masked_interp = _mask_comments_and_literals_with_tokens(text, comments_interp, interp_literals)
    doc_interp = _doc_opener_lines(text, comments_interp, excluded_ranges=outer_quoted)

    assert len(masked_plain) == len(text)
    assert len(masked_interp) == len(text)

    return (
        _MaskedReading(masked=masked_plain, doc_comment_lines=doc_plain),
        _MaskedReading(masked=masked_interp, doc_comment_lines=doc_interp),
    )


def _build_lines(text: str, reading: _MaskedReading) -> list[_LineInfo]:
    lines: list[_LineInfo] = []
    masked = reading.masked
    pos = 0
    n = len(text)
    idx = 0
    while True:
        nl = text.find("\n", pos)
        end = n if nl < 0 else nl
        raw_line = text[pos:end]
        masked_line = masked[pos:end]
        stripped = masked_line.strip(" \t")
        if stripped:
            first_col = len(masked_line) - len(masked_line.lstrip(" \t"))
            last_code_char = pos + len(masked_line.rstrip(" \t")) - 1
        else:
            first_col = None
            last_code_char = None
        line_no = idx + 1
        lines.append(
            _LineInfo(
                index=idx,
                line_no=line_no,
                start=pos,
                end=end,
                raw_line=raw_line,
                masked_line=masked_line,
                stripped=stripped,
                first_col=first_col,
                last_code_char=last_code_char,
                begins_doc_comment=line_no in reading.doc_comment_lines,
            )
        )
        if nl < 0:
            break
        pos = nl + 1
        idx += 1
    return lines


def _resolve_mode(lines: Sequence[_LineInfo], requested: str, file: str) -> str | Flag:
    if requested != "auto":
        return requested
    has_arta_import = False
    has_arta_book = False
    has_engine_book = False
    has_lean_preamble = False
    has_proof_line = False
    first_code: _LineInfo | None = None
    first_heading_like: _LineInfo | None = None

    for ln in lines:
        if not ln.stripped:
            continue
        if first_code is None:
            first_code = ln
        if ln.first_col == 0:
            s = ln.stripped
            if _ARTA_IMPORT_RE.match(s):
                has_arta_import = True
            if _ARTA_BOOK_RE.match(s):
                has_arta_book = True
            if _ENGINE_BOOK_RE.match(s):
                has_engine_book = True
            if _LEAN_PREAMBLE_RE.match(s):
                has_lean_preamble = True
            if s == "Proof" or s.startswith("Proof of "):
                has_proof_line = True
            if first_heading_like is None and (
                _HEADING_WORD_RE.match(s)
                or _THROUGHOUT_RE.match(s)
                or _has_same_line_prefix(s, lines=lines, idx=ln.index)
            ):
                first_heading_like = ln
        elif first_heading_like is None:
            s = ln.stripped
            if _has_same_line_prefix(s, lines=lines, idx=ln.index):
                first_heading_like = ln
            elif (
                _HEADING_WORD_RE.match(s) or _THROUGHOUT_RE.match(s)
            ) and _preceding_wrapper_reason(lines, ln.index) is not None:
                first_heading_like = ln

    if has_arta_import or has_arta_book:
        return "book"
    if has_engine_book:
        if has_proof_line or file.endswith(".lean"):
            return "book"
        return "engine"
    if (
        first_code is not None
        and first_code.first_col == 0
        and _HEADING_WORD_RE.match(first_code.stripped)
        and has_proof_line
        and not has_lean_preamble
    ):
        return "manuscript"
    if first_heading_like is None:
        return "skip"
    return Flag(
        file=file,
        line=first_heading_like.line_no,
        reason=(
            "ambiguous --mode auto: file contains heading-like lines without "
            "unambiguous book, manuscript, or engine markers"
        ),
        scope="file",
    )


def _check_mixed_tabs_and_spaces(block_lines: Sequence[_LineInfo]) -> int | None:
    """Return 1-based line number of offending line if tabs and spaces mix across a block."""
    saw_space = False
    first_tab_line: int | None = None
    for ln in block_lines:
        if ln.first_col is None or ln.first_col == 0:
            continue
        prefix = ln.raw_line[:ln.first_col]
        has_tab = "\t" in prefix
        has_space = " " in prefix
        if has_tab and has_space:
            return ln.line_no
        if has_tab and first_tab_line is None:
            first_tab_line = ln.line_no
        if has_space:
            saw_space = True
    if saw_space and first_tab_line is not None:
        return first_tab_line
    return None


def _scan_balanced_group(rest: str, start: int) -> int | None:
    """Scan one balanced `(`, `{`, or `[` delimiter group starting at `start` using a stack."""
    matching_close = {"(": ")", "{": "}", "[": "]"}
    closers = frozenset(")]}")
    if start >= len(rest) or rest[start] not in matching_close:
        return None
    stack: list[str] = [matching_close[rest[start]]]
    i = start + 1
    n = len(rest)
    while i < n and stack:
        c = rest[i]
        if c in matching_close:
            stack.append(matching_close[c])
        elif c in closers:
            if c != stack[-1]:
                return None
            stack.pop()
        i += 1
    if stack:
        return None
    return i


def _split_top_level_header_chunks(rest: str) -> tuple[list[str] | None, bool]:
    """Split header text after keyword into top-level tokens and balanced delimiter groups.

    Returns `(chunks, has_top_level_lean_sig)` where `chunks is None` on any unmatched,
    mismatched, or stray delimiter. Validates attached `.{...}` universe
    lists with the same delimiter stack and guarantees strict forward progress on every step.
    """
    openers = frozenset("({[")
    closers = frozenset(")]}")
    chunks: list[str] = []
    i = 0
    n = len(rest)
    has_sig_colon = False
    while i < n:
        while i < n and rest[i] in " \t":
            i += 1
        if i >= n:
            break
        prev_i = i
        ch = rest[i]
        if ch in closers:
            return None, False
        if ch in openers:
            end_g = _scan_balanced_group(rest, i)
            if end_g is None:
                return None, False
            chunks.append(rest[i:end_g])
            i = end_g
        else:
            start = i
            while i < n and rest[i] not in " \t()[]{}":
                i += 1
            # Allow Lean universe params `.{u, v}` attached directly to an identifier,
            # validated with the same delimiter stack and identifier list grammar.
            if i < n and rest[i] == "{" and i > start and rest[i - 1] == ".":
                end_b = _scan_balanced_group(rest, i)
                if end_b is None:
                    return None, False
                if end_b < n and rest[end_b] not in " \t":
                    return None, False
                inner_u = rest[i + 1:end_b - 1].strip(" \t")
                if not _UNIV_PARAMS_RE.fullmatch(inner_u):
                    return None, False
                i = end_b
            # Attach an immediate part suffix `(b)` or `(ii)` to a book number `1.28(b)`.
            if i < n and rest[i] == "(" and re.fullmatch(r"\d+\.\d+", rest[start:i]):
                end_p = _scan_balanced_group(rest, i)
                if end_p is None:
                    return None, False
                inner_p = rest[i + 1:end_p - 1]
                if re.fullmatch(r"[a-z]+", inner_p) and (end_p == n or rest[end_p] in " \t"):
                    i = end_p
            if i <= prev_i:
                return None, False
            tok = rest[start:i]
            if tok in (":", ":="):
                has_sig_colon = True
            chunks.append(tok)
    return chunks, has_sig_colon


def _classify_header_line(
    keyword: str,
    stripped: str,
    first_body_stripped: str | None,
) -> str:
    """Classify a column-0 heading opener line.

    Returns one of: `"adaptor"`, `"arta_heading"`, `"lean_signature"`, `"uncertain"`.
    """
    rest = stripped[len(keyword):].strip(" \t")
    if not rest:
        return "uncertain"
    if keyword != "Definition" and _ADAPTOR_REST_RE.match(rest):
        return "adaptor"

    chunks, has_sig_colon = _split_top_level_header_chunks(rest)
    if chunks is None:
        return "uncertain"

    body_is_lean_sig = first_body_stripped is not None and (
        first_body_stripped.startswith(":")
        or first_body_stripped.startswith(":=")
        or first_body_stripped.startswith("where")
        or first_body_stripped.startswith("|")
    )

    if has_sig_colon:
        return "lean_signature"

    idx = 0
    if idx + 1 < len(chunks) and _BOOK_NUMBER_RE.match(chunks[idx]):
        idx += 1
    if idx >= len(chunks):
        return "uncertain"
    decl_id = chunks[idx]
    if decl_id.startswith(("(", "{", "[")):
        return "uncertain"
    idx += 1

    trailing = chunks[idx:]
    if not trailing:
        return "lean_signature" if body_is_lean_sig else "arta_heading"

    # Any `{...}` or `[...]` binder group at depth 0 belongs to a Lean signature, not an Arta heading.
    if any(tok.startswith(("{", "[")) for tok in trailing):
        return "lean_signature" if body_is_lean_sig else "uncertain"

    title_count = 0
    cited_count = 0
    for tok in trailing:
        if not (tok.startswith("(") and tok.endswith(")")):
            return "lean_signature" if body_is_lean_sig else "uncertain"
        inner = tok[1:-1].strip(" \t")
        if inner.startswith("cited:"):
            cited_count += 1
            if cited_count > 1:
                return "uncertain"
        elif _LEAN_BINDER_GROUP_RE.match(tok):
            return "lean_signature" if body_is_lean_sig else "uncertain"
        else:
            title_count += 1
            if title_count > 1:
                return "uncertain"

    if body_is_lean_sig:
        return "lean_signature"
    return "arta_heading"


def _has_same_line_multi_sentence(stmt_lines: Sequence[_LineInfo]) -> int | None:
    """Return 1-based line number if a period separates two sentences on one line at depth 0."""
    depth = 0
    for ln in stmt_lines:
        s = ln.masked_line
        n = len(s)
        for i, ch in enumerate(s):
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif ch == "." and depth == 0:
                if _SAME_LINE_OPENER_RE.match(s, i + 1):
                    return ln.line_no
    return None


def _has_ambiguous_inline_assign(stmt_lines: Sequence[_LineInfo]) -> int | None:
    """Return 1-based line number if a noted fact has an inline `:=` outside a `let ... :=` formula."""
    depth = 0
    for ln in stmt_lines:
        s = ln.masked_line
        n = len(s)
        i = 0
        while i < n:
            ch = s[i]
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
            elif ch == ":" and i + 1 < n and s[i + 1] == "=" and depth == 0:
                before = s[:i]
                # A `let <binder> :=` formula binding inside the noted formula is safe only when
                # no period precedes `:=` and `let` introduces the binding on the same line.
                if re.search(r"\.\s*$", before) or not re.search(r"\blet\b[^;.]*$", before):
                    return ln.line_no
                i += 2
                continue
            i += 1
    return None


def _classify_sentence_kind(
    heading_kind: str,
    first_stripped: str,
    is_last: bool,
) -> str:
    if first_stripped.startswith("Let "):
        return "let"
    if first_stripped.startswith("Suppose ") or first_stripped == "Suppose":
        return "suppose"
    if _NOTED_OPEN_RE.match(first_stripped):
        return "noted"
    if heading_kind == "Definition":
        if _is_structure_head(first_stripped):
            return "structure"
        return "definition"
    if first_stripped.startswith("Then, under "):
        return "convention_conclusion"
    if first_stripped.startswith("Under "):
        return "convention_conclusion" if is_last else "unknown"
    if first_stripped.startswith(("Then ", "Then\t")) or first_stripped == "Then":
        return "conclusion"
    return "conclusion" if is_last else "unknown"


def _analyze_sentence_group(
    *,
    file: str,
    norm: NormalizedSource,
    masked: str,
    grp: Sequence[_LineInfo],
    open_col: int,
    kind: str,
    layout_stop_char: int,
    period_free: bool = False,
) -> tuple[SentenceRegion | None, DotEdit | None, Flag | None]:
    stmt_lines = list(grp)
    if kind == "noted":
        # Split off a deeper-line justification beginning with `:=`.
        for j in range(1, len(grp)):
            col_j = grp[j].first_col
            if col_j is not None and col_j > open_col and grp[j].stripped.startswith(":="):
                stmt_lines = list(grp[:j])
                break
        ambig_line = _has_ambiguous_inline_assign(stmt_lines)
        if ambig_line is not None:
            return (
                None,
                None,
                Flag(file=file, line=ambig_line, reason="ambiguous inline ':=' in noted fact", scope="sentence"),
            )

    multi_line = _has_same_line_multi_sentence(stmt_lines)
    if multi_line is not None:
        return (
            None,
            None,
            Flag(file=file, line=multi_line, reason="same-line multi-sentence period", scope="sentence"),
        )

    last_stmt = stmt_lines[-1]
    last_char = last_stmt.last_code_char
    if period_free:
        if last_char is None:
            return (
                None,
                None,
                Flag(file=file, line=last_stmt.line_no, reason="empty statement sentence", scope="sentence"),
            )
        if masked[last_char] == ".":
            return (
                None,
                None,
                Flag(file=file, line=last_stmt.line_no, reason="residual trailing statement period", scope="sentence"),
            )
        start_char = grp[0].start + (grp[0].first_col or 0)
        end_char = (grp[-1].last_code_char + 1) if grp[-1].last_code_char is not None else grp[-1].end
        code_end_char = last_char + 1
        region = SentenceRegion(
            file=file,
            kind=kind,
            open_col=open_col,
            start_byte=norm.char_to_raw_byte[start_char],
            end_byte=norm.char_to_raw_byte[end_char],
            code_end_byte=norm.char_to_raw_byte[code_end_char],
            layout_stop_byte=norm.char_to_raw_byte[layout_stop_char],
            dot_offset=None,
            line=grp[0].line_no,
        )
        return region, None, None

    dot_char = last_char
    if dot_char is None or masked[dot_char] != ".":
        return (
            None,
            None,
            Flag(
                file=file,
                line=last_stmt.line_no,
                reason="statement sentence is missing its trailing period",
                scope="sentence",
            ),
        )

    before_dot = last_stmt.masked_line[:dot_char - last_stmt.start].rstrip(" \t")
    if before_dot.endswith("."):
        return (
            None,
            None,
            Flag(
                file=file,
                line=last_stmt.line_no,
                reason="multiple trailing periods",
                scope="sentence",
            ),
        )

    start_char = grp[0].start + (grp[0].first_col or 0)
    end_char = (grp[-1].last_code_char + 1) if grp[-1].last_code_char is not None else grp[-1].end
    code_end_char = dot_char + 1

    start_byte = norm.char_to_raw_byte[start_char]
    end_byte = norm.char_to_raw_byte[end_char]
    code_end_byte = norm.char_to_raw_byte[code_end_char]
    layout_stop_byte = norm.char_to_raw_byte[layout_stop_char]
    dot_offset = norm.char_to_raw_byte[dot_char]

    region = SentenceRegion(
        file=file,
        kind=kind,
        open_col=open_col,
        start_byte=start_byte,
        end_byte=end_byte,
        code_end_byte=code_end_byte,
        layout_stop_byte=layout_stop_byte,
        dot_offset=dot_offset,
        line=grp[0].line_no,
    )
    edit = DotEdit(
        file=file,
        kind=kind,
        start_byte=start_byte,
        end_byte=end_byte,
        dot_offset=dot_offset,
        line=last_stmt.line_no,
    )
    return region, edit, None


def _collect_indented_body(lines: Sequence[_LineInfo], start_idx: int) -> tuple[list[_LineInfo], int]:
    """Collect indented non-empty code lines after `start_idx` until col-0, doc comment, or EOF."""
    body: list[_LineInfo] = []
    i = start_idx + 1
    n = len(lines)
    while i < n:
        ln = lines[i]
        if ln.begins_doc_comment:
            break
        if ln.stripped:
            if ln.first_col == 0:
                break
            body.append(ln)
        i += 1
    return body, i


def _preceding_wrapper_reason(lines: Sequence[_LineInfo], idx: int) -> str | None:
    """Detect preceding macro (`#...`), `... in` modifier (across lines/indents/trivia), or bare modifier."""
    j = idx - 1
    while j >= 0:
        ln = lines[j]
        if not ln.stripped:
            j -= 1
            continue
        # Separate-line attributes (`@[junk_condition]`, `@[junk_ok "..."]`) at any indent are allowed; scan above them.
        if (
            ln.stripped.startswith("@[")
            and ln.stripped.endswith("]")
            and not _TRAILING_IN_RE.search(ln.stripped)
        ):
            j -= 1
            continue
        last_line = ln
        if last_line.stripped == "in":
            return "heading wrapped by preceding 'in' modifier"
        if _TRAILING_IN_RE.search(last_line.stripped) and _has_preceding_in_wrapper_starter(lines, j):
            return "heading wrapped by preceding 'in' modifier"
        if last_line.stripped.startswith("#"):
            return "heading wrapped by preceding macro command"
        if last_line.stripped in _BARE_MODIFIER_WORDS:
            return "heading wrapped by preceding modifier keyword"

        # Multi-line attribute (`@[\n  ...\n]`) ending at `j`: step above its opening `@[` line.
        if (
            last_line.stripped.endswith("]")
            and not _TRAILING_IN_RE.search(last_line.stripped)
            and last_line.stripped.count("]") > last_line.stripped.count("[")
        ):
            attr_j = j - 1
            found_attr = False
            while attr_j >= 0:
                if not lines[attr_j].stripped:
                    attr_j -= 1
                    continue
                if lines[attr_j].stripped.startswith("@["):
                    j = attr_j - 1
                    found_attr = True
                    break
                if _NON_WRAPPER_CMD_RE.match(lines[attr_j].stripped):
                    break
                attr_j -= 1
            if found_attr:
                continue
            return None

        # Multi-line `#macro\n  arg` ending at `j`: walk up across indented continuations.
        start_j = j
        while start_j > 0 and (not lines[start_j].stripped or lines[start_j].first_col != 0):
            if lines[start_j].stripped.startswith("#"):
                return "heading wrapped by preceding macro command"
            start_j -= 1
        if lines[start_j].stripped.startswith("#"):
            return "heading wrapped by preceding macro command"
        return None
    return None


def _analyze_reading(
    *,
    file: str,
    norm: NormalizedSource,
    reading: _MaskedReading,
    requested_mode: str,
    period_free: bool = False,
) -> tuple[str, tuple[SentenceRegion, ...], tuple[DotEdit, ...], tuple[Flag, ...], bool]:
    lines = _build_lines(norm.text, reading)
    mode_or_flag = _resolve_mode(lines, requested_mode, file)
    if isinstance(mode_or_flag, Flag):
        return requested_mode, (), (), (mode_or_flag,), True
    mode = mode_or_flag
    if mode == "skip":
        return mode, (), (), (), False

    regions: list[SentenceRegion] = []
    edits: list[DotEdit] = []
    flags: list[Flag] = []
    n = len(lines)
    i = 0

    while i < n:
        ln = lines[i]
        if not ln.stripped:
            i += 1
            continue

        # In manuscript mode, stop completely at the first column-0 `Proof` or `Proof of ...`.
        if mode == "manuscript" and ln.first_col == 0 and (
            ln.stripped == "Proof" or ln.stripped.startswith("Proof of ")
        ):
            break

        # Skip proof bodies in book mode cleanly without touching any proof line.
        if mode == "book" and ln.first_col == 0 and (
            ln.stripped == "Proof" or ln.stripped.startswith("Proof of ")
        ):
            _, i = _collect_indented_body(lines, i)
            continue

        # Indented heading-like line outside any handled block (e.g. `open Foo in\n  Theorem ...`
        # or `open\n  Nat in Throughout, ...`).
        if ln.first_col != 0:
            if _has_same_line_prefix(ln.stripped, lines=lines, idx=i):
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason="heading preceded on the same line by attribute, modifier, macro, or 'in'",
                        scope="block",
                    )
                )
            elif _HEADING_WORD_RE.match(ln.stripped) or _THROUGHOUT_RE.match(ln.stripped):
                wrapper = _preceding_wrapper_reason(lines, i)
                if wrapper is not None:
                    flags.append(Flag(file=file, line=ln.line_no, reason=wrapper, scope="block"))
            i += 1
            continue

        s = ln.stripped

        # Same-line attribute, modifier, macro, or `... in` before a heading keyword or `Throughout,`.
        if _has_same_line_prefix(s, lines=lines, idx=i):
            flags.append(
                Flag(
                    file=file,
                    line=ln.line_no,
                    reason="heading preceded on the same line by attribute, modifier, macro, or 'in'",
                    scope="block",
                )
            )
            _, i = _collect_indented_body(lines, i)
            continue

        # `Throughout, ...` standing assumption / identification / application.
        if _THROUGHOUT_RE.match(s):
            if mode == "manuscript":
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason="unexpected Throughout directive in manuscript mode",
                        scope="block",
                    )
                )
                _, i = _collect_indented_body(lines, i)
                continue
            body, next_i = _collect_indented_body(lines, i)
            wrapper = _preceding_wrapper_reason(lines, i)
            if wrapper is not None:
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason=wrapper.replace("heading", "directive"),
                        scope="block",
                    )
                )
                i = next_i
                continue
            grp = [ln, *body]
            tab_line = _check_mixed_tabs_and_spaces(grp)
            if tab_line is not None:
                flags.append(
                    Flag(
                        file=file,
                        line=tab_line,
                        reason="mixed tabs and spaces obscure relative columns",
                        scope="block",
                    )
                )
                i = next_i
                continue
            if re.match(r"^Throughout,\s+let\b", s):
                kind = "engine_throughout" if mode == "engine" else "standing"
            elif re.match(r"^Throughout,\s+suppose\b", s):
                if mode == "engine":
                    flags.append(
                        Flag(
                            file=file,
                            line=ln.line_no,
                            reason="unsupported Throughout form in engine mode",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue
                kind = "standing"
            elif re.match(r"^Throughout,\s+we\s+think\s+of\b", s):
                if mode == "engine":
                    flags.append(
                        Flag(
                            file=file,
                            line=ln.line_no,
                            reason="unsupported Throughout form in engine mode",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue
                kind = "identification"
            elif re.match(r"^Throughout,\s+we\s+apply\b", s):
                if mode == "engine":
                    flags.append(
                        Flag(
                            file=file,
                            line=ln.line_no,
                            reason="unsupported Throughout form in engine mode",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue
                kind = "application"
            else:
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason="unrecognized Throughout directive form",
                        scope="block",
                    )
                )
                i = next_i
                continue
            stop_char = lines[next_i].start if next_i < n else len(norm.text)
            reg, ed, fl = _analyze_sentence_group(
                file=file,
                norm=norm,
                masked=reading.masked,
                grp=grp,
                open_col=0,
                kind=kind,
                layout_stop_char=stop_char,
                period_free=period_free,
            )
            if fl is not None:
                flags.append(fl)
            elif reg is not None:
                regions.append(reg)
                if ed is not None:
                    edits.append(ed)
            i = next_i
            continue

        # Heading (`Theorem`, `Lemma`, ..., `Definition`) or adaptor line.
        m_head = _HEADING_WORD_RE.match(s)
        if m_head is not None:
            keyword = m_head.group(1)
            body, next_i = _collect_indented_body(lines, i)

            if mode == "engine" and keyword not in ("Theorem", "Conjecture"):
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason=f"unsupported {keyword} heading in engine mode",
                        scope="block",
                    )
                )
                i = next_i
                continue

            wrapper = _preceding_wrapper_reason(lines, i)
            if wrapper is not None:
                flags.append(Flag(file=file, line=ln.line_no, reason=wrapper, scope="block"))
                i = next_i
                continue

            first_body_str = body[0].stripped if body else None
            hdr_kind = _classify_header_line(keyword, s, first_body_str)

            if hdr_kind == "lean_signature":
                i = next_i
                continue
            if hdr_kind == "uncertain":
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason="uncertain heading vs ordinary Lean signature",
                        scope="block",
                    )
                )
                i = next_i
                continue
            if hdr_kind == "adaptor":
                if mode == "engine":
                    flags.append(
                        Flag(
                            file=file,
                            line=ln.line_no,
                            reason="unsupported adaptor line in engine mode",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue
                grp = [ln, *body]
                tab_line = _check_mixed_tabs_and_spaces(grp)
                if tab_line is not None:
                    flags.append(
                        Flag(
                            file=file,
                            line=tab_line,
                            reason="mixed tabs and spaces obscure relative columns",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue
                if not _validate_adaptor_group(grp, period_free=period_free):
                    flags.append(
                        Flag(
                            file=file,
                            line=ln.line_no,
                            reason="unsupported or malformed adaptor reference",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue
                stop_char = lines[next_i].start if next_i < n else len(norm.text)
                reg, ed, fl = _analyze_sentence_group(
                    file=file,
                    norm=norm,
                    masked=reading.masked,
                    grp=grp,
                    open_col=0,
                    kind="adaptor",
                    layout_stop_char=stop_char,
                    period_free=period_free,
                )
                if fl is not None:
                    flags.append(fl)
                elif reg is not None:
                    regions.append(reg)
                    if ed is not None:
                        edits.append(ed)
                i = next_i
                continue

            # Regular Arta heading (`Theorem`, ..., `Definition`): check block indentation & body.
            tab_line = _check_mixed_tabs_and_spaces([ln, *body])
            if tab_line is not None:
                flags.append(
                    Flag(
                        file=file,
                        line=tab_line,
                        reason="mixed tabs and spaces obscure relative columns",
                        scope="block",
                    )
                )
                i = next_i
                continue

            if not body:
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason="heading has no indented statement body",
                        scope="block",
                    )
                )
                i = next_i
                continue

            # Optional standalone `(cited: Source, Item)` on the first indented line.
            stmt_body = body
            if stmt_body and stmt_body[0].stripped.startswith("(cited:") and stmt_body[0].stripped.endswith(")"):
                stmt_body = stmt_body[1:]
                if not stmt_body:
                    flags.append(
                        Flag(
                            file=file,
                            line=ln.line_no,
                            reason="cited heading has no statement sentences",
                            scope="block",
                        )
                    )
                    i = next_i
                    continue

            body_col = stmt_body[0].first_col
            assert body_col is not None
            dedent_line = next(
                (bl.line_no for bl in stmt_body[1:] if bl.first_col is not None and bl.first_col < body_col),
                None,
            )
            if dedent_line is not None:
                flags.append(
                    Flag(
                        file=file,
                        line=dedent_line,
                        reason="unexpected dedent inside heading body",
                        scope="block",
                    )
                )
                i = next_i
                continue

            # Group body lines into sentences by layout (+ aligned `such that` for Definition structures).
            groups: list[list[_LineInfo]] = [[stmt_body[0]]]
            for bl in stmt_body[1:]:
                assert bl.first_col is not None
                if bl.first_col > body_col:
                    groups[-1].append(bl)
                elif (
                    keyword == "Definition"
                    and _SUCH_THAT_RE.match(bl.stripped)
                    and _is_structure_head(groups[-1][0].stripped)
                ):
                    groups[-1].append(bl)
                else:
                    groups.append([bl])

            block_stop_char = lines[next_i].start if next_i < n else len(norm.text)
            for g_idx, grp in enumerate(groups):
                is_last = g_idx == len(groups) - 1
                next_stop_char = groups[g_idx + 1][0].start if not is_last else block_stop_char
                sent_kind = _classify_sentence_kind(keyword, grp[0].stripped, is_last)
                if sent_kind == "unknown":
                    flags.append(
                        Flag(
                            file=file,
                            line=grp[0].line_no,
                            reason="unrecognized non-final sentence opener in heading",
                            scope="sentence",
                        )
                    )
                    continue
                if mode == "engine":
                    if is_last and not (grp[0].stripped.startswith("Then ") or grp[0].stripped == "Then"):
                        flags.append(
                            Flag(
                                file=file,
                                line=grp[0].line_no,
                                reason="unsupported heading conclusion in engine mode",
                                scope="sentence",
                            )
                        )
                        continue
                    if not is_last and sent_kind not in ("let", "suppose"):
                        flags.append(
                            Flag(
                                file=file,
                                line=grp[0].line_no,
                                reason="unsupported heading clause in engine mode",
                                scope="sentence",
                            )
                        )
                        continue
                    sent_kind = "engine_conclusion" if is_last else "engine_clause"
                reg, ed, fl = _analyze_sentence_group(
                    file=file,
                    norm=norm,
                    masked=reading.masked,
                    grp=grp,
                    open_col=body_col,
                    kind=sent_kind,
                    layout_stop_char=next_stop_char,
                    period_free=period_free,
                )
                if fl is not None:
                    flags.append(fl)
                elif reg is not None:
                    regions.append(reg)
                    if ed is not None:
                        edits.append(ed)
            i = next_i
            continue

        # In engine mode, flag unsupported non-heading commands that carry indented bodies.
        if mode == "engine":
            body, next_i = _collect_indented_body(lines, i)
            if body:
                flags.append(
                    Flag(
                        file=file,
                        line=ln.line_no,
                        reason="unsupported chapter command with a body in engine mode",
                        scope="block",
                    )
                )
            i = next_i
            continue

        i += 1

    return mode, tuple(regions), tuple(edits), tuple(flags), False


def analyze_bytes(raw: bytes, *, file: str, mode: str = "auto") -> FilePlan:
    """Analyze one file's raw bytes conservatively without executing Lean."""
    if mode not in VALID_MODES:
        raise ValueError(f"invalid mode {mode!r}; expected one of {', '.join(VALID_MODES)}")
    try:
        norm = period_rewriter.normalize_bytes(raw)
    except ConflictError as exc:
        flag = Flag(file=file, line=1, reason=str(exc), scope="file")
        return FilePlan(
            file=file,
            mode=mode,
            original_bytes=raw,
            rewritten_bytes=raw,
            regions=(),
            edits=(),
            flags=(flag,),
            file_uncertain=True,
        )

    readings = _scan_both_readings(norm.text, file)
    if isinstance(readings, Flag):
        return FilePlan(
            file=file,
            mode=mode,
            original_bytes=raw,
            rewritten_bytes=raw,
            regions=(),
            edits=(),
            flags=(readings,),
            file_uncertain=True,
        )

    plain_reading, interp_reading = readings
    res_plain = _analyze_reading(file=file, norm=norm, reading=plain_reading, requested_mode=mode)
    res_interp = _analyze_reading(file=file, norm=norm, reading=interp_reading, requested_mode=mode)

    if res_plain != res_interp:
        # Readings disagreed on mode, candidate boundaries, edits, or flags:
        # fail closed for the whole file and leave it completely unchanged.
        candidate_lines: list[int] = []
        for items in (res_plain[1], res_interp[1], res_plain[2], res_interp[2], res_plain[3], res_interp[3]):
            for item in items:
                candidate_lines.append(item.line)
        diff_line = min(candidate_lines) if candidate_lines else 1
        flag = Flag(
            file=file,
            line=diff_line,
            reason="ambiguous string literal reading changes candidate boundaries or edits",
            scope="file",
        )
        return FilePlan(
            file=file,
            mode=mode,
            original_bytes=raw,
            rewritten_bytes=raw,
            regions=(),
            edits=(),
            flags=(flag,),
            file_uncertain=True,
        )

    resolved_mode, regions, edits, flags, file_uncertain = res_plain
    if file_uncertain:
        return FilePlan(
            file=file,
            mode=resolved_mode,
            original_bytes=raw,
            rewritten_bytes=raw,
            regions=(),
            edits=(),
            flags=flags,
            file_uncertain=True,
        )

    rewritten = period_rewriter.rewrite(raw, edits)
    period_rewriter.verify_only_period_bytes_removed(raw, rewritten, label=file)
    return FilePlan(
        file=file,
        mode=resolved_mode,
        original_bytes=raw,
        rewritten_bytes=rewritten,
        regions=regions,
        edits=edits,
        flags=flags,
        file_uncertain=False,
    )


def read_period_free_regions(
    raw: bytes,
    *,
    file: str,
    mode: str = "auto",
) -> tuple[tuple[SentenceRegion, ...], tuple[Flag, ...]]:
    """Independently parse layout-delimited (period-free) sentence regions for pairing verification."""
    if mode not in VALID_MODES:
        raise ValueError(f"invalid mode {mode!r}; expected one of {', '.join(VALID_MODES)}")
    try:
        norm = period_rewriter.normalize_bytes(raw)
    except ConflictError as exc:
        return (), (Flag(file=file, line=1, reason=str(exc), scope="file"),)

    readings = _scan_both_readings(norm.text, file)
    if isinstance(readings, Flag):
        return (), (readings,)

    plain_reading, interp_reading = readings
    res_plain = _analyze_reading(
        file=file, norm=norm, reading=plain_reading, requested_mode=mode, period_free=True
    )
    res_interp = _analyze_reading(
        file=file, norm=norm, reading=interp_reading, requested_mode=mode, period_free=True
    )
    if res_plain != res_interp:
        flag = Flag(
            file=file,
            line=1,
            reason="ambiguous string literal reading changes period-free regions",
            scope="file",
        )
        return (), (flag,)
    _, regions, _, flags, file_uncertain = res_plain
    if file_uncertain:
        return (), flags
    return regions, flags


def _walk_source_tree(src_root: Path) -> list[Path]:
    """Walk `src_root` without following symlinks, skipping `.git/` and `.lake/`."""
    if src_root.is_symlink():
        raise ConflictError(f"{src_root}: symlinks are refused in source paths")
    files: list[Path] = []

    def visit(directory: Path) -> None:
        for entry in sorted(directory.iterdir(), key=lambda p: p.name):
            if entry.is_symlink():
                raise ConflictError(f"{entry}: symlinks are refused in source tree")
            if entry.name == ".git" and (entry.is_dir() or entry.is_file()):
                continue
            if entry.is_dir():
                if entry.name in _SKIP_DIR_NAMES:
                    continue
                visit(entry)
            elif entry.is_file():
                files.append(entry)
            else:
                raise ConflictError(f"{entry}: unsupported non-regular file in source tree")

    visit(src_root)
    return files


@dataclass(frozen=True)
class RunSummary:
    plans: tuple[FilePlan, ...]
    apply_stats: ApplyStats | None
    flags: tuple[Flag, ...]

    @property
    def edited_files(self) -> int:
        return sum(1 for p in self.plans if p.edits)

    @property
    def total_removals(self) -> int:
        return sum(len(p.edits) for p in self.plans)


def convert_path(
    src: Path,
    dst: Path,
    *,
    mode: str = "auto",
    apply: bool = False,
) -> RunSummary:
    """Preview or create-only apply period conversion from `src` to an absent `dst`."""
    if not src.exists() and not src.is_symlink():
        raise ConflictError(f"{src}: source does not exist")
    period_rewriter.ensure_separate_paths(src, dst)
    try:
        publish.preflight_absent_path(dst, protected_sources=(src,))
    except publish.PublishError as exc:
        raise ConflictError(str(exc)) from exc

    if src.is_file():
        raw = src.read_bytes()
        plan = analyze_bytes(raw, file=str(src), mode=mode)
        period_rewriter.verify_only_period_bytes_removed(raw, plan.rewritten_bytes, label=str(dst))
        plans = [plan]
        outputs: list[PlannedOutput] = []
        if not plan.file_uncertain:
            outputs.append(PlannedOutput(src, dst, raw, plan.rewritten_bytes))
        period_rewriter.ensure_disjoint_outputs(outputs)
        if apply:
            stats: ApplyStats | None = (
                period_rewriter.apply_outputs(outputs)
                if outputs
                else ApplyStats(written=0, skipped_identical=0, total=0)
            )
        else:
            stats = None
        return RunSummary(plans=tuple(plans), apply_stats=stats, flags=plan.flags)

    if not src.is_dir():
        raise ConflictError(f"{src}: source must be a regular file or directory")

    source_files = _walk_source_tree(src)
    plans = []
    outputs = []
    all_flags: list[Flag] = []
    for src_file in source_files:
        rel = src_file.relative_to(src)
        dst_file = dst / rel
        raw = src_file.read_bytes()
        if src_file.suffix in (".lean", ".arta"):
            plan = analyze_bytes(raw, file=str(rel), mode=mode)
            period_rewriter.verify_only_period_bytes_removed(raw, plan.rewritten_bytes, label=str(dst_file))
            plans.append(plan)
            all_flags.extend(plan.flags)
            if not plan.file_uncertain:
                outputs.append(PlannedOutput(src_file, dst_file, raw, plan.rewritten_bytes))
        else:
            # Copy non-Lean/Arta project files verbatim so OUT stays buildable.
            outputs.append(PlannedOutput(src_file, dst_file, raw, raw))

    period_rewriter.ensure_disjoint_outputs(outputs, out_root=dst)
    if apply:
        if outputs or not any(p.file_uncertain for p in plans):
            stats = period_rewriter.apply_outputs(outputs, out_root=dst)
        else:
            stats = ApplyStats(written=0, skipped_identical=0, total=0)
    else:
        stats = None
    return RunSummary(plans=tuple(plans), apply_stats=stats, flags=tuple(all_flags))


def _help_text() -> str:
    return (
        f"usage: {USAGE_LINE}\n"
        "Use -- before a path beginning with '-'.\n\n"
        "Convert v0.4.0/v0.4.1 statement periods to v0.4.2 layout-delimited statements.\n"
        "Previews edits by default; pass --apply to create an absent OUT exclusively.\n"
        "Runs without Lean or Lake, never executes author code, and leaves unsure lines untouched.\n"
        f"{ASSUMPTION_TEXT}\n"
    )


def _parse_args(argv: Sequence[str]) -> tuple[bool, str, bool, str, str]:
    """Parse CLI args matching ArtaMain.lean's flag rules."""
    operands: list[str] = []
    mode: str | None = None
    apply = False
    help_requested = False
    seen_flags: set[str] = set()
    i = 0
    n = len(argv)
    while i < n:
        arg = argv[i]
        i += 1
        if arg == "--":
            operands.extend(argv[i:])
            break
        if arg in ("--help", "-h"):
            help_requested = True
            continue
        if arg == "--apply":
            if "--apply" in seen_flags:
                raise ValueError("duplicate flag --apply")
            seen_flags.add("--apply")
            apply = True
            continue
        if arg == "--mode" or arg.startswith("--mode="):
            if "--mode" in seen_flags:
                raise ValueError("duplicate flag --mode")
            seen_flags.add("--mode")
            if arg.startswith("--mode="):
                val = arg.split("=", 1)[1]
                if not val:
                    raise ValueError("--mode needs a value")
            else:
                if i >= n or not argv[i] or argv[i].startswith("-"):
                    raise ValueError("--mode needs a value")
                val = argv[i]
                i += 1
            if val not in VALID_MODES:
                raise ValueError("--mode takes `auto`, `book`, `manuscript` or `engine`")
            mode = val
            continue
        if arg.startswith("-") and arg != "-":
            raise ValueError(f"unknown flag {arg}")
        operands.append(arg)

    if help_requested:
        return True, mode or "auto", apply, "", ""
    if len(operands) != 2:
        raise ValueError("wrong number of operands")
    return False, mode or "auto", apply, operands[0], operands[1]


def main(argv: Sequence[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    try:
        help_requested, mode, apply, src_str, dst_str = _parse_args(args)
    except ValueError as exc:
        print(f"usage: {USAGE_LINE}", file=sys.stderr)
        print(f"scripts.convert_periods: {exc}", file=sys.stderr)
        return EXIT_USAGE

    if help_requested:
        print(_help_text(), end="")
        return EXIT_OK

    try:
        summary = convert_path(Path(src_str), Path(dst_str), mode=mode, apply=apply)
    except (ConflictError, publish.PublishError, OSError) as exc:
        print(f"scripts.convert_periods: {exc}", file=sys.stderr)
        return EXIT_IO_OR_CONFLICT

    for flag in summary.flags:
        print(flag.format(), file=sys.stderr)

    if apply and summary.apply_stats is not None:
        print(
            f"applied: files={len(summary.plans)} edited_files={summary.edited_files} "
            f"removals={summary.total_removals} flagged={len(summary.flags)} "
            f"written={summary.apply_stats.written} "
            f"skipped_identical={summary.apply_stats.skipped_identical}"
        )
    else:
        print(
            f"preview: files={len(summary.plans)} edited_files={summary.edited_files} "
            f"removals={summary.total_removals} flagged={len(summary.flags)} written=0"
        )
    print(ASSUMPTION_TEXT)

    return EXIT_UNCERTAIN if summary.flags else EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
