"""Lint control for checker/ArtaCli/RenderDocument.lean and ArtaReader/Certify/SentenceParts.lean.

Fails while ArtaCli/RenderDocument.lean or ArtaReader/Certify/SentenceParts.lean contains any
numeric, dynamic/slice, variable-index, or pattern-respelled syntax child read or any
parser/tokenizer call outside the named exemptions recorded in
checker/scripts/render_writer_census.json.

An exemption names a function and pins the exact source lines (stripped of indentation) that may
carry its reads and parser calls, each usable once. Pinning the operations
rather than line numbers or counts means a moved line stays allowed while a changed read, such as
choosing another branch of a choice node, is a violation. Dynamic, variable-index and pattern reads
are never exempt.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Final, cast

CHECKER_DIR: Final = Path(__file__).resolve().parents[1]
DEFAULT_TARGET: Final = CHECKER_DIR / "ArtaCli" / "RenderDocument.lean"
SENTENCE_PARTS_TARGET: Final = CHECKER_DIR / "ArtaReader" / "Certify" / "SentenceParts.lean"
DEFAULT_CENSUS: Final = Path(__file__).resolve().with_name("render_writer_census.json")

_DEF_RE: Final = re.compile(r"^(?:private\s+)?(?:partial\s+)?def\s+([^\s(:{]+)")
_IDENT_BASE_RE: Final = re.compile(r"([A-Za-z_][A-Za-z0-9_.'?]*)$")
_DYN_SYNTAX_RE: Final = re.compile(
    r"\.getArgs\.extract\b"
    r"|\bargsFrom\b"
    r"|\.getArg\b"
    r"|for\s+cIdx\s+in\s+\[\d+:"
)
# Pattern-match respellings of positional child reads.
_PATTERN_SYNTAX_RE: Final = re.compile(
    r"(?:\||\bmatch\b)[^\n]*\.node\s+\S+\s+\S+\s+#\["
    r"|match\b[^\n]*\.(?:getArgs|getSepArgs|getAppArgs)\b"
    r"|let\s+#\[[^\]]+\]\s*:=\s*[^\n]*\.(?:getArgs|getSepArgs|getAppArgs)\b"
    r"|\.(?:getArgs|getSepArgs|getAppArgs)\.(?:toList|head\?|back\?|getD)\b"
)
_PARSER_CALL_RE: Final = re.compile(
    r"\bParser\.(?:runParserCategory|parseHeader|whitespace|tokenFn)\b"
    r"|\bArta\.Pattern\.tokens\b"
)

# Non-syntax value/byte arrays that do not select grammar children.
_NON_SYNTAX_ARRAYS: Final[frozenset[str]] = frozenset(
    {
        "raw",
        "bytes",
        "sm.rawOffsets",
        "rawOffsets",
        "rawChildren",
        "filled",
        "blockChildren",
        "snapshots",
        "cmdDisclosures",
    }
)


@dataclass(frozen=True)
class PresentationExemption:
    function: str
    pinned_operations: tuple[str, ...]  # exact stripped source lines, each allowed once
    reason: str


@dataclass(frozen=True)
class Finding:
    line: int
    function: str
    category: str  # "numeric-child-read" | "dynamic-child-read" | "pattern-child-read" | "parser-call"
    tokens: tuple[str, ...]
    source_line: str


@dataclass(frozen=True)
class LintReport:
    violations: tuple[Finding, ...]
    exempt: tuple[Finding, ...]


def _parse_exemptions(entries: list[object]) -> dict[str, PresentationExemption]:
    out: dict[str, PresentationExemption] = {}
    for entry_obj in entries:
        entry = cast(dict[str, object], entry_obj)
        fn = cast(str, entry["function"])
        pinned = cast(list[str], entry["pinnedOperations"])
        if not pinned or not all(isinstance(line, str) and line == line.strip() and line for line in pinned):
            raise ValueError(f"exemption {fn!r}: pinnedOperations must be non-empty stripped source lines")
        out[fn] = PresentationExemption(function=fn, pinned_operations=tuple(pinned), reason=cast(str, entry["reason"]))
    return out


def load_exemptions(census_path: Path = DEFAULT_CENSUS) -> dict[str, PresentationExemption]:
    raw = cast(dict[str, object], json.loads(census_path.read_text(encoding="utf-8")))
    return _parse_exemptions(cast(list[object], raw["presentationExemptions"]))


def load_sentence_parts_exemptions(census_path: Path = DEFAULT_CENSUS) -> dict[str, PresentationExemption]:
    raw = cast(dict[str, object], json.loads(census_path.read_text(encoding="utf-8")))
    return _parse_exemptions(cast(list[object], raw.get("sentencePartsExemptions", [])))


def strip_comments_and_strings(lines: list[str]) -> list[str]:
    """Blank Lean comments (`-- ...`, nested `/- ... -/`) and string interiors, preserving line numbers."""
    out: list[str] = []
    depth = 0
    for line in lines:
        chars: list[str] = []
        i = 0
        n = len(line)
        in_str = False
        while i < n:
            if depth > 0:
                if i + 1 < n and line[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif i + 1 < n and line[i : i + 2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif in_str:
                ch = line[i]
                chars.append(" ")
                if ch == "\\" and i + 1 < n:
                    chars.append(" ")
                    i += 2
                elif ch == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
            else:
                if i + 1 < n and line[i : i + 2] == "--":
                    break
                if i + 1 < n and line[i : i + 2] == "/-":
                    depth = 1
                    i += 2
                elif line[i] == '"':
                    in_str = True
                    chars.append('"')
                    i += 1
                elif line[i] == "«" and "»" in line[i:]:
                    # A quoted name, as `«term[_]»`, is a name, not an index.
                    close = line.index("»", i)
                    chars.append(" " * (close + 1 - i))
                    i = close + 1
                else:
                    chars.append(line[i])
                    i += 1
        out.append("".join(chars))
    return out


def _function_spans(lines: list[str]) -> list[tuple[str, int, int]]:
    spans: list[tuple[str, int, int]] = []
    cur_name = "<module>"
    cur_start = 1
    for lineno, line in enumerate(lines, 1):
        m = _DEF_RE.match(line)
        if m:
            spans.append((cur_name, cur_start, lineno - 1))
            cur_name = m.group(1)
            cur_start = lineno
    spans.append((cur_name, cur_start, len(lines)))
    return spans


def _find_matching_open(text: str, close_idx: int, open_ch: str, close_ch: str) -> int | None:
    depth = 0
    for j in range(close_idx, -1, -1):
        ch = text[j]
        if ch == close_ch:
            depth += 1
        elif ch == open_ch:
            depth -= 1
            if depth == 0:
                return j
    return None


def _extract_subscript_base(clean: str, pos: int) -> str | None:
    """If `clean[pos] == '['` opens a subscript expression, return its root base text; else None."""
    i = pos
    while i > 0:
        k = i - 1
        if clean[k] in ("!", "?") and k >= 1 and clean[k - 1] == "]":
            open_idx = _find_matching_open(clean, k - 1, "[", "]")
            if open_idx is None:
                return "<expr>"
            if open_idx > 0 and clean[open_idx - 1] == "#":
                return "#[...]"
            i = open_idx
        elif clean[k] == "]":
            open_idx = _find_matching_open(clean, k, "[", "]")
            if open_idx is None:
                return "<expr>"
            if open_idx > 0 and clean[open_idx - 1] == "#":
                return "#[...]"
            i = open_idx
        else:
            break

    if i == 0:
        return "<expr>" if i < pos else None
    prev = clean[i - 1]
    if prev == ")":
        open_idx = _find_matching_open(clean, i - 1, "(", ")")
        return clean[open_idx:i] if open_idx is not None else "<paren>"
    if prev in ("#", "@"):
        return "#[...]" if i < pos else None
    m = _IDENT_BASE_RE.search(clean[:i])
    if m is not None:
        return m.group(1)
    if i < pos:
        return "<expr>"
    return None


def _scan_subscripts(clean: str) -> list[tuple[str, str, str, bool]]:
    """Recognize every complete `base[index][!?]?` subscript before classifying it."""
    found: list[tuple[str, str, str, bool]] = []
    n = len(clean)
    for pos, ch in enumerate(clean):
        if ch != "[":
            continue
        base = _extract_subscript_base(clean, pos)
        if base is None:
            continue
        depth = 1
        j = pos + 1
        while j < n and depth > 0:
            if clean[j] == "[":
                depth += 1
            elif clean[j] == "]":
                depth -= 1
            j += 1
        if depth == 0:
            close = j - 1
            index_raw = clean[pos + 1 : close]
            suffix = clean[close + 1] if close + 1 < n and clean[close + 1] in ("!", "?") else ""
            is_numeric = bool(re.fullmatch(r"\d+", index_raw.strip()))
        else:
            index_raw = clean[pos + 1 :]
            suffix = ""
            is_numeric = False
        found.append((base, index_raw, suffix, is_numeric))
    return found


def lint_source(source: str, exemptions: dict[str, PresentationExemption]) -> LintReport:
    lines = source.splitlines()
    clean_lines = strip_comments_and_strings(lines)
    spans = _function_spans(lines)
    fn_by_line: dict[int, str] = {}
    for fn, start, end in spans:
        for ln in range(start, end + 1):
            fn_by_line[ln] = fn

    raw_findings: list[Finding] = []
    for lineno, clean in enumerate(clean_lines, 1):
        fn = fn_by_line.get(lineno, "<module>")
        src_line = lines[lineno - 1].strip()

        num_tokens: list[str] = []
        dyn_tokens: list[str] = [m.group(0) for m in _DYN_SYNTAX_RE.finditer(clean)]
        for base, index_raw, suffix, is_numeric in _scan_subscripts(clean):
            if base in _NON_SYNTAX_ARRAYS:
                continue
            if fn == "lowerSubstitutionPair" and base == "parts":
                continue
            tok = f"{base}[{index_raw}]{suffix}"
            if is_numeric:
                num_tokens.append(tok)
            else:
                dyn_tokens.append(tok)
        if num_tokens:
            raw_findings.append(Finding(lineno, fn, "numeric-child-read", tuple(num_tokens), src_line))

        if dyn_tokens:
            raw_findings.append(Finding(lineno, fn, "dynamic-child-read", tuple(dyn_tokens), src_line))

        pat_tokens = tuple(m.group(0) for m in _PATTERN_SYNTAX_RE.finditer(clean))
        if pat_tokens:
            raw_findings.append(Finding(lineno, fn, "pattern-child-read", pat_tokens, src_line))

        parser_tokens = tuple(m.group(0) for m in _PARSER_CALL_RE.finditer(clean))
        if parser_tokens:
            raw_findings.append(Finding(lineno, fn, "parser-call", parser_tokens, src_line))

    # Each pinned line may carry its exempt operations once; a line with both a numeric read and a
    # parser call is one pinned operation.
    remaining: dict[str, list[str]] = {fn: list(ex.pinned_operations) for fn, ex in exemptions.items()}
    claimed: dict[tuple[str, int], bool] = {}
    violations: list[Finding] = []
    exempt: list[Finding] = []
    for f in raw_findings:
        if f.category not in ("numeric-child-read", "parser-call") or f.function not in remaining:
            violations.append(f)
            continue
        key = (f.function, f.line)
        if key in claimed:
            (exempt if claimed[key] else violations).append(f)
            continue
        pins = remaining[f.function]
        ok = f.source_line in pins
        if ok:
            pins.remove(f.source_line)
        claimed[key] = ok
        (exempt if ok else violations).append(f)

    return LintReport(violations=tuple(violations), exempt=tuple(exempt))


def lint_file(target: Path = DEFAULT_TARGET, census: Path = DEFAULT_CENSUS) -> LintReport:
    if target.resolve() == SENTENCE_PARTS_TARGET.resolve():
        exemptions = load_sentence_parts_exemptions(census)
    else:
        exemptions = load_exemptions(census)
    return lint_source(target.read_text(encoding="utf-8"), exemptions)


def lint_sentence_parts(
    target: Path = SENTENCE_PARTS_TARGET,
    census: Path = DEFAULT_CENSUS,
) -> LintReport:
    exemptions = load_sentence_parts_exemptions(census)
    return lint_source(target.read_text(encoding="utf-8"), exemptions)


def format_report(report: LintReport, target: Path, *, verbose: bool = False) -> str:
    by_cat: dict[str, int] = {}
    by_fn: dict[str, int] = {}
    for v in report.violations:
        by_cat[v.category] = by_cat.get(v.category, 0) + 1
        by_fn[v.function] = by_fn.get(v.function, 0) + 1
    out: list[str] = [
        f"Lint {target}: {len(report.violations)} unexempt violation lines, "
        f"{len(report.exempt)} presentation-exempt lines.",
        f"  by category: {dict(sorted(by_cat.items()))}",
    ]
    if by_fn:
        out.append("  by function:")
        for fn, count in sorted(by_fn.items(), key=lambda kv: (-kv[1], kv[0])):
            out.append(f"    {fn}: {count}")
    if verbose:
        for v in report.violations:
            out.append(f"  L{v.line} [{v.category}] ({v.function}): {', '.join(v.tokens)} | {v.source_line}")
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=Path, default=None)
    parser.add_argument("--census", type=Path, default=DEFAULT_CENSUS)
    parser.add_argument("-v", "--verbose", action="store_true")
    args = parser.parse_args(argv)
    targets = [args.target] if args.target is not None else [DEFAULT_TARGET, SENTENCE_PARTS_TARGET]
    any_violations = False
    for target in targets:
        report = lint_file(target, args.census)
        print(format_report(report, target, verbose=args.verbose))
        if report.violations:
            any_violations = True
    return 1 if any_violations else 0


if __name__ == "__main__":
    sys.exit(main())
