"""Hash half-open declaration spans in the original blobs. Columns count UTF-8 bytes.

Used by `engine/definition/generate.py` and `sections.py` to write and verify
`<page>.sources.jsonl` files alongside generated Definition `.tex` pages. Each
JSONL row pins `[repo, path, name, first_line, first_col, last_line, last_col,
sha256]` against the raw source bytes so staleness checks detect edits without
invoking Lean or parsing TeX.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from functools import cache
import hashlib
import json
from pathlib import Path, PurePosixPath
from typing import NamedTuple, Protocol


class Sources(Protocol):
    """Minimal read-only source interface returning exact raw bytes for a relative repo path."""
    def blob(self, path: str) -> bytes: ...


class Span(NamedTuple):
    """A cited range, with one-based lines and zero-based byte columns."""

    repo: str
    path: str
    name: str
    first_line: int
    first_column: int
    last_line: int
    last_column: int

    @classmethod
    def parse(cls, row: object) -> Span:
        """Validate a JSON span array (relative `.lean` path and ordered line/column bounds)."""
        match row:
            case [str(repo), str(path), str(name), int(line), int(column), int(end), int(stop)]:
                relative = PurePosixPath(path)
                if (repo in {"engine", "metatheory"} and name and relative.suffix == ".lean"
                        and not relative.is_absolute() and ".." not in relative.parts
                        and relative.as_posix() == path and all(type(i) is int for i in (line, column, end, stop))
                        and min(line, end) >= 1
                        and min(column, stop) >= 0 and (line, column) < (end, stop)):
                    return cls(repo, path, name, line, column, end, stop)
        raise ValueError(f"invalid Definition source span: {row!r}")

    def excerpt(self, lines: list[bytes]) -> bytes:
        """Slice the half-open byte span `[first_line:first_col, last_line:last_col)`."""
        first, last = self.first_line - 1, self.last_line - 1
        if (last >= len(lines) or self.first_column > len(lines[first])
                or self.last_column > len(lines[last])):
            raise ValueError(f"source span outside {self.path} for {self.name}")
        if first == last:
            return lines[first][self.first_column:self.last_column]
        return b"\n".join([lines[first][self.first_column:], *lines[first + 1:last], lines[last][:self.last_column]])


def span_hasher(trees: Mapping[str, Sources]) -> Callable[[Span], str]:
    """Return a cached function hashing each `Span`'s raw UTF-8 slice across `trees`."""
    @cache
    def lines(repo: str, path: str) -> list[bytes]:
        return trees[repo].blob(path).split(b"\n")

    def digest(span: Span) -> str:
        if span.repo not in trees:
            raise ValueError(f"unpinned source repository {span.repo}")
        return hashlib.sha256(span.excerpt(lines(span.repo, span.path))).hexdigest()

    return digest


def source_hashes(spans: tuple[Span, ...], trees: Mapping[str, Sources]) -> bytes:
    """Serialize sorted, deduplicated `[span..., sha256]` JSONL rows; reject conflicting spans."""
    digest = span_hasher(trees)
    rows = []
    seen: dict[tuple[str, str], Span] = {}
    for span in sorted(spans):
        identity = (span.repo, span.name)
        if identity in seen:
            if seen[identity] != span:
                raise ValueError(f"conflicting source ranges for {span.name}")
            continue
        seen[identity] = span
        rows.append(json.dumps([*span, digest(span)], ensure_ascii=False, separators=(",", ":")) + "\n")
    return "".join(rows).encode()


@dataclass(frozen=True)
class PrintedPage:
    """Rendered LaTeX bytes paired with the parsed `Span` records emitted in `source-spans.json`."""
    tex: bytes
    spans: tuple[Span, ...] = ()

    @classmethod
    def from_printer(cls, tex: bytes, directory: Path, with_spans: bool) -> PrintedPage:
        if not with_spans:
            return cls(tex)
        rows: object = json.loads((directory / "source-spans.json").read_bytes())
        if not isinstance(rows, list) or not rows:
            raise ValueError("expected source locations for the printed declarations")
        return cls(tex, tuple(Span.parse(row) for row in rows))


def recorded_hashes(page: str, recorded: bytes) -> tuple[tuple[Span, str], ...]:
    """Parse a declaration hash file into its spans and their recorded SHA-256."""
    if not recorded:
        raise ValueError(f"{page}: empty declaration hash file")
    def parse(line: bytes) -> tuple[Span, str]:
        row: object = json.loads(line)
        if not isinstance(row, list) or not row or not isinstance(row[-1], str):
            raise ValueError(f"{page}: malformed declaration hash")
        return Span.parse(row[:-1]), row[-1]
    return tuple(parse(line) for line in recorded.splitlines())


def check_source_hashes(page: str, recorded: bytes, trees: Mapping[str, Sources]) -> None:
    """Check the cited bytes without running Lean or interpreting any TeX."""
    digest = span_hasher(trees)
    for span, expected in recorded_hashes(page, recorded):
        try:
            actual = digest(span)
        except (ValueError, OSError) as error:
            raise ValueError(f"stale {page}.tex: {error}") from error
        if actual != expected:
            raise ValueError(f"stale {page}.tex: {span.name} in {span.path}:{span.first_line} "
                             f"source SHA-256 {actual}, edition {expected}")
