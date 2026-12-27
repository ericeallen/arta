"""Declaration/premise indexing, occurrence-exact citation links, and post-render site verification.

Pure Python standard library (zero Lean, Lake, Mathlib, or checker imports). What it keeps:
separate `(module, full_name)` declaration identity vs shared `(source, item)` premise keys,
proof-local displays never hijacked, zero dead internal links, zero JS/XSS.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import html
from html.parser import HTMLParser
from pathlib import PurePosixPath
import posixpath
import re
from types import MappingProxyType
from typing import Final, Literal, Protocol

TargetKind = Literal["decl", "local_display", "local_hyp"]
_VALID_TARGET_KINDS: Final = frozenset(("decl", "local_display", "local_hyp"))
_DANGEROUS_SCHEME_RE: Final = re.compile(r"^\s*(?:javascript|data|vbscript):", re.IGNORECASE)
_ANY_SCHEME_RE: Final = re.compile(r"^\s*[A-Za-z][A-Za-z0-9+.-]*:")
_HOME_LEAK_RE: Final = re.compile(r"(?:^|[\s\"'(=])(?:/Users/|/home/|[A-Za-z]:\\Users\\)", re.IGNORECASE)


@dataclass(frozen=True)
class Span:
    """Normalized-LF UTF-8 byte range inside `page.source`."""
    start_byte: int
    end_byte: int

    def __post_init__(self) -> None:
        if self.start_byte < 0 or self.end_byte < self.start_byte:
            raise ValueError(f"invalid byte span: [{self.start_byte}, {self.end_byte})")


@dataclass(frozen=True)
class ResolvedTarget:
    """One resolved citation target from elaboration/reader data."""
    kind: TargetKind
    name: str
    module: str | None

    def __post_init__(self) -> None:
        if self.kind not in _VALID_TARGET_KINDS:
            raise ValueError(f"invalid ResolvedTarget.kind: {self.kind!r}")
        if not self.name:
            raise ValueError("ResolvedTarget.name must be non-empty")
        if self.kind == "decl" and not self.module:
            raise ValueError("ResolvedTarget(kind='decl') requires non-empty declaring module")
        if self.kind != "decl" and self.module is not None:
            raise ValueError(f"ResolvedTarget(kind={self.kind!r}) must have module=None")


@dataclass(frozen=True)
class CitationOccurrence:
    """Exact written citation byte range with one or more resolved targets."""
    span: Span
    targets: tuple[ResolvedTarget, ...]

    def __post_init__(self) -> None:
        if not self.targets:
            raise ValueError("CitationOccurrence.targets must be non-empty")


@dataclass(frozen=True)
class PremiseKey:
    """Shared external premise identity `(source, item)` (multiple decls may share one key)."""
    source: str
    item: str

    def __post_init__(self) -> None:
        if not self.source or not self.item:
            raise ValueError("PremiseKey requires non-empty source and item")


@dataclass(frozen=True)
class DeclInfo:
    """One declaration rendered on a page (already `--only` filtered)."""
    module: str
    full_name: str
    short_name: str
    anchor: str
    kind: str
    ref: str | None
    cited_premise: PremiseKey | None
    line: int

    def __post_init__(self) -> None:
        if not self.module or not self.full_name or not self.anchor:
            raise ValueError("DeclInfo requires non-empty module, full_name, and anchor")
        if any(c.isspace() for c in self.anchor) or "#" in self.anchor:
            raise ValueError(f"DeclInfo.anchor must not contain whitespace or '#': {self.anchor!r}")


@dataclass(frozen=True)
class DischargeInfo:
    """A source premise discharged by a proved declaration."""
    premise: PremiseKey
    proved_by_module: str
    proved_by_full_name: str
    line: int


DeclId = tuple[str, str]


@dataclass(frozen=True)
class IndexedDecl:
    rel_html: PurePosixPath
    decl: DeclInfo


@dataclass(frozen=True)
class IndexedDischarge:
    rel_html: PurePosixPath
    discharge: DischargeInfo


class _IndexablePage(Protocol):
    @property
    def rel_html(self) -> PurePosixPath: ...
    @property
    def decls(self) -> tuple[DeclInfo, ...]: ...
    @property
    def discharges(self) -> tuple[DischargeInfo, ...]: ...


def validate_rel_html(path: PurePosixPath) -> PurePosixPath:
    """Verify a page's relative POSIX output path cannot escape `OUTDIR`."""
    if not isinstance(path, PurePosixPath):
        raise ValueError(f"rel_html must be a PurePosixPath, got {type(path).__name__}")
    raw = path.as_posix()
    if not raw or path.is_absolute() or raw.startswith(("/", "\\")) or "\\" in raw:
        raise ValueError(f"rel_html must be a safe relative POSIX path: {raw!r}")
    if ".." in path.parts or "." in path.parts:
        raise ValueError(f"rel_html must not contain '.' or '..': {raw!r}")
    if path.suffix != ".html":
        raise ValueError(f"rel_html must end with '.html': {raw!r}")
    return path


def relative_href(from_html: PurePosixPath, to_html: PurePosixPath, anchor: str | None = None) -> str:
    """Compute a clean relative POSIX href from `from_html` to `to_html` (with optional `#anchor`)."""
    frag = f"#{anchor}" if anchor else ""
    if from_html == to_html and anchor:
        return frag
    from_dir = from_html.parent.as_posix()
    rel = posixpath.relpath(to_html.as_posix(), "." if from_dir in ("", ".") else from_dir)
    return f"{rel}{frag}"


@dataclass(frozen=True)
class BookIndex:
    """Immutable cross-page symbol and premise index over rendered pages only."""
    by_decl_id: Mapping[DeclId, IndexedDecl]
    by_premise_key: Mapping[PremiseKey, tuple[IndexedDecl, ...]]
    discharges_by_premise: Mapping[PremiseKey, tuple[IndexedDischarge, ...]]

    @classmethod
    def of(cls, pages: Sequence[_IndexablePage]) -> BookIndex:
        by_decl: dict[DeclId, IndexedDecl] = {}
        by_premise: dict[PremiseKey, list[IndexedDecl]] = {}
        discharges: dict[PremiseKey, list[IndexedDischarge]] = {}
        for page in pages:
            for decl in page.decls:
                indexed = IndexedDecl(page.rel_html, decl)
                by_decl.setdefault((decl.module, decl.full_name), indexed)
                if decl.cited_premise is not None:
                    by_premise.setdefault(decl.cited_premise, []).append(indexed)
            for discharge in page.discharges:
                discharges.setdefault(discharge.premise, []).append(
                    IndexedDischarge(page.rel_html, discharge)
                )
        return cls(
            by_decl_id=MappingProxyType(by_decl),
            by_premise_key=MappingProxyType({k: tuple(v) for k, v in by_premise.items()}),
            discharges_by_premise=MappingProxyType({k: tuple(v) for k, v in discharges.items()}),
        )

    def lookup_decl(self, module: str, full_name: str) -> IndexedDecl | None:
        return self.by_decl_id.get((module, full_name))

    def _render_single_target(
        self,
        from_html: PurePosixPath,
        label: str,
        target: ResolvedTarget,
        *,
        book_mode: bool,
    ) -> tuple[str, int]:
        esc = html.escape
        if target.kind == "local_display":
            return (
                f'<span class="cite-local" title="Local display {esc(target.name)}">{esc(label)}</span>',
                0,
            )
        if target.kind == "local_hyp":
            return (
                f'<span class="cite-local" title="Local hypothesis {esc(target.name)}">{esc(label)}</span>',
                0,
            )
        assert target.module is not None
        indexed = self.lookup_decl(target.module, target.name)
        if indexed is not None and (book_mode or indexed.rel_html == from_html):
            href = relative_href(from_html, indexed.rel_html, indexed.decl.anchor)
            title = f"{indexed.decl.module} · {indexed.decl.full_name}"
            return (
                f'<a class="cite-link" href="{esc(href, quote=True)}" '
                f'title="{esc(title, quote=True)}">{esc(label)}</a>',
                1,
            )
        tooltip = f"{target.module} · {target.name}"
        return (
            f'<span class="cite-ext" title="{esc(tooltip, quote=True)}">{esc(label)}</span>',
            0,
        )

    def render_citation(
        self,
        from_html: PurePosixPath,
        written: str,
        targets: tuple[ResolvedTarget, ...],
        *,
        book_mode: bool,
    ) -> tuple[str, int]:
        """Render an occurrence-exact citation without dropping multi-target resolutions."""
        if len(targets) == 1:
            return self._render_single_target(from_html, written, targets[0], book_mode=book_mode)
        first_html, links = self._render_single_target(from_html, written, targets[0], book_mode=book_mode)
        extras: list[str] = []
        for idx, target in enumerate(targets[1:], start=2):
            frag, added = self._render_single_target(from_html, f"[{idx}]", target, book_mode=book_mode)
            links += added
            extras.append(frag)
        return first_html + "<sup>" + "".join(extras) + "</sup>", links


class _PageHtmlScanner(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.ids: set[str] = set()
        self.hrefs: list[str] = []
        self.script_tags: int = 0
        self.event_attrs: list[str] = []
        self.leaked_text: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        lower_tag = tag.lower()
        if lower_tag == "script":
            self.script_tags += 1
        for name, value in attrs:
            lower_name = name.lower()
            if lower_name.startswith("on"):
                self.event_attrs.append(f"{lower_tag}.{lower_name}")
            if value is None:
                continue
            if lower_name == "id" and value:
                self.ids.add(value)
            elif lower_tag == "a" and lower_name == "href":
                self.hrefs.append(value)
            if _HOME_LEAK_RE.search(value):
                self.leaked_text.append(f"{lower_tag}[{lower_name}]={value!r}")

    def handle_data(self, data: str) -> None:
        if _HOME_LEAK_RE.search(data):
            self.leaked_text.append(data.strip()[:80])


def verify_site(
    files: Mapping[PurePosixPath, str],
    *,
    expected_fallbacks: Mapping[PurePosixPath, int] | None = None,
) -> tuple[str, ...]:
    """Verify every relative `href`, `#anchor`, fallback count, zero `<script>`, and zero home-path leaks."""
    errors: list[str] = []
    scanners: dict[PurePosixPath, _PageHtmlScanner] = {}

    for rel_path, content in files.items():
        try:
            validate_rel_html(rel_path)
        except ValueError as exc:
            errors.append(f"invalid output path {rel_path}: {exc}")
            continue
        scanner = _PageHtmlScanner()
        scanner.feed(content)
        scanner.close()
        scanners[rel_path] = scanner

        if scanner.script_tags:
            errors.append(f"{rel_path}: contains {scanner.script_tags} forbidden <script> element(s)")
        if scanner.event_attrs:
            errors.append(f"{rel_path}: contains forbidden inline event handler(s): {', '.join(scanner.event_attrs)}")
        if scanner.leaked_text:
            errors.append(f"{rel_path}: leaks local user home path in HTML: {scanner.leaked_text[0]}")
        if expected_fallbacks is not None:
            expected = expected_fallbacks.get(rel_path, 0)
            actual = content.count('class="lean-fallback"')
            if actual != expected:
                errors.append(
                    f"{rel_path}: fallback count mismatch (HTML has {actual}, ledger recorded {expected})"
                )

    for rel_path, scanner in scanners.items():
        for href in scanner.hrefs:
            if _DANGEROUS_SCHEME_RE.match(href):
                errors.append(f"{rel_path}: forbidden href scheme: {href!r}")
                continue
            if _ANY_SCHEME_RE.match(href):
                errors.append(f"{rel_path}: unexpected external href in self-contained site: {href!r}")
                continue
            if href.startswith("/"):
                errors.append(f"{rel_path}: absolute href is forbidden: {href!r}")
                continue
            target_part, sep, fragment = href.partition("#")
            if target_part:
                base_dir = rel_path.parent.as_posix()
                joined = target_part if base_dir in ("", ".") else posixpath.join(base_dir, target_part)
                norm = posixpath.normpath(joined)
                if norm.startswith("..") or norm.startswith("/"):
                    errors.append(f"{rel_path}: href escapes site root: {href!r}")
                    continue
                target_path = PurePosixPath(norm)
            else:
                target_path = rel_path
            if target_path not in scanners:
                errors.append(f"{rel_path}: broken internal href {href!r} (target {target_path} not rendered)")
                continue
            if sep and fragment and fragment not in scanners[target_path].ids:
                errors.append(
                    f"{rel_path}: broken internal anchor {href!r} (#{fragment} not found in {target_path})"
                )

    return tuple(errors)
