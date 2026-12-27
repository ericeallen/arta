"""Producer-neutral shared HTML/MathML presentation boundary (`render(ordered_pages, options)`).

- Each page is the checker's render document (`render.document.Document`) and an out-of-band
  `CheckClaim`; the formatter decides nothing the document does not say (`render.page`).
- Zero imports from Lean, Lake, Mathlib or the checker; it opens no `.lean` file.
- Pure over immutable `PageInput`s: writes no files and emits nothing to stdout; batches all
  pages' formulas into a single Node/Temml 0.14.0 call with per-formula isolated macros;
  routes every fallback through `FallbackLedger`; verifies every unit reached its page
  (`ElementEmitter.finalize`), internal links & fallback counts.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import html
from pathlib import Path, PurePosixPath
import re
from types import MappingProxyType
from typing import Final, Literal

from render.document import (DischargeElement, Document, DocumentError, DroppedContentError, OtherDeclElement,
                             ResultElement)
from render.fallbacks import FallbackLedger, FallbackRecord, assert_fallback_parity
from render.hazards import display_hazards
from render import links
from render.links import (
    BookIndex,
    DeclInfo,
    DischargeInfo,
    PremiseKey,
    relative_href,
    validate_rel_html,
    verify_site,
)
from render.markup import HtmlMarkup, PLACEHOLDER, site_css
from render.mathml import BridgeMissing, Request, to_mathml
from render.notation import load_table, table_namespace
from render.page import PageBody, PageOptions, build_page, contents_of, page_head, selectors
from render.provenance import (
    CITED_PREMISES,
    ArtaLeanCheckedClaim,
    BookPage,
    CheckClaim,
    DraftClaim,
    EngineCheckedClaim,
    TextOnlyClaim,
    book_head,
    row_of,
    validate_source_label,
)

RenderStatus = Literal["rendered", "incomplete", "error"]
_INDEX_PATH: Final = PurePosixPath("index.html")


# ---------------------------------------------------------------------------------------------
# Public shared presentation contract.


@dataclass(frozen=True)
class PageInput:
    """One renderable page in book reading order: the checker's document, where the page goes,
    its title, the claim the producer makes for it (None: a standalone page that says nothing of
    its check), and the declarations `--only` selects (empty: every one)."""
    document: Document
    rel_html: PurePosixPath
    title: str
    claim: CheckClaim | None
    only_selectors: frozenset[str] = frozenset()

    @property
    def module(self) -> str:
        return self.document.module

    @property
    def source_sha256(self) -> str:
        return self.document.source_sha256

    @property
    def source_label(self) -> str:
        return self.document.source_label

    @property
    def decls(self) -> tuple[DeclInfo, ...]:
        """The declarations the page shows, with the anchors the page gives them."""
        found: list[DeclInfo] = []
        for element in self.document.elements:
            if isinstance(element, ResultElement):
                meta = element.metadata
                if self.only_selectors and not (self.only_selectors & set(meta.selectors)):
                    continue
                premise = (PremiseKey(meta.cited_premise.source, meta.cited_premise.item)
                           if meta.cited_premise is not None else None)
                found.append(DeclInfo(meta.module, meta.full_name, meta.short_name, meta.anchor,
                                      meta.decl_kind, meta.ref, premise, meta.line))
        return tuple(found)

    @property
    def discharges(self) -> tuple[DischargeInfo, ...]:
        return tuple(DischargeInfo(PremiseKey(e.premise.source, e.premise.item), e.proved_by_module,
                                   e.proved_by_full_name, e.line)
                     for e in self.document.elements if isinstance(e, DischargeElement)
                     and not self.only_selectors)


@dataclass(frozen=True)
class PresentationOptions:
    book_mode: bool = False
    book_title: str | None = None
    notation_table: Path | None = None
    mathml_timeout_s: int = 120


@dataclass(frozen=True)
class RenderedPageResult:
    """Per-page presentation result returned by shared `render()` (renderable pages only)."""
    module: str
    rel_html: PurePosixPath
    source_sha256: str
    render_status: RenderStatus
    render_error: str | None
    fallbacks: tuple[FallbackRecord, ...]
    link_count: int


@dataclass(frozen=True)
class PresentationOutput:
    """Return value of the one shared presentation call (pure over PageInput[]; no CLI I/O)."""
    files: Mapping[PurePosixPath, str]
    page_results: tuple[RenderedPageResult, ...]
    status: RenderStatus
    errors: tuple[str, ...]


def _book_nav_html(
    pages: Sequence[PageInput],
    idx: int,
    *,
    book_mode: bool,
) -> tuple[str, str]:
    """Return `(header_nav_links, footer_nav_html)` for chapter `idx` in book mode."""
    if not book_mode:
        return "", ""
    esc = html.escape
    cur = pages[idx].rel_html
    contents_href = relative_href(cur, _INDEX_PATH)
    header_parts = [f'<a href="{esc(contents_href, quote=True)}">Contents</a>']
    footer_left = ""
    footer_right = ""
    if idx > 0:
        prev_page = pages[idx - 1]
        prev_href = relative_href(cur, prev_page.rel_html)
        header_parts.append(f'<a href="{esc(prev_href, quote=True)}">← Prev</a>')
        footer_left = f'<a href="{esc(prev_href, quote=True)}">← {esc(prev_page.title)}</a>'
    if idx + 1 < len(pages):
        next_page = pages[idx + 1]
        next_href = relative_href(cur, next_page.rel_html)
        header_parts.append(f'<a href="{esc(next_href, quote=True)}">Next →</a>')
        footer_right = f'<a href="{esc(next_href, quote=True)}">{esc(next_page.title)} →</a>'
    header_nav = '<span class="book-nav">' + " ".join(header_parts) + "</span>"
    footer_nav = (
        '<nav class="book-nav-footer" aria-label="Chapter navigation">'
        f'<span>{footer_left}</span>'
        f'<a href="{esc(contents_href, quote=True)}">Contents</a>'
        f'<span>{footer_right}</span>'
        "</nav>"
    )
    return header_nav, footer_nav


def _render_book_index(
    pages: Sequence[PageInput],
    book_index: BookIndex,
    options: PresentationOptions,
    markup: HtmlMarkup,
) -> str:
    esc = html.escape
    book_title = options.book_title or "Book"
    of_book = [BookPage(page.title, relative_href(_INDEX_PATH, page.rel_html), page.claim,
                        contents_of(page.document, page.only_selectors)) for page in pages if page.claim is not None]

    sections: list[str] = []

    # 1. Table of Contents.
    toc_rows = [
        f'<tr><td><a href="{esc(entry.href, quote=True)}">{esc(entry.title)}</a></td>'
        f'<td><code>{esc(page.module)}</code></td>'
        f'<td>{len(page.decls)}</td>'
        f'<td>{esc(row_of(entry.claim, entry.contents))}</td></tr>'
        for page, entry in zip(pages, of_book, strict=True)
    ]
    sections.append(
        '<section><h2>Contents</h2>\n'
        '<table class="index-table"><thead><tr>'
        '<th>Page</th><th>Module</th><th>Declarations</th><th>Check</th>'
        '</tr></thead><tbody>\n'
        + "\n".join(toc_rows)
        + "\n</tbody></table></section>"
    )

    # 2. Result / Declaration Index.
    all_decls = [(page.rel_html, decl) for page in pages for decl in page.decls]
    if all_decls:
        decl_rows: list[str] = []
        for rel_html, decl in all_decls:
            href = relative_href(_INDEX_PATH, rel_html, decl.anchor)
            ref_cell = esc(decl.ref) if decl.ref else "—"
            decl_rows.append(
                f'<tr><td>{esc(decl.kind)}</td>'
                f'<td>{ref_cell}</td>'
                f'<td><a href="{esc(href, quote=True)}"><code>{esc(decl.full_name)}</code></a></td>'
                f'<td><code>{esc(decl.module)}</code></td></tr>'
            )
        sections.append(
            '<section><h2>Declarations</h2>\n'
            '<table class="index-table"><thead><tr>'
            '<th>Kind</th><th>Ref</th><th>Declaration</th><th>Module</th>'
            '</tr></thead><tbody>\n'
            + "\n".join(decl_rows)
            + "\n</tbody></table></section>"
        )

    # 3. Shared Cited Premises Index (grouped by PremiseKey(source, item), listing every declaration).
    if book_index.by_premise_key:
        premise_rows: list[str] = []
        for premise, indexed_decls in sorted(
            book_index.by_premise_key.items(), key=lambda kv: (kv[0].source, kv[0].item)
        ):
            decl_links = ", ".join(
                f'<a href="{esc(relative_href(_INDEX_PATH, item.rel_html, item.decl.anchor), quote=True)}">'
                f'<code>{esc(item.decl.full_name)}</code></a>'
                for item in indexed_decls
            )
            discharges = book_index.discharges_by_premise.get(premise, ())
            if discharges:
                discharged_parts: list[str] = []
                for disc in discharges:
                    prover = book_index.lookup_decl(
                        disc.discharge.proved_by_module, disc.discharge.proved_by_full_name
                    )
                    if prover is not None:
                        d_href = relative_href(_INDEX_PATH, prover.rel_html, prover.decl.anchor)
                        discharged_parts.append(
                            f'<a href="{esc(d_href, quote=True)}">'
                            f'<code>{esc(prover.decl.full_name)}</code></a>'
                        )
                    else:
                        discharged_parts.append(f'<code>{esc(disc.discharge.proved_by_full_name)}</code>')
                discharge_cell = ", ".join(discharged_parts)
            else:
                discharge_cell = "—"
            premise_rows.append(
                f'<tr><td>{esc(premise.source)}</td>'
                f'<td>{esc(premise.item)}</td>'
                f'<td>{decl_links}</td>'
                f'<td>{discharge_cell}</td></tr>'
            )
        sections.append(
            f'<section id="{CITED_PREMISES}"><h2>Cited Premises</h2>\n'
            '<table class="index-table"><thead><tr>'
            '<th>Source</th><th>Item</th><th>Cited declarations</th><th>Named as its proof</th>'
            '</tr></thead><tbody>\n'
            + "\n".join(premise_rows)
            + "\n</tbody></table></section>"
        )

    return markup.document(book_title, "\n".join([markup.page_head(book_head(of_book)), *sections]), standalone=True,
                           extra_css=site_css())


def _validate_page_input(page: PageInput, *, book_mode: bool, seen_paths: set[PurePosixPath]) -> str | None:
    try:
        validate_rel_html(page.rel_html)
    except ValueError as exc:
        return str(exc)
    if page.rel_html in seen_paths:
        return f"duplicate output path {page.rel_html}"
    if book_mode and page.rel_html == _INDEX_PATH:
        return "chapter rel_html collides with book index.html"
    try:
        validate_source_label(page.source_label)
    except ValueError as exc:
        return str(exc)
    if book_mode and page.claim is None:
        return f"{page.source_label}: a book's page needs its producer's claim"
    if page.claim is not None and not isinstance(
            page.claim, (ArtaLeanCheckedClaim, EngineCheckedClaim, DraftClaim, TextOnlyClaim)):
        return f"unsupported claim type: {type(page.claim).__name__}"
    if isinstance(page.claim, EngineCheckedClaim) and page.claim.scope_kind == "selected-statement" and \
            page.claim.selected_target not in {decl.full_name for decl in page.decls}:
        return f"{page.source_label}: the page does not show {page.claim.selected_target}, the statement of its claim"
    unmatched = page.only_selectors - selectors(page.document)
    if unmatched:
        return f"{page.source_label}: unmatched selector(s): {', '.join(sorted(unmatched))}"
    hazards = [hazard for text in (page.title, page.source_label, *(e.text for e in page.document.elements))
               for hazard in display_hazards(text)]
    if hazards:
        return f"{page.source_label}: display hazard(s): {'; '.join(hazards)}"
    seen_paths.add(page.rel_html)
    return None


def render(pages: Sequence[PageInput], options: PresentationOptions) -> PresentationOutput:
    """THE ONE SHARED PRESENTATION CALL.

    Pure over ordered `PageInput`s and `PresentationOptions`: performs no filesystem writes
    and prints nothing to stdout. Returns `files={}` whenever `status != 'rendered'` so
    incomplete or invalid pages are never published.
    """
    if not pages:
        return PresentationOutput(
            files=MappingProxyType({}),
            page_results=(),
            status="error",
            errors=("no pages supplied to render()",),
        )

    # 1. Validate every page input up front before invoking Node/Temml.
    seen_paths: set[PurePosixPath] = set()
    validation_errors: list[str] = []
    pre_results: list[RenderedPageResult] = []
    for page in pages:
        err = _validate_page_input(page, book_mode=options.book_mode, seen_paths=seen_paths)
        if err is not None:
            validation_errors.append(err)
            pre_results.append(RenderedPageResult(
                module=page.module,
                rel_html=page.rel_html,
                source_sha256=page.source_sha256,
                render_status="error",
                render_error=err,
                fallbacks=(),
                link_count=0,
            ))
        else:
            pre_results.append(RenderedPageResult(
                module=page.module,
                rel_html=page.rel_html,
                source_sha256=page.source_sha256,
                render_status="rendered",
                render_error=None,
                fallbacks=(),
                link_count=0,
            ))
    if validation_errors:
        return PresentationOutput(
            files=MappingProxyType({}),
            page_results=tuple(pre_results),
            status="error",
            errors=tuple(validation_errors),
        )

    # 2. Build cross-page BookIndex and HTML skeletons, batching all TeX requests together.
    markup = HtmlMarkup()
    book_index = BookIndex.of(pages)
    extra_css = site_css()

    built: list[PageBody] = []
    ledgers: list[FallbackLedger] = []
    link_counts: list[int] = []
    skeletons: list[str] = []
    batch_requests: list[Request] = []
    page_slot_ranges: list[list[tuple[int, int]]] = []
    at = ""  # which page an error is of

    try:
        for idx, page in enumerate(pages):
            at = f"{page.source_label}: "
            links_made = [0]

            def cite(written: str, targets: tuple[links.ResolvedTarget, ...],
                     page: PageInput = page, counter: list[int] = links_made) -> str:
                fragment, made = book_index.render_citation(page.rel_html, written, targets,
                                                            book_mode=options.book_mode)
                counter[0] += made
                return fragment

            body = build_page(page.document, markup,
                              PageOptions(load_table(table_namespace(page.document), options.notation_table),
                                          page.only_selectors), cite)
            head = page_head(page.document, markup, page.only_selectors, page.claim)
            header_nav, footer_nav = _book_nav_html(pages, idx, book_mode=options.book_mode)
            skeleton = markup.document(
                page.title,
                "\n".join(part for part in (head, body.body, footer_nav) if part),
                standalone=True,
                extra_css=extra_css,
                nav_html=header_nav,
            )
            body.emitter.finalize(skeleton)
            page_reqs, local_ranges = markup.prepare_requests(body.requests)
            offset = len(batch_requests)
            batch_requests.extend(page_reqs)
            page_slot_ranges.append([(offset + a, offset + b) for a, b in local_ranges])
            built.append(body)
            ledgers.append(FallbackLedger())
            link_counts.append(links_made[0])
            skeletons.append(skeleton)

    # 3. Single batched Node + vendored Temml 0.14.0 call for the entire site.
        at = ""
        converted = to_mathml(batch_requests, timeout=options.mathml_timeout_s) if batch_requests else []
    except (BridgeMissing, RuntimeError, ValueError, OSError, DocumentError, DroppedContentError) as exc:
        err_msg = f"{at}{exc}"
        return PresentationOutput(
            files=MappingProxyType({}),
            page_results=tuple(
                RenderedPageResult(
                    module=p.module,
                    rel_html=p.rel_html,
                    source_sha256=p.source_sha256,
                    render_status="error",
                    render_error=err_msg,
                    fallbacks=(),
                    link_count=0,
                )
                for p in pages
            ),
            status="error",
            errors=(err_msg,),
        )

    # 4. Substitute MathML per page, verify per-page FallbackLedger parity, and collect results.
    rendered_files: dict[PurePosixPath, str] = {}
    expected_fallbacks: dict[PurePosixPath, int] = {}
    page_results: list[RenderedPageResult] = []
    any_incomplete = False

    for page, body, ledger, link_count, skeleton, slot_ranges in zip(
            pages, built, ledgers, link_counts, skeletons, page_slot_ranges):
        def _substitute(match: re.Match[str], b: PageBody = body, led: FallbackLedger = ledger,
                        sr: list[tuple[int, int]] = slot_ranges) -> str:
            slot_idx = int(match.group(1))
            if slot_idx in b.refused:
                return markup.fallback(b.sources[slot_idx], led.record(
                    b.lines[slot_idx], b.sources[slot_idx], "comment", b.refused[slot_idx]))
            first, stop = sr[slot_idx]
            return markup.format_converted_slot(
                b.sources[slot_idx],
                b.requests[slot_idx].display,
                converted[first:stop],
                line=b.lines[slot_idx],
                ledger=led,
            )

        page_html = PLACEHOLDER.sub(_substitute, skeleton)
        assert_fallback_parity(page_html, ledger)
        rendered_files[page.rel_html] = page_html
        expected_fallbacks[page.rel_html] = len(ledger)

        fb_records = ledger.records
        page_status: RenderStatus = "incomplete" if fb_records else "rendered"
        if fb_records:
            any_incomplete = True
        page_results.append(RenderedPageResult(
            module=page.module,
            rel_html=page.rel_html,
            source_sha256=page.source_sha256,
            render_status=page_status,
            render_error=None,
            fallbacks=fb_records,
            link_count=link_count,
        ))

    # 5. Generate book index.html when in book mode.
    if options.book_mode:
        rendered_files[_INDEX_PATH] = _render_book_index(pages, book_index, options, markup)
        expected_fallbacks[_INDEX_PATH] = 0

    # 6. Post-render site verification (links, anchors, zero JS, zero /Users/ leak, fallback counts).
    site_errors = verify_site(rendered_files, expected_fallbacks=expected_fallbacks)
    if site_errors:
        return PresentationOutput(
            files=MappingProxyType({}),
            page_results=tuple(page_results),
            status="error",
            errors=site_errors,
        )

    # 7. Incomplete pages (fallbacks > 0) must never be published.
    if any_incomplete:
        return PresentationOutput(
            files=MappingProxyType({}),
            page_results=tuple(page_results),
            status="incomplete",
            errors=(),
        )

    return PresentationOutput(
        files=MappingProxyType(rendered_files),
        page_results=tuple(page_results),
        status="rendered",
        errors=(),
    )
