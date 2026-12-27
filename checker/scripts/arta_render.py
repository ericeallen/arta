#!/usr/bin/env python3
"""Format the checker's render document as mathematics: HTML/MathML, LaTeX, or a PDF.

    python3 scripts/arta_render.py FILE.lean [-o OUT.html] [--only NAME|REF ...] [--unchecked]
    python3 scripts/arta_render.py --document DOC.json [-o OUT.html] [--only NAME|REF ...]
    python3 scripts/arta_render.py FILE.lean --latex -o OUT.tex
    python3 scripts/arta_render.py FILE.lean --pdf -o OUT.pdf

A `.lean` file is never read here: `arta-lean dev render-document` checks it and writes its render
document (`render/document.py`), and a refused file has none, so nothing is rendered and the run
exits with the check's code. The page opens with what the check's record says of it: what is proved,
what is only quoted, what is taken as given; with `--unchecked`, that nothing was checked. `--document`
formats a document written before, whose check is not known, so its page says nothing of one and has no
line beside its text. The check's verdict is reported on standard error.

On the web page the proof of a claim, `We claim that p`, stays closed until a click, a link or a
search opens it, and a button opens all; printed, all are open. A browser that does not know CSS's
`::details-content` has no such button, and prints what is closed as closed: there, use `--pdf`.

`-o OUT` creates a new file and refuses any existing destination; omit it to write standard
output. Default mathematics is typeset as written; `--table` selects traditional notation. HTML
uses vendored Temml 0.14.0 under Node.js >= 18.13.0. PDF needs LuaLaTeX with unicode-math,
mdframed, varwidth, STIX Two Text/Math and DejaVu Sans/Mono.
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Mapping, Sequence
from pathlib import Path, PurePosixPath
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # for `ArtaCore`
from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run, run_cli
from publish import PublishError, preflight_new_file, publish_new_file
from render.comment_tex import CommentMathError
from render.document import Document, DocumentError, DroppedContentError, parse_document
from render.hazards import display_hazards
from render.markup import LatexMarkup
from render.mathml import BridgeMissing
from render.notation import DEFAULT_TABLE, load_table, sign_notes, table_namespace
from render.page import PageOptions, cannot_be_set, render_standalone, selectors
from render.provenance import ArtaLeanCheckedClaim, CheckClaim, DraftClaim
from render.site import PageInput, PresentationOptions, PresentationOutput, render

CHECKER: Final = Path(__file__).resolve().parents[1]
CHECK_TIMEOUT_S: Final = 7200  # for a checker that hangs: the longest chapter so far takes nine minutes
JUNK: Final = "fail"  # a file with a value that means nothing is refused, and its page says so in the record
TEXT_ONLY: Final = ("book-required", "empty")  # `check`'s reasons for a file of text alone: it declares no book either


class Refused(Exception):
    """The checker wrote no document: its reasons, and its exit code."""

    def __init__(self, reasons: str, code: int) -> None:
        super().__init__(reasons)
        self.code = code


class NoAnswer(Refused):
    """The checker crashed, hung or wrote something else, so there is no verdict."""


class TextOnly(Refused):
    """The check has nothing against the file but what it has against each file that holds only text."""

    def __init__(self, reasons: str, code: int, source_sha256: str) -> None:
        super().__init__(reasons, code)
        self.source_sha256 = source_sha256


def ask(tool: Path, *arguments: str, stdin: str = "") -> subprocess.CompletedProcess[bytes]:
    """Run `arta-lean ARGUMENTS` in the caller's folder, where it finds a file and its project as `check` does. Whatever ends
    this, an answer, the time limit or a signal, ends the checker and each process that it started."""
    try:
        return run([tool, *arguments], input=stdin.encode("utf-8"), capture_output=True, timeout=CHECK_TIMEOUT_S)
    except subprocess.TimeoutExpired as error:
        raise NoAnswer(f"{arguments[-1]}: the checker gave no answer in {CHECK_TIMEOUT_S} s", 3) from error


def no_answer(done: subprocess.CompletedProcess[bytes], what: str) -> NoAnswer:
    """The error of an answer that WHAT is wrong with, with what the checker said beside it."""
    said = done.stderr.decode("utf-8", errors="replace").strip()
    return NoAnswer(f"the checker {what} (exit {done.returncode})" + (f":\n{said}" if said else ""), done.returncode or 1)


def object_in(done: subprocess.CompletedProcess[bytes]) -> Mapping[str, object]:
    """The JSON object that the checker wrote."""
    try:
        answer = json.loads(done.stdout)
    except ValueError as error:
        raise no_answer(done, "wrote no JSON") from error
    if not isinstance(answer, dict):
        raise no_answer(done, "wrote no JSON object")
    return answer


def page_of(document: Document, claim: CheckClaim | None, *, page: PurePosixPath, title: str,
            only: frozenset[str]) -> PageInput:
    """The page of DOCUMENT with its results in ONLY; an error if it lacks one of them, or holds what hides text."""
    if hazards := [h for text in (title, *(e.text for e in document.elements)) for h in display_hazards(text)]:
        raise ValueError(f"{document.source_label}: display hazard(s): {'; '.join(hazards)}")
    available = selectors(document)
    if unmatched := only - available:
        raise ValueError(f"{document.source_label} has no result {', '.join(sorted(unmatched))}. It has: "
                         f"{', '.join(sorted(available)) or 'none'}")
    return PageInput(document, page, title, claim, only)


def _refusal(envelope: Mapping[str, object], done: subprocess.CompletedProcess[bytes]) -> Refused:
    """Why the checker wrote no document, in its own words."""
    if envelope.get("kind") == "aggregator":
        return Refused("it only imports other files: arta-lean render makes the pages of a book", 2)
    words = next((text for field in ("report", "documentError", "error") if isinstance(text := envelope.get(field), str)), None)
    if words is None:
        return no_answer(done, "gave no document that counts, and no reason")
    code, check, sha256 = done.returncode or 1, envelope.get("check"), envelope.get("sourceSha256")
    reasons = check.get("reasons") if isinstance(check, dict) else None
    codes = [str(reason.get("code") if isinstance(reason, dict) else None) for reason in reasons] \
        if isinstance(reasons, list) else []
    if isinstance(sha256, str) and tuple(sorted(codes)) == TEXT_ONLY:
        return TextOnly(words, code, sha256)
    return Refused(words, code)


def checked_page(source: Path, *, page: PurePosixPath, title: str, only: frozenset[str], unchecked: bool,
                 prose_strict: bool, trust_chunks: str | None, tool: Path) -> PageInput:
    """The page of SOURCE, from the document that the checker writes once it accepts it, and with the claim that its
    record supports; with UNCHECKED, a draft from the document of a file that nobody checked."""
    flags = [f"--junk={JUNK}", *(["--unchecked"] if unchecked else []), *(["--prose-strict"] if prose_strict else []),
             *([] if trust_chunks is None else [f"--trust-chunks={trust_chunks}"])]
    done = ask(tool, "dev", "render-document", *flags, str(source))
    envelope = object_in(done)
    document = envelope.get("document")
    if done.returncode or not isinstance(document, dict):
        raise _refusal(envelope, done)
    claim: CheckClaim = DraftClaim("arta-lean", None, None, "unchecked-flag") if unchecked else \
        ArtaLeanCheckedClaim.of_envelope(envelope, prose_strict=prose_strict, junk_mode=JUNK)
    return page_of(parse_document(json.dumps(document)), claim, page=page, title=title, only=only)


def html_of(pages: Sequence[PageInput], options: PresentationOptions) -> PresentationOutput:
    """The files of PAGES, or an error with every reason why one cannot be made."""
    output = render(pages, options)
    if output.status == "rendered":
        return output
    unset = [cannot_be_set(page.document, formula.line, formula.source, formula.reason)
             for page, result in zip(pages, output.page_results, strict=True) for formula in result.fallbacks]
    raise ValueError("\n".join([*output.errors, *unset]))


def latex_of(page: PageInput, *, table: Path | None, show_justifications: bool) -> str:
    return render_standalone(page.document, LatexMarkup(show_justifications=show_justifications),
                             PageOptions(load_table(table_namespace(page.document), table), page.only_selectors,
                                         show_justifications), page.title, page.claim)


class PdfFailed(RuntimeError):
    """LuaLaTeX could not produce a complete PDF; the diagnostic includes its log."""


# TeX's own report of a page whose contents it could not divide. It writes the PDF all the same,
# with the rest of them below the edge of the paper.
_PAGE_TOO_TALL: Final = re.compile(r"Overfull \\vbox \(([\d.]+)pt too high\) has occurred while \\output is active")


def check_lualatex() -> None:
    if shutil.which("lualatex") is None:
        raise PdfFailed("--pdf needs lualatex on PATH (install TeX Live or MacTeX)")


def typeset_pdf(latex: str) -> bytes:
    """Typeset in scratch, leaving the source's directory untouched; never serve a partial PDF.

    `latex` reads no file: `render/comment_tex.py` sees to that. TeX's own setting, `openin_any`, does nothing since TeX
    Live 2026, and before that its value `p` keeps LuaLaTeX from opening the files of its fonts."""
    check_lualatex()
    with tempfile.TemporaryDirectory(prefix="arta-pdf-") as scratch:
        directory = Path(scratch)
        (directory / "proof.tex").write_text(latex, encoding="utf-8")
        try:
            result = run(
                ["lualatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                 "-file-line-error", "proof.tex"], cwd=directory, capture_output=True,
                env={**git_environment(), "openout_any": "p"}, timeout=120)
        except subprocess.TimeoutExpired as error:
            raise PdfFailed("LuaLaTeX exceeded 120 seconds") from error
        pdf = directory / "proof.pdf"
        log = directory / "proof.log"
        diagnostics = (log.read_bytes() if log.exists() else result.stdout).decode("utf-8", "replace")
        if result.returncode or not pdf.exists() or "Missing character:" in diagnostics:
            errors = result.stderr.decode("utf-8", "replace")
            raise PdfFailed(f"LuaLaTeX failed (exit {result.returncode}):\n{diagnostics}\n{errors}")
        if (tall := _PAGE_TOO_TALL.search(diagnostics)) is not None:
            raise PdfFailed(f"LuaLaTeX set a page {tall[1]}pt taller than its paper holds, so its foot would be cut")
        contents = pdf.read_bytes()
        if not contents.startswith(b"%PDF-"):
            raise PdfFailed("LuaLaTeX did not write a PDF")
        return contents


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("source", nargs="?", type=Path, help="a .lean file, checked by arta-lean")
    inputs.add_argument("--document", type=Path, help="a render document written before (JSON)")
    parser.add_argument("-o", "--output", type=Path,
                        help="the new page to create; refused if it exists; standard output if omitted")
    parser.add_argument("--only", action="append", default=[],
                        help="render only this result, by name or reference, and what its file supposes throughout "
                             "(repeatable)")
    parser.add_argument("--table", type=Path, default=DEFAULT_TABLE,
                        help="opt in to a custom notation table (default: typeset the written notation)")
    parser.add_argument("--show-justifications", action="store_true",
                        help="include each justification beneath its line in print")
    parser.add_argument("--title", help="the page's title (default: the file's name)")
    parser.add_argument("--unchecked", action="store_true",
                        help="ask the checker for the document of a file it does not accept")
    parser.add_argument("--prose-strict", action="store_true", help="check prose strictly")
    parser.add_argument("--tool", type=Path, default=CHECKER / "arta-lean", help=argparse.SUPPRESS)
    formats = parser.add_mutually_exclusive_group()
    formats.add_argument("--latex", action="store_true", help="write LaTeX for LuaLaTeX instead of HTML")
    formats.add_argument("--pdf", action="store_true", help="typeset a PDF with LuaLaTeX (must be installed)")
    args = parser.parse_args()
    if args.document is not None and (args.unchecked or args.prose_strict):
        parser.error("--unchecked and --prose-strict ask the checker; a --document was written before")
    primary: Path = args.document if args.document is not None else args.source
    protected = [primary, *([args.table] if args.table is not None else [])]
    try:
        if args.output is not None:
            preflight_new_file(args.output, protected_sources=protected)
        title = args.title or primary.name.split(".")[0]
        name, only = PurePosixPath("page.html"), frozenset(args.only)
        if args.document is not None:
            page = page_of(parse_document(args.document.read_text(encoding="utf-8")), None, page=name, title=title, only=only)
        else:
            page = checked_page(args.source, page=name, title=title, only=only, unchecked=args.unchecked,
                                prose_strict=args.prose_strict, trust_chunks=None, tool=args.tool)
            verdict = page.claim.check.summary if isinstance(page.claim, ArtaLeanCheckedClaim) else "not checked"
            print(f"arta_render: {args.source}: {verdict}", file=sys.stderr)
        for note in sign_notes(load_table(table_namespace(page.document), args.table)):
            print(f"arta_render: {note}", file=sys.stderr)
        if args.latex or args.pdf:
            latex = latex_of(page, table=args.table, show_justifications=args.show_justifications)
            data = typeset_pdf(latex) if args.pdf else latex.encode("utf-8")
        else:
            data = html_of([page], PresentationOptions(notation_table=args.table)).files[name].encode("utf-8")
        if args.output is None:
            sys.stdout.buffer.write(data)
        else:
            publish_new_file(args.output, data, protected_sources=protected)
        return 0
    except Refused as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return error.code
    except PublishError as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return 2
    except BridgeMissing as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return 2
    except (DocumentError, DroppedContentError, CommentMathError, PdfFailed, ValueError, OSError) as error:
        print(f"arta_render: FAILED: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(run_cli(main))
