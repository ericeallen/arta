#!/usr/bin/env python3
"""Render a ArtaReader file as mathematics: HTML/MathML, LaTeX, or a PDF.

    python3 scripts/arta_render.py FILE.lean [-o OUT.html] [--only NAME|REF ...]
    python3 scripts/arta_render.py FILE.lean --pdf -o OUT.pdf
    python3 scripts/arta_render.py FILE.lean --latex -o OUT.tex
    python3 scripts/arta_render.py DIR -o OUTDIR
    python3 scripts/arta_render.py --stdin --path FILE.lean     (the VS Code preview)

The Lean file is only read. The page needs no script and loads nothing. A published page reads its sentences and formulas from Lean's parse: Lean
elaborates the file (`scripts/render/ParseTrees.lean`), so its
imports must be built (`lake build`). `--text` reads them from the file's text instead, as the
preview does, which needs no build; `--trees FILE.jsonl` takes a parse written before.
`--unknown` lists formulas the readers could not read and how each formula was read.
A formula neither reader can read is set as its source, and the run fails (exit 1) after writing
the page, naming each such formula on standard error, so that no caller mistakes a page with
unread mathematics for a finished one. Only the live preview, `--stdin`, whose page is the
editor's view of a text being written, shows it and exits 0.
Default mathematics preserves the written names, binders, relations, and application syntax;
`--table` explicitly selects traditional notation and also reports names its table lacks. HTML needs
Temml installed once: `npm ci` in scripts/render/mathml. LaTeX and PDF need no Temml; PDF needs
LuaLaTeX with unicode-math, mdframed, varwidth, STIX Two Text/Math and DejaVu Sans/Mono
(TeX Live or MacTeX).
"""

from __future__ import annotations

import argparse
import os
import sys
import subprocess
import tempfile
from pathlib import Path
from typing import Final

from collections import Counter

from render.comment_tex import CommentMathError
from render.declared import declared_in_text
from render.lean_syntax import (LeanFailed, LeanFormulas, StaleTrees, Syntax, lean_trees, parsed_options,
                                parsed_token_spans, read_declared, read_trees, validate_tree_tail)
from render.lean_terms import declared_notation
from render.mathml import BridgeMissing
from render.notation import DEFAULT_TABLE, load_table
from render.options import OptionKey
from render.page import document_selectors, render_latex, render_page
from render.proof_text import UnsupportedStatement, read_document, text_option_settings
from render.source_comments import (AmbiguousProvenance, LexError, PublicationMask, mask_comments_and_literals,
                                    publication_comments)
from render.surface import Surface
from render.token_check import DroppedToken


# Unicode's bidirectional controls (`Bidi_Control`), which reorder the text around them, and the
# invisible characters, which hide a difference between texts that look alike: either can make a
# page display otherwise than Lean reads its source (Trojan source). Every command of `arta`
# that reads a source refuses the same characters (`displayHazard?` in ArtaCli.lean).
BIDI_CONTROLS: Final = frozenset((0x061C, 0x200E, 0x200F, *range(0x202A, 0x202F),
                                  *range(0x2066, 0x206A)))
INVISIBLE: Final = frozenset((0x200B, 0x200C, 0x200D, *range(0x2060, 0x2065), 0xFEFF))


class HiddenText(ValueError):
    """A text holds characters that can make its page display otherwise than Lean reads it."""


def display_hazards(text: str) -> list[str]:
    """Each bidirectional control and invisible character in `text`, where `arta check` names
    it: `line 4: U+202E, a bidirectional control, at column 41`. A byte order mark that begins the
    text is not part of it."""
    found: list[str] = []
    for number, line in enumerate(text.split("\n"), 1):
        for column, char in enumerate(line, 1):
            code = ord(char)
            kind = ("a bidirectional control" if code in BIDI_CONTROLS
                    else "an invisible character" if code in INVISIBLE else None)
            if kind is not None and (number, column, char) != (1, 1, "\ufeff"):
                found.append(f"line {number}: U+{code:04X}, {kind}, at column {column}")
    return found


class UnmatchedSelectors(ValueError):
    """A requested declaration name or reference does not occur in the input."""


class UndisclosedOptions(ValueError):
    """The completed page omitted an option command present in its Lean source."""


def validate_selectors(only: frozenset[str], available: frozenset[str]) -> None:
    """Check the complete request before any export replaces a reader's existing page."""
    unmatched = only - available
    if unmatched:
        missing = ", ".join(repr(selector) for selector in sorted(unmatched))
        choices = ", ".join(sorted(available)) or "(none)"
        raise UnmatchedSelectors(f"unmatched selector(s): {missing}; "
                                 f"available names/references: {choices}")


def render_text(text: str, title: str, table_path: Path | None, only: frozenset[str],
                standalone: bool = True, trees: str | None = None, *, latex: bool = False,
                show_justifications: bool = False, source_path: Path | None = None
                ) -> tuple[str, set[str], list[str], Counter[str]]:
    """The page for a file's `text`; its formulas read from Lean's parse `trees` when given,
    else from the text, with the notation each says the file's scope declares. A text holding a
    bidirectional control or an invisible character (`display_hazards`) has no page: the live
    preview reads no parse that would refuse it."""
    hazards = display_hazards(text)
    if hazards:
        where = source_path or Path("<input>")
        raise HiddenText("\n".join(f"{where}: {hazard}: it can make the page display differently "
                                   "from what Lean reads; remove it" for hazard in hazards))
    syntax = read_trees(trees) if trees is not None else None
    tokens = parsed_token_spans(text, syntax) if syntax is not None else None
    mask = PublicationMask.of(text, tokens) if tokens is not None else None
    with publication_comments(mask):
        reported = read_declared(trees) if trees is not None else None
        with declared_notation(reported if reported is not None
                               else declared_in_text(text, source_path)):
            return _render_text(text, title, table_path, only, standalone, trees, syntax, tokens,
                                latex=latex, show_justifications=show_justifications,
                                source_path=source_path)


def _render_text(text: str, title: str, table_path: Path | None, only: frozenset[str],
                 standalone: bool, trees: str | None, syntax: list[Syntax] | None,
                 tokens: tuple[tuple[int, int], ...] | None, *, latex: bool,
                 show_justifications: bool, source_path: Path | None
                 ) -> tuple[str, set[str], list[str], Counter[str]]:
    if trees is None:
        mask_comments_and_literals(text, strict=True)
    parsed = parsed_options(text, syntax) if syntax is not None else None
    read_options = parsed.within if parsed is not None else text_option_settings
    expected = parsed.settings if parsed is not None else read_options(text, 1)
    try:
        document = read_document(text, read_options=read_options, tokens=tokens)
    except UnsupportedStatement as error:
        error.locate(source_path or Path("<input>"))
        raise
    validate_selectors(only, document_selectors(document))
    table = load_table(document.namespace, table_path)
    surface = Surface.of(text)
    render = render_latex if latex else render_page
    lean = LeanFormulas.of(text, syntax) if syntax is not None else None
    if lean is not None:
        surface.parsed.update(lean.surface)
        surface.parsed_labels.update(lean.labels)
        surface.slashes.update(lean.slashes)
    try:
        if lean is None:
            page, formulas = render(document, table, title, only, standalone,
                                    show_justifications=show_justifications, surface=surface,
                                    read_options=read_options)
        else:
            page, formulas = render(document, table, title, only, standalone,
                                    read=lean.read, split=lean.segments,
                                    show_justifications=show_justifications, surface=surface,
                                    read_options=read_options)
    except DroppedToken as error:
        error.locate(text, source_path or Path("<input>"))
        raise
    except UnsupportedStatement as error:
        error.locate(source_path or Path("<input>"))
        raise
    disclosed: Counter[OptionKey] = Counter()
    for disclosure, commands in formulas.option_disclosures.items():
        copies = page.count(disclosure)
        for command in commands:
            disclosed[command] += copies
    missing = Counter(setting.key for setting in expected) - disclosed
    if missing:
        diagnostics = "; ".join(f"line {line}: set_option {name} ({count} undisclosed)"
                                for (line, name, _header), count in sorted(missing.items()))
        raise UndisclosedOptions(f"{source_path or '<input>'}: FAILED: {diagnostics}")
    return page, formulas.typesetter.unknown, formulas.unparsed, lean.counts if lean else Counter()


def render_file(file: Path, title: str, args: argparse.Namespace, only: frozenset[str]
                ) -> tuple[str, set[str], list[str], Counter[str]]:
    text = file.read_text(encoding="utf-8")
    trees: str | None = None
    if args.trees is not None:
        trees = args.trees.read_text(encoding="utf-8")
        validate_tree_tail(text, read_trees(trees))
    elif not args.text:
        trees = lean_trees(file, args.project)
    return render_text(text, title, args.table, only, trees=trees,
                       latex=args.latex or args.pdf,
                       show_justifications=args.show_justifications, source_path=file)


def _title(path: Path) -> str:
    return path.stem if path.name else "ArtaReader"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("source", nargs="?", type=Path, help="a .lean file or a directory of them")
    parser.add_argument("-o", "--output", type=Path, help="the page (or, for a directory, the "
                        "directory of pages) to write; standard output if omitted")
    parser.add_argument("--only", action="append", default=[],
                        help="render only this result, by name or reference (repeatable)")
    parser.add_argument("--table", type=Path, default=DEFAULT_TABLE,
                        help="opt in to a custom notation table (default: typeset the written notation)")
    parser.add_argument("--show-justifications", action="store_true",
                        help="include each justification beneath its line in print")
    parser.add_argument("--stdin", action="store_true", help="read the file's text from stdin")
    parser.add_argument("--path", type=Path, help="with --stdin, the file the text is from")
    parser.add_argument("--title", help="the page's title (default: the file's name)")
    parser.add_argument("--unknown", action="store_true",
                        help="list, on standard error, what the table and the readers did not "
                        "cover, and how many formulas and sentences each reader read")
    parser.add_argument("--text", action="store_true",
                        help="read formulas from the file's text, not Lean's parse (no build needed)")
    parser.add_argument("--trees", type=Path,
                        help="a file's parse trees, written before by scripts/render/ParseTrees.lean")
    parser.add_argument("--project", type=Path,
                        help="the Lake project whose build Lean uses (default: the file's own)")
    formats = parser.add_mutually_exclusive_group()
    formats.add_argument("--latex", action="store_true", help="write LaTeX for LuaLaTeX instead of HTML")
    formats.add_argument("--pdf", action="store_true", help="typeset a PDF with LuaLaTeX (must be installed)")
    args = parser.parse_args()
    only = frozenset(args.only)
    try:
        if args.stdin:
            if args.pdf and args.trees is None:
                parser.error('--stdin --pdf requires --trees from Lean for the input')
            path = args.path or Path("stdin.lean")
            text = sys.stdin.read()
            trees = args.trees.read_text(encoding='utf-8') if args.trees is not None else None
            if trees is not None:
                validate_tree_tail(text, read_trees(trees))
            page, unknown, unparsed, _ = render_text(text, args.title or _title(path),
                                                     args.table, only, latex=args.latex or args.pdf,
                                                     trees=trees, show_justifications=args.show_justifications,
                                                     source_path=path)
            _emit(page, args.output, pdf=args.pdf)
            _report(args.unknown, unknown, unparsed, Counter())
            return 0
        if args.source is None:
            parser.error("give a .lean file or directory, or --stdin")
        if args.source.is_dir():
            if args.output is None:
                parser.error("a directory needs -o OUTDIR")
            if args.trees is not None:
                parser.error("--trees is one file's parse; give the file")
            failed: list[Path] = []
            unread_files = 0
            files = tuple(file for file in sorted(args.source.rglob("*.lean"))
                          if ".lake" not in file.parts)
            # Select against the whole directory first: a name need not occur in each file,
            # and a typo must not leave earlier exports replaced before it is diagnosed.
            selections: dict[Path, frozenset[str]] = {}
            if only:
                for file in files:
                    try:
                        selections[file] = document_selectors(read_document(file.read_text(encoding="utf-8")))
                    except Exception as error:
                        print(f"{file}: FAILED: {type(error).__name__}: {error}", file=sys.stderr, flush=True)
                        failed.append(file)
                if failed:
                    print(f"arta_render: {len(failed)} file(s) failed, 0 with "
                          "formulas not read", file=sys.stderr)
                    return 1
            validate_selectors(only, frozenset(selector for names in selections.values()
                                               for selector in names))
            for file in files:
                selected = only & selections[file] if only else only
                if only and not selected:
                    continue
                relative = file.relative_to(args.source).with_suffix(".pdf" if args.pdf else ".tex" if args.latex else ".html")
                try:
                    page, unknown, unparsed, counts = render_file(file, _title(file), args, selected)
                    target = args.output / relative
                    _emit(page, target, pdf=args.pdf)
                except BridgeMissing:
                    raise
                except Exception as error:  # one file's failure is reported, and fails the run
                    print(f"{file}: FAILED: {type(error).__name__}: {error}", file=sys.stderr, flush=True)
                    failed.append(file)
                    continue
                print(f"{file} -> {target}", file=sys.stderr, flush=True)
                _report(args.unknown, unknown, unparsed, counts)
                if unparsed:
                    _unread(unparsed, args.unknown, file)
                    unread_files += 1
            if failed or unread_files:
                print(f"arta_render: {len(failed)} file(s) failed, {unread_files} with "
                      "formulas not read", file=sys.stderr)
                return 1
            return 0
        page, unknown, unparsed, counts = render_file(args.source, args.title or _title(args.source),
                                                      args, only)
        _emit(page, args.output, pdf=args.pdf)
        _report(args.unknown, unknown, unparsed, counts)
        if unparsed:
            _unread(unparsed, args.unknown, args.source)
            return 1
        return 0
    except (UnmatchedSelectors, UndisclosedOptions, StaleTrees, AmbiguousProvenance,
            UnsupportedStatement) as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return 1
    except LexError as error:
        print(f"arta_render: FAILED: {error}", file=sys.stderr)
        return 1
    except (DroppedToken, CommentMathError) as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return 1
    except PdfFailed as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return 1
    except BridgeMissing as error:
        print(f"arta_render: {error}", file=sys.stderr)
        return 2
    except LeanFailed as error:
        print(f"arta_render: {error}\n(fix the reported Lean errors or build missing imports; "
              "--text gives an unchecked preview)", file=sys.stderr)
        return 1
    except HiddenText as error:
        for line in str(error).splitlines():
            print(f"arta_render: {line}", file=sys.stderr)
        return 1


class PdfFailed(RuntimeError):
    """LuaLaTeX could not produce a complete PDF; the diagnostic includes its log."""


def typeset_pdf(latex: str) -> bytes:
    """Typeset in scratch, leaving the source's directory untouched; never serve a partial PDF."""
    with tempfile.TemporaryDirectory(prefix="arta-pdf-") as scratch:
        directory = Path(scratch)
        (directory / "proof.tex").write_text(latex, encoding="utf-8")
        try:
            result = subprocess.run(
                ["lualatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                 "-file-line-error", "proof.tex"], cwd=directory, capture_output=True,
                env={**os.environ, "openin_any": "p", "openout_any": "p"},
                text=True, encoding="utf-8", errors="replace", timeout=120, check=False)
        except FileNotFoundError as error:
            raise PdfFailed("--pdf needs lualatex on PATH (install TeX Live or MacTeX)") from error
        except subprocess.TimeoutExpired as error:
            raise PdfFailed("LuaLaTeX exceeded 120 seconds") from error
        pdf = directory / "proof.pdf"
        log = directory / "proof.log"
        diagnostics = log.read_text(encoding="utf-8", errors="replace") if log.exists() else result.stdout
        if result.returncode or not pdf.exists() or "Missing character:" in diagnostics:
            raise PdfFailed(f"LuaLaTeX failed (exit {result.returncode}):\n{diagnostics}\n{result.stderr}")
        contents = pdf.read_bytes()
        if not contents.startswith(b"%PDF-"):
            raise PdfFailed("LuaLaTeX did not write a PDF")
        return contents


def _emit(page: str, output: Path | None, *, pdf: bool = False) -> None:
    if pdf:
        contents = typeset_pdf(page)
        if output is None:
            sys.stdout.buffer.write(contents)
        else:
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(contents)
        return
    if output is None:
        sys.stdout.write(page)
    else:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(page, encoding="utf-8")


def _unread(unparsed: list[str], reported: bool, file: Path) -> None:
    """A page with formulas neither reader read fails its run: each is named (once, if `--unknown`
    named it already), then the count."""
    if not reported:
        for source in unparsed:
            print(f"not read: {source}", file=sys.stderr)
    print(f"arta_render: {file}: {len(unparsed)} formula(s) not read, set as their source",
          file=sys.stderr, flush=True)


def _report(wanted: bool, unknown: set[str], unparsed: list[str], counts: Counter[str]) -> None:
    if not wanted:
        return
    if counts:
        print("read: " + ", ".join(f"{n} {what}" for what, n in sorted(counts.items())),
              file=sys.stderr)
    for name in sorted(unknown):
        print(f"no table entry: {name}", file=sys.stderr)
    for source in unparsed:
        print(f"not read: {source}", file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main())
