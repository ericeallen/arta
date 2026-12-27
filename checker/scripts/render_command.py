#!/usr/bin/env python3
"""`arta-lean render FILE`: a web page of a checked chapter, or a folder with the pages of a checked book.

The launcher, `checker/arta-lean`, runs this script in the author's folder. No `.lean` file is read here. The checker
says whether FILE is a chapter or a book, and which chapters a book has (`dev chapters`). It checks each of them as
`check` does and writes its render document (`dev render-document`), and at last it says whether a file has changed
since it was read (`dev verify-digests`). `render/` makes the pages, and `publish.py` writes them, whole or not at all.

On the way the run speaks on standard error; the line that says what it wrote is on standard output. It exits with the
check's own code when a check refuses; with 2 for a command that cannot be done as it was given, or a place that cannot
be written; with 3 when a program is missing or a check does not end; and with 1 when no page can be made of what was
checked. `arta-lean render --help` shows the options (`usages` in `ArtaMain.lean`).
"""
from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
import json
from pathlib import Path, PurePosixPath
import sys
import time
from typing import Final, Literal, NoReturn

sys.path[:0] = map(str, Path(__file__).resolve().parents[:2])  # `python3 -I` leaves them out
from ArtaCore.processes import run_cli  # noqa: E402
from arta_render import (  # noqa: E402
    CHECKER, NoAnswer, PdfFailed, Refused, TextOnly, ask, check_lualatex, checked_page, html_of, latex_of, no_answer,
    object_in, typeset_pdf,
)
from render.mathml import BridgeMissing, check_node, verify_vendored_temml  # noqa: E402
from render.notation import DEFAULT_TABLE  # noqa: E402
from render.page import contents_of  # noqa: E402
from render.provenance import TextOnlyClaim  # noqa: E402
from render.publish import PublishError, preflight_absent_path, publish_new_file, publish_presentation  # noqa: E402
from render.site import PageInput, PresentationOptions  # noqa: E402

COMMAND: Final = "arta-lean render"
FRONT_PAGE: Final = PurePosixPath("index.html")
INCONCLUSIVE: Final = 3  # the exit code of a check that ends without a verdict


class Stop(Exception):
    """Why the run ends without a page, and its exit code."""

    def __init__(self, words: str, code: int) -> None:
        super().__init__(words)
        self.code = code


def say(line: str) -> None:
    print(line, file=sys.stderr)  # line by line, also into a pipe or a file


# ---------------------------------------------------------------------------------------------
# What the author asks for.


@dataclass(frozen=True)
class Request:
    file: Path
    out: Path | None
    only: frozenset[str]
    draft: bool
    pdf: bool
    trust_chunks: str | None
    tool: Path


class _Arguments(argparse.ArgumentParser):
    def error(self, message: str) -> NoReturn:
        self.exit(2, f"{COMMAND}: {message}. See {COMMAND} --help.\n")


def command_line() -> argparse.ArgumentParser:
    """The options, which `usages` in `ArtaMain.lean` shows the author: `test_command.py` compares the two."""
    parser = _Arguments(prog=COMMAND, add_help=False, allow_abbrev=False)
    parser.add_argument("file", metavar="FILE", type=Path)
    parser.add_argument("-o", dest="out", type=Path)
    parser.add_argument("--only", action="append", default=[])
    parser.add_argument("--draft", action="store_true")
    parser.add_argument("--pdf", action="store_true")
    parser.add_argument("--trust-chunks", action="append", default=[])
    parser.add_argument("--tool", type=Path, default=CHECKER / "arta-lean",
                        help=argparse.SUPPRESS)  # for the tests: another checker
    return parser


def request(argv: Sequence[str]) -> Request:
    parser = command_line()
    args = parser.parse_args(argv)
    if args.draft and args.trust_chunks:
        parser.error("--trust-chunks goes to the check, and --draft leaves the check out")
    return Request(args.file, args.out, frozenset(args.only), args.draft, args.pdf,
                   ",".join(args.trust_chunks) or None, args.tool)


# ---------------------------------------------------------------------------------------------
# What FILE is.


@dataclass(frozen=True)
class Chapter:
    """A file that becomes a page. `name` is what the run calls it, its module in a book. `left_out` are the modules of
    the book's project that it imports and the book does not, such as a chapter that the author forgot."""
    path: Path
    name: str
    page: PurePosixPath
    left_out: tuple[str, ...]


@dataclass(frozen=True)
class Digest:
    """A file as the checker read it: a row for `arta-lean dev verify-digests`."""
    path: Path
    sha256: str
    kind: Literal["chapter", "aggregator"]


@dataclass(frozen=True)
class Book:
    """A file that only imports: its chapters in their order; that file, and the others of its kind that it imports; the
    modules of those that lead to no chapter, such as a preface in a plain comment; and the modules that it imports from
    other projects."""
    chapters: tuple[Chapter, ...]
    import_files: tuple[Digest, ...]
    pageless: tuple[str, ...]
    elsewhere: tuple[str, ...]


def _text(value: object) -> str:
    if not isinstance(value, str):
        raise ValueError(f"not a text: {value!r}")
    return value


def _list(value: object) -> list[object]:
    if not isinstance(value, list):
        raise ValueError(f"not a list: {value!r}")
    return value


def _fields(value: object, *names: str) -> list[object]:
    """The fields NAMES of VALUE, an object that has no others."""
    if not isinstance(value, dict) or set(value) != set(names):
        raise ValueError(f"not an object with {', '.join(names)} alone: {value!r}")
    return [value[name] for name in names]


def _chapter(row: object) -> Chapter:
    module, path, left_out = _fields(row, "module", "path", "leftOut")
    return Chapter(Path(_text(path)), _text(module), PurePosixPath(f"{module}.html"), tuple(map(_text, _list(left_out))))


def _import_file(row: object) -> Digest:
    path, sha256 = _fields(row, "path", "sha256")
    return Digest(Path(_text(path)), _text(sha256), "aggregator")


def _book(answer: object) -> Book:
    _, chapters, import_files, pageless, elsewhere = _fields(
        answer, "kind", "chapters", "importFiles", "pageless", "elsewhere")
    return Book(tuple(map(_chapter, _list(chapters))), tuple(map(_import_file, _list(import_files))),
                tuple(map(_text, _list(pageless))), tuple(map(_text, _list(elsewhere))))


def contents(file: Path, tool: Path) -> Chapter | Book:
    """What the checker says that FILE is; or its error, such as a chapter that is missing."""
    path = file.absolute()
    done = ask(tool, "dev", "chapters", str(path))
    answer = object_in(done)
    if done.returncode and isinstance(words := answer.get("error"), str):
        raise Refused(words, done.returncode)
    try:
        if done.returncode == 0 and answer == {"kind": "chapter"}:
            return Chapter(path, str(file), PurePosixPath("page.html"), ())
        if done.returncode == 0 and answer.get("kind") == "book":
            return _book(answer)
        raise ValueError(str(answer))
    except ValueError as error:
        raise no_answer(done, f"does not say what {file} is: {error}") from error


def name_what_gets_no_page(book: Book) -> None:
    """Say which modules BOOK or its chapters import without a page of their own, so that none is lost unseen."""
    left_out = dict.fromkeys(module for chapter in book.chapters for module in chapter.left_out)
    for why, modules, advice in (
            ("is not in this project", book.elsewhere, ""),
            ("only a chapter imports", left_out, ""),
            ("holds only imports and plain comments, /- … -/", book.pageless, ". Text in /-! … -/ makes a page.")):
        if modules:
            say(f"No page for what {why}: {', '.join(modules)}{advice}")


def destination(asked: Request, what: Chapter | Book) -> Path:
    """The new file or folder, which must not exist: `-o`, or a name after FILE's in the author's folder. An option
    that is for a chapter is refused for a book, and so is a book without a page."""
    if isinstance(what, Book):
        if not what.chapters:
            raise Stop(f"{asked.file} imports no chapter of its own project, so there is no page to make.", 2)
        for option, given in (("--pdf", asked.pdf), ("--only", asked.only)):
            if given:
                raise Stop(f"{option} is for one chapter, and {asked.file} is a book. Give a chapter, such as "
                           f"{what.chapters[0].path}", 2)
        for chapter in what.chapters:
            if chapter.page.name.casefold() == FRONT_PAGE.name:
                raise Stop(f"{chapter.path}: the page of a chapter named {chapter.name} would take the place of the "
                           f"front page, {FRONT_PAGE}. Give the chapter another name.", 2)
    ending = "-html" if isinstance(what, Book) else ".pdf" if asked.pdf else ".html"
    out = asked.out or Path(f"{asked.file.stem}{ending}")
    try:
        preflight_absent_path(out)
    except PublishError as error:
        raise Stop(f"{error}. Give another name with -o.", 2) from error
    return out


# ---------------------------------------------------------------------------------------------
# The run.


def _programs(pdf: bool) -> None:
    """The programs that make the pages are there; without them no check is worth its time."""
    try:
        if pdf:
            check_lualatex()
        else:
            verify_vendored_temml()
            check_node()
    except (BridgeMissing, PdfFailed) as error:
        raise Stop(str(error), 3) from error


def _changed(paths: Sequence[str]) -> ValueError:
    """The error of files that are not as the checker read them."""
    return ValueError("\n".join([*(f"{path} has changed since it was read." for path in paths), "Run the command again."]))


def _made(chapter: Chapter, asked: Request, *, in_book: bool) -> tuple[PageInput, str]:
    """The page of CHAPTER, and how its check ended."""
    def page(*, unchecked: bool) -> PageInput:
        return checked_page(chapter.path, page=chapter.page, title=chapter.path.stem, only=asked.only,
                            unchecked=unchecked, prose_strict=False, trust_chunks=asked.trust_chunks, tool=asked.tool)
    if asked.draft:
        return page(unchecked=True), "read"
    try:
        return page(unchecked=False), "accepted"
    except TextOnly as refusal:
        if not in_book:
            raise Refused(f"{refusal}\n{chapter.name} holds text, so it was taken for a chapter. The file of a book holds "
                          "only imports and plain comments, /- … -/.", refusal.code) from refusal
        text = page(unchecked=True)
        if text.source_sha256 != refusal.source_sha256:
            raise _changed([str(chapter.path)]) from refusal
        if not text.document.holds_only_text:
            raise
        return replace(text, claim=TextOnlyClaim("arta-lean", None, None)), "text only"


def _check_part(chapter: Chapter, page: PageInput, file: Path) -> None:
    """A title makes a chapter of a file that only imports a part of the book FILE, and the book would lack that part."""
    if chapter.left_out and contents_of(page.document).shows_only_text:
        raise ValueError(f"{chapter.path} holds only text, and the book has no page of what it imports: "
                         f"{', '.join(chapter.left_out)}. Import them in {file} too, or put the text in a chapter that "
                         "does not import them.")


def _pages(chapters: Sequence[Chapter], asked: Request, *, in_book: bool) -> tuple[PageInput, ...]:
    """The page of each chapter, with a line as its check starts and one as it ends. The first without a page ends the
    run, since nothing can come of it."""
    pages: list[PageInput] = []
    for number, chapter in enumerate(chapters, start=1):
        at, ended = f"[{number}/{len(chapters)}] {chapter.name}", "no page"
        say(f"{at}: {'reading, without a check' if asked.draft else 'checking'}")
        start = time.monotonic()
        try:
            page, how = _made(chapter, asked, in_book=in_book)
            _check_part(chapter, page, asked.file)
            pages.append(page)
            ended = how
        except (Refused, ValueError) as error:
            if isinstance(error, Refused):
                ended = "no answer" if isinstance(error, NoAnswer) else \
                    "no verdict" if error.code == INCONCLUSIVE else "refused"
            later = len(chapters) - number
            rest = "" if later == 0 else "The later chapter was not checked. " if later == 1 else \
                f"The {later} later chapters were not checked. "
            raise Stop(f"{error}\n{rest}Nothing is written.", error.code if isinstance(error, Refused) else 1) from error
        finally:
            say(f"{at}: {ended} ({time.monotonic() - start:.0f} s)")
    return tuple(pages)


def _check_unchanged(read: Sequence[Digest], tool: Path) -> None:
    done = ask(tool, "dev", "verify-digests", stdin=json.dumps(
        [{"path": str(each.path), "sha256": each.sha256, "kind": each.kind} for each in read]))
    changed = object_in(done).get("changed")
    if not isinstance(changed, list) or not all(isinstance(path, str) for path in changed) or \
            bool(changed) != bool(done.returncode):
        raise no_answer(done, "does not say which files have changed")
    if changed:
        raise _changed(changed)


def run(asked: Request) -> str:
    """Make the pages that are ASKED for, and say what was written."""
    try:
        what = contents(asked.file, asked.tool)
    except Refused as error:
        raise Stop(str(error), error.code) from error
    if isinstance(what, Book):
        name_what_gets_no_page(what)
        chapters, import_files, in_book = what.chapters, what.import_files, True
    else:
        chapters, import_files, in_book = (what,), (), False
    out = destination(asked, what)
    _programs(asked.pdf)
    pages = _pages(chapters, asked, in_book=in_book)
    say("Making the pages")
    try:
        made = typeset_pdf(latex_of(pages[0], table=DEFAULT_TABLE, show_justifications=False)) if asked.pdf else \
            html_of(pages, PresentationOptions(book_mode=in_book, book_title=asked.file.stem))
        _check_unchanged([*(Digest(chapter.path, page.source_sha256, "chapter")
                            for chapter, page in zip(chapters, pages, strict=True)), *import_files], asked.tool)
    except (NoAnswer, PdfFailed, ValueError) as error:
        raise Stop(f"{error}\nNothing is written.", error.code if isinstance(error, NoAnswer) else 1) from error
    try:
        if isinstance(made, bytes):
            publish_new_file(out, made)
        else:
            publish_presentation(made, out, book_mode=in_book)
    except PublishError as error:
        raise Stop(str(error), 2) from error
    if not in_book:
        return f"Wrote {out}. To read it, open it in a {'PDF viewer' if asked.pdf else 'web browser'}."
    count = f"{len(chapters)} {'chapter' if len(chapters) == 1 else 'chapters'}"
    return f"Wrote {out} ({count}). To read it, open {out / FRONT_PAGE} in a web browser."


def main(argv: Sequence[str]) -> int:
    try:
        written = run(request(argv))
    except Stop as stop:
        say(str(stop))
        return stop.code
    print(written)
    return 0


if __name__ == "__main__":
    sys.exit(run_cli(lambda: main(sys.argv[1:])))
