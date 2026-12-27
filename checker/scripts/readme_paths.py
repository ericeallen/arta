"""Check that the commands which a page prints name paths that its reader has.

    python3 -m scripts.readme_paths    # from checker/

A reader has the files that Git tracks, and what a command makes below `.cache/`. The commands are those of the shell
blocks and those in a line of text, such as `bash tests/run.sh`. A word of a command with a slash is a path, but not
an absolute one, a URL, one that begins with a variable, or a file of the reader's own, whose name begins with `My`.

A path counts from the page's folder, from every folder above it, and from a folder that the page has entered: after
`git clone` of this repository and `cd arta/checker`, from `checker/`.

A page may print a command that the public repository cannot run, if it says so: one paragraph has "public repository"
with "not" or "neither", and names in backquotes the path, a folder or a pattern that holds it, or the option whose
operand it is.
"""
from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from fnmatch import fnmatchcase
from pathlib import Path
import posixpath
import re
import shlex
import sys
from typing import Final

from ArtaCore.processes import output

ROOT: Final = Path(__file__).resolve().parents[2]
CLONE: Final = "https://github.com/ericeallen/arta"
# The words that begin a command in a line of text, beside the files of the repository.
PROGRAMS: Final = frozenset({"bash", "sh", "python3", "lake", "npm", "uv"})
# The option with which a build script prints the paths that it reads.
LIST_PATHS: Final = "--archive-paths"

# What the commands of the pages find or leave below `.cache/`, and the file that makes it there: a script, or the
# page itself, whose commands do.
MADE: Final[Mapping[str, str]] = {
    "arta-kernel": "engine/engine/kernel/build.sh",
    "ch6a-draft.jsonl": "engine/engine/almanac/README.md",
    "con-agua": "engine/engine/kernel/README.md",
    "examples": "checker/README.md",
    "manifest.json": "checker/scripts/README.md",
    "public-check-book": "engine/engine/runtime/README.md",
    "release-asset": "engine/engine/runtime/README.md",
}


@dataclass(frozen=True)
class Known:
    """A page that prints such a command and does not say so yet: the paths, why they are absent, and what ends it."""
    paths: frozenset[str]
    reason: str
    until: str


KNOWN: Final[Mapping[str, Known]] = {
    "engine/engine/closer/worker/README.md": Known(
        frozenset(f"ArtaWorker/{name}.lean" for name in ("Auxiliaries", "Main", "Request", "Responder", "Rows")),
        "the engine's export leaves out the worker's own modules, which build.sh compiles",
        "the next export of the engine, which has them"),
    "engine/engine/kernel/README.md": Known(
        frozenset({".cache/step0b/native-macos"}),
        "only the engine's own repository can make the chapter that the suite takes",
        "the next export of the engine, whose page says to run the suite without it"),
}


@dataclass(frozen=True)
class Tree:
    """The files that Git tracks, and for each script that can list them the paths that it reads."""
    files: frozenset[str]
    reads: Mapping[str, tuple[str, ...]]

    def has(self, path: str) -> bool:
        return path in self.files or path == "." or any(file.startswith(f"{path}/") for file in self.files)


@dataclass(frozen=True)
class Missing:
    page: str
    line: int
    path: str  # as the command names it


@dataclass(frozen=True)
class Checked:
    paths: int
    made: frozenset[str]  # the names below `.cache/` that a command uses
    missing: tuple[Missing, ...]


@dataclass(frozen=True)
class Command:
    line: int
    words: tuple[str, ...]


def spans(text: str) -> Iterator[tuple[int, str]]:
    """The code spans of a paragraph, each with the number of line breaks before it."""
    for span in re.finditer(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)", text, re.DOTALL):
        yield text.count("\n", 0, span.start()), " ".join(span[2].split())


def simple_commands(line: str) -> Iterator[tuple[str, ...]]:
    """The commands of one line of a shell block. A redirection stays among the words."""
    lexer = shlex.shlex(line, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    command: list[str] = []
    for word in lexer:
        if set(word) <= set("();|&"):
            yield tuple(command)
            command = []
        else:
            command.append(word)
    yield tuple(command)


def read_page(text: str) -> tuple[list[Command], list[tuple[int, str]]]:
    """The commands of the shell blocks of a page, and its paragraphs, each with the line on which it begins."""
    commands: list[Command] = []
    paragraphs: list[tuple[int, str]] = []
    fence, shell, held, start = "", False, "", 0  # `held` is a command so far, which began on line `start`
    for number, line in enumerate(text.splitlines(), 1):
        opening = re.match(r" *(`{3,}|~{3,}) *(\w*)", line)
        if fence:
            if line.strip() == fence:
                fence = ""
            elif shell:
                start = start if held else number
                held += line.removesuffix("\\") + " "
                if not line.endswith("\\"):
                    commands.extend(Command(start, words) for words in simple_commands(held) if words)
                    held = ""
        elif opening:
            fence, shell = opening[1], opening[2] in ("sh", "bash")
            paragraphs.append((number + 1, ""))
        elif not line.strip() or not paragraphs:
            paragraphs.append((number + (not line.strip()), line))
        else:
            first, paragraph = paragraphs[-1]
            paragraphs[-1] = (first, f"{paragraph}\n{line}" if paragraph else line)
    return commands, [(first, paragraph) for first, paragraph in paragraphs if paragraph.strip()]


def operands(words: Sequence[str]) -> Iterator[tuple[str, str]]:
    """The paths in one command, each with the word before it."""
    for before, word in zip(("", *words), words):
        path = word.rpartition("=")[2] if re.match(r"[-\w]+=", word) else word
        # A variable inside a path leaves the folder before it.
        path = re.sub(r"[^/]*[$*{].*", "", path, flags=re.DOTALL)
        if (("/" in path or before == "cd") and not re.search(r"[:\s]", path)
                and not path.startswith(("/", "~", "-", "$", "My"))):
            yield before, path


def under(folders: Iterable[str], path: str) -> set[str]:
    """`path` from each of the folders, as a path from the root of the repository."""
    return {full for folder in folders if not (full := posixpath.normpath(posixpath.join(folder, path))).startswith("..")}


def says_so(paragraphs: Iterable[tuple[int, str]], option: str, wanted: set[str], folders: Iterable[str]) -> bool:
    """Whether the page says that the public repository lacks one of the paths that are `wanted`."""
    for _, paragraph in paragraphs:
        if re.search(r"public\s+repository", paragraph) and re.search(r"\b(not|neither)\b", paragraph):
            for _, name in spans(paragraph):
                if name == option or "/" in name and any(
                        path == full or path.startswith(f"{full}/") or fnmatchcase(path, full)
                        for full in under(folders, name) for path in wanted):
                    return True
    return False


def check(pages: Mapping[str, str], tree: Tree) -> Checked:
    count, made, missing = 0, set[str](), list[Missing]()
    for page, text in pages.items():
        commands, paragraphs = read_page(text)
        folders = [str(folder) if str(folder) != "." else "" for folder in Path(page).parents]
        cloned = ""
        for first, paragraph in paragraphs:
            for breaks, span in spans(paragraph):
                words = tuple(span.split())
                if len(words) > 1 and (words[0] in PROGRAMS or under(folders, words[0]) & tree.files):
                    commands.append(Command(first + breaks, words))
        for command in commands:
            if command.words[:2] == ("git", "clone") and command.words[-1] == CLONE:
                cloned = posixpath.basename(CLONE)
            needed = list(operands(command.words))
            for script in set().union(*(under(folders, word) for word in command.words[:2])) & tree.reads.keys():
                needed += [(script, path) for path in tree.reads[script]]
            for option, path in needed:
                count += 1
                wanted = under(folders, path)
                if option == "cd" and cloned and f"{path}/".startswith(f"{cloned}/"):
                    wanted |= under([""], path[len(cloned) + 1:])
                cached = re.search(r"(?:^|/)\.cache(?:/([^/]+)|/?$)", path)
                if cached:
                    if cached[1] is None or cached[1] in MADE:
                        made |= {cached[1]} - {None}
                        continue
                elif there := [full for full in sorted(wanted) if tree.has(full)]:
                    if option == "cd":
                        folders += there
                    continue
                if not says_so(paragraphs, option, wanted, folders):
                    missing.append(Missing(page, command.line, path))
    return Checked(count, frozenset(made), tuple(missing))


def faults(checked: Checked, known: Mapping[str, Known]) -> list[str]:
    """What is wrong: a path that a page does not say it lacks, and an entry of `known` whose fault is gone."""
    unlisted = [f"{missing.page}:{missing.line}: {missing.path} is not in the repository, and the page does not say so"
                for missing in checked.missing
                if missing.page not in known or missing.path not in known[missing.page].paths]
    found = {page: {missing.path for missing in checked.missing if missing.page == page} for page in known}
    stale = [f"{page}: it has this fault no longer, so it leaves KNOWN" for page, entry in known.items()
             if not entry.paths <= found[page]]
    return [*unlisted, *stale, *([] if checked.paths else ["no path in any command"])]


def read(root: Path) -> tuple[dict[str, str], Tree]:
    """The pages of the repository, and what its reader has."""
    files = frozenset(output(["git", "ls-files", "-z"], cwd=root).split("\0")[:-1])
    pages = {file: (root / file).read_text(encoding="utf-8") for file in sorted(files) if file.endswith(".md")}
    listing = [file for file in sorted(files) if file.endswith(".sh")
               and LIST_PATHS in (root / file).read_text(encoding="utf-8")]
    return pages, Tree(files, {file: tuple(output(["bash", root / file, LIST_PATHS], cwd=root).splitlines())
                               for file in listing})


def main() -> int:
    pages, tree = read(ROOT)
    checked = check(pages, tree)
    wrong = faults(checked, KNOWN)
    for name, maker in MADE.items():
        if name not in checked.made:
            wrong.append(f"no command uses .cache/{name}, so it leaves MADE")
        elif maker not in tree.files or name not in (ROOT / maker).read_text(encoding="utf-8"):
            wrong.append(f"{maker} does not make .cache/{name}")
    for line in wrong:
        print(line, file=sys.stderr)
    for page, entry in KNOWN.items():
        print(f"Known: {page} needs {', '.join(sorted(entry.paths))}. Reason: {entry.reason}. Until: {entry.until}.")
    print(f"Checked {checked.paths} paths in the commands of {len(pages)} pages.")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
