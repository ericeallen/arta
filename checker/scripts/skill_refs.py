"""Generate the parts of the skills that the checker and its published files determine.

A Markdown document asks for a reference by a pair of markers, such as ``<!-- BEGIN ARTA ERRORS -->``
and ``<!-- END ARTA ERRORS -->``, each on a line of its own, and holds the reference byte for byte
between them. So a document moves, or a new one asks for a reference, without a change here.

    python3 -m scripts.skill_refs          # from checker/, after the build: fail on any difference
    python3 -m scripts.skill_refs --write  # write each reference wherever a document asks for it
    python3 -m scripts.skill_refs NAME     # print one: vocabulary, errors, starters, closers, forms, index
"""
from __future__ import annotations

import argparse
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
import difflib
from functools import lru_cache
import json
import os
from pathlib import Path, PurePosixPath
import tempfile
from typing import Final

from ArtaCore.processes import output
from scripts import diagnostics
from scripts.tracks import region

CHECKER: Final = diagnostics.ROOT
ROOT: Final = CHECKER.parent
FIRST: Final = "starters/First.lean"
# The indexed theorems whose proofs carry only the Apache-2.0 license, by the names of their folders.
INDEXED: Final = ("scalar_neg_smul", "ordered_degrees_independent")


@dataclass(frozen=True)
class Skill:
    name: str
    description: str
    path: PurePosixPath


@lru_cache(maxsize=None)
def arta_lean(*arguments: str) -> str:
    """What ``arta-lean`` with ``arguments`` prints on stdout, which must succeed."""
    return output([CHECKER / "arta-lean", *arguments], cwd=CHECKER)


def fence(info: str, body: str) -> str:
    """A fenced block, its fence longer than any run of backticks in ``body``."""
    longest = max((len(run) for run in "".join(c if c == "`" else " " for c in body).split()), default=0)
    mark = "`" * max(3, longest + 1)
    return f"{mark}{info}\n{body.rstrip()}\n{mark}\n"


def quote(path: str, first: int, last: int) -> str:
    """Lines ``first`` to ``last`` of a published file, in the fence that says so."""
    lines = (CHECKER / path).read_text(encoding="utf-8").splitlines()
    return fence(f"arta-lean quote {path}:{first}-{last}", "\n".join(lines[first - 1:last]))


def edit_shown(example: diagnostics.Example) -> str:
    """The lines that an example's edit takes out and puts in."""
    before = (CHECKER / example.base).read_text(encoding="utf-8").splitlines()
    changes = list(difflib.unified_diff(before, example.edited().splitlines(), lineterm="", n=0))
    return "\n".join(line for line in changes[2:] if not line.startswith("@@"))


def errors_page(catalog: Sequence[tuple[str, str]], rows: Sequence[diagnostics.Row]) -> str:
    """Every code of ``catalog`` with its meaning, and its rows."""
    out = ["Each reason of `arta-lean check --json` has a code. For every code, this page says what it means, "
           "what causes it and how to repair it. An example changes one line or more of a published file of the "
           "checker, and shows what the check then says. One mistake can give several reasons: repair the first, "
           "and check again.\n"]
    for code, meaning in catalog:
        out.append(f"## `{code}`\n\n{meaning}\n")
        for row in rows:
            if row.code != code:
                continue
            if row.example is not None:
                example, recorded = row.example, row.example.recorded
                if recorded is None:
                    raise ValueError(f"{code}: record its example with python3 -m scripts.diagnostics --write")
                flags = "".join(f" {flag}" for flag in example.flags)
                reasons = "\n".join(f"{reason.code}{'' if reason.line is None else f', line {reason.line}'}: "
                                    f"{reason.message}" for reason in recorded.reasons)
                out.append(f"`{example.base}`, checked with `arta-lean check FILE{flags}`:\n\n"
                           + fence("diff", edit_shown(example)) + "\n"
                           + fence("text", f"{recorded.status}\n{reasons}"))
            out.append(f"**Cause.** {row.cause}\n\n**Repair.** {row.fix}\n")
    return "\n".join(out)


def verdict(path: str, *flags: str) -> str:
    """The record of a check of a published file, which it names by its path in the repository."""
    file = CHECKER / path
    record = json.loads(arta_lean("check", str(file), "--json", *flags))
    if record["target"] == str(file):
        record["target"] = file.relative_to(ROOT).as_posix()
    return fence("json", json.dumps(record, ensure_ascii=False, indent=2))


def heading(theorem: str) -> str:
    """What ``arta-lean new`` writes for an indexed theorem: its heading, up to the line ``Proof``."""
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / "Proof.arta"
        arta_lean("new", str(file), "--theorem", theorem)
        return file.read_text(encoding="utf-8")


def opening(name: str) -> str:
    """The heading of the published proof of an indexed theorem, which is what ``arta-lean new`` writes."""
    path, written = f"manuscripts/{name}/proof.arta.lean", heading(name)
    if not (CHECKER / path).read_text(encoding="utf-8").startswith(written):
        raise ValueError(f"{path} does not begin with the heading that `arta-lean new` writes")
    return quote(path, 1, len(written.splitlines()))


def starters_page() -> str:
    """What an author starts from: the starter, the headings, their records and the commands."""
    length = len((CHECKER / FIRST).read_text(encoding="utf-8").splitlines())
    openings = "\n".join(map(opening, INDEXED))
    proved = INDEXED[0]
    return f"""\
## An author file

`arta-lean new FILE` writes this file:

{quote(FIRST, 1, length)}
`arta-lean check FILE --json` accepts it with this record:

{verdict(FIRST)}
## An indexed theorem

`arta-lean theorems` lists the theorems that `--theorem` accepts:

{fence("text", arta_lean("theorems"))}
`arta-lean new FILE --theorem T` writes the heading of any of them, and the proof goes below it. For two of them:

{openings}
The check of a whole proof of the first, with `--theorem {proved}`, gives this record:

{verdict(f"manuscripts/{proved}/proof.arta.lean", "--theorem", proved)}
## The commands

{fence("text", arta_lean("--help"))}"""


def section(title: str) -> str:
    """One section of the summary of the indexed grammar, without its title."""
    text = arta_lean("dev", "mode-m-summary")
    parts = {part.partition("\n")[0]: part.partition("\n")[2] for part in f"\n{text}".split("\n## ")[1:]}
    return parts[title].strip() + "\n"


def documents(pattern: str) -> list[PurePosixPath]:
    """The files of the repository that match ``pattern``, those not yet committed among them."""
    names = output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", pattern], cwd=ROOT)
    return [PurePosixPath(name) for name in sorted(set(names.split("\0"))) if name and (ROOT / name).is_file()]


def read_skill(path: PurePosixPath) -> Skill:
    """A skill's name and description, from the two lines that open its file."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    header = dict(line.split(": ", 1) for line in lines[1:3] if ": " in line)
    if lines[0] != "---" or lines[3] != "---" or header.keys() != {"name", "description"}:
        raise ValueError(f"{path}: expected a header with one line for `name` and one for `description`")
    if header["name"] != path.parent.name:
        raise ValueError(f"{path}: its name is {header['name']}, not that of its folder")
    return Skill(header["name"], header["description"], path)


def index_page(skills: Sequence[Skill]) -> str:
    """The skills, for the document at the root of the repository that lists them."""
    return "".join(f"- **{skill.name}** (`{skill.path}`): {skill.description}\n" for skill in skills)


def catalog() -> list[tuple[str, str]]:
    """The code and the meaning of every reason, in the checker's order."""
    reasons = json.loads(arta_lean("dev", "reasons", "--json"))["reasons"]
    return [(reason["code"], reason["meaning"]) for reason in reasons]


REFERENCES: Final[Mapping[str, Callable[[], str]]] = {
    "vocabulary": lambda: arta_lean("vocabulary"),
    "errors": lambda: errors_page(catalog(), diagnostics.read(diagnostics.TABLE.read_text(encoding="utf-8"))),
    "starters": starters_page,
    "closers": lambda: section("Closers"),
    "forms": lambda: section("Forms"),
    "index": lambda: index_page([read_skill(path) for path in documents("plugins/*/skills/*/SKILL.md")]),
}


# The references that no document asks for. Each leaves this list with the first document that holds it, so that a
# document which loses its markers later is a failure, and not one document fewer to check.
WITHOUT_DOCUMENT: Final = frozenset({"vocabulary", "errors", "starters", "closers", "forms", "index"})


def markers(name: str) -> tuple[str, str]:
    title = "SKILLS INDEX" if name == "index" else name.upper()
    return f"<!-- BEGIN ARTA {title} -->", f"<!-- END ARTA {title} -->"


def holders(name: str) -> list[PurePosixPath]:
    """The documents that ask for the reference ``name``."""
    return [path for path in documents("*.md") if markers(name)[0] in (ROOT / path).read_text(encoding="utf-8")]


def spliced(path: PurePosixPath, name: str, reference: str) -> str:
    """The document at ``path`` with ``reference`` between its markers."""
    text = (ROOT / path).read_text(encoding="utf-8")
    start, stop = region(text, str(path), markers(name))
    return text[:start] + reference + text[stop:]


def differences(*, write: bool = False) -> list[str]:
    """The documents that do not hold a reference they ask for. With ``write``, each is made to."""
    found = []
    for name, render in REFERENCES.items():
        for path in holders(name):
            text = spliced(path, name, render())
            if text != (ROOT / path).read_text(encoding="utf-8"):
                found.append(f"{path}: {name}")
                if write:
                    (ROOT / path).write_text(text, encoding="utf-8")
    return found


def unasked() -> list[str]:
    """Where the references that no document asks for are not those that ``WITHOUT_DOCUMENT`` lists."""
    asked = {name: holders(name) for name in REFERENCES}
    return ([f"{name}: no document asks for it" for name in REFERENCES
             if not asked[name] and name not in WITHOUT_DOCUMENT]
            + [f"{name}: {asked[name][0]} asks for it, so it leaves WITHOUT_DOCUMENT" for name in REFERENCES
               if asked[name] and name in WITHOUT_DOCUMENT])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("name", nargs="?", choices=tuple(REFERENCES), help="the reference to print")
    group.add_argument("--write", action="store_true", help="write each reference wherever a document asks for it")
    args = parser.parse_args()
    if args.name is not None:
        print(REFERENCES[args.name](), end="")
        return
    if wrong := unasked():
        parser.exit(1, "\n".join([*wrong, ""]))
    found = differences(write=args.write)
    if args.write:
        print("\n".join(f"wrote {line}" for line in found) or "Every reference was already in its place.")
    elif found:
        parser.exit(1, "\n".join([*found, "Run python3 -m scripts.skill_refs --write and read the difference.\n"]))
    else:
        print("Every reference is in its place. No document asks for these: "
              f"{', '.join(sorted(WITHOUT_DOCUMENT)) or 'none'}.")


if __name__ == "__main__":
    main()
