"""The notation a file's text declares, for the readers that have no Lean parse to ask.

A published page has Lean's report of each declaration (`ParseTrees.lean`,
`lean_syntax.read_declared`), and asks nothing of this module. The live preview, and a parse written
before Lean reported declarations, have only text, so this reads the commands that declare an
operator from the file and from the files of its project that it imports. It reads only what the
lexer would not otherwise read: for those it has, the published page alone knows better.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path
from typing import Final

from render.lean_terms import INFIX, SYMBOLS, DeclaredNotation, InfixRule, NO_NOTATION, notation_of
from render.source_comments import publication_comments, without_comments

_SCOPE: Final = r"^[ \t]*(?:(?:scoped|local)[ \t]+)?"
_INFIX_COMMAND: Final = re.compile(_SCOPE + r'(infix[lr]?):(\d+)\s+"\s*([^"\s]+)\s*"', re.M)
_NOTATION: Final = re.compile(_SCOPE + r'notation:(\d+)\s+\w+:\d+\s+"\s*([^"\s]+)\s*"\s+\w+:(\d+)\s*=>',
                              re.M)
_NULLARY: Final = re.compile(_SCOPE + r'notation(?::\d+)?\s+"\s*([^"\s]+)\s*"\s*=>', re.M)
# A structure's `a multiplication, written a ⬝ b ∈ G, …`, whose operands are the words beside the
# symbol; `∈ G` says it is an operation, not a relation.
_WRITTEN: Final = re.compile(r",?\bwritten\s+\w+\s+(\S+)\s+\w+(\s*∈)?")
# ArtaReader's `Define v ⊗ w, grouping as ⋅ does, …`.
_DEFINED: Final = re.compile(r"\bDefine\s+\w+\s+(\S+)\s+\w+,\s*grouping\s+as\s+(\S+)\s+does\b")
_IMPORT: Final = re.compile(r"^import\s+([\w.«»]+)", re.M)
# What `ArtaReader/Structures.lean` declares a structure's infix notation at.
_STRUCTURE_OPERATION: Final = InfixRule(65, 66)
_STRUCTURE_RELATION: Final = InfixRule(50, 51)


@dataclass(frozen=True)
class _Declarations:
    infix: dict[str, InfixRule]
    nullary: tuple[str, ...]


def _command_rule(kind: str, prec: int) -> InfixRule:
    """`infixl:p` reads its right operand at p + 1, `infixr:p` at p, and `infix:p` at p + 1."""
    return InfixRule(prec, prec if kind == "infixr" else prec + 1)


def _read(text: str) -> _Declarations:
    code = without_comments(text)
    infix: dict[str, InfixRule] = {}
    for match in _INFIX_COMMAND.finditer(code):
        infix.setdefault(match[3], _command_rule(match[1], int(match[2])))
    for match in _NOTATION.finditer(code):
        infix.setdefault(match[2], InfixRule(int(match[1]), int(match[3])))
    for match in _WRITTEN.finditer(code):
        infix.setdefault(match[1], _STRUCTURE_OPERATION if match[2] else _STRUCTURE_RELATION)
    for match in _DEFINED.finditer(code):
        infix.setdefault(match[1], INFIX.get(match[2], _STRUCTURE_OPERATION))
    return _Declarations(infix, tuple(_NULLARY.findall(code)))


def _project_root(path: Path) -> Path | None:
    return next((parent for parent in path.resolve().parents
                 if (parent / "lakefile.lean").exists() or (parent / "lakefile.toml").exists()), None)


def _imported_texts(modules: list[str], root: Path) -> list[str]:
    """The text of each file of the project at `root` that `modules` name, and of each file those
    import, directly or not. An import from outside the project, Mathlib's or ArtaReader's, is not
    found, and not looked for further."""
    seen: set[Path] = set()
    found: list[str] = []
    pending = [modules]
    while pending:
        for module in pending.pop():
            file = root.joinpath(*module.replace("«", "").replace("»", "").split(".")).with_suffix(".lean")
            if file not in seen and file.is_file():
                seen.add(file)
                imported = file.read_text(encoding="utf-8")
                pending.append(_IMPORT.findall(without_comments(imported)))
                found.append(imported)
    return found


def _imported_declarations(text: str, path: Path | None) -> list[_Declarations]:
    """What the files of `path`'s project that `text` imports declare. The page's publication mask
    describes only the page's own comments, so the page's import commands are read under it, and
    every imported file is read as the live preview reads it, by the lexer alone: under the page's
    mask an imported file has no provenance, and reading it would fail."""
    root = _project_root(path) if path is not None else None
    if root is None:
        return []
    page_imports = _IMPORT.findall(without_comments(text))
    with publication_comments(None):
        return [_read(source) for source in _imported_texts(page_imports, root)]


def declared_in_text(text: str, path: Path | None = None) -> DeclaredNotation:
    """The notation `text` and its project's imports declare that the lexer does not already read."""
    found = [_read(text), *_imported_declarations(text, path)]
    infix: dict[str, InfixRule] = {}
    for declarations in found:
        for symbol, rule in declarations.infix.items():
            if symbol not in SYMBOLS:
                infix.setdefault(symbol, rule)
    if not infix and not any(declarations.nullary for declarations in found):
        return NO_NOTATION
    return notation_of(infix, [symbol for declarations in found for symbol in declarations.nullary])


