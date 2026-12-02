"""Reject machine-local paths and private references in the metatheory package."""

from __future__ import annotations

import os
import re
import sys
import tarfile
from collections.abc import Iterator
from hashlib import sha256
from pathlib import Path

LOCAL_PATH = re.compile(r"""
    (?i:\bfile):[/]
    | (?: ^ | (?<=[\x60"'({\[<>=|!]) ) /[\w.]
    | (?: ^ | (?<=[\s\x60"'({\[<>=|!]) ) (?:
          ~[\w.-]*/ | (?:\$HOME|\$\{HOME\}|%USERPROFILE%)[/\\]
        | /[\w.~+-]+/ | /[\w-]+\.[A-Za-z]+\b
        | [A-Za-z]:[/\\] | \\\\[\w.$-]+\\[\w.$-]+
    )
""", re.VERBOSE)
PORTABLE_SHEBANG = re.compile(r"^#!\s*/(?:usr/bin/env|bin/(?:ba)?sh)\b")
DEVELOPMENT_NOTE = re.compile(
    r"\b(?:brief|fidelity|note|report|review|release-(?:re)?audit)(?:[-_][\w.-]+)?\.md\b", re.IGNORECASE
)
# Keep the names out of the release. Each pattern selects tokens to compare with its digest.
# The lookahead also finds a three-part name inside a longer hyphenated filename.
PRIVATE_REFERENCE_DIGESTS = (
    (re.compile(r"\b(?=([a-z]+(?:[-_][a-z]+){2})\b)", re.IGNORECASE),
     "c82018c5adec93b475f991d53155cb1df61d6188e9688a95e5d312c85aed2e47"),
    (re.compile(r"\b[a-z]+(?=[/\\.])", re.IGNORECASE),
     "998b86bb5aa1400636447eb6553a6ccc3c5f6fe0e9aa208865534af4dec415be"),
    (re.compile(r"\b[a-z]+\.md\b", re.IGNORECASE),
     "e795a84893f6fd976ac25cc703b62900ce32c9eb3b7adaa0b779006b9918b2a0"),
)
# IGNORECASE accepts dotted and dotless I, which casefold alone leaves distinct.
TOKEN_TRANSLATION = str.maketrans("_İı", "-ii")


def reference_problem(text: str) -> str | None:
    if LOCAL_PATH.search(text):
        return "local filesystem path"
    if DEVELOPMENT_NOTE.search(text):
        return "private reference"
    for pattern, digest in PRIVATE_REFERENCE_DIGESTS:
        for token in pattern.findall(text):
            normalized = token.translate(TOKEN_TRANSLATION).casefold()
            if sha256(normalized.encode("utf-8")).hexdigest() == digest:
                return "private reference"
    return None


def release_files(root: Path) -> Iterator[Path]:
    inputs = root / "inputs"
    has_inputs = inputs.is_dir()
    for directory, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake", ".cache", "__pycache__"})
        parent = Path(directory)
        if parent == root and "evidence" in dirs:
            dirs.remove("evidence")
        for name in sorted(files):
            if parent == root and name == ".git":
                continue
            # The source checkout keeps its editorial material alongside the package and its inputs.
            if has_inputs and parent in (root, inputs) and DEVELOPMENT_NOTE.fullmatch(name):
                continue
            yield parent / name


def release_texts(path: Path) -> Iterator[tuple[str, str]]:
    if path.name.endswith(".tar.gz"):
        with tarfile.open(path, "r:gz") as archive:
            for member in archive:
                if problem := reference_problem(member.name) or reference_problem(member.linkname):
                    raise ValueError(f"{path}: {problem} in archive entry {member.name!r}")
                if member.isfile():
                    stream = archive.extractfile(member)
                    if stream is None:
                        raise ValueError(f"cannot read {member.name} in {path}")
                    with stream:
                        yield f"{path}/{member.name}", stream.read().decode("utf-8")
    else:
        yield str(path), path.read_text(encoding="utf-8")


def main() -> int:
    failures = 0
    checked = 0
    for path in release_files(Path(".")):
        if problem := reference_problem(str(path)):
            print(f"{path}: {problem} in filename", file=sys.stderr)
            failures += 1
        for label, content in release_texts(path):
            checked += 1
            for number, line in enumerate(content.splitlines(), 1):
                if number == 1:
                    line = PORTABLE_SHEBANG.sub("", line)
                if problem := reference_problem(line):
                    print(f"{label}:{number}: {problem}", file=sys.stderr)
                    failures += 1
    if failures:
        return 1
    print(f"Checked {checked} files and archive members for local paths and private references.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
