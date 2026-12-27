"""Reject machine-local paths and private references in the metatheory package."""

from __future__ import annotations

import os
import re
import subprocess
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


def tracked_files(root: Path) -> list[Path] | None:
    """The files below `root` that Git tracks, or None where Git does not track this script: in an unpacked copy."""
    # In a Git hook these variables name the repository that runs it, which need not be this one.
    environment = {name: value for name, value in os.environ.items() if not name.startswith("GIT_")}
    try:
        listed = subprocess.run(["git", "ls-files", "-z"], cwd=root, env=environment, capture_output=True, timeout=60)
    except FileNotFoundError:
        return None
    files = [Path(os.fsdecode(name)) for name in listed.stdout.split(b"\0") if name]
    return files if Path("scripts/check_release_paths.py") in files else None


def files_in_folder(root: Path) -> Iterator[Path]:
    for directory, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake", ".cache", "__pycache__"})
        yield from (Path(directory).relative_to(root) / name for name in sorted(files))


def release_files(root: Path) -> Iterator[Path]:
    """The files of the package: those that Git tracks, or every file of an unpacked copy."""
    tracked = tracked_files(root)
    has_inputs = (root / "inputs").is_dir()
    for path in files_in_folder(root) if tracked is None else tracked:
        if path.parts[0] in (".git", "evidence"):
            continue
        # The source checkout keeps its editorial material alongside the package and its inputs.
        if has_inputs and path.parent in (Path(), Path("inputs")) and DEVELOPMENT_NOTE.fullmatch(path.name):
            continue
        yield root / path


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
        try:
            for label, content in release_texts(path):
                checked += 1
                for number, line in enumerate(content.splitlines(), 1):
                    if number == 1:
                        line = PORTABLE_SHEBANG.sub("", line)
                    if problem := reference_problem(line):
                        print(f"{label}:{number}: {problem}", file=sys.stderr)
                        failures += 1
        except (OSError, UnicodeDecodeError) as error:
            print(f"{path}: {error.strerror if isinstance(error, OSError) else 'not UTF-8 text'}", file=sys.stderr)
            failures += 1
    if failures:
        return 1
    if not checked:
        print("no files to check here", file=sys.stderr)
        return 1
    print(f"Checked {checked} files and archive members for local paths and private references.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
