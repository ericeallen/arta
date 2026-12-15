"""Check the names and contents of every file selected for public distribution."""
from __future__ import annotations

import argparse
import hashlib
import re
import stat
import subprocess
import tarfile
from codecs import BOM_UTF8
from dataclasses import dataclass
from pathlib import Path
from collections.abc import Iterable, Iterator


@dataclass(frozen=True)
class ScanPolicy:
    forbidden: re.Pattern[str]
    exempt_lines: frozenset[bytes]


EXACT_LINE = "# exact-line:"

# Pattern.flags exposes only global flags. In a compiled expression, skip
# literals and comments before identifying scoped flag openers.
POLICY_TOKENS = re.compile(
    r"\\.|"  # Escape
    r"\[\^?\]?(?:\\.|[^\\\]])*\]|"  # Character class, with an optional literal leading ]
    r"\(\?#(?:\\.|[^\\)])*\)|"  # Comment group
    r"(?P<verbose>\(\?[aiLmsu]*x[aiLmsux]*(?:-[imsx]+)?:)"
)


def load_policy(release: Path, path: Path | None) -> tuple[ScanPolicy, str]:
    """Compile the external policy and hash the same bytes for the scan report."""
    if path is None:
        raise ValueError("no policy: supply --policy FILE")
    try:
        policy = path.resolve()
        if not stat.S_ISREG(policy.stat().st_mode):
            raise ValueError("no policy: expected a regular file")
        if policy.is_relative_to(release.resolve()):
            raise ValueError("policy file must be outside the release tree")
        data = policy.read_bytes()
    except OSError as error:
        raise ValueError("no policy: cannot read the policy file") from error
    try:
        policy_text = data.decode("utf-8-sig")
        if "\ufeff" in policy_text:
            raise ValueError("invalid policy: unexpected byte-order mark")
        pattern_lines: list[str] = []
        exempt_lines: set[bytes] = set()
        for physical_line in re.split(r"\r\n?|\n", policy_text):
            logical_lines = physical_line.splitlines()
            if physical_line.startswith(EXACT_LINE):
                if data.startswith(BOM_UTF8):
                    raise ValueError("invalid policy: byte-order mark with exact-line exemptions")
                # Older readers must see the entire directive as a comment.
                if logical_lines != [physical_line]:
                    raise ValueError("invalid policy: line break in exact-line exemption")
                payload = physical_line.removeprefix(EXACT_LINE).encode("utf-8").rstrip()
                if not payload:
                    raise ValueError("invalid policy: empty exact-line exemption")
                if not payload.startswith(b" "):
                    raise ValueError("invalid policy: expected a space after " + EXACT_LINE)
                exempt_lines.add(payload[1:])
            else:
                pattern_lines.extend(line for line in logical_lines
                                     if line.strip() and not line.lstrip().startswith("#"))
        expression = "".join(pattern_lines)
        if not expression:
            raise ValueError("invalid policy: empty expression")
        forbidden = re.compile(expression, re.IGNORECASE)
    except (UnicodeError, re.error) as error:
        raise ValueError("invalid policy: expected a UTF-8 regular expression") from error
    if forbidden.flags & re.VERBOSE or any(token.lastgroup == "verbose" for token in POLICY_TOKENS.finditer(expression)):
        raise ValueError("invalid policy: verbose mode is unsupported")
    if forbidden.search("") is not None:
        raise ValueError("invalid policy: expression matches the empty string")
    return ScanPolicy(forbidden, frozenset(exempt_lines)), hashlib.sha256(data).hexdigest()


def texts(path: Path, name: str) -> Iterator[tuple[str, bytes]]:
    """Read shipped text, including the Lean sources in the metatheory comparison archives."""
    if not name.endswith((".tar.gz", ".tgz")):
        yield name, path.read_bytes()
        return
    yield name, b""
    with tarfile.open(path, "r:gz") as archive:
        for member in archive:
            location = f"{name}:{member.name}"
            if member.isdir():
                yield location + "/", b""
                continue
            if not member.isfile() or (stream := archive.extractfile(member)) is None:
                raise ValueError(f"{location}: expected a directory or a regular file")
            with stream:
                yield location, stream.read()


def check(package: Path, files: Iterable[str], policy: ScanPolicy) -> None:
    hits: list[str] = []
    for name in sorted(files):
        path = package / name
        if path.is_symlink():
            hits.append(f"{name}: symbolic link")
            continue
        for location, contents in texts(path, name):
            if match := policy.forbidden.search(location):
                hits.append(f"{location}: path contains {match[0]!r}")
            number = 0
            for physical_line in contents.splitlines(keepends=True):
                lines = physical_line.decode("utf-8").splitlines()
                if physical_line.rstrip() not in policy.exempt_lines:
                    for index, line in enumerate(lines, start=number + 1):
                        if match := policy.forbidden.search(line):
                            hits.append(f"{location}:{index}: {match[0]!r}")
                number += len(lines)
    if hits:
        raise ValueError(f"{len(hits)} internal references:\n" + "\n".join(hits))


def check_release_tree(release: Path, policy: Path | None, *, arta_lean: bool = False) -> None:
    rules, digest = load_policy(release, policy)
    paths = ["checker", "examples", "semantics", "metatheory"] if arta_lean else []
    entries = subprocess.check_output(["git", "ls-files", "-z", "--", *paths],
                                      cwd=release, text=True, timeout=30)
    files = entries.split("\0")[:-1]
    if not files or any(not any(name.startswith(path + "/") for name in files) for path in paths):
        raise ValueError("incomplete release tree")
    check(release, files, rules)
    scope = ", ".join(paths) if paths else "whole release"
    print(f"Scanned {len(files)} tracked files ({scope}) for internal references. "
          f"Policy SHA-256 {digest}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", type=Path, metavar="FILE",
                        help="read the scan policy from a file outside the release tree")
    parser.add_argument("--arta-lean", action="store_true",
                        help="scan checker, examples, semantics and metatheory only")
    args = parser.parse_args()
    try:
        check_release_tree(Path(__file__).resolve().parents[2], args.policy, arta_lean=args.arta_lean)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
