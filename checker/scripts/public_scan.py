"""Check the names and contents of every file selected for public distribution."""
from __future__ import annotations

import argparse
from codecs import BOM_UTF8
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
import hashlib
import lzma
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tarfile
from types import MappingProxyType

from ArtaCore.processes import run


@dataclass(frozen=True)
class ScanPolicy:
    forbidden: re.Pattern[str]
    exempt_lines: frozenset[bytes]
    scan_paths: tuple[str, ...] = ()
    allow_paths: frozenset[str] = frozenset()
    path_exempt_lines: Mapping[str, frozenset[bytes]] = field(default_factory=lambda: MappingProxyType({}))


EXACT_LINE = "# exact-line:"
SCAN_PATH = "# scan-path:"
ALLOW_PATH = "# allow-path:"
PATH_EXACT_LINE = "# path-exact-line:"
ARTA_LEAN_PATHS = ("checker", "examples", "semantics", "metatheory", "plugins")
FORBIDDEN_PATH_CHARS = frozenset(":*?[]\\")

# Pattern.flags exposes only global flags. In a compiled expression, skip
# literals and comments before identifying scoped flag openers.
POLICY_TOKENS = re.compile(
    r"\\.|"  # Escape
    r"\[\^?\]?(?:\\.|[^\\\]])*\]|"  # Character class, with an optional literal leading ]
    r"\(\?#(?:\\.|[^\\)])*\)|"  # Comment group
    r"(?P<verbose>\(\?[aiLmsu]*x[aiLmsux]*(?:-[imsx]+)?:)"
)


def validate_relative_path(raw: str, label: str) -> str:
    """Validate a canonical, literal, repository-relative POSIX path."""
    if not raw:
        raise ValueError(f"invalid {label}: empty path")
    if "\ufeff" in raw:
        raise ValueError(f"invalid {label}: unexpected byte-order mark")
    if any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in raw):
        raise ValueError(f"invalid {label}: whitespace or control character in {raw!r}")
    if any(ch in FORBIDDEN_PATH_CHARS for ch in raw):
        raise ValueError(f"invalid {label}: unsupported path character in {raw!r}")
    if raw.startswith("/") or raw.endswith("/") or "//" in raw:
        raise ValueError(f"invalid {label}: expected a canonical relative path, got {raw!r}")
    parts = raw.split("/")
    if any(part in ("", ".", "..") for part in parts) or PurePosixPath(raw).as_posix() != raw:
        raise ValueError(f"invalid {label}: expected a canonical relative path, got {raw!r}")
    return raw


def _directive_after_space(
    physical_line: str,
    logical_lines: list[str],
    data: bytes,
    directive: str,
    kind: str,
) -> str:
    if data.startswith(BOM_UTF8):
        raise ValueError(f"invalid policy: byte-order mark with {kind}")
    # Older readers must see the entire directive as a comment.
    if logical_lines != [physical_line]:
        raise ValueError(f"invalid policy: line break in {kind}")
    after = physical_line.removeprefix(directive)
    if not after.encode("utf-8").rstrip():
        raise ValueError(f"invalid policy: empty {kind}")
    if not after.startswith(" "):
        raise ValueError("invalid policy: expected a space after " + directive)
    return after[1:]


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
        scan_paths: list[str] = []
        allow_paths: set[str] = set()
        path_exempt: dict[str, set[bytes]] = {}
        for physical_line in re.split(r"\r\n?|\n", policy_text):
            logical_lines = physical_line.splitlines()
            if physical_line.startswith(EXACT_LINE):
                payload = _directive_after_space(
                    physical_line, logical_lines, data, EXACT_LINE, "exact-line exemption",
                ).encode("utf-8").rstrip()
                exempt_lines.add(payload)
            elif physical_line.startswith(SCAN_PATH):
                raw_path = _directive_after_space(
                    physical_line, logical_lines, data, SCAN_PATH, "scan-path directive",
                ).rstrip(" \t\r\v\f")
                scan_paths.append(validate_relative_path(raw_path, "policy scan-path"))
            elif physical_line.startswith(ALLOW_PATH):
                raw_path = _directive_after_space(
                    physical_line, logical_lines, data, ALLOW_PATH, "allow-path directive",
                ).rstrip(" \t\r\v\f")
                allow_paths.add(validate_relative_path(raw_path, "policy allow-path"))
            elif physical_line.startswith(PATH_EXACT_LINE):
                body = _directive_after_space(
                    physical_line, logical_lines, data, PATH_EXACT_LINE, "path-exact-line exemption",
                )
                raw_path, sep, content = body.partition(": ")
                if not sep:
                    if body.rstrip().endswith(":"):
                        raise ValueError("invalid policy: empty path-exact-line exemption")
                    raise ValueError("invalid policy: expected ': ' in path-exact-line exemption")
                relpath = validate_relative_path(raw_path, "policy path-exact-line path")
                line_bytes = content.encode("utf-8").rstrip()
                if not line_bytes:
                    raise ValueError("invalid policy: empty path-exact-line exemption")
                path_exempt.setdefault(relpath, set()).add(line_bytes)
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
    frozen_path_exempt = MappingProxyType({key: frozenset(values) for key, values in path_exempt.items()})
    return (
        ScanPolicy(
            forbidden,
            frozenset(exempt_lines),
            tuple(dict.fromkeys(scan_paths)),
            frozenset(allow_paths),
            frozen_path_exempt,
        ),
        hashlib.sha256(data).hexdigest(),
    )


def texts(path: Path, name: str) -> Iterator[tuple[str, bytes]]:
    """Read shipped text, including the Lean sources in the metatheory comparison archives and the engine's
    compressed records."""
    if name.endswith(".xz"):
        with lzma.open(path) as record:
            yield name, record.read()
        return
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


def matches(location: str, contents: bytes, policy: ScanPolicy) -> Iterator[str]:
    """What the policy forbids in one text and in its name, and the fact that it is no text."""
    if location not in policy.allow_paths and (match := policy.forbidden.search(location)):
        yield f"{location}: path contains {match[0]!r}"
    path_exempt = policy.path_exempt_lines.get(location, frozenset())
    number = 0
    for physical_line in contents.splitlines(keepends=True):
        try:
            lines = physical_line.decode("utf-8").splitlines()
        except UnicodeDecodeError as error:
            yield f"{location}: non-UTF-8 content ({error.reason})"
            return
        line_key = physical_line.rstrip()
        if line_key not in policy.exempt_lines and line_key not in path_exempt:
            for index, line in enumerate(lines, start=number + 1):
                if match := policy.forbidden.search(line):
                    yield f"{location}:{index}: {match[0]!r}"
        number += len(lines)


@dataclass(frozen=True)
class Scan:
    hits: tuple[str, ...]
    files: int
    members: int  # the files inside the archives

    def raise_hits(self) -> None:
        if self.hits:
            raise ValueError(f"{len(self.hits)} internal references:\n" + "\n".join(self.hits))


def scan(package: Path, files: Iterable[str], policy: ScanPolicy, *, prefix: str = "") -> Scan:
    """Everything that the policy forbids. A file that cannot be read is a hit under its name, and the scan goes on."""
    if prefix:
        prefix = validate_relative_path(prefix, "prefix")
    hits: list[str] = []
    names, members = sorted(files), 0
    for name in names:
        release_name = f"{prefix}/{name}" if prefix else name
        path = package / name
        if path.is_symlink():
            hits.append(f"{release_name}: symbolic link")
            continue
        try:
            for location, contents in texts(path, release_name):
                hits.extend(matches(location, contents, policy))
                members += location != release_name and not location.endswith("/")
        except (OSError, EOFError, lzma.LZMAError, tarfile.TarError) as error:
            hits.append(f"{release_name}: cannot be read ({error})")
    return Scan(tuple(hits), len(names), members)


def check(package: Path, files: Iterable[str], policy: ScanPolicy, *, prefix: str = "") -> None:
    scan(package, files, policy, prefix=prefix).raise_hits()


def _path_present(files: Sequence[str], target: str) -> bool:
    prefix = target + "/"
    return any(name == target or name.startswith(prefix) for name in files)


def check_release_tree(
    release: Path,
    policy: Path | None,
    *,
    arta_lean: bool = False,
    extra_paths: Iterable[str] = (),
) -> None:
    validated_extra = tuple(validate_relative_path(raw, "--include-path") for raw in extra_paths)
    if validated_extra and not arta_lean:
        raise ValueError("--include-path requires --arta-lean")
    rules, digest = load_policy(release, policy)
    paths = list(dict.fromkeys((*ARTA_LEAN_PATHS, *rules.scan_paths, *validated_extra))) if arta_lean else []
    entries = run(["git", "--literal-pathspecs", "ls-files", "-z", "--", *paths],
                  cwd=release, check=True, stdout=subprocess.PIPE).stdout
    if entries and not entries.endswith(b"\0"):
        raise ValueError("unterminated git ls-files output")
    files = list(dict.fromkeys(entry.decode("utf-8") for entry in entries.split(b"\0")[:-1]))
    required = paths if arta_lean else list(rules.scan_paths)
    missing = [path for path in required if not _path_present(files, path)]
    if not files or missing:
        detail = f": missing {', '.join(missing)}" if missing else ""
        raise ValueError(f"incomplete release tree{detail}")
    found = scan(release, files, rules)
    scope = ", ".join(paths) if paths else "whole release"
    print(f"Scanned {found.files} tracked files ({scope}) and {found.members} files in archives for internal references. "
          f"Policy SHA-256 {digest}.", flush=True)
    found.raise_hits()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", type=Path, metavar="FILE",
                        help="read the scan policy from a file outside the release tree")
    parser.add_argument("--arta-lean", action="store_true",
                        help="scan the Arta Lean tree, plugins, and any validated extra paths only")
    parser.add_argument("--include-path", action="append", default=[], metavar="PATH",
                        help="extra tracked file or directory to include with --arta-lean")
    args = parser.parse_args()
    try:
        check_release_tree(
            Path(__file__).resolve().parents[2],
            args.policy,
            arta_lean=args.arta_lean,
            extra_paths=args.include_path,
        )
    except ValueError as error:
        parser.exit(1, f"{error}\n")
