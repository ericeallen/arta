#!/usr/bin/env python3
"""Compare two ar archives member by member (patch-lean.sh's confinement check).

    ar_members.py PINNED PATCHED MEMBER

Exits 0 only if both archives hold the same members in the same order, every member's bytes are
identical except those of the one member named MEMBER (which must differ), and that name occurs
once. The archive symbol index (`/`, `/SYM64/`) and long-name table (`//`) are not members: the
index records offsets, which move when one member's size changes, so it is reported, not compared.
"""
import hashlib
import sys
from typing import List, Tuple


def members(path: str) -> List[Tuple[str, bytes]]:
    """Parse a GNU `ar` archive into `(name, body)` pairs, skipping symbol and long-name tables."""
    data = open(path, "rb").read()
    if data[:8] != b"!<arch>\n":
        raise SystemExit(f"{path}: not an ar archive")
    pos, names, out = 8, b"", []
    while pos < len(data):
        header = data[pos:pos + 60]
        if len(header) < 60 or header[58:60] != b"`\n":
            raise SystemExit(f"{path}: bad member header at {pos}")
        raw = header[:16].decode().rstrip()
        size = int(header[48:58].decode().strip())
        body = data[pos + 60:pos + 60 + size]
        pos += 60 + size + (size & 1)
        if raw in ("/", "/SYM64/"):
            continue
        if raw == "//":
            names = body
            continue
        if raw.startswith("/") and raw[1:].isdigit():
            start = int(raw[1:])
            name = names[start:names.index(b"/\n", start)].decode()
        else:
            name = raw.rstrip("/")
        out.append((name, body))
    return out


def main(argv: List[str]) -> int:
    """Exit 0 iff `PINNED` and `PATCHED` differ exclusively in the single member `MEMBER`."""
    if len(argv) != 4:
        sys.stderr.write(__doc__ or "")
        return 64
    pinned, patched, member = members(argv[1]), members(argv[2]), argv[3]
    if [n for n, _ in pinned] != [n for n, _ in patched]:
        print("members: the archives' member lists differ")
        return 1
    if [n for n, _ in pinned].count(member) != 1:
        print(f"members: {member} does not occur exactly once")
        return 1
    differing = [n for (n, a), (_, b) in zip(pinned, patched) if a != b]
    print(f"members: {len(pinned)}; identical {len(pinned) - len(differing)}; differing {differing}")
    for n, b in patched:
        if n == member:
            print(f"worker archive's {member} sha256 {hashlib.sha256(b).hexdigest()}")
    return 0 if differing == [member] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
