"""Stage the registered book that `arta check` reads, from the files this checkout publishes.

The runtime reads each entry of engine/runtime/book.json from .cache/public-check-book/NAME/: its
reading signatures, interface, heading inventory, printed form and, where the entry names them,
its rows, each pinned by SHA-256. This copies those files from validation/arta-engine/modules/NAME/
and checks every pin. For parallelogram, the entry the published controls check end to end, it also
writes the statement page and the target, and the challenge and solution exports, each the golden
prefix followed by its own tail; the challenge must match its pin. The other entries get no
challenge, which the runtime reads only for the theorem a check selects.

Usage: stage_book.py [--dest DIR] [--if-missing]. With --if-missing an existing file is kept, and
still checked against its pin, so that a book the registration producers staged stays as it is.
"""
import argparse
from collections.abc import Callable, Iterable
import functools
import hashlib
import json
import lzma
import os
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
MODULES = ROOT / "validation/arta-engine/modules"
PARALLELOGRAM = MODULES / "parallelogram"
# Each book.json field that pins a file, and the file's name in the entry's directory.
PINNED = {"signatures": "signatures.ndjson", "interface": "interface.bin", "headings": "headings.json",
          "printed": "printed.arta", "rows": "rows.json"}


@functools.cache
def golden_prefix() -> bytes:
    """The parallelogram exports' shared prefix, decoded once."""
    return lzma.decompress((PARALLELOGRAM / "golden-prefix.ndjson.xz").read_bytes())


def exported(tail: str) -> list[bytes]:
    """A parallelogram export, in its two parts: the golden prefix, then the named tail."""
    return [golden_prefix(), (PARALLELOGRAM / tail).read_bytes()]


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_pin(file: Path, pin: str | None, staged: Path) -> None:
    """Exit, naming `staged`, if there is a pin and `file`'s SHA-256 differs from it."""
    if pin is not None and sha256(file) != pin:
        sys.exit(f"{staged}: SHA-256 differs from its pin in engine/runtime/book.json")


def write(path: Path, parts: Iterable[bytes], pin: str | None) -> None:
    """Replace `path` by renaming a finished temporary file beside it, so no reader sees part of it,
    once that file matches `pin`. On any failure `path` stays as it was."""
    descriptor, name = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.")
    temporary = Path(name)
    try:
        with os.fdopen(descriptor, "wb") as out:
            for part in parts:
                out.write(part)
        check_pin(temporary, pin, path)
        os.replace(temporary, path)
    finally:
        # After the rename the temporary name is gone, so this removes only a file a failure left.
        temporary.unlink(missing_ok=True)


def stage(path: Path, parts: Callable[[], Iterable[bytes]], keep: bool, pin: str | None = None) -> None:
    """Write `path` unless `keep` and it exists. A kept file is checked against `pin`, and a written
    one replaces `path` only if it matches."""
    if keep and path.exists():
        check_pin(path, pin, path)
    else:
        write(path, parts(), pin)


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage the registered book that arta check reads.")
    parser.add_argument("--dest", type=Path, default=ROOT / ".cache/public-check-book")
    parser.add_argument("--if-missing", action="store_true")
    args = parser.parse_args()
    keep: bool = args.if_missing
    book = json.loads((ROOT / "engine/runtime/book.json").read_text(encoding="utf-8"))
    for entry in book:
        name = entry["name"]
        (args.dest / name).mkdir(parents=True, exist_ok=True)
        for field, file in PINNED.items():
            if entry.get(field) is not None:
                source = MODULES / name / file
                stage(args.dest / name / file, lambda: [source.read_bytes()], keep, entry[field])
    staged = args.dest / "parallelogram"
    pin = next(entry["challenge"] for entry in book if entry["name"] == "parallelogram")
    stage(staged / "statement.arta", lambda: [(PARALLELOGRAM / "pilot.arta").read_bytes()], keep)
    stage(staged / "target.txt", lambda: [b"Corpus.Axler.parallelogram\n"], keep)
    stage(staged / "challenge.ndjson", lambda: exported("challenge-tail.ndjson"), keep, pin)
    stage(staged / "solution.ndjson", lambda: exported("solution-tail.ndjson"), keep)
    print(f"Staged the {len(book)}-entry registered book in {args.dest}, every pin checked.", flush=True)


if __name__ == "__main__":
    main()
