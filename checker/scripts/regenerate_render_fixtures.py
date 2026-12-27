#!/usr/bin/env python3
"""Regenerate the formatter's render-document fixtures from the checker.

Each `render_document_fixtures/sources/NAME.lean` is given to `arta-lean dev render-document`, and the
document the checker writes becomes `render_document_fixtures/NAME.json`. No fixture is written by
hand: a source listed in `sources/unchecked.txt` is read with `--unchecked` (it is a draft the
checker refuses on purpose), every other one must be accepted by the checker. Run from anywhere;
needs a built checker (`lake build arta-lean` and the sources' imports).
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # for `ArtaCore`
from ArtaCore.processes import run

SCRIPTS: Final = Path(__file__).resolve().parent
CHECKER: Final = SCRIPTS.parent
TOOL: Final = CHECKER / "arta-lean"
FIXTURES: Final = SCRIPTS / "render_document_fixtures"
SOURCES: Final = FIXTURES / "sources"


def unchecked_names() -> frozenset[str]:
    listing = SOURCES / "unchecked.txt"
    if not listing.exists():
        return frozenset()
    return frozenset(line.strip() for line in listing.read_text().splitlines()
                     if line.strip() and not line.startswith("#"))


def document_for(source: Path, *, unchecked: bool, timeout: int) -> dict[str, object]:
    """The checker's document for `source`; raises if the checker refuses or writes none."""
    flags = ["--unchecked"] if unchecked else []
    proc = run([str(TOOL), "dev", "render-document", *flags, str(source)], cwd=CHECKER,
               text=True, capture_output=True, timeout=timeout)
    if proc.returncode != 0:
        raise RuntimeError(f"{source.name}: render-document exited {proc.returncode}\n{proc.stderr}{proc.stdout[:2000]}")
    envelope = json.loads(proc.stdout)
    document = envelope.get("document")
    if not isinstance(document, dict):
        raise RuntimeError(f"{source.name}: no document in the checker's envelope: {proc.stdout[:400]}")
    if not unchecked and envelope.get("check", {}).get("status") != "accepted":
        raise RuntimeError(f"{source.name}: the checker did not accept it")
    return document


def write_atomic(path: Path, text: str) -> None:
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False, suffix=".tmp", encoding="utf-8") as tmp:
        tmp.write(text)
    os.replace(tmp.name, path)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("names", nargs="*", help="fixture names (default: every source)")
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    unchecked = unchecked_names()
    sources = sorted(SOURCES.glob("*.lean"))
    if args.names:
        sources = [s for s in sources if s.stem in args.names]
    failures = 0
    for source in sources:
        try:
            document = document_for(source, unchecked=source.stem in unchecked, timeout=args.timeout)
        except (RuntimeError, subprocess.TimeoutExpired, json.JSONDecodeError) as exc:
            print(f"FAILED {source.stem}: {exc}", file=sys.stderr, flush=True)
            failures += 1
            continue
        write_atomic(FIXTURES / f"{source.stem}.json", json.dumps(document, ensure_ascii=False, indent=1) + "\n")
        print(f"wrote {source.stem}.json", flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
