"""Filesystem and release operations for Arta Lean. Invoked with validated operands."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
from types import FrameType

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ArtaCore.Examples.check_release import (
    ManuscriptResult, UnknownTheorem, check_examples, check_manuscript, indexed_theorems, release_index, theorem_entry,
    timed_out,
)
from ArtaCore.Input.check_corpus import after_corpus_check, tracked_text


def starter(target: str | None) -> str:
    if target is None:
        return (ROOT / "starters/First.lean").read_text(encoding="utf-8")
    entry = theorem_entry(target)
    text = tracked_text(ROOT, f"manuscripts/{entry.example.name}/proof.arta.lean")
    # Include the first part label in a multipart proof.
    lines = text.splitlines(keepends=True)
    for i, line in enumerate(lines):
        if line.strip() == "Proof" or line.startswith("Proof of "):
            return "".join(lines[:i + 1])
    raise ValueError(f"missing proof boundary for {entry.target}")


def create(path: Path, target: str | None) -> None:
    content = starter(target)
    # A hard link publishes the complete file atomically and never replaces a destination.
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8") as file:
        file.write(content)
        file.flush()
        os.link(file.name, path)
    print(f"Created {path}. " + ("Supply the proof body." if target else "Edit the theorem and proof."))


def doctor() -> int:
    version = (ROOT / "lean-toolchain").read_text().strip()
    print(f"Arta Lean requires {version}. Free disk space: {shutil.disk_usage(ROOT).free / 2**30:.1f} GiB.")
    failed = False
    for command in ("lake", "lean"):
        try:
            print(subprocess.check_output([command, "--version"], text=True, timeout=30).strip())
        except (OSError, subprocess.SubprocessError) as error:
            print(f"{command} unavailable: {error}", file=sys.stderr)
            failed = True
    print("Author files need the built package and imports. No Git checkout is required.")
    for output in ("bin/arta-lean", "lib/lean/ArtaReader.olean"):
        if not (ROOT / ".lake/build" / output).is_file():
            print(f"Missing {output}. Run lake exe cache get and lake build.", file=sys.stderr)
            failed = True
    try:
        after_corpus_check(ROOT, lambda _: None)
        indexed_theorems(*release_index())  # Refuses an index entry outside the checked corpus.
        print("Git and installed corpus ready for every indexed theorem and the replay.")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"Indexed manuscripts and replay require Git and the built corpus: {error}", file=sys.stderr)
        failed = True
    return int(failed)


def main(args: list[str]) -> int:
    match args:
        case ["doctor"]:
            return doctor()
        case ["replay"]:
            after_corpus_check(ROOT, check_examples)
        case ["new", file, *target]:
            create(Path(file), target[0] if target else None)
        case ["theorems", *book]:
            entries = [entry for entry in indexed_theorems(*release_index()) if not book or
                       book[0] in (entry.target.rpartition(".")[0], entry.target.split(".")[-2])]
            if not entries:
                raise ValueError(f"no indexed theorems for {book[0]}")
            print("Indexed targets for --theorem. Citable names depend on each reviewed interface.")
            for entry in entries:
                print(f"{entry.target}  {entry.example.listing}")
        case ["check", file, name]:
            try:
                entry = theorem_entry(name)
            except UnknownTheorem as exc:
                result = ManuscriptResult(target=name, stage="selection", error=str(exc),
                                          span=None, unsupported=True, resourceLimit=None)
            except (subprocess.TimeoutExpired, TimeoutError) as exc:
                result = timed_out(name, "selection", exc)
            else:
                try:
                    result = after_corpus_check(ROOT, lambda sysroot: check_manuscript(sysroot, Path(file), entry))
                except (subprocess.TimeoutExpired, TimeoutError) as exc:
                    result = timed_out(entry.target, "startup", exc)
            print(json.dumps(result))
        case _:
            raise ValueError("invalid release operation")
    return 0


def deadline(_signal: int, _frame: FrameType | None) -> None:
    raise TimeoutError("The release operation reached its time limit.")


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(4200)
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
