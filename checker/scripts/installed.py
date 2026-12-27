"""Filesystem and release operations for Arta Lean. Invoked with validated operands."""
from __future__ import annotations

import importlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import threading
import time
from types import FrameType
from typing import Final

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
from ArtaCore import processes
from ArtaCore.Examples.check_release import (
    ManuscriptResult, UnknownTheorem, check_manuscript, indexed_theorems, release_index, replay, theorem_entry,
    timed_out,
)
from ArtaCore.Input.check_corpus import after_corpus_check, tracked_text
from ArtaCore.processes import run_cli, while_signals_wait
from scripts.publish import publish_new_file

# ArtaMain.lean gives its process id to the operation that it starts. The launcher starts a replay itself. Its parent is
# then the user's shell, which may end first, so it gets no id.
CHECKER_PID: Final = "ARTA_LEAN_CHECKER_PID"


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
    publish_new_file(path, starter(target).encode("utf-8"))
    print(f"Created {path}. " + ("Supply the proof body." if target else "Edit the theorem and proof."))


def _check_render_bridge() -> bool:
    try:
        render_mathml = importlib.import_module("render.mathml")
    except ImportError as error:
        print(f"Vendored Temml check failed: renderer bridge unavailable: {error}", file=sys.stderr)
        return False
    bridge_missing: object = getattr(render_mathml, "BridgeMissing", None)
    verify_vendored_temml: object = getattr(render_mathml, "verify_vendored_temml", None)
    check_node: object = getattr(render_mathml, "check_node", None)
    temml_version: object = getattr(render_mathml, "TEMML_VERSION", None)
    if (
        not isinstance(bridge_missing, type)
        or not issubclass(bridge_missing, Exception)
        or not callable(verify_vendored_temml)
        or not callable(check_node)
        or not isinstance(temml_version, str)
    ):
        print("Vendored Temml check failed: renderer bridge interface is incomplete.", file=sys.stderr)
        return False
    try:
        verify_vendored_temml()
    except bridge_missing as error:
        print(f"Vendored Temml check failed: {error}", file=sys.stderr)
        return False
    try:
        node_result = check_node()
    except bridge_missing as error:
        print(f"HTML rendering advisory: {error}. Checking works without Node.js.")
        return True
    if not isinstance(node_result, tuple) or len(node_result) != 2 or not isinstance(node_result[1], str):
        print("Vendored Temml check failed: unexpected Node.js version result.", file=sys.stderr)
        return False
    print(f"Node.js {node_result[1]} and vendored Temml {temml_version} ready for HTML rendering.")
    return True


def doctor() -> int:
    version = (ROOT / "lean-toolchain").read_text().strip()
    print(f"Arta Lean requires {version}. Free disk space: {shutil.disk_usage(ROOT).free / 2**30:.1f} GiB.")
    failed = False
    for command in ("lake", "lean"):
        try:
            # Elan takes the toolchain of the directory that the command runs in.
            print(processes.output([command, "--version"], cwd=ROOT).strip())
        except (OSError, subprocess.SubprocessError) as error:
            print(f"{command} unavailable: {error}", file=sys.stderr)
            failed = True
    print("Author files need the built package and imports. No Git checkout is required.")
    missing = [output for output in ("bin/arta-lean", "lib/lean/ArtaReader.olean")
               if not (ROOT / ".lake/build" / output).is_file()]
    for output in missing:
        print(f"Missing {output}. Run lake exe cache get and lake build.", file=sys.stderr)
        failed = True
    # Lake compares each source with the build, which takes a second or two. So a check does not ask it.
    if not missing and processes.run(["lake", "build", "--no-build"], cwd=ROOT, capture_output=True).returncode:
        print("The build is older than the sources. Run lake exe cache get and lake build.", file=sys.stderr)
        failed = True
    try:
        after_corpus_check(ROOT, lambda _: None)
        indexed_theorems(*release_index())  # Refuses an index entry outside the checked corpus.
        print("Git and installed corpus ready for every indexed theorem and the replay.")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"Indexed manuscripts and replay require Git and the built corpus: {error}", file=sys.stderr)
        failed = True
    if not _check_render_bridge():
        failed = True
    return int(failed)


def main(args: list[str]) -> int:
    match args:
        case ["doctor"]:
            return doctor()
        case ["replay"]:
            replay()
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
                                          span=None, unsupported=True, unanswered=None)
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


def end_with_the_checker() -> None:
    """End with the checker that started this program, if one did. The thread that watches it takes no signal."""
    if (checker := os.environ.pop(CHECKER_PID, None)) is not None:
        while_signals_wait(threading.Thread(target=end_with, args=(int(checker),), daemon=True).start)


def end_with(checker: int) -> None:
    """End as SIGTERM would, with every command of ours, once the checker that started us is gone. Whoever ends the
    checker signals that process alone."""
    while os.getppid() == checker:
        time.sleep(1)
    os.kill(os.getpid(), signal.SIGTERM)


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(4200)
    end_with_the_checker()
    sys.exit(run_cli(lambda: main(sys.argv[1:])))
