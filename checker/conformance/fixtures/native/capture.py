# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Capture Arta Lean's native `check --json` records from real runs.

Each line of artaLean.ndjson is one run: its command, exit status, the
SHA-256 digests of the submitted file and exact stdout bytes, and the record
stdout holds. The first line names the checker commit and executable digest.

Author files are restored from .lean.txt in a fixed scratch directory because Arta
Lean reports an author file's absolute path as its target; a fixed path keeps
the capture reproducible and free of the capturing machine's home directory.

    python3 fixtures/native/capture.py       # from checker/conformance, after lake build
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parents[2]
SCRATCH = Path("/tmp/arta-native-capture")
TIMEOUT_SECONDS = 900

# (name, operands after `check`): an author file is named by its input file.
RUNS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("book accepted", ("@book.lean", "--json")),
    ("validation failed, scope passed", ("@eval-before-book.lean", "--json")),
    ("draft, scope unchecked", ("@draft.lean", "--not-a-book", "--json")),
    ("missing book declaration", ("@draft.lean", "--json")),
    ("frontend failed", ("@frontend-error.lean", "--json")),
    ("junk reported", ("@book.lean", "--junk=report", "--prose-strict", "--json")),
    ("indexed accepted", ("manuscripts/zero_smul/proof.arta.lean", "--theorem",
                          "Corpus.Axler.zero_smul", "--json")),
    ("indexed wrong step", ("@zero_smul-wrong-step.arta.lean", "--theorem",
                            "Corpus.Axler.zero_smul", "--json")),
    ("indexed changed heading", ("@zero_smul-changed-heading.arta.lean", "--theorem",
                                 "Corpus.Axler.zero_smul", "--json")),
    ("indexed unknown theorem", ("manuscripts/zero_smul/proof.arta.lean", "--theorem",
                                 "Corpus.Axler.no_such_theorem", "--json")),
    ("indexed parallelogram", ("manuscripts/parallelogram/proof.arta.lean", "--theorem",
                               "Corpus.Axler.parallelogram", "--json")),
    ("indexed choose in block", ("manuscripts/ordered_degrees_independent/proof.arta.lean", "--theorem",
                                 "Corpus.Axler.ordered_degrees_independent", "--json")),
)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def restore_inputs(scratch: Path) -> None:
    for source in sorted((HERE / "inputs").glob("*.lean.txt")):
        shutil.copyfile(source, scratch / source.with_suffix("").name)


def main() -> int:
    # The build reads everything in checker/ except this harness, so the commit that
    # names the checker is the last one to change anything else, with no edits since.
    outside = [".", ":(exclude)conformance"]
    git = ["git", "-C", str(CHECKER)]
    dirty = subprocess.run([*git, "status", "--porcelain", "--", *outside], check=True,
                           capture_output=True, text=True, timeout=30).stdout
    if dirty:
        raise SystemExit(f"the checker has uncommitted changes:\n{dirty}")
    commit = subprocess.run([*git, "log", "-1", "--format=%H", "--", *outside], check=True,
                            capture_output=True, text=True, timeout=30).stdout.strip()
    executable = CHECKER / ".lake/build/bin/arta-lean"
    SCRATCH.mkdir()  # fails if a previous capture left it behind
    try:
        restore_inputs(SCRATCH)
        lines = [json.dumps({"checkerCommit": commit,
                             "executableSha256": sha256(executable.read_bytes())})]
        for name, operands in RUNS:
            argv = ["./arta-lean", "check",
                    *(str(SCRATCH / o[1:]) if o.startswith("@") else o for o in operands)]
            input_sha256 = sha256((CHECKER / argv[2]).read_bytes())
            run = subprocess.run(argv, cwd=CHECKER, capture_output=True, timeout=TIMEOUT_SECONDS,
                                 env={**os.environ, "LEAN_NUM_THREADS": "2"})
            record = json.loads(run.stdout)
            lines.append(json.dumps({"name": name, "argv": argv, "exit": run.returncode,
                                     "inputSha256": input_sha256, "stdoutSha256": sha256(run.stdout),
                                     "record": record},
                                    ensure_ascii=False))
            print(f"{name}: exit {run.returncode}, {record['status']}, {record['stages']}",
                  flush=True)
        (HERE / "artaLean.ndjson").write_text("\n".join(lines) + "\n", encoding="utf-8")
    finally:
        shutil.rmtree(SCRATCH)
    return 0


if __name__ == "__main__":
    sys.exit(main())
