"""Run the real modular worker on a pinned foundation and a distinct-count provider pair."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import run_supervised  # noqa: E402

KERNEL = ROOT / ".cache/arta-kernel/bin"
# wire_count_controls.py gives one count of a fixture this long.
COUNT_SECONDS = 120
WORKER = ROOT / "engine/modules/.lake/build/bin/arta-module-worker"
TARGET = b'{"in":3002,"str":{"pre":0,"str":"BM1CountTarget"}}\n'
CHALLENGE = TARGET + b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":3002,"type":901}}\n'
SOLUTION = (TARGET + b'{"thm":{"all":[3002],"levelParams":[],"name":3002,"type":901,"value":949}}\n'
            b'{"in":3003,"str":{"pre":0,"str":"BM1CountData"}}\n'
            b'{"def":{"all":[3003],"hints":"abbrev","levelParams":[],"name":3003,'
            b'"safety":"safe","type":149,"value":203}}\n')


def check(payload: list[object], status: int, stdout: bytes, reason: bytes = b"") -> None:
    reply = run_supervised([WORKER], input=json.dumps(payload).encode(), capture_output=True, timeout=120)
    if (reply.returncode, reply.stdout) != (status, stdout) or reason not in reply.stderr:
        raise AssertionError((reply.returncode, reply.stdout, reply.stderr))


def run() -> None:
    base = (KERNEL / "foundation.ndjson").read_bytes()
    assert hashlib.sha256(base).hexdigest() == (ROOT / "engine/kernel/foundation.sha256").read_text().strip()
    wire = base.decode("utf-8")
    print("Checking the installed foundation in the modular worker", flush=True)
    check(["arta-module-jobs-1", [[[], [], wire, []]]], 0, b"verified local jobs 1\n")
    before: list[object] = [[[], [], wire, []]]
    check(["arta-module-replacement-1", before, 0, before], 0, b"verified replacement own jobs [0]\n")
    check(["arta-module-replacement-1", before, 1, before], 1, b"", b"no such owner")
    check(["arta-module-replacement-1", before, 0, []], 1, b"", b"changed the chapter set")
    check(["arta-module-jobs-1", []], 1, b"", b"missing its foundation")
    check(["verified local jobs 1"], 2, b"", b"unknown modular job")
    # The book manifest's decoder reads the worker's names too.
    check(["arta-module-jobs-1", [[[], [], wire, [["Nat", ""]]]]], 2, b"", b"empty name component")
    check(["arta-module-jobs-1", [[[], [], wire, [[]]]]], 2, b"", b"missing structured name")
    with tempfile.TemporaryDirectory() as scratch:
        counts = []
        streams = []
        for label, suffix in [("challenge", CHALLENGE), ("solution", SOLUTION)]:
            path = Path(scratch) / (label + ".ndjson")
            data = base + suffix
            path.write_bytes(data)
            counts.append(int(run_supervised([ROOT / "validation/arta-engine/kernel/wire-count.sh", path],
                                             timeout=COUNT_SECONDS, stdout=subprocess.PIPE, check=True).stdout))
            streams.append(data.decode("utf-8"))
    nc, ns = counts
    c, s = streams
    assert (nc, ns) == (470, 471)
    print("Checking both provider counts, the named theorem, and the submitted proof", flush=True)
    check(["arta-provider-1", c, nc, s, ns, [["BM1CountTarget"]]], 0, b"verified provider 470 471 1\n")
    check(["arta-provider-1", c, ns, s, nc, [["BM1CountTarget"]]], 2, b"", b"wire count differs")
    check(["arta-provider-1", c, nc, s, ns, [["Other"]]], 1, b"", b"headers differ")
    check(["arta-provider-1", c, nc, s.replace('"value":949}}\n{"in":3003', '"value":203}}\n{"in":3003'),
           ns, [["BM1CountTarget"]]], 1, b"", b"type mismatch")
    print("Modular worker subprocess controls passed.", flush=True)


if __name__ == "__main__":
    run()
