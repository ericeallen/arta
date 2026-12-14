"""Run one inventoried negative comparison against both real kernel processes."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
import tempfile

from worker_controls import KERNEL, ROOT, check

if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import RecordedGroups, run_supervised  # noqa: E402

# Each kernel run records checker sessions under its registrar installation.
CHECKER_GROUPS = RecordedGroups("ARTA_CHECKER_GROUP_DIR", KERNEL / "arta-exec")


def row(fields: dict[str, object]) -> str:
    """One row in the exporter's form, the only form the arena reads: sorted keys and no white space."""
    return json.dumps(fields, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n"


@dataclass(frozen=True)
class Probe:
    cells: str
    formation: str
    theorem: str
    twin: str  # a fresh name, and the probe theorem under it


def readings(names: int, levels: int, expressions: int, equal: bool) -> Probe:
    """Emit the same Eq Nat 0 b and Eq.refl Nat 0 at either wire-table offset."""
    records: list[str] = []

    def node(table: str, i: int, tag: str, fields: object) -> None:
        records.append(row({table: i, tag: fields}))

    for i, (parent, name) in enumerate([(0, "Nat"), (1, "zero"), (1, "succ"), (0, "Eq"),
                                         (4, "refl"), (0, "Form"), (0, "Probe")], 1):
        node("in", names+i, "str", {"pre": names+parent if parent else 0, "str": name})
    node("il", levels+1, "succ", 0)
    node("ie", expressions, "sort", 0)
    for i, n in [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]:
        node("ie", expressions+i, "const", {"name": names+n, "us": [levels+1] if i >= 4 else []})
    for i, (f, a) in enumerate([(3, 2), (4, 1), (7, 2), (8, 2 if equal else 6),
                                 (5, 1), (10, 2)], 6):
        node("ie", expressions+i, "app", {"fn": expressions+f, "arg": expressions+a})
    form = {"name": names+6, "type": expressions, "levelParams": [], "all": [names+6],
            "value": expressions+9, "hints": "abbrev", "safety": "safe"}
    thm = {"name": names+7, "type": expressions+9, "levelParams": [], "all": [names+7],
           "value": expressions+11}
    twin = row({"in": names+8, "str": {"pre": 0, "str": "Twin"}}) + row({"thm": {**thm, "name": names+8,
                                                                                 "all": [names+8]}})
    return Probe("".join(records), row({"def": form}), row({"thm": thm}), twin)


def run() -> None:
    base = (KERNEL / "foundation.ndjson").read_bytes()
    assert hashlib.sha256(base).hexdigest() == (ROOT / "engine/kernel/foundation.sha256").read_text().strip()
    wire = base.decode()
    header = wire.splitlines(keepends=True)[0]
    entries = [json.loads(s) for s in wire.splitlines()]
    n, u, e = (sum(k in obj for obj in entries) for k in ["in", "il", "ie"])
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        formed, tail, expected = [directory / f"{x}.ndjson" for x in ("formed", "tail", "inventory")]

        def replay(code: int, diagnostic: str = "") -> None:
            done = run_supervised([KERNEL / "arta-kernel", "--negative-probe", formed, tail, expected],
                                  capture_output=True, text=True, timeout=90, recorded_groups=CHECKER_GROUPS)
            tag = {0: "verified negative probe", 1: "refused", 2: "no verdict"}[code]
            assert (done.returncode, done.stdout) == (code, tag+"\n") and diagnostic in done.stderr, done

        for equal in [False, True]:
            local = readings(0, 0, 0, equal)
            full = readings(n, u, e, equal)
            inventory = header + local.cells + local.formation + local.theorem
            candidate = header + local.cells + local.theorem
            before = wire + full.cells + full.formation
            job: list[object] = ["arta-negative-1", [[[], [], before, []]], 0, inventory, candidate]
            formed.write_text(before)
            tail.write_text(full.theorem)
            expected.write_text(inventory)
            if equal:
                check(job, 1, b"", b"negative comparison succeeded")
                replay(1, "negative comparison succeeded")
            else:
                check(job, 0, b"verified negative job 0 Probe\n")
                replay(0)
                # Keep the wire tables intact. The probe uses Nat and Eq and can
                # still type-check its formation without the final foundation axiom.
                assert "axiom" in entries[-1]
                short = "".join(wire.splitlines(keepends=True)[:-1])
                formed.write_text(short + full.cells + full.formation)
                replay(2, "reader challenge lacks Quot.sound")
                formed.write_text(before)
                check([*job[:-1], candidate.replace('"value":11', '"value":2')], 2, b"", b"differs")
                # The arena refuses a second record of the probe theorem, by name, before the probe
                # check reads it. Con-agua's refusal of a duplicate names nothing, so it cannot pass.
                tail.write_text(full.theorem + full.theorem)
                replay(2, "duplicate declaration Probe\n")
                # Only the record count refuses a fresh theorem added before the probe's own.
                tail.write_text(full.twin + full.theorem)
                replay(2, "probe extension must add exactly one fresh theorem after its formation")
                tail.write_text(full.theorem.replace(f'"value":{e+11}', f'"value":{e+2}'))
                replay(2, "probe theorem differs")
                tail.write_text(full.theorem)
                formed.write_text(before.replace('"value":'+str(e+9), '"value":'+str(e+11)))
                replay(2, "formation differs")
                formed.write_text(before.replace('"type":'+str(e)+',', '"type":'+str(e+1)+','))
                expected.write_text(inventory.replace('"type":0,','"type":1,'))
                replay(2, "prefix")
    print("Modular and replay probes locate the same mismatch; equality and damaged inputs cannot establish one.",
          flush=True)


if __name__ == "__main__":
    run()
