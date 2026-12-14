"""Record every sealed-core mutation build, and compare two recordings verdict by verdict.

    python3 validation/arta-engine/runtime/sealed_differential.py record OUT
    python3 validation/arta-engine/runtime/sealed_differential.py compare A B [SUMMARY]

`record` runs the groups of ArtaEngine/Core/controls/seals.py exactly as that script does (each
group in its own private checkout and gate slot), but each trusted build also appends its exit
status, output, time and the modules it took from the object store to OUT/<group>.jsonl, and a
group that runs to its end leaves OUT/<group>.complete with its number of builds. Set
ARTA_RUNTIME_FRESH=1 for a fully fresh recording. `compare` requires the same builds, in the same
order, with the same exit status and the same output, after the normalization below, and writes a
per-build summary if asked.

What a comparison certifies is every case of seals.py with the object store in use, so it also
refuses a pair that does not cover that: a recording must hold every group of seals.py's GROUPS,
each run to its end, its builds numbered 0, 1, ... so that the two sides pair case by case; and in
each group at least one side must have taken module results from the store. A single build may take
none, as one that fails at its first module does. What a build took from the store is what the
build itself recorded taking, in a file of its own (build.REUSE_RECORD), never what its output
says: a compiler message can quote a progress line.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from typing import TypedDict, cast

ROOT = Path(__file__).resolve().parents[3]
SEALS = ROOT / "ArtaEngine/Core/controls/seals.py"
RECORD = "ARTA_SEALED_RECORD"
COMPLETE = ".complete"  # beside a group's rows, once the group has run to its end


class Build(TypedDict):
    group: str
    index: int
    seconds: float
    returncode: int
    checkout: str
    output: str
    stored: list[str]  # the modules the build recorded taking from the object store, in order


def control_groups(seals: object) -> tuple[Callable[[Path], None], ...]:
    """seals.py's control groups, in its order."""
    return cast(tuple[Callable[[Path], None], ...], getattr(seals, "GROUPS"))


def load_seals() -> object:
    sys.path.insert(0, str(ROOT))
    spec = importlib.util.spec_from_file_location("seals", SEALS)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def recording(seals: object, out: Path, group: str) -> Callable[[], int]:
    """Wrap seals.build, which every mutation of every group calls, to record each build, with the
    modules the build recorded taking from the object store in a new file of its own. The result
    counts the builds recorded so far."""
    from engine.runtime.build import REUSE_RECORD

    original = cast(Callable[[Path], "subprocess.CompletedProcess[str]"], getattr(seals, "build"))
    index = 0

    def build(work: Path) -> subprocess.CompletedProcess[str]:
        nonlocal index
        with TemporaryDirectory() as scratch:
            reused = Path(scratch) / "reused"
            os.environ[REUSE_RECORD] = str(reused)  # seals.build runs the trusted build in this environment
            start = time.monotonic()
            try:
                result = original(work)
            finally:
                os.environ.pop(REUSE_RECORD, None)
            seconds = round(time.monotonic() - start, 2)
            stored = reused.read_text().splitlines() if reused.exists() else []
        row: Build = {"group": group, "index": index, "seconds": seconds, "returncode": result.returncode,
                      "checkout": str(work), "output": result.stdout, "stored": stored}
        with (out / f"{group}.jsonl").open("a") as stream:
            stream.write(json.dumps(row) + "\n")
        index += 1
        return result

    setattr(seals, "build", build)
    return lambda: index


def normalize(output: str, checkout: str) -> str:
    """A build's output with what legitimately differs between two runs removed: the private
    checkout and build directory names, durations, the ownership audit's measured peak memory
    (checked against its budget in both), and which modules came from the object store. Each
    module's progress line is kept: a build reports the modules a serial build would, up to its
    first failure in order. object_controls.py compares its warm and cold builds this way too."""
    from engine.runtime.build import BUILD_DIRECTORY

    text = output.replace(checkout, "<checkout>")
    text = re.sub(rf"\b(?:tmp[a-z0-9_]{{8}}|{BUILD_DIRECTORY.pattern})\b", "<tmp>", text)
    text = re.sub(r"\b\d+(?:\.\d+)?m?s\b", "<time>", text)
    text = re.sub(r"peak RSS \d+ bytes \(budget", "peak RSS <bytes> bytes (budget", text)
    text = re.sub(r"^(\s*(?:\S+\s+)?Checking \S+) \(stored objects\)$", r"\1", text, flags=re.MULTILINE)
    return "\n".join(line for line in text.splitlines() if "modules reused from the object store" not in line)


def read(directory: Path, expected: Sequence[str]) -> dict[str, list[Build]]:
    """Every expected group's builds, each group run to its end and its builds numbered from 0."""
    groups = {path.stem: [cast(Build, json.loads(line)) for line in path.read_text().splitlines()]
              for path in sorted(directory.glob("*.jsonl"))}
    if sorted(groups) != sorted(expected):
        raise SystemExit(f"{directory} recorded the groups {sorted(groups)}; seals.py has {sorted(expected)}")
    for group, builds in groups.items():
        marker = directory / f"{group}{COMPLETE}"
        if not builds:
            raise SystemExit(f"{group} in {directory} recorded no builds")
        if not marker.is_file() or marker.read_text().strip() != str(len(builds)):
            raise SystemExit(f"{group} in {directory} did not run to its end: {marker} does not count "
                             f"its {len(builds)} builds")
        cases = [(b["group"], b["index"]) for b in builds]
        if cases != [(group, index) for index in range(len(builds))]:
            raise SystemExit(f"{group} in {directory} recorded the cases {cases}, not 0 to {len(builds) - 1}")
        if not all(isinstance(b.get("stored"), list) and all(isinstance(m, str) for m in b["stored"])
                   for b in builds):
            raise SystemExit(f"{group} in {directory} has a build without the modules it recorded taking from "
                             "the object store; its output alone cannot say (record it again)")
    return groups


def stored(builds: list[Build]) -> int:
    """How many module results the builds took from the object store, as each build recorded them."""
    return sum(len(b["stored"]) for b in builds)


def compare(a: Path, b: Path, summary: Path | None, expected: Sequence[str]) -> None:
    left, right = read(a, expected), read(b, expected)
    failures: list[str] = []
    rows: list[dict[str, object]] = []
    for group in left:
        if len(left[group]) != len(right[group]):
            failures.append(f"{group}: {len(left[group])} builds against {len(right[group])}")
            continue
        for x, y in zip(left[group], right[group], strict=True):
            left_text, right_text = normalize(x["output"], x["checkout"]), normalize(y["output"], y["checkout"])
            same = (x["returncode"], left_text) == (y["returncode"], right_text)
            if not same:
                failures.append(f"{group} build {x['index']}: exit {x['returncode']} against {y['returncode']}\n"
                                f"--- {a}\n{left_text}\n--- {b}\n{right_text}")
            rows.append({"group": group, "index": x["index"], "returncode": x["returncode"],
                         "identical": same, "seconds": [x["seconds"], y["seconds"]]})
    for group in left:
        seconds = [sum(r["seconds"] for r in side[group]) for side in (left, right)]
        hits = [stored(side[group]) for side in (left, right)]
        print(f"{group}: {len(left[group])} builds, {seconds[0]:.0f} s against {seconds[1]:.0f} s, "
              f"{hits[0]} against {hits[1]} module results from the object store", flush=True)
        if not any(hits):
            failures.append(f"{group}: neither recording took a module result from the object store, "
                            "so the comparison does not cover it")
    total = sum(len(builds) for builds in left.values())
    if summary is not None:
        summary.write_text(json.dumps({"a": str(a), "b": str(b), "builds": rows}, indent=1) + "\n")
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"All {total} sealed builds have the same exit status and output in {a} and {b}", flush=True)


def main(argv: list[str]) -> None:
    if argv[:1] == ["--group"] and (record := os.environ.get(RECORD)):
        seals = load_seals()
        recorded = recording(seals, Path(record), argv[1])
        from validation.gated_controls import run_groups
        run_groups(__file__, *control_groups(seals))
        # Only a group that returned ran every case; one that raised leaves no marker.
        (Path(record) / f"{argv[1]}{COMPLETE}").write_text(f"{recorded()}\n")
    elif len(argv) == 2 and argv[0] == "record":
        out = Path(argv[1]).resolve()
        out.mkdir(parents=True)
        os.environ[RECORD] = str(out)
        sys.argv[1:] = []  # run_groups reads its mode from the arguments
        seals = load_seals()
        from validation.gated_controls import run_groups
        run_groups(__file__, *control_groups(seals))
    elif len(argv) in (3, 4) and argv[0] == "compare":
        compare(Path(argv[1]), Path(argv[2]), Path(argv[3]) if len(argv) == 4 else None,
                [group.__name__ for group in control_groups(load_seals())])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
