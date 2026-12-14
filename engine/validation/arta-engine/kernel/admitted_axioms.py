"""An axiom is admitted by its record, never by its name, and the engine keeps no list of the names.

The pinned foundation's own records decide admission (`Foundation.admits`), for the kernel's
interface and for the comparator alike. Before, the comparator kept the three names beside the
foundation and admitted any postulate that took one, leaving a later comparison to notice a
different record. The controls run the installed kernel on a solution, an inventory and a host
in which `propext` has another record: each is refused, or given no verdict, as an unpermitted
axiom. The same record in the reader's challenge is still a foundation that differs from the
installation.

The names themselves are data of the pinned installer alone: engine/kernel/foundation.txt lists
the roots, and the build pins their export. The installed foundation's axiom rows are the three
standard axioms, stated here as an independent oracle, and no source of the engine, of its trusted
runtime or of offline admission names one, whole or split across literals (`"prop" ++ "ext"`).
Core's control fixtures (ArtaEngine/Core/controls) keep the literal names for the same reason
and are not read here.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from extra_declarations import TRUE, TRUE_INTRO, Name, Records, dotted, wire_name
from primitives import Row, index, obj
from test_verdict import ROOT, check

PROPEXT: Name = ("propext",)
STANDARD = ["Classical.choice", "Quot.sound", "propext"]
ROOTS = "engine/kernel/foundation.txt"
# The trusted runtime is built from ArtaEngine and engine/reader, and engine/runtime builds and
# audits it and writes the public record's schema.
TREES = ("ArtaEngine", "ArtaOffline", "engine/kernel", "engine/reader", "engine/runtime")
ORACLES = "ArtaEngine/Core/controls"
BUILD_OUTPUT = {".lake", "__pycache__"}
# A name split across literals ("prop" ++ "ext", Name.mkStr2 "Quot" "sound") is spelled again once
# quotes, backticks, brackets, separators, `+` and whitespace are gone, a dotted name without its dot.
GLUE = re.compile(rb"""["'`\s+,()\[\]{}]""")
# Sources that each spell an admitted axiom, all of which the scan must find: a split spelling in
# Main.lean, comments in the schema writer and the build, and two names given component by
# component.
PROBES = {
    "ArtaEngine/Main.lean": b'def admitted := "prop" ++ "ext"\n',
    "engine/runtime/FinalRecordSchema.lean": b"-- Classical.choice\n",
    "engine/runtime/build.py": b"# Quot.sound\n",
    "ArtaEngine/Check/Probe.lean": b'def admitted : Lean.Name := .str (.str .anonymous "Quot") "sound"\n',
    "engine/reader/probe.py": b'ADMITTED = ["Classical", "choice"]\n',
}


def spells(text: bytes, names: list[bytes]) -> bool:
    """Whether `text` spells one of `names`, whole or split across literals."""
    squeezed = GLUE.sub(b"", text)
    return any(name in text or name in squeezed or name.replace(b".", b"") in squeezed for name in names)


def namers(root: Path, names: list[bytes]) -> set[str]:
    """The engine sources that spell one of `names`."""
    found = set()
    for tree in TREES:
        for path in (root / tree).rglob("*"):
            relative = path.relative_to(root)
            if (path.is_file() and BUILD_OUTPUT.isdisjoint(path.parts) and str(relative) != ROOTS
                    and Path(ORACLES) not in relative.parents and spells(path.read_bytes(), names)):
                found.add(str(relative))
    return found


def probe_namers(names: list[bytes]) -> None:
    """The scan finds each of the PROBES spellings in a tree that holds only them."""
    with TemporaryDirectory() as temp:
        root = Path(temp)
        for relative, text in PROBES.items():
            (root / relative).parent.mkdir(parents=True, exist_ok=True)
            (root / relative).write_bytes(text)
        missed = set(PROBES) - namers(root, names)
        assert not missed, f"the name scan missed admitted axioms spelled in {sorted(missed)}"


def axiom_names(foundation: bytes) -> list[str]:
    """The names of the foundation's axiom rows."""
    records = Records(foundation)
    named = {at: name for name, at in records.ids.items()}
    return [dotted(named[index(obj(row["axiom"])["name"])]) for line in records.lines
            if "axiom" in (row := obj(json.loads(line)))]


def forged(foundation: bytes) -> Records:
    """The foundation with `propext` restated as an axiom of `True`."""
    records = Records(foundation)
    at = records.ids[PROPEXT]
    kept = [line for line in records.lines if obj(obj(json.loads(line)).get("axiom", {})).get("name") != at]
    assert len(kept) == len(records.lines) - 1, "expected one axiom row for propext"
    records.lines = kept
    records.axiom(PROPEXT, records.const(TRUE))
    return records


def main() -> None:
    kernel = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".cache/arta-kernel/bin/arta-kernel"
    foundation = kernel.with_name("foundation.ndjson").read_bytes()
    theorem: Name = ("Book", "thm")
    with TemporaryDirectory(dir=ROOT / ".cache") as temp:
        directory = Path(temp)
        headings = directory / "headings.json"

        def write_headings(rows: list[Row]) -> None:
            headings.write_text(json.dumps(rows), encoding="utf-8")

        def stated(records: Records, path: str) -> Path:
            records.axiom(theorem, records.const(TRUE))
            return records.write(directory / path)

        def proved(records: Records, path: str) -> Path:
            records.fact(theorem, TRUE_INTRO)
            return records.write(directory / path)

        write_headings([{"theorem": wire_name(theorem)}])
        challenge = stated(Records(foundation), "challenge.ndjson")
        solution = proved(Records(foundation), "solution.ndjson")
        check(kernel, [headings, challenge, solution], 0, "the foundation's own axioms")
        other = proved(forged(foundation), "forged-solution.ndjson")
        check(kernel, [headings, challenge, other], 1,
              "a submitted axiom takes propext's name with another record", "unpermitted axiom propext")
        check(kernel, [headings, challenge, solution, other], 2,
              "an inventory's axiom takes propext's name with another record", "unpermitted axiom propext")
        check(kernel, [headings, stated(forged(foundation), "forged-challenge.ndjson"), solution], 2,
              "the challenge's propext has another record",
              "reader foundation differs from installation: propext")
        host = forged(foundation).write(directory / "forged-host.ndjson")
        write_headings([{"theorem": wire_name(theorem)},
                        {"hostSha256": hashlib.sha256(host.read_bytes()).hexdigest()}])
        check(kernel, ["--host", host, headings, challenge, solution], 2,
              "a host's axiom takes propext's name with another record", "unpermitted axiom propext")
        print("PASS a postulate under an admitted axiom's name with another record is not admitted", flush=True)

    names = axiom_names(foundation)
    assert sorted(names) == STANDARD, f"the installed foundation's axioms are {names}"
    probe_namers([name.encode() for name in names])
    found = namers(ROOT, [name.encode() for name in names])
    assert not found, f"sources that name an admitted axiom: {sorted(found)}"
    print("PASS the installed foundation holds the three standard axioms, and only the pinned roots name them",
          flush=True)


if __name__ == "__main__":
    main()
