"""Check through the real trusted build that the object store reuses exactly what it may, and that
a warm build answers exactly as a cold one.

In a private checkout with an empty store of its own: an unchanged rebuild reuses every module; a one-byte edit to a module
misses the store for that module and reuses every module that does not import it; and when an
edit changes a module's outputs, every module that imports it, directly or not, is compiled again
although its own source is unchanged, because its key covers its imports' outputs. Reverting the
edit reuses every module again. The unchanged rebuild and a build that fails on a type error each
exit and print exactly as the same build does with the store off (sealed_differential.normalize
removes only what differs between any two runs), and a fresh rebuild compiles every module and
finds each one's outputs, byte for byte, in the store. Run it in a gate slot.
"""

from __future__ import annotations

from collections.abc import Callable
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import cast

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.gate import in_slot, run_supervised
from engine.reader.trust import imported_modules
from engine.runtime.build import INPUTS, ROOT
from validation.gated_controls import BUILD_SECONDS
from engine.runtime.objects import FRESH, KEY, LOCATION, OFF

LINE = re.compile(r"Checking (\S+)( \(stored objects\))?")


def load_normalize() -> Callable[[str, str], str]:
    """What sealed_differential removes from a build's output before comparing it with another's."""
    spec = importlib.util.spec_from_file_location("sealed_differential",
                                                  Path(__file__).with_name("sealed_differential.py"))
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return cast(Callable[[str, str], str], getattr(module, "normalize"))


normalize = load_normalize()


def run(work: Path, **variables: str) -> subprocess.CompletedProcess[str]:
    """One trusted build of the checkout, with these variables set."""
    # A different fixed seed in the cold build exposes hash-dependent compiler and link order.
    env = {**os.environ, "PYTHONHASHSEED": "4", **variables}
    return run_supervised(["lake", "-d", "engine/runtime", "build", "--wfail", "trustedRuntime"],
                          timeout=BUILD_SECONDS, cwd=work, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)


def reuse(done: subprocess.CompletedProcess[str]) -> dict[str, bool]:
    """Each trusted module of one successful build, and whether its objects were reused."""
    if done.returncode:
        raise ValueError(f"expected the trusted build to pass:\n{done.stdout}")
    modules = {m[1].replace("/", "."): bool(m[2])
               for line in done.stdout.splitlines() if (m := LINE.fullmatch(line.strip()))}
    if not modules:
        raise ValueError(f"no module lines in the trusted build:\n{done.stdout}")
    return modules


def build(work: Path) -> dict[str, bool]:
    return reuse(run(work))


def same_as_cold(label: str, work: Path, warm: subprocess.CompletedProcess[str]) -> None:
    """The warm build exits and prints exactly as the same build with the store off."""
    cold = run(work, PYTHONHASHSEED="1", **{LOCATION: OFF})
    if (warm.returncode, normalize(warm.stdout, str(work))) != (cold.returncode, normalize(cold.stdout, str(work))):
        raise ValueError(f"{label}: the warm build answered differently from the cold one\n"
                         f"--- warm, exit {warm.returncode}\n{warm.stdout}\n"
                         f"--- cold, exit {cold.returncode}\n{cold.stdout}")
    print(f"{label}: the warm and the cold build both exit {warm.returncode}, with the same output", flush=True)


def entries(store: Path) -> int:
    return sum(1 for shard in store.iterdir() if shard.is_dir()
               for entry in shard.iterdir() if KEY.fullmatch(entry.name))


def source(work: Path, module: str) -> Path:
    rel = Path(*module.split(".")).with_suffix(".lean")
    return work / ("engine/reader" / rel if module.startswith("ArtaReader.") else rel)


def importers(work: Path, modules: set[str], changed: str) -> set[str]:
    """Every module that imports `changed`, directly or through another module."""
    imports = {m: set(imported_modules(source(work, m).read_text())) & modules for m in modules}
    found = {changed}
    while grown := {m for m in modules if imports[m] & found} - found:
        found |= grown
    return found - {changed}


def expect(label: str, reused: dict[str, bool], compiled: set[str]) -> None:
    actual = {m for m, r in reused.items() if not r}
    if actual != compiled:
        raise ValueError(f"{label}: expected to compile {sorted(compiled)}, compiled {sorted(actual)}")
    print(f"{label}: compiled {len(actual)} of {len(reused)} modules, reused the rest", flush=True)


def main() -> None:
    if not in_slot():
        raise SystemExit("run the object store controls in a gate slot")
    (ROOT / ".cache").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-objects-") as directory:
        work = Path(directory)
        INPUTS.copy_to(ROOT, work)
        # An empty store of its own: in the shared one, an earlier run has stored the edited sources.
        store = work / ".cache/arta-runtime-objects"
        os.environ[LOCATION] = str(store)
        first = build(work)
        warm = run(work)
        expect("unchanged rebuild", reuse(warm), set())
        same_as_cold("unchanged rebuild", work, warm)
        # Every module came from the store, so each has an entry; a fresh build that compiles every module and
        # adds no entry compared them all. A build that never saw FRESH reuses them all and adds none either.
        held = entries(store)
        if (fresh := run(work, **{FRESH: "1"})).returncode or entries(store) != held:
            raise ValueError(f"fresh rebuild: expected each module's outputs to equal its entry's, with {held} entries "
                             f"before and {entries(store)} after:\n{fresh.stdout}")
        expect("fresh rebuild", reuse(fresh), set(first))
        print(f"fresh rebuild: each of the {len(first)} modules' outputs is byte for byte as stored", flush=True)
        modules = set(first)
        # The engine module with the fewest importers that has some, so the control stays small.
        counts = {m: len(importers(work, modules, m)) for m in sorted(modules) if m.startswith("ArtaEngine.")}
        target = min((m for m, n in counts.items() if n), key=lambda m: (counts[m], m))
        path = source(work, target)
        original = path.read_bytes()
        try:
            path.write_bytes(original + b"\n")
            edited = build(work)
            if edited[target]:
                raise ValueError(f"one-byte edit: {target} came from the store")
            stray = {m for m, r in edited.items() if not r} - {target} - importers(work, modules, target)
            if stray:
                raise ValueError(f"one-byte edit: compiled modules that do not import {target}: {sorted(stray)}")
            above = importers(work, modules, target)
            rebuilt = sum(not edited[m] for m in above)
            print(f"one-byte edit of {target}: missed the store; {rebuilt} of its {len(above)} importers "
                  "compiled (their keys cover its outputs, which a blank line may leave unchanged)", flush=True)
            path.write_bytes(original + b"\nprivate def objectStoreControl : Nat := 1\n")
            expect(f"new declaration in {target} (red: its importers' sources are unchanged)",
                   build(work), {target} | importers(work, modules, target))
            path.write_bytes(original + b'\nprivate def objectStoreControl : Nat := "a type error"\n')
            failed = run(work)
            if not failed.returncode:
                raise ValueError(f"type error in {target}: expected the trusted build to fail:\n{failed.stdout}")
            same_as_cold(f"type error in {target}", work, failed)
        finally:
            path.write_bytes(original)
        expect("reverted edit", build(work), set())


if __name__ == "__main__":
    main()
