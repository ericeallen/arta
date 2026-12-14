"""Link a new private Comparator import on a disposable copy of the installed kernel."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
KERNEL = ROOT / ".cache/arta-kernel"
# Variables a compiler or linker reads. The caller sets each, and none may reach the counter's link.
COMPILER_SETTINGS = {"LIBRARY_PATH": "/nonexistent", "CPATH": "/nonexistent", "SDKROOT": "/nonexistent",
                     "LDFLAGS": "-L/nonexistent"}
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import SLOT, run_supervised, slot_lean_processes


class WireCountImports(unittest.TestCase):
    def test_private_import(self) -> None:
        scratch = tempfile.TemporaryDirectory(prefix="wire count ")
        self.addCleanup(scratch.cleanup)
        work = Path(scratch.name).resolve()
        here = work / HERE.relative_to(ROOT)
        sources = run_supervised([HERE / "wire-count.sh", "--list", "sources"], timeout=10,
                                 stdout=subprocess.PIPE, check=True).stdout
        for name in sources.removesuffix(b"\0").split(b"\0"):
            path = Path(os.path.abspath(os.fsdecode(name)))
            dest = work / path.relative_to(ROOT)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, dest)
        fixture = KERNEL / "bin/foundation.ndjson"
        # The staged counter must refuse before it even has a compiler to run.
        outside = run_supervised([here / "wire-count.sh", fixture], capture_output=True, text=True,
                                 env={**os.environ, SLOT: ""}, timeout=10)
        self.assertNotEqual(outside.returncode, 0)
        self.assertIn("run inside the Lean slot", outside.stderr)
        kernel = work / KERNEL.relative_to(ROOT)
        obj = kernel / "obj"
        shutil.copytree(KERNEL / "obj", obj)
        toolchain = (KERNEL / "toolchain").resolve()
        extra = work / "extra"
        extra.mkdir()
        argv, settings, threads = work / "link-arguments", work / "link-settings", work / "lean-threads"
        env = {**os.environ, "LEAN_SYSROOT": str(toolchain), "LEAN_PATH": str(obj)}
        # Every Lean run the counter makes keeps the bound the gate gave this slot.
        slot_threads = str(slot_lean_processes(env))
        # Observe the counter's actual link: its arguments, and which compiler settings reach it; and
        # the thread bound each Lean run receives. A second Lean search directory lets the control
        # later displace just one import outside the directory of native objects. The counter links
        # in a fixed environment, so the wrappers hold their paths themselves.
        wrappers = kernel / "toolchain/bin"
        wrappers.mkdir(parents=True)
        reached = " ".join(f"${{{name}+{name}}}" for name in COMPILER_SETTINGS)
        for tool, action in (("leanc", f"printf '%s\\0' \"$@\" > {shlex.quote(str(argv))}\n"
                                       f"printf '%s\\n' {reached} > {shlex.quote(str(settings))}"),
                             ("lean", f'export LEAN_PATH="$LEAN_PATH":{shlex.quote(str(extra))}\n'
                                      f'echo "${{LEAN_NUM_THREADS-unset}}" >> {shlex.quote(str(threads))}')):
            wrapper = wrappers / tool
            tools = shlex.quote(str(toolchain))
            wrapper.write_text(f'#!/bin/sh\nset -eu\nexport LEAN_SYSROOT={tools}\n{action}\n'
                               f'exec {tools}/bin/{tool} "$@"\n')
            wrapper.chmod(0o755)

        kinds = {"axiom", "def", "thm", "opaque", "quot", "inductive"}
        count = sum(not kinds.isdisjoint(json.loads(line)) for line in fixture.read_bytes().splitlines())

        def counter(error: str | None = None) -> None:
            result = run_supervised([here / "wire-count.sh", fixture], env={**env, **COMPILER_SETTINGS},
                                    capture_output=True, text=True, timeout=120)
            if settings.exists():
                self.assertEqual(settings.read_text().split(), [], "compiler settings reached the link")
                settings.unlink()
            self.assertEqual(set(threads.read_text().split()), {slot_threads}, "a Lean run lost its bound")
            threads.unlink()
            if error is None:
                # The count is stdout's one line; stderr carries diagnostics, which it may.
                self.assertEqual((result.returncode, result.stdout), (0, f"{count}\n"), result.stderr)
            else:
                self.assertNotEqual(result.returncode, 0, f"accepted {error}: {result.stdout!r} {result.stderr!r}")
                self.assertEqual(result.stdout, "")
                self.assertIn(error, result.stderr)

        def linked_objects() -> list[Path]:
            args = argv.read_bytes().split(b"\0")
            argv.unlink()
            objects = [Path(os.fsdecode(arg)).resolve() for arg in args if arg.endswith(b".o")]
            self.assertEqual(len(objects), len(set(objects)), "duplicate linker inputs")
            return objects

        counter()
        original = linked_objects()
        counter()
        self.assertFalse(argv.exists(), "relinked a warm counter")

        module = Path("ArtaEngine/Kernel/Comparator")
        source = work / module.with_suffix(".lean")
        source.parent.mkdir(parents=True)
        header, separator, body = (ROOT / module.with_suffix(".lean")).read_text().partition("module\n")
        self.assertTrue(separator, "expected a module header in Comparator")
        source.write_text(header + separator + "import WireProbe\n" + body)
        (work / "WireProbe.lean").write_text("module\npublic def wireCountProbe := 11\n")
        lean, leanc = (toolchain / "bin" / name for name in ("lean", "leanc"))
        for changed in (Path("WireProbe"), module):
            dest = obj / changed
            run_supervised([lean, "-R", work, "-DwarningAsError=true", "-o", dest.with_suffix(".olean"),
                            "-c", dest.with_suffix(".c"), work / changed.with_suffix(".lean")],
                           env=env, check=True, timeout=120)
            run_supervised([leanc, "-O2", "-c", dest.with_suffix(".c"), "-o", dest.with_suffix(".o")],
                           env=env, check=True, timeout=120)
        (obj / "Unused.o").write_text("unrelated invalid native object")
        # Freeze the unmutated link set, so the new import is the sole missing initializer.
        c = work / "WireCount.c"
        run_supervised([lean, "-R", here, "-c", c, here / "WireCount.lean"], env=env, check=True, timeout=120)
        red = run_supervised([leanc, "-O2", c, *original, "-linitialize_minimal", "-o", work / "old-link"],
                             env=env, capture_output=True, text=True, timeout=120)
        self.assertNotEqual(red.returncode, 0)
        symbols = set(re.findall(r"undefined symbol: (\S+)", red.stderr))
        self.assertIn("initialize_WireProbe", symbols, red.stderr)
        self.assertLessEqual(symbols, {"initialize_WireProbe", "runtime_initialize_WireProbe"}, red.stderr)

        counter()
        self.assertEqual(set(linked_objects()), {*original, obj / "WireProbe.o"})
        print(f"{count} declaration rows; {len(original)} objects, then WireProbe alone added.", flush=True)
        for ext in ("olean", "o"):
            missing = obj / f"WireProbe.{ext}"
            saved = work / missing.name
            missing.rename(saved)
            counter("WireProbe" if ext == "olean" else missing.name)
            saved.rename(missing)

        # Displace just the new direct import after warming the binary with all roots present.
        root = here / "WireCount.lean"
        root.write_text("import WireProbe\n" + root.read_text())
        counter()
        linked_objects()
        for path in obj.glob("WireProbe.*"):
            path.rename(extra / path.name)
        counter("WireProbe")
        self.assertFalse(argv.exists(), "invoked the linker with a partial closure")

        root.unlink()
        counter("WireCount.lean")
        root.write_text("import Init\n")
        counter("empty")


if __name__ == "__main__":
    unittest.main(verbosity=2)
