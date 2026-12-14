"""Build the standalone registration tool through the Lean gate."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(ROOT))

from engine.gate import gate_command, gated_environment

BUILD = ROOT / ".cache/arta-registration"
RUNTIME_LIB = ROOT / "engine/runtime/.lake/build/lib/lean"
BINARY = BUILD / "arta-register"


def build(out_dir: Path | None = None) -> Path:
    """Compile and link `engine/registration/RegisteredHeading.lean` through `engine/gate.py`."""
    lean = shutil.which("lean")
    if lean is None:
        raise RuntimeError("lean missing from PATH")
    gate = gate_command()
    dest = (out_dir or BUILD).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    probe_env = gated_environment(ELAN_TOOLCHAIN=pin)
    sysroot = Path(
        subprocess.check_output([gate, lean, "--print-prefix"], env=probe_env, text=True).strip()
    ).resolve()
    lean_path = os.pathsep.join([str(dest), str(RUNTIME_LIB), str(sysroot / "lib/lean")])
    env = gated_environment(ELAN_TOOLCHAIN=pin, LEAN_PATH=lean_path)

    source = HERE / "RegisteredHeading.lean"
    olean = dest / "RegisteredHeading.olean"
    c_file = dest / "RegisteredHeading.c"
    obj_file = dest / "RegisteredHeading.o"
    staged = dest / "arta-register.new"
    binary = dest / "arta-register"

    subprocess.run(
        [
            gate,
            sysroot / "bin/lean",
            "-R",
            HERE,
            "-DwarningAsError=true",
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            "-o",
            olean,
            "-c",
            c_file,
            source,
        ],
        env=env,
        check=True,
    )
    subprocess.run([sysroot / "bin/leanc", "-O2", "-c", c_file, "-o", obj_file], env=env, check=True)
    subprocess.run(
        [
            sysroot / "bin/leanc",
            obj_file,
            RUNTIME_LIB.parent / "libartaRuntime_ArtaEngine.a",
            RUNTIME_LIB.parent / "libartaRuntime_ArtaReader.a",
            "-lLeanExport",
            "-linitialize_minimal",
            "-o",
            staged,
        ],
        env=env,
        check=True,
    )
    staged.replace(binary)
    return binary


if __name__ == "__main__":
    print(build(), flush=True)
