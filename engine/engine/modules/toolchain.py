"""The modular worker's pinned Lean compiler: where a checkout finds it, and the check that it is there.

The ConLeche modular checker and `ArtaModules` library are pinned to Lean 4.35.0 (commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), separate from the repository's main Lean 4.36
toolchain. Every step that compiles or runs the modular worker resolves and validates its compiler
here (stripping `FOREIGN` Lean/Lake environment variables from any enclosing 4.36 session and
checking `lean --githash` through the Lean gate), so a missing or mismatched compiler fails at once
with a message naming the paths searched and the exact revision required.

    python3 -m engine.modules.toolchain    prints the compiler's root, or names what is missing and exits 1
    python3 -m engine.modules.toolchain --exec COMMAND...    checks the compiler, then runs the command
"""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
from typing import Final

from engine.gate import gate_command, in_slot

ROOT: Final = Path(__file__).resolve().parents[2]
VERSION: Final = "4.35.0"
REVISION: Final = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
STAGED: Final = ROOT / ".cache/arta-modules/toolchain"
INSTALLED: Final = Path(f"/opt/lean-{VERSION}")
REQUIRED: Final = f"Lean {VERSION} (commit {REVISION})"
# A surrounding Lake session exports the 4.36 toolchain's paths, which this compiler must not load.
FOREIGN: Final = frozenset({"LEAN", "LAKE", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "LEAN_SYSROOT",
                            "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH"})


class MissingCompiler(Exception):
    """The pinned compiler is absent or is another version; the message says where and what is needed."""


def pinned_compiler(chosen: Path, installed: Path = INSTALLED) -> Path:
    """The resolved root of the pinned compiler at `chosen`, else at `installed`.

    `chosen` is `ARTA_MODULAR_TOOLCHAIN` or the checkout's staged toolchain. Raises MissingCompiler
    when neither holds an executable `bin/lean`, or when the one found reports another commit.
    """
    found = next((root for root in (chosen, installed) if os.access(root / "bin/lean", os.X_OK)), None)
    if found is None:
        raise MissingCompiler(f"the modular worker needs {REQUIRED}, and there is no executable bin/lean at "
                              f"{chosen} or {installed}. Stage Lean {VERSION} at {STAGED} or set "
                              f"ARTA_MODULAR_TOOLCHAIN to its root.")
    root = found.resolve()
    lean = root / "bin/lean"
    # The installed gate exempts an isolated --githash query. Lake env reserves
    # a slot, then env removes that Lake session's settings before running this compiler.
    unset = [arg for key in sorted(FOREIGN) for arg in ("-u", key)]
    try:
        command: list[str | Path] = [gate_command(), "lake", "-d", ROOT / "engine/kernel", "env", "env",
                                     *unset, f"LEAN_SYSROOT={root}", lean, "--githash"]
        revision = subprocess.run(command, capture_output=True, text=True, check=True, timeout=60).stdout.strip()
    except (OSError, subprocess.SubprocessError) as error:
        raise MissingCompiler(f"the modular worker needs {REQUIRED}, and {lean} did not report its "
                              f"commit: {error}") from error
    if revision != REVISION:
        raise MissingCompiler(f"the modular worker needs {REQUIRED}, and {lean} is commit {revision or '(none)'}. "
                              f"Stage Lean {VERSION} at {STAGED} or set ARTA_MODULAR_TOOLCHAIN to its root.")
    return root


def configured_compiler() -> Path:
    """The pinned compiler this checkout is configured to use."""
    return pinned_compiler(Path(os.environ.get("ARTA_MODULAR_TOOLCHAIN", STAGED)))


if __name__ == "__main__":
    try:
        action = sys.argv[2:]
        if sys.argv[1:] and (sys.argv[1] != "--exec" or not action):
            sys.exit("usage: python3 -m engine.modules.toolchain [--exec COMMAND ...]")
        if action and not in_slot():
            sys.exit("run the modular command inside a Lean slot")
        compiler = configured_compiler()
        if action:
            os.execvp(action[0], action)
        print(compiler)
    except MissingCompiler as missing:
        sys.exit(f"pinned modular compiler unavailable: {missing}")
