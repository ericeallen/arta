"""Build every Lean file of `checker/` that no program runs, so that a chapter which no other imports is built too.

    python3 -m scripts.build_modules

`controls.tsv` lists the files that a program runs. A new file is built unless it gets a row there, and Lake refuses a
file that is in no library."""
from __future__ import annotations

from collections.abc import Collection
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import sys
from typing import Final

from ArtaCore.processes import HANG_SECONDS, output, run

ROOT: Final = Path(__file__).resolve().parents[1]
TABLE: Final = "controls.tsv"
# The checker reads these texts, and no library has them.
TEXTS: Final = ("fixtures/", "manuscripts/", "scripts/render_document_fixtures/", "starters/")
# A second package, whose modules Lake finds by their names.
PACKAGE: Final = "correspondence/"
# The first build of every chapter on a busy machine.
BUILD_SECONDS: Final = 6 * HANG_SECONDS


@dataclass(frozen=True)
class Control:
    """A Lean file that a program runs."""

    file: str
    program: str
    named: str  # how the program names it: by its file name, or by the table that has it


def read_controls(table: str) -> list[Control]:
    controls = []
    for line in table.splitlines():
        if line and not line.startswith("#"):
            fields = line.split("\t")
            if len(fields) != 3 or not all(fields):
                raise ValueError(f"{TABLE}: expected a file, its program and a mode of the fuzzer: {line!r}")
            file, program, fuzz = fields
            controls.append(Control(file, program, PurePosixPath(file).name if fuzz == "-" else TABLE))
    if not controls:
        raise ValueError(f"{TABLE}: no rows")
    if len({control.file for control in controls}) != len(controls):
        raise ValueError(f"{TABLE}: a file has two rows")
    return controls


def plan(root: Path, tracked: Collection[str]) -> list[str]:
    """The modules to build in ``root``: all but the files that a program of ``root`` runs."""
    files = {file for file in tracked if file.endswith(".lean") and not file.startswith(TEXTS)
             and PurePosixPath(file).name != "lakefile.lean"}
    controls = read_controls((root / TABLE).read_text(encoding="utf-8"))
    for control in controls:
        if control.file not in files:
            raise ValueError(f"{TABLE}: {control.file} is no tracked Lean file")
        if (control.program not in tracked
                or control.named not in (root / control.program).read_text(encoding="utf-8")):
            raise ValueError(f"{TABLE}: {control.program} does not run {control.file}")
    built = files - {control.file for control in controls}
    return sorted(file.removeprefix(PACKAGE).removesuffix(".lean").replace("/", ".") for file in built)


def main() -> int:
    try:
        modules = plan(ROOT, output(["git", "ls-files", "-z"], cwd=ROOT).split("\0")[:-1])
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    print(f"Building arta-lean and {len(modules)} modules", flush=True)
    return run(["lake", "build", "--wfail", "arta-lean", *(f"+{module}" for module in modules)], cwd=ROOT,
               timeout=BUILD_SECONDS).returncode


if __name__ == "__main__":
    sys.exit(main())
