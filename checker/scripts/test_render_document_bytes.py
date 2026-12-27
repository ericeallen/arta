"""One property over every Lean file we ship: its render document gives back the file, byte for byte.

The checker writes each document from the file; `render.document` reads it as a page does, and refuses
one whose parts leave a gap, overlap or do not match the digest it states. What is left to ask is that
the bytes it states are the file's own.

Needs a built checker, and builds the Almanac's chunks that no shipped book imports. It takes about 45 minutes.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from typing import Final
import unittest

SCRIPTS: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))

from compare_render_document import CHECKER_DIR, TOOL, discover_shipped_books  # noqa: E402
from ArtaCore import processes
from render.document import parse_document  # noqa: E402

ALMANAC: Final = tuple(sorted((CHECKER_DIR / "ArtaReader" / "Almanac").rglob("*.lean")))
# These chunks hold ordinary Lean proofs, which the checker does not accept as an author's text. It writes their
# documents when it is asked not to check them.
ORDINARY_LEAN: Final = frozenset(CHECKER_DIR / "ArtaReader" / "Almanac" / f"{name}.lean" for name in (
    "DirichletZeros", "GRHSource", "PrimeCounting", "PrimeEstimates", "PrimeTransforms", "PrimeWeights"))
# Each run loads Mathlib and holds about 3 GB.
JOBS: Final = 3


def shipped_files() -> list[Path]:
    """The books of `starters` and `Corpus` and the chunks of `ArtaReader/Almanac`; not the files that
    only import others, which have no document."""
    books, unbuilt, _imports_only = discover_shipped_books()
    return [*books, *unbuilt, *ALMANAC]


def module_of(path: Path) -> str:
    return ".".join(path.relative_to(CHECKER_DIR).with_suffix("").parts)


def written_document(path: Path) -> str:
    """The document the checker writes for the file at `path`."""
    flags = ["--unchecked"] if path in ORDINARY_LEAN else []
    run = processes.run([str(TOOL), "dev", "render-document", *flags, str(path)], cwd=CHECKER_DIR, text=True,
                        capture_output=True, check=False)
    if run.returncode:
        raise AssertionError(f"render-document exited {run.returncode}: {(run.stderr + run.stdout)[-400:]}")
    return json.dumps(json.loads(run.stdout)["document"])


def fault(path: Path) -> str | None:
    """What is wrong with the document of the file at `path`, if anything is."""
    before = path.read_bytes()
    try:
        given_back = parse_document(written_document(path)).raw
    except (AssertionError, ValueError, subprocess.TimeoutExpired) as error:
        return f"{path.relative_to(CHECKER_DIR)}: {error}"
    return None if given_back == before else f"{path.relative_to(CHECKER_DIR)}: other bytes than the file's"


class EveryShippedFile(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        # The default build leaves out the chunks that only outside books import.
        processes.run(["lake", "build", *map(module_of, ALMANAC)], cwd=CHECKER_DIR, check=True,
                      stdout=subprocess.DEVNULL)

    def test_document_gives_back_the_bytes_of_its_file(self) -> None:
        files = shipped_files()
        self.assertGreater(len(files), 160)
        faults: list[str] = []
        with processes.command_pool(JOBS) as pool:
            for done, found in enumerate(pool.map(fault, files), start=1):
                if found is not None:
                    faults.append(found)
                if done % 20 == 0 or found is not None:
                    print(f"{done} of {len(files)} files{'' if found is None else ': ' + found}", file=sys.stderr, flush=True)
        self.assertEqual(faults, [])


if __name__ == "__main__":
    unittest.main()
