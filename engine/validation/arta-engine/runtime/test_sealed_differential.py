"""What the sealed differential's comparison certifies: every case of every group of seals.py, paired
by its index, with the object store used, as the builds themselves recorded it."""

from __future__ import annotations

import contextlib
from dataclasses import dataclass
import io
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sys
import types
import unittest

import sealed_differential
sys.path.append(str(Path(__file__).resolve().parents[1]))  # validation/arta-engine, which holds refusal.py
from refusal import expect_refusals, refused  # noqa: E402

GROUPS = tuple(group.__name__ for group in getattr(sealed_differential.load_seals(), "GROUPS"))
# The marker `record` leaves beside a group's rows once the group has run to its end.
COMPLETE = ".complete"


@dataclass(frozen=True)
class Run:
    """One build as `record` keeps it: its output, and the modules the build itself recorded taking
    from the object store."""

    output: str
    stored: tuple[str, ...] = ()


COLD = Run("Checking ArtaEngine/Core/Credit\nChecking ArtaEngine/Closer/Prepare\nbuild failed\n")
WARM = Run("Checking ArtaEngine/Core/Credit (stored objects)\nChecking ArtaEngine/Closer/Prepare\nbuild failed\n",
           ("ArtaEngine.Core.Credit",))
# A build with the store off, which took nothing from it, and a compiler warning that quotes the
# progress line of a module taken from the store.
QUOTED = Run("Checking A\nwarning: expected progress text: Checking A (stored objects)\n"
             "0 of 1 modules reused from the object store\n")


def write(directory: Path, group: str, runs: list[Run], *, indices: list[int] | None = None,
          complete: bool = True) -> None:
    """One group's recording, as `record` leaves it: a row per build and, once the group has run to
    its end, its completion marker."""
    directory.mkdir(exist_ok=True)
    rows = [{"group": group, "index": index, "seconds": 1.0, "returncode": 1, "checkout": "/w",
             "output": run.output, "stored": list(run.stored)}
            for index, run in zip(indices or range(len(runs)), runs, strict=True)]
    (directory / f"{group}.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows))
    if complete:
        (directory / f"{group}{COMPLETE}").write_text(f"{len(rows)}\n")


def compared(a: Path, b: Path) -> str | None:
    """The comparison's refusal, or None where it certifies the pair."""
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            sealed_differential.main(["compare", str(a), str(b)])
        except SystemExit as refusal:
            return str(refusal.code)
    return None


class CompareTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.a, self.b = Path(temp.name) / "cold", Path(temp.name) / "warm"
        for group in GROUPS:
            write(self.a, group, [COLD, COLD])
            write(self.b, group, [WARM, WARM])

    def test_a_full_pair_with_reuse_is_certified(self) -> None:
        self.assertEqual(len(GROUPS), 4)
        self.assertEqual(sealed_differential.COMPLETE, COMPLETE)
        self.assertIsNone(compared(self.a, self.b))

    def test_one_build_a_side_of_different_cases_is_refused(self) -> None:
        """Every group recorded, and term_controls with one build a side, of different cases (0 and 7): the
        case-index check refuses side b's case 7, not any earlier check."""
        write(self.a, "term_controls", [COLD], indices=[0])
        write(self.b, "term_controls", [COLD], indices=[7])
        refusal = compared(self.a, self.b)
        expect_refusals("one build a side of different cases", [] if refusal is None else [refused(refusal)],
                        [refused(f"term_controls in {self.b} recorded the cases [('term_controls', 7)], not 0 to 0")])

    def test_a_missing_group_is_refused(self) -> None:
        for directory in (self.a, self.b):
            for suffix in (".jsonl", COMPLETE):
                (directory / f"{GROUPS[0]}{suffix}").unlink()
        self.assertRegex(compared(self.a, self.b) or "", GROUPS[0])

    def test_builds_of_different_cases_are_refused(self) -> None:
        write(self.b, GROUPS[1], [WARM, WARM], indices=[0, 7])
        self.assertRegex(compared(self.a, self.b) or "", f"{GROUPS[1]}.*7")

    def test_a_group_with_no_store_hit_on_either_side_is_refused(self) -> None:
        write(self.b, GROUPS[2], [COLD, COLD])
        self.assertRegex(compared(self.a, self.b) or "", f"{GROUPS[2]}.*object store")

    def test_a_group_that_did_not_run_to_its_end_is_refused(self) -> None:
        """Both sides stopped after the same first case: without the marker, nothing says a case is
        missing."""
        write(self.a, GROUPS[3], [COLD], complete=False)
        write(self.b, GROUPS[3], [WARM], complete=False)
        self.assertRegex(compared(self.a, self.b) or "", GROUPS[3])

    def test_a_quoted_progress_line_is_no_store_hit(self) -> None:
        """Both sides of one group ran with the store off and took nothing from it, but a compiler
        warning quoted a stored module's progress line. The other groups have hits."""
        for directory in (self.a, self.b):
            write(directory, "closer_controls", [QUOTED])
        self.assertRegex(compared(self.a, self.b) or "", "closer_controls.*object store")

    def test_a_store_hit_is_what_the_build_recorded(self) -> None:
        """A module the build recorded taking from the store counts, though no output line says so:
        the output does not decide a hit."""
        unmarked = Run(COLD.output, WARM.stored)
        for group in GROUPS:
            write(self.b, group, [unmarked, unmarked])
        self.assertIsNone(compared(self.a, self.b))

    def test_rows_without_the_builds_record_of_its_reuse_are_refused(self) -> None:
        """Rows that omit the build's own reuse record say what it reused only in their output."""
        rows = self.b / f"{GROUPS[1]}.jsonl"
        rows.write_text("".join(json.dumps({k: v for k, v in json.loads(line).items() if k != "stored"}) + "\n"
                                for line in rows.read_text().splitlines()))
        self.assertRegex(compared(self.a, self.b) or "", f"{GROUPS[1]}.*object store")


class NormalizeTests(unittest.TestCase):
    def test_the_names_of_build_directories_are_erased(self) -> None:
        """A failing module's messages name the build's private directory, which differs between two
        runs of one build: a build directory now, a TemporaryDirectory in the controls' checkouts."""
        printed = "{}/.cache/arta-runtime/{}/source/A.lean:1:0: error: unknown identifier"
        for first, second in (("build-0123456789abcdef", "build-fedcba9876543210"), ("tmpabc_1234", "tmpzyx_9876")):
            with self.subTest(name=first):
                self.assertEqual(sealed_differential.normalize(printed.format("/work", first), "/work"),
                                 sealed_differential.normalize(printed.format("/work", second), "/work"))


class RecordingTests(unittest.TestCase):
    def test_a_row_keeps_what_its_build_recorded_taking_from_the_store(self) -> None:
        """`record` gives each build a new file of its own to list what it takes from the object store
        (build.REUSE_RECORD) and keeps that list in the build's row, whatever the output says."""
        from engine.runtime.build import REUSE_RECORD

        files: list[str] = []

        def build(work: Path) -> subprocess.CompletedProcess[str]:
            """A stand-in for seals.build: its first build takes Credit from the store; its second
            takes nothing, though a compiler warning quotes a stored module's progress line."""
            files.append(os.environ[REUSE_RECORD])
            if len(files) == 1:
                Path(files[0]).write_text("ArtaEngine.Core.Credit\n")
            return subprocess.CompletedProcess([], 1, (WARM if len(files) == 1 else QUOTED).output)

        seals = types.SimpleNamespace(build=build)
        with TemporaryDirectory() as temp:
            recorded = sealed_differential.recording(seals, Path(temp), "closer_controls")
            for _ in range(2):
                seals.build(Path("/w"))
            rows = [json.loads(line) for line in (Path(temp) / "closer_controls.jsonl").read_text().splitlines()]
        self.assertEqual([row["stored"] for row in rows], [["ArtaEngine.Core.Credit"], []])
        self.assertEqual((recorded(), len(set(files))), (2, 2))
        self.assertFalse(any(map(os.path.exists, files)))
        self.assertNotIn(REUSE_RECORD, os.environ)


if __name__ == "__main__":
    unittest.main()
