"""Standing check: no shipped Arta source ends a statement sentence with a period.

v0.4.2 ends every sentence by layout. The sources are the checker's tracked files that the
repository migrator classifies as Arta (`migrate_repo_periods.classify_family`), and the Lean
files of the published example bundles in `examples/`. The finder is
the repository's period remover (`convert_periods.analyze_bytes`), which plans the removal of
every statement period it can read, so any planned removal fails this check.

The remover does not run Lean, so it cannot read a block whose extent depends on Lean syntax (a
heading after an `in` modifier or a macro command, or a file with an ambiguous string
interpolation). It flags each such block. They are pinned in `UNREAD_BLOCKS`, so a new one fails
here until someone reads it; a period inside one is caught only when Lean builds that module.

The engine's pages are outside this check, since the engine still requires their periods;
`test_period_tools` covers them.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import re
import sys
import unittest

CHECKER = Path(__file__).resolve().parents[1]
if str(CHECKER) not in sys.path:
    sys.path.insert(0, str(CHECKER))

from ArtaCore.processes import run
from scripts import convert_periods, migrate_repo_periods  # noqa: E402
from scripts.period_rewriter import ConflictError  # noqa: E402

REPO_ROOT = CHECKER.parent
# The flag the remover raises for a sentence it read and found already period-free.
READ_PERIOD_FREE = "statement sentence is missing its trailing period"

# (file, flag reason with line numbers elided, scope) -> how many such blocks the file has.
UNREAD_BLOCKS: dict[tuple[str, str, str], int] = {
    ("checker/ArtaReader/Almanac/FiniteSets.lean",
     "ambiguous string interpolation at line N; publish with Lean parse trees", "file"): 1,
    ("checker/ArtaReader/Almanac/FiniteSums.lean", "heading wrapped by preceding 'in' modifier", "block"): 2,
    ("checker/ArtaReader/Almanac/LinearSeparation.lean",
     "heading wrapped by preceding 'in' modifier", "block"): 3,
    ("checker/ArtaReader/Certify/ResourceControls.lean",
     "heading wrapped by preceding macro command", "block"): 2,
    ("checker/ArtaReader/Certify/SharedTermControls.lean",
     "heading wrapped by preceding macro command", "block"): 9,
    ("checker/Corpus/Axler/Ch4.lean", "heading wrapped by preceding 'in' modifier", "block"): 5,
    ("checker/Corpus/OpenAIMath/F132Support/Labeling.lean",
     "heading wrapped by preceding 'in' modifier", "block"): 1,
    ("checker/Corpus/OpenAIMath/F132Support/LabelingEstimate.lean",
     "heading wrapped by preceding 'in' modifier", "block"): 1,
}


def tracked_files(directory: str, repo_root: Path = REPO_ROOT) -> tuple[str, ...]:
    tracked = run(
        ["git", "ls-files", "-z", directory], cwd=repo_root, check=True, capture_output=True
    ).stdout.decode().split("\0")
    return tuple(filter(None, tracked))


def shipped_arta_sources(repo_root: Path = REPO_ROOT) -> tuple[str, ...]:
    """The checker's tracked files that the repository migrator classifies as Arta sources, and
    the published example bundles' Lean files (`proof.arta.lean` and its `original.lean`)."""
    sources: list[str] = []
    for path in tracked_files("checker", repo_root):
        try:
            migrate_repo_periods.classify_family(Path(path), repo_root=repo_root)
        except ConflictError:
            continue
        sources.append(path)
    sources.extend(path for path in tracked_files("examples", repo_root) if path.endswith(".lean"))
    return tuple(sources)


def statement_periods(raw: bytes, file: str) -> tuple[tuple[int, ...], Counter[tuple[str, str, str]]]:
    """Return the line of each statement period the remover finds in `raw`, and the blocks it cannot read."""
    plan = convert_periods.analyze_bytes(raw, file=file, mode="auto")
    unread: Counter[tuple[str, str, str]] = Counter(
        (file, re.sub(r"line \d+", "line N", flag.reason), flag.scope)
        for flag in plan.flags
        if flag.reason != READ_PERIOD_FREE
    )
    return tuple(edit.line for edit in plan.edits), unread


class NoStatementPeriods(unittest.TestCase):
    def test_no_shipped_source_ends_a_statement_with_a_period(self) -> None:
        sources = shipped_arta_sources()
        self.assertGreaterEqual(len(sources), 222)
        found: list[str] = []
        unread: Counter[tuple[str, str, str]] = Counter()
        for path in sources:
            lines, blocks = statement_periods((REPO_ROOT / path).read_bytes(), path)
            found.extend(f"{path}:{line}: delete the final period" for line in lines)
            unread += blocks
        self.assertEqual(found, [], "\n".join(found))
        self.assertEqual(dict(unread), UNREAD_BLOCKS)

    def test_a_restored_period_is_found_at_its_line(self) -> None:
        path = "checker/starters/First.lean"
        source = (REPO_ROOT / path).read_bytes()
        heading = b"  Then n = n\nProof\n"
        self.assertEqual(source.count(heading), 1)
        self.assertEqual(statement_periods(source, path)[0], ())
        dotted = source.replace(heading, b"  Then n = n.\nProof\n")
        line = source[: source.index(heading)].count(b"\n") + 1
        self.assertEqual(statement_periods(dotted, path)[0], (line,))


if __name__ == "__main__":
    unittest.main()
