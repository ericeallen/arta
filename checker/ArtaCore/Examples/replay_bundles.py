#!/usr/bin/env python3
"""Replay the public proofs and write their records, renderings and source maps."""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore.Examples.check_release import check_published, run_cli, run_driver, run_managed
from ArtaCore.Examples.release_bundles import EXAMPLES, Example, write
from ArtaCore.Input.check_corpus import after_corpus_check, tracked_text


def first_line(example: Example, original: str, chapters: dict[str, Path]) -> int:
    if example.name == "bessel_6_26":
        # Bessel's source map refers to the independent, numbered listing.
        return 1
    chapter = chapters[example.name].read_text()
    before, match, after = chapter.partition(original)
    if not match or original in after:
        raise ValueError(f"the original listing of {example.name} must occur once in its chapter")
    return 1 + before.count("\n")


def prepare_bundle(prototype: Path, example: Example, chapters: dict[str, Path]) -> None:
    name = example.name
    manuscript = ROOT / "manuscripts" / name
    folder = prototype / "examples" / name
    original = (manuscript / "original.lean").read_text()
    first = first_line(example, original, chapters)
    lines = original.splitlines()
    source = folder / "proof.arta.lean"
    source.write_bytes((manuscript / "proof.arta.lean").read_bytes())
    (folder / "before.arta.lean").write_text(original)
    if example.kind == "run":
        (folder / "checker-record.json").write_bytes((prototype / "6ab" / name / "checker-record.json").read_bytes())
    record = (folder / "checker-record.txt").read_text()
    locations = re.findall(r"^SOURCE_NODE (#\[[\s\S]*?\]) LINE (\d+)$", record, re.M)
    if not locations:
        raise ValueError(f"{name}: checked derivation has no source locations")
    with (folder / "source-map.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n",
                            quoting=csv.QUOTE_NONE if example.kind == "parser" else csv.QUOTE_MINIMAL,
                            quotechar=None if example.kind == "parser" else '"')
        writer.writerow(("core_path", "before_line", "source_sentence"))
        for path, origin in locations:
            number = int(origin) - first + 1
            if not 1 <= number <= len(lines):
                raise ValueError(f"{name}: source location outside the original listing")
            writer.writerow((" ".join(path.split()), number, lines[number - 1].strip()))
    title = name if example.kind == "parser" else "Axler " + lines[0].split()[1]
    run_managed(
        f"replay_bundles:{name}",
        "arta_render.py",
        [sys.executable, ROOT / "scripts/arta_render.py", source, "--text", "--show-justifications",
         "--title", f"Arta: {title}", "-o", folder / "rendered.html"],
        cwd=ROOT,
    )


def replay(sysroot: Path, output: Path, *, for_release: bool = False) -> None:
    index = tracked_text(ROOT, "ArtaCore/Examples/release-theorems.tsv")
    chapters = {key: ROOT / Path(*module.split(".")).with_suffix(".lean")
                for _, module, key in (s.split() for s in index.splitlines() if s and not s.startswith("#"))}
    cache = ROOT / ".cache"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache, prefix="bundle-replay-") as work:
        run = Path(work)
        check_published(sysroot, run)
        run_driver(sysroot, run, ROOT / "ArtaCore/Input/All.lean")
        prototype = run / ".cache/prototype"
        for example in EXAMPLES:
            prepare_bundle(prototype, example, chapters)
        commit = run_managed(
            "replay_bundles",
            "git rev-parse",
            ["git", "rev-parse", "HEAD"],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            timeout=30.0,
        ).decode().strip()
        descriptions = json.loads(Path(__file__).with_name("manuscript-notes.json").read_bytes())
        write(output, commit, descriptions, prototype, for_release=for_release)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--for-release", action="store_true",
                        help="make documentation links relative to the release's examples directory")
    args = parser.parse_args()
    sys.exit(run_cli(lambda: after_corpus_check(
        ROOT, lambda sysroot: replay(sysroot, args.output.resolve(), for_release=args.for_release))))
