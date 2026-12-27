#!/usr/bin/env python3
"""Replay the public proofs and write their records, renderings and source maps."""
from __future__ import annotations

import argparse
import csv
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore import processes
from ArtaCore.Examples.check_release import (
    REPLAY_PROGRAMS, check_published, require_programs, run_driver, staged_proof)
from ArtaCore.Examples.release_bundles import EXAMPLES, Example, require_empty, write
from ArtaCore.Input.check_corpus import after_corpus_check, tracked_text


def require_listings(chapters: dict[str, Path]) -> None:
    for example in EXAMPLES:
        if example.name == "bessel_6_26":
            continue  # Bessel's listing is an independent, numbered one, which no chapter holds.
        original = (ROOT / "manuscripts" / example.name / "original.lean").read_text()
        if chapters[example.name].read_text().count(original) != 1:
            raise ValueError(f"the original listing of {example.name} must occur once in its chapter")


def prepare_bundle(prototype: Path, example: Example) -> None:
    name = example.name
    manuscript = ROOT / "manuscripts" / name
    folder = prototype / "examples" / name
    original = (manuscript / "original.lean").read_text()
    lines = original.splitlines()
    (folder / "proof.arta.lean").write_bytes(staged_proof(prototype, example).read_bytes())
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
        for path, line in locations:
            number = int(line)
            if not 1 <= number <= len(lines):
                raise ValueError(f"{name}: source location outside the original listing")
            writer.writerow((" ".join(path.split()), number, lines[number - 1].strip()))
    title = name if example.kind == "parser" else "Axler " + lines[0].split()[1]
    # The page is made from the checker's document of the replayed manuscript, and says nothing of its check:
    # the bundle's record is the claim.
    document = folder / "render-document.json"
    if not document.is_file():
        raise ValueError(f"{name}: the check of the manuscript wrote no render-document.json to make its page from")
    processes.run(
        [sys.executable, ROOT / "scripts/arta_render.py", "--document", document, "--show-justifications",
         "--title", f"Arta: {title}", "-o", folder / "rendered.html"],
        cwd=ROOT,
        check=True,
        timeout=600,
    )


def require_renderer() -> None:
    bridge = importlib.import_module("scripts.render.mathml")  # mypy takes the folder of this name for the module
    try:
        bridge.verify_vendored_temml()
        bridge.check_node()
    except bridge.BridgeMissing as error:
        raise ValueError(f"The pages of the bundles: {error}") from error


def replay(sysroot: Path, output: Path, *, for_release: bool = False) -> None:
    index = tracked_text(ROOT, "ArtaCore/Examples/release-theorems.tsv")
    chapters = {key: ROOT / Path(*module.split(".")).with_suffix(".lean")
                for _, module, key in (s.split() for s in index.splitlines() if s and not s.startswith("#"))}
    require_listings(chapters)  # The proofs come next, and take most of an hour.
    cache = ROOT / ".cache"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache, prefix="bundle-replay-") as work:
        run = Path(work)
        check_published(sysroot, run)
        run_driver(sysroot, run, ROOT / "ArtaCore/Input/All.lean")
        prototype = run / ".cache/prototype"
        for example in EXAMPLES:
            prepare_bundle(prototype, example)
        commit = processes.run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True, stdout=subprocess.PIPE,
                               text=True).stdout.strip()
        descriptions = json.loads(Path(__file__).with_name("manuscript-notes.json").read_bytes())
        write(output, commit, descriptions, prototype, for_release=for_release)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--for-release", action="store_true",
                        help="make documentation links relative to the release's examples directory")
    args = parser.parse_args()

    def main() -> None:
        # The proofs take twenty minutes, so what the last steps need is looked for before the first.
        require_empty(args.output)
        require_programs(*REPLAY_PROGRAMS)
        require_renderer()
        after_corpus_check(ROOT, lambda sysroot: replay(sysroot, args.output.resolve(), for_release=args.for_release))

    sys.exit(processes.run_cli(main))
