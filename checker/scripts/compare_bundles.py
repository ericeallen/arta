"""Replay all published bundles into temporary storage and compare them with examples/."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import tempfile

from ArtaCore import processes
from ArtaCore.Examples.release_bundles import EXAMPLES, FILES, ROOT
from ArtaCore.Examples.replay_bundles import replay
from ArtaCore.Input.check_corpus import after_corpus_check
from scripts.public_scan import ScanPolicy, check, load_policy

TIMED = {example.name for example in EXAMPLES if example.kind == "run"}
ELAPSED = re.compile(rb'"elapsedMs": (\d+)')


def elapsed(data: bytes) -> int:
    value: object = json.loads(data)["elapsedMs"]
    if type(value) is not int or value < 0 or ELAPSED.findall(data) != [str(value).encode()]:
        raise ValueError("expected one nonnegative elapsedMs")
    return value


def compare_file(name: str, shipped: bytes, fresh: bytes, old: str, new: str) -> None:
    """Only the implementation revision and the five measured runtimes may change."""
    path = Path(name)
    if path.name == "checker-record.json":
        if json.loads(shipped)["recordCommit"] != old or json.loads(fresh)["recordCommit"] != new:
            raise ValueError(f"{name}: wrong implementation revision")
        if path.parent.name in TIMED:
            elapsed(shipped)
            runtime = elapsed(fresh)
            shipped = ELAPSED.sub(f'"elapsedMs": {runtime}'.encode(), shipped)
        shipped = shipped.replace(f'"recordCommit": "{old}"'.encode(), f'"recordCommit": "{new}"'.encode())
    elif path.name == "checker-record.txt":
        shipped = shipped.replace(f"Implementation commit: {old}\n".encode(), f"Implementation commit: {new}\n".encode())
    elif path.name == "README.md":
        shipped = shipped.replace(f"`{old}`".encode(), f"`{new}`".encode())
    if shipped != fresh:
        raise ValueError(f"{name}: replay differs from the published bundle")


def compare(installed: Path, output: Path, commit: str, policy: ScanPolicy) -> None:
    names = {"README.md"} | {f"{example.name}/{leaf}" for example in EXAMPLES for leaf in FILES}
    for tree in (installed, output):
        actual = {p.relative_to(tree).as_posix() for p in tree.rglob("*") if p.is_file() or p.is_symlink()}
        if actual != names or any((tree / name).is_symlink() for name in actual):
            raise ValueError(f"{tree}: unexpected inventory or link {sorted(actual ^ names)}")
    old = json.loads((installed / EXAMPLES[0].name / "checker-record.json").read_bytes())["recordCommit"]
    if not re.fullmatch("[0-9a-f]{40}", old):
        raise ValueError("expected the full published revision")
    check(output, names, policy, prefix="examples")
    for name in sorted(names):
        fresh = (output / name).read_bytes()
        compare_file(name, (installed / name).read_bytes(), fresh, old, commit)
        if Path(name).name == "README.md":
            for target in re.findall(r"\]\(([^)]+)\)", fresh.decode()):
                if "://" not in target and not target.startswith("#"):
                    link = (installed / name).parent / target.split("#", 1)[0]
                    if not link.exists():
                        raise ValueError(f"{name}: broken link to {target}")
    print(f"Verified {len(names)} files at {commit} against published records from {old}.", flush=True)


def check_bundles(sysroot: Path, policy: ScanPolicy) -> None:
    commit = processes.output(["git", "rev-parse", "HEAD"], cwd=ROOT).strip()
    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory)
        replay(sysroot, output, for_release=True)
        compare(ROOT.parent / "examples", output, commit, policy)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--policy", type=Path, metavar="FILE",
                        help="read the scan policy from a file outside the release tree")
    args = parser.parse_args()
    try:
        policy, digest = load_policy(ROOT.parent, args.policy)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    after_corpus_check(ROOT, lambda sysroot: check_bundles(sysroot, policy))
    print(f"Policy SHA-256 {digest}.", flush=True)
