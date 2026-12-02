#!/usr/bin/env python3
"""Check a manuscript of a published theorem, or replay all eleven published examples."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore.Input.check_corpus import after_corpus_check, manifest_entries, tracked_text
from ArtaCore.Examples.release_bundles import EXAMPLES, Example


@dataclass(frozen=True)
class TheoremEntry:
    target: str
    module: str
    example: Example


def select_theorem(name: str, index: str, modules: str) -> TheoremEntry:
    """The release fixes both the declaration and the key to its reviewed proof interface."""
    examples = {example.name: example for example in EXAMPLES}
    corpus = manifest_entries(modules)
    for line in index.splitlines():
        if not line or line.startswith("#"):
            continue
        target, module, key = line.split()
        if name in (target, target.rsplit(".", 1)[-1]):
            if key not in examples or module not in corpus:
                raise ValueError(f"outside this release's checked corpus: invalid theorem entry for {target}")
            return TheoremEntry(target, module, examples[key])
    raise ValueError(f"outside this release's checked corpus: {name}. "
                     "This release checks new proofs of its eleven published theorems.")


def release_environment() -> dict[str, str]:
    # Only the release workspace supplies libraries, compiler plugins and Lake configuration.
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "GIT_"))}
    env["LEAN_NUM_THREADS"] = "2"
    env["ELAN_TOOLCHAIN"] = tracked_text(ROOT, "lean-toolchain").strip()
    pins = json.loads(tracked_text(ROOT, "lake-manifest.json"))
    packages = ROOT / pins["packagesDir"]
    roots = [ROOT, ROOT / "correspondence", *(packages / p["name"] for p in pins["packages"] if p["type"] == "git")]
    paths = [(root / ".lake/build/lib/lean").resolve() for root in roots]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
    return env


def prepare_proof(prototype: Path, example: Example, proof: bytes) -> Path:
    if example.kind == "parser":
        folder = prototype / "examples" / example.name
        record = prototype / "parser" / f"{example.name}.json"
    else:
        folder = prototype / "6ab" / example.name
        record = folder / "checker-record.json"
    folder.mkdir(parents=True)
    (folder / "proof.arta.lean").write_bytes(proof)
    return record


def run_driver(sysroot: Path, run: Path, driver: Path) -> None:
    subprocess.run([sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    "-DmaxHeartbeats=1000000", driver],
                   cwd=run, env=release_environment(), check=True)


def require_verdict(record: Path, published: bool) -> None:
    result = json.loads(record.read_bytes())
    checks = ["parsed", "headingChecked", "kernelChecked", "coreChecked", "surfaceChecked"]
    if published:
        checks.extend(["headingMutationRejected", "mutationRejected"])
    if result.get("stage") != "complete" or not all(result.get(k) is True for k in checks):
        raise ValueError(f"incomplete proof check in {record.name}")


def check_published(sysroot: Path, run: Path) -> None:
    """Write each checked record in the layout consumed by the bundle packager."""
    prototype = run / ".cache/prototype"
    (prototype / "parser").mkdir(parents=True)
    records = []
    for example in EXAMPLES:
        proof = ROOT / "manuscripts" / example.name / "proof.arta.lean"
        records.append((example, prepare_proof(prototype, example, proof.read_bytes())))
    print("Checking the eleven published proofs and their heading and body controls.", flush=True)
    run_driver(sysroot, run, Path(__file__).with_name("Published.lean"))
    for example, record in records:
        require_verdict(record, published=True)
        print(f"Checked {example.name}", flush=True)


def check_examples(sysroot: Path) -> None:
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-release-") as work:
        check_published(sysroot, Path(work))


def check_manuscript(sysroot: Path, proof_file: Path, entry: TheoremEntry) -> None:
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-manuscript-") as work:
        run = Path(work)
        prototype = run / ".cache/prototype"
        (prototype / "parser").mkdir(parents=True)
        record = prepare_proof(prototype, entry.example, proof_file.read_bytes())
        (run / "theorem.json").write_text(json.dumps({"key": entry.example.name, "target": entry.target,
                                                      "declaringModule": entry.module}))
        print(f"Checking the manuscript against the reviewed interface for {entry.target}.", flush=True)
        run_driver(sysroot, run, Path(__file__).with_name("Manuscript.lean"))
        require_verdict(record, published=False)
        print(f"Accepted {entry.target}. The heading, kernel, independent artifact and surface checks passed.", flush=True)


def main(args: list[str]) -> None:
    if not args:
        after_corpus_check(ROOT, check_examples)
    elif len(args) == 2:
        proof, name = args
        entry = select_theorem(name, tracked_text(ROOT, "ArtaCore/Examples/release-theorems.tsv"),
                               tracked_text(ROOT, "ArtaCore/Input/release-corpus.tsv"))
        after_corpus_check(ROOT, lambda sysroot: check_manuscript(sysroot, Path(proof), entry))
    else:
        raise ValueError("usage: check_release.py [<proof-file> <theorem-name>]")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
