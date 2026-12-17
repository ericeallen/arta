#!/usr/bin/env python3
"""Check a manuscript of an indexed theorem, or replay every published proof."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Literal, TypedDict

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore.Input.check_corpus import after_corpus_check, manifest_entries, tracked_text
from ArtaCore.Examples.release_bundles import EXAMPLES, Example


@dataclass(frozen=True)
class TheoremEntry:
    target: str
    module: str
    example: Example


class UnknownTheorem(ValueError):
    """No reviewed interface matches the requested name."""


def indexed_theorems(index: str, modules: str) -> list[TheoremEntry]:
    """The release fixes both the declaration and the key to its reviewed proof interface."""
    examples = {example.name: example for example in EXAMPLES}
    corpus = manifest_entries(modules)
    entries = []
    for line in index.splitlines():
        if not line or line.startswith("#"):
            continue
        target, module, key = line.split()
        if key not in examples or module not in corpus:
            raise ValueError(f"outside this release's checked corpus: invalid theorem entry for {target}")
        entries.append(TheoremEntry(target, module, examples[key]))
    return entries


def select_theorem(name: str, index: str, modules: str) -> TheoremEntry:
    for entry in indexed_theorems(index, modules):
        if name in (entry.target, entry.target.rsplit(".", 1)[-1]):
            return entry
    raise UnknownTheorem(f"outside this release's checked corpus: {name}. "
                         "This release checks new proofs of its indexed theorems, which `arta-lean theorems` lists.")


def release_index() -> tuple[str, str]:
    return (tracked_text(ROOT, "ArtaCore/Examples/release-theorems.tsv"),
            tracked_text(ROOT, "ArtaCore/Input/release-corpus.tsv"))


def theorem_entry(name: str) -> TheoremEntry:
    return select_theorem(name, *release_index())


def release_environment() -> dict[str, str]:
    # Only the release workspace supplies libraries, compiler plugins and Lake configuration.
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "GIT_"))}
    env["LEAN_ABORT_ON_PANIC"] = "1"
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
                   cwd=run, env=release_environment(), check=True, stdout=sys.stderr, timeout=3600)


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
    print("Checking every published proof and its heading and body controls.", flush=True)
    run_driver(sysroot, run, Path(__file__).with_name("Published.lean"))
    for example, record in records:
        require_verdict(record, published=True)
        print(f"Checked {example.name}", flush=True)


def check_examples(sysroot: Path) -> None:
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-release-") as work:
        check_published(sysroot, Path(work))


class ManuscriptResult(TypedDict):
    target: str
    stage: str
    error: str
    span: object
    unsupported: bool
    resourceLimit: Literal["heartbeats", "recursionDepth", "timeout"] | None


def timed_out(target: str, stage: str, error: Exception) -> ManuscriptResult:
    return ManuscriptResult(target=target, stage=stage, error=str(error), span=None,
                            unsupported=False, resourceLimit="timeout")


def check_manuscript(sysroot: Path, proof_file: Path, entry: TheoremEntry) -> ManuscriptResult:
    """Return the native driver outcome. An absent or inconsistent record is no verdict."""
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-manuscript-") as work:
        run = Path(work)
        prototype = run / ".cache/prototype"
        (prototype / "parser").mkdir(parents=True)
        record = prepare_proof(prototype, entry.example, proof_file.read_bytes())
        (run / "theorem.json").write_text(json.dumps({"key": entry.example.name, "target": entry.target,
                                                      "declaringModule": entry.module}))
        try:
            run_driver(sysroot, run, Path(__file__).with_name("Manuscript.lean"))
        except (subprocess.TimeoutExpired, TimeoutError) as exc:
            # The driver writes a checkpoint before entering each stage.
            stage = json.loads(record.read_bytes()).get("stage") if record.exists() else "startup"
            if not isinstance(stage, str):
                raise ValueError("invalid manuscript checkpoint") from exc
            return timed_out(entry.target, stage, exc)
        except subprocess.CalledProcessError as exc:
            if exc.returncode != 1 or not record.exists():
                raise
            result = json.loads(record.read_bytes())
            stage, message = result.get("failedStage"), result.get("error")
            if not isinstance(stage, str) or not isinstance(message, str) or not message:
                raise ValueError("missing failure record") from exc
            unsupported = result.get("unsupported")
            limit = result.get("resourceLimit")
            if type(unsupported) is not bool or "span" not in result or "resourceLimit" not in result:
                raise ValueError("incomplete manuscript diagnostic") from exc
            if limit not in (None, "heartbeats", "recursionDepth", "timeout"):
                raise ValueError("invalid manuscript resource limit") from exc
            return ManuscriptResult(target=entry.target, stage=stage, error=message,
                                    span=result["span"], unsupported=unsupported, resourceLimit=limit)
        require_verdict(record, published=False)
        return ManuscriptResult(target=entry.target, stage="complete", error="", span=None,
                                unsupported=False, resourceLimit=None)


def main(args: list[str]) -> None:
    if not args:
        after_corpus_check(ROOT, check_examples)
    elif len(args) == 2:
        proof, name = args
        entry = theorem_entry(name)
        print(f"Checking the manuscript against the reviewed interface for {entry.target}.", flush=True)
        result = after_corpus_check(ROOT, lambda sysroot: check_manuscript(sysroot, Path(proof), entry))
        if result["error"]:
            raise ValueError(result["error"])
        print(f"Accepted {entry.target}. The heading, kernel, independent artifact and surface checks passed.", flush=True)
    else:
        raise ValueError("usage: check_release.py [<proof-file> <theorem-name>]")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
