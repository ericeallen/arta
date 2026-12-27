#!/usr/bin/env python3
"""Check a manuscript of an indexed theorem, or replay every published proof."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Final, Literal, TypedDict, get_args

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore import processes
from ArtaCore.Input.check_corpus import after_corpus_check, git_environment, manifest_entries, tracked_text
from ArtaCore.Examples.release_bundles import EXAMPLES, Example

# ArtaCore/Input/ParserRun.lean runs it after the check of a published proof, and some Linux images lack it.
# Git and Lake run at once, so nobody waits to learn that one of them is absent.
REPLAY_PROGRAMS: Final = ("shasum",)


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
    env = {k: v for k, v in git_environment().items() if not k.startswith(("LEAN_", "LAKE_"))}
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env["LEAN_NUM_THREADS"] = "2"
    env["ELAN_TOOLCHAIN"] = tracked_text(ROOT, "lean-toolchain").strip()
    pins = json.loads(tracked_text(ROOT, "lake-manifest.json"))
    packages = ROOT / pins["packagesDir"]
    roots = [ROOT, ROOT / "correspondence", *(packages / p["name"] for p in pins["packages"] if p["type"] == "git")]
    paths = [(root / ".lake/build/lib/lean").resolve() for root in roots]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
    return env


def staged_proof(prototype: Path, example: Example) -> Path:
    """The copy of a proof that Lean reads. What was checked is this copy, not the manuscript's own file."""
    return prototype / ("examples" if example.kind == "parser" else "6ab") / example.name / "proof.arta.lean"


def prepare_proof(prototype: Path, example: Example, proof: bytes) -> Path:
    """Stage `proof` for its check, and return where the check writes its record."""
    staged = staged_proof(prototype, example)
    staged.parent.mkdir(parents=True)
    staged.write_bytes(proof)
    if example.kind == "parser":
        return prototype / "parser" / f"{example.name}.json"
    return staged.with_name("checker-record.json")


DRIVER_TIMEOUT = processes.HANG_SECONDS
# Less than what the callers of this script leave it.
DRIVER_GRACE = 2.0


def run_driver(sysroot: Path, run: Path, driver: Path, *operands: Path) -> None:
    """Elaborate a driver in the run's directory, or call its `main` on the operands."""
    cmd: list[Path | str] = [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                             "-DmaxHeartbeats=1000000", *(["--run"] if operands else []), driver, *operands]
    processes.run(cmd, cwd=run, env=release_environment(), stdout=sys.stderr, check=True,
                  timeout=DRIVER_TIMEOUT, grace=DRIVER_GRACE)


def _read_record(record: Path, proof: str, *, invalid: str) -> dict[str, object]:
    result: object = json.loads(record.read_bytes())
    if not isinstance(result, dict):
        raise ValueError(invalid)
    actual = result.get("proof")
    if type(actual) is not str or actual != proof:
        raise ValueError(f"proof mismatch in {record.name}: expected {proof!r}, got {actual!r}")
    return result


def render_document(prototype: Path, example: Example) -> Path:
    """Where the published run writes a manuscript's document, for the page made from it."""
    return prototype / "examples" / example.name / "render-document.json"


def require_verdict(record: Path, proof: str, *, published: bool) -> None:
    result = _read_record(record, proof, invalid=f"invalid proof check in {record.name}")
    checks = ["parsed", "headingChecked", "kernelChecked", "coreChecked", "surfaceChecked"]
    if published:
        checks.extend(["headingMutationRejected", "mutationRejected"])
    if result.get("stage") != "complete" or not all(result.get(k) is True for k in checks):
        raise ValueError(f"incomplete proof check in {record.name}")


def check_published(sysroot: Path, run: Path) -> None:
    """Write each checked record in the layout consumed by the bundle packager."""
    prototype = run / ".cache/prototype"
    (prototype / "parser").mkdir(parents=True)
    driver = Path(__file__).with_name("Published.lean")
    selection = run / "published.json"
    print("Checking every published proof and its heading and body controls.", flush=True)
    for example in EXAMPLES:
        proof = ROOT / "manuscripts" / example.name / "proof.arta.lean"
        record = prepare_proof(prototype, example, proof.read_bytes())
        if record.exists():
            raise ValueError(f"unexpected existing verdict in {record.name}")
        selection.write_text(json.dumps({"key": example.name}))
        try:
            run_driver(sysroot, run, driver)
        finally:
            selection.unlink(missing_ok=True)
        require_verdict(record, example.name, published=True)
        print(f"Checked {example.name}", flush=True)
    documents = [path for example in EXAMPLES
                 for path in (staged_proof(prototype, example), render_document(prototype, example))]
    run_driver(sysroot, run, Path(__file__).with_name("DocumentControls.lean"), *documents)


def check_examples(sysroot: Path) -> None:
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-release-") as work:
        check_published(sysroot, Path(work))


def require_programs(*names: str) -> None:
    """Refuse a replay that would miss a program only when most of it is done."""
    if absent := [name for name in names if shutil.which(name) is None]:
        raise ValueError(f"The replay needs {', '.join(absent)}, which is not on PATH.")


def replay() -> None:
    """Check every published proof."""
    require_programs(*REPLAY_PROGRAMS)
    after_corpus_check(ROOT, check_examples)


# Why a check has no answer, as `Arta.Unanswered` writes it.
Unanswered = Literal["heartbeats", "recursionDepth", "timeout", "memory", "certificateSearch", "fault"]


class ManuscriptResult(TypedDict):
    target: str
    stage: str
    error: str
    span: object
    unsupported: bool
    unanswered: Unanswered | None


def timed_out(target: str, stage: str, error: Exception) -> ManuscriptResult:
    return ManuscriptResult(target=target, stage=stage, error=str(error), span=None,
                            unsupported=False, unanswered="timeout")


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
            if record.exists():
                try:
                    checkpoint = _read_record(record, entry.example.name, invalid="invalid manuscript checkpoint")
                except ValueError as err:
                    raise err from exc
                stage = checkpoint.get("stage")
            else:
                stage = "startup"
            if not isinstance(stage, str):
                raise ValueError("invalid manuscript checkpoint") from exc
            return timed_out(entry.target, stage, exc)
        except subprocess.CalledProcessError as exc:
            if exc.returncode != 1 or not record.exists():
                raise
            try:
                result = _read_record(record, entry.example.name, invalid="missing failure record")
            except ValueError as err:
                raise err from exc
            stage, message = result.get("failedStage"), result.get("error")
            if not isinstance(stage, str) or not isinstance(message, str) or not message:
                raise ValueError("missing failure record") from exc
            unsupported = result.get("unsupported")
            if type(unsupported) is not bool or "span" not in result or "unanswered" not in result:
                raise ValueError("incomplete manuscript diagnostic") from exc
            whys: tuple[Unanswered, ...] = get_args(Unanswered)
            unanswered = next((why for why in whys if why == result["unanswered"]), None)
            if unanswered is None and result["unanswered"] is not None:
                raise ValueError("invalid reason for a manuscript without a verdict") from exc
            return ManuscriptResult(target=entry.target, stage=stage, error=message,
                                    span=result["span"], unsupported=unsupported, unanswered=unanswered)
        require_verdict(record, entry.example.name, published=False)
        return ManuscriptResult(target=entry.target, stage="complete", error="", span=None,
                                unsupported=False, unanswered=None)


def main(args: list[str]) -> None:
    if not args:
        replay()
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
    sys.exit(processes.run_cli(lambda: main(sys.argv[1:])))
