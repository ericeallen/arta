"""Check the license assignments that REUSE actually reports for the published proofs."""
from __future__ import annotations

from pathlib import Path
import shutil
import subprocess

from ArtaCore.Examples.release_bundles import EXAMPLES
from ArtaCore.Input.check_corpus import manifest_entries, module_path


def check_assignments(release: Path, report: str) -> None:
    entries = {block.splitlines()[0].removeprefix("FileName: ./"): block for block in report.split("\n\n")
               if block.startswith("FileName: ./")}
    apache = {"Apache-2.0"}
    axler = {"CC-BY-NC-4.0"}
    names = {"Apache-2.0": "Eric Allen", "CC-BY-NC-4.0": "Sheldon Axler", "MIT": "Ron Kok"}

    def require(path: str, licenses: set[str]) -> None:
        block = entries.get(path, "")
        actual = {line.removeprefix("LicenseInfoInFile: ") for line in block.splitlines()
                  if line.startswith("LicenseInfoInFile: ")}
        copyright_text = block.partition("FileCopyrightText: ")[2]
        if actual != licenses or any(names[license_id] not in copyright_text for license_id in licenses):
            raise ValueError(f"{path}: expected {sorted(licenses)} with their authors, found\n{block}")

    examples = sorted(p.name for p in (release / "examples").iterdir() if p.is_dir())
    auxiliaries = {"scalar_neg_smul", "ordered_degrees_independent"}
    if examples != sorted(example.name for example in EXAMPLES) or not auxiliaries.issubset(examples):
        raise ValueError("expected nine transcriptions and the two published auxiliary proofs")
    for example in examples:
        proof = apache if example in auxiliaries else apache | axler
        for leaf in ("README.md", "original.lean", "proof.arta.lean", "source-map.tsv"):
            require(f"examples/{example}/{leaf}", proof)
        require(f"examples/{example}/rendered.html", proof | {"MIT"})
        for leaf in ("checker-record.txt", "checker-record.json", "closers.txt"):
            require(f"examples/{example}/{leaf}", apache)
        for leaf in ("original.lean", "proof.arta.lean"):
            require(f"checker/manuscripts/{example}/{leaf}", proof)
    require("checker/manuscripts/worked-6.28.arta.lean", apache | axler)
    require("checker/starters/zero_smul.arta", apache | axler)
    require("checker/fixtures/ChangedHeading.arta", apache | axler)
    require("README.md", apache | axler)
    require("ARCHITECTURE.md", apache | axler)
    require("semantics/README.md", apache | axler)
    manifest = release / "checker/ArtaCore/Input/release-corpus.tsv"
    modules = set(manifest_entries(manifest.read_text()))
    if len(modules) != 25:
        raise ValueError("expected the 25 authenticated corpus modules")
    for module in modules | {"Corpus.Axler.Counterparts"}:
        require("checker/" + module_path(module).with_suffix(".lean").as_posix(), axler)
    print("Verified SPDX assignments for the examples, manuscripts, Axler starter and fixture, "
          "corpus, root documents and quoted semantics.", flush=True)


def check(release: Path) -> None:
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=release, timeout=30).decode().split("\0")
    paths = (Path(name).parts for name in tracked)
    license_dirs = {parts[:i + 1] for parts in paths for i, part in enumerate(parts) if part == "LICENSES"}
    if license_dirs != {("LICENSES",)}:
        raise ValueError(f"expected one root LICENSES directory, found {sorted(license_dirs)}")
    reuse = ["reuse"] if shutil.which("reuse") else [
        "uv", "run", "--no-project", "--with", "reuse[charset-normalizer]==6.3.0", "reuse"]
    subprocess.run([*reuse, "lint"], cwd=release, check=True, timeout=300)
    report = subprocess.check_output([*reuse, "spdx"], cwd=release, text=True, timeout=300)
    check_assignments(release, report)


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[2])
