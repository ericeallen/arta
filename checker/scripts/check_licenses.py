"""Check the license assignments that REUSE actually reports for the published proofs."""
from __future__ import annotations

import argparse
from collections.abc import Iterable
from pathlib import Path
import shutil
import subprocess

from ArtaCore.Examples.release_bundles import EXAMPLES
from ArtaCore.Input.check_corpus import manifest_entries, module_path
from ArtaCore.processes import output, run
from scripts.public_scan import validate_relative_path


def check_assignments(release: Path, report: str, *, extra_apache: Iterable[str] = ()) -> None:
    validated_extra = tuple(validate_relative_path(raw, "--require-apache") for raw in extra_apache)
    entries = {block.splitlines()[0].removeprefix("FileName: ./"): block for block in report.split("\n\n")
               if block.startswith("FileName: ./")}
    apache = {"Apache-2.0"}
    axler = {"CC-BY-NC-4.0"}
    names = {"Apache-2.0": "Eric Allen", "CC-BY-NC-4.0": "Sheldon Axler", "MIT": "Ron Kok"}

    def require(path: str, licenses: set[str], authors: tuple[str, ...] | None = None) -> None:
        block = entries.get(path, "")
        actual = {line.removeprefix("LicenseInfoInFile: ") for line in block.splitlines()
                  if line.startswith("LicenseInfoInFile: ")}
        copyright_text = block.partition("FileCopyrightText: ")[2]
        expected_authors = authors if authors is not None else tuple(names[license_id] for license_id in licenses)
        if actual != licenses or any(author not in copyright_text for author in expected_authors):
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
    plugin_paths = sorted(path for path in entries if path.startswith("plugins/"))
    if not plugin_paths:
        raise ValueError("expected SPDX entries under plugins/")
    # The skills quote the table of diagnostics, and their tests read the documents with the scanner.
    for path in (*plugin_paths, "checker/fixtures/diagnostics.json", "engine/scripts/doc_examples.py"):
        require(path, apache)
    for target in validated_extra:
        prefix = target + "/"
        matched = sorted(path for path in entries if path == target or path.startswith(prefix))
        if not matched:
            raise ValueError(f"{target}: expected at least one SPDX entry")
        for path in matched:
            require(path, apache)
    require("checker/scripts/render/mathml/vendor/temml/Temml-Local.css", {"MIT"})
    require(
        "checker/scripts/render/mathml/vendor/temml/temml.mjs",
        {"MIT", "Apache-2.0"},
        ("Ron Kok", "The MathJax Consortium", "Martin Hensel", "Kolen Cheung"),
    )
    temml_license = release / "checker/scripts/render/mathml/vendor/temml/LICENSE"
    if not temml_license.is_file() or "MIT License" not in temml_license.read_text(encoding="utf-8"):
        raise ValueError(f"{temml_license}: expected vendored Temml MIT LICENSE text")
    print("Verified SPDX assignments for the examples, manuscripts, Axler starter and fixture, "
          "corpus, plugins, table of diagnostics, document scanner, vendored Temml, root documents and quoted semantics.", flush=True)


def reuse_command() -> list[str]:
    """REUSE as installed, or else through uv."""
    return ["reuse"] if shutil.which("reuse") else [
        "uv", "run", "--no-project", "--with", "reuse[charset-normalizer]==6.3.0", "reuse"]


def check(release: Path, *, extra_apache: Iterable[str] = ()) -> None:
    validated_extra = tuple(validate_relative_path(raw, "--require-apache") for raw in extra_apache)
    tracked = output(["git", "ls-files", "-z"], cwd=release).split("\0")
    paths = (Path(name).parts for name in tracked)
    license_dirs = {parts[:i + 1] for parts in paths for i, part in enumerate(parts) if part == "LICENSES"}
    if license_dirs != {("LICENSES",)}:
        raise ValueError(f"expected one root LICENSES directory, found {sorted(license_dirs)}")
    reuse = reuse_command()
    run([*reuse, "lint"], cwd=release, check=True)
    report = output([*reuse, "spdx"], cwd=release)
    check_assignments(release, report, extra_apache=validated_extra)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--require-apache", action="append", default=[], metavar="PATH",
                        help="tracked file or directory that must carry strictly Apache-2.0 (Eric Allen)")
    args = parser.parse_args()
    try:
        check(Path(__file__).resolve().parents[2], extra_apache=args.require_apache)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
