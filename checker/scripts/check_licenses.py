"""Check the license assignments that REUSE actually reports for the published proofs."""
from __future__ import annotations

import argparse
from collections.abc import Iterable
from pathlib import Path
import shutil
import stat

from ArtaCore.Examples.release_bundles import EXAMPLES
from ArtaCore.Input.check_corpus import manifest_entries, module_path
from ArtaCore.processes import output, run
from scripts.public_scan import validate_relative_path


def tracked_files(release: Path) -> list[str]:
    return output(["git", "ls-files", "-z"], cwd=release).removesuffix("\0").split("\0")


def tracked_corpus(release: Path, tracked: Iterable[str]) -> set[str]:
    """Check report completeness independently of REUSE, excluding metadata and local artifacts."""
    files: set[str] = set()
    for path in tracked:
        if not path.startswith("checker/Corpus/") or path.endswith((".license", ".spdx")):
            continue
        info = (release / path).lstat()
        if stat.S_ISREG(info.st_mode) and info.st_size:
            files.add(path)
    return files


def check_assignments(release: Path, report: str, *, extra_apache: Iterable[str] = (),
                      tracked: Iterable[str] | None = None) -> None:
    validated_extra = tuple(validate_relative_path(raw, "--require-apache") for raw in extra_apache)
    entries = {block.splitlines()[0].removeprefix("FileName: ./"): block for block in report.split("\n\n")
               if block.startswith("FileName: ./")}
    apache = {"Apache-2.0"}
    axler = {"CC-BY-NC-4.0"}
    names = {"Apache-2.0": "Eric Allen", "CC-BY-4.0": "Eric Allen",
             "CC-BY-NC-4.0": "Sheldon Axler", "MIT": "Ron Kok"}

    def require(path: str, licenses: set[str], *, authors: tuple[str, ...] | None = None,
                also_credit: str | None = None) -> None:
        """`authors` stands for those of the licenses, where a file has others."""
        block = entries.get(path, "")
        actual = {line.removeprefix("LicenseInfoInFile: ") for line in block.splitlines()
                  if line.startswith("LicenseInfoInFile: ")}
        # REUSE reports the same individual IDs for AND and OR. Only a conjunction is valid.
        concluded = block.partition("\nLicenseConcluded: ")[2].partition("\n")[0]
        copyright_text, end, _ = block.partition("\nFileCopyrightText: <text>")[2].partition("</text>")
        credited = set(authors if authors is not None else (names[license_id] for license_id in licenses))
        if also_credit:
            credited.add(also_credit)
        if (actual != licenses or set(concluded.split(" AND ")) != licenses or not end
                or any(author not in copyright_text for author in credited)):
            raise ValueError(f"{path}: expected {sorted(licenses)} with {sorted(credited)}, found\n{block}")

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
    for path in (
        "checker/manuscripts/worked-6.28.arta.lean", "checker/starters/zero_smul.arta",
        "checker/fixtures/ChangedHeading.arta", "README.md", "ARCHITECTURE.md", "semantics/README.md",
        "engine/Corpus/Axler/Ch6A.lean", "checker/ArtaCore/Input/Texts.lean", "checker/ArtaCore/Input/Bessel.lean",
        "checker/ArtaCore/Examples/Run.lean", "checker/ArtaCore/Examples/ExtensionRun.lean",
        "checker/ArtaCore/Examples/manuscript-notes.json",
        "checker/conformance/fixtures/native/inputs/zero_smul-changed-heading.arta.lean.txt",
        "checker/conformance/fixtures/native/inputs/zero_smul-wrong-step.arta.lean.txt",
    ):
        require(path, apache | axler)
    for chapter in ("2-concrete-syntax", "E-planned-language"):
        require(f"docs/definition/{chapter}.md", {"CC-BY-4.0"} | axler)
    for name in ("GRHSource", "DirichletZeros", "PrimeWeights", "PrimeEstimates", "PrimeCounting", "PrimeTransforms"):
        require(f"checker/ArtaReader/Almanac/{name}.lean", apache, also_credit="Anthropic, PBC")
    manifest = release / "checker/ArtaCore/Input/release-corpus.tsv"
    modules = set(manifest_entries(manifest.read_text()))
    if len(modules) != 25:
        raise ValueError("expected the 25 authenticated corpus modules")
    # The authenticated chapters are only a subset of the published books.
    excerpts = "checker/Corpus/LinearAlgebraAndSequences/"
    required_axler = {"checker/Corpus/Axler.lean", "checker/Corpus/Axler/Counterparts.lean",
                      excerpts + "VectorSpace.lean", excerpts + "Diagonalizable.lean"}
    required_axler.update(f"checker/{module_path(module)}.lean" for module in modules)
    comparison = excerpts + "ComparisonSequences.lean"
    readme, helpers = "checker/Corpus/README.md", {f"checker/Corpus/test_{name}.py" for name in ("ch5e", "ch7b")}
    corpus = tracked_corpus(release, tracked_files(release) if tracked is None else tracked)
    corpus.update(path for path in entries if path.startswith("checker/Corpus/"))
    if not any(path.startswith("checker/Corpus/OpenAIMath/") and path.endswith(".lean") for path in corpus):
        raise ValueError("expected sources under checker/Corpus/OpenAIMath/")
    for path in sorted(corpus | required_axler | {comparison, readme} | helpers):
        if path in required_axler or path.startswith("checker/Corpus/Axler/"):
            require(path, axler, also_credit="Eric Allen")
        elif path == comparison or path.startswith("checker/Corpus/OpenAIMath/"):
            require(path, apache, also_credit="OpenAI")
        elif path == readme:
            require(path, {"CC-BY-4.0"})
        elif path in helpers:
            require(path, apache)
        else:
            raise ValueError(f"{path}: unclassified corpus file")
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
        authors=("Ron Kok", "The MathJax Consortium", "Martin Hensel", "Kolen Cheung"),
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


def spdx_report(release: Path) -> str:
    """What REUSE says of each file. Only with the license that it concludes does it tell AND from OR."""
    return output([*reuse_command(), "spdx", "--add-license-concluded", "--creator-organization", "Arta"], cwd=release)


def check(release: Path, *, extra_apache: Iterable[str] = ()) -> None:
    validated_extra = tuple(validate_relative_path(raw, "--require-apache") for raw in extra_apache)
    tracked = tracked_files(release)
    paths = (Path(name).parts for name in tracked)
    license_dirs = {parts[:i + 1] for parts in paths for i, part in enumerate(parts) if part == "LICENSES"}
    if license_dirs != {("LICENSES",)}:
        raise ValueError(f"expected one root LICENSES directory, found {sorted(license_dirs)}")
    run([*reuse_command(), "lint"], cwd=release, check=True)
    check_assignments(release, spdx_report(release), extra_apache=validated_extra, tracked=tracked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--require-apache", action="append", default=[], metavar="PATH",
                        help="tracked file or directory that must carry strictly Apache-2.0 (Eric Allen)")
    args = parser.parse_args()
    try:
        check(Path(__file__).resolve().parents[2], extra_apache=args.require_apache)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
