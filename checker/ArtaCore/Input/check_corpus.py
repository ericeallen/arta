"""Read the release corpus and its Lake metadata as data, before starting Lake or Lean."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from collections.abc import Callable, Collection
from typing import TypeVar


def git_environment() -> dict[str, str]:
    """The environment without Git's variables. In a hook, `git bisect run` and `git rebase --exec` they name the
    author's repository, whatever the working directory: a command would read that one, or write to it."""
    return {name: value for name, value in os.environ.items() if not name.startswith("GIT_")}


def module_path(name: str) -> Path:
    if not name or not all(part.isidentifier() for part in name.split(".")):
        raise ValueError(f"invalid module name {name!r}")
    return Path(*name.split("."))


def manifest_entries(manifest: str) -> dict[str, tuple[str, str]]:
    return {name: (source, imports) for name, source, imports in
            (line.split() for line in manifest.splitlines() if line and not line.startswith("#"))}


def source_bytes(root: Path, name: str, digest: str) -> bytes:
    path = root / module_path(name).with_suffix(".lean")
    if path.resolve(strict=True) != path:
        raise ValueError(f"source path differs for {name}")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"source hash differs for {name}")
    return data


@dataclass(frozen=True)
class ImportClosure:
    setup: str
    digest: str
    corpus: frozenset[str]


def checked_imports(root: Path, sysroot: Path, module: str, olean: Path,
                    entries: Collection[str], pins_text: str) -> ImportClosure:
    """Measure the installed import closure for both release generation and verification."""
    build = root / ".lake/build"
    library = build / "lib/lean"
    relative = module_path(module)
    if olean.resolve(strict=True) != library / relative.with_suffix(".olean"):
        raise ValueError(f"foreign compiled input for {module}")
    setup_text = (build / "ir" / relative.with_suffix(".setup.json")).read_text()
    setup = json.loads(setup_text)
    if setup["name"] != module:
        raise ValueError("different declaring module in Lake setup")
    # The manifest fixes the owner of each host import as well as its name.
    # Lake subsequently verifies pins, libraries, compiler inputs and artifact bytes.
    if (root / "lake-manifest.json").read_text() != pins_text:
        raise ValueError("the release dependency manifest changed")
    pins = json.loads(pins_text)
    packages = root / pins["packagesDir"]
    owners = {(packages / p["name"] / ".lake/build/lib/lean").resolve(): p["name"]
              for p in pins["packages"] if p["type"] == "git"}
    owners.update({library: "release", root / "correspondence/.lake/build/lib/lean": "artaSemantics",
                   sysroot / "lib/lean": "toolchain"})
    revisions = {p["name"]: p["rev"] for p in pins["packages"] if p["type"] == "git"}
    used_packages: set[str] = set()
    corpus = {module}
    imports = []
    for name, groups in sorted(setup["importArts"].items()):
        stem = module_path(name)
        first = Path(groups[0][0])
        prefix = first.parents[len(stem.parts) - 1]
        owner = owners.get(prefix)
        if owner is None or first != prefix / stem.with_suffix(".olean"):
            raise ValueError(f"unrecognized origin of {name}")
        if owner in revisions:
            used_packages.add(owner)
        if owner == "release" and name.split(".")[0] != "ArtaReader":
            if name not in entries:
                raise ValueError(f"unlisted import {name}")
            corpus.add(name)
        allowed = {prefix / stem.with_suffix(ext) for ext in
                   (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")}
        for group in groups:
            for filename in group:
                path = Path(filename)
                if path not in allowed or path.resolve(strict=True) != path:
                    raise ValueError(f"foreign artifact for {name}")
        imports.append(f"{name} {owner}\n")
    for package in sorted(used_packages):
        revision = subprocess.check_output(["git", "rev-parse", "--verify", "HEAD"],
                                           cwd=packages / package, env=git_environment(), text=True, timeout=30).strip()
        if revision != revisions[package]:
            raise ValueError(f"the release pin for {package} differs")
    return ImportClosure(setup_text, hashlib.sha256("".join(imports).encode()).hexdigest(), frozenset(corpus))


def verify(root: Path, sysroot: Path, module: str, olean: Path, manifest: str, pins_text: str) -> tuple[str, str]:
    entries = manifest_entries(manifest)
    if module not in entries:
        raise ValueError(f"unlisted declaring module {module}")
    closure = checked_imports(root, sysroot, module, olean, entries, pins_text)
    if closure.digest != entries[module][1]:
        raise ValueError(f"the compiled import closure of {module} changed")
    library = root / ".lake/build/lib/lean"
    declaring_source = ""
    for name in sorted(closure.corpus):
        stem = module_path(name)
        source = root / stem.with_suffix(".lean")
        data = source_bytes(root, name, entries[name][0])
        if name == module:
            declaring_source = data.decode("utf-8")
        trace = json.loads((library / stem.with_suffix(".trace")).read_bytes())
        inputs = [key for key, _ in trace["inputs"] if key.endswith(".lean")]
        if inputs != [str(source)]:
            raise ValueError(f"the recorded source of {name} differs")
    return declaring_source, closure.setup


Result = TypeVar("Result")


def tracked_text(root: Path, file: str) -> str:
    result = subprocess.run(["git", "show", f"HEAD:./{file}"], cwd=root, env=git_environment(), text=True,
                            capture_output=True, timeout=30)
    if result.returncode:
        raise ValueError(f"cannot read committed {file}. Run the checker from a Git clone of the release.")
    return result.stdout


def after_corpus_check(root: Path, driver: Callable[[Path], Result]) -> Result:
    """Start a release driver only after checking the complete installed corpus, without loading Lake."""
    try:
        manifest = tracked_text(root, "ArtaCore/Input/release-corpus.tsv")
        pins = tracked_text(root, "lake-manifest.json")
        toolchain = tracked_text(root, "lean-toolchain")
        if (root / "lean-toolchain").read_text() != toolchain:
            raise ValueError("the release toolchain selection changed")
        entries = manifest_entries(manifest)
        if "Corpus.Axler.Ch6B" not in entries:
            raise ValueError("the pilot grammar imports Corpus.Axler.Ch6B")
        for name, (digest, _) in entries.items():
            source_bytes(root, name, digest)
        # Query the installed compiler only after the source check. No import or Lake configuration
        # is needed to locate its sysroot. Verify each compiled setup before starting any driver.
        env = {**git_environment(), "ELAN_TOOLCHAIN": toolchain.strip()}
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, env=env, text=True, timeout=30).strip()).resolve()
        library = root / ".lake/build/lib/lean"
        for name in entries:
            verify(root, sysroot, name, library / module_path(name).with_suffix(".olean"), manifest, pins)
    except TimeoutError:
        raise
    except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.CalledProcessError) as exc:
        raise ValueError(f"outside this release's checked corpus: {exc}") from exc
    return driver(sysroot)


if __name__ == "__main__":
    try:
        source, setup = verify(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]),
                               sys.stdin.read(), sys.argv[5])
        print("[" + json.dumps(source) + "," + setup + "]")
    except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.CalledProcessError) as exc:
        sys.exit(f"outside this release's checked corpus: {exc}")
