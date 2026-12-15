"""Recompute the indexed checker's source and compiled import hashes after a clean build."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

from ArtaCore.Input.check_corpus import checked_imports, manifest_entries, module_path, tracked_text

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "ArtaCore/Input/release-corpus.tsv"


def manifest(root: Path, sysroot: Path, template: str) -> str:
    """Keep the reviewed module selection and order. Measure both columns afresh."""
    entries = manifest_entries(template)
    pins = (root / "lake-manifest.json").read_text()
    rows = []
    seen: set[str] = set()
    for line in template.splitlines():
        if line.startswith("#"):
            rows.append(line)
            continue
        name, _, _ = line.split()
        if name in seen:
            raise ValueError(f"duplicate module {name}")
        seen.add(name)
        stem = module_path(name)
        source = root / stem.with_suffix(".lean")
        if source.resolve(strict=True) != source:
            raise ValueError(f"source path differs for {name}")
        olean = root / ".lake/build/lib/lean" / stem.with_suffix(".olean")
        closure = checked_imports(root, sysroot, name, olean, entries, pins)
        rows.append("\t".join((name, hashlib.sha256(source.read_bytes()).hexdigest(), closure.digest)))
    if not seen:
        raise ValueError("empty module inventory")
    return "\n".join(rows) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the committed and installed inventory")
    args = parser.parse_args()
    template = tracked_text(ROOT, MANIFEST)
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, timeout=30, text=True).strip())
    result = manifest(ROOT, sysroot.resolve(), template)
    if args.check:
        if result != template or result.encode() != (ROOT / MANIFEST).read_bytes():
            sys.exit(f"{MANIFEST} differs from the built corpus")
        print(f"Verified {len(manifest_entries(result))} source and import hashes.")
    else:
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
