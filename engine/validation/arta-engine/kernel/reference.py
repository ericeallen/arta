"""Read structural names and turn designated legacy theorem records into independent proof holes."""

from __future__ import annotations

from collections.abc import Sequence
import hashlib
import json
import subprocess
from pathlib import Path

from primitives import Row, index, obj

Name = tuple[str | int, ...]


def wire_name(row: Row, names: Sequence[Name]) -> Name:
    if index(row["in"]) != len(names):
        raise ValueError("out-of-order name in export")
    if "str" in row:
        entry = obj(row["str"])
        part = entry["str"]
        if not isinstance(part, str):
            raise ValueError("invalid string name component")
        return (*names[index(entry["pre"])], part)
    entry = obj(row["num"])
    return (*names[index(entry["pre"])], index(entry["i"]))


def holes(source: Path, target: Path, requested: set[Name]) -> None:
    producer = Path(__file__).with_name("ExportHoles.lean")
    with target.open("wb") as result:
        subprocess.run(["lean", "-DwarningAsError=true", "--run", producer, source,
                        json.dumps(list(requested))], stdout=result, check=True, timeout=600)


def chapter_host(chapter: Path, target: Path) -> str:
    """Supply the admitted engine and Almanac records from the native Axler chapter."""
    with chapter.open("rb") as src:
        if hashlib.file_digest(src, "sha256").hexdigest() != "96145eddebace5bf6d64a90a009447f85ebd5fb34eff8bd6c7b7c7e9f4a38234":
            raise ValueError("the host slice requires the pinned native Axler chapter")
    with target.open("wb") as output:
        subprocess.run(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("ExportHoles.lean"),
                        chapter, "--engine-host"], stdout=output, check=True, timeout=600)
    with target.open("rb") as records:
        digest = hashlib.file_digest(records, "sha256").hexdigest()
    if digest != "ecf4897b4d9c0c8e9bf98a507f561b09ad44c9a3490ed68ddccc0f00e41149f7":
        raise ValueError(f"the frozen Ch6A host slice differs: {digest}")
    return digest
