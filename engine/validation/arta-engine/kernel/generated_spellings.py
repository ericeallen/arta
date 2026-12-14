"""`_false`, the component that names a slot's witness of `False`, is spelled in one place,
ArtaEngine/GeneratedName.lean.

A second spelling would let the comparator and the engine disagree about which record a slot owns.
Every file of the engine's two source trees is read, whatever its extension, since a control
template (`*.lean.in`) once kept a spelling that a search of `*.lean` passed over. Test data under
validation/ keeps the literal as an independent oracle and is not read here.
"""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

TABLE = "ArtaEngine/GeneratedName.lean"
TREES = ("ArtaEngine", "engine")
BUILD_OUTPUT = {".lake", "__pycache__"}


def spellers(root: Path, literal: bytes) -> set[str]:
    return {str(path.relative_to(root)) for tree in TREES for path in (root / tree).rglob("*")
            if path.is_file() and BUILD_OUTPUT.isdisjoint(path.parts) and literal in path.read_bytes()}


def main() -> None:
    found = spellers(ROOT, b'"_false"')
    assert found == {TABLE}, f"spellings of _false: {sorted(found)}"
    print("PASS _false is spelled only in the generated-name table", flush=True)


if __name__ == "__main__":
    main()
