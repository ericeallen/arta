"""Check Lake's lock and the materialized con-leche checkout against the module lakefile."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

MODULES = Path(__file__).resolve().parent
PACKAGE = "con-leche"


def con_leche_revision(lakefile: str) -> str:
    """The single full con-leche commit required by this lakefile."""
    requirements = tomllib.loads(lakefile).get("require")
    if isinstance(requirements, list):
        revisions = [row.get("rev") for row in requirements if isinstance(row, dict) and row.get("name") == PACKAGE]
        if len(revisions) == 1 and isinstance(revisions[0], str) and re.fullmatch("[0-9a-f]{40}", revisions[0]):
            return revisions[0]
    raise ValueError("the modular worker must pin one con-leche revision by its full commit")


def check_locked(modules: Path) -> str:
    lakefile = modules / "lakefile.toml"
    revision = con_leche_revision(lakefile.read_text(encoding="utf-8"))
    manifest = modules / "lake-manifest.json"
    data = json.loads(manifest.read_bytes())
    packages = data.get("packages") if isinstance(data, dict) else None
    if not isinstance(packages, list):
        raise ValueError(f"{manifest} has no package list")
    rows = [row for row in packages if isinstance(row, dict) and row.get("name") in (PACKAGE, f"«{PACKAGE}»")]
    if len(rows) != 1:
        raise ValueError(f"{manifest} must lock exactly one {PACKAGE} package")
    for field in ("rev", "inputRev"):
        locked = rows[0].get(field)
        if locked != revision:
            raise ValueError(f"{manifest} locks {PACKAGE} {field} {locked}, but {lakefile} requires {revision}")
    return revision


def check_checkout(package: Path, revision: str) -> None:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", "-C", package, *args], text=True, timeout=60).strip()

    head = git("rev-parse", "HEAD")
    if head != revision:
        raise ValueError(f"{package} is commit {head}, but the lakefile requires {revision}")
    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError(f"{package} has changed tracked files")


if __name__ == "__main__":
    if sys.argv[1:] not in (["locked"], ["checkout"]):
        sys.exit("usage: python3 -m engine.modules.pins locked|checkout")
    try:
        required = check_locked(MODULES)
        if sys.argv[1] == "checkout":
            check_checkout(MODULES / ".lake/packages" / PACKAGE, required)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"con-leche pin: {error}")
