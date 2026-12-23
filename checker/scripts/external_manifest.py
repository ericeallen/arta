"""Builders of the Lake workspace and lake-manifest.json of a project outside the checker, for its tests."""
from __future__ import annotations

import json
from pathlib import Path

CHECKER = Path(__file__).resolve().parents[1]


def make_external_manifest(checker: Path, name: str = "sampleBook") -> str:
    """Build a lake-manifest.json for an external Lean project that depends on `checker`."""
    manifest = json.loads((checker / "lake-manifest.json").read_text())
    packages: list[dict[str, object]] = [
        {
            "type": "path",
            "scope": "",
            "name": "arta",
            "manifestFile": "lake-manifest.json",
            "inherited": False,
            "dir": str(checker),
            "copy": False,
            "configFile": "lakefile.lean",
        }
    ]
    for pkg in manifest["packages"]:
        entry: dict[str, object] = dict(pkg)
        entry["inherited"] = True
        if entry.get("type") == "path":
            entry["dir"] = str((checker / str(entry["dir"])).resolve())
        packages.append(entry)
    return json.dumps(
        {
            "version": manifest["version"],
            "packagesDir": ".lake/packages",
            "packages": packages,
            "name": name,
            "lakeDir": ".lake",
            "fixedToolchain": False,
        },
        indent=2,
    )


def init_external_workspace(ws_dir: Path, name: str, extra_toml: str = "") -> Path:
    """Create a minimal external Lake workspace requiring the local checker package,
    and return its library directory."""
    ws_dir.mkdir(parents=True, exist_ok=True)
    (ws_dir / "lean-toolchain").write_text((CHECKER / "lean-toolchain").read_text())
    (ws_dir / "lakefile.toml").write_text(
        f"""name = {json.dumps(name)}
allowNonModules = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
pp.unicode.fun = true
weak.linter.mathlibStandardSet = false

[[require]]
name = "arta"
path = {json.dumps(str(CHECKER))}
{extra_toml}"""
    )
    (ws_dir / "lake-manifest.json").write_text(make_external_manifest(CHECKER, name=name))
    (ws_dir / ".lake").mkdir(parents=True, exist_ok=True)
    packages_link = ws_dir / ".lake" / "packages"
    if not packages_link.exists():
        packages_link.symlink_to((CHECKER / ".lake" / "packages").resolve())
    lib_dir = ws_dir / ".lake" / "build" / "lib" / "lean"
    lib_dir.mkdir(parents=True, exist_ok=True)
    return lib_dir
