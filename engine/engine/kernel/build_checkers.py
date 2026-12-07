"""Build the verified cross-checkers at con-agua's vendor/UPSTREAM revisions."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
from typing import TypedDict

# Run as a script by engine/kernel/build.sh; the engine package is two directories up.
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from engine.gate import enter_portable, in_slot  # noqa: E402


PINS = {
    "con-ron": ("de06320fcdce1ee999bb7a751725e5840d54c3fe",
                "c43aa71a5a74fcb096c2ade342cd4f575d3c78f7d18f4c36f72738c25f6ab2ea"),
    "con-leche": ("600d3b583b769176e911b06d20ba16330c9a179b",
                  "113d9aaf29f78aa6a33e931d0ce8d32dce6629f636fbb3fc3f45e8356def8e16"),
}
RUST_COMMIT = "923c95cdf5ba65cea505aa2ea829f578e1506ed8"
ROOT = Path(__file__).resolve().parents[2]
PACKAGE = ROOT / ".cache/arta-kernel/verified"


class CheckerBuild(TypedDict):
    revision: str
    sha256: str


class BuildManifest(TypedDict):
    system: str
    machine: str
    checkers: dict[str, CheckerBuild]


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def manifest(package: Path) -> BuildManifest:
    return {"system": platform.system(), "machine": platform.machine(),
            "checkers": {name: {"revision": rev, "sha256": sha256(package / name)}
                         for name, (rev, _) in PINS.items()}}


def build(lean_root: Path, rust_root: Path, archives: Path, *, offline: bool = False) -> None:
    if not in_slot():
        raise ValueError("build through the Arta Lean gate")
    lean, rust = lean_root.resolve() / "bin", rust_root.resolve() / "bin"
    # A surrounding Lake session exports its own shared-library and module paths.
    # Start the older compiler with its own Lake, Lean and native libraries.
    clean_env = {k: v for k, v in os.environ.items()
                 if k not in {"LEAN", "LAKE", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "LEAN_SYSROOT",
                              "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH",
                              "CARGO_TARGET_DIR", "RUSTC_WRAPPER", "RUSTFLAGS"}}
    lean_env = {**clean_env, "PATH": str(lean) + os.pathsep + clean_env["PATH"], "LEAN_SYSROOT": str(lean.parent)}
    lean_rev = subprocess.check_output([lean / "lean", "--githash"], text=True, env=lean_env).strip()
    if lean_rev != "eb6cafb7290e8bd5f2937522d8d804f58f02bafc":
        raise ValueError(f"con-leche needs the pinned Lean 4.35.0, got {lean_rev}")
    rust_env = {**clean_env, "PATH": str(rust) + os.pathsep + clean_env["PATH"],
                "RUSTC": str(rust / "rustc"), "CARGO_HOME": str(archives.resolve() / "cargo")}
    if platform.system() == "Darwin":
        rust_env["DYLD_FALLBACK_LIBRARY_PATH"] = str(rust.parent / "lib")
    if offline:
        rust_env["CARGO_NET_OFFLINE"] = "true"
        # The pinned judge installs the versioned native clang alongside a cross GCC.
        rust_env["CC"] = "/usr/bin/clang-19"
        target = platform.machine().upper() + "_UNKNOWN_LINUX_GNU"
        rust_env[f"CARGO_TARGET_{target}_LINKER"] = rust_env["CC"]
    rust_version = subprocess.check_output([rust / "rustc", "-Vv"], text=True, env=rust_env)
    if f"commit-hash: {RUST_COMMIT}" not in rust_version.splitlines():
        raise ValueError("con-ron needs Charon's nightly-2026-09-17")
    archives.mkdir(parents=True, exist_ok=True)
    PACKAGE.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=PACKAGE.parent, prefix="checker-build-") as tmp:
        work = Path(tmp)
        for name, (rev, digest) in PINS.items():
            source = work / name
            source.mkdir()
            archive = archives.resolve() / f"{name}-{rev}.tar.gz"
            if not archive.exists():
                if offline:
                    raise FileNotFoundError(archive)
                download = work / "download"
                subprocess.run(["curl", "-fLsS", "--max-time", "300", "-o", download,
                                f"https://codeload.github.com/leanprover/{name}/tar.gz/{rev}"], check=True)
                if sha256(download) != digest:
                    raise ValueError(f"source archive SHA-256 differs for {name}")
                shutil.copyfile(download, archive)
            if sha256(archive) != digest:
                raise ValueError(f"source archive SHA-256 differs for {name}")
            subprocess.run(["tar", "-xf", archive, "--strip-components=1", "-C", source], check=True)
            print(f"Building {name} {rev}", flush=True)
            if name == "con-ron":
                subprocess.run([rust / "cargo", "build", "--locked", "--release", "-j", "2", "--bin", name],
                               cwd=source, env=rust_env, check=True)
                executable = source / "target/release" / name
            else:
                subprocess.run([lean / "lake", "build", name], cwd=source, env=lean_env, check=True)
                executable = source / ".lake/build/bin" / name
            shutil.copy2(executable, work / (name + ".built"))
        for name in PINS:
            (work / (name + ".built")).replace(PACKAGE / name)
        summary = json.dumps(manifest(PACKAGE), indent=2) + "\n"
        (work / "checkers.json").write_text(summary)
        (work / "checkers.json").replace(PACKAGE / "checkers.json")
        print(summary, flush=True)


def build_linux_offline(archives: Path) -> None:
    """Install the matching official Rust components inside the disposable step-0b judge."""
    if not in_slot() or platform.system() != "Linux":
        raise ValueError("run in the Linux judge through the Arta Lean gate")
    archives = archives.resolve()
    suffix = f"-nightly-{platform.machine()}-unknown-linux-gnu.tar.xz"
    rows = Path(__file__).with_name("rust-linux.sha256").read_text().splitlines()
    pins = {filename: digest for digest, filename in (row.split() for row in rows)}
    with tempfile.TemporaryDirectory(dir=archives.parent) as directory:
        work = Path(directory)
        prefix = work / "rust"
        for pkg in ("rustc", "rust-std", "cargo"):
            archive = archives / (pkg + suffix)
            if archive.name not in pins or sha256(archive) != pins[archive.name]:
                raise ValueError(f"Rust toolchain archive differs: {archive.name}")
            # The judge supplies Python's lzma module even on slim images without xz(1).
            with tarfile.open(archive, "r:xz") as distribution:
                distribution.extractall(work, filter="data")
            installer = work / archive.name.removesuffix(".tar.xz") / "install.sh"
            subprocess.run([installer, "--disable-ldconfig", f"--prefix={prefix}"], check=True)
        build(Path("/opt/lean-4.35.0"), prefix, archives, offline=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--linux-offline", action="store_true")
    parser.add_argument("--lean-root", type=Path)
    parser.add_argument("--rust-root", type=Path)
    parser.add_argument("--archives", type=Path, default=PACKAGE.parent / "downloads")
    args = parser.parse_args()
    if args.linux_offline or (not args.verify and args.lean_root and args.rust_root):
        enter_portable([sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]])
    if args.linux_offline:
        build_linux_offline(args.archives)
    elif args.verify:
        missing = [name for name in [*PINS, "checkers.json"] if not (PACKAGE / name).is_file()]
        if missing:
            raise SystemExit(f"Missing verified checker installation in {PACKAGE}: {', '.join(missing)}. "
                             "Run build_checkers.py with --lean-root and --rust-root (engine/kernel/README.md).")
        if json.loads((PACKAGE / "checkers.json").read_text()) != manifest(PACKAGE):
            raise SystemExit("verified checker installation differs from its build manifest")
    elif args.lean_root and args.rust_root:
        build(args.lean_root, args.rust_root, args.archives)
    else:
        parser.error("supply --lean-root and --rust-root for the pinned toolchains")
