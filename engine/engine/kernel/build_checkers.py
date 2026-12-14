"""Build and verify the pinned cross-checkers (`con-ron` and `con-leche`).

Both checkers are built from exact SHA-256-pinned source archives (`PINS`) using
pinned toolchains: Lean 4.35.0 (`engine.modules.toolchain.REVISION`) for
`con-leche` and nightly Rust (`RUST_COMMIT`) for `con-ron`. Builds run inside
the Arta Lean gate with foreign Lean/Lake/Cargo environment variables stripped,
install atomically into `.cache/arta-kernel/verified/`, and write a SHA-256
`checkers.json` manifest. A build reproduces byte for byte, and installs nothing
but the binaries whose digests are committed here for its platform (`BINARIES`).
`--verify DIRECTORY`, which engine/kernel/build.sh runs before it installs them,
refuses checkers whose digests are not committed and a manifest that does not
record them.
"""

import argparse
from collections.abc import Mapping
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
from typing import Final, TypedDict

# Run as a script by engine/kernel/build.sh; the engine package is two directories up.
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from engine.gate import enter_portable, in_slot  # noqa: E402
from engine.modules import toolchain as modules_toolchain  # noqa: E402


PINS = {
    "con-ron": ("de06320fcdce1ee999bb7a751725e5840d54c3fe",
                "c43aa71a5a74fcb096c2ade342cd4f575d3c78f7d18f4c36f72738c25f6ab2ea"),
    "con-leche": ("600d3b583b769176e911b06d20ba16330c9a179b",
                  "113d9aaf29f78aa6a33e931d0ce8d32dce6629f636fbb3fc3f45e8356def8e16"),
}
RUST_COMMIT = "923c95cdf5ba65cea505aa2ea829f578e1506ed8"
# The SHA-256 of the binary build() makes of each checker in PINS, by (system, machine): two builds
# in different directories, at different times, agreed (validation/arta-engine/kernel/evidence.md,
# "Reproducible cross-checkers").
BINARIES: Final[Mapping[tuple[str, str], Mapping[str, str]]] = {
    ("Darwin", "arm64"): {
        "con-ron": "1795c080c751ccf4d8703baf879bcfe9cbcb68e941ebc36ce8972dcd4e310f6c",
        "con-leche": "342ce7c29b0e8409495416e711690df456580e8bb815919d238d0ccb05ed4a2f",
    },
    ("Linux", "aarch64"): {
        "con-ron": "217a80940025b56eeadb82eba66b74cc510600b9c8ec11dfcedc035e19fb770c",
        "con-leche": "eb93939fb9f6d8d1deb80ab0a3d2a4b5144a1e1c879b4d75e967cfccb7e5cee5",
    },
}
# con-ron as installed before build() was reproducible, which --verify still accepts and build()
# never installs: the build in every worktree (Darwin), and the builds for Linux.
# Remove once the v0.3.0 release's installations and guest image have been rebuilt.
LEGACY: Final[Mapping[tuple[str, str], Mapping[str, frozenset[str]]]] = {
    ("Darwin", "arm64"): {"con-ron": frozenset({"0df06a288a54e095d42c61694110c2314bac39e5e8d3421be92a84bdaafe9b06"})},
    ("Linux", "aarch64"): {"con-ron": frozenset({"4c7c19d99aa68fc81d9bea63b7a5937295462443aeb684d2b8a84a74e7385ea7",
                                                 "07ce8627b21df38c96a4ecc7e178f056cd87f140f09e01e6b611cf05f27198e1"})},
}
# What makes con-ron's build reproducible: cargo's release profile strips the debug information
# anyway, and without the debug map ld64 derives no LC_UUID from the build's paths. build() adds
# SOURCE_DATE_EPOCH, the pinned commit's time, for mimalloc's __DATE__ and __TIME__.
CON_RON_RUSTFLAGS: Final = "-C link-arg=-Wl,-S"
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
    """Return the lowercase hexadecimal SHA-256 digest of `path`."""
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unpinned(system: str, machine: str) -> str:
    """Why no checker may be built or installed on a platform without committed digests."""
    return (f"no committed checker builds for {system} {machine}: add their SHA-256 digests to BINARIES once "
            "two builds by build_checkers.py in that platform's judge image agree "
            "(validation/arta-engine/kernel/evidence.md)")


def fresh_build_failure(digests: Mapping[str, str], system: str, machine: str) -> str | None:
    """Why build() may not install the binaries it made, with these digests, or None: it must have
    made each checker committed for the platform and no other, and each must be its committed build.
    A legacy digest is no exception."""
    if (system, machine) not in BINARIES:
        return unpinned(system, machine)
    committed = BINARIES[(system, machine)]
    if digests.keys() != committed.keys():
        return (f"built checkers {', '.join(sorted(digests)) or 'none'} are not those committed for "
                f"{system} {machine}: {', '.join(sorted(committed))}")
    wrong = [f"{name} {digest}, not {committed[name]}" for name, digest in digests.items()
             if digest != committed[name]]
    if not wrong:
        return None
    return f"built checkers differ from their committed builds for {system} {machine}: {'; '.join(wrong)}"


def verification_failure(directory: Path, package: Path, system: str, machine: str) -> str | None:
    """Why the checkers in `directory` may not be installed on (system, machine), or None. Each must
    be its committed build for the platform, or a legacy one, and the package's checkers.json must
    record exactly those builds, as the public command compares it with installed.json."""
    missing = [str(directory / name) for name in PINS if not (directory / name).is_file()]
    if not (package / "checkers.json").is_file():
        missing.append(str(package / "checkers.json"))
    if missing:
        return (f"Missing verified checker installation: {', '.join(missing)}. "
                "Run build_checkers.py with --lean-root and --rust-root (engine/kernel/README.md).")
    if (system, machine) not in BINARIES:
        return unpinned(system, machine)
    found = {name: sha256(directory / name) for name in PINS}
    for name, digest in found.items():
        accepted = {BINARIES[(system, machine)][name], *LEGACY.get((system, machine), {}).get(name, frozenset())}
        if digest not in accepted:
            return (f"{directory / name} is not a committed build of {name} for {system} {machine}: "
                    f"SHA-256 {digest}")
    try:
        recorded = json.loads((package / "checkers.json").read_bytes())
    except ValueError as error:  # JSONDecodeError, or UnicodeDecodeError for bytes that are no UTF-8
        return f"{package / 'checkers.json'} does not parse: {error}"
    if recorded != manifest(found, system, machine):
        return "verified checker installation differs from its build manifest"
    return None


def commit_time(archive: Path) -> int:
    """The time a codeload archive gives every member, its commit's: a reproducible build's
    SOURCE_DATE_EPOCH."""
    with tarfile.open(archive) as source:
        times = {member.mtime for member in source.getmembers()}
    if len(times) != 1:
        raise ValueError(f"{archive.name}: its members have {len(times)} times, not one commit time")
    return int(times.pop())


def manifest(digests: Mapping[str, str], system: str, machine: str) -> BuildManifest:
    """The checkers.json of the pinned checkers with these SHA-256 digests, built on (system, machine)."""
    return {"system": system, "machine": machine,
            "checkers": {name: {"revision": rev, "sha256": digests[name]} for name, (rev, _) in PINS.items()}}


def build(lean_root: Path, rust_root: Path, archives: Path, *, offline: bool = False) -> None:
    """Verify toolchains and archive digests, build `con-ron` and `con-leche`, and install them."""
    if not in_slot():
        raise ValueError("build through the Arta Lean gate")
    system, machine = platform.system(), platform.machine()
    if (system, machine) not in BINARIES:
        raise ValueError(unpinned(system, machine))
    lean, rust = lean_root.resolve() / "bin", rust_root.resolve() / "bin"
    # A surrounding Lake session exports its own shared-library and module paths.
    # Start the older compiler with its own Lake, Lean and native libraries.
    clean_env = {k: v for k, v in os.environ.items()
                 if k not in {"LEAN", "LAKE", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "LEAN_SYSROOT",
                              "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH",
                              "CARGO_TARGET_DIR", "RUSTC_WRAPPER", "RUSTFLAGS"}}
    lean_env = {**clean_env, "PATH": str(lean) + os.pathsep + clean_env["PATH"], "LEAN_SYSROOT": str(lean.parent)}
    lean_rev = subprocess.check_output([lean / "lean", "--githash"], text=True, env=lean_env).strip()
    if lean_rev != modules_toolchain.REVISION:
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
                reproducible = {**rust_env, "SOURCE_DATE_EPOCH": str(commit_time(archive)),
                                "RUSTFLAGS": CON_RON_RUSTFLAGS}
                subprocess.run([rust / "cargo", "build", "--locked", "--release", "-j", "2", "--bin", name],
                               cwd=source, env=reproducible, check=True)
                executable = source / "target/release" / name
            else:
                subprocess.run([lean / "lake", "build", name], cwd=source, env=lean_env, check=True)
                executable = source / ".lake/build/bin" / name
            shutil.copy2(executable, work / (name + ".built"))
        built = {name: sha256(work / (name + ".built")) for name in PINS}
        if failure := fresh_build_failure(built, system, machine):
            raise ValueError(f"{failure} (validation/arta-engine/kernel/evidence.md)")
        for name in PINS:
            (work / (name + ".built")).replace(PACKAGE / name)
        summary = json.dumps(manifest(built, system, machine), indent=2) + "\n"  # what was checked, not reread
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
        build(modules_toolchain.INSTALLED, prefix, archives, offline=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path, metavar="DIRECTORY",
                        help="refuse unless the checkers in DIRECTORY are committed builds that checkers.json records")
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
        if failure := verification_failure(args.verify, PACKAGE, platform.system(), platform.machine()):
            raise SystemExit(failure)
    elif args.lean_root and args.rust_root:
        build(args.lean_root, args.rust_root, args.archives)
    else:
        parser.error("supply --lean-root and --rust-root for the pinned toolchains")
