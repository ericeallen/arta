"""Check the actual link inputs of the verdict driver, including its record comparator."""

from __future__ import annotations

import hashlib
from pathlib import Path
import platform
import re
import subprocess
import sys
from typing import Final

# A version, a symbol table, a dependency list or the state of this Git checkout is a local
# inspection. Two minutes leaves room for large binaries on a contended host.
INSPECT_SECONDS = 120


def output(args: list[str | Path], env: dict[str, str] | None = None, *, timeout: float = INSPECT_SECONDS) -> str:
    """Read a local tool's stdout, keeping its diagnostics on the build's stderr."""
    from engine.gate import run_supervised

    return run_supervised(args, env=env, timeout=timeout, stdout=subprocess.PIPE,
                          check=True, text=True).stdout


RUNTIME = {"libinitialize_minimal.a", "libInit.a", "libStd.a", "libLean.a", "libleanrt.a",
           "libleancpp.a", "libgmp.a", "libuv.a", "libcadical.a"}
SYSTEM_LIBS = {"libSystem.B.dylib", "libc++.dylib", "libc.so.6", "libm.so.6", "libpthread.so.0",
               "libgcc_s.so.1", "libdl.so.2", "librt.so.1", "libc++.so.1", "libc++abi.so.1",
               "libunwind.so.1", "libstdc++.so.6"}
# The con-agua executables the installer accepts, by host family: on macOS what
# validation/arta-engine/step0/build-agua-macos.sh builds, on Linux what the con-agua stage of
# validation/arta-engine/step0b/Dockerfile builds, a static musl executable that runs natively on
# x86-64 and under QEMU on aarch64. A pure literal, so the release step reads it without importing
# this module.
AGUA_SHA256: Final[dict[str, tuple[str, ...]]] = {
    "Darwin": ("635bb930487d2e24258242b4023cd32a624ddebcdd8384572e00eeea77eb9ba9",),
    "Linux": ("f428ddff9ee9b09a24d49460d39aeb9e4bb8496adde2c45a74263dbc4e06551f",),
}


def verify_agua(executable: Path, system: str) -> None:
    """Refuse a con-agua executable not listed for a host whose `platform.system()` is `system`."""
    with executable.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    if digest not in AGUA_SHA256["Darwin" if system == "Darwin" else "Linux"]:
        raise ValueError(f"unrecognized con-agua executable: {digest}")


def lld_inputs(link_map: str) -> set[Path]:
    header, *rows = link_map.splitlines()
    if header.split() != ["VMA", "LMA", "Size", "Align", "Out", "In", "Symbol"]:
        raise ValueError("unrecognized lld map header")
    out, start = header.index("Out"), header.index("In")
    paths: set[Path] = set()
    for row in rows:
        # lld starts each entry at the column of its kind, even if its text
        # extends across the next column. Symbols can themselves contain ':('.
        if len(row) <= start or row[out:start].strip() or row[start].isspace():
            continue
        entry, section, tail = row[start:].partition(":(")
        if not section or not tail.endswith(")"):
            raise ValueError(f"unrecognized lld input: {row}")
        if entry != "<internal>":
            member = re.fullmatch(r"(.+\.a)\([^()]+\)", entry)
            paths.add(Path(member[1] if member else entry))
    return paths


def linux_pins(machine: str) -> dict[Path, str]:
    from engine.runtime.build import INPUTS, ROOT

    if machine not in {"aarch64", "x86_64"}:
        raise ValueError(f"no pinned Linux link inputs for {machine}")
    rows = INPUTS.at(ROOT, f"engine/kernel/linux-{machine}.sha256").read_text().splitlines()
    return {Path(path): digest for digest, path in (row.split() for row in rows)}


def verify_linux_inputs(paths: set[Path], pins: dict[Path, str]) -> None:
    for path in sorted(paths):
        if path not in pins:
            raise ValueError(f"unlisted Linux link input: {path}")
        with path.open("rb") as source:
            if hashlib.file_digest(source, "sha256").hexdigest() != pins[path]:
                raise ValueError(f"changed Linux link input: {path}")


def check_inputs(binary: Path, map_file: Path, sysroot: Path, local: set[Path],
                 allowed: set[str], required: set[str]) -> set[str]:
    """Require the supplied objects and restrict every other static and dynamic input."""
    name = binary.name
    link_map = map_file.read_text()
    darwin = platform.system() == "Darwin"
    if darwin:
        local = {p.resolve() for p in local}
        table = link_map.split("# Object files:\n")[1].split("# Sections:\n")[0]
        inputs = {Path(line.split("] ", 1)[1].split("(", 1)[0]).resolve()
                  for line in table.splitlines() if line.startswith("[") and "linker synthesized" not in line}
        libs = output(["otool", "-L", binary]).splitlines()[1:]
        dynamic = {line.strip().split(" (", 1)[0] for line in libs}
        if any(not lib.startswith("/usr/lib/") for lib in dynamic):
            raise ValueError(f"{name}: non-system dynamic dependency: {dynamic}")
    elif platform.system() == "Linux":
        inputs = lld_inputs(link_map)
        desc = output(["readelf", "-d", binary])
        dynamic = set(re.findall(r"\(NEEDED\).*?\[([^\]]+)\]", desc))
    else:
        raise ValueError(f"no link audit for {platform.system()}")
    if {Path(lib).name for lib in dynamic} - SYSTEM_LIBS:
        raise ValueError(f"{name}: unexpected dynamic dependencies: {dynamic}")
    if darwin:
        extra = {p for p in inputs - local if not (p.is_relative_to(sysroot / "lib") and
                                                   p.name in allowed | {"libSystem.tbd", "libc++.dylib",
                                                                       "libclang_rt.builtins.a"})}
    else:
        verify_linux_inputs(inputs - local, linux_pins(platform.machine()))
        extra = {p for p in inputs if p.name == "libLeanExport.a" and p.name not in allowed}
    archives = {p.name for p in inputs if p.name in allowed}
    if extra or local - inputs or required - archives:
        raise ValueError(f"{name}: extra={extra}, missing objects={local - inputs}, "
                         f"missing archives={required - archives}")
    return archives


def audit(objdir: Path, sysroot: Path, *, link_map: Path | None = None) -> None:
    binary = objdir / "arta-kernel"
    modules = Path(__file__).with_name("comparator-modules.txt").read_text(encoding="utf-8").splitlines()
    members = {"Main.o", "Verdict.o", "ArtaEngine/Check/Verdict.o"} | {f"{module}.o" for module in modules}
    archives = check_inputs(binary, link_map or objdir / "kernel.map", sysroot, {objdir / m for m in members},
                            RUNTIME, {"libInit.a", "libleanrt.a"})
    darwin = platform.system() == "Darwin"
    symbols = output(["nm", binary], timeout=30)
    if re.search(r"\b_?initialize_(?:Lean(?:_Elab)?|Lake|Mathlib\w*|Compass\w*)$", symbols, re.MULTILINE):
        raise ValueError(f"{binary.name}: linked a project, elaborator, or full distribution initializer")
    calls = output(["nm", "-u", objdir / "ArtaEngine/Core/Compare.o",
                    objdir / "ArtaEngine/Core/Interface.o",
                    objdir / "ArtaEngine/Kernel/Comparator.o"], timeout=30)
    shortcut = re.search(r"\b_?(?:lean_expr_eqv|l_Lean_Expr_(?:foldConsts|instantiateLevelParams)\w*"
                         r"|l_Lean_instBEq(?:Constant|Inductive|Constructor|Recursor|Quot|Opaque)Val\w*)$",
                         calls, re.MULTILINE)
    if shortcut:
        raise ValueError(f"record comparison delegates its structural walk to {shortcut.group(0)}")
    # Include all linked Lean ABI symbols and system imports. This is a conservative
    # inventory: an individual input usually reaches only a subset of this code.
    native: set[str] = set()
    for line in symbols.splitlines():
        fields = line.split()
        if fields:
            symbol = fields[-1].removeprefix("_") if darwin else fields[-1]
            if symbol.startswith("lean_") or "U" in fields[:-1]:
                native.add(symbol)
    inventory = objdir / "kernel-native-symbols.txt"
    inventory.write_text("\n".join(sorted(native)) + "\n", encoding="utf-8")
    print(f"{binary.name} linked {', '.join(sorted(members | archives))}", flush=True)
    print(f"{binary.name} native ABI and system imports: {len(native)} symbols in {inventory.name}", flush=True)


if __name__ == "__main__":
    # The kernel installer also calls this file by absolute path from engine/kernel.
    if not __package__:
        sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    if sys.argv[1] == "--foundation":
        pin = Path(__file__).with_name("foundation.sha256").read_text().strip()
        with Path(sys.argv[2]).open("rb") as source:
            if hashlib.file_digest(source, "sha256").hexdigest() != pin:
                sys.exit("installed foundation SHA-256 differs from the pin")
        sys.exit(0)
    if sys.argv[1] == "--registry":
        pin = Path(__file__).with_name("registry.sha256").read_text().strip()
        with Path(sys.argv[2]).open("rb") as source:
            if hashlib.file_digest(source, "sha256").hexdigest() != pin:
                sys.exit("installed registry SHA-256 differs from the pin")
        sys.exit(0)
    if sys.argv[1] == "--agua":
        try:
            verify_agua(Path(sys.argv[2]), platform.system())
        except ValueError as error:
            sys.exit(str(error))
        sys.exit(0)
    audit(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
