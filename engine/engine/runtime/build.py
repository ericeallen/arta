"""Build and audit the trusted Lake target in isolation from its host workspace."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from engine.closer import limits as frame_limits
from engine.gate import enter_portable, gated_environment, in_slot, slot_lean_processes, unslotted
from engine.kernel.check_link import RUNTIME, check_inputs
from engine.runtime import objects
from engine.runtime.traversals import audit as audit_traversals

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / ".cache/arta-runtime"
CACHE_DIRS = frozenset({".lake", "__pycache__"})


@dataclass(frozen=True)
class Inputs:
    """Repository files and source trees that the trusted build may read."""

    files: frozenset[str]
    trees: frozenset[str]

    def at(self, root: Path, rel: str | Path) -> Path:
        name = Path(rel)
        path = root / name
        in_tree = any(part.as_posix() in self.trees for part in (name, *name.parents))
        if (name.is_absolute() or ".." in name.parts or not CACHE_DIRS.isdisjoint(name.parts)
                or (str(name) not in self.files and not in_tree)
                or path.resolve() != root.resolve() / name):
            raise ValueError(f"undeclared runtime input: {rel}")
        return path

    def tree_files(self, root: Path, tree: Path) -> Iterator[Path]:
        for child in self.at(root, tree).iterdir():
            if child.name in CACHE_DIRS:
                continue
            rel = tree / child.name
            if self.at(root, rel).is_dir():
                yield from self.tree_files(root, rel)
            else:
                yield rel

    def copy_to(self, root: Path, dest: Path) -> None:
        """Construct the private build from the same inputs, including every platform's pins."""
        paths = {Path(name) for name in self.files}
        for tree in self.trees:
            paths.update(self.tree_files(root, Path(tree)))
        for rel in sorted(paths):
            (dest / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(self.at(root, rel), dest / rel)

    def check(self, root: Path) -> None:
        for name in sorted(self.files):
            if not self.at(root, name).is_file():
                raise FileNotFoundError(f"missing runtime input file: {name}")
        for tree in sorted(self.trees):
            if not self.at(root, tree).is_dir():
                raise FileNotFoundError(f"missing runtime input tree: {tree}")
        # Only namespaces enclosing a declared module may have no source file.
        packages = {p for name in self.files if name.endswith(".py") for p in Path(name).parents}
        for name, module in sys.modules.copy().items():
            if name != "engine" and not name.startswith("engine."):
                continue
            spec = getattr(module, "__spec__", None)
            rel = Path(*name.split("."))
            if spec is not None and spec.origin is None and spec.submodule_search_locations is not None:
                if rel in packages and {Path(p).resolve() for p in spec.submodule_search_locations} == {root / rel}:
                    continue
            file = getattr(module, "__file__", None)
            if not file or not any(str(p) in self.files and self.at(root, p) == Path(file).resolve()
                                   for p in (rel.with_suffix(".py"), rel / "__init__.py")):
                raise ValueError(f"undeclared runtime module: {name} ({file})")


INPUTS = Inputs(
    files=frozenset({
        "lean-toolchain", "engine/gate.py", "engine/slot_identity.c", "engine/kernel/exec.c",
        "engine/kernel/check_link.py",
        "engine/closer/limits.py", "engine/closer/sandbox/frame_limits.h",
        "engine/kernel/linux-aarch64.sha256", "engine/kernel/linux-x86_64.sha256",
        "engine/reader/trust.py", "engine/runtime/build.py", "engine/runtime/objects.py",
        "engine/runtime/traversals.py",
        "engine/runtime/lakefile.lean", "engine/runtime/lake-manifest.json",
        "engine/runtime/SourceAudit.lean", "engine/runtime/ArtaSealRegistry.lean",
        "engine/runtime/ChoiceAudit.lean", "engine/runtime/TraversalAudit.lean",
    }),
    trees=frozenset({"ArtaEngine", "engine/reader"}),
)

# Toolchain modules that any trusted module outside the reader may import.
CORE = frozenset({"Init", "Lean.Data.Json.FromToJson", "Lean.Data.Json.Parser", "Lean.Data.NameMap"})
# The kernel's declarations and environment belong to the adapter. Every other
# row is a legacy module that still imports one of them; its port onto the core deletes the row.
# No module may import Lean.ReducibilityAttrs once Outcome's row is gone.
KERNEL_IMPORTS: dict[str, frozenset[str]] = {
    "ArtaEngine.Core.KernelQuery": frozenset({"Lean.Environment", "Lean.Util.CollectLevelParams"}),
    "ArtaEngine.Core.Adapter": frozenset({"Lean.Declaration", "Lean.Environment"}),
    "ArtaEngine.Modules.ChapterReading": frozenset({"Lean.Declaration"}),
    "ArtaEngine.Structural": frozenset({"Lean.Environment"}),
}


def permitted_toolchain(module: str) -> frozenset[str]:
    """The toolchain modules that a trusted module outside the reader may import directly."""
    return CORE | KERNEL_IMPORTS.get(module, frozenset())
LOADER = re.compile(r"importModules|(?:read|load)ModuleData|loadDynlib|loadPlugin|evalConst|"
                    r"lean_(?:load_dynlib|load_plugin|eval_const)")
# Compare the compiler, metaprogramming and external-package startup named by RC4.
# Lean also emits an ordinary module wrapper for every Arta module.
STARTUP = re.compile(r"initialize_(?:Lean(?:_(?:Elab|Meta|Compiler)(?:_.*)?)?|(?:Lake|Mathlib|Compass)(?:_.*)?)")
DECLARED_INIT = re.compile(r"l_.*_initFn(?:_.*)?")
INPUT_FREE = "import Lean.Expr\n\ndef main : IO Unit := pure ()\n"
OWNERSHIP_RSS_BUDGET_BYTES = 1 << 30


def output(args: list[str | Path], env: dict[str, str]) -> str:
    return subprocess.check_output(args, env=env, text=True)


def symbols(file: Path, env: dict[str, str]) -> set[str]:
    names = {fields[0].removeprefix("_") for row in output(["nm", "-P", file], env).splitlines()
             if len(fields := row.split()) >= 2 and fields[1] in {"t", "T"}}
    if not names:
        raise ValueError(f"nm found no defined text symbols in {file}")
    return names


def compare_startup(baseline: set[str], actual: set[str]) -> None:
    if baseline != actual:
        raise ValueError(f"startup mismatch: added={sorted(actual - baseline)}, removed={sorted(baseline - actual)}")


def compile_commands(source: Path, root: Path, dest: Path, prefix: Path,
                     *, reader_module: bool = False) -> tuple[objects.Command, objects.Command]:
    obj, c = dest.with_suffix(".o"), dest.with_suffix(".c")
    implicit = "true" if reader_module else "false"
    return ((prefix / "bin/lean", "-R", root, "-DwarningAsError=true", f"-DautoImplicit={implicit}",
             f"-DrelaxedAutoImplicit={implicit}", "-o", dest.with_suffix(".olean"), "-c", c, source),
            (prefix / "bin/leanc", "-O2", "-c", c, "-o", obj))


def compile_object(source: Path, root: Path, dest: Path, prefix: Path, env: dict[str, str],
                   *, reader_module: bool = False) -> Path:
    for command in compile_commands(source, root, dest, prefix, reader_module=reader_module):
        subprocess.run(command, env=env, check=True)
    return dest.with_suffix(".o")


def stored_object(store: objects.Store, source: Path, root: Path, dest: Path, prefix: Path,
                  imports: Mapping[str, str], *, reader_module: bool = False) -> objects.Compiled:
    """compile_object through the object store, which replays the compiler's messages."""
    module = ".".join(dest.relative_to(store.work).with_suffix("").parts)
    commands = compile_commands(source, root, dest, prefix, reader_module=reader_module)
    return store.compile(objects.Compilation(module, dest.with_suffix(""), source, commands, imports))


def replay(messages: bytes) -> None:
    sys.stdout.flush()
    sys.stdout.buffer.write(messages)
    sys.stdout.buffer.flush()


def compile_replayed(store: objects.Store, source: Path, root: Path, prefix: Path,
                     imports: Mapping[str, str]) -> Path:
    """Compile one program in the build directory, printing its compiler's messages."""
    try:
        replay(stored_object(store, source, root, source, prefix, imports).messages)
    except subprocess.CalledProcessError as error:
        replay(error.output)
        raise
    return source.with_suffix(".o")


def link(binary: Path, objects: list[Path], prefix: Path, env: dict[str, str]) -> set[str]:
    link_map = binary.with_suffix(".map")
    flag = "-map" if platform.system() == "Darwin" else "-Map"
    subprocess.run([prefix / "bin/leanc", *objects, "-linitialize_minimal", f"-Wl,{flag},{link_map}",
                    "-o", binary], env=env, check=True)
    archives = check_inputs(binary, link_map, prefix, set(objects), RUNTIME,
                            {"libInit.a", "libleanrt.a", "libinitialize_minimal.a"})
    linked = symbols(binary, env)
    if "lean_initialize" not in linked:
        raise ValueError(f"missing Lean startup in {binary}")
    print(f"{binary.name}: {len(objects)} objects; {', '.join(sorted(archives))}", flush=True)
    # An Arta initialization function can be inlined at link time. Inspect the
    # actual map-checked input objects as well as the executable.
    return ({s for s in linked if STARTUP.fullmatch(s)} |
            {s for obj in objects for s in symbols(obj, env) if DECLARED_INIT.fullmatch(s)})


def module_order(modules: list[str], source_root: Path, work: Path, prefix: Path,
                 env: dict[str, str]) -> tuple[tuple[Path, ...], dict[Path, frozenset[Path]], dict[Path, str]]:
    """The modules in a topological order, their local imports, and each source that SourceAudit
    passed with the SHA-256 of the bytes it read: the object store keeps only those (objects.py)."""
    from engine.reader import trust as reader

    if not modules or len(modules) != len(set(modules)):
        raise ValueError("expected a nonempty set of distinct Lake modules")
    if {m for m in modules if m.startswith("ArtaReader.")} != set(reader.LIBRARY):
        raise ValueError("Lake reader modules differ from the reader's effect-free modules")
    if any(m not in reader.LIBRARY and not re.fullmatch(r"ArtaEngine(?:\.[A-Za-z_][A-Za-z_0-9]*)+", m)
           for m in modules):
        raise ValueError(f"unexpected trusted module name in {modules}")
    paths = [Path(*m.split(".")) for m in modules]
    local = {work / p.with_suffix(".olean"): p for p in paths}
    def toolchain_oleans(names: frozenset[str]) -> set[Path]:
        return {prefix.joinpath("lib/lean", *m.split(".")).with_suffix(".olean") for m in names}
    sources = work / "source"
    for path in paths:
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        source = path.with_suffix(".lean")
        (sources / source).parent.mkdir(parents=True, exist_ok=True)
        relative = Path("engine/reader") / source if path.parts[0] == "ArtaReader" else source
        shutil.copyfile(INPUTS.at(source_root, relative), sources / source)
    # SourceAudit.lean enforces the trusted token rules on every module, reader modules included,
    # before any dependency is resolved.
    subprocess.run([prefix / "bin/lean", "-DwarningAsError=true", "--run",
                    INPUTS.at(source_root, "engine/runtime/SourceAudit.lean"),
                    *(arg for module, path in zip(modules, paths, strict=True)
                      for arg in (module, sources / path.with_suffix(".lean")))], env=env, check=True)
    audited = {source: objects.sha256(source.read_bytes())
               for source in (sources / p.with_suffix(".lean") for p in paths)}
    graph: dict[Path, frozenset[Path]] = {}
    for path in paths:
        source = sources / path.with_suffix(".lean")
        module = ".".join(path.parts)
        if module in reader.LIBRARY:
            reader.check_source(module, source.read_text())
            allowed = reader.allowed_dependencies(module, prefix, work)
        else:
            allowed = toolchain_oleans(permitted_toolchain(module)) | local.keys()
        # --deps parses the actual import header, including multiline imports and
        # implicit Init. An empty build directory rules out stale local oleans.
        parsed = subprocess.run([prefix / "bin/lean", "--deps", source], env=env, text=True, capture_output=True)
        if parsed.returncode:
            raise ValueError(f"{path}: cannot resolve trusted imports: {(parsed.stderr or parsed.stdout).strip()}")
        deps = {Path(line).resolve() for line in parsed.stdout.splitlines()}
        extra = deps - allowed
        if not deps or extra:
            raise ValueError(f"{path}: unapproved dependencies: {sorted(map(str, extra)) if deps else 'empty'}")
        graph[path] = frozenset(local[d] for d in deps & local.keys())
    # The sorter breaks ties by insertion order. Neither Lake's enumeration nor a hash seed
    # should choose the order in which independent modules are reported and linked.
    ordered_imports = {path: sorted(graph[path]) for path in sorted(graph)}
    return tuple(TopologicalSorter(ordered_imports).static_order()), graph, audited


GITHASH = "c9afcddf514a6772bd4d649f7cfc04eff0b9f15e"


def toolchain() -> tuple[str, Path, dict[str, str]]:
    if not in_slot():
        raise ValueError("build the trusted runtime through the Arta Lean gate")
    pin = INPUTS.at(ROOT, "lean-toolchain").read_text().strip()
    env = gated_environment(ELAN_TOOLCHAIN=pin)
    prefix = Path(output(["lean", "--print-prefix"], env).strip()).resolve()
    if output([prefix / "bin/lean", "--githash"], env).strip() != GITHASH:
        raise ValueError("trusted runtime requires the pinned Lean 4.36.0-rc1 compiler")
    return pin, prefix, env


def compiler_environment(env: Mapping[str, str]) -> dict[str, str]:
    """The environment of the compilers whose objects are stored, which is part of every object's
    key: the build's own, without two things that differ between builds of the same sources. The
    gate slot: the compilers run by absolute path and call no gate, and a key that named the slot
    would give each slot a store of its own, which a fresh build in another slot never compares.
    And the caller's PATH (`lake build` and `lake env` differ), replaced by a fixed one."""
    return {**unslotted(env), "PATH": os.defpath}


# A file to which the build appends the name of each module it takes from the object store, as it
# reports the module, for a recording that must know what the build reused
# (validation/arta-engine/runtime/sealed_differential.py). The progress lines say the same, but in
# the output, where a compiler message can quote one.
REUSE_RECORD = "ARTA_RUNTIME_REUSE_RECORD"


def reuse_record() -> Path | None:
    """The file REUSE_RECORD names, or None where it is unset or empty."""
    # Read by its literal name, as objects.open_store reads the store's (tests/test_gate_environment.py).
    value = os.environ.get("ARTA_RUNTIME_REUSE_RECORD", "")
    if value and not Path(value).is_absolute():
        raise ValueError(f"{REUSE_RECORD} must be an absolute path, not {value!r}")
    return Path(value) if value else None


def report_module(path: Path, result: objects.Compiled | objects.Failure, reuse_file: Path | None) -> None:
    """Print the progress line of one module, as the build reports its modules in order. A module taken
    from the object store also goes to `reuse_file`, where no compiler message reaches."""
    reused = isinstance(result, objects.Compiled) and result.reused
    if reused and reuse_file is not None:
        with reuse_file.open("a") as stream:
            stream.write(".".join(path.parts) + "\n")
    print(f"Checking {path}" + (" (stored objects)" if reused else ""), flush=True)


def audit_ownership(prefix: Path, order: tuple[Path, ...], env: dict[str, str]) -> None:
    command: list[str | Path] = [prefix / "bin/lean", "-DwarningAsError=true", "--run",
                                 INPUTS.at(ROOT, "ArtaEngine/Core/Ownership.lean.in"),
                                 *(".".join(p.parts) for p in order)]
    # wait4 reaps just this Lean process. Earlier compilers and linkers have their own peaks.
    with subprocess.Popen(command, env=env) as audit:
        _, status, usage = os.wait4(audit.pid, 0)
        audit.returncode = os.waitstatus_to_exitcode(status)
        if audit.returncode:
            raise subprocess.CalledProcessError(audit.returncode, command)
    peak = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
    if peak <= 0:
        raise ValueError("Core ownership audit: kernel did not report peak RSS")
    measurement = f"Core ownership audit: peak RSS {peak} bytes"
    if peak > OWNERSHIP_RSS_BUDGET_BYTES:
        raise ValueError(f"{measurement} exceeds the budget of {OWNERSHIP_RSS_BUDGET_BYTES} bytes")
    print(f"{measurement} (budget {OWNERSHIP_RSS_BUDGET_BYTES} bytes)", flush=True)


def build(modules: list[str]) -> None:
    from engine.reader import trust as reader

    INPUTS.check(ROOT)
    # Lean reads the closer frame limits through their rendering; build none from a stale one.
    if stale := frame_limits.check(INPUTS.at(ROOT, frame_limits.TABLE), INPUTS.at(ROOT, frame_limits.LEAN)):
        raise ValueError(stale)
    reuse_file = reuse_record()
    pin, prefix, env = toolchain()
    dest = OUTPUT
    dest.mkdir(parents=True, exist_ok=True)
    started = time.time()
    with TemporaryDirectory(dir=dest) as scratch:
        work = Path(scratch).resolve()
        env["LEAN_PATH"] = str(work)
        # Both checks import this build-only policy with the same pinned Lean as their inputs.
        registry = INPUTS.at(ROOT, "engine/runtime/ArtaSealRegistry.lean")
        subprocess.run([prefix / "bin/lean", "-R", registry.parent, "-DwarningAsError=true",
                        "-o", work / "ArtaSealRegistry.olean", registry], env=env, check=True)
        order, graph, audited = module_order(modules, ROOT, work, prefix, env)
        sources = work / "source"
        # The store keeps only the audited modules: the probe programs below compile every time.
        store = objects.open_store(objects.Compiler(GITHASH, platform.system(), platform.machine(), prefix),
                                   work, compiler_environment(env), audited)

        def compile_module(path: Path, imported: Mapping[Path, objects.Compiled]) -> objects.Compiled:
            return stored_object(store, sources / path.with_suffix(".lean"), sources, work / path, prefix,
                                 {".".join(p.parts): c.digest for p, c in imported.items()},
                                 reader_module=".".join(path.parts) in reader.LIBRARY)

        def check_module(path: Path, result: objects.Compiled | objects.Failure) -> None:
            report_module(path, result, reuse_file)
            if isinstance(result, subprocess.CalledProcessError):
                replay(result.output)
            if not isinstance(result, objects.Compiled):
                return  # compile_in_order raises the failure, and main prints it
            replay(result.messages)
            module = ".".join(path.parts)
            undefined = output(["nm", "-u", work / path.with_suffix(".o")], env)
            if module in reader.LIBRARY:
                reader.check_symbols(module, undefined)
            if bad := LOADER.search(undefined):
                raise ValueError(f"{path}: generated object calls a loader or evaluator: {bad[0]}")

        compiled = objects.compile_in_order(order, graph, compile_module, slot_lean_processes(env), check_module)
        reused = sum(c.reused for c in compiled.values())
        print(f"{reused} of {len(order)} modules reused from the object store"
              + (" (fresh build: every module compiled and compared)" if store.fresh else ""), flush=True)
        linked = [work / path.with_suffix(".o") for path in order]

        # Diagnose an unlisted export at its definition before auditing its clients.
        audit_ownership(prefix, order, env)
        subprocess.run([prefix / "bin/lean", "--run", INPUTS.at(ROOT, "engine/runtime/ChoiceAudit.lean"), *modules],
                       env=env, check=True)
        audit_traversals(prefix, INPUTS.at(ROOT, "engine/runtime/TraversalAudit.lean"),
                         [m for m in modules if m.startswith("ArtaEngine.")], env)
        control = work / "InputFree.lean"
        control.write_text(INPUT_FREE)
        baseline = link(work / "input-free", [compile_replayed(store, control, work, prefix, {})], prefix, env)
        if "ArtaEngine.Main" in modules:
            binary = work / "arta"
        else:
            # Until the public command lands, initialize every library module.
            driver = work / "RuntimeProbe.lean"
            driver.write_text("".join(f"import {m}\n" for m in modules) +
                              "\ndef main : IO Unit := pure ()\n")
            linked.append(compile_replayed(store, driver, work, prefix,
                                           {".".join(p.parts): c.digest for p, c in compiled.items()}))
            binary = work / "runtime-probe"
        actual = link(binary, linked, prefix, env)
        compare_startup(baseline, actual)
        ordered = sorted(actual)
        digest = hashlib.sha256("".join(s + "\n" for s in ordered).encode()).hexdigest()
        profile = f"{pin.split(':')[-1]}-{platform.system()}-{platform.machine()}-O2-minimal"
        record = work / f"startup-{profile}.json"
        record.write_text(json.dumps({"toolchain": pin, "profile": profile, "symbols": ordered, "sha256": digest},
                                     indent=2) + "\n")
        record.replace(dest / record.name)
        binary.replace(dest / binary.name)
        print(f"{len(order)} trusted modules, {len(actual)} startup symbols, SHA-256 {digest}", flush=True)
    store.prune(started)


if __name__ == "__main__":
    enter_portable([sys.executable, "-m", "engine.runtime.build", *sys.argv[1:]])
    try:
        build(sys.argv[1:])
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
