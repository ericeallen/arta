"""Build and audit the trusted Lake target in isolation from its host workspace."""

from __future__ import annotations

from collections.abc import Collection, Iterable, Iterator, Mapping
import contextlib
from dataclasses import dataclass
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import secrets
import shutil
import subprocess
import sys
import time

from engine.closer import limits as frame_limits
from engine.gate import (build_compiler, enter_portable, gated_environment, in_slot, qualification_environment,
                         run_supervised, slot_lean_processes, unslotted)
from engine.kernel.check_link import INSPECT_SECONDS, RUNTIME, check_inputs, output
from engine.runtime import objects
from engine.runtime.constructions import audit as audit_constructions
from engine.runtime.objects import COMPILE_SECONDS
from engine.runtime.traversals import audit as audit_traversals

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / ".cache/arta-runtime"
# The directories builds make in OUTPUT: each build's private directory, whose lock the build holds
# while it runs, so that a build can tell one whose build was killed; the name it has for the moment
# before it is locked; and a TemporaryDirectory that a build before these names left, which has no
# lock. Neither of the last two says whether its build runs, so each goes when a day old.
BUILD_DIRECTORY = re.compile(r"build-[0-9a-f]{16}")
STAGING_DIRECTORY = re.compile(r"\.new-[0-9a-f]{16}")
UNLOCKED_DIRECTORY = re.compile(r"tmp[a-z0-9_]{8}")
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
        "engine/runtime/traversals.py", "engine/runtime/constructions.py",
        "engine/runtime/lakefile.lean", "engine/runtime/lake-manifest.json",
        "engine/runtime/SourceAudit.lean", "engine/runtime/ArtaSealRegistry.lean",
        "engine/runtime/ChoiceAudit.lean", "engine/runtime/TraversalAudit.lean",
        "engine/runtime/EagerFinAudit.lean",
        "engine/runtime/ConstructionAudit.lean",
        "engine/runtime/FinalRecordSchema.lean", "engine/runtime/launch.c",
        "engine/runtime/book.json",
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
# The command's kernel stage stops the kernel child it supervises when the command is interrupted.
PROCESS_IMPORTS: dict[str, frozenset[str]] = {"ArtaEngine.Check.Kernel": frozenset({"Std.Async.Signal"})}


def permitted_toolchain(module: str) -> frozenset[str]:
    """The toolchain modules that a trusted module outside the reader may import directly."""
    return CORE | KERNEL_IMPORTS.get(module, frozenset()) | PROCESS_IMPORTS.get(module, frozenset())
LOADER = re.compile(r"importModules|(?:read|load)ModuleData|loadDynlib|loadPlugin|evalConst|"
                    r"lean_(?:load_dynlib|load_plugin|eval_const)")
# Compare the compiler, metaprogramming and external-package startup named by RC4.
# Lean also emits an ordinary module wrapper for every Arta module.
STARTUP = re.compile(r"initialize_(?:Lean(?:_(?:Elab|Meta|Compiler)(?:_.*)?)?|(?:Lake|Mathlib|Compass)(?:_.*)?)")
DECLARED_INIT = re.compile(r"l_.*_initFn(?:_.*)?")
INPUT_FREE = "import Lean.Expr\n\ndef main : IO Unit := pure ()\n"
OWNERSHIP_RSS_BUDGET_BYTES = 1 << 30
# Each whole-program audit may read the IR of every trusted module.
AUDIT_SECONDS = 30 * 60
# The fixed-environment launcher is a single C translation unit.
CC_SECONDS = 5 * 60
# The public command's entry module: it alone is compiled with the launcher's entry name.
DRIVER = "ArtaEngine.Main"


def symbols(file: Path, env: dict[str, str]) -> set[str]:
    names = {fields[0].removeprefix("_") for row in output(["nm", "-P", file], env, timeout=30).splitlines()
             if len(fields := row.split()) >= 2 and fields[1] in {"t", "T"}}
    if not names:
        raise ValueError(f"nm found no defined text symbols in {file}")
    return names


def compare_startup(baseline: set[str], actual: set[str]) -> None:
    if baseline != actual:
        raise ValueError(f"startup mismatch: added={sorted(actual - baseline)}, removed={sorted(baseline - actual)}")


def compile_commands(source: Path, root: Path, dest: Path, prefix: Path,
                     *, reader_module: bool = False, driver: bool = False) -> tuple[objects.Command, objects.Command]:
    obj, c = dest.with_suffix(".o"), dest.with_suffix(".c")
    implicit = "true" if reader_module else "false"
    # The launcher's main fixes the environment, then enters the driver's Lean main under this name.
    entry = ("-Dmain=arta_lean_main",) if driver else ()
    return ((prefix / "bin/lean", "-R", root, "-DwarningAsError=true", f"-DautoImplicit={implicit}",
             f"-DrelaxedAutoImplicit={implicit}", "-o", dest.with_suffix(".olean"), "-c", c, source),
            (prefix / "bin/leanc", "-O2", *entry, "-c", c, "-o", obj))


def compile_object(source: Path, root: Path, dest: Path, prefix: Path, env: dict[str, str],
                   *, reader_module: bool = False) -> Path:
    for command in compile_commands(source, root, dest, prefix, reader_module=reader_module):
        run_supervised(command, env=env, timeout=COMPILE_SECONDS, check=True)
    return dest.with_suffix(".o")


def stored_object(store: objects.Store, source: Path, root: Path, dest: Path, prefix: Path,
                  imports: Mapping[str, str], *, reader_module: bool = False) -> objects.Compiled:
    """compile_object through the object store, which replays the compiler's messages."""
    module = ".".join(dest.relative_to(store.work).with_suffix("").parts)
    commands = compile_commands(source, root, dest, prefix, reader_module=reader_module,
                                driver=module == DRIVER)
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
    run_supervised([prefix / "bin/leanc", *objects, "-linitialize_minimal", f"-Wl,{flag},{link_map}",
                    "-o", binary], env=env, timeout=COMPILE_SECONDS, check=True)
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


def import_closure(root: Path, graph: Mapping[Path, frozenset[Path]]) -> frozenset[Path]:
    """`root` and every local module it imports, directly or not, by `module_order`'s graph."""
    reached: set[Path] = set()
    pending = [root]
    while pending:
        path = pending.pop()
        if path not in reached:
            reached.add(path)
            pending.extend(graph[path])
    return frozenset(reached)


def census_gaps(linked: Iterable[Path], census: Collection[str]) -> list[str]:
    """The linked modules, by name, that the traversal census does not read."""
    return sorted(name for name in (".".join(path.parts) for path in linked) if name not in census)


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
    run_supervised([prefix / "bin/lean", "-DwarningAsError=true", "--run",
                    INPUTS.at(source_root, "engine/runtime/SourceAudit.lean"),
                    *(arg for module, path in zip(modules, paths, strict=True)
                      for arg in (module, sources / path.with_suffix(".lean")))],
                   env=env, timeout=AUDIT_SECONDS, check=True)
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
        parsed = run_supervised([prefix / "bin/lean", "--deps", source], env=env, timeout=INSPECT_SECONDS,
                                text=True, capture_output=True)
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
    require_pinned(output([prefix / "bin/lean", "--githash"], env), "trusted runtime")
    return pin, prefix, env


def require_pinned(githash: str, build: str) -> None:
    """Refuse a compiler other than the pinned Lean, by the commit its `lean --githash` printed."""
    if githash.strip() != GITHASH:
        raise ValueError(f"{build} requires the pinned Lean 4.36.0-rc1 compiler")


def compiler_environment(env: Mapping[str, str]) -> dict[str, str]:
    """Stored modules use absolute Lean tools, never the gate or the C launcher compiler.
    Keep their environment and object keys independent of the slot, run and caller's PATH."""
    result = unslotted(env)
    for key in qualification_environment(env):
        result.pop(key)
    return {**result, "PATH": os.defpath}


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


def modified_sources(root: Path, env: dict[str, str]) -> bool:
    """Whether the checkout at `root` differs from its HEAD in a declared input: a tracked input edited,
    added or deleted, or a file under the declared inputs that git does not track. The files present are
    found as the build finds them (`Inputs.tree_files`), not by git status, so that no setting or ignore
    rule in the user's git, such as status.showUntrackedFiles, the global excludes file, core.excludesFile,
    .git/info/exclude or a .gitignore, can hide one. Git reports only the tracked inputs' changes."""
    declared = sorted(INPUTS.files | INPUTS.trees)
    tracked = set(output(["git", "-C", root, "ls-files", "-z", "--", *declared], env).split("\0"))
    present = {name for name in INPUTS.files if (root / name).is_file()}
    present.update(rel.as_posix() for tree in INPUTS.trees if (root / tree).is_dir()
                   for rel in INPUTS.tree_files(root, Path(tree)))
    return bool(present - tracked) or bool(output(["git", "-C", root, "status", "--porcelain",
                                                   "--untracked-files=no", "--", *declared], env).strip())


def measure_ownership(report: str, command: list[str]) -> None:
    """Run in the supervised group. Only the audit's parent can collect its individual peak RSS."""
    with subprocess.Popen(command) as audit:
        _, status, usage = os.wait4(audit.pid, 0)
        audit.returncode = os.waitstatus_to_exitcode(status)
    Path(report).write_text(json.dumps([audit.returncode, usage.ru_maxrss]))


def audit_ownership(prefix: Path, order: tuple[Path, ...], env: dict[str, str], work: Path) -> None:
    command: list[str | Path] = [prefix / "bin/lean", "-DwarningAsError=true", "--run",
                                 INPUTS.at(ROOT, "ArtaEngine/Core/Ownership.lean.in"),
                                 *(".".join(p.parts) for p in order)]
    # A separate file in this build's private directory keeps both of Lean's output streams intact.
    report = work / "ownership-usage.json"
    run_supervised([sys.executable, "-B", "-c", "import sys; from engine.runtime.build import measure_ownership; "
                    "measure_ownership(sys.argv[1], sys.argv[2:])", report, *command],
                   cwd=ROOT, env=env, timeout=AUDIT_SECONDS, check=True)
    reading: object = json.loads(report.read_bytes())
    match reading:
        case [int(code), int(rss)] if type(code) is int and type(rss) is int:
            if code:
                raise subprocess.CalledProcessError(code, command)
        case _:
            raise ValueError("Core ownership audit: invalid wait4 result")
    if rss <= 0:
        raise ValueError("Core ownership audit: kernel did not report peak RSS")
    peak = rss if sys.platform == "darwin" else rss * 1024
    measurement = f"Core ownership audit: peak RSS {peak} bytes"
    if peak > OWNERSHIP_RSS_BUDGET_BYTES:
        raise ValueError(f"{measurement} exceeds the budget of {OWNERSHIP_RSS_BUDGET_BYTES} bytes")
    print(f"{measurement} (budget {OWNERSHIP_RSS_BUDGET_BYTES} bytes)", flush=True)


@contextlib.contextmanager
def build_directory(output: Path) -> Iterator[Path]:
    """A private directory in `output` for one build, removed when the block ends, after first
    removing every directory that a killed build left there. The directory's lock, held until it is
    removed, says that its build runs; a build that dies releases it, however it dies."""
    sweep(output)
    name = secrets.token_hex(8)
    staging = output / f".new-{name}"
    staging.mkdir(mode=0o700)
    with objects.locked(staging, fcntl.LOCK_EX | fcntl.LOCK_NB) as held:
        if not held:
            raise ValueError(f"another build holds {staging}, which this build just made")
        directory = output / f"build-{name}"
        try:
            staging.rename(directory)  # the lock belongs to the open directory, so it moves with it
        except OSError:
            removed(staging)  # while the lock is held, as for a build directory
            raise
        try:
            yield directory
        finally:
            removed(directory)  # while the lock is held, so that no other build's sweep takes it too


def sweep(output: Path) -> None:
    """Remove what killed builds left in `output`: each build directory whose lock no build holds,
    and, once a day old, each directory still being made and each that a build from before build
    directories left. It follows no link."""
    stale = time.time() - objects.STALE_SECONDS
    for path in output.iterdir():
        with contextlib.suppress(FileNotFoundError):  # another build's sweep removed it first
            if path.is_symlink() or not path.is_dir():
                continue
            day_old = path.lstat().st_mtime < stale
            if BUILD_DIRECTORY.fullmatch(path.name) or (STAGING_DIRECTORY.fullmatch(path.name) and day_old):
                with objects.locked(path, fcntl.LOCK_EX | fcntl.LOCK_NB) as abandoned:
                    if abandoned:
                        removed(path)
            elif UNLOCKED_DIRECTORY.fullmatch(path.name) and day_old:
                removed(path)


def removed(directory: Path) -> None:
    """Remove a build's directory, following no link. One that cannot be removed is named and left
    to the next build's sweep: removing it is never what fails a build."""
    try:
        shutil.rmtree(directory)
    except FileNotFoundError:
        pass
    except OSError as error:
        print(f"Could not remove {directory} ({error}); the next build removes it", flush=True)


@contextlib.contextmanager
def pruned(store: objects.Store, since: float) -> Iterator[None]:
    """Prune the store when the block ends, however it ends. Pruning is maintenance: a full disk or
    other OSError while pruning is printed and left to the next build's prune, so it fails no build
    that succeeded, and nothing a prune raises replaces the failure that ended a build."""
    try:
        yield
    except BaseException:
        try:
            store.prune(since)
        except Exception as error:
            print(f"Object store not pruned ({error})", flush=True)
        raise
    try:
        store.prune(since)
    except OSError as error:
        print(f"Object store not pruned ({error}); the next build prunes it", flush=True)


def build(modules: list[str]) -> None:
    from engine.reader import trust as reader

    compiler = build_compiler(os.environ)
    INPUTS.check(ROOT)
    # Lean reads the closer frame limits through their rendering; build none from a stale one.
    if stale := frame_limits.check(INPUTS.at(ROOT, frame_limits.TABLE), INPUTS.at(ROOT, frame_limits.LEAN)):
        raise ValueError(stale)
    reuse_file = reuse_record()
    pin, prefix, env = toolchain()
    dest = OUTPUT
    dest.mkdir(parents=True, exist_ok=True)
    started = time.time()
    with contextlib.ExitStack() as ending, build_directory(dest) as scratch:
        work = Path(scratch).resolve()
        env["LEAN_PATH"] = str(work)
        # Both checks import this build-only policy with the same pinned Lean as their inputs.
        registry = INPUTS.at(ROOT, "engine/runtime/ArtaSealRegistry.lean")
        run_supervised([prefix / "bin/lean", "-R", registry.parent, "-DwarningAsError=true",
                        "-o", work / "ArtaSealRegistry.olean", registry],
                       env=env, timeout=COMPILE_SECONDS, check=True)
        order, graph, audited = module_order(modules, ROOT, work, prefix, env)
        # The command links only the modules it imports; until it lands, the probe links every module.
        imported = import_closure(Path(*DRIVER.split(".")), graph) if DRIVER in modules else frozenset(order)
        # The traversal census reads every module this build compiles, the reader's included, from
        # this one list: a change that narrowed it, or linked a module it does not hold, stops here.
        census = modules
        if skipped := census_gaps(imported, census):
            raise ValueError(f"the traversal census skips linked modules: {', '.join(skipped)}")
        sources = work / "source"
        # The store keeps only the audited modules: the probe programs below compile every time.
        store = objects.open_store(objects.Compiler(GITHASH, platform.system(), platform.machine(), prefix),
                                   work, compiler_environment(env), audited)
        # After the directory is removed, since a failing build stored what it compiled first.
        ending.enter_context(pruned(store, started))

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
            obj = work / path.with_suffix(".o")
            undefined = output(["nm", "-u", obj], env, timeout=30)
            if module in reader.LIBRARY:
                reader.check_symbols(module, undefined)
            # Every trusted module, the engine's as well as the reader's: Selections.get is an engine definition.
            reader.check_eager_fin_symbols(module, output(["nm", "-P", obj], env))
            if bad := LOADER.search(undefined):
                raise ValueError(f"{path}: generated object calls a loader or evaluator: {bad[0]}")

        compiled = objects.compile_in_order(order, graph, compile_module, slot_lean_processes(env), check_module)
        reused = sum(c.reused for c in compiled.values())
        print(f"{reused} of {len(order)} modules reused from the object store"
              + (" (fresh build: every module compiled and compared)" if store.fresh else ""), flush=True)
        linked = [work / path.with_suffix(".o") for path in order]

        # Diagnose an unlisted export at its definition before auditing its clients.
        audit_ownership(prefix, order, env, work)
        run_supervised([prefix / "bin/lean", "--run", INPUTS.at(ROOT, "engine/runtime/ChoiceAudit.lean"), *modules],
                       env=env, timeout=AUDIT_SECONDS, check=True)
        # The object check sees each module's own calls; the IR audit follows them into library code.
        audit = run_supervised(reader.eager_fin_ir_command(prefix / "bin/lean", modules),
                               env=env, timeout=AUDIT_SECONDS, text=True, capture_output=True)
        print(reader.check_eager_fin_ir(audit), flush=True)
        audit_traversals(prefix, INPUTS.at(ROOT, "engine/runtime/TraversalAudit.lean"), census, env,
                         timeout=AUDIT_SECONDS)
        audit_constructions(prefix, INPUTS.at(ROOT, "engine/runtime/ConstructionAudit.lean"), modules, env)
        control = work / "InputFree.lean"
        control.write_text(INPUT_FREE)
        baseline = link(work / "input-free", [compile_replayed(store, control, work, prefix, {})], prefix, env)
        if DRIVER in modules:
            # The command links only the modules it imports. Both platforms' linkers drop the code
            # of any other module (leanc passes --gc-sections on Linux, -dead_strip on macOS), and
            # lld's map, unlike ld64's, then omits that object, so the audit would report it
            # missing on Linux.
            linked = [work / path.with_suffix(".o") for path in order if path in imported]
            binary = work / "arta"
            # A launcher that cannot fix the environment prints the startup record itself.
            run_supervised([prefix / "bin/lean", "-DwarningAsError=true", "--run",
                            INPUTS.at(ROOT, "engine/runtime/FinalRecordSchema.lean"), "--startup-header",
                            work / "arta_startup_record.h"], env=env, timeout=AUDIT_SECONDS, check=True)
            entry = work / "fixed-environment.o"
            run_supervised([compiler.path, "-O2", "-Wall", "-Werror", "-I", work, "-c",
                            INPUTS.at(ROOT, "engine/runtime/launch.c"), "-o", entry],
                           env={**env, **compiler.settings}, timeout=CC_SECONDS, check=True)
            linked.append(entry)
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
        if binary.name == "arta":
            # The command compares itself with this stamp before it checks anything. Its sources are
            # every declared input, so an edit to any file the build reads marks it.
            stamp = {"revision": output(["git", "-C", ROOT, "rev-parse", "HEAD"], env).strip(),
                     "modifiedSources": modified_sources(ROOT, env),
                     "executionProfile": profile, "sha256": hashlib.sha256(binary.read_bytes()).hexdigest()}
            installed = work / "reader-build.json"
            installed.write_text(json.dumps(stamp) + "\n")
            installed.replace(dest / installed.name)
            manifest = work / "book.json"
            shutil.copyfile(INPUTS.at(ROOT, "engine/runtime/book.json"), manifest)
            manifest.replace(dest / manifest.name)
        binary.replace(dest / binary.name)
        print(f"{len(order)} trusted modules, {len(actual)} startup symbols, SHA-256 {digest}", flush=True)


if __name__ == "__main__":
    enter_portable([sys.executable, "-m", "engine.runtime.build", *sys.argv[1:]])
    try:
        build(sys.argv[1:])
    except objects.FAILURES as error:
        sys.exit("\n".join([str(error), *getattr(error, "__notes__", [])]))
