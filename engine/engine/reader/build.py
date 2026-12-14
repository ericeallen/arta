"""Build the fixed reader from its pinned Lean toolchain and check its trust boundary."""

from __future__ import annotations

import argparse
from collections.abc import Sequence
import hashlib
import json
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Keep the documented script entry point as well as python -m engine.reader.build.
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(ROOT))
from engine.gate import enter_portable, gate_command, gated_environment
from engine.reader import trust
from engine.runtime.build import require_pinned

BUILD = ROOT / ".cache/arta-reader"
DRIVER = HERE.parent / "row-check"
# These are the fixed Lean distribution's static core and runtime archives. The pinned
# runtime initializes its arithmetic, event-loop and SAT libraries even for 'pure ()'.
LEAN_ARCHIVES = {"libinitialize_minimal.a", "libleancpp.a", "libInit.a", "libStd.a", "libLean.a",
                 "libleanrt.a", "libgmp.a", "libuv.a", "libcadical.a"}
DARWIN_SYSTEM = {"/usr/lib/libc++.dylib", "/usr/lib/libSystem.B.dylib"}
STARTUP = re.compile(r"initialize_(?:Lean(?:_(?:Elab|Meta|Compiler)(?:_.*)?)?|(?:Lake|Mathlib|Compass)(?:_.*)?)")
DECLARED_INIT = re.compile(r"l_.*_initFn(?:_.*)?")
INPUT_FREE = "module\npublic import Lean.Expr\npublic section\ndef main : IO Unit := pure ()\n"


def run(args: list[str | Path], env: dict[str, str], *, collect: bool = False,
        timeout: float | None = None) -> str:
    p = subprocess.run(args, cwd=HERE, env=env, text=True, stdout=subprocess.PIPE if collect else None,
                       check=True, timeout=timeout)
    return p.stdout or ""


def initializer_set(binary: Path, objects: set[Path], env: dict[str, str]) -> frozenset[str]:
    def defined_names(path: Path) -> set[str]:
        names = {fields[0].removeprefix("_") for line in run(["nm", "-P", path], env, collect=True, timeout=30).splitlines()
                 if len(fields := line.split()) >= 2 and fields[1] in {"T", "t"}}
        if not names:
            raise ValueError(f"no text symbols in {path}")
        return names

    linked = defined_names(binary)
    if "lean_initialize" not in linked:
        raise ValueError(f"missing Lean runtime startup in {binary}")
    # At -O2 the linker can inline and discard a reader's generated initFn.
    # Inspect the actual Arta link inputs as well as the final runtime symbols.
    return frozenset({n for n in linked if STARTUP.fullmatch(n)} |
                     {n for obj in objects for n in defined_names(obj) if DECLARED_INIT.fullmatch(n)})


def compare_startup(baseline: frozenset[str], actual: frozenset[str]) -> None:
    if actual != baseline:
        raise ValueError(f"startup mismatch: added={sorted(actual - baseline)}, removed={sorted(baseline - actual)}")


def audit_link(binary: Path, link_map: Path, trace: str, sysroot: Path, objects: set[Path],
               env: dict[str, str]) -> frozenset[str]:
    data = link_map.read_text()
    os_name = platform.system()
    runtime_lib = sysroot / "lib"
    if os_name == "Darwin":
        object_table = data.split("# Object files:\n")[1].split("# Sections:")[0]
        inputs = [Path(x.split("(", 1)[0]) for x in re.findall(r"^\[\s*\d+\] (.*)$", object_table, re.M)
                  if x != "linker synthesized"]
        stubs = {runtime_lib / "libc/libc++.dylib", runtime_lib / "libc/libSystem.tbd"}
        dylibs = {line.strip().split(" (")[0] for line in run(["otool", "-L", binary], env, collect=True).splitlines()[1:]}
        if not dylibs <= DARWIN_SYSTEM:
            raise ValueError(f"unapproved dynamic libraries: {dylibs - DARWIN_SYSTEM}")
    elif os_name == "Linux":
        # lld's input and symbol columns are distinct. A symbol may itself contain ":(".
        header, *rows = data.splitlines()
        if header.split() != ["VMA", "LMA", "Size", "Align", "Out", "In", "Symbol"]:
            raise ValueError("unrecognized lld map header")
        out_col, in_col = header.index("Out"), header.index("In")
        inputs = []
        for row in rows:
            if len(row) <= in_col or row[out_col:in_col].strip() or row[in_col].isspace():
                continue
            entry, sep, section = row[in_col:].partition(":(")
            if not sep or not section.endswith(")"):
                raise ValueError(f"unrecognized lld input: {row}")
            if entry != "<internal>":
                member = re.fullmatch(r"(.+\.a)\([^()]+\)", entry)
                inputs.append(Path(member[1] if member else entry))
        # An lld map lists retained sections. An object passed directly to the
        # linker can lose every section to GC. Its load still appears in --trace.
        direct_objects = {Path(line) for line in trace.splitlines() if line.endswith(".o")}
        if not direct_objects:
            raise ValueError("lld reported no directly loaded objects")
        inputs.extend(direct_objects)
        stubs = {p for p in inputs if p.name in {"Scrt1.o", "crt1.o", "crti.o", "crtn.o", "crtbeginS.o", "crtendS.o",
                                                 "clang_rt.crtbegin.o", "clang_rt.crtend.o", "libclang_rt.builtins.a",
                                                 "libc++.a", "libc++abi.a", "libunwind.a", "libc_nonshared.a",
                                                 "libpthread_nonshared.a"} and p.resolve().is_relative_to(runtime_lib)}
        dylibs = set(re.findall(r"\(NEEDED\).*?\[([^\]]+)\]", run(["readelf", "-d", binary], env, collect=True)))
        allowed = {"libc.so.6", "libm.so.6", "libstdc++.so.6", "libc++.so.1", "libgcc_s.so.1",
                   "libc++abi.so.1", "libpthread.so.0", "libdl.so.2", "librt.so.1", "libunwind.so.1"}
        if not dylibs <= allowed:
            raise ValueError(f"unapproved dynamic libraries: {dylibs - allowed}")
    else:
        raise ValueError(f"no linker audit for {os_name}")
    archives = {p.resolve() for p in inputs if p.suffix == ".a" and p not in stubs}
    for p in archives:
        if p.name not in LEAN_ARCHIVES or not p.is_relative_to(runtime_lib):
            raise ValueError(f"unapproved linked archive {p}")
    observed = {p.resolve() for p in inputs} - stubs - archives
    if observed != objects or not any(p.name == "libinitialize_minimal.a" for p in archives):
        raise ValueError(f"unexpected linker inputs: missing={objects - observed}, extra={observed - objects}")
    print(f"Checked {len(objects)} Arta objects; Lean archives {', '.join(sorted(p.name for p in archives))}.", flush=True)
    print(f"Dynamic libraries: {', '.join(sorted(dylibs))}.", flush=True)
    return initializer_set(binary, objects, env)


def build(startup_controls: bool = False) -> None:
    gate = gate_command()
    lean = shutil.which("lean")
    if lean is None:
        raise RuntimeError("lean missing from PATH")
    pin = (ROOT / "lean-toolchain").read_text().strip()
    env = gated_environment(ELAN_TOOLCHAIN=pin, LEAN_PATH=str(BUILD))
    sysroot = Path(run([gate, lean, "--print-prefix"], env, collect=True).strip()).resolve()
    # The record names the pin as its toolchain, so the compiler that runs must be the pin's.
    require_pinned(run([gate, sysroot / "bin/lean", "--githash"], env, collect=True), "the fixed reader")
    def compile_module(src: Path, dst: Path, root: Path, *, core: bool = False) -> Path:
        cc, obj = dst.with_suffix(".c"), dst.with_suffix(".o")
        flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if core else []
        run([gate, sysroot / "bin/lean", "-DwarningAsError=true", *flags, "-R", root, "-o", dst.with_suffix(".olean"),
             "-c", cc, src], env)
        run([sysroot / "bin/leanc", "-O2", "-c", cc, "-o", obj], env)
        return obj

    def check_eager_fin(module: str, dst: Path, obj: Path) -> None:
        trust.check_generated_c(module, dst.with_suffix(".c").read_text())
        trust.check_eager_fin_symbols(module, run(["nm", "-P", obj], env, collect=True))

    def check_eager_fin_ir(modules: tuple[str, ...], built: Path = BUILD) -> str:
        audit = subprocess.run([gate, *trust.eager_fin_ir_command(sysroot / "bin/lean", modules)], cwd=HERE,
                               env={**env, "LEAN_PATH": str(built)}, text=True, capture_output=True)
        return trust.check_eager_fin_ir(audit)

    def link(objects: list[Path], binary: Path, link_map: Path) -> frozenset[str]:
        flags = ([f"-Wl,-Map,{link_map}", "-Wl,--trace"] if platform.system() == "Linux" else [f"-Wl,-map,{link_map}"])
        trace = run([sysroot / "bin/leanc", *objects, "-linitialize_minimal", *flags, "-o", binary], env, collect=True)
        return audit_link(binary, link_map, trace, sysroot, set(objects), env)

    modules = {m: HERE.joinpath(*m.split(".")).with_suffix(".lean") for m in trust.MODULES}
    if set(HERE.rglob("*.lean")) != set(modules.values()):
        raise ValueError("reader source inventory differs from the build")
    driver = {m: DRIVER / (m + ".lean") for m in trust.DRIVER_MODULES}
    if set(DRIVER.rglob("*.lean")) != set(driver.values()):
        raise ValueError("kernel driver source inventory differs from the build")
    # Use the same parsed token and seal checks as the runtime, before resolving dependencies.
    source_audit = HERE.parent / "runtime" / "SourceAudit.lean"
    registry = source_audit.with_name("ArtaSealRegistry.lean")
    BUILD.mkdir(parents=True, exist_ok=True)
    compiler: list[str | Path] = [gate, sysroot / "bin/lean", "-DwarningAsError=true"]
    subprocess.run([*compiler, "-R", registry.parent, "-o", BUILD / "ArtaSealRegistry.olean", registry],
                   cwd=HERE, env=env, check=True, timeout=120)

    def run_source_audit(args: Sequence[str | Path]) -> None:
        result = subprocess.run([*compiler, "--run", source_audit, *args], cwd=HERE, env=env, text=True,
                                capture_output=True, timeout=120)
        if result.returncode:
            raise ValueError(f"source audit exited {result.returncode}: {result.stdout}{result.stderr}")

    def audit_sources(sources: dict[str, Path]) -> None:
        if not sources:
            raise ValueError("empty reader source inventory")
        run_source_audit([arg for pair in sources.items() for arg in pair])
        for name, source in sources.items():
            trust.check_source(name, source.read_text())

    audit_sources(modules | driver)

    if startup_controls:
        try:
            audit_sources({})
        except ValueError as exc:
            if str(exc) != "empty reader source inventory":
                raise
        else:
            raise ValueError("reader admitted an empty source inventory")
        for flags in ([], ["--forbid-import=Foo"]):
            try:
                run_source_audit(flags)
            except ValueError as exc:
                if not str(exc).rstrip().endswith("expected at least one source file"):
                    raise
            else:
                raise ValueError(f"source audit admitted no files with {flags}")
        with TemporaryDirectory(dir=BUILD) as scratch:
            probe = Path(scratch) / "Probe.lean"
            sources = {"ArtaReader.Probe": probe}
            probe.write_text('def run_example := #[0]\ndef vector := #v[1]\ndef text := "#eval! run_meta"\n')
            audit_sources(sources)
            for token, source in [
                ("#eval", "#eval 0"),
                ("#eval!", "set_option pp.all true in\n#eval! 0"),
                ("#check", "#check Nat"),
                ("run_cmd", "run_cmd pure ()"),
                ("run_elab", "run_elab pure ()"),
                ("run_meta", "run_meta pure ()"),
                ("run_tac", "example : True := by\n  run_tac pure ()\n  trivial"),
                ("initialize", "initialize pure ()"),
                ("builtin_initialize", "builtin_initialize pure ()"),
                ("elab", 'elab "probe" : term => pure default'),
                ("macro", 'macro "probe" : term => `(True)'),
                ("syntax", 'syntax "probe" : term'),
                ("init", "@[init makeProbe] opaque probe : Nat"),
                ("implemented_by", "@[implemented_by replacement] def probe := 0"),
                ("readModuleData", "def probe := Lean.readModuleData"),
                ("init", "def init := 0"),
            ]:
                probe.write_text(source + "\n")
                try:
                    audit_sources(sources)
                except ValueError as exc:
                    if not str(exc).rstrip().endswith(f"forbidden source token {token}"):
                        raise
                    print(f"Expected {exc}", flush=True)
                else:
                    raise ValueError(f"source scan admitted {token}")

    def audited_module(m: str, src: Path, root: Path) -> Path:
        dst = BUILD.joinpath(*m.split("."))
        dst.parent.mkdir(parents=True, exist_ok=True)
        print(f"Building {m}", flush=True)
        deps = run([gate, sysroot / "bin/lean", "--deps", src], env, collect=True).splitlines()
        allowed = trust.allowed_dependencies(m, sysroot, BUILD)
        if not deps or not all(Path(dep).resolve() in allowed for dep in deps):
            raise ValueError(f"{m}: unapproved resolved dependencies: {deps}")
        obj = compile_module(src, dst, root)
        check_eager_fin(m, dst, obj)
        # Do not let an IO-capable core API enter the reader through an alternate spelling.
        undefined = run(["nm", "-u", obj], env, collect=True, timeout=30)
        trust.check_symbols(m, undefined)
        return obj

    def core_module(module: str) -> Path:
        relative = Path(*module.split("."))
        dst = BUILD / relative
        dst.parent.mkdir(parents=True, exist_ok=True)
        print(f"Building {module}", flush=True)
        obj = compile_module(ROOT / relative.with_suffix(".lean"), dst, ROOT, core=True)
        check_eager_fin(module, dst, obj)
        return obj

    objects = [core_module(m) if m in trust.READER_CORE_INPUTS else audited_module(m, modules[m], HERE)
               for m in trust.READER_BINARY]
    shared = objects[:-1]  # all but Main's, which READER_BINARY puts last
    # The C and object checks see each module's own calls; the IR audit follows them into library code.
    print(check_eager_fin_ir(trust.READER_BINARY), flush=True)
    binary, link_map = BUILD / "arta-reader.new", BUILD / "reader.map"
    profile = f"{pin.split(':')[-1]}-{platform.system()}-{platform.machine()}-O2-minimal"
    src = BUILD / "InputFree.lean"
    src.write_text(INPUT_FREE)
    baseline = link([compile_module(src, src.with_suffix(""), BUILD)], BUILD / "input-free", BUILD / "input-free.map")
    actual = link(objects, binary, link_map)
    compare_startup(baseline, actual)
    digest = hashlib.sha256("".join(n + "\n" for n in sorted(baseline)).encode()).hexdigest()
    record = {"toolchain": pin, "profile": profile, "symbols": sorted(baseline), "sha256": digest}
    (BUILD / f"startup-{profile}.json").write_text(json.dumps(record, indent=2) + "\n")
    published = ROOT / "validation/arta-engine/reader/startup" / f"{profile}.json"
    if published.exists() and json.loads(published.read_text()) != record:
        raise ValueError(f"input-free startup changed since the recorded build for {profile}")
    print(f"Input-free main and reader share {len(actual)} startup symbols, SHA-256 {digest}.", flush=True)
    if startup_controls:
        with TemporaryDirectory(dir=BUILD) as scratch:
            # Exercise the native-link check independently of the earlier source check.
            probe = Path(scratch) / "Main.lean"
            probe.write_text(modules["Main"].read_text() + "\ninitialize startupProbe : IO.Ref Bool ← IO.mkRef false\n")
            mutated = link([*shared, compile_module(probe, probe.with_suffix(""), probe.parent)],
                           probe.parent / "control", probe.parent / "control.map")
            for before, after in [(baseline, mutated), (mutated, baseline)]:
                try:
                    compare_startup(before, after)
                except ValueError as exc:
                    if not any(DECLARED_INIT.fullmatch(n) for n in before ^ after):
                        raise
                    print(f"Expected {exc}", flush=True)
                else:
                    raise ValueError("link audit missed the changed initializer")
            # Each eager eliminator, compiled from real Lean, is refused by both the C and the object check.
            for name, call in [("FinCasesProbe", "Fin.cases a (fun _ => a) i"),
                               ("FinSuccRecProbe", "Fin.succRec (motive := fun _ _ => Nat) (fun _ => a) (fun _ _ x => x) i"),
                               ("FinSuccRecOnProbe", "Fin.succRecOn i (motive := fun _ _ => Nat) (fun _ => a) (fun _ _ x => x)")]:
                probe = Path(scratch) / f"{name}.lean"
                probe.write_text(f"module\npublic section\ndef probe {{n : Nat}} (a : Nat) (i : Fin (n + 1)) : Nat :=\n"
                                 f"  {call}\n")
                obj = compile_module(probe, probe.with_suffix(""), probe.parent)
                for label, audit, payload in [
                        ("generated C", trust.check_generated_c, probe.with_suffix(".c").read_text()),
                        ("object symbols", trust.check_eager_fin_symbols, run(["nm", "-P", obj], env, collect=True))]:
                    try:
                        audit(name, payload)
                    except ValueError as exc:
                        if "eager Fin eliminator" not in str(exc):
                            raise
                        print(f"Expected {exc}", flush=True)
                    else:
                        raise ValueError(f"{label} audit missed the eliminator in {name}")
            # A library function can call an eliminator for a module whose own code names none. The
            # specialization unfold._at_.probe.spec_0, named after its caller, reaches Fin.hIterate through
            # BitVec.iunfoldr: both name checks admit it, and the IR audit must refuse it by that chain, not
            # by one that stops short of the eliminator.
            probe = Path(scratch) / "SpecializedProbe.lean"
            probe.write_text("module\npublic section\n"
                             "@[specialize] def unfold (f : Nat → Bool) (w : Nat) : BitVec w :=\n"
                             "  (BitVec.iunfoldr (fun i (s : Unit) => (s, f i.val)) ()).2\n"
                             "def probe (w : Nat) : BitVec w := unfold (fun i => i % 2 == 0) w\n")
            obj = compile_module(probe, probe.with_suffix(""), probe.parent)
            trust.check_generated_c("SpecializedProbe", probe.with_suffix(".c").read_text())
            trust.check_eager_fin_symbols("SpecializedProbe", run(["nm", "-P", obj], env, collect=True))
            try:
                check_eager_fin_ir(("SpecializedProbe",), probe.parent)
            except ValueError as exc:
                if "unfold._at_.probe.spec_0 → BitVec.iunfoldr._redArg → Fin.hIterate" not in str(exc):
                    raise
                print(f"Expected {exc}", flush=True)
            else:
                raise ValueError("IR audit missed the specialization unfold._at_.probe.spec_0")
        print("Startup controls passed for source tokens, empty inventories, an added initializer, a removed initializer, "
              "Fin.cases, Fin.succRec and Fin.succRecOn, and a specialization that reaches Fin.hIterate "
              "through a library call.", flush=True)
    # The observation binary remains read-only. The separate driver invokes the
    # installed E-B once, before any authored definition can enter its reader.
    verdict = [core_module(module) for module in trust.DRIVER_CORE_INPUTS]
    boundary = [audited_module(m, src, DRIVER) for m, src in driver.items()]
    print(check_eager_fin_ir(trust.DRIVER_CORE_INPUTS + trust.DRIVER_MODULES), flush=True)
    checked = BUILD / "arta-checked-rows.new"
    compare_startup(baseline, link(shared + verdict + boundary, checked, BUILD / "checked-rows.map"))
    checked.replace(BUILD / "arta-checked-rows")
    binary.replace(BUILD / "arta-reader")


if __name__ == "__main__":
    try:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--startup-controls", action="store_true")
        args = parser.parse_args()
        enter_portable([sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]])
        build(args.startup_controls)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
