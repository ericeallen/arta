"""The fixed reader's module boundary, shared by its executable and the Arta runtime."""

from collections.abc import Iterable
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess

from engine.runtime.build import INPUTS, ROOT

CORE_IMPORTS = {"Init", "Lean.Expr", "Lean.PrivateName",
                "Lean.Util.InstantiateLevelParams", "Lean.Data.Json.Basic",
                "Lean.Data.Json.Parser", "Lean.Data.Json.Printer"}
# Public Arta modules are local build products, distinct from pinned toolchain imports.
READER_CORE = ("ArtaEngine.GeneratedName", "ArtaEngine.InputLimits", "ArtaEngine.Core.Types", "ArtaEngine.Core.Term", "ArtaEngine.Core.Source")
# The standalone build needs transitive inputs in dependency order. READER_CORE governs direct imports.
READER_CORE_INPUTS = ("ArtaEngine.GeneratedName", "ArtaEngine.InputName", "ArtaEngine.InputLimits", "ArtaEngine.Core.Types",
                      "ArtaEngine.Core.Digest", "ArtaEngine.Core.Term", "ArtaEngine.Core.Arena", "ArtaEngine.Core.Source")
DRIVER_MODULES = ("CheckedInput", "CheckedRows")
# The drivers take their verdict words and exit statuses from the engine's one definition of them.
DRIVER_CORE_INPUTS = ("ArtaEngine.Check.Verdict",)
# Fin.cases, Fin.succRec* and Fin.induction* compile to loops that evaluate their step at every
# position below the index, so a renaming or lookup stacked once per binder doubled its work at each
# binder. Lean's compiled names keep the eliminator's name as a prefix.
EAGER_FIN_NAMES = ("cases", "induction", "inductionOn", "reverseInduction", "lastCases", "addCases",
                   "hIterate", "hIterateFrom", "succRec", "succRecOn")
EAGER_FIN = re.compile(rf"\bl_Fin_(?:{'|'.join(EAGER_FIN_NAMES)})(?:$|_)\w*")
# The same eliminators as declaration names, for the audit of the compiled IR's call graph.
EAGER_FIN_DECLS = tuple(f"Fin.{name}" for name in EAGER_FIN_NAMES)
# External effects available to the reader's input loop and the checked kernel driver.
EFFECTS = {
    "CheckedInput": {"IO", "IO.FS.withTempDir", "IO.FS.writeBinFile", "IO.FS.readBinFile",
                     "IO.FS.realPath", "IO.appDir", "IO.userError", "IO.ofExcept", "IO.Process.output"},
    "CheckedRows": {"IO", "IO.eprintln", "IO.println"},
    "ArtaReader.Stream": {"IO", "IO.eprintln", "IO.getStdin", "IO.getStdout",
                          "input.read", "output.putStrLn", "output.flush"},
    "Main": {"IO", "IO.ofExcept", "IO.FS.readBinFile"},
}
IO_SYMBOLS = {
    "CheckedInput": {"l_IO_FS_instBEqFileType_beq", "l_IO_FS_readBinFile",
                     "l_IO_FS_removeDirAll", "l_IO_FS_writeBinFile", "l_IO_Process_output", "l_IO_appDir",
                     "lean_io_create_tempdir", "lean_io_metadata", "lean_io_realpath", "lean_mk_io_user_error"},
    "CheckedRows": {"lean_get_stderr", "lean_get_stdout", "lean_io_error_to_string",
                    "lean_io_mark_end_initialization", "lean_io_result_show_error"},
    "Main": {"l_IO_FS_readBinFile", "lean_mk_io_user_error", "lean_io_mark_end_initialization", "lean_io_result_show_error"},
    "ArtaReader.Stream": {"l_IO_FS_Stream_putStrLn", "lean_get_stderr", "lean_get_stdin", "lean_get_stdout",
                          "lean_io_mark_end_initialization", "lean_io_result_show_error"},
}

# The gate also checks Lean's resolved imports against this classification. A
# missed spelling in the header scan can cause rejection, never an admitted edge.
_IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)")


def imported_modules(source: str) -> list[str]:
    return _IMPORT.findall(source)


def module_sets(root: Path) -> tuple[tuple[str, ...], tuple[str, ...]]:
    tree = Path("engine/reader")
    sources = {".".join(p.relative_to(tree).with_suffix("").parts): INPUTS.at(root, p)
               for p in INPUTS.tree_files(root, tree) if p.suffix == ".lean"}
    graph = {name: set(imported_modules(path.read_text())) & sources.keys() for name, path in sources.items()}
    order = tuple(TopologicalSorter(graph).static_order())
    pure: set[str] = set()
    for name in order:
        if name.startswith("ArtaReader.") and not EFFECTS.get(name) and graph[name] <= pure:
            pure.add(name)
    if "ArtaReader.Elaborate" not in pure:
        raise ValueError("the fixed reader imports an effectful module")
    return order, tuple(n for n in order if n in pure)


MODULES, LIBRARY = module_sets(ROOT)
# The reader executable's modules, in the order its build compiles and links them: the core inputs,
# then the reader's own modules with Main last.
READER_BINARY = READER_CORE_INPUTS + tuple(m for m in MODULES if m != "Main") + ("Main",)


def local_imports(module: str) -> tuple[str, ...]:
    if module in DRIVER_MODULES:
        return (tuple(m for m in MODULES if m != "Main") + DRIVER_CORE_INPUTS
                + DRIVER_MODULES[:DRIVER_MODULES.index(module)])
    core = READER_CORE + (("ArtaEngine.Core.Arena",) if module == "ArtaReader.Stream" else ())
    return core + (LIBRARY if module in LIBRARY else MODULES[:MODULES.index(module)])


def allowed_dependencies(module: str, prefix: Path, local: Path) -> set[Path]:
    return ({prefix.joinpath("lib/lean", *name.split(".")).with_suffix(".olean") for name in CORE_IMPORTS}
            | {local.joinpath(*name.split(".")).with_suffix(".olean") for name in local_imports(module)})


def check_source(module: str, source: str) -> None:
    # SourceAudit.lean checks forbidden tokens before either build compiles the reader.
    # Only the telescope's owner and the snapshot decoder handle the local Define representation.
    if module != "ArtaReader.Term" and re.search(r"\b(?:Telescope|LocalDeclaration)\b|\.\s*telescope\b", source):
        raise ValueError(f"{module}: direct access to the local definition representation")
    if module not in {"ArtaReader.Term", "ArtaReader.Input"} and re.search(r"\bCapturedLocal\b", source):
        raise ValueError(f"{module}: range consumers must use the decoded local definition")
    for imp in imported_modules(source):
        if imp not in CORE_IMPORTS and imp not in local_imports(module):
            raise ValueError(f"{module}: unapproved import {imp}")
    effects = set(re.findall(r'\b(?:IO(?:\.[A-Za-z0-9_]+)*|(?:input|output)\.[a-zA-Z]+)\b', source))
    unexpected = effects - EFFECTS.get(module, set())
    if unexpected:
        raise ValueError(f"{module}: unapproved I/O {sorted(unexpected)}")


def check_generated_c(module: str, generated_c: str) -> None:
    """Refuse a module whose generated C names an eager Fin eliminator, specializations included."""
    if eager := sorted(set(EAGER_FIN.findall(generated_c))):
        raise ValueError(f"{module}: eager Fin eliminator in generated C: {eager}")


def check_eager_fin_symbols(module: str, nm_portable: str) -> None:
    """Refuse an object that defines or references an eager Fin eliminator (`nm -P` output)."""
    symbols = {fields[0].removeprefix("_") for line in nm_portable.splitlines() if (fields := line.split())}
    if eager := sorted(s for s in symbols if EAGER_FIN.fullmatch(s)):
        raise ValueError(f"{module}: eager Fin eliminator in generated object: {eager}")


def eager_fin_ir_command(lean: Path, modules: Iterable[str]) -> list[str | Path]:
    """The audit of the compiled IR of `modules` (engine/runtime/EagerFinAudit.lean), elaborated with
    warnings as errors. Run it with a LEAN_PATH that reaches their build, and pass the finished
    process to `check_eager_fin_ir`."""
    return [lean, "-DwarningAsError=true", "--run", INPUTS.at(ROOT, "engine/runtime/EagerFinAudit.lean"),
            *EAGER_FIN_DECLS, "--", *modules]


# The audit's whole output when it refuses nothing. Lean prints a warning on the same stream, so a
# verdict with anything beside it is not one.
EAGER_FIN_IR_VERDICT = re.compile(r"\d+ compiled declarations in \d+ modules reach no eager Fin eliminator \(\d+ walked\)\n")


def check_eager_fin_ir(audit: subprocess.CompletedProcess[str]) -> str:
    """Refuse every trusted declaration whose compiled calls reach an eager Fin eliminator, through
    its own code or a library function's, and an audit that failed or printed anything but its
    one-line verdict. Return the verdict."""
    if refused := [line for line in audit.stdout.splitlines() if line.startswith("eager Fin eliminator reachable")]:
        raise ValueError("\n".join(refused))
    output = "\n".join(text for text in (audit.stdout.strip(), audit.stderr.strip()) if text)
    if audit.returncode != 0:
        raise ValueError(f"the compiled-IR eager-Fin audit failed (exit {audit.returncode}):\n{output}")
    if not EAGER_FIN_IR_VERDICT.fullmatch(audit.stdout):
        raise ValueError(f"the compiled-IR eager-Fin audit printed other than its one-line verdict:\n{output}")
    return audit.stdout.strip()


def check_symbols(module: str, undefined: str) -> None:
    symbols = {line.split()[-1].removeprefix("_") for line in undefined.splitlines() if line.split()}
    io = {s for s in symbols if s.startswith(("lean_io_", "lean_get_std", "lean_mk_io_",
                                              "l_IO_", "l_BaseIO_", "l_EIO_"))}
    if io - IO_SYMBOLS.get(module, set()):
        raise ValueError(f"{module}: unapproved runtime I/O: {sorted(io - IO_SYMBOLS.get(module, set()))}")
    if re.search(r"(?:importModules|loadModuleData|readModuleData|loadDynlib|loadPlugin|evalConst|"
                 r"lean_(?:load_dynlib|load_plugin|eval_const|io_process_spawn|io_getenv))", undefined):
        raise ValueError(f"{module}: loader, evaluator or ambient input in generated object")
