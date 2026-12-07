"""The fixed reader's module boundary, shared by its executable and the Arta runtime."""

from graphlib import TopologicalSorter
from pathlib import Path
import re

from engine.runtime.build import INPUTS, ROOT

CORE_IMPORTS = {"Init", "Lean.Expr", "Lean.Declaration", "Lean.PrivateName", "Lean.Util.CollectLevelParams", "Lean.Util.FoldConsts",
                "Lean.Util.InstantiateLevelParams", "Lean.Data.Json.Basic",
                "Lean.Data.Json.Parser", "Lean.Data.Json.Printer"}
# Public Arta modules are local build products, distinct from pinned toolchain imports.
READER_CORE = ("ArtaEngine.GeneratedName", "ArtaEngine.InputLimits", "ArtaEngine.Core.Types", "ArtaEngine.Core.Term", "ArtaEngine.Core.Source",
               "ArtaEngine.Core.Extension")
# The standalone build needs transitive inputs in dependency order. READER_CORE governs direct imports.
READER_CORE_INPUTS = ("ArtaEngine.GeneratedName", "ArtaEngine.InputName", "ArtaEngine.InputLimits", "ArtaEngine.Closer.RecordSite", "ArtaEngine.Core.Types",
                      "ArtaEngine.Core.Digest", "ArtaEngine.Core.Term", "ArtaEngine.Core.Arena", "ArtaEngine.Core.Source",
                      "ArtaEngine.Core.Extension")
DRIVER_MODULES = ("CheckedInput", "CheckedRows")
BANNED = re.compile(r'\b(?:implemented_by|extern|unsafe|withPtrEq|sorry|admit|initialize|builtin_initialize|'
                    r'csimp|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|'
                    r'importModules\w*|loadModuleData\w*|evalConst\w*|loadDynlib\w*|include_str|run_cmd)\b|#eval|'
                    r'^\s*(?:(?:local|scoped)\s+)?(?:notation|infix[lr]?|prefix|postfix)\b', re.MULTILINE)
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


def local_imports(module: str) -> tuple[str, ...]:
    if module in DRIVER_MODULES:
        return tuple(m for m in MODULES if m != "Main") + DRIVER_MODULES[:DRIVER_MODULES.index(module)]
    core = READER_CORE + (("ArtaEngine.Core.Arena",) if module == "ArtaReader.Stream" else ())
    return core + (LIBRARY if module in LIBRARY else MODULES[:MODULES.index(module)])


def allowed_dependencies(module: str, prefix: Path, local: Path) -> set[Path]:
    return ({prefix.joinpath("lib/lean", *name.split(".")).with_suffix(".olean") for name in CORE_IMPORTS}
            | {local.joinpath(*name.split(".")).with_suffix(".olean") for name in local_imports(module)})


def check_source(module: str, source: str) -> None:
    # Only the telescope's owner and the snapshot decoder handle the local Define representation.
    if module != "ArtaReader.Term" and re.search(r"\b(?:Telescope|LocalDeclaration)\b|\.\s*telescope\b", source):
        raise ValueError(f"{module}: direct access to the local definition representation")
    if module not in {"ArtaReader.Term", "ArtaReader.Input"} and re.search(r"\bCapturedLocal\b", source):
        raise ValueError(f"{module}: range consumers must use the decoded local definition")
    bad = BANNED.search(source)
    if re.search(r"(?m)^\s*(?:private\s+|public\s+)?axiom\s", source):
        raise ValueError(f"{module}: unchecked axiom")
    if bad:
        raise ValueError(f"{module}: forbidden source token {bad[0]}")
    for imp in imported_modules(source):
        if imp not in CORE_IMPORTS and imp not in local_imports(module):
            raise ValueError(f"{module}: unapproved import {imp}")
    effects = set(re.findall(r'\b(?:IO(?:\.[A-Za-z0-9_]+)*|(?:input|output)\.[a-zA-Z]+)\b', source))
    unexpected = effects - EFFECTS.get(module, set())
    if unexpected:
        raise ValueError(f"{module}: unapproved I/O {sorted(unexpected)}")


def check_symbols(module: str, undefined: str) -> None:
    symbols = {line.split()[-1].removeprefix("_") for line in undefined.splitlines() if line.split()}
    io = {s for s in symbols if s.startswith(("lean_io_", "lean_get_std", "lean_mk_io_",
                                              "l_IO_", "l_BaseIO_", "l_EIO_"))}
    if io - IO_SYMBOLS.get(module, set()):
        raise ValueError(f"{module}: unapproved runtime I/O: {sorted(io - IO_SYMBOLS.get(module, set()))}")
    if re.search(r"(?:importModules|loadModuleData|readModuleData|loadDynlib|loadPlugin|evalConst|"
                 r"lean_(?:load_dynlib|load_plugin|eval_const|io_process_spawn|io_getenv))", undefined):
        raise ValueError(f"{module}: loader, evaluator or ambient input in generated object")
