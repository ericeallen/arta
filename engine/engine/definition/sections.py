"""Elaborate the `sentences` and `modules` Definition printers against pinned sources.

`Build` recursively resolves Lean imports across the engine, metatheory, and
`con-leche` trees (using comment masking to scan `import` lines and copying any
`include_str` assets for `ConLeche.*`), checks `lean --githash` against the
pinned compiler revision, and runs each printer through `engine/gate.py`.

Because `ArtaEngine.Modules` compiles under Lean 4.36 while `ArtaModules`
compiles under Lean 4.35.0, `build_sections` elaborates `PrintModules` and
`PrintModuleJobs` in separate temporary directories under their respective
compilers and merges the two outputs with `combine`.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from engine.definition.generate import (LEAN_REVISION, PILOT_METATHEORY, ROOT, PinnedTree, Sources,
                                        WorkingTree, check_page, checked_sources)
from engine.gate import gate_command, gated_environment
from engine.definition.source_hashes import PrintedPage
from engine.modules.pins import con_leche_revision
from engine.modules.toolchain import REVISION as MODULAR_LEAN, MissingCompiler, configured_compiler

# The repository installs its rendering modules under the scripts import root.
sys.path.insert(0, str(ROOT / "scripts"))
from render.source_comments import mask_comments

DOC_MODULES = {"DefinitionPrint", "RuleCorrespondence", "ClauseEquations", "SourceBlocks", "PrintSentences",
               "PrintModules", "PrintModuleJobs"}
PRINTERS = {"sentences": "PrintSentences", "modules": "PrintModules"}


@dataclass(frozen=True)
class Build:
    """Isolated single-toolchain elaboration workspace inside `.cache/definition/`."""
    directory: Path
    engine: Sources
    dependencies: Mapping[str, PinnedTree]
    lean: Path
    revision: str

    def run(self, *args: str | Path, capture: bool = False) -> bytes:
        env = gated_environment(LC_ALL="C", LEAN_PATH=str(self.directory),
                                ELAN_TOOLCHAIN=self.engine.blob("lean-toolchain").decode("ascii").strip())
        cmd = [gate_command(), self.lean, *args]
        result = subprocess.run(cmd, env=env, cwd=self.directory,
                                stdout=subprocess.PIPE if capture else sys.stderr)
        if result.returncode:
            if capture:
                sys.stderr.buffer.write(result.stdout)
            raise subprocess.CalledProcessError(result.returncode, cmd)
        return result.stdout or b""

    def source(self, module: str) -> bytes:
        path = module.replace(".", "/") + ".lean"
        prefix = module.partition(".")[0]
        if module in DOC_MODULES:
            return self.engine.blob("engine/definition/" + path)
        if prefix == "ArtaEngine":
            return self.engine.blob(path)
        if prefix == "ArtaReader":
            return self.engine.blob("engine/reader/" + path)
        if prefix in {"ArtaModules", "ArtaEngineSoundness"}:
            return self.engine.blob("engine/modules/" + path)
        if prefix == "Arta":
            return self.dependencies["metatheory"].blob("metatheory/" + path)
        if prefix == "ConLeche":
            return self.dependencies["con-leche"].blob(path)
        raise ValueError(f"no edition source for import {module}")

    def compile(self, roots: tuple[str, ...]) -> None:
        """Verify `lean --githash`, then materialize and elaborate `roots` and their imports."""
        if self.run("--githash", capture=True).decode().strip() != self.revision:
            raise ValueError(f"documentation build requires Lean {self.revision}")
        finished: set[str] = set()
        visiting: set[str] = set()

        def visit(module: str) -> None:
            if module in finished:
                return
            if module in visiting:
                raise ValueError(f"cyclic documentation import at {module}")
            visiting.add(module)
            source = self.source(module)
            code = mask_comments(source.decode("utf-8"))
            for dependency in re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", code):
                if dependency.partition(".")[0] not in {"Init", "Lean", "Std"}:
                    visit(dependency)
            path = self.directory / (module.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source)
            if module.startswith("ConLeche."):
                for included in re.findall(r'\binclude_str\s+"([^"\\]+)"', code):
                    dest = (path.parent / included).resolve()
                    relative = dest.relative_to(self.directory)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(self.dependencies["con-leche"].blob(relative.as_posix()))
            print(f"Elaborating {module}", file=sys.stderr, flush=True)
            flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if module.startswith("ArtaEngine.") else []
            self.run("-R", ".", "-DwarningAsError=true", *flags, "-o", path.with_suffix(".olean"), path)
            visiting.remove(module)
            finished.add(module)

        for root in roots:
            visit(root)

    def print_page(self, printer: str, pins: str, with_spans: bool) -> PrintedPage:
        """Elaborate a driver calling `DefinitionPrint.page` for `printer` and capture TeX."""
        entry = self.directory / "Generate.lean"
        notation = "open Arta\nopen scoped Arta\n" if printer == "PrintSentences" else ""
        span_arg = " true" if with_spans else ""
        entry.write_text(f'import {printer}\n{notation}run_meta IO.print (← DefinitionPrint.page {pins} '
                         f'(← DefinitionPrint.{printer.removeprefix("Print")}.blocks){span_arg})\n')
        tex = self.run("-R", ".", "-DwarningAsError=true", entry, capture=True)
        return PrintedPage.from_printer(tex, self.directory, with_spans)


def combine(first: bytes, second: bytes) -> bytes:
    """Two Lean ABIs contribute declarations to one module page."""
    def split(page: bytes) -> tuple[list[bytes], bytes]:
        bindings, sep, bodies = page.partition(b"% BLOCK ")
        if not sep or not bindings.endswith(b"\n\n"):
            raise ValueError("malformed generated module page")
        return bindings.strip().splitlines(), sep + bodies

    a, left = split(first)
    b, right = split(second)
    bindings: dict[bytes, bytes] = {}
    for binding in a + b:
        key = binding.partition(b"}")[0]
        if key in bindings:
            if key.startswith(br"\ArtaBlockTarget{"):
                raise ValueError(f"duplicate block across module printers: {key!r}")
            if binding != bindings[key]:
                raise ValueError(f"conflicting binding across module printers: {key!r}")
        bindings[key] = binding
    return b"\n".join(bindings.values()) + b"\n\n" + left + b"\n" + right


def build_sections(engine: Sources, revision: str, dependencies: Mapping[str, PinnedTree],
                   pages: tuple[str, ...], *, with_spans: bool) -> dict[str, PrintedPage]:
    """Build `pages` (`sentences`, `modules`), combining Lean 4.36 and 4.35.0 for `modules`."""
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("expected a full engine revision for declaration links")
    meta = dependencies.get("metatheory")
    pins = f'⟨"{revision}", "{meta.revision if meta else ""}"⟩'
    # The gate attributes a compiler to its working directory. Keep the
    # fresh sources and oleans inside the invoking checkout's reservation.
    scratch = ROOT / ".cache/definition"
    scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="sections-", dir=scratch) as tmp:
        build = Build(Path(tmp), engine, dependencies, Path("lean"), LEAN_REVISION)
        build.compile(tuple(PRINTERS[page] for page in pages))
        result = {page: build.print_page(PRINTERS[page], pins, with_spans) for page in pages}
    if "modules" in result:
        with TemporaryDirectory(prefix="module-jobs-", dir=scratch) as tmp:
            try:
                compiler = configured_compiler()
            except MissingCompiler as missing:
                raise ValueError(f"the modules page cannot be printed: {missing}") from missing
            jobs = Build(Path(tmp), engine, dependencies, compiler / "bin/lean", MODULAR_LEAN)
            jobs.compile(("PrintModuleJobs",))
            first = result["modules"]
            second = jobs.print_page("PrintModuleJobs", pins, with_spans)
            result["modules"] = PrintedPage(combine(first.tex, second.tex),
                                            first.spans + second.spans)
    return result


def render_sections(engine: Sources, revision: str, dependencies: Mapping[str, PinnedTree],
                    pages: tuple[str, ...]) -> dict[str, bytes]:
    printed = build_sections(engine, revision, dependencies, pages, with_spans=False)
    return {page: data.tex for page, data in printed.items()}


def available(tree: PinnedTree | Path) -> set[str]:
    """The owning declarations determine the required pages, even if a printer is missing."""
    def has_file(path: str) -> bool:
        if isinstance(tree, Path):
            return (tree / path).exists()
        return bool(tree.git("ls-tree", "-z", tree.revision, "--", path))
    owners = {"sentences": "ArtaEngine/Rules/Derivation.lean", "modules": "ArtaEngine/Modules/Manifest.lean"}
    return {page for page, path in owners.items() if has_file(path)}


def module_revision(engine: Sources) -> str:
    """Read the unique pinned `con-leche` commit hash from `engine/modules/lakefile.toml`."""
    return con_leche_revision(engine.blob("engine/modules/lakefile.toml").decode())


def source_pins(engine: Sources, stores: Mapping[str, Path], pages: tuple[str, ...]) -> dict[str, PinnedTree]:
    """Open pinned Git stores for `metatheory` (`sentences`) and `con-leche` (`modules`)."""
    pins: dict[str, PinnedTree] = {}
    if "sentences" in pages:
        path = stores.get("metatheory", ROOT.parent / "arta-engine-definition-gen")
        pins["metatheory"] = PinnedTree(path, PILOT_METATHEORY)
    if "modules" in pages:
        path = stores.get("con-leche", ROOT / "engine/modules/.lake/packages/con-leche")
        pins["con-leche"] = PinnedTree(path, module_revision(engine))
    return pins


def check_sections(directory: Path, edition: PinnedTree, current: PinnedTree | WorkingTree,
                   pages: tuple[str, ...], pins: Mapping[str, object], stores: Mapping[str, Path]) -> None:
    """Verify `edition.pins` commits, declaration hashes, and regenerated TeX for `pages`."""
    if not pages:
        return
    if pins.get("lean") != LEAN_REVISION:
        raise ValueError(f"edition.pins: expected Lean {LEAN_REVISION}")
    deps = source_pins(edition, stores, pages)
    for repo, dependency in deps.items():
        if pins.get(repo) != dependency.revision:
            raise ValueError(f"edition.pins: expected the {repo} commit {dependency.revision}")
    if "modules" in pages and pins.get("modular-lean") != MODULAR_LEAN:
        raise ValueError("edition.pins: wrong modular Lean compiler")
    for tree in ([edition] if current == edition else [current, edition]):
        if "modules" in pages and module_revision(tree) != pins["con-leche"]:
            raise ValueError("the current modular checker differs from the edition pin")
        trees: dict[str, Sources] = {"engine": tree, **deps}
        recorded = {page: checked_sources(directory, page, trees) for page in pages}
        generated = build_sections(tree, edition.revision, deps, pages, with_spans=True)
        for page, data in generated.items():
            check_page(directory, page, data, recorded[page], trees)
    print(f"{', '.join(pages)}: source hashes and generated blocks agree with the edition and current engine")
