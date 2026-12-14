"""Print or verify Definition pages (`lexicon`, `sentences`, `modules`) and the `pilot` fixture.

Materializes regular Git blobs at exact 40-hex commit pins (`PinnedTree`) or
verified regular files from the working tree (`WorkingTree`) into a temporary
directory, elaborates the Lean printers through `engine/gate.py` against the
pinned Lean commit (`LEAN_REVISION`), and either writes `<page>.tex` plus
`<page>.sources.jsonl` (`--output-dir`) or verifies byte-exact agreement
against a Definition checkout (`--check`, `--check-draft`).
"""

from __future__ import annotations

import argparse
import hashlib
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib


ROOT = Path(__file__).resolve().parents[2]
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(ROOT))
from engine.gate import enter_portable, gate_command, gated_environment
from engine.reader import trust
from engine.runtime.build import GITHASH
from engine.definition.source_hashes import (PrintedPage, Sources as Sources, check_source_hashes, recorded_hashes,
                                             source_hashes, span_hasher)

LEAN_REVISION = GITHASH  # the trusted runtime's pinned Lean commit
# The frozen design's snapshot of the released constructor, for the fixture only.
PILOT_METATHEORY = "048af62772a8470a298b65fa6d67becde0b2ce05"


class Page(Enum):
    LEXICON = "lexicon"
    PILOT = "pilot"


@dataclass(frozen=True)
class PinnedTree:
    """Read-only source tree backed by `git ls-tree`/`cat-file` regular blobs at `revision`."""
    store: Path
    revision: str

    def git(self, *args: str) -> bytes:
        return subprocess.check_output(["git", "--no-replace-objects", "-C", self.store, *args])

    def __post_init__(self) -> None:
        if not re.fullmatch(r"[0-9a-f]{40}", self.revision):
            raise ValueError("an edition pin must be a full hexadecimal commit ID")
        kind = subprocess.run(["git", "--no-replace-objects", "-C", self.store, "cat-file", "-t", self.revision],
                              capture_output=True, timeout=30, check=False)
        if kind.stdout != b"commit\n":
            raise ValueError(f"{self.revision} does not name a commit in {self.store}")

    def blob(self, path: str) -> bytes:
        # ls-tree identifies both file mode and object. Use that exact object,
        # even when the caller provided a bare repository or a dirty checkout.
        entry = self.git("ls-tree", "-z", self.revision, "--", path)
        metadata, _, filename = entry.partition(b"\t")
        if filename != path.encode() + b"\0" or not metadata.startswith(b"100644 blob "):
            raise ValueError(f"{self.revision}:{path} is missing or is not a regular source file")
        return self.git("cat-file", "blob", metadata.split()[2].decode("ascii"))


@dataclass(frozen=True)
class WorkingTree:
    """Read-only source tree backed by regular non-symlink files inside a local checkout `root`."""
    root: Path

    def blob(self, path: str) -> bytes:
        file = self.root / path
        if file.resolve() != file:
            raise ValueError(f"linked source in the current engine: {path}")
        return _read_regular(file)


def reader_imports(source: bytes) -> tuple[str, ...]:
    """Return `ArtaReader.*`/`ArtaEngine.*` imports in `source`, rejecting any outside `trust`."""
    modules = tuple(m for m in trust.imported_modules(source.decode("utf-8")) if m.startswith(("ArtaReader.", "ArtaEngine.")))
    if outside := set(modules).difference(trust.LIBRARY, trust.READER_CORE_INPUTS):
        raise ValueError(f"documentation imports outside the reader library: {sorted(outside)}")
    return modules


def reader_closure(engine: Sources, roots: tuple[str, ...]) -> tuple[str, ...]:
    """Use the imports at the selected revision, including editions with an older reader."""
    graph: dict[str, tuple[str, ...]] = {}
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module not in graph:
            prefix = "engine/reader/" if module.startswith("ArtaReader.") else ""
            source = engine.blob(f"{prefix}{module.replace('.', '/')}.lean")
            graph[module] = reader_imports(source)
            pending.extend(graph[module])
    return tuple(TopologicalSorter(graph).static_order())


def _render(page: Page, engine: Sources,
            metatheory: PinnedTree | None, link_revision: str, *, with_spans: bool = False) -> PrintedPage:
    """Materialize blobs, elaborate the `lexicon` or `pilot` printer, and capture its TeX."""
    with TemporaryDirectory(prefix="arta-definition-") as name:
        build = Path(name)
        env = gated_environment(ELAN_TOOLCHAIN=engine.blob("lean-toolchain").decode("ascii").strip(),
                                LEAN_PATH=str(build), LC_ALL="C")

        def lean(*args: str | Path, capture: bool = False) -> bytes:
            command = [gate_command(), "lean", *args]
            run = subprocess.run(command, cwd=ROOT, env=env, check=False,
                                 stdout=subprocess.PIPE if capture else sys.stderr)
            if run.returncode:
                if capture:
                    sys.stderr.buffer.write(run.stdout)
                raise subprocess.CalledProcessError(run.returncode, command)
            return run.stdout or b""

        if LEAN_REVISION.encode() not in lean("--version", capture=True):
            raise ValueError(f"the documentation requires Lean commit {LEAN_REVISION}")

        def compile_module(tree: Sources, prefix: str, module: str) -> None:
            relative = Path(*module.split(".")).with_suffix(".lean")
            path = build / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(tree.blob((Path(prefix) / relative).as_posix()))
            print(f"Elaborating {module}", file=sys.stderr, flush=True)
            flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if module.startswith("ArtaEngine.Core.") else []
            lean("-DwarningAsError=true", *flags, "-R", build, "-o", path.with_suffix(".olean"), path)

        compile_module(engine, "engine/definition", "DefinitionPrint")
        match page:
            case Page.PILOT:
                if metatheory is None:
                    raise ValueError("the pilot requires the metatheory Git store")
                for module in ("Arta.Term", "Arta.Host", "Arta.Syntax", "Arta.Rules"):
                    compile_module(metatheory, "metatheory", module)
                compile_module(engine, "validation/arta-engine/definition", "Pilot")
                compile_module(engine, "engine/definition", "PrintPilot")
                imports = "import PrintPilot"
                producer = "Pilot"
            case Page.LEXICON:
                roots = reader_imports(engine.blob("engine/definition/PrintLexicon.lean"))
                for module in reader_closure(engine, roots):
                    compile_module(engine, "engine/reader" if module.startswith("ArtaReader.") else "", module)
                compile_module(engine, "engine/definition", "PrintLexicon")
                imports = "\n".join(("module", "meta import DefinitionPrint", "meta import PrintLexicon",
                                     *(f"import all {module}" for module in roots)))
                producer = "Lexicon"
        entry = build / "Generate.lean"
        meta_pin = metatheory.revision if metatheory else ""
        span_arg = " true" if with_spans else ""
        entry.write_text(f'{imports}\nrun_meta IO.print (← DefinitionPrint.page '
                         f'⟨"{link_revision}", "{meta_pin}"⟩ (← DefinitionPrint.{producer}.blocks){span_arg})\n',
                         encoding="utf-8")
        tex = lean("-DwarningAsError=true", "-R", build, entry, capture=True)
        return PrintedPage.from_printer(tex, build, with_spans)


def generate(page: Page, engine: PinnedTree, metatheory: PinnedTree | None) -> bytes:
    """Render `page` (`lexicon` or `pilot`) at `engine.revision` and return raw TeX bytes."""
    return _render(page, engine, metatheory, engine.revision).tex


def _compare(name: str, expected: bytes, generated: bytes) -> None:
    if expected != generated:
        i = next((i for i, (a, b) in enumerate(zip(expected, generated)) if a != b),
                 min(len(expected), len(generated)))
        raise ValueError(f"stale {name} at byte {i} "
                         f"(on disk {len(expected)} bytes, regenerated {len(generated)})")


def _read_regular(path: Path) -> bytes:
    def regular(name: str, flags: int) -> int:
        return os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK)

    with open(path, "rb", opener=regular) as source:
        if not stat.S_ISREG(os.fstat(source.fileno()).st_mode):
            raise ValueError(f"expected a regular {path.name}")
        return source.read()


def check_bytes(path: Path, generated: bytes) -> None:
    _compare(path.name, _read_regular(path), generated)


def checked_sources(directory: Path, page: str, trees: Mapping[str, Sources]) -> bytes:
    recorded = _read_regular(directory / (page + ".sources.jsonl"))
    check_source_hashes(page, recorded, trees)
    return recorded


def check_page(directory: Path, page: str, printed: PrintedPage, recorded: bytes, trees: Mapping[str, Sources]) -> None:
    """Verify `<page>.sources.jsonl` spans/hashes and `<page>.tex` match `printed` exactly."""
    # Fresh compiler ranges also detect new citations and an extension past a recorded endpoint.
    _compare(page + ".sources.jsonl", recorded, source_hashes(printed.spans, trees))
    check_bytes(directory / (page + ".tex"), printed.tex)


def check_draft(definition: Path, edition: PinnedTree, current: PinnedTree | WorkingTree,
                pins: dict[str, object], stores: dict[str, Path]) -> None:
    """Compare the available draft sections with both the edition and the current engine."""
    from engine.definition.sections import PRINTERS, available, check_sections

    directory = definition.resolve(strict=True) / "generated/definition"
    if directory.resolve(strict=True) != directory:
        raise ValueError("linked directory in the generated Definition")
    members = {path.name for path in directory.iterdir()}
    printed = available(edition) | available(current.root if isinstance(current, WorkingTree) else current)
    sections = tuple(page for page in PRINTERS if page in printed)
    expected = {page + suffix for page in ("lexicon", *sections) for suffix in (".tex", ".sources.jsonl")}
    if members != expected:
        raise ValueError(f"unexpected draft file set; missing {sorted(expected - members)}, "
                         f"surplus {sorted(members - expected)}")
    for tree in ([edition] if current == edition else [current, edition]):
        recorded = checked_sources(directory, "lexicon", {"engine": tree})
        printed_page = _render(Page.LEXICON, tree, None, edition.revision, with_spans=True)
        check_page(directory, "lexicon", printed_page, recorded, {"engine": tree})
    print("lexicon.tex: source hashes and page match the edition and current engine", flush=True)
    check_sections(directory, edition, current, sections, pins, stores)


def edition_names(definition: Path, engine: str) -> tuple[str, ...]:
    """The edition branches and tags in the Definition repository whose edition.pins records `engine`.

    They only label a diagnostic, so a directory outside Git simply has none.
    """
    def git(*args: str) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(["git", "--no-replace-objects", "-C", definition, *args],
                              capture_output=True, timeout=30, check=False)
    refs = git("for-each-ref", "--format=%(refname:short)", "refs/heads/edition-*", "refs/tags/edition-*")
    if refs.returncode:
        return ()
    def records(ref: str) -> bool:
        pins = git("show", f"{ref}:edition.pins")
        try:
            return pins.returncode == 0 and tomllib.loads(pins.stdout.decode("utf-8")).get("engine") == engine
        except (UnicodeDecodeError, tomllib.TOMLDecodeError):
            return False
    return tuple(ref for ref in refs.stdout.decode("utf-8").split() if records(ref))


def check_paired_edition(definition: Path, pins: Mapping[str, object], engine: PinnedTree | WorkingTree) -> None:
    """Refuse a Definition edition that was not printed from this engine tree's sources.

    The edition records its own pairing: edition.pins pins the SHA-256 of each page's declaration hash
    file, and that file pins the SHA-256 of every printed declaration's engine bytes. Both are
    recomputed here, so no engine file has to name the edition.

    Each row hashes the bytes at its span's recorded lines and columns, not the declaration wherever it
    now is, so the pin also covers the location a page prints for the declaration, which lies inside
    the span: an edit above a printed declaration unpairs the edition.
    """
    from engine.definition.sections import PRINTERS, available

    def unpaired(reason: str) -> ValueError:
        commit = pins.get("engine")
        names = edition_names(definition, commit) if isinstance(commit, str) else ()
        label = f"the edition printed from engine {commit}" + (f" ({', '.join(names)})" if names else "")
        return ValueError(f"wrong Definition edition: {definition} holds {label}, which does not pair with this "
                          f"engine tree: {reason}. Check out the edition printed from this tree there, or set "
                          "ARTA_DEFINITION_DIR to a checkout of it.")
    hashes = pins.get("sha256")
    if not isinstance(hashes, dict):
        raise unpaired("its edition.pins has no [sha256] table of the declaration hash files")
    engine_pages = available(engine.root if isinstance(engine, WorkingTree) else engine)
    digest = span_hasher({"engine": engine})
    differing: dict[str, str] = {}
    for page in ("lexicon", *PRINTERS):
        name = f"generated/definition/{page}.sources.jsonl"
        pinned = hashes.get(name)
        if pinned is None:
            if page == "lexicon" or page in engine_pages:
                raise unpaired(f"its edition.pins pins no {name}, which this engine tree prints")
            continue
        recorded = _read_regular(definition / name)
        if hashlib.sha256(recorded).hexdigest() != pinned:
            raise ValueError(f"{definition}/{name} does not have the SHA-256 its edition.pins records")
        for span, expected in recorded_hashes(page, recorded):
            if span.repo != "engine" or span.path in differing:
                continue
            try:
                actual = digest(span)
            except (ValueError, OSError) as error:
                differing[span.path] = f"{span.name}: {error}"
                continue
            if actual != expected:
                differing[span.path] = (f"{span.name} at line {span.first_line}, source SHA-256 {actual}, "
                                        f"edition {expected}")
    if differing:
        (path, detail), *rest = differing.items()
        more = f", and {len(rest)} more: {', '.join(p for p, _ in rest)}" if rest else ""
        raise unpaired(f"{path} differs from the bytes it printed ({detail}){more}")


def main() -> None:
    """CLI entry point for single-page mode, `--output-dir`, `--check`, and `--check-draft`."""
    from engine.definition.sections import PRINTERS, build_sections, source_pins

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("page", choices=[*(page.value for page in Page), *PRINTERS])
    parser.add_argument("--engine-rev", help="full engine commit including the printer (for single-page mode)")
    parser.add_argument("--source-dir", metavar="REPO=GIT_STORE", action="append", default=[],
                        help="engine, metatheory (sentences and pilot), or con-leche (modules)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output-dir", type=Path, help="write an edition page and its declaration hashes together")
    mode.add_argument("--check", type=Path, help="compare every generated byte against this page at its pin")
    mode.add_argument("--check-draft", type=Path, metavar="DEFINITION",
                      help="compare generated/definition in this draft against its pin and the current engine")
    parser.add_argument("--against", metavar="ENGINE_REV",
                        help="compare this commit instead of the working engine in --check-draft mode")
    args = parser.parse_args()
    enter_portable([sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]])
    stores: dict[str, Path] = {}
    for mapping in args.source_dir:
        repo, sep, directory = mapping.partition("=")
        if not sep or not directory or repo not in ("engine", "metatheory", "con-leche") or repo in stores:
            parser.error(f"invalid or duplicate --source-dir {mapping}")
        stores[repo] = Path(directory)
    meta_store = stores.get("metatheory")
    store = stores.get("engine", ROOT)
    if args.check_draft is not None:
        if args.page != Page.LEXICON.value or args.engine_rev is not None:
            parser.error("--check-draft takes its engine pin from the lexicon edition")
        pins = args.check_draft / "edition.pins"
        pin_values = tomllib.loads(_read_regular(pins).decode("utf-8"))
        revision: object = pin_values.get("engine")
        if not isinstance(revision, str):
            raise ValueError(f"{pins}: expected an engine commit")
        def git(*command: str) -> bytes:
            return subprocess.check_output(["git", "--no-replace-objects", "-C", store, *command])
        current: PinnedTree | WorkingTree
        if args.against:
            current = PinnedTree(store, args.against)
        elif git("rev-parse", "--is-bare-repository") == b"true\n":
            current = PinnedTree(store, git("rev-parse", "--verify", "HEAD").decode("ascii").strip())
        else:
            root = git("rev-parse", "--show-toplevel").removesuffix(b"\n")
            current = WorkingTree(Path(os.fsdecode(root)).resolve())
        # Before the edition's own pin is read, so a later sibling edition fails here, by name.
        check_paired_edition(args.check_draft, pin_values, current)
        edition = PinnedTree(store, revision)
        check_draft(args.check_draft, edition, current, pin_values, stores)
        return
    if args.against is not None:
        parser.error("--against requires --check-draft")
    if args.engine_rev is None:
        parser.error("single-page mode requires --engine-rev")
    engine = PinnedTree(store, args.engine_rev)
    with_spans = args.output_dir is not None
    dependencies: dict[str, PinnedTree] = {}
    if args.page in PRINTERS:
        needed = (args.page,)
        dependencies = source_pins(engine, stores, needed)
        printed = build_sections(engine, engine.revision, dependencies, needed, with_spans=with_spans)[args.page]
    else:
        page = Page(args.page)
        if (page is Page.PILOT) != (meta_store is not None):
            parser.error("supply --source-dir metatheory=GIT_STORE for the pilot")
        metatheory = PinnedTree(meta_store, PILOT_METATHEORY) if meta_store is not None else None
        if metatheory is not None and with_spans:
            parser.error("--output-dir is for edition pages; pilot is a separate fixture")
        printed = _render(page, engine, metatheory, engine.revision, with_spans=with_spans)
    data = printed.tex
    if args.output_dir is not None:
        hashes = source_hashes(printed.spans, {"engine": engine, **dependencies})
        args.output_dir.mkdir(parents=True, exist_ok=True)
        (args.output_dir / (args.page + ".sources.jsonl")).write_bytes(hashes)
        (args.output_dir / (args.page + ".tex")).write_bytes(data)
    elif args.check is None:
        sys.stdout.buffer.write(data)
    else:
        check_bytes(args.check, data)
        print(f"{args.check.name}: {len(data)} bytes match the pinned declarations")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
