"""The driver of `arta-lean convert-periods`: takes the periods that ended the sentences of Arta v0.4.1
out of a book, or out of the heading of an indexed manuscript.

Which points are periods is decided by Lean, in workers that this driver starts, one for each step:
`ArtaCli/ConvertPeriods.lean` for a book and `scripts/ConvertHeading.lean` for a heading. Each reads
a request from a file and writes its reply to another. The driver reads the source once, takes its
files in the order of their imports, checks every reply against the bytes it read, and writes the
result to a new directory. The source stays as it is.

`arta-lean` starts it with the arguments it has checked, and turns the exit status into its own:
0 for a conversion, `REFUSED`, `UNKNOWN_THEOREM`, and any other for a conversion that could not be
carried out.
"""
from __future__ import annotations

import argparse
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
import errno
from graphlib import CycleError, TopologicalSorter
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
from typing import TypeVar
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ArtaCore import processes
from ArtaCore.Examples.check_release import UnknownTheorem, release_environment, theorem_entry
from ArtaCore.Input.check_corpus import after_corpus_check, git_environment
from ArtaCore.processes import ProcessCleanupError, run_cli
from scripts.installed import end_with_the_checker
from scripts.period_rewriter import ConflictError, DotEdit, normalize_bytes, restore_bytes, rewrite
from scripts.publish import FilePayload, preflight_new_tree, publish_new_tree

# Not 1 or 2, with which Python itself ends when it fails.
REFUSED = 10
UNKNOWN_THEOREM = 12
FAILED = 3

PROTOCOL_VERSION = 1
"""The version of the requests and replies, which is also `protocolVersion` in the workers."""

WORKER_SECONDS = 1800.0
SHOWN_OUTPUT_BYTES = 4000

# What a book's directory has beside the book.
SKIPPED_DIRECTORIES = frozenset({".git", ".lake"})
SKIPPED_FILES = frozenset({"lakefile.lean"})

T = TypeVar("T")


class Refused(ValueError):
    """The source cannot be converted as it is."""


class WorkerFailed(RuntimeError):
    """A worker did not do its step, which says nothing about the source."""


@dataclass(frozen=True)
class Options:
    source: Path
    output: Path
    theorem: str | None
    """The indexed theorem of a manuscript, of which the heading is converted."""
    apply: bool


# The source


@dataclass(frozen=True)
class SourceFile:
    """A file of the source, as it was when it was read."""

    path: Path
    rel_path: Path
    mode: int
    raw: bytes
    text: str
    """What Lean reads: without a byte order mark, and with line feeds alone."""

    def position(self, byte: int) -> str:
        """Where the byte `byte` of the text stands, as Lean says it: the line, and the characters
        before it in the line. Raises `ValueError` if no character begins there."""
        encoded = self.text.encode("utf-8")
        if byte > len(encoded):
            raise ValueError(f"{self.path} has no byte {byte}")
        lines = encoded[:byte].decode("utf-8").split("\n")
        return f"{self.path}:{len(lines)}:{len(lines[-1])}"


def read_source(path: Path, rel_path: Path) -> SourceFile:
    try:
        # Without O_NONBLOCK, opening a pipe waits for its other end.
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    except OSError as error:
        if error.errno == errno.ELOOP:
            raise Refused(f"{path} is a symbolic link: the conversion reads only the book's own files") from error
        raise
    with os.fdopen(descriptor, "rb") as file:
        before = os.fstat(descriptor)
        if not stat.S_ISREG(before.st_mode):
            raise Refused(f"{path} is no regular file")
        raw = file.read()
        after = os.fstat(descriptor)
    if (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns) or len(raw) != after.st_size:
        raise OSError(f"{path} was changed while it was read: start again")
    try:
        text = normalize_bytes(raw).text
    except ConflictError as error:
        raise Refused(f"{path}: {error}") from error
    source = SourceFile(path, rel_path, stat.S_IMODE(before.st_mode), raw, text)
    lone = text.find("\r")
    if lone >= 0:
        raise Refused(f"{source.position(len(text[:lone].encode('utf-8')))}: a carriage return without a line feed, "
                      "which Lean does not read as a line's end")
    return source


def module_name(rel_path: Path) -> str:
    """The module that the file at `rel_path` in a book is. The worker checks each part of the name."""
    parts = rel_path.with_suffix("").parts
    for part in parts:
        if "." in part:
            raise Refused(f"{rel_path}: `{part}` cannot be part of a module's name, which has no point. "
                          "Rename the file or the directory")
    return ".".join(parts)


def check_distinct(rel_paths: Sequence[Path]) -> None:
    """Refuses two names that a file system may take for one, since the copy would lose a file there."""
    found: dict[str, Path] = {}
    for rel_path in rel_paths:
        # Every directory on the way counts too: `Part/A.lean` and `part/B.lean` would come together.
        for path in (rel_path, *rel_path.parents[:-1]):
            other = found.setdefault(unicodedata.normalize("NFC", str(path)).casefold(), path)
            if other != path:
                raise Refused(f"{other} and {path} are the same name for some file systems: rename one of them")


def read_book(source: Path) -> dict[str, SourceFile]:
    """The book's files by module, in the order of the names: all Lean files of the directory `source`,
    or the one file that it is."""
    if source.is_symlink():
        raise Refused(f"{source} is a symbolic link: give the book's own file or directory")
    if not source.is_dir():
        if source.suffix != ".lean" and source.exists():
            raise Refused(f"{source} is no Lean file. A manuscript of an indexed theorem needs --theorem")
        return {module_name(Path(source.name)): read_source(source, Path(source.name))}
    rel_paths: list[Path] = []

    def fail(error: OSError) -> None:
        raise error

    for directory, directories, names in os.walk(source, onerror=fail):
        directories[:] = [name for name in directories if name not in SKIPPED_DIRECTORIES]
        for name in directories:
            if Path(directory, name).is_symlink():
                raise Refused(f"{Path(directory, name)} is a symbolic link: the conversion reads only the book's own files")
        rel_paths += [Path(directory, name).relative_to(source) for name in names
                      if name.endswith(".lean") and name not in SKIPPED_FILES]
    if not rel_paths:
        raise Refused(f"{source} has no Lean file")
    check_distinct(rel_paths)
    modules = {module_name(rel_path): rel_path for rel_path in rel_paths}
    seen: dict[tuple[int, int], Path] = {}
    for rel_path in modules.values():
        status = os.lstat(source / rel_path)
        other = seen.setdefault((status.st_dev, status.st_ino), rel_path)
        if other != rel_path:
            raise Refused(f"{source / rel_path} is the same file as {source / other}, by a hard link")
    return {name: read_source(source / modules[name], modules[name]) for name in sorted(modules)}


# The workers


@dataclass(frozen=True)
class Fault:
    """A fault that is no period, at a byte of the text that the worker was given."""

    byte: int
    message: str


@dataclass(frozen=True)
class Deletion:
    """A period taken out, and where its sentence begins, as bytes of the text the worker was given."""

    start: int
    dot: int


@dataclass(frozen=True)
class Inventory:
    imports: tuple[tuple[str, ...], ...]


@dataclass(frozen=True)
class RefusedModule:
    module: str
    fault: Fault


@dataclass(frozen=True)
class Converted:
    text: str
    deletions: tuple[Deletion, ...]
    faults: tuple[Fault, ...]


@dataclass(frozen=True)
class ConvertedHeading:
    converted: Converted
    proof: int
    """The byte of the converted text at which the heading ends."""


@dataclass(frozen=True)
class Stopped:
    fault: Fault
    faults: tuple[Fault, ...]


Reply = Inventory | RefusedModule | Converted | ConvertedHeading | Stopped


def _fields(value: object, *names: str) -> tuple[object, ...]:
    if not isinstance(value, dict) or set(value) != set(names):
        raise ValueError(f"expected an object of {', '.join(names)}")
    return tuple(value[name] for name in names)


def _list(value: object, item: Callable[[object], T]) -> tuple[T, ...]:
    if not isinstance(value, list):
        raise ValueError("expected a list")
    return tuple(item(element) for element in value)


def _text(value: object) -> str:
    if not isinstance(value, str):
        raise ValueError("expected a text")
    return value


def _natural(value: object) -> int:
    if not isinstance(value, int) or isinstance(value, bool) or value < 0:
        raise ValueError("expected a natural number")
    return value


def _fault(value: object) -> Fault:
    byte, message = _fields(value, "byte", "message")
    return Fault(_natural(byte), _text(message))


def _deletion(value: object) -> Deletion:
    start, dot = _fields(value, "start", "dot")
    return Deletion(_natural(start), _natural(dot))


def _converted(text: object, deletions: object, faults: object) -> Converted:
    return Converted(_text(text), _list(deletions, _deletion), _list(faults, _fault))


def read_reply(encoded: bytes, job: str) -> Reply:
    """The reply to the request `job` (`Reply` in `ArtaCli/ConvertPeriods.lean`), or `ValueError`."""
    version, answered, body = _fields(json.loads(encoded.decode("utf-8")), "version", "job", "body")
    if version != PROTOCOL_VERSION or answered != job:
        raise ValueError(f"expected version {PROTOCOL_VERSION} of the job {job}, not version {version} of {answered}")
    if not isinstance(body, dict) or len(body) != 1:
        raise ValueError("expected one answer")
    [(kind, fields)] = body.items()
    match kind:
        case "inventory":
            [imports] = _fields(fields, "imports")
            return Inventory(_list(imports, lambda names: _list(names, _text)))
        case "refused":
            module, fault = _fields(fields, "module", "fault")
            return RefusedModule(_text(module), _fault(fault))
        case "converted":
            return _converted(*_fields(fields, "text", "deletions", "faults"))
        case "heading":
            text, deletions, faults, proof = _fields(fields, "text", "deletions", "faults", "proof")
            return ConvertedHeading(_converted(text, deletions, faults), _natural(proof))
        case "stopped":
            fault, faults = _fields(fields, "fault", "faults")
            return Stopped(_fault(fault), _list(faults, _fault))
    raise ValueError(f"unknown answer {kind!r}")


Worker = Callable[[Path, Path], None]
"""Answers the request in the first file with a reply in the second, or raises `WorkerFailed`."""


@dataclass(frozen=True)
class Workers:
    book: Worker
    heading: Worker


@dataclass(frozen=True)
class Process:
    """A worker that is a program: `command`, followed by the names of the two files."""

    command: tuple[str | Path, ...]
    cwd: Path
    env: Mapping[str, str]
    seconds: float = WORKER_SECONDS

    def __call__(self, request: Path, reply: Path) -> None:
        # What a book's own code prints is no part of the reply. It is shown only if the worker fails.
        with tempfile.TemporaryFile() as output:
            try:
                status = processes.run([*self.command, request, reply], cwd=self.cwd, env=self.env,
                                       timeout=self.seconds, stdout=output, stderr=subprocess.STDOUT).returncode
            except subprocess.TimeoutExpired as error:
                raise WorkerFailed(f"it did not end within {self.seconds:g} seconds") from error
            except OSError as error:
                raise WorkerFailed(f"it cannot be started: {error}") from error
            if status != 0:
                output.seek(max(0, output.seek(0, os.SEEK_END) - SHOWN_OUTPUT_BYTES))
                shown = output.read().decode("utf-8", "replace").strip()
                raise WorkerFailed(f"it ended with status {status}:\n{shown}")


def book_worker() -> Process:
    """The checker's own program, with its own installed modules and none of the caller's settings."""
    env = {name: value for name, value in git_environment().items()
           if not name.startswith(("LEAN_", "LAKE_", "ARTA_")) and name != "ELAN_TOOLCHAIN"}
    env |= {"ARTA_LEAN_CHECKER": str(ROOT), "LEAN_NUM_THREADS": "2", "LEAN_ABORT_ON_PANIC": "1"}
    return Process((ROOT / ".lake/build/bin/arta-lean", "convert-periods", "--worker"), ROOT, env)


def heading_worker(request: Path, reply: Path) -> None:
    """Reads the heading as the check of a manuscript does, after the same check of the installed corpus."""
    def convert(sysroot: Path) -> None:
        command = (sysroot / "bin/lean", "--run", ROOT / "scripts/ConvertHeading.lean")
        Process(command, ROOT, release_environment())(request, reply)

    after_corpus_check(ROOT, convert)


def ask(worker: Worker, place: Path, job: str, kind: str, **fields: object) -> Reply:
    """What `worker` replies to the request `kind` of the fields `fields`. The files are in a directory
    of their own under `place`."""
    folder = Path(tempfile.mkdtemp(dir=place))
    request, reply = folder / "request.json", folder / "reply.json"
    request.write_text(json.dumps({"version": PROTOCOL_VERSION, "job": job, "body": {kind: fields}}), encoding="utf-8")
    try:
        worker(request, reply)
        return read_reply(reply.read_bytes(), job)
    except FileNotFoundError as error:
        raise WorkerFailed(f"the worker for {job} wrote no reply") from error
    except WorkerFailed as error:
        raise WorkerFailed(f"the worker for {job} failed: {error}") from error
    except (json.JSONDecodeError, UnicodeDecodeError) as error:
        raise WorkerFailed(f"the worker for {job} wrote a reply that cannot be read: {error}") from error


# The conversion


@dataclass(frozen=True)
class Located:
    """A fault that is no period, and where it is in the source."""

    position: str
    message: str

    def summary(self) -> str:
        return f"{self.position}: {next(iter(self.message.splitlines()), '')}"


@dataclass(frozen=True)
class ConvertedFile:
    source: SourceFile
    data: bytes
    periods: int
    faults: tuple[Located, ...]


def located(source: SourceFile, faults: Sequence[Fault]) -> tuple[Located, ...]:
    return tuple(Located(source.position(fault.byte), fault.message) for fault in faults)


def converted_file(source: SourceFile, reply: Converted) -> ConvertedFile:
    """`source` without the periods that `reply` names. Raises `ValueError` if one of them is no point of
    it, or if the worker was left with another text."""
    original = normalize_bytes(source.raw)
    edits = []
    for deletion in reply.deletions:
        if deletion.start >= deletion.dot:
            raise ValueError(f"the period at byte {deletion.dot} comes before its sentence")
        dot = original.kept_byte_to_raw_byte(deletion.dot)
        edits.append(DotEdit(str(source.path), "period", original.kept_byte_to_raw_byte(deletion.start), dot + 1, dot,
                             original.raw_byte_to_line(dot)))
    data = rewrite(source.raw, edits)
    if restore_bytes(data, edits) != source.raw or normalize_bytes(data).text != reply.text:
        raise ValueError("the text without the periods is another than the worker's")
    return ConvertedFile(source, data, len(edits), located(source, reply.faults))


def converted_heading(source: SourceFile, reply: ConvertedHeading) -> ConvertedFile:
    """`source` without the periods of its heading. Raises `ValueError` if the reply changes the proof."""
    result = converted_file(source, reply.converted)
    proof = reply.proof + result.periods
    if any(deletion.dot >= proof for deletion in reply.converted.deletions):
        raise ValueError("a period of the proof was taken out")
    start = normalize_bytes(source.raw).kept_byte_to_raw_byte(proof)
    if result.data[start - result.periods:] != source.raw[start:]:
        raise ValueError("the proof was changed")
    return result


def count(number: int, thing: str) -> str:
    return f"{number} {thing}" if number == 1 else f"{number} {thing}s"


def stopped(source: SourceFile, reply: Stopped, earlier: Sequence[Located]) -> Refused:
    [fault] = located(source, [reply.fault])
    lines = [f"{fault.position}: {fault.message}", "The conversion stopped there, and nothing was written."]
    before = (*earlier, *located(source, reply.faults))
    if before:
        are = "It may be the cause" if len(before) == 1 else "One of them may be the cause"
        lines += [f"{count(len(before), 'fault')} of the source came before it. {are}:",
                  *(fault.summary() for fault in before)]
    return Refused("\n".join(lines))


def conversion_order(imports: Mapping[str, Sequence[str]]) -> tuple[str, ...]:
    """The modules, each after those it imports, and by name where that leaves a choice."""
    sorter = TopologicalSorter(imports)
    sorter.prepare()
    order: list[str] = []
    while sorter.is_active():
        ready = sorted(sorter.get_ready())
        sorter.done(*ready)
        order += ready
    return tuple(order)


def imports_of(book: Mapping[str, SourceFile], worker: Worker, place: Path) -> dict[str, tuple[str, ...]]:
    """The book's modules that each module imports."""
    files = [{"module": name, "path": str(file.path), "text": file.text} for name, file in book.items()]
    reply = ask(worker, place, "the book's imports", "inventory", files=files)
    match reply:
        case Inventory(imports) if len(imports) == len(book) and all(name in book for names in imports for name in names):
            return dict(zip(book, imports, strict=True))
        case RefusedModule(module, fault) if module in book:
            [refusal] = located(book[module], [fault])
            raise Refused(f"{refusal.position}: {refusal.message}")
    raise WorkerFailed("the worker for the book's imports answered another question")


def convert_book(book: Mapping[str, SourceFile], worker: Worker, place: Path,
                 say: Callable[[str], None]) -> tuple[ConvertedFile, ...]:
    """Converts each file of the book after those it imports, since they may declare its notation."""
    say(f"reading the imports of {count(len(book), 'file')}")
    imports = imports_of(book, worker, place)
    try:
        order = conversion_order(imports)
    except CycleError as error:
        cycle = " imports ".join(str(book[name].path) for name in reversed(error.args[1]))
        raise Refused(f"the files import each other: {cycle}") from error
    imported = {name for names in imports.values() for name in names}
    compiled = {name: place / f"{number}.olean" for number, name in enumerate(order)}
    loaded: dict[str, frozenset[str]] = {}
    done: dict[str, ConvertedFile] = {}
    for number, name in enumerate(order, 1):
        source = book[name]
        say(f"{number} of {len(order)}: {source.rel_path}")
        loaded[name] = frozenset(imports[name]).union(*(loaded[other] for other in imports[name]))
        loads = [other for other in order if other in loaded[name]]
        reply = ask(
            worker, place, name, "module",
            file={"module": name, "path": str(source.path), "text": source.text},
            imports=[{"module": other, "olean": str(compiled[other])} for other in loads],
            olean=str(compiled[name]) if name in imported else None,
            # A command that failed may be the one that declares a notation.
            grammarIsKnown=not any(done[other].faults for other in loads))
        match reply:
            case Converted():
                done[name] = converted_file(source, reply)
            case Stopped():
                raise stopped(source, reply, [fault for file in done.values() for fault in file.faults])
            case _:
                raise WorkerFailed(f"the worker for {name} answered another question")
        if name in imported and not compiled[name].is_file():
            raise WorkerFailed(f"the worker for {name} compiled no module")
    return tuple(done.values())


def convert_heading(source: SourceFile, theorem: str, worker: Worker, place: Path,
                    say: Callable[[str], None]) -> ConvertedFile:
    entry = theorem_entry(theorem)
    say(f"reading the heading of {entry.target} in its chapter, {entry.module}")
    reply = ask(worker, place, entry.target, "heading", target=entry.target, declaring=entry.module, text=source.text)
    match reply:
        case ConvertedHeading():
            return converted_heading(source, reply)
        case Stopped():
            raise stopped(source, reply, [])
    raise WorkerFailed(f"the worker for {entry.target} answered another question")


def report(results: Sequence[ConvertedFile], written: str) -> str:
    """What a conversion did. Its last lines say which faults it leaves, so that nobody takes its end for
    a check of the book."""
    changed = sum(1 for result in results if result.periods)
    lines = [f"{count(sum(result.periods for result in results), 'period')} taken out, in {changed} of "
             f"{count(len(results), 'file')}.", written]
    faulty = [result for result in results if result.faults]
    if faulty:
        faults = [fault for result in faulty for fault in result.faults]
        lines += ["Faults that are no periods, which stay as they are:", *(fault.summary() for fault in faults),
                  f"{count(len(faults), 'fault')} left in {count(len(faulty), 'file')}: `arta-lean check` refuses "
                  "the book until they are repaired. The first is", faults[0].summary()]
    return "\n".join(lines)


def convert(options: Options, workers: Workers, say: Callable[[str], None]) -> str:
    """Converts the source, writes the result if `options` say so, and returns the report."""
    if options.theorem is None:
        book = read_book(options.source)
    else:
        if options.source.is_dir():
            raise Refused(f"{options.source} is a directory: --theorem is for the file of one manuscript, not for a book")
        book = {options.theorem: read_source(options.source, Path(options.source.name))}
    # Also without --apply, so that a preview refuses what the conversion would.
    preflight_new_tree(options.output, [file.rel_path for file in book.values()], protected_sources=[options.source])
    with tempfile.TemporaryDirectory(prefix="arta-convert-periods-") as folder:
        if options.theorem is None:
            results = convert_book(book, workers.book, Path(folder), say)
        else:
            results = (convert_heading(book[options.theorem], options.theorem, workers.heading, Path(folder), say),)
    if not options.apply:
        return report(results, f"Nothing was written. With --apply the {'files go' if len(results) > 1 else 'file goes'} "
                               f"to {options.output}.")
    payloads = [FilePayload(result.source.rel_path, result.data, result.source.mode) for result in results]
    publish_new_tree(options.output, payloads, protected_sources=[options.source])
    return report(results, f"Wrote {count(len(results), 'file')} to {options.output}.")


def run(options: Options, workers: Workers) -> int:
    def say(progress: str) -> None:
        print(f"convert-periods: {progress}", file=sys.stderr, flush=True)

    try:
        print(convert(options, workers, say), flush=True)
    except Refused as error:
        print(error, file=sys.stderr)
        return REFUSED
    except UnknownTheorem as error:
        print(error, file=sys.stderr)
        return UNKNOWN_THEOREM
    except (WorkerFailed, ProcessCleanupError, OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"convert-periods could not be carried out: {error}", file=sys.stderr)
        return FAILED
    return 0


def main(arguments: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(prog="arta-lean convert-periods", allow_abbrev=False)
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--theorem")
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    given = parser.parse_args(arguments)
    return run(Options(given.source, given.output, given.theorem, given.apply), Workers(book_worker(), heading_worker))


if __name__ == "__main__":
    end_with_the_checker()
    sys.exit(run_cli(lambda: main(sys.argv[1:])))
