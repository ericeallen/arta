"""Reuse a trusted module's compiled outputs when nothing its compilation reads has changed.

The key of a compilation is the SHA-256 of everything its compiler reads:

- the compiler: the Lean commit that the invoked `<prefix>/bin/lean --githash` reports (never an
  environment variable: Lake takes LEAN_GITHASH as an override, and `lake env` exports it), the
  toolchain's prefix, which the objects contain (lean.h's assertions name the header), and the
  host's system and machine;
- the exact lean and leanc argument lists and their environment. Each argument is tagged as text,
  as a path in the build's private directory (relative to it, since the directory is new for every
  build) or as a path in the toolchain, and each variable is written as the text around each
  occurrence of the private directory, so no text can spell a path and no two inputs share a key.
  The environment is the build's own without the gate's slot, which the compilers never read
  (build.compiler_environment), so the builds of every slot share one store;
- the module's source bytes;
- the name and output digest of every local module in its import closure, the only other files
  the compiler may read (the build's `lean --deps` check refuses any other import).

These are the components of Lake's own input hash. Lake caches its own build artifacts. This
build runs its compiler outside Lake, so it computes its own key. The key leaves out only the
private directory, so the store keeps no result that names it. A reused output is
then byte-identical to a fresh one if the compiler is deterministic, which a fresh build checks:
under ARTA_RUNTIME_FRESH=1 every module compiles and each output that is already stored must equal
the stored one.

They are all of a compilation's inputs only where no code runs while the module compiles: an
`#eval!` or an elaborator can read any file. So the store keeps and reuses only the compilation of
a source that the build's SourceAudit passed, at the path and with the bytes it read, since
SourceAudit is the check that confines a trusted module to declarative commands.
Any other source, such as the build's probe programs, compiles every time.

The store trusts the user account, as ccache and Bazel's local disk cache do: whoever can write it
can as well rewrite the toolchain, the checkout or the checker binaries, so an entry planted there
is outside its threat model. A toolchain is keyed by its commit and prefix, not by its bytes, as
Lake keys its own: changing an installed toolchain in place is such a write. What the store
promises is that no accident gives a stale answer, and content keying provides that. Two controls
back it: a warm build must answer exactly as a cold one, which the suite checks
(validation/arta-engine/runtime/object_controls.py), and every outward verdict (the release, a
published example, the conformance record) is confirmed by a cold build with the store off,
ARTA_RUNTIME_OBJECTS=off.

The store holds an entry `<the key's first two digits>/<key>` for each key it has stored. An entry
appears whole, by one rename made after its files and then its directory are flushed to the drive,
so a rename that survives a crash or a power loss exposes no file that did not. It is read, in
either mode, by one function that checks every file against the entry's manifest while it holds a
shared lock on the entry, which a prune must take alone, so no prune removes an entry being read.
An entry that fails the check, as one torn by a crash on a drive that broke the write order would,
is never used: the build removes it, compiles the module and stores the module whole.
Entries are written and removed in `.incoming`, and the store's one deletion removes only a
directory it made there, following no link. A prune examines only the 256 shard names and
`.incoming`, so it never lists or reads anything else in the store's directory.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
import contextlib
from dataclasses import dataclass, replace
import errno
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import time
from typing import Final, Literal, TypeVar, get_args

from engine.gate import ProcessesLeftRunning, run_supervised

KEY_VERSION: Final = "arta-runtime-objects-2"
# Every file a compilation leaves beside its destination. The C file is read only by the same
# compilation's leanc step, so it is not kept.
KEPT: Final = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".o")
TRANSIENT: Final = frozenset({".c"})
REQUIRED: Final = frozenset({".olean", ".o"})
FRESH: Final = "ARTA_RUNTIME_FRESH"
# The store's directory, or OFF for a build that neither reads nor writes one, as the cold build
# confirming an outward verdict is; a control that must see misses gives itself an empty one.
LOCATION: Final = "ARTA_RUNTIME_OBJECTS"
OFF: Final = "off"
# A full build keeps about 180 MB, and the sealed and runtime controls' mutations about 1.2 GB
# together (2026-11-29); the limit holds that for two or three versions of the sources.
LIMIT_BYTES: Final = 3 << 30
INCOMING: Final = ".incoming"
KEY: Final = re.compile(r"[0-9a-f]{64}")
# The directories an entry can be in: the first two digits of its key.
SHARDS: Final = tuple(f"{i:02x}" for i in range(256))
# The directories the store makes in INCOMING: an entry being written, one being removed, and
# open_store's probe of write access. What a stopped build left there goes a day later.
Temporary = Literal["entry", "pruned", "probe"]
TEMPORARY: Final = re.compile(rf"(?:{'|'.join(get_args(Temporary))})-[0-9a-f]{{16}}")
STALE_SECONDS: Final = 86400

Command = tuple[str | Path, ...]
# One Lean or leanc invocation, including native optimization of a large generated C file.
COMPILE_SECONDS: Final = 30 * 60
K = TypeVar("K")
# Compiler exits, timeouts and surviving children are reported in module order like store failures.
Failure = subprocess.CalledProcessError | subprocess.TimeoutExpired | ProcessesLeftRunning | ValueError | OSError
FAILURES: Final[tuple[type[Failure], ...]] = get_args(Failure)


@dataclass(frozen=True)
class Compiler:
    """Identity of the pinned Lean compiler and host platform included in every object key."""
    githash: str
    system: str
    machine: str
    prefix: Path


@dataclass(frozen=True)
class Compilation:
    """One module's compilation: its commands and everything they read."""

    name: str
    stem: Path  # each output is the stem's name plus a suffix in KEPT
    source: Path
    commands: tuple[Command, ...]
    imports: Mapping[str, str]  # every local module in the import closure, to its output digest


@dataclass(frozen=True)
class Compiled:
    """Result of compiling or reusing one module: output digest, compiler messages, reuse flag."""
    digest: str
    messages: bytes
    reused: bool


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def outputs_digest(files: Mapping[str, str]) -> str:
    return sha256(json.dumps(sorted(files.items())).encode())


@dataclass(frozen=True)
class Manifest:
    """JSON manifest written beside a cached entry's outputs to verify integrity on every read."""
    key: str  # the key the entry was stored under
    files: Mapping[str, str]  # suffix to SHA-256
    messages: str
    digest: str

    def encode(self) -> bytes:
        return json.dumps({"key": self.key, "files": dict(self.files), "messages": self.messages,
                           "digest": self.digest}, sort_keys=True).encode()

    @staticmethod
    def decode(data: bytes, where: Path) -> Manifest:
        value = json.loads(data)
        files = value.get("files") if isinstance(value, dict) else None
        if (not isinstance(value, dict) or set(value) != {"key", "files", "messages", "digest"}
                or not all(isinstance(value[k], str) for k in ("key", "messages", "digest"))
                or not isinstance(files, dict) or not REQUIRED <= set(files) <= set(KEPT)
                or not all(isinstance(v, str) for v in files.values())):
            raise ValueError(f"malformed object manifest {where}")
        return Manifest(value["key"], files, value["messages"], value["digest"])


@dataclass(frozen=True)
class Stored:
    """An entry's messages and the bytes of its outputs, each checked against its manifest."""

    digest: str
    messages: bytes
    contents: Mapping[str, bytes]  # suffix to the output's bytes


def hashes(contents: Mapping[str, bytes]) -> dict[str, str]:
    return {suffix: sha256(data) for suffix, data in contents.items()}


@dataclass(frozen=True)
class Unusable:
    """An entry that cannot be used: a file it needs is missing, or what it holds differs from its
    manifest or from the key it is read under."""

    reason: str


def verified(entry: Path) -> Stored | Unusable:
    """An entry's contents, each file matching its manifest, stored under the key the entry is read
    under; or why the entry cannot be used. An entry appears whole, by one rename, so one that lacks
    a file is as damaged as one whose file differs. Any other failure to read it, such as a refused
    permission or an I/O error, says nothing about the entry and is raised."""
    try:
        data = (entry / "manifest.json").read_bytes()
        manifest = Manifest.decode(data, entry)
        contents = {suffix: (entry / suffix[1:]).read_bytes() for suffix in manifest.files}
        messages = (entry / "messages").read_bytes()
    except FileNotFoundError as error:
        return Unusable(f"{error.filename} is missing")
    except ValueError:  # what decode raises for a manifest that is no JSON or not one of ours
        return Unusable("its manifest does not parse")
    actual = hashes(contents)
    if (actual != manifest.files or sha256(messages) != manifest.messages
            or outputs_digest(actual) != manifest.digest or manifest.key != entry.name):
        return Unusable("its files do not match their manifest")
    return Stored(manifest.digest, messages, contents)


@contextlib.contextmanager
def locked(entry: Path, operation: int) -> Iterator[bool]:
    """Hold the flock `operation` on an entry's directory while the block runs. Readers share the
    lock and a prune takes it alone, so no prune removes an entry being read. The block gets False
    where there is no entry, where the operation has LOCK_NB and another holds the lock, or where a
    prune moved the entry away before it was locked."""
    try:
        directory = os.open(entry, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    except FileNotFoundError:
        yield False
        return
    try:
        yield holds(entry, directory, operation)
    finally:
        os.close(directory)  # which releases the lock


def holds(entry: Path, directory: int, operation: int) -> bool:
    """Take the lock on the open directory; whether `entry` still names it."""
    try:
        fcntl.flock(directory, operation)
        return os.path.samestat(os.lstat(entry), os.fstat(directory))
    except (BlockingIOError, FileNotFoundError):
        return False


def write_durably(path: Path, data: bytes, mode: int) -> None:
    """Create `path` holding `data`, flushed from the system's cache to the drive. It is never an
    existing file or a link."""
    with open(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode), "wb") as file:
        file.write(data)
        file.flush()
        os.fsync(file.fileno())


def renamed(source: Path, target: Path) -> bool:
    """Rename the directory `source` to `target`; False where `target` is already there."""
    try:
        source.rename(target)
    except OSError as error:
        if error.errno not in (errno.ENOTEMPTY, errno.EEXIST):
            raise
        return False
    return True


def flush_directory(directory: Path) -> None:
    """Flush a directory's entries to the drive, and on Darwin, whose fsync leaves what it wrote in
    the drive's own cache, empty that cache too, which holds the files flushed before it."""
    descriptor = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        if sys.platform == "darwin":
            fcntl.fcntl(descriptor, fcntl.F_FULLFSYNC)
        else:
            os.fsync(descriptor)
    finally:
        os.close(descriptor)


@dataclass(frozen=True)
class Store:
    """The content-keyed objects under `root`; with no root, every compilation runs."""

    root: Path | None
    fresh: bool
    compiler: Compiler
    work: Path
    env: Mapping[str, str]
    audited: Mapping[Path, str]  # each source the build's SourceAudit passed, and the SHA-256 of what it read

    def _argument(self, value: str | Path) -> tuple[str, str]:
        """An argument tagged by what it is, so that no text reads as a path."""
        if isinstance(value, str):
            return ("text", value)
        if value.is_relative_to(self.work):
            return ("work", value.relative_to(self.work).as_posix())
        if value.is_relative_to(self.compiler.prefix):
            return ("toolchain", str(value))
        raise ValueError(f"compiler argument outside the build and its toolchain: {value}")

    def key(self, job: Compilation) -> str:
        return self._key(job, sha256(job.source.read_bytes()))

    def _key(self, job: Compilation, source: str) -> str:
        record = {
            "version": KEY_VERSION, "lean": self.compiler.githash, "toolchain": str(self.compiler.prefix),
            "platform": [self.compiler.system, self.compiler.machine],
            "commands": [[self._argument(arg) for arg in command] for command in job.commands],
            # Each value is the text around each occurrence of the private directory.
            "environment": sorted((k, v.split(str(self.work))) for k, v in self.env.items()),
            "source": source, "imports": sorted(job.imports.items()),
        }
        return sha256(json.dumps(record, sort_keys=True).encode())

    def compile(self, job: Compilation) -> Compiled:
        """Reuse a verified cached entry when enabled and audited; else compile and store/verify."""
        source = sha256(job.source.read_bytes())
        if self.root is None or self.audited.get(job.source) != source:
            return compile_now(job, self.env)[0]
        key = self._key(job, source)
        entry = self.root / key[:2] / key
        if not self.fresh and (stored := self._read(entry, job)) is not None:
            for suffix, data in stored.contents.items():
                (job.stem.parent / (job.stem.name + suffix)).write_bytes(data)
            return Compiled(stored.digest, stored.messages, True)
        compiled, contents = compile_now(job, self.env)
        stored = self._read(entry, job) if self.fresh else None
        if stored is None:
            self._keep(entry, job, contents, compiled)
        elif (stored.digest, stored.messages) != (compiled.digest, compiled.messages):
            raise ValueError(f"{job.name}: a fresh compilation differs from the objects stored in {entry}")
        return compiled

    def _read(self, entry: Path, job: Compilation) -> Stored | None:
        """The entry, each of its files checked against its manifest, or None if there is none or it
        cannot be used, when it is removed. No prune removes an entry while this holds its lock, and
        this marks a usable one used, so that the prunes of builds running now keep it."""
        with locked(entry, fcntl.LOCK_SH) as present:
            found = verified(entry) if present else None
            if isinstance(found, Stored):
                os.utime(entry)
        if isinstance(found, Unusable):
            self._discard(entry, job.name, found)
            return None
        return found

    def _discard(self, entry: Path, name: str, unusable: Unusable) -> None:
        """Remove an entry that cannot be used, if it still cannot and no other build holds it, so
        that this build's compilation of the module replaces it. Removing it is maintenance: where
        it fails, the entry stays for a later build, and the module compiles either way."""
        try:
            removed = self._remove_entry(entry, lambda: isinstance(verified(entry), Unusable))
        except OSError as error:
            print(f"{name}: could not remove stored objects {entry} ({unusable.reason}): {error}; "
                  "compiling the module", flush=True)
            return
        if removed:
            print(f"{name}: removed stored objects {entry} ({unusable.reason}); compiling the module", flush=True)
        else:
            print(f"{name}: left stored objects {entry} ({unusable.reason}), which another build holds "
                  "or has replaced; compiling the module", flush=True)

    def _keep(self, entry: Path, job: Compilation, contents: Mapping[str, bytes], compiled: Compiled) -> None:
        """Store a compilation under its key, unless its result names the private build directory,
        which the key leaves out, or another build stored the key first. Storing is an optimization:
        where the disk is full or writing fails otherwise, the module stays compiled and the build
        says so."""
        work = os.fsencode(self.work)
        if work in compiled.messages or any(work in data for data in contents.values()):
            return
        try:
            self._publish(entry, contents, compiled)
        except OSError as error:
            print(f"{job.name}: objects not stored ({error}); the build goes on", flush=True)

    def _publish(self, entry: Path, contents: Mapping[str, bytes], compiled: Compiled) -> None:
        """Write an entry in a temporary of its own, each file and then the directory flushed to the
        drive, and rename it into place, unless another build stored the key first. A failure
        removes the temporary, as far as it can, before it is raised."""
        with self._attempt("entry") as incoming:
            for suffix, data in contents.items():
                write_durably(incoming / suffix[1:], data, 0o444)
            write_durably(incoming / "messages", compiled.messages, 0o666)
            manifest = Manifest(entry.name, hashes(contents), sha256(compiled.messages), compiled.digest)
            write_durably(incoming / "manifest.json", manifest.encode(), 0o666)
            flush_directory(incoming)
            entry.parent.mkdir(exist_ok=True)
            stored = renamed(incoming, entry)  # the single atomic step: a reader sees all of an entry or none
        if not stored:
            self._remove(incoming)  # another build stored the same key first

    def prune(self, since: float, limit: int = LIMIT_BYTES) -> None:
        """Remove the least recently used entries beyond the limit, never one used since `since`
        (when this build started) or being read, and what stopped builds left a day ago or more."""
        if self.root is None:
            return
        scratch = self._scratch()
        entries = sorted(self._entries())
        total = sum(size for _, size, _ in entries)
        for used, size, entry in entries:
            if total <= limit or used >= since:
                break
            if self._evict(entry, since):
                total -= size
        for stale in list(scratch.iterdir()):
            with contextlib.suppress(FileNotFoundError):  # another prune removed it first
                if (TEMPORARY.fullmatch(stale.name) and not stale.is_symlink() and stale.is_dir()
                        and stale.lstat().st_mtime < time.time() - STALE_SECONDS):
                    self._remove(stale)

    def _entries(self) -> list[tuple[float, int, Path]]:
        """Each entry's last use, size and path. An entry is a directory named by its key, in one
        named by the key's first two digits, and neither is a link: nothing else is the store's. So
        this examines only the 256 shard names and lists only shards, never the store's directory:
        whatever else is there, however unreadable, is not the store's and is never touched."""
        assert self.root is not None
        found = []
        for name in SHARDS:
            shard = self.root / name
            try:
                if not stat.S_ISDIR(shard.lstat().st_mode):  # a link is not a directory to lstat
                    continue
            except FileNotFoundError:
                continue
            for entry in shard.iterdir():
                if (KEY.fullmatch(entry.name) and entry.name[:2] == shard.name and not entry.is_symlink()
                        and entry.is_dir()):
                    with contextlib.suppress(FileNotFoundError):  # pruned since it was listed
                        found.append((entry.lstat().st_mtime, sum(f.lstat().st_size for f in entry.iterdir()), entry))
        return found

    def _evict(self, entry: Path, since: float) -> bool:
        """Remove an entry, unless a build is reading it or has used it since `since`."""
        return self._remove_entry(entry, lambda: entry.lstat().st_mtime < since)

    def _remove_entry(self, entry: Path, removable: Callable[[], bool]) -> bool:
        """Remove an entry if no build is reading it and `removable()` holds while it is locked;
        whether it was removed."""
        with locked(entry, fcntl.LOCK_EX | fcntl.LOCK_NB) as present:
            if not present or not removable():
                return False
            with self._attempt("pruned") as holder:
                entry.rename(holder / "entry")
        self._remove(holder)
        return True

    def _scratch(self) -> Path:
        """The store's own directory for entries being written or removed: never a link."""
        assert self.root is not None
        scratch = self.root / INCOMING
        scratch.mkdir(parents=True, exist_ok=True)
        if scratch.is_symlink():
            raise ValueError(f"{scratch} is a link; the object store writes and removes only in its own directory")
        return scratch

    def _temporary(self, kind: Temporary) -> Path:
        temporary = self._scratch() / f"{kind}-{secrets.token_hex(8)}"
        temporary.mkdir()
        return temporary

    @contextlib.contextmanager
    def _attempt(self, kind: Temporary) -> Iterator[Path]:
        """A new temporary for the block. Where the block fails with an OSError, the temporary is
        removed, as far as it can be, before the error is raised."""
        temporary = self._temporary(kind)
        try:
            yield temporary
        except OSError:
            with contextlib.suppress(OSError):  # what stays, the prunes' day-old sweep removes
                self._remove(temporary)
            raise

    def _remove(self, temporary: Path) -> None:
        """The store's one deletion. It removes only a temporary of its own: a directory, not a link,
        named as the store names them, in its scratch directory."""
        if temporary.parent != self._scratch() or not TEMPORARY.fullmatch(temporary.name) or temporary.is_symlink():
            raise ValueError(f"the object store removes only its own temporaries, not {temporary}")
        shutil.rmtree(temporary)  # which follows no link inside it (shutil.rmtree.avoids_symlink_attacks)


def open_store(compiler: Compiler, work: Path, env: Mapping[str, str], audited: Mapping[Path, str]) -> Store:
    """The shared store, or none where it is off or this process may not write it."""
    # Each setting is read by its literal name: outside engine/gate.py a variable read by a computed
    # name is refused as an allowlist (tests/test_gate_environment.py). OpenStoreTests sets them by
    # FRESH and LOCATION, so a literal that drifts from its constant fails there.
    fresh = os.environ.get("ARTA_RUNTIME_FRESH", "")
    if fresh not in ("", "1"):
        raise ValueError(f"{FRESH} must be 1 or unset, not {fresh!r}")
    location = os.environ.get("ARTA_RUNTIME_OBJECTS") or str(Path.home() / ".cache/arta-runtime-objects")
    if location == OFF:
        return Store(None, fresh == "1", compiler, work, env, audited)
    if not Path(location).is_absolute():
        raise ValueError(f"{LOCATION} must be an absolute path or {OFF}, not {location!r}")
    store = Store(Path(location), fresh == "1", compiler, work, env, audited)
    try:
        store._remove(store._temporary("probe"))
    except OSError as error:  # a refused permission, a full disk, a spent quota
        print(f"Object store unavailable ({error}): compiling every module", flush=True)
        return replace(store, root=None)
    return store


def compile_now(job: Compilation, env: Mapping[str, str]) -> tuple[Compiled, dict[str, bytes]]:
    """Run a compilation: its result, and the bytes of each output it keeps."""
    messages = run(job, env)
    contents = {suffix: path.read_bytes() for suffix, path in produced(job).items()}
    return Compiled(outputs_digest(hashes(contents)), messages, False), contents


def run(job: Compilation, env: Mapping[str, str]) -> bytes:
    """Run each command in `job.commands`, concatenating stdout/stderr and raising on failure."""
    messages = b""
    for command in job.commands:
        done = run_supervised(command, env=env, timeout=COMPILE_SECONDS,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        messages += done.stdout
        if done.returncode:
            raise subprocess.CalledProcessError(done.returncode, command, output=messages)
    return messages


def produced(job: Compilation) -> dict[str, Path]:
    """Collect kept compiler outputs beside `job.stem`, rejecting unexpected or missing suffixes."""
    prefix = job.stem.name + "."
    files: dict[str, Path] = {}
    for path in job.stem.parent.iterdir():
        if not path.name.startswith(prefix) or path == job.source:
            continue
        suffix = path.name[len(job.stem.name):]
        if suffix in TRANSIENT:
            continue
        if suffix not in KEPT:
            raise ValueError(f"{job.name}: unexpected compiler output {path.name}")
        files[suffix] = path
    if not REQUIRED <= files.keys():
        raise ValueError(f"{job.name}: compiler left no {sorted(REQUIRED - files.keys())}")
    return files


def compile_in_order(order: Sequence[K], imports: Mapping[K, frozenset[K]],
                     compile_one: Callable[[K, Mapping[K, Compiled]], Compiled], workers: int,
                     report: Callable[[K, Compiled | Failure], None]) -> dict[K, Compiled]:
    """Compile up to `workers` independent modules at once, each after everything it imports, and
    report what compiling them one at a time in `order` would.

    `compile_one` receives the results of the module's whole import closure; whatever it raises of
    FAILURES is the module's result. `report` sees each result in `order`, whatever order they
    finish in, up to and including the first failure in `order`, which is raised. After a failure
    only modules before it in `order` start, since one of them may fail too, so which failure comes
    first depends neither on timing nor on what the store held; the running compilations finish,
    and those after it are not reported."""
    closure: dict[K, frozenset[K]] = {}
    for module in order:
        if not imports[module] <= closure.keys():
            raise ValueError(f"{module} comes before one of its imports")
        closure[module] = imports[module].union(*(closure[d] for d in imports[module]))
    if closure.keys() != imports.keys() or len(order) != len(closure):
        raise ValueError("the order must list each module once")
    position = {module: index for index, module in enumerate(order)}
    sorter = TopologicalSorter(imports)
    sorter.prepare()
    done: dict[K, Compiled] = {}
    first = len(order)  # the position in `order` of the first failure, once there is one
    failure: Failure | None = None
    reported = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        running: dict[Future[Compiled], K] = {}
        while True:
            for module in sorter.get_ready():
                if position[module] < first:
                    dependencies = {d: done[d] for d in closure[module]}
                    running[pool.submit(compile_one, module, dependencies)] = module
            if not running:
                break
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                module = running.pop(future)
                try:
                    done[module] = future.result()
                except FAILURES as error:
                    if position[module] < first:
                        first, failure = position[module], error
                else:
                    sorter.done(module)
            while reported < first and order[reported] in done:
                report(order[reported], done[order[reported]])
                reported += 1
    if failure is not None:
        report(order[first], failure)
        raise failure
    return done
