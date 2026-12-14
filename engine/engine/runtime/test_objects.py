"""The object store's key and reuse, and the parallel compile order, with a stand-in compiler."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping
import contextlib
from dataclasses import replace
import errno
import fcntl
import io
import json
import os
from pathlib import Path
import random
import shutil
import string
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import unittest
import unittest.mock

from engine.gate import SELECTED, SLOT, gated_environment
from engine.runtime import objects
from engine.runtime.build import (REUSE_RECORD, census_gaps, compiler_environment, import_closure,
                                  modified_sources, report_module, reuse_record)

# Writes the olean and object a compilation must leave, from the source and the stored outputs of
# its imports, so a dependent's output changes when an import's does. Like lean.h's assertions, which
# name the header, every object names the compiler's own directory. A source containing "fail" fails
# as Lean would; "noise" makes the output differ on every run, like a nondeterministic compiler;
# "print-path" prints a warning naming the build's C file, as leanc would; "embed-path" writes the
# build's path into the olean; "tmpdir" writes TMPDIR into the object.
COMPILER = """import os, sys
source, stem, *imports = sys.argv[1:]
text = open(source, "rb").read()
if b"fail" in text:
    print(f"{source}: error: failed")
    sys.exit(1)
inputs = b"".join(open(i + ".olean", "rb").read() for i in imports)
noise = os.urandom(8) if b"noise" in text else b""
here = stem.encode() if b"embed-path" in text else b""
there = os.environ.get("TMPDIR", "").encode() if b"tmpdir" in text else b""
open(stem + ".olean", "wb").write(b"olean:" + text + inputs + noise + here)
open(stem + ".c", "wb").write(b"c")
open(stem + ".o", "wb").write(b"object:" + text + os.path.dirname(os.path.abspath(__file__)).encode() + there)
print(f"compiled {os.path.basename(stem)}")
if b"print-path" in text:
    print(f"{stem}.c:1:2: warning: a C compiler names the file it compiles")
"""


class Fixture:
    def __init__(self, root: Path) -> None:
        self.root = root
        self.prefix = self.toolchain("toolchain")
        self.objects = root / "objects"
        self.builds = 0
        self.audited: dict[Path, str] = {}  # the sources a SourceAudit passed, as a build records them

    def toolchain(self, name: str) -> Path:
        """A toolchain prefix holding the stand-in compiler."""
        prefix = self.root / name
        (prefix / "bin").mkdir(parents=True)
        # Run by this interpreter, whatever PATH the store gives it.
        (prefix / "bin/compile").write_text(f"#!{sys.executable}\n{COMPILER}")
        (prefix / "bin/compile").chmod(0o755)
        return prefix

    def store(self, *, fresh: bool = False, prefix: Path | None = None) -> objects.Store:
        """A store over a new private build directory, as each trusted build has."""
        self.builds += 1
        work = self.root / f"work{self.builds}"
        (work / "source").mkdir(parents=True)
        compiler = objects.Compiler("githash", "System", "machine", prefix or self.prefix)
        env = {"PATH": os.defpath, "LEAN_PATH": str(work)}  # the fixed PATH the trusted build gives its compilers
        return objects.Store(self.objects, fresh, compiler, work, env, self.audited)

    def job(self, store: objects.Store, name: str, source: str,
            imports: Mapping[str, objects.Compiled] = {}, *, audited: bool = True) -> objects.Compilation:
        path = store.work / "source" / f"{name}.lean"
        path.write_text(source)
        if audited:
            self.audited[path] = objects.sha256(source.encode())
        stem = store.work / name
        command = (store.compiler.prefix / "bin/compile", path, stem, *(store.work / i for i in sorted(imports)))
        return objects.Compilation(name, stem, path, (command,), {i: c.digest for i, c in imports.items()})

    def entry(self, store: objects.Store, job: objects.Compilation) -> Path:
        key = store.key(job)
        return self.objects / key[:2] / key


def with_variable(store: objects.Store, name: str, value: str) -> objects.Store:
    """The same store, whose compilers get one more variable."""
    return objects.Store(store.root, store.fresh, store.compiler, store.work, {**store.env, name: value},
                         store.audited)


def built_in_slot(store: objects.Store, slot: str, home: Path) -> objects.Store:
    """The same store with the compiler environment the trusted build makes in that gate slot. A
    numbered slot belongs to an installed gate, so the build selects one, and `home` holds none:
    the answer is the same on a machine with a gate installed and on one without."""
    with unittest.mock.patch.dict(os.environ, {SLOT: slot, SELECTED: sys.executable, "HOME": str(home)}):
        gated = gated_environment(LEAN_PATH=str(store.work))
    assert gated[SLOT] == slot  # the build's own environment does carry its slot
    return objects.Store(store.root, store.fresh, store.compiler, store.work, compiler_environment(gated),
                         store.audited)


def outputs(store: objects.Store, name: str) -> dict[str, bytes]:
    return {p.name: p.read_bytes() for p in store.work.iterdir() if p.name.startswith(name + ".")
            and p.suffix != ".lean"}


class StoreTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.fixture = Fixture(Path(temp.name))

    def test_reuse_is_byte_identical_and_replays_messages(self) -> None:
        first = self.fixture.store()
        built = first.compile(self.fixture.job(first, "A", "def a := 1\n"))
        second = self.fixture.store()
        reused = second.compile(self.fixture.job(second, "A", "def a := 1\n"))
        self.assertEqual((built.reused, reused.reused), (False, True))
        self.assertEqual(reused.digest, built.digest)
        self.assertEqual(reused.messages, b"compiled A\n")
        fresh = {k: v for k, v in outputs(first, "A").items() if not k.endswith(".c")}
        self.assertEqual(outputs(second, "A"), fresh)

    def test_one_byte_edit_misses(self) -> None:
        first = self.fixture.store()
        first.compile(self.fixture.job(first, "A", "def a := 1\n"))
        second = self.fixture.store()
        edited = second.compile(self.fixture.job(second, "A", "def a := 2\n"))
        self.assertFalse(edited.reused)

    def test_each_key_component_misses(self) -> None:
        first = self.fixture.store()
        job = self.fixture.job(first, "A", "def a := 1\n")
        key = first.key(job)
        changed = [
            replace(first, compiler=replace(first.compiler, githash="other")),
            replace(first, compiler=replace(first.compiler, machine="other")),
            with_variable(first, "LANG", "C"),
        ]
        self.assertTrue(all(store.key(job) != key for store in changed))
        flags = replace(job, commands=((*job.commands[0], "-DautoImplicit=true"),))
        imports = replace(job, imports={"B": "digest"})
        self.assertNotIn(key, {first.key(flags), first.key(imports)})

    def test_dependent_whose_import_changed_is_rebuilt(self) -> None:
        """Red control: B's source is the same, but A's output changed, so B's key must change."""
        first = self.fixture.store()
        a = first.compile(self.fixture.job(first, "A", "def a := 1\n"))
        first.compile(self.fixture.job(first, "B", "import A\n", {"A": a}))
        second = self.fixture.store()
        a2 = second.compile(self.fixture.job(second, "A", "def a := 2\n"))
        b2 = second.compile(self.fixture.job(second, "B", "import A\n", {"A": a2}))
        self.assertFalse(b2.reused)
        self.assertIn(b"def a := 2", (second.work / "B.olean").read_bytes())

    def test_fresh_build_detects_a_key_that_ignores_imports(self) -> None:
        """With imports left out of the key, the stale B is reused; the standing fresh build refuses it."""
        def blind(store: objects.Store, a: objects.Compiled) -> objects.Compilation:
            return replace(self.fixture.job(store, "B", "import A\n", {"A": a}), imports={})

        first = self.fixture.store()
        first.compile(blind(first, first.compile(self.fixture.job(first, "A", "def a := 1\n"))))
        second = self.fixture.store()
        self.assertTrue(second.compile(blind(second, second.compile(self.fixture.job(second, "A", "def a := 2\n")))).reused)
        self.assertIn(b"def a := 1", (second.work / "B.olean").read_bytes())  # stale
        fresh = self.fixture.store(fresh=True)
        a3 = fresh.compile(self.fixture.job(fresh, "A", "def a := 2\n"))
        with self.assertRaisesRegex(ValueError, "B: a fresh compilation differs from the objects stored"):
            fresh.compile(replace(self.fixture.job(fresh, "B", "import A\n", {"A": a3}), imports={}))

    def test_fresh_build_detects_a_nondeterministic_compiler(self) -> None:
        first = self.fixture.store()
        first.compile(self.fixture.job(first, "A", "-- noise\n"))
        fresh = self.fixture.store(fresh=True)
        with self.assertRaisesRegex(ValueError, "fresh compilation differs"):
            fresh.compile(self.fixture.job(fresh, "A", "-- noise\n"))

    def test_fresh_build_compiles_and_agrees(self) -> None:
        first = self.fixture.store()
        first.compile(self.fixture.job(first, "A", "def a := 1\n"))
        fresh = self.fixture.store(fresh=True)
        self.assertFalse(fresh.compile(self.fixture.job(fresh, "A", "def a := 1\n")).reused)

    def stored_a(self) -> Path:
        """The entry of A, `def a := 1`, which a build stored."""
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        store.compile(job)
        return self.fixture.entry(store, job)

    def recovered(self, fresh: bool = False) -> str:
        """What a build of A printed, which must compile A rather than use its damaged entry and
        store it whole, so that the next build reuses it."""
        store = self.fixture.store(fresh=fresh)
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            self.assertFalse(store.compile(self.fixture.job(store, "A", "def a := 1\n")).reused)
        self.assertEqual(outputs(store, "A")["A.olean"], b"olean:def a := 1\n")
        later = self.fixture.store()
        self.assertTrue(later.compile(self.fixture.job(later, "A", "def a := 1\n")).reused)
        return printed.getvalue()

    def test_a_tampered_entry_is_compiled_again_and_replaced(self) -> None:
        """An entry whose file differs from its manifest is never used: it is removed and its module
        compiled again, and that build stores the module whole. The fresh build finds it too, since
        it reads the stored files, not only their manifest."""
        for fresh in (False, True):
            with self.subTest(fresh=fresh):
                olean = self.stored_a() / "olean"
                olean.chmod(0o644)
                olean.write_bytes(b"tampered")
                self.assertIn("removed stored objects", self.recovered(fresh))

    def test_failure_is_not_stored(self) -> None:
        store = self.fixture.store()
        with self.assertRaises(subprocess.CalledProcessError) as caught:
            store.compile(self.fixture.job(store, "A", "fail\n"))
        self.assertIn(b"error: failed", caught.exception.output)
        self.assertFalse(self.fixture.objects.exists())

    def test_paths_are_keyed_relative_to_the_build(self) -> None:
        first, second = self.fixture.store(), self.fixture.store()
        self.assertNotEqual(first.work, second.work)
        self.assertEqual(first.key(self.fixture.job(first, "A", "x\n")), second.key(self.fixture.job(second, "A", "x\n")))
        outside = self.fixture.job(first, "A", "x\n")
        outside = replace(outside, commands=((*outside.commands[0], Path("/elsewhere/file")),))
        with self.assertRaisesRegex(ValueError, "outside the build and its toolchain"):
            first.key(outside)

    def test_unexpected_output_fails(self) -> None:
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "x\n")
        (store.work / "A.extra").write_text("")
        with self.assertRaisesRegex(ValueError, "unexpected compiler output A.extra"):
            store.compile(job)

    def test_concurrent_stores_of_one_key(self) -> None:
        stores = [self.fixture.store() for _ in range(4)]
        jobs = [self.fixture.job(s, "A", "x\n") for s in stores]
        results: list[objects.Compiled] = []
        threads = [threading.Thread(target=lambda s=s, j=j: results.append(s.compile(j)))
                   for s, j in zip(stores, jobs)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        self.assertEqual(len({r.digest for r in results}), 1)
        self.assertEqual(len(list((self.fixture.objects / objects.INCOMING).iterdir())), 0)

    def test_an_entry_is_on_the_drive_before_it_appears(self) -> None:
        """A rename that survives a power loss must not expose files that did not: each file of an
        entry, and after them its directory, is flushed before the rename that makes the entry
        appear. On Darwin, whose fsync leaves data in the drive's cache, the directory's flush is
        F_FULLFSYNC, which empties that cache."""
        events: list[tuple[str, tuple[int, int]]] = []
        fsync, fcntl_call, rename = os.fsync, fcntl.fcntl, os.rename

        def identity(status: os.stat_result) -> tuple[int, int]:
            return status.st_dev, status.st_ino

        def recorded_fsync(fd: int) -> None:
            events.append(("fsync", identity(os.fstat(fd))))
            fsync(fd)

        def recorded_fcntl(fd: int, command: int, argument: int = 0) -> int:
            if command == getattr(fcntl, "F_FULLFSYNC", None):
                events.append(("full", identity(os.fstat(fd))))
            return fcntl_call(fd, command, argument)

        def recorded_rename(source: str | Path, target: str | Path) -> None:
            rename(source, target)
            events.append(("rename", identity(os.lstat(target))))

        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        with contextlib.ExitStack() as patches:
            for module, name, replacement in ((os, "fsync", recorded_fsync), (fcntl, "fcntl", recorded_fcntl),
                                              (os, "rename", recorded_rename)):
                patches.enter_context(unittest.mock.patch.object(module, name, replacement))
            store.compile(job)
        entry = self.fixture.entry(store, job)
        appeared = events.index(("rename", identity(os.lstat(entry))))
        flushed = events[:appeared]
        files = [identity(path.lstat()) for path in entry.iterdir()]
        self.assertEqual(sorted(path.name for path in entry.iterdir()), ["manifest.json", "messages", "o", "olean"])
        last_file = max((flushed.index(("fsync", file)) for file in files if ("fsync", file) in flushed), default=-1)
        self.assertEqual([file for file in files if ("fsync", file) not in flushed], [], "a file not flushed")
        directory = ("full" if sys.platform == "darwin" else "fsync", identity(os.lstat(entry)))
        self.assertIn(directory, flushed[last_file + 1:], "the directory not flushed after its files")

    def test_a_full_disk_fails_no_compile(self) -> None:
        """Storing is an optimization. Where the disk is full or the quota spent while the store
        makes the entry's shard, makes its temporary or renames it into place, the module's result
        stands, the build says so, and the store keeps no entry and no temporary of the attempt."""
        make, rename = Path.mkdir, Path.rename
        for number, (site, code) in enumerate((site, code) for site in ("shard", "temporary", "rename")
                                              for code in (errno.ENOSPC, errno.EDQUOT)):
            with self.subTest(site=site, error=errno.errorcode[code]):
                store = self.fixture.store()
                job = self.fixture.job(store, "A", f"def a := {number}\n")
                entry = self.fixture.entry(store, job)

                def mkdir(path: Path, mode: int = 0o777, parents: bool = False, exist_ok: bool = False) -> None:
                    if (site, path) == ("shard", entry.parent) or (site == "temporary"
                                                                    and path.name.startswith("entry-")):
                        raise OSError(code, os.strerror(code), str(path))
                    make(path, mode, parents, exist_ok)

                def renamed(path: Path, target: Path) -> Path:
                    if site == "rename" and path.name.startswith("entry-"):
                        raise OSError(code, os.strerror(code), str(path))
                    return rename(path, target)

                printed = io.StringIO()
                with (unittest.mock.patch.object(Path, "mkdir", mkdir),
                      unittest.mock.patch.object(Path, "rename", renamed), contextlib.redirect_stdout(printed)):
                    compiled = store.compile(job)
                self.assertFalse(compiled.reused)
                self.assertEqual(outputs(store, "A")["A.olean"], f"olean:def a := {number}\n".encode())
                self.assertIn(f"A: objects not stored ([Errno {code}]", printed.getvalue())
                self.assertFalse(entry.exists())
                self.assertEqual(list((self.fixture.objects / objects.INCOMING).iterdir()), [])

    def test_a_write_that_fails_fails_no_compile(self) -> None:
        """A failure while writing one of an entry's files leaves the module compiled, and no entry and
        no temporary. A child process with a file size limit, which the compiler's outputs are within
        and the manifest is not, makes the manifest's write fail with EFBIG."""
        script = """if True:
            import json, resource, signal, sys
            from pathlib import Path
            from engine.runtime.test_objects import Fixture
            fixture = Fixture(Path(sys.argv[1]))
            store = fixture.store()
            job = fixture.job(store, "A", "def a := 1\\n")
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)  # so the write fails rather than the process
            # The manifest holds five SHA-256 digests, 320 bytes of hex; every other file is shorter.
            resource.setrlimit(resource.RLIMIT_FSIZE, (256, 256))
            compiled = store.compile(job)
            print(json.dumps({"reused": compiled.reused, "entry": fixture.entry(store, job).exists(),
                              "outputs": sorted(p.stat().st_size for p in store.work.glob("A.*")),
                              "incoming": [p.name for p in (fixture.objects / ".incoming").iterdir()]}))
            """
        child = subprocess.run([sys.executable, "-B", "-c", script, str(self.fixture.root / "child")],
                               cwd=Path(__file__).resolve().parents[2], capture_output=True, text=True, timeout=60)
        self.assertEqual(child.returncode, 0, child.stderr)
        *printed, result = child.stdout.splitlines()
        found = json.loads(result)
        self.assertLess(max(found["outputs"]), 256)
        self.assertEqual([found["reused"], found["entry"], found["incoming"]], [False, False, []])
        self.assertIn(f"A: objects not stored ([Errno {errno.EFBIG}]", "\n".join(printed))

    def test_prune_keeps_this_build_and_removes_the_oldest(self) -> None:
        store = self.fixture.store()
        for name in ("A", "B", "C"):
            store.compile(self.fixture.job(store, name, name * 100))
        entries = sorted(e for shard in self.fixture.objects.iterdir() if shard.name != objects.INCOMING
                         for e in shard.iterdir())
        for age, entry in enumerate(entries):
            os.utime(entry, (1000 + age, 1000 + age))
        store.prune(since=2000, limit=1)
        self.assertEqual([e for e in entries if e.exists()], [])
        later = self.fixture.store()
        later.compile(self.fixture.job(later, "D", "d"))
        later.prune(since=0, limit=0)  # everything is from this build
        self.assertEqual(sum(1 for s in self.fixture.objects.iterdir() if s.name != objects.INCOMING
                             for _ in s.iterdir()), 1)

    def test_another_toolchain_prefix_shares_no_objects(self) -> None:
        """Objects name their toolchain's directory, as lean.h's assertions
        do, so the same Lean commit installed at another prefix must not reuse them."""
        first = self.fixture.store()
        first.compile(self.fixture.job(first, "A", "def a := 1\n"))
        other = self.fixture.toolchain("other-toolchain")
        second = self.fixture.store(prefix=other)
        self.assertFalse(second.compile(self.fixture.job(second, "A", "def a := 1\n")).reused)
        self.assertIn(str(other).encode(), (second.work / "A.o").read_bytes())
        fresh = self.fixture.store(fresh=True, prefix=other)
        fresh.compile(self.fixture.job(fresh, "A", "def a := 1\n"))  # agrees with its own toolchain's entry

    def test_a_result_naming_the_build_directory_is_not_kept(self) -> None:
        """The key writes the private build directory as $WORK, so a result
        that names it cannot be reused; every build compiles it and shows its own directory."""
        for source in ("print-path\n", "embed-path\n"):
            first = self.fixture.store()
            first.compile(self.fixture.job(first, "A", source))
            second = self.fixture.store()
            again = second.compile(self.fixture.job(second, "A", source))
            shown = again.messages + (second.work / "A.olean").read_bytes()
            self.assertFalse(again.reused, source)
            self.assertIn(str(second.work).encode(), shown)
            self.assertNotIn(str(first.work).encode(), shown)
            fresh = self.fixture.store(fresh=True)
            fresh.compile(self.fixture.job(fresh, "A", source))  # nothing stored to differ from

    def test_an_entry_missing_a_file_is_compiled_again_and_replaced(self) -> None:
        """An entry appears whole, so one that lacks a file is damaged. The build that finds it
        compiles the module and stores it whole: no build takes it for absent, which would compile
        the module every time and never store it."""
        for fresh in (False, True):
            with self.subTest(fresh=fresh):
                (self.stored_a() / "o").unlink()
                self.assertIn("removed stored objects", self.recovered(fresh))

    def test_a_torn_entry_is_compiled_again_and_replaced(self) -> None:
        """What a crash leaves on a drive that broke the write order: a file of no length, the
        manifest among them."""
        for name in ("olean", "o", "messages", "manifest.json"):
            with self.subTest(file=name):
                path = self.stored_a() / name
                path.chmod(0o644)
                path.write_bytes(b"")
                self.assertIn("removed stored objects", self.recovered())

    def test_an_entry_under_another_key_is_never_restored(self) -> None:
        """A read checks the entry against the key it is read under, so an entry of the same module
        moved under another key is not restored: the module compiles, and its entry replaces it."""
        first = self.fixture.store()
        old = self.fixture.job(first, "A", "def a := 1\n")
        first.compile(old)
        second = self.fixture.store()
        new = self.fixture.job(second, "A", "def a := 2\n")
        moved = self.fixture.entry(second, new)
        moved.parent.mkdir(exist_ok=True)
        shutil.copytree(self.fixture.entry(first, old), moved)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertFalse(second.compile(new).reused)
        self.assertEqual(outputs(second, "A")["A.olean"], b"olean:def a := 2\n")
        third = self.fixture.store()
        self.assertTrue(third.compile(self.fixture.job(third, "A", "def a := 2\n")).reused)

    def test_an_unusable_entry_another_build_reads_is_left(self) -> None:
        """While another build holds an unusable entry's lock, a build compiles the module and leaves
        the entry, and a later build removes it."""
        entry = self.stored_a()
        (entry / "o").unlink()
        reader = os.open(entry, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(reader, fcntl.LOCK_SH)
            store = self.fixture.store()
            printed = io.StringIO()
            with contextlib.redirect_stdout(printed):
                self.assertFalse(store.compile(self.fixture.job(store, "A", "def a := 1\n")).reused)
            self.assertIn("left stored objects", printed.getvalue())
            self.assertEqual(sorted(path.name for path in entry.iterdir()), ["manifest.json", "messages", "olean"])
        finally:
            os.close(reader)
        self.assertIn("removed stored objects", self.recovered())

    def test_an_unusable_entry_on_a_full_disk_fails_no_build(self) -> None:
        """Removing an unusable entry needs a directory in the store's scratch; on a full disk the
        entry stays for a later build, and the module compiles."""
        entry = self.stored_a()
        (entry / "o").unlink()
        store = self.fixture.store()
        make = Path.mkdir

        def full(path: Path, mode: int = 0o777, parents: bool = False, exist_ok: bool = False) -> None:
            if path.name.startswith("pruned-"):
                raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC), str(path))
            make(path, mode, parents, exist_ok)

        printed = io.StringIO()
        with unittest.mock.patch.object(Path, "mkdir", full), contextlib.redirect_stdout(printed):
            self.assertFalse(store.compile(self.fixture.job(store, "A", "def a := 1\n")).reused)
        self.assertIn("could not remove stored objects", printed.getvalue())
        self.assertEqual(sorted(path.name for path in entry.iterdir()), ["manifest.json", "messages", "olean"])
        self.assertIn("removed stored objects", self.recovered())

    def test_an_entry_that_cannot_be_moved_out_leaves_no_temporary(self) -> None:
        """Where moving an unusable entry out of the store fails, as on a full disk, the entry stays
        for a later build, and the store's scratch keeps nothing of the attempt."""
        entry = self.stored_a()
        (entry / "o").unlink()
        store = self.fixture.store()
        rename = Path.rename

        def full(path: Path, target: Path) -> Path:
            if Path(target).parent.name.startswith("pruned-"):
                raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC), str(path))
            return rename(path, target)

        printed = io.StringIO()
        with unittest.mock.patch.object(Path, "rename", full), contextlib.redirect_stdout(printed):
            self.assertFalse(store.compile(self.fixture.job(store, "A", "def a := 1\n")).reused)
        self.assertIn("could not remove stored objects", printed.getvalue())
        self.assertEqual(sorted(path.name for path in entry.iterdir()), ["manifest.json", "messages", "olean"])
        self.assertEqual(list((self.fixture.objects / objects.INCOMING).iterdir()), [])
        self.assertIn("removed stored objects", self.recovered())

    def test_fresh_build_marks_its_entries_used(self) -> None:
        """Pruning keeps an entry the fresh build compared, as it keeps one
        a build reused."""
        first = self.fixture.store()
        job = self.fixture.job(first, "A", "def a := 1\n")
        first.compile(job)
        entry = self.fixture.entry(first, job)
        os.utime(entry, (1000, 1000))
        fresh = self.fixture.store(fresh=True)
        fresh.compile(self.fixture.job(fresh, "A", "def a := 1\n"))
        fresh.prune(since=2000, limit=0)
        self.assertTrue(entry.exists())

    def test_prune_never_removes_an_entry_being_read(self) -> None:
        """A prune that runs while a build reads an entry leaves it whole,
        and the build reuses it."""
        first = self.fixture.store()
        job = self.fixture.job(first, "A", "def a := 1\n")
        first.compile(job)
        entry = self.fixture.entry(first, job)
        os.utime(entry, (1000, 1000))
        reading, resume = threading.Event(), threading.Event()
        decode = objects.Manifest.decode

        def paused(data: bytes, where: Path) -> objects.Manifest:
            reading.set()
            resume.wait(30)
            return decode(data, where)

        second = self.fixture.store()
        results: list[objects.Compiled | Exception] = []

        def read() -> None:
            try:
                results.append(second.compile(self.fixture.job(second, "A", "def a := 1\n")))
            except Exception as error:
                results.append(error)

        with unittest.mock.patch.object(objects.Manifest, "decode", staticmethod(paused)):
            reader = threading.Thread(target=read)
            reader.start()
            self.assertTrue(reading.wait(30))
            self.fixture.store().prune(since=2000, limit=0)
            resume.set()
            reader.join(30)
        self.assertEqual([r.reused if isinstance(r, objects.Compiled) else r for r in results], [True])
        self.assertTrue(entry.exists())

    def test_prune_survives_what_a_stopped_build_left(self) -> None:
        """A build stopped while it probed the store left a file in the
        store's scratch directory."""
        store = self.fixture.store()
        store.compile(self.fixture.job(store, "A", "def a := 1\n"))
        stale = self.fixture.objects / objects.INCOMING / "probe-99999"
        stale.write_bytes(b"")
        os.utime(stale, (1000, 1000))
        store.prune(since=2000)

    def test_prune_follows_no_link(self) -> None:
        """Links in the store lead nowhere a prune deletes, however old and
        large what they lead to, and however much its names look like the store's own."""
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        store.compile(job)
        outside = self.fixture.root / "outside"
        # The linked shard must not be the job's own, which its random key makes it once in 256 runs.
        planted = "ab" if self.fixture.entry(store, job).parent.name != "ab" else "ba"
        lookalike = outside / "shard" / (planted + "0" * 62)
        temporary = outside / "scratch" / "entry-0123456789abcdef"
        for directory in (lookalike, temporary):
            directory.mkdir(parents=True)
            (directory / "manifest.json").write_bytes(b"x" * 1000)
        stale = self.fixture.objects / objects.INCOMING / "entry-00112233445566ff"  # a stopped build's
        links = [(self.fixture.objects / planted, outside / "shard"),
                 (self.fixture.objects / "cd" / ("cd" + "0" * 62), lookalike),
                 (self.fixture.objects / objects.INCOMING / "entry-fedcba9876543210", temporary),
                 (stale / "inside", temporary)]
        for link, target in links:
            link.parent.mkdir(exist_ok=True)
            link.symlink_to(target)
        for path in list(self.fixture.root.rglob("*")):
            os.utime(path, (1000, 1000), follow_symlinks=False)
        try:
            store.prune(since=2000, limit=0)
            raised = None
        except OSError as error:
            raised = error
        self.assertEqual(sorted(p.relative_to(outside).as_posix() for p in outside.rglob("*")),
                         ["scratch", "scratch/entry-0123456789abcdef", "scratch/entry-0123456789abcdef/manifest.json",
                          "shard", f"shard/{planted}{'0' * 62}", f"shard/{planted}{'0' * 62}/manifest.json"])
        self.assertIsNone(raised)
        self.assertEqual([p.exists() for p in (self.fixture.entry(store, job), stale)], [False, False])

    def test_prune_leaves_what_the_store_did_not_make(self) -> None:
        """A file named like an entry and a file of another program's in the
        scratch directory are not the store's, however old; a prune leaves them and goes on."""
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        store.compile(job)
        foreign = [self.fixture.objects / "ef" / ("ef" + "0" * 62), self.fixture.objects / objects.INCOMING / "notes"]
        for path in foreign:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(b"x" * 1000)
            os.utime(path, (1000, 1000))
        os.utime(self.fixture.entry(store, job), (1000, 1000))
        store.prune(since=2000, limit=0)
        self.assertEqual([p.exists() for p in foreign], [True, True])
        self.assertFalse(self.fixture.entry(store, job).exists())

    def test_prune_keeps_notes_beside_the_store(self) -> None:
        """A store directory that also holds notes keeps them, however old, and
        prunes without error."""
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        store.compile(job)
        notes = self.fixture.objects / "notes"
        (notes / "archive").mkdir(parents=True)
        (notes / "readme.txt").write_text("notes")
        for path in (notes / "archive", notes / "readme.txt", self.fixture.entry(store, job)):
            os.utime(path, (1000, 1000))
        raised: OSError | None = None
        try:
            store.prune(since=2000, limit=0)
        except OSError as error:
            raised = error
        self.assertEqual([(notes / "readme.txt").is_file(), (notes / "archive").is_dir()], [True, True])
        self.assertIsNone(raised)
        self.assertFalse(self.fixture.entry(store, job).exists())

    def test_prune_touches_no_neighbor_of_the_shards(self) -> None:
        """A prune lists only shard directories, their entries and its
        scratch directory, and neither lists nor examines a neighbor that is not a shard."""
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        store.compile(job)
        notes = self.fixture.objects / "notes"
        (notes / "archive").mkdir(parents=True)
        (notes / "readme.txt").write_text("notes")
        os.utime(self.fixture.entry(store, job), (1000, 1000))
        touched: list[Path] = []
        listed: list[Path] = []

        def spy(record: list[Path], original: Callable[..., object]) -> Callable[..., object]:
            def call(path: object = ".", *arguments: object, **options: object) -> object:
                if isinstance(path, (str, os.PathLike)):
                    record.append(Path(os.fsdecode(path)))
                return original(path, *arguments, **options)
            return call

        with contextlib.ExitStack() as patches:
            for name in ("stat", "lstat", "open", "scandir", "listdir"):
                patches.enter_context(unittest.mock.patch.object(
                    os, name, spy(listed if name in ("scandir", "listdir") else touched, getattr(os, name))))
            store.prune(since=2000, limit=0)
        self.assertEqual([p for p in touched + listed if p == notes or p.is_relative_to(notes)], [])
        entry = self.fixture.entry(store, job)
        self.assertEqual({p for p in listed} - {entry.parent, entry, self.fixture.objects / objects.INCOMING}, set())
        self.assertFalse(entry.exists())

    def test_prune_leaves_a_directory_it_cannot_read(self) -> None:
        """Another program's directory beside the shards, which this user
        cannot read, neither fails a prune nor stops it evicting."""
        store = self.fixture.store()
        job = self.fixture.job(store, "A", "def a := 1\n")
        store.compile(job)
        private = self.fixture.objects / "private"
        private.mkdir()
        (private / "secret").write_text("x")
        private.chmod(0)
        self.addCleanup(private.chmod, 0o755)
        os.utime(self.fixture.entry(store, job), (1000, 1000))
        raised: OSError | None = None
        try:
            store.prune(since=2000, limit=0)
        except OSError as error:
            raised = error
        self.assertIsNone(raised)
        self.assertFalse(self.fixture.entry(store, job).exists())
        private.chmod(0o755)
        self.assertEqual((private / "secret").read_text(), "x")

    def test_a_source_the_audit_did_not_pass_is_never_kept(self) -> None:
        """Only a source SourceAudit passed has
        every input of its compilation in the key, so any other compiles every time and is never
        stored: one never audited, one whose bytes the audit passed at another path, and one changed
        since its audit."""
        first, second = self.fixture.store(), self.fixture.store()
        built = first.compile(self.fixture.job(first, "A", "unaudited\n", audited=False))
        job = self.fixture.job(second, "A", "unaudited\n", audited=False)
        self.assertEqual((built.reused, second.compile(job).reused), (False, False))
        self.assertFalse(self.fixture.entry(second, job).exists())
        self.fixture.job(second, "B", "audited elsewhere\n")
        elsewhere = self.fixture.job(second, "C", "audited elsewhere\n", audited=False)
        changed = self.fixture.job(second, "D", "audited\n")
        changed.source.write_text("changed since\n")
        for job in (elsewhere, changed):
            self.assertFalse(second.compile(job).reused)
            self.assertFalse(self.fixture.entry(second, job).exists(), job.name)

    def test_no_text_spells_the_build_directory(self) -> None:
        """A variable or an argument whose text is `$WORK/...` is no path in the
        build directory, so it shares no key with one."""
        first = self.fixture.store()
        literal = with_variable(first, "TMPDIR", "$WORK/scratch")
        literal.compile(self.fixture.job(literal, "A", "tmpdir\n"))
        second = self.fixture.store()
        actual = with_variable(second, "TMPDIR", f"{second.work}/scratch")
        self.assertFalse(actual.compile(self.fixture.job(actual, "A", "tmpdir\n")).reused)
        self.assertIn(os.fsencode(f"{second.work}/scratch"), (second.work / "A.o").read_bytes())
        job = self.fixture.job(first, "B", "def b := 1\n")
        text, path = (replace(job, commands=((*job.commands[0], arg),)) for arg in (f"$WORK/{job.stem.name}", job.stem))
        self.assertNotEqual(first.key(text), first.key(path))

    def test_every_gate_slot_shares_one_store(self) -> None:
        """The build's own environment names its
        gate slot, and the compilers' must not. With the slot in it, and so in every key, a module
        compiled in one slot is compiled again in each other slot, and a fresh build compares only
        the entries of its own slot."""
        home = self.fixture.root / "home"
        home.mkdir()
        first = built_in_slot(self.fixture.store(), "1", home)
        job = self.fixture.job(first, "A", "def a := 1\n")
        self.assertFalse(first.compile(job).reused)
        first.compile(self.fixture.job(first, "N", "noise\n"))
        second = built_in_slot(self.fixture.store(), "7", home)
        again = self.fixture.job(second, "A", "def a := 1\n")
        self.assertEqual(second.key(again), first.key(job))
        self.assertTrue(second.compile(again).reused)
        fresh = built_in_slot(self.fixture.store(fresh=True), "7", home)
        with self.assertRaisesRegex(ValueError, "differs"):
            fresh.compile(self.fixture.job(fresh, "N", "noise\n"))

    def test_prune_refuses_a_scratch_directory_that_is_a_link(self) -> None:
        """Where the store's own scratch directory is a link, prune removes
        nothing through it."""
        store = self.fixture.store()
        store.compile(self.fixture.job(store, "A", "def a := 1\n"))
        outside = self.fixture.root / "outside" / "entry-0123456789abcdef"
        outside.mkdir(parents=True)
        (outside / "file").write_bytes(b"x")
        scratch = self.fixture.objects / objects.INCOMING
        scratch.rmdir()
        scratch.symlink_to(outside.parent)
        os.utime(outside, (1000, 1000))
        with self.assertRaisesRegex(ValueError, "link"):
            store.prune(since=2000, limit=0)
        self.assertTrue((outside / "file").exists())


class OpenStoreTests(unittest.TestCase):
    def test_variables(self) -> None:
        compiler = objects.Compiler("githash", "System", "machine", Path("/toolchain"))
        with TemporaryDirectory() as temp:
            cases = [({objects.LOCATION: temp}, Path(temp), False),
                     ({objects.LOCATION: temp, objects.FRESH: "1"}, Path(temp), True),
                     ({objects.LOCATION: objects.OFF}, None, False)]
            for variables, root, fresh in cases:
                with unittest.mock.patch.dict(os.environ, variables):
                    store = objects.open_store(compiler, Path(temp), {}, {})
                self.assertEqual((store.root, store.fresh), (root, fresh))
            for variables, message in (({objects.LOCATION: "relative"}, "absolute path"),
                                       ({objects.LOCATION: temp, objects.FRESH: "yes"}, "must be 1 or unset")):
                with unittest.mock.patch.dict(os.environ, variables), self.assertRaisesRegex(ValueError, message):
                    objects.open_store(compiler, Path(temp), {}, {})

    def test_a_store_that_cannot_be_written_is_unavailable(self) -> None:
        """A store whose disk is full when the build starts is unavailable, as one this user may not
        write is: every module compiles."""
        compiler = objects.Compiler("githash", "System", "machine", Path("/toolchain"))
        make = Path.mkdir

        def full(path: Path, mode: int = 0o777, parents: bool = False, exist_ok: bool = False) -> None:
            if path.name.startswith("probe-"):
                raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC), str(path))
            make(path, mode, parents, exist_ok)

        printed = io.StringIO()
        with (TemporaryDirectory() as temp, unittest.mock.patch.dict(os.environ, {objects.LOCATION: temp}),
              unittest.mock.patch.object(Path, "mkdir", full), contextlib.redirect_stdout(printed)):
            store = objects.open_store(compiler, Path(temp), {}, {})
        self.assertIsNone(store.root)
        self.assertIn("Object store unavailable", printed.getvalue())


Report = list[tuple[str, bool]]


def serial(order: list[str], failing: frozenset[str]) -> Report:
    """What compiling the modules one at a time in `order` reports: each result up to the first failure."""
    reported: Report = []
    for module in order:
        reported.append((module, module not in failing))
        if module in failing:
            break
    return reported


def run_in_order(order: list[str], imports: Mapping[str, frozenset[str]], failing: frozenset[str],
                 workers: int, refused: frozenset[str] = frozenset()) -> tuple[Report, str | None]:
    """compile_in_order's reports and the module whose failure it raised, with stand-in compilations
    that check each starts after its whole import closure. A failing module's compiler fails, or the
    store refuses its entry where it is also `refused`."""
    closure: dict[str, frozenset[str]] = {}
    for module in order:
        closure[module] = imports[module].union(*(closure[i] for i in imports[module]))
    reported: Report = []

    def compile_one(module: str, done: Mapping[str, objects.Compiled]) -> objects.Compiled:
        if set(done) != closure[module]:
            raise AssertionError(f"{module} started with {sorted(done)}, not its import closure")
        if module in failing & refused:
            raise ValueError(module)
        if module in failing:
            raise subprocess.CalledProcessError(1, ["compile"], output=module.encode())
        return objects.Compiled(module, b"", False)

    def report(module: str, result: objects.Compiled | objects.Failure) -> None:
        reported.append((module, isinstance(result, objects.Compiled)))

    try:
        objects.compile_in_order(order, imports, compile_one, workers, report)
    except subprocess.CalledProcessError as error:
        return reported, error.output.decode()
    except ValueError as error:
        return reported, str(error)
    return reported, None


class OrderTests(unittest.TestCase):
    def test_random_graphs(self) -> None:
        """Whatever finishes first and however many modules fail, the reports and the raised failure
        are those of compiling the modules one at a time in order."""
        rng = random.Random(20261129)
        for trial in range(300):
            order = [f"M{i}" for i in range(rng.randint(1, 12))]
            edges = [(m, frozenset(j for j in order[:i] if rng.random() < 0.3)) for i, m in enumerate(order)]
            imports = dict(rng.sample(edges, len(edges)))  # the order modules become ready in varies too
            failing = frozenset(m for m in order if rng.random() < 0.25) if trial % 3 else frozenset()
            refused = frozenset(m for m in failing if rng.random() < 0.5)
            expected = serial(order, failing)
            failed = None if expected[-1][1] else expected[-1][0]
            self.assertEqual(run_in_order(order, imports, failing, rng.randint(1, 3), refused), (expected, failed),
                             trial)

    def test_an_earlier_failure_is_the_one_raised(self) -> None:
        """C fails before B starts, but B comes first in the order, so B's
        failure is the one a build compiling one module at a time would report."""
        # C becomes ready first, and with one worker it compiles first.
        imports: dict[str, frozenset[str]] = {"C": frozenset(), "A": frozenset(), "B": frozenset({"A"})}
        reported, failed = run_in_order(["A", "B", "C"], imports, frozenset({"B", "C"}), 1)
        self.assertEqual((reported, failed), ([("A", True), ("B", False)], "B"))

    def test_nothing_after_the_failure_is_reported(self) -> None:
        """M1 compiled beside the failing M0, but comes after it."""
        imports: dict[str, frozenset[str]] = {"M0": frozenset(), "M1": frozenset()}
        self.assertEqual(run_in_order(["M0", "M1"], imports, frozenset({"M0"}), 2), ([("M0", False)], "M0"))

    def test_a_store_refusal_waits_for_an_earlier_failure(self) -> None:
        """The store refuses B's entry while A, first in the order, still
        compiles; A's failure is the one a build compiling one module at a time would report."""
        refused = threading.Event()
        reported: Report = []

        def compile_one(module: str, done: Mapping[str, objects.Compiled]) -> objects.Compiled:
            if module == "B":
                refused.set()
                raise ValueError("B: a fresh compilation differs from the objects stored")
            refused.wait(10)
            raise subprocess.CalledProcessError(1, ["compile"], output=b"A")

        raised: Exception | None = None
        try:
            objects.compile_in_order(
                ["A", "B"], {"A": frozenset(), "B": frozenset()}, compile_one, 2,
                lambda module, result: reported.append((module, isinstance(result, objects.Compiled))))
        except Exception as error:
            raised = error
        self.assertEqual(reported, [("A", False)])
        self.assertIsInstance(raised, subprocess.CalledProcessError)

    def test_order_must_be_topological(self) -> None:
        with self.assertRaisesRegex(ValueError, "comes before one of its imports"):
            objects.compile_in_order([0, 1], {0: frozenset({1}), 1: frozenset()},
                                     lambda m, d: objects.Compiled("", b"", False), 1, lambda m, r: None)


class ReuseRecordTests(unittest.TestCase):
    """The build's own record of the modules it takes from the object store, which a recording reads
    instead of the progress lines that a compiler message can quote."""

    def test_the_variable(self) -> None:
        """Read by its literal name, so a literal that drifts from REUSE_RECORD fails here."""
        with TemporaryDirectory() as temp:
            for value, expected in (("", None), (f"{temp}/reused", Path(temp) / "reused")):
                with unittest.mock.patch.dict(os.environ, {REUSE_RECORD: value}):
                    self.assertEqual(reuse_record(), expected)
        with unittest.mock.patch.dict(os.environ):
            os.environ.pop(REUSE_RECORD, None)
            self.assertIsNone(reuse_record())
        with unittest.mock.patch.dict(os.environ, {REUSE_RECORD: "relative"}), \
                self.assertRaisesRegex(ValueError, "absolute path"):
            reuse_record()

    def test_what_the_build_reports_taking_from_the_store_up_to_a_failure(self) -> None:
        """The record lists each module reported as taken from the store, in order, including those
        before a later failure: not one compiled, not the failing one, and not one reused after it,
        which is never reported. No compiler message reaches it."""
        order = [Path("ArtaEngine/Core", name) for name in ("A", "B", "C", "D", "E")]
        quoted = b"warning: Checking ArtaEngine/Core/B (stored objects)\n"

        def compile_one(module: Path, done: Mapping[Path, objects.Compiled]) -> objects.Compiled:
            if module.name == "D":
                raise subprocess.CalledProcessError(1, ["lean"], output=quoted)
            return objects.Compiled(module.name, quoted, module.name != "B")

        with TemporaryDirectory() as temp:
            record = Path(temp) / "reused"
            printed = io.StringIO()
            with contextlib.redirect_stdout(printed), self.assertRaises(subprocess.CalledProcessError):
                objects.compile_in_order(order, {m: frozenset() for m in order}, compile_one, 1,
                                         lambda module, result: report_module(module, result, record))
            self.assertEqual(record.read_text(), "ArtaEngine.Core.A\nArtaEngine.Core.C\n")
        self.assertEqual(printed.getvalue().splitlines(),
                         ["Checking ArtaEngine/Core/A (stored objects)", "Checking ArtaEngine/Core/B",
                          "Checking ArtaEngine/Core/C (stored objects)", "Checking ArtaEngine/Core/D"])


# What would send the stamp tests' git to another repository or configuration than the scratch
# checkout and HOME they give it: a git hook, for one, sets GIT_DIR and GIT_INDEX_FILE.
GIT_LOCATORS = frozenset({"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
                          "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_CEILING_DIRECTORIES", "GIT_NAMESPACE",
                          "GIT_CONFIG", "GIT_CONFIG_GLOBAL", "GIT_CONFIG_SYSTEM", "GIT_CONFIG_COUNT",
                          "GIT_CONFIG_PARAMETERS", "GIT_TEMPLATE_DIR", "XDG_CONFIG_HOME"})


class StampTests(unittest.TestCase):
    def test_a_new_input_marks_the_stamp_whatever_the_users_git_shows(self) -> None:
        """An untracked file in a declared input tree marks the stamp even where the user's git
        configuration hides untracked files, as status.showUntrackedFiles=no in HOME's gitconfig does.
        A file outside the declared inputs never marks it."""
        with TemporaryDirectory() as temp:
            root, home = Path(temp) / "checkout", Path(temp) / "home"
            (root / "ArtaEngine").mkdir(parents=True)
            home.mkdir()
            env = {**{k: v for k, v in os.environ.items() if k not in GIT_LOCATORS},
                   **gated_environment(HOME=str(home), GIT_CONFIG_NOSYSTEM="1")}
            git = ["git", "-C", str(root), "-c", "init.defaultBranch=main", "-c", "user.name=Test",
                   "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false"]
            (root / "ArtaEngine/Main.lean").write_text("def main : IO Unit := pure ()\n")
            for command in (["init", "-q"], ["add", "--all"], ["commit", "-q", "-m", "inputs"]):
                subprocess.run([*git, *command], env=env, check=True, capture_output=True, timeout=30)
            for shown in ("", "[status]\n\tshowUntrackedFiles = no\n"):
                with self.subTest(gitconfig=shown):
                    # Removed whatever happens, so that one subtest's failure cannot fail the next.
                    try:
                        (home / ".gitconfig").write_text(shown)
                        self.assertFalse(modified_sources(root, env))
                        (root / "notes.md").write_text("not an input\n")
                        self.assertFalse(modified_sources(root, env))
                        (root / "ArtaEngine/Extra.lean").write_text("def extra := 1\n")
                        self.assertTrue(modified_sources(root, env))
                    finally:
                        (root / "notes.md").unlink(missing_ok=True)
                        (root / "ArtaEngine/Extra.lean").unlink(missing_ok=True)


    def test_no_ignore_rule_hides_a_new_input(self) -> None:
        """An ignored file in a declared input tree marks the stamp, whichever ignore rule matches it: the
        global excludes file under HOME, a core.excludesFile named in HOME's gitconfig, the checkout's
        .git/info/exclude, or a committed .gitignore. Each rule is shown to hide the file from git status."""
        with TemporaryDirectory() as temp:
            root, home = Path(temp) / "checkout", Path(temp) / "home"
            (root / "ArtaEngine").mkdir(parents=True)
            home.mkdir()
            env = {**{k: v for k, v in os.environ.items() if k not in GIT_LOCATORS},
                   **gated_environment(HOME=str(home), GIT_CONFIG_NOSYSTEM="1")}
            git = ["git", "-C", str(root), "-c", "init.defaultBranch=main", "-c", "user.name=Test",
                   "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false"]
            (root / "ArtaEngine/Main.lean").write_text("def main : IO Unit := pure ()\n")
            (root / ".gitignore").write_text("/notes.md\n")
            for command in (["init", "-q"], ["add", "--all"], ["commit", "-q", "-m", "inputs"]):
                subprocess.run([*git, *command], env=env, check=True, capture_output=True, timeout=30)
            excludes = home / "excludes"
            rules = {  # where each rule lives, and what it holds
                "HOME/.config/git/ignore": {home / ".config/git/ignore": "Extra.lean\n"},
                "core.excludesFile": {home / ".gitconfig": f"[core]\n\texcludesFile = {excludes}\n",
                                      excludes: "Extra.lean\n"},
                ".git/info/exclude": {root / ".git/info/exclude": "Extra.lean\n"},
                ".gitignore": {root / ".gitignore": "/notes.md\nExtra.lean\n"},
            }
            extra = root / "ArtaEngine/Extra.lean"
            for rule, files in rules.items():
                with self.subTest(rule=rule):
                    saved = {path: path.read_bytes() if path.exists() else None for path in files}
                    try:
                        for path, text in files.items():
                            path.parent.mkdir(parents=True, exist_ok=True)
                            path.write_text(text)
                        extra.write_text("def extra := 1\n")
                        status = subprocess.run([*git, "status", "--porcelain", "--untracked-files=all", "--",
                                                 "ArtaEngine"], env=env, check=True, capture_output=True,
                                                text=True, timeout=30)
                        self.assertEqual(status.stdout, "", f"{rule} does not hide the file")
                        self.assertTrue(modified_sources(root, env))
                    finally:
                        extra.unlink(missing_ok=True)
                        for path, content in saved.items():
                            if content is None:
                                path.unlink(missing_ok=True)
                            else:
                                path.write_bytes(content)


class CountedGraph(Mapping[Path, frozenset[Path]]):
    """A module graph that refuses a second lookup of any module, so a closure that revisits one,
    as it would around a cycle, fails at once instead of running on."""

    def __init__(self, edges: Mapping[str, str]) -> None:
        self.edges = {Path(m): frozenset(map(Path, imports)) for m, imports in edges.items()}
        self.looked_up: set[Path] = set()

    def __getitem__(self, module: Path) -> frozenset[Path]:
        if module in self.looked_up:
            raise AssertionError(f"{module} looked up twice")
        self.looked_up.add(module)
        return self.edges[module]

    def __contains__(self, module: object) -> bool:
        """A membership test is not a lookup: Mapping's own would call __getitem__ and count one."""
        return module in self.edges

    def __iter__(self) -> Iterator[Path]:
        return iter(self.edges)

    def __len__(self) -> int:
        return len(self.edges)


class ImportClosureTests(unittest.TestCase):
    """The modules the public command links: its root and everything the root imports, directly or not."""

    def closure(self, edges: Mapping[str, str], root: str) -> set[str]:
        return {str(path) for path in import_closure(Path(root), CountedGraph(edges))}

    def test_a_chain_is_followed_to_its_end(self) -> None:
        chain = {"A": "B", "B": "C", "C": ""}
        self.assertEqual(self.closure(chain, "A"), {"A", "B", "C"})
        self.assertEqual(self.closure(chain, "B"), {"B", "C"})
        self.assertEqual(self.closure(chain, "C"), {"C"})

    def test_a_diamond_is_reached_once(self) -> None:
        self.assertEqual(self.closure({"A": "BC", "B": "D", "C": "D", "D": ""}, "A"), {"A", "B", "C", "D"})

    def test_a_module_the_root_does_not_import_is_left_out(self) -> None:
        # E imports the root, and F is on its own: neither is linked.
        self.assertEqual(self.closure({"A": "B", "B": "", "E": "A", "F": ""}, "A"), {"A", "B"})

    def test_a_cycle_ends(self) -> None:
        self.assertEqual(self.closure({"A": "B", "B": "CA", "C": "C"}, "A"), {"A", "B", "C"})

    def test_a_missing_root_fails(self) -> None:
        with self.assertRaises(KeyError):
            import_closure(Path("Missing"), CountedGraph({"A": ""}))

    def test_a_membership_test_is_not_a_lookup(self) -> None:
        """A correct closure that asks whether the root is a module before it looks the root up passes."""
        graph = CountedGraph({"A": "B", "B": ""})
        self.assertIn(Path("A"), graph)
        self.assertEqual(graph[Path("A")], frozenset({Path("B")}))
        self.assertIn(Path("A"), graph)

    def test_it_agrees_with_a_fixed_point_on_random_graphs(self) -> None:
        """A slow reference: add every import of what is reached until nothing changes. Half the graphs
        are small and dense. The other half are deep: a chain of 10 to 52 modules from the root, each of
        which may also import modules before it, so a closure that stops at any depth short of the
        chain's end fails."""
        rng = random.Random(20261211)
        for trial in range(300):
            if trial % 2:
                names = "ABCDEFGH"[:rng.randint(1, 8)]
                edges = {m: "".join(sorted(rng.sample(names, rng.randint(0, len(names))))) for m in names}
                root = rng.choice(names)
            else:
                names = "".join(rng.sample(string.ascii_letters, rng.randint(10, len(string.ascii_letters))))
                edges = {m: names[i + 1:i + 2] + "".join(rng.sample(names[:i + 1], rng.randint(0, min(2, i + 1))))
                         for i, m in enumerate(names)}
                root = names[0]
            reached = {root}
            while (grown := reached | {i for m in reached for i in edges[m]}) != reached:
                reached = grown
            with self.subTest(edges=edges, root=root):
                self.assertEqual(self.closure(edges, root), reached)


class CensusScopeTests(unittest.TestCase):
    """The build refuses to link a module the traversal census does not read."""

    def test_a_linked_reader_module_outside_an_engine_only_census_is_named(self) -> None:
        linked = [Path("ArtaEngine/Main"), Path("ArtaReader/Term"), Path("ArtaReader/Scoped")]
        engine_only = ["ArtaEngine.Main", "ArtaEngine.Core.Adapter"]  # the census when it read only the engine
        self.assertEqual(census_gaps(linked, engine_only), ["ArtaReader.Scoped", "ArtaReader.Term"])
        self.assertEqual(census_gaps(linked, [*engine_only, "ArtaReader.Term", "ArtaReader.Scoped"]), [])

    def test_a_census_of_every_compiled_module_covers_what_any_root_links(self) -> None:
        """On random graphs: the full module list leaves no gap from any root, and removing one module
        the root reaches from the census leaves exactly that module as the gap."""
        rng = random.Random(419)
        for _ in range(200):
            names = "".join(rng.sample(string.ascii_uppercase, rng.randint(1, 12)))
            edges = {m: "".join(rng.sample(names, rng.randint(0, min(3, len(names))))) for m in names}
            root = rng.choice(names)
            linked = import_closure(Path(root), CountedGraph(edges))
            with self.subTest(edges=edges, root=root):
                self.assertEqual(census_gaps(linked, list(names)), [])
                dropped = rng.choice(sorted(str(path) for path in linked))
                self.assertEqual(census_gaps(linked, [m for m in names if m != dropped]), [dropped])


if __name__ == "__main__":
    unittest.main()
