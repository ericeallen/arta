#!/usr/bin/env python3
"""Check a manuscript of an indexed theorem, or replay every published proof."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from contextvars import ContextVar
from dataclasses import dataclass
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import threading
import time
from types import FrameType, TracebackType
from typing import Any, IO, Literal, TypedDict

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore.Input.check_corpus import after_corpus_check, manifest_entries, tracked_text
from ArtaCore.Examples.release_bundles import EXAMPLES, Example


@dataclass(frozen=True)
class TheoremEntry:
    target: str
    module: str
    example: Example


class UnknownTheorem(ValueError):
    """No reviewed interface matches the requested name."""


def indexed_theorems(index: str, modules: str) -> list[TheoremEntry]:
    """The release fixes both the declaration and the key to its reviewed proof interface."""
    examples = {example.name: example for example in EXAMPLES}
    corpus = manifest_entries(modules)
    entries = []
    for line in index.splitlines():
        if not line or line.startswith("#"):
            continue
        target, module, key = line.split()
        if key not in examples or module not in corpus:
            raise ValueError(f"outside this release's checked corpus: invalid theorem entry for {target}")
        entries.append(TheoremEntry(target, module, examples[key]))
    return entries


def select_theorem(name: str, index: str, modules: str) -> TheoremEntry:
    for entry in indexed_theorems(index, modules):
        if name in (entry.target, entry.target.rsplit(".", 1)[-1]):
            return entry
    raise UnknownTheorem(f"outside this release's checked corpus: {name}. "
                         "This release checks new proofs of its indexed theorems, which `arta-lean theorems` lists.")


def release_index() -> tuple[str, str]:
    return (tracked_text(ROOT, "ArtaCore/Examples/release-theorems.tsv"),
            tracked_text(ROOT, "ArtaCore/Input/release-corpus.tsv"))


def theorem_entry(name: str) -> TheoremEntry:
    return select_theorem(name, *release_index())


def release_environment() -> dict[str, str]:
    # Only the release workspace supplies libraries, compiler plugins and Lake configuration.
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "GIT_"))}
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env["LEAN_NUM_THREADS"] = "2"
    env["ELAN_TOOLCHAIN"] = tracked_text(ROOT, "lean-toolchain").strip()
    pins = json.loads(tracked_text(ROOT, "lake-manifest.json"))
    packages = ROOT / pins["packagesDir"]
    roots = [ROOT, ROOT / "correspondence", *(packages / p["name"] for p in pins["packages"] if p["type"] == "git")]
    paths = [(root / ".lake/build/lib/lean").resolve() for root in roots]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
    return env


def prepare_proof(prototype: Path, example: Example, proof: bytes) -> Path:
    if example.kind == "parser":
        folder = prototype / "examples" / example.name
        record = prototype / "parser" / f"{example.name}.json"
    else:
        folder = prototype / "6ab" / example.name
        record = folder / "checker-record.json"
    folder.mkdir(parents=True)
    (folder / "proof.arta.lean").write_bytes(proof)
    return record


DRIVER_TIMEOUT = 3600.0
SHUTDOWN_GRACE = 2.0
KILL_WAIT = 5.0

SignalHandler = Callable[[int, FrameType | None], Any] | int | None
_CURRENT_OWNER: ContextVar[str | None] = ContextVar("_CURRENT_OWNER", default=None)


class TerminationSignal(BaseException):
    """Raised when SIGTERM requests cancellation of a managed operation."""

    def __init__(self, signum: int) -> None:
        self.signum = signum
        super().__init__(f"terminated by signal {signum}")


class ProcessCleanupError(RuntimeError):
    """Raised when any recorded child process or process group remains alive after bounded cleanup."""


@dataclass(frozen=True)
class RecordedProcess:
    owner: str
    label: str
    proc: subprocess.Popen[bytes]
    pgid: int


def _group_alive(pgid: int) -> bool:
    try:
        os.killpg(pgid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _signal_group(pgid: int, sig: int) -> None:
    try:
        os.killpg(pgid, sig)
    except (ProcessLookupError, PermissionError):
        pass


def _alive_records(records: Sequence[RecordedProcess]) -> list[RecordedProcess]:
    alive: list[RecordedProcess] = []
    for rec in records:
        if rec.proc.poll() is None or _group_alive(rec.pgid):
            alive.append(rec)
    return alive


def _wait_records_until(records: Sequence[RecordedProcess], deadline: float) -> list[RecordedProcess]:
    """Wait once until every recorded process is reaped and its group is gone, or deadline passes."""
    while True:
        alive = _alive_records(records)
        if not alive:
            return []
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return alive
        unreaped = [rec for rec in alive if rec.proc.poll() is None]
        if len(unreaped) == 1:
            before = time.monotonic()
            try:
                unreaped[0].proc.wait(timeout=remaining)
            except subprocess.TimeoutExpired:
                if time.monotonic() <= before:
                    return _alive_records(records)
        else:
            time.sleep(min(0.02, remaining))


class ProcessOwner:
    """Start child processes in their own process groups and tear them down once on every exit."""

    def __init__(self, owner: str) -> None:
        self.owner = owner
        self._records: list[RecordedProcess] = []
        self._cleaned = False
        self._defer_depth = 0
        self._pending_signal: int | None = None
        self._installed_signals = False
        self._old_term: SignalHandler = signal.SIG_DFL
        self._old_int: SignalHandler = signal.default_int_handler
        self._old_alrm: SignalHandler = signal.SIG_DFL
        self._wrapped_alrm = False

    def _handle_signal(self, signum: int, frame: FrameType | None) -> None:
        if self._defer_depth > 0:
            if self._pending_signal is None:
                self._pending_signal = signum
            return
        if signum == signal.SIGTERM:
            raise TerminationSignal(signum)
        if signum == signal.SIGINT:
            raise KeyboardInterrupt()
        if signum == signal.SIGALRM and callable(self._old_alrm):
            self._old_alrm(signum, frame)

    def _raise_pending_signal(self) -> None:
        pending = self._pending_signal
        self._pending_signal = None
        if pending is None:
            return
        if pending == signal.SIGTERM:
            raise TerminationSignal(pending)
        if pending == signal.SIGINT:
            raise KeyboardInterrupt()
        if pending == signal.SIGALRM and callable(self._old_alrm):
            self._old_alrm(pending, None)

    def __enter__(self) -> ProcessOwner:
        if threading.current_thread() is threading.main_thread():
            self._old_term = signal.getsignal(signal.SIGTERM)
            self._old_int = signal.getsignal(signal.SIGINT)
            self._old_alrm = signal.getsignal(signal.SIGALRM)
            signal.signal(signal.SIGTERM, self._handle_signal)
            signal.signal(signal.SIGINT, self._handle_signal)
            if callable(self._old_alrm):
                signal.signal(signal.SIGALRM, self._handle_signal)
                self._wrapped_alrm = True
            self._installed_signals = True
        return self

    def _restore_signals(self) -> None:
        if self._installed_signals:
            signal.signal(signal.SIGTERM, self._old_term)
            signal.signal(signal.SIGINT, self._old_int)
            if self._wrapped_alrm:
                signal.signal(signal.SIGALRM, self._old_alrm)
            self._installed_signals = False
            self._wrapped_alrm = False

    def spawn(
        self,
        label: str,
        cmd: Sequence[Path | str],
        *,
        cwd: Path | None = None,
        env: Mapping[str, str] | None = None,
        stdout: int | IO[bytes] | IO[str] | None = None,
        stderr: int | IO[bytes] | IO[str] | None = None,
    ) -> RecordedProcess:
        """Start one child in its own process group and record it before signals can interrupt."""
        self._defer_depth += 1
        try:
            proc = subprocess.Popen(
                list(cmd),
                cwd=cwd,
                env=env,
                stdout=stdout,
                stderr=stderr,
                start_new_session=True,
            )
            recorded = RecordedProcess(owner=self.owner, label=label, proc=proc, pgid=proc.pid)
            self._records.append(recorded)
        finally:
            self._defer_depth -= 1
        self._raise_pending_signal()
        return recorded

    def cleanup(self, *, grace: float = SHUTDOWN_GRACE, kill_wait: float = KILL_WAIT) -> None:
        """Signal recorded groups, wait once with a bound, kill survivors, and verify none remain."""
        if self._cleaned:
            return
        self._cleaned = True
        pending = _alive_records(self._records)
        if pending:
            for rec in pending:
                _signal_group(rec.pgid, signal.SIGTERM)
            _wait_records_until(pending, time.monotonic() + grace)
        remaining = _alive_records(self._records)
        if remaining:
            for rec in remaining:
                _signal_group(rec.pgid, signal.SIGKILL)
            _wait_records_until(remaining, time.monotonic() + kill_wait)
        survivors: list[str] = []
        for rec in self._records:
            unreaped = rec.proc.poll() is None
            group_alive = _group_alive(rec.pgid)
            if unreaped or group_alive:
                states: list[str] = []
                if unreaped:
                    states.append("unreaped")
                if group_alive:
                    states.append("live group")
                survivors.append(f"{rec.owner}/{rec.label} (pid={rec.proc.pid}, pgid={rec.pgid}: {', '.join(states)})")
        if survivors:
            raise ProcessCleanupError("child process group survived cleanup: " + "; ".join(survivors))

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        tb: TracebackType | None,
    ) -> None:
        cleanup_error: BaseException | None = None
        self._defer_depth += 1
        try:
            self.cleanup()
        except BaseException as err:
            cleanup_error = err
        finally:
            self._defer_depth -= 1
            self._restore_signals()
        if cleanup_error is not None:
            raise cleanup_error
        if self._pending_signal is not None:
            if exc_type is None or (
                self._pending_signal in (signal.SIGTERM, signal.SIGINT)
                and not issubclass(exc_type, (TerminationSignal, KeyboardInterrupt))
            ):
                self._raise_pending_signal()


def run_managed(
    owner: str,
    label: str,
    cmd: Sequence[Path | str],
    *,
    cwd: Path | None = None,
    env: Mapping[str, str] | None = None,
    stdout: int | IO[bytes] | IO[str] | None = None,
    timeout: float | None = DRIVER_TIMEOUT,
) -> bytes:
    """Run one child process under ProcessOwner so every exit reaches the single cleanup routine."""
    with ProcessOwner(owner) as group_owner:
        recorded = group_owner.spawn(label, cmd, cwd=cwd, env=env, stdout=stdout)
        if stdout == subprocess.PIPE:
            output, _ = recorded.proc.communicate(timeout=timeout)
            returncode = recorded.proc.returncode
        else:
            output = b""
            returncode = recorded.proc.wait(timeout=timeout)
    if returncode != 0:
        raise subprocess.CalledProcessError(returncode, list(cmd))
    return output


def run_driver(sysroot: Path, run: Path, driver: Path) -> None:
    cmd: list[Path | str] = [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                             "-DmaxHeartbeats=1000000", driver]
    owner_name = _CURRENT_OWNER.get() or f"driver:{driver.name}"
    run_managed(owner_name, driver.name, cmd, cwd=run, env=release_environment(),
                stdout=sys.stderr, timeout=DRIVER_TIMEOUT)


def _read_record(record: Path, proof: str, *, invalid: str) -> dict[str, object]:
    result: object = json.loads(record.read_bytes())
    if not isinstance(result, dict):
        raise ValueError(invalid)
    actual = result.get("proof")
    if type(actual) is not str or actual != proof:
        raise ValueError(f"proof mismatch in {record.name}: expected {proof!r}, got {actual!r}")
    return result


def require_verdict(record: Path, proof: str, *, published: bool) -> None:
    result = _read_record(record, proof, invalid=f"invalid proof check in {record.name}")
    checks = ["parsed", "headingChecked", "kernelChecked", "coreChecked", "surfaceChecked"]
    if published:
        checks.extend(["headingMutationRejected", "mutationRejected"])
    if result.get("stage") != "complete" or not all(result.get(k) is True for k in checks):
        raise ValueError(f"incomplete proof check in {record.name}")


def check_published(sysroot: Path, run: Path) -> None:
    """Write each checked record in the layout consumed by the bundle packager."""
    prototype = run / ".cache/prototype"
    (prototype / "parser").mkdir(parents=True)
    driver = Path(__file__).with_name("Published.lean")
    selection = run / "published.json"
    print("Checking every published proof and its heading and body controls.", flush=True)
    for example in EXAMPLES:
        proof = ROOT / "manuscripts" / example.name / "proof.arta.lean"
        record = prepare_proof(prototype, example, proof.read_bytes())
        if record.exists():
            raise ValueError(f"unexpected existing verdict in {record.name}")
        selection.write_text(json.dumps({"key": example.name}))
        token = _CURRENT_OWNER.set(f"replay:{example.name}")
        try:
            run_driver(sysroot, run, driver)
        finally:
            _CURRENT_OWNER.reset(token)
            selection.unlink(missing_ok=True)
        require_verdict(record, example.name, published=True)
        print(f"Checked {example.name}", flush=True)


def check_examples(sysroot: Path) -> None:
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-release-") as work:
        check_published(sysroot, Path(work))


class ManuscriptResult(TypedDict):
    target: str
    stage: str
    error: str
    span: object
    unsupported: bool
    resourceLimit: Literal["heartbeats", "recursionDepth", "timeout"] | None


def timed_out(target: str, stage: str, error: Exception) -> ManuscriptResult:
    return ManuscriptResult(target=target, stage=stage, error=str(error), span=None,
                            unsupported=False, resourceLimit="timeout")


def check_manuscript(sysroot: Path, proof_file: Path, entry: TheoremEntry) -> ManuscriptResult:
    """Return the native driver outcome. An absent or inconsistent record is no verdict."""
    (ROOT / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-manuscript-") as work:
        run = Path(work)
        prototype = run / ".cache/prototype"
        (prototype / "parser").mkdir(parents=True)
        record = prepare_proof(prototype, entry.example, proof_file.read_bytes())
        (run / "theorem.json").write_text(json.dumps({"key": entry.example.name, "target": entry.target,
                                                      "declaringModule": entry.module}))
        try:
            token = _CURRENT_OWNER.set(f"manuscript:{entry.example.name}")
            try:
                run_driver(sysroot, run, Path(__file__).with_name("Manuscript.lean"))
            finally:
                _CURRENT_OWNER.reset(token)
        except (subprocess.TimeoutExpired, TimeoutError) as exc:
            # The driver writes a checkpoint before entering each stage.
            if record.exists():
                try:
                    checkpoint = _read_record(record, entry.example.name, invalid="invalid manuscript checkpoint")
                except ValueError as err:
                    raise err from exc
                stage = checkpoint.get("stage")
            else:
                stage = "startup"
            if not isinstance(stage, str):
                raise ValueError("invalid manuscript checkpoint") from exc
            return timed_out(entry.target, stage, exc)
        except subprocess.CalledProcessError as exc:
            if exc.returncode != 1 or not record.exists():
                raise
            try:
                result = _read_record(record, entry.example.name, invalid="missing failure record")
            except ValueError as err:
                raise err from exc
            stage, message = result.get("failedStage"), result.get("error")
            if not isinstance(stage, str) or not isinstance(message, str) or not message:
                raise ValueError("missing failure record") from exc
            unsupported = result.get("unsupported")
            limit = result.get("resourceLimit")
            if type(unsupported) is not bool or "span" not in result or "resourceLimit" not in result:
                raise ValueError("incomplete manuscript diagnostic") from exc
            if limit not in (None, "heartbeats", "recursionDepth", "timeout"):
                raise ValueError("invalid manuscript resource limit") from exc
            return ManuscriptResult(target=entry.target, stage=stage, error=message,
                                    span=result["span"], unsupported=unsupported, resourceLimit=limit)
        require_verdict(record, entry.example.name, published=False)
        return ManuscriptResult(target=entry.target, stage="complete", error="", span=None,
                                unsupported=False, resourceLimit=None)


def main(args: list[str]) -> None:
    if not args:
        after_corpus_check(ROOT, check_examples)
    elif len(args) == 2:
        proof, name = args
        entry = theorem_entry(name)
        print(f"Checking the manuscript against the reviewed interface for {entry.target}.", flush=True)
        result = after_corpus_check(ROOT, lambda sysroot: check_manuscript(sysroot, Path(proof), entry))
        if result["error"]:
            raise ValueError(result["error"])
        print(f"Accepted {entry.target}. The heading, kernel, independent artifact and surface checks passed.", flush=True)
    else:
        raise ValueError("usage: check_release.py [<proof-file> <theorem-name>]")


def run_cli(action: Callable[[], int | None]) -> int:
    """Run a release CLI entrypoint, routing SIGTERM through cleanup and preserving cancellation status."""
    on_main = threading.current_thread() is threading.main_thread()
    old_term: SignalHandler = signal.SIG_DFL
    if on_main:
        old_term = signal.getsignal(signal.SIGTERM)

        def _handle_term(signum: int, _frame: FrameType | None) -> None:
            raise TerminationSignal(signum)

        signal.signal(signal.SIGTERM, _handle_term)
    try:
        code = action()
    except (ProcessCleanupError, OSError, ValueError, subprocess.SubprocessError) as error:
        print(str(error), file=sys.stderr)
        return 1
    except TerminationSignal as sig:
        if on_main:
            signal.signal(sig.signum, signal.SIG_DFL)
            os.kill(os.getpid(), sig.signum)
        return 128 + sig.signum
    except KeyboardInterrupt:
        if on_main:
            signal.signal(signal.SIGINT, signal.SIG_DFL)
            os.kill(os.getpid(), signal.SIGINT)
        return 128 + signal.SIGINT
    finally:
        if on_main:
            signal.signal(signal.SIGTERM, old_term)
    return 0 if code is None else code


if __name__ == "__main__":
    sys.exit(run_cli(lambda: main(sys.argv[1:])))
