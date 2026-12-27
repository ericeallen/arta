"""Commands that end whole: each has a process group of its own, which ends with the call that started it.

``run`` is the one way in which the scripts and the tests start a command. Killing only the process that
was started leaves what it started: Lean goes on when Lake or a launcher is killed."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from concurrent.futures import CancelledError, ThreadPoolExecutor
from contextlib import contextmanager, nullcontext
from dataclasses import dataclass, field
import os
from pathlib import Path
from queue import Empty, SimpleQueue
import shlex
import signal
import subprocess
import sys
import threading
import time
from types import FrameType, TracebackType
from typing import Any, Final, IO, Literal, TypeVar, overload

from ArtaCore.Input.check_corpus import git_environment

# It ends a command that hangs, and measures nothing: on a loaded machine a check takes many times longer.
HANG_SECONDS: Final = 3600.0
KILL_SECONDS: Final = 5.0
# How long its caller waits for this program after SIGTERM, before it sends SIGKILL.
GRACE_VARIABLE: Final = "ARTA_GRACE_SECONDS"

SignalHandler = Callable[[int, FrameType | None], Any] | int | None
Stream = int | IO[bytes] | IO[str] | None
Result = TypeVar("Result")
# A request to end, and a closed terminal. Ctrl-C is Python's own KeyboardInterrupt.
ENDING: Final = (signal.SIGTERM, signal.SIGHUP)
# It interrupts a wait. Without a handler it does nothing, so one that comes too late does no harm.
NUDGE: Final = signal.SIGURG
NUDGE_SECONDS: Final = 0.5
# Modules whose code takes locks that another thread may wait for.
LOCKING: Final = ("concurrent.futures", "queue", "subprocess", "threading", __name__)


class TerminationSignal(BaseException):
    """Raised when a signal of ENDING asks the program to end."""

    def __init__(self, signum: int) -> None:
        self.signum = signum
        super().__init__(f"terminated by signal {signum}")


def while_signals_wait(action: Callable[[], Result]) -> Result:
    """Do ACTION. What comes meanwhile is delivered to this thread afterwards. A thread that ACTION starts holds the
    signals back for good. Or it could take one, whose handler would then run in the main thread, in the middle of a
    block."""
    held = signal.pthread_sigmask(signal.SIG_BLOCK, ())  # by itself: a signal that has come may raise in the next call
    try:
        try:
            signal.pthread_sigmask(signal.SIG_BLOCK, (*ENDING, signal.SIGINT, signal.SIGALRM, NUDGE))
            return action()
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, held)
    finally:  # again: a handler that raises as the first call begins would leave the signals held for good
        signal.pthread_sigmask(signal.SIG_SETMASK, held)


def _set_handlers(handlers: Mapping[signal.Signals, SignalHandler]) -> None:
    """Give each signal its handler. One of them may raise meanwhile, as another thread can take its signal: the rest
    still follow."""
    rest = dict(handlers)

    def set_rest() -> None:
        try:
            for each, handler in tuple(rest.items()):
                signal.signal(each, handler)
                del rest[each]
        finally:
            if rest:
                set_rest()

    while_signals_wait(set_rest)


def _heeded(*signals: signal.Signals) -> dict[signal.Signals, SignalHandler]:
    """The handlers of these signals. What is ignored stays so, and is left out: a closed terminal under `nohup`, and
    Ctrl-C in a script's background job."""
    return {each: handler for each in signals if (handler := signal.getsignal(each)) != signal.SIG_IGN}


def grace_of_commands() -> float:
    """How long to wait for a command of this program after SIGTERM. The program's own caller waits longer, or it
    would kill the program first and leave its commands. So commands nest four deep: 32, 22, 12 and 2 seconds."""
    told = os.environ.get(GRACE_VARIABLE)
    grace = 32.0 if told is None else float(told) - 2 * KILL_SECONDS
    if grace <= 0:
        raise RuntimeError(f"no command can start here: {GRACE_VARIABLE} is {told}, too short to end one")
    return grace


class ProcessCleanupError(RuntimeError):
    """Raised when any recorded child process or process group remains alive after bounded cleanup."""


@dataclass(frozen=True, eq=False)
class RecordedProcess:
    label: str
    proc: subprocess.Popen[bytes]
    grace: float
    # Taken by the first who sends SIGTERM: a second one could break off what the command does after the first.
    asked_to_end: threading.Lock = field(default_factory=threading.Lock)

    @property
    def pgid(self) -> int:
        return self.proc.pid

    def state(self) -> str:
        states = [name for name, holds in (("unreaped", self.proc.poll() is None), ("live group", _group_alive(self.pgid)))
                  if holds]
        return f"{self.label} (pid={self.proc.pid}, pgid={self.pgid}: {', '.join(states)})"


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


def _end(records: Sequence[RecordedProcess]) -> Sequence[RecordedProcess]:
    """Signal the groups, wait once with a bound, kill the survivors until none is left or the time is over, and return
    what is left. A signal to a group can miss a program that is just being started. If that is SIGTERM, the program is
    killed in the end, and what it started in groups of their own goes on."""
    alive = _alive_records(records)
    if alive:
        for rec in alive:
            if rec.asked_to_end.acquire(blocking=False):
                _signal_group(rec.pgid, signal.SIGTERM)
        alive = _wait_records_until(alive, time.monotonic() + max(rec.grace for rec in alive))
    deadline = time.monotonic() + KILL_SECONDS
    while alive and time.monotonic() < deadline:
        for rec in alive:
            _signal_group(rec.pgid, signal.SIGKILL)
        alive = _wait_records_until(alive, min(deadline, time.monotonic() + 0.1))
    return alive


_THREAD = threading.local()  # its `owner` has the commands that ``run`` starts in this thread


class ProcessOwner:
    """The commands of a block of the main thread, each in a process group of its own. They end, and no more start,
    when the block is left, or when a signal asks the program to end.

    The handler of a signal only takes note, and a thread ends the commands. An exception from the handler could come
    between any two steps of the main thread. Once the commands have ended, the program gets its own handlers back, and
    then the signal, as if it came only now: when the block is left, or before, if the main thread does something else
    for long. So wherever the exception comes, there is nothing left to do for this class."""

    def __init__(self) -> None:
        self.pool: ThreadPoolExecutor | None = None
        self._workers: list[threading.Thread] = []
        self._records: set[RecordedProcess] = set()
        self._lock = threading.Lock()
        self._closed = False
        self._former: dict[signal.Signals, SignalHandler] = {}
        self._came: list[int] = []  # the signals. One handler may interrupt another, so each only adds to it
        self._notes: SimpleQueue[None] = SimpleQueue()  # wakes the thread. A handler may add to it at any time
        self._thread = threading.Thread(target=self._serve, args=(threading.get_ident(),), daemon=True)
        self._ended = 0  # how many signals had come when all commands had ended
        self._left = threading.Lock()  # taken by the first who gives the program its handlers back
        self._stands: tuple[FrameType | None, int] = (None, 0)

    def _note(self, signum: int, _frame: FrameType | None) -> None:
        self._came.append(signum)
        self._notes.put(None)

    def _serve(self, main: int) -> None:
        """Python calls a handler between two steps of the main thread. A signal that comes as this thread begins to
        wait, or that the system gives to another one, would be noticed only when the wait ends. So interrupt it."""
        while not self._left.locked():
            if self._came and not self._ended:
                self._end_all()
                deadline = time.monotonic() + KILL_SECONDS  # a job that goes on may wait for the main thread
                for worker in tuple(self._workers):
                    worker.join(max(0, deadline - time.monotonic()))
                self._ended = len(self._came)
            signal.pthread_kill(main, NUDGE)
            try:
                self._notes.get(timeout=NUDGE_SECONDS)
            except Empty:
                pass

    def _nudged(self, _signum: int, frame: FrameType | None) -> None:
        """The main thread may wait for something else than a command, or compute. It is left alone while it cleans up
        after a command or a job that the signal has ended, unless one more signal has come since. And it is left alone
        where it may hold a lock, unless it stands still there: then it waits, and what waits can be interrupted. It may
        wait in short steps. So once it has had time to go on, it is asked twice in a row."""
        if not self._ended or self._left.locked() or frame is None:
            return
        if len(self._came) == self._ended and isinstance(sys.exc_info()[1], CancelledError):
            return
        stood, self._stands = self._stands, (frame, frame.f_lasti)
        if self._stands == stood or not frame.f_globals.get("__name__", "").startswith(LOCKING):
            self._leave()
        elif stood[0] is not None:
            self._notes.put(None)

    def _end_all(self) -> None:
        """End every command, and start no more."""
        if self.pool is not None:
            self.pool.shutdown(wait=False, cancel_futures=True)
        with self._lock:
            self._closed = True
        try:
            self.end(tuple(self._records))
        except ProcessCleanupError as error:
            print(error, file=sys.stderr)

    def _leave(self) -> bool:
        """Give the program its own handlers back, and then the signal that came. False if this has been done."""
        if not self._left.acquire(blocking=False):
            return False
        self._notes.put(None)
        _THREAD.owner = None
        self._thread.join()
        del self._thread  # before the handlers go back: Python drops what one raises in the callback that frees a thread
        while_signals_wait(self._give_back)
        self._came.clear()  # only here, where the handler has returned: a block can catch what it raises
        return True

    def _give_back(self) -> None:
        """Signals are held back here, so what is passed on waits for the handlers of the program."""
        self._pass_on()
        _set_handlers(self._former)
        self._pass_on()  # what another thread has taken meanwhile

    def _pass_on(self) -> None:
        """Each request to end, as the handler of one may return. An alarm goes on only if there is none: a program may
        catch what its own alarm raises, and go on."""
        came = set(self._came)
        for signum in came - {signal.SIGALRM} or came:
            signal.raise_signal(signum)

    def adopt(self) -> None:
        """This is a thread of the pool. ``run`` starts its commands here."""
        _THREAD.owner = self
        self._workers.append(threading.current_thread())

    def check_open(self) -> None:
        if self._closed:
            raise CancelledError("the command was ended, or did not start: the block that it belongs to is over")

    def __enter__(self) -> ProcessOwner:
        if threading.current_thread() is not threading.main_thread():
            raise RuntimeError("only the main thread and those of a command_pool can end their commands on a signal")
        if getattr(_THREAD, "owner", None) is not None:
            raise RuntimeError("a command_pool cannot be inside another")
        self._former = {**_heeded(*ENDING, signal.SIGINT, signal.SIGALRM), NUDGE: signal.getsignal(NUDGE)}
        while_signals_wait(self._begin)
        return self

    def _begin(self) -> None:
        try:
            _set_handlers({**dict.fromkeys(self._former, self._note), NUDGE: self._nudged})
            self._thread.start()
        except BaseException:
            self._give_back()
            raise
        _THREAD.owner = self

    def spawn(
        self,
        command: Sequence[Path | str],
        *,
        grace: float,
        cwd: Path | str | None = None,
        env: Mapping[str, str] | None = None,
        stdin: Stream = None,
        stdout: Stream = None,
        stderr: Stream = None,
    ) -> RecordedProcess:
        """Start one child in its own process group. ``_end_all`` finds it recorded, or it does not start."""
        with self._lock:
            self.check_open()
            proc = subprocess.Popen(list(command), cwd=cwd, env=env, stdin=stdin, stdout=stdout, stderr=stderr,
                                    start_new_session=True)
            recorded = RecordedProcess(shlex.join(map(str, command))[:200], proc, grace)
            self._records.add(recorded)
        return recorded

    def end(self, records: Sequence[RecordedProcess]) -> None:
        """End what is left of these commands."""
        survivors = _end(records)
        self._records.difference_update(records)
        if survivors:
            raise ProcessCleanupError("child process group survived cleanup: "
                                      + "; ".join(rec.state() for rec in survivors))

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        tb: TracebackType | None,
    ) -> None:
        self._end_all()
        if self.pool is not None and not self._came:  # after a signal, only the thread waits for the jobs
            self.pool.shutdown()
        if not self._leave() and (exc_type is None or issubclass(exc_type, CancelledError)):
            self._pass_on()  # the block has caught what the program raised


@contextmanager
def command_pool(workers: int) -> Iterator[ThreadPoolExecutor]:
    """Threads that run commands. An error or a signal in the block ends those that run and starts no more: their jobs
    raise CancelledError. A job waits for its own commands, not for the main thread or for another job, and no callback
    of a job uses the pool. If a job goes on after a signal, the program hears of the signal KILL_SECONDS after the last
    command has ended."""
    owner = ProcessOwner()
    pool = owner.pool = ThreadPoolExecutor(workers, initializer=owner.adopt)
    with owner:
        yield pool
        pool.shutdown()


@overload
def run(command: Sequence[Path | str], *, text: Literal[True], input: str | None = None, check: bool = False,
        capture_output: bool = False, stdout: Stream = None, stderr: Stream = None, cwd: Path | str | None = None,
        env: Mapping[str, str] | None = None, timeout: float = HANG_SECONDS,
        grace: float | None = None) -> subprocess.CompletedProcess[str]: ...


@overload
def run(command: Sequence[Path | str], *, text: Literal[False] = False, input: bytes | None = None,
        check: bool = False, capture_output: bool = False, stdout: Stream = None, stderr: Stream = None,
        cwd: Path | str | None = None, env: Mapping[str, str] | None = None, timeout: float = HANG_SECONDS,
        grace: float | None = None) -> subprocess.CompletedProcess[bytes]: ...


def run(command: Sequence[Path | str], *, text: bool = False, input: str | bytes | None = None, check: bool = False,
        capture_output: bool = False, stdout: Stream = None, stderr: Stream = None, cwd: Path | str | None = None,
        env: Mapping[str, str] | None = None, timeout: float = HANG_SECONDS,
        grace: float | None = None) -> subprocess.CompletedProcess[Any]:
    """What ``subprocess.run`` does, but nothing that the command started outlives the call. The command gets no
    input unless it is given, and none of Git's variables unless ``env`` has them."""
    if capture_output:
        stdout = stderr = subprocess.PIPE
    if grace is None:
        grace = grace_of_commands()
    environment = {**(git_environment() if env is None else env), GRACE_VARIABLE: str(grace)}
    owner: ProcessOwner | None = getattr(_THREAD, "owner", None)
    with ProcessOwner() if owner is None else nullcontext(owner) as owner:
        recorded = owner.spawn(command, grace=grace, cwd=cwd, env=environment,
                               stdin=subprocess.DEVNULL if input is None else subprocess.PIPE,
                               stdout=stdout, stderr=stderr)
        process = recorded.proc
        try:
            written, errors = process.communicate(input.encode() if isinstance(input, str) else input, timeout)
        except subprocess.TimeoutExpired as expired:
            expired.timeout = timeout  # `communicate` may name what was left of it
            raise
        finally:
            owner.end([recorded])
            for pipe in (process.stdin, process.stdout, process.stderr):
                if pipe is not None:
                    pipe.close()
        owner.check_open()
    done = subprocess.CompletedProcess(list(command), process.returncode, *(
        output.decode().replace("\r\n", "\n").replace("\r", "\n") if text and output is not None else output
        for output in (written, errors)))
    if check:
        done.check_returncode()
    return done


def output(command: Sequence[Path | str], *, cwd: Path | str | None = None,
           env: Mapping[str, str] | None = None) -> str:
    """What the command writes to standard output. It is an error if the command fails."""
    return run(command, cwd=cwd, env=env, check=True, stdout=subprocess.PIPE, text=True).stdout


def run_cli(action: Callable[[], int | None]) -> int:
    """Run a command, routing the signals of ENDING through cleanup and preserving cancellation status."""
    on_main = threading.current_thread() is threading.main_thread()

    def cancel(signum: int, _frame: FrameType | None) -> None:
        raise TerminationSignal(signum)

    before = _heeded(*ENDING) if on_main else {}
    try:
        _set_handlers(dict.fromkeys(before, cancel))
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
        _set_handlers(before)
    return 0 if code is None else code
