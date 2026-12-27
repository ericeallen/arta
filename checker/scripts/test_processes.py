"""The commands that the scripts and their tests start: what they inherit, and how they end."""
from __future__ import annotations

import ast
from collections.abc import Callable, Iterator
from concurrent.futures import CancelledError
import contextlib
import itertools
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
from threading import Event, Thread
import time
from types import FrameType
from typing import Any, Final
import unittest
from unittest.mock import Mock, patch

from ArtaCore import processes
from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import (
    GRACE_VARIABLE, KILL_SECONDS, NUDGE, SignalHandler, command_pool, grace_of_commands, output, run)

ROOT: Final = Path(__file__).resolve().parents[1]

# A shell command that starts a program which ignores SIGTERM, and writes its process id to the file $0.
STUBBORN: Final = "(trap '' TERM; exec sleep 60) >/dev/null 2>&1 & echo $! > \"$0.new\"; mv \"$0.new\" \"$0\"; echo started; "


def heed_signals(test: unittest.TestCase) -> None:
    """Under `nohup`, and in the background of a script, a suite ignores signals. What TEST starts would do so too."""
    for each in (signal.SIGINT, signal.SIGHUP):
        if signal.getsignal(each) == signal.SIG_IGN:
            test.addCleanup(signal.signal, each, signal.signal(each, signal.SIG_DFL))


def contents(folder: Path) -> dict[str, bytes]:
    return {path.relative_to(folder).as_posix(): path.read_bytes() for path in folder.rglob("*") if path.is_file()}


def hook_environment(author: Path) -> dict[str, str]:
    """What Git gives a hook, ``git bisect run`` and ``git rebase --exec`` in the worktree ``author``."""
    return {**os.environ, "GIT_DIR": str(author / ".git"), "GIT_WORK_TREE": str(author),
            "GIT_INDEX_FILE": str(author / ".git/index")}


class AuthorsRepository(unittest.TestCase):
    """A script or a test that runs in a hook leaves the author's repository as it was."""

    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.author = Path(folder.name).resolve() / "author"
        self.author.mkdir()
        (self.author / "book.txt").write_text("a book\n", encoding="utf-8")
        for arguments in (("init", "-q"), ("add", "book.txt"),
                          ("-c", "user.name=Author", "-c", "user.email=author@example.invalid", "commit", "-qm", "A book"),
                          ("remote", "add", "origin", "https://example.invalid/book.git")):
            run(["git", *arguments], cwd=self.author, check=True,
                env={"PATH": os.environ["PATH"], "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"})

    def test_tests_that_make_a_repository(self) -> None:
        before = contents(self.author)
        for test in ("ArtaCore.Input.test_check_corpus",
                     "scripts.test_release_tools.ReleaseTools.test_scan_arta_lean_split_and_new_inputs",
                     "scripts.test_skills.References.test_a_document_gets_the_references_it_asks_for"):
            with self.subTest(test=test):
                result = run([sys.executable, "-m", "unittest", test], cwd=ROOT, capture_output=True, text=True,
                             env=hook_environment(self.author))
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(contents(self.author), before)

    def test_scripts_read_the_repository_that_they_are_in(self) -> None:
        source = ("from pathlib import Path\n"
                  "from ArtaCore.Input.check_corpus import tracked_text\n"
                  "from scripts import frozen_corpus, skill_refs\n"
                  "from scripts.test_no_statement_periods import tracked_files\n"
                  "root = Path.cwd()\n"
                  "print(tracked_text(root, 'lean-toolchain') == (root / 'lean-toolchain').read_text())\n"
                  "print('checker/README.md' in map(str, skill_refs.documents('checker/README.md')))\n"
                  "print('checker/README.md' in tracked_files('checker'))\n"
                  "print('lean-toolchain' in frozen_corpus.sources(root))\n")
        result = run([sys.executable, "-c", source], cwd=ROOT, capture_output=True, text=True,
                     env=hook_environment(self.author))
        self.assertEqual(result.stdout.split(), ["True"] * 4, result.stderr)

    def test_the_launchers_pass_nothing_of_the_repository_on(self) -> None:
        """Lake runs Git in each package, where it can set the remote's URL, fetch and check out. `arta-check` starts
        only Python, whose commands start in `run`."""
        for name in ("arta-lean", "check-controls"):
            with self.subTest(launcher=name), tempfile.TemporaryDirectory() as folder:
                tree, tools = Path(folder).resolve() / "checker", Path(folder).resolve() / "tools"
                tree.mkdir()
                tools.mkdir()
                shutil.copy(ROOT / name, tree / name)
                report = "#!/bin/sh\nenv | grep '^GIT_'\necho \"ran $(basename \"$0\")\"\nexit 9\n"
                for program in (tools / "lake", tools / "python3", tree / ".lake/build/bin/arta-lean"):
                    program.parent.mkdir(parents=True, exist_ok=True)
                    program.write_text(report, encoding="utf-8")
                    program.chmod(0o755)
                environment = {**hook_environment(self.author), "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}"}
                result = run([tree / name, "--help"], cwd=tree, capture_output=True, text=True, env=environment)
                self.assertRegex(result.stdout, r"\Aran (lake|arta-lean)\n\Z", result.stderr)


class StartsPrograms(unittest.TestCase):
    """The programs that a test starts write their process ids, and none of them runs when the test has ended."""

    def setUp(self) -> None:
        self.enter_folder()

    def enter_folder(self) -> None:
        """What is written from now on is in a folder of its own, and what runs from there is killed in the end."""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name).resolve()
        self.addCleanup(self.kill, self.folder)

    @contextlib.contextmanager
    def case(self, **parameters: object) -> Iterator[None]:
        with self.subTest(**parameters):
            self.enter_folder()
            yield

    def pids(self, folder: Path | None = None) -> dict[str, int]:
        return {path.stem: int(path.read_text()) for path in (folder or self.folder).glob("*.pid")}

    def kill(self, folder: Path) -> None:
        for pid in self.pids(folder).values():
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

    def wait_until(self, holds: Callable[[], object], what: str) -> None:
        deadline = time.monotonic() + 60
        while not holds():
            self.assertLess(time.monotonic(), deadline, what)
            time.sleep(0.02)

    def stubborn(self, name: str, then: str = "wait") -> list[str]:
        return ["/bin/sh", "-c", STUBBORN + then, str(self.folder / f"{name}.pid")]

    def assert_ended(self, *names: str) -> None:
        self.assertEqual(sorted(self.pids()), sorted(names), "the programs that were started")
        for name, pid in self.pids().items():
            with self.subTest(program=name), self.assertRaises(ProcessLookupError, msg=f"{pid} still runs"):
                os.kill(pid, 0)


class EndsWhole(StartsPrograms):
    """Of what a command started, nothing runs once ``run`` has returned or raised, or its caller has ended."""

    def interrupted(self, program: str, *arguments: str, by: signal.Signals, after: int,
                    handled: str = "SIG_DFL", within: float = 60) -> int:
        """The exit code of a Python program that got the signal once ``after`` commands had started theirs."""
        # Under `nohup`, or in the background of a script, this suite would pass on what it ignores.
        program = f"import signal; signal.signal(signal.{by.name}, signal.{handled})\n{program}"
        process = subprocess.Popen([sys.executable, "-c", program, *arguments], cwd=ROOT, start_new_session=True,
                                   env=git_environment(), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            self.wait_until(lambda: len(self.pids()) >= after, "the commands have started")
            process.send_signal(by)
            (self.folder / "sent").touch()
            return process.wait(timeout=within)
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()

    def test_time_limit(self) -> None:
        with self.assertRaises(subprocess.TimeoutExpired) as raised:
            run(self.stubborn("child"), timeout=3, grace=0.5, capture_output=True)
        self.assertEqual(raised.exception.stdout, b"started\n", "what the command had written")
        self.assert_ended("child")

    def test_time_limit_of_a_caller(self) -> None:
        """The program that is ended has to end its own command first, before its caller kills it."""
        program = "import sys; from ArtaCore.processes import run; run(sys.argv[1:])"
        with self.assertRaises(subprocess.TimeoutExpired):
            run([sys.executable, "-c", program, *self.stubborn("child")], cwd=ROOT, timeout=3, grace=12)
        self.assert_ended("child")

    def test_command_that_leaves_a_program_behind(self) -> None:
        self.assertEqual(run(self.stubborn("child", "exit 3"), grace=0.5, capture_output=True).returncode, 3)
        self.assert_ended("child")

    def test_a_program_that_a_kill_misses(self) -> None:
        """A signal to a group can miss a program that is just being started. Here the first kill misses all."""
        kills: list[int] = []
        send = os.killpg

        def miss_the_first_kill(group: int, signum: int) -> None:
            if signum == signal.SIGKILL:
                kills.append(group)
            if signum != signal.SIGKILL or len(kills) > 1:
                send(group, signum)

        with patch("os.killpg", miss_the_first_kill):
            self.assertEqual(run(self.stubborn("child", "exit 3"), grace=0.5, capture_output=True).returncode, 3)
        self.assert_ended("child")

    def test_signals(self) -> None:
        program = "import sys; from ArtaCore.processes import run; run(sys.argv[1:], grace=0.5)"
        for by in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.case(signal=by.name):
                self.assertEqual(self.interrupted(program, *self.stubborn(by.name), by=by, after=1), -by)
                self.assert_ended(by.name)

    def test_signals_that_are_ignored(self) -> None:
        """Under ``nohup``, and in a script's background job, a command and its caller go on."""
        program = "import sys; from ArtaCore.processes import run; sys.exit(run(sys.argv[1:], grace=0.5).returncode)"
        for by in (signal.SIGHUP, signal.SIGINT):
            with self.case(signal=by.name):
                waits = 'until [ -e "$(dirname "$0")/sent" ]; do sleep 0.02; done; exit 3'
                code = self.interrupted(program, *self.stubborn(by.name, waits), by=by, after=1, handled="SIG_IGN")
                self.assertEqual(code, 3)
                self.assert_ended(by.name)

    def test_signals_while_threads_run_commands(self) -> None:
        program = ("import sys\n"
                   "from ArtaCore.processes import command_pool, run\n"
                   "command, names = sys.argv[1:4], sys.argv[4:]\n"
                   "with command_pool(2) as pool:\n"
                   "    jobs = [pool.submit(run, [*command, name], grace=0.5) for name in names]\n")
        command, names = self.stubborn("")[:3], ("first", "second", "third")
        for waits, by in ((True, signal.SIGINT), (True, signal.SIGTERM), (False, signal.SIGINT), (False, signal.SIGHUP)):
            with self.case(waits_for_a_result=waits, signal=by.name):
                code = self.interrupted(program + waits * "    jobs[0].result()\n", *command,
                                        *(str(self.folder / f"{name}.pid") for name in names), by=by, after=2)
                self.assertEqual(code, -by)
                self.assert_ended("first", "second")

    def test_a_signal_that_does_not_wake_the_main_thread(self) -> None:
        """It comes as the thread begins to wait. Here another thread gets it, which has the same effect."""
        program = ("import signal, sys\n"
                   "from ArtaCore.processes import command_pool, run\n"
                   "with command_pool(1) as pool:\n"
                   "    job = pool.submit(run, sys.argv[1:], grace=0.5)\n"
                   "    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT})\n"
                   "    try: job.result()\n"
                   "    finally: signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGINT})\n")
        self.assertEqual(self.interrupted(program, *self.stubborn("child"), by=signal.SIGINT, after=1, within=30),
                         -signal.SIGINT)
        self.assert_ended("child")

    def test_a_signal_whose_exception_is_caught(self) -> None:
        """``subTest`` takes it for one more failure."""
        program = ("import sys\n"
                   "from ArtaCore.processes import command_pool, run\n"
                   "with command_pool(1) as pool:\n"
                   "    try: pool.submit(run, sys.argv[1:], grace=0.5).result()\n"
                   "    except BaseException: pass\n")
        for by in (signal.SIGINT, signal.SIGTERM):
            with self.case(signal=by.name):
                self.assertEqual(self.interrupted(program, *self.stubborn(by.name), by=by, after=1, within=30), -by)
                self.assert_ended(by.name)

    def test_a_command_of_the_main_thread_beside_a_pool(self) -> None:
        """One signal ends all, though the block catches what the main thread hears of it."""
        program = ("import sys\n"
                   "from ArtaCore.processes import command_pool, run\n"
                   "command, names = sys.argv[1:4], sys.argv[4:]\n"
                   "with command_pool(1) as pool:\n"
                   "    pool.submit(run, [*command, names[0]], grace=0.5)\n"
                   "    try: run([*command, names[1]], grace=0.5)\n"
                   "    except BaseException: pass\n")
        for by in (signal.SIGINT, signal.SIGTERM):
            with self.case(signal=by.name):
                code = self.interrupted(program, *self.stubborn("")[:3],
                                        *(str(self.folder / f"{name}.pid") for name in ("pool", "main")), by=by, after=2,
                                        within=30)
                self.assertEqual(code, -by)
                self.assert_ended("pool", "main")

    def test_a_pool_in_a_pool(self) -> None:
        with command_pool(1), self.assertRaisesRegex(RuntimeError, "inside another"), command_pool(1):
            pass

    def test_a_suite_that_is_stopped_stops(self) -> None:
        """``unittest`` takes an exception for the failure of one test and goes on with the next."""
        program = ("import sys, unittest\n"
                   "from pathlib import Path\n"
                   "from ArtaCore.processes import run\n"
                   "command, following = sys.argv[1:5], Path(sys.argv[5])\n"
                   "class Suite(unittest.TestCase):\n"
                   "    def test_1(self) -> None: run(command, grace=0.5)\n"
                   "    def test_2(self) -> None: following.touch()\n"
                   "unittest.main(argv=sys.argv[:1])\n")
        following = self.folder / "following"
        for by in (signal.SIGINT, signal.SIGTERM):
            with self.case(signal=by.name):
                self.interrupted(program, *self.stubborn(by.name), str(following), by=by, after=1)
                self.assertFalse(following.exists(), "the next test ran")
                self.assert_ended(by.name)

    def test_error_while_threads_run_commands(self) -> None:
        with self.assertRaisesRegex(ValueError, "wrong"), command_pool(1) as pool:
            running = pool.submit(run, self.stubborn("child"), grace=0.5)
            waiting = pool.submit(run, self.stubborn("waiting"), grace=0.5)
            self.wait_until(self.pids, "the command has started")
            raise ValueError("wrong")
        self.assertTrue(running.done() and waiting.cancelled())
        self.assert_ended("child")

    def test_thread_that_no_one_can_interrupt(self) -> None:
        errors: list[RuntimeError] = []

        def start() -> None:
            try:
                run(["/bin/sh", "-c", "true"])
            except RuntimeError as error:
                errors.append(error)

        thread = Thread(target=start)
        thread.start()
        thread.join()
        self.assertEqual(len(errors), 1)

    def test_each_caller_has_time_for_its_own_commands(self) -> None:
        graces = [grace_of_commands()]
        for _ in range(3):
            with patch.dict(os.environ, {GRACE_VARIABLE: str(graces[-1])}):
                graces.append(grace_of_commands())
        for outer, inner in itertools.pairwise(graces):
            with self.subTest(outer=outer, inner=inner):
                self.assertGreater(outer, inner + KILL_SECONDS)
        with patch.dict(os.environ, {GRACE_VARIABLE: str(graces[-1])}), self.assertRaises(RuntimeError):
            run(["/bin/sh", "-c", "true"])


class Heard(Exception):
    """What the handlers raise that the tests below give this program."""


class HearsOnce(StartsPrograms):
    """A program hears of a signal once, in its own handler and after its commands have ended, wherever the signal
    comes. Then it has its handlers back. In these tests, this suite is the program."""

    def setUp(self) -> None:
        super().setUp()
        self.heard: list[int] = []
        self.raises = True
        for each in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGALRM):
            self.addCleanup(signal.signal, each, signal.signal(each, self.hear))
        self.handlers = self.present_handlers()
        self.held = signal.pthread_sigmask(signal.SIG_BLOCK, ())
        self.addCleanup(signal.pthread_sigmask, signal.SIG_SETMASK, self.held)

    def hear(self, signum: int, _frame: FrameType | None) -> None:
        self.heard.append(signum)
        if self.raises:
            raise Heard(signum)

    def present_handlers(self) -> dict[signal.Signals, SignalHandler]:
        return {each: signal.getsignal(each)
                for each in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGALRM, NUDGE)}

    @contextlib.contextmanager
    def hears(self) -> Iterator[None]:
        """The program hears of a signal in this block, which nothing else ends but the signal."""
        with self.assertRaises(Heard) as raised:
            yield
        if not isinstance(raised.exception.__context__, CancelledError | None):
            raise raised.exception.__context__

    def assert_heard(self, *signals: signal.Signals) -> None:
        """And nothing is left of the block that they came in."""
        heard = self.heard.copy()
        self.heard.clear()
        self.assertEqual(heard, list(signals))
        self.assertEqual(self.present_handlers(), self.handlers)
        self.assertEqual(signal.pthread_sigmask(signal.SIG_SETMASK, self.held), self.held, "the signals held back")
        self.wait_until(lambda: threading.enumerate() == [threading.main_thread()], "the threads have ended")
        with command_pool(1) as pool:
            self.assertEqual(pool.submit(run, ["/bin/sh", "-c", "exit 3"]).result().returncode, 3)

    @contextlib.contextmanager
    def nudges(self) -> Iterator[Mock]:
        """They are counted, and do not reach the main thread: only the test interrupts it."""
        with patch("signal.pthread_kill") as nudge, patch.object(processes, "NUDGE_SECONDS", 0.01):
            yield nudge

    def wait_for_the_end(self, nudge: Mock) -> None:
        """Of all that the block has started. A signal has come, and then NUDGE is called again."""
        before = nudge.call_count
        self.wait_until(lambda: nudge.call_count > before + 1, "the commands and the jobs have ended")

    @contextlib.contextmanager
    def another_takes(self, signum: signal.Signals, place: int) -> Iterator[list[None]]:
        """Another thread takes the signal, at the moment with this number. There is a moment before and one after each
        call that sets a handler, holds signals back or sends one. The list has those that have come."""
        moments: list[None] = []
        hold = signal.pthread_sigmask

        def take() -> None:
            hold(signal.SIG_UNBLOCK, {signum})
            os.kill(os.getpid(), signum)

        def moment() -> None:
            moments.append(None)
            if len(moments) == place:
                taker = Thread(target=take)
                taker.start()
                taker.join()

        def step(function: Callable[..., Any]) -> Callable[..., Any]:
            def between_two_moments(*arguments: Any) -> Any:
                moment()
                result = function(*arguments)
                moment()
                return result
            return between_two_moments

        with (patch("signal.signal", step(signal.signal)), patch("signal.pthread_sigmask", step(hold)),
              patch("signal.raise_signal", step(signal.raise_signal))):
            yield moments

    def test_while_the_handlers_change_hands(self) -> None:
        """The signal comes at each step of that in turn."""
        for by, self.raises in itertools.product((signal.SIGTERM, signal.SIGINT), (True, False)):
            for place in itertools.count(1):
                with self.another_takes(by, place) as moments, contextlib.suppress(Heard, CancelledError):
                    run(["/bin/sh", "-c", "true"])
                if len(moments) < place:
                    break
                with self.subTest(signal=by.name, raises=self.raises, place=place):
                    self.assert_heard(by)
            self.assertGreater(place, 4 * len(self.handlers))

    def test_an_alarm_after_a_request_to_end(self) -> None:
        """The program may catch what its own alarm raises, and go on. So it hears of the request as well, at whichever
        step of leaving the block the alarm comes."""
        for place in itertools.count(1):
            with contextlib.ExitStack() as afterwards, contextlib.suppress(Heard), command_pool(1):
                afterwards.enter_context(self.nudges())
                signal.raise_signal(signal.SIGTERM)
                moments = afterwards.enter_context(self.another_takes(signal.SIGALRM, place))
            if len(moments) < place:
                break
            with self.subTest(place=place):
                self.assertEqual(self.heard.count(signal.SIGTERM), 1)
                self.assert_heard(*map(signal.Signals, self.heard))
            self.heard.clear()
        self.assertGreater(place, 2 * len(self.handlers))

    def test_the_thread_starts_after_the_exchange(self) -> None:
        """Before, a signal would end the program and leave the thread's command. And if the thread cannot start, the
        program has its handlers back, and hears of what another thread took meanwhile."""
        come, taken = Event(), Event()

        def take() -> None:
            come.wait(60)
            os.kill(os.getpid(), signal.SIGTERM)
            taken.set()

        def start(_thread: Thread) -> None:
            held = signal.pthread_sigmask(signal.SIG_BLOCK, ())  # and so would the thread
            for each, handler in self.present_handlers().items():
                self.assertNotEqual(handler, self.handlers[each], each.name)
                self.assertIn(each, held)
            if taker.is_alive():
                come.set()
                taken.wait(60)
            raise RuntimeError("no thread")

        taker = Thread(target=take)
        with patch("threading.Thread.start", start), self.assertRaisesRegex(RuntimeError, "no thread"):
            run(["/bin/sh", "-c", "true"])
        self.assert_heard()
        taker.start()
        with patch("threading.Thread.start", start), self.assertRaises(Heard):
            run(["/bin/sh", "-c", "true"])
        taker.join()
        self.assert_heard(signal.SIGTERM)

    def test_a_request_to_end_after_an_alarm(self) -> None:
        """A program may catch what its own alarm raises, and go on. The request comes at each step of the alarm's
        handler in turn."""
        for place in itertools.count():
            steps = itertools.count()

            def trace(frame: FrameType, event: str, _argument: object) -> Any:
                if frame.f_code is not note.__code__:
                    return None
                frame.f_trace_opcodes = True
                if event == "opcode" and next(steps) == place:
                    signal.raise_signal(signal.SIGTERM)
                return trace

            with self.nudges(), self.hears(), command_pool(1):
                note: Any = signal.getsignal(signal.SIGALRM)
                sys._getframe().f_trace_opcodes = True  # in any frame: Python 3.12 looks for it as the trace begins
                sys.settrace(trace)
                signal.raise_signal(signal.SIGALRM)
                sys.settrace(None)
            asked = next(steps) > place
            with self.subTest(step=place):
                self.assert_heard(signal.SIGTERM if asked else signal.SIGALRM)
            if not asked:
                break
        self.assertGreater(place, 0)

    def test_while_the_main_thread_does_something_else(self) -> None:
        """It hears of the signal once the commands and the jobs have ended."""
        for by in (signal.SIGINT, signal.SIGTERM):
            with self.case(signal=by.name):
                steps: list[str] = []
                hears = Event()

                def job() -> None:
                    try:
                        run(self.stubborn("child"), grace=0.5, stdout=subprocess.DEVNULL)
                    finally:
                        steps.append("main thread, then job" if hears.wait(1) else "job")

                with self.hears(), command_pool(1) as pool:
                    ended = pool.submit(job)
                    self.wait_until(self.pids, "the command has started")
                    try:
                        signal.raise_signal(by)
                        time.sleep(60)
                    finally:
                        hears.set()
                        steps.append("main thread")
                self.assertEqual(steps, ["job", "main thread"])
                self.assertIsInstance(ended.exception(), CancelledError)
                self.assert_heard(by)
                self.assert_ended("child")

    def test_while_the_main_thread_waits_in_short_steps(self) -> None:
        """Each is a call of its own, so that it never stands still for long."""
        with self.hears(), command_pool(1) as pool:
            job = pool.submit(run, self.stubborn("child"), grace=0.5, stdout=subprocess.DEVNULL)
            self.wait_until(self.pids, "the command has started")
            signal.raise_signal(signal.SIGTERM)
            for _ in range(100):
                Event().wait(0.05)
            self.fail("nothing has interrupted it")
        self.assertIsInstance(job.exception(), CancelledError)
        self.assert_heard(signal.SIGTERM)

    def test_when_the_main_thread_is_asked_again(self) -> None:
        """Where it may hold a lock, it has NUDGE_SECONDS to go on, as it may clean up after a command. If it is found
        there again, it may wait in short steps, and is asked once more at once."""
        def ask() -> None:
            Thread(target=signal.raise_signal, args=(NUDGE,)).run()  # in the main thread, in a frame of `threading`

        with (patch("signal.pthread_kill") as nudge, patch.object(processes, "NUDGE_SECONDS", 3600), self.hears(),
              command_pool(1)):
            signal.raise_signal(signal.SIGTERM)
            self.wait_until(lambda: nudge.call_count == 2, "the block's commands have ended")
            ask()
            time.sleep(0.1)
            self.assertEqual(nudge.call_count, 2)
            ask()
            self.wait_until(lambda: nudge.call_count == 3, "it is asked again")
        self.assert_heard(signal.SIGTERM)

    def test_while_the_main_thread_cleans_up(self) -> None:
        """After a job that the signal has ended, it is left alone, unless it is asked again. The program hears of the
        signal afterwards."""
        for again in (False, True):
            with self.case(again=again):
                cleaned: list[list[int]] = []
                with self.nudges() as nudge, self.hears(), command_pool(1) as pool:
                    job = pool.submit(run, self.stubborn("child"), grace=0.5, stdout=subprocess.DEVNULL)
                    self.wait_until(self.pids, "the command has started")
                    signal.raise_signal(signal.SIGTERM)
                    try:
                        job.result()
                    finally:
                        self.wait_for_the_end(nudge)
                        if again:
                            signal.raise_signal(signal.SIGTERM)
                        signal.raise_signal(NUDGE)
                        cleaned.append(self.heard.copy())
                self.assertEqual(cleaned, [] if again else [[]])
                self.assert_heard(signal.SIGTERM)

    def test_a_job_that_waits_for_the_main_thread(self) -> None:
        """It holds the program up for a moment only, which waits for the job, or whose block has failed. Here the job's
        own thread takes the signal, which wakes no other."""
        for self.raises in (True, False):
            freed, taken = Event(), Event()

            def job() -> bool:
                signal.raise_signal(signal.SIGTERM)
                taken.set()
                return freed.wait(20)

            with self.subTest(raises=self.raises), patch.object(processes, "KILL_SECONDS", 0.2):
                with self.hears() if self.raises else self.assertRaises(ValueError), command_pool(1) as pool:
                    waiting = pool.submit(job)
                    if self.raises:
                        try:
                            waiting.result()
                        finally:
                            freed.set()
                    taken.wait(60)
                    raise ValueError
                freed.set()
                self.assertTrue(waiting.result(), "the main thread has freed the job")
                self.assert_heard(signal.SIGTERM)

    def test_a_block_that_catches_it(self) -> None:
        """One signal interrupts the block once. When the block ends, or fails because the signal has ended a command,
        the program hears again that it has to end."""
        for fails in (False, True):
            with self.case(fails=fails):
                with self.hears(), command_pool(1) as pool:
                    job = pool.submit(run, self.stubborn("child"), grace=0.5, stdout=subprocess.DEVNULL)
                    self.wait_until(self.pids, "the command has started")
                    with self.assertRaises(Heard):
                        signal.raise_signal(signal.SIGTERM)
                        Event().wait(60)
                    for _ in range(2):
                        signal.raise_signal(NUDGE)
                    self.assertEqual(self.heard, [signal.SIGTERM])
                    with self.assertRaisesRegex(RuntimeError, "after shutdown"):
                        pool.submit(run, ["/bin/sh", "-c", "true"])
                    if fails:
                        job.result()
                self.assert_heard(signal.SIGTERM, signal.SIGTERM)

    def test_a_handler_that_returns(self) -> None:
        """The program lets the block go on, and has heard of each signal."""
        self.raises = False
        for came in ([signal.SIGTERM], [signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGINT]):
            with self.subTest(came=came):
                with self.nudges() as nudge, command_pool(1):
                    for signum in came:
                        signal.raise_signal(signum)
                    self.wait_for_the_end(nudge)
                    signal.raise_signal(NUDGE)
                    self.assertTrue(self.heard, "and before the block ends")
                self.assert_heard(*sorted(set(came)))

    def test_a_program_is_asked_to_end_once(self) -> None:
        """A second SIGTERM would break off what ``run_cli`` does after the first. Here the job's shell ends at the
        first, so that the job ends what is left of its command as well."""
        sent: list[int] = []
        send = os.killpg

        def count_and_send(group: int, signum: int) -> None:
            sent.append(signum)
            send(group, signum)

        with patch("os.killpg", count_and_send), self.hears(), command_pool(1) as pool:
            job = pool.submit(run, self.stubborn("child"), grace=1, stdout=subprocess.DEVNULL)
            self.wait_until(self.pids, "the command has started")
            signal.raise_signal(signal.SIGTERM)
            job.result()
        self.assertEqual(sent.count(signal.SIGTERM), 1)
        self.assert_heard(signal.SIGTERM)
        self.assert_ended("child")

    def test_while_the_block_is_left(self) -> None:
        """The main thread is interrupted at one step of that, each in turn."""
        for self.raises in (True, False):
            for place in itertools.count():
                steps = itertools.count()

                def trace(frame: FrameType, event: str, _argument: object) -> Any:
                    if frame.f_code.co_filename not in (processes.__file__, contextlib.__file__):
                        return None
                    if event == "line" and next(steps) == place:
                        signal.raise_signal(NUDGE)
                    return trace

                with self.nudges() as nudge, contextlib.suppress(Heard):
                    with command_pool(1):
                        signal.raise_signal(signal.SIGTERM)
                        self.wait_for_the_end(nudge)
                        sys.settrace(trace)
                sys.settrace(None)
                with self.subTest(raises=self.raises, step=place):
                    self.assert_heard(signal.SIGTERM)
                if next(steps) <= place:
                    break
            self.assertGreater(place, 0)

    def test_while_the_thread_is_freed(self) -> None:
        """Python drops what a handler raises in the callback of a weak reference, and a thread has one."""
        came: list[str] = []

        def trace(frame: FrameType, _event: str, _argument: object) -> None:
            if frame.f_code.co_name == "_remove" and not came:
                came.append(frame.f_code.co_filename)
                signal.raise_signal(signal.SIGTERM)

        self.addCleanup(sys.settrace, None)
        with self.hears():
            sys.settrace(trace)
            run(["/bin/sh", "-c", "true"])
        sys.settrace(None)
        self.assertEqual([Path(file).stem for file in came], ["_weakrefset"])
        self.assert_heard(signal.SIGTERM)

    def test_where_the_main_thread_may_hold_a_lock(self) -> None:
        """An exception could leave it locked, and a job would wait for it for ever. So the thread is interrupted
        there only if it stands still: then it waits, and has let go of the lock."""
        places: list[FrameType] = []
        went_on: list[bool] = []

        def trace(frame: FrameType, _event: str, _argument: object) -> Any:
            if frame.f_globals["__name__"] not in ("concurrent.futures._base", "threading"):
                return None
            places.append(frame)
            interrupt(NUDGE, frame)
            return trace

        with self.nudges() as nudge, self.hears(), command_pool(1) as pool:
            job = pool.submit(int)
            job.result()
            signal.raise_signal(signal.SIGTERM)
            self.wait_for_the_end(nudge)
            interrupt: Any = signal.getsignal(NUDGE)
            sys.settrace(trace)
            went_on.append(job.done())
            sys.settrace(None)
            interrupt(NUDGE, places[-1])
            went_on.append(False)
        self.assertEqual(went_on, [True])
        self.assert_heard(signal.SIGTERM)


class Contract(unittest.TestCase):
    """``run`` does what ``subprocess.run`` does, but starts with no input and none of a hook's variables."""

    def test_result(self) -> None:
        both = ["/bin/sh", "-c", "cat; echo wrong >&2; exit 3"]
        done = run(both, input="in\r\n", capture_output=True, text=True)
        self.assertEqual((done.args, done.returncode, done.stdout, done.stderr), (both, 3, "in\n", "wrong\n"))
        done_in_bytes = run(both, input=b"in\r\n", capture_output=True)
        self.assertEqual((done_in_bytes.stdout, done_in_bytes.stderr), (b"in\r\n", b"wrong\n"))
        merged = run(both, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual((merged.stdout, merged.stderr), ("wrong\n", None))
        with self.assertRaises(subprocess.CalledProcessError) as raised:
            run(both, check=True, capture_output=True, text=True)
        self.assertEqual((raised.exception.returncode, raised.exception.stderr), (3, "wrong\n"))
        missing = "no-such-program"
        with self.assertRaises(FileNotFoundError):
            run([missing])
        with self.assertRaises(subprocess.TimeoutExpired) as expired:
            run(["/bin/sh", "-c", "sleep 60"], timeout=0.5, grace=0.5)
        self.assertEqual(expired.exception.timeout, 0.5, "the limit that was given, not what was left of it")

    def test_environment(self) -> None:
        with patch.dict(os.environ, {"GIT_DIR": "/author/.git", "KEPT": "yes"}):
            shown = run(["/bin/sh", "-c", 'echo "$GIT_DIR" "$KEPT"'], capture_output=True, text=True).stdout
            given = run(["/bin/sh", "-c", 'echo "$GIVEN" "$KEPT"'], env={"GIVEN": "this"}, capture_output=True,
                        text=True).stdout
        self.assertEqual((shown.split(), given.split()), (["yes"], ["this"]))


@unittest.skipIf(sys.version_info < (3, 13), "the conformance suite is written for Python 3.13")
class OneEntry(unittest.TestCase):
    """Every command of the scripts and the tests starts in ``run``, so that what holds for one holds for all."""

    # The calls that may stand elsewhere. A test that sends a signal to a command has to hold its process.
    OWN: Final = {
        "checker/ArtaCore/Examples/test_check_release.py": {"os.environ", "subprocess.Popen"},
        # It makes the environment, and may import nothing from here.
        "checker/ArtaCore/Input/check_corpus.py": {"os.environ", "subprocess.check_output", "subprocess.run"},
        "checker/ArtaCore/processes.py": {"subprocess.Popen"},
        "checker/scripts/test_command.py": {"subprocess.Popen"},
        "checker/scripts/test_installed.py": {"subprocess.Popen"},
        "checker/scripts/test_period_conversion.py": {"subprocess.Popen"},
        "checker/scripts/test_processes.py": {"os.environ", "subprocess.Popen"},
        "checker/scripts/test_render_command.py": {"subprocess.Popen"},
        # The engine uses `render/` without the checker.
        "checker/scripts/render/mathml.py": {"subprocess.check_output", "subprocess.run"},
        # `metatheory/` is a package of its own, which can be built without the checker.
        "metatheory/scripts/check_release_paths.py": {"os.environ", "subprocess.run"},
    }
    STARTS: Final = {f"subprocess.{name}" for name in
                     ("run", "call", "check_call", "check_output", "getoutput", "getstatusoutput", "Popen")}

    def exceptions(self, tree: ast.AST) -> Iterator[tuple[int, str]]:
        """Each command that starts elsewhere, and each environment that is made from ``os.environ``, with its line."""
        for node in ast.walk(tree):
            match node:
                case ast.Call(func=ast.Attribute() as function) if ast.unparse(function) in self.STARTS:
                    yield node.lineno, ast.unparse(function)
                case ast.ImportFrom(module="subprocess", names=names):
                    yield from ((node.lineno, f"subprocess.{name.name}") for name in names
                                if f"subprocess.{name.name}" in self.STARTS)
                case ast.Dict(keys=keys, values=values):
                    yield from ((node.lineno, "os.environ") for key, value in zip(keys, values)
                                if key is None and ast.unparse(value) == "os.environ")
                case ast.Call(func=ast.Name(id="dict"), args=[first, *_]) if ast.unparse(first) == "os.environ":
                    yield node.lineno, "os.environ"
                case ast.Attribute(attr="copy" | "items") if ast.unparse(node.value) == "os.environ":
                    yield node.lineno, "os.environ"

    def test_commands(self) -> None:
        # `engine/` is an export of another repository.
        files = output(["git", "ls-files", "-z", "--", ":/*.py", ":/checker/conformance/engine-adapter", ":^/engine"],
                       cwd=ROOT).split("\0")[:-1]
        self.assertIn("../metatheory/scripts/check_release_paths.py", files)
        found: dict[str, dict[str, list[int]]] = {}
        for file in files:
            path = (ROOT / file).resolve()
            for line, call in self.exceptions(ast.parse(path.read_text(encoding="utf-8"))):
                found.setdefault(path.relative_to(ROOT.parent).as_posix(), {}).setdefault(call, []).append(line)
        self.maxDiff = None
        self.assertEqual({file: set(calls) for file, calls in found.items()}, self.OWN, found)


if __name__ == "__main__":
    unittest.main()
