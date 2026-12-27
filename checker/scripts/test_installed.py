"""What a user of the commands meets outside Lean, whose programs are stand-ins here: the files that the commands
write, what they check before a long run, and what they leave behind."""
from __future__ import annotations

from collections.abc import Callable
import os
from pathlib import Path
from queue import SimpleQueue
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
from typing import Final
import unittest
from unittest.mock import patch

from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run
from scripts.installed import CHECKER_PID, end_with_the_checker

ROOT: Final = Path(__file__).resolve().parents[1]
INSTALLED: Final = ROOT / "scripts/installed.py"


def program(path: Path, body: str) -> None:
    path.write_text(f"#!/bin/sh\n{body}\n", encoding="utf-8")
    path.chmod(0o755)


def dead(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return True
    return False


class Commands(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name).resolve()
        self.tools = self.folder / "tools"
        self.tools.mkdir()

    def command(self, script: Path, *arguments: str | Path, only_tools: bool = False) -> subprocess.CompletedProcess[str]:
        """Run a script with the stand-ins first on PATH, or with nothing else on it."""
        path = str(self.tools) if only_tools else f"{self.tools}{os.pathsep}{os.environ['PATH']}"
        return run([sys.executable, script, *arguments], cwd=self.folder, env={"PATH": path, "TMPDIR": str(self.folder)},
                   capture_output=True, text=True)

    def copied(self) -> Path:
        """The launcher and the scripts of the checker, without a build."""
        checker = self.folder / "checker"
        shutil.copytree(ROOT / "scripts", checker / "scripts", ignore=shutil.ignore_patterns("render", "test_*"))
        shutil.copytree(ROOT / "ArtaCore", checker / "ArtaCore", ignore=shutil.ignore_patterns("*.lean"))
        for name in ("arta-lean", "lean-toolchain"):
            shutil.copy(ROOT / name, checker)
        return checker

    def test_new_writes_as_the_user_does_and_names_its_file(self) -> None:
        mine = self.folder / "mine"
        mine.write_text("", encoding="utf-8")
        first = self.folder / "First.lean"
        self.assertEqual(self.command(INSTALLED, "new", first).returncode, 0)
        self.assertEqual(first.read_bytes(), (ROOT / "starters/First.lean").read_bytes())
        self.assertEqual(stat.filemode(first.stat().st_mode), stat.filemode(mine.stat().st_mode))
        for target, message in ((first, "already exists"), (self.folder / "absent/First.lean", "does not exist")):
            with self.subTest(message):
                done = self.command(INSTALLED, "new", target)
                self.assertEqual(done.returncode, 1)
                self.assertRegex(done.stderr, rf"\A{target}: .*{message}")
        self.assertEqual(sorted(path.name for path in self.folder.iterdir()), ["First.lean", "mine", "tools"])

    def test_a_replay_looks_for_its_tools_and_its_output_first(self) -> None:
        for name in ("git", "lake", "lean"):
            program(self.tools / name, f"touch '{self.folder}/started'\nexit 9")
        done = self.command(INSTALLED, "replay", only_tools=True)
        self.assertEqual((done.returncode, done.stderr), (1, "The replay needs shasum, which is not on PATH.\n"))
        output = self.folder / "examples"
        output.mkdir()
        (output / "README.md").write_text("Mine.\n", encoding="utf-8")
        done = self.command(ROOT / "ArtaCore/Examples/replay_bundles.py", output)
        self.assertEqual((done.returncode, done.stderr), (1, f"choose an empty bundle output directory: {output}\n"))
        program(self.tools / "shasum", "exit 0")
        done = self.command(ROOT / "ArtaCore/Examples/replay_bundles.py", self.folder / "new", only_tools=True)
        self.assertEqual(done.returncode, 1)
        self.assertRegex(done.stderr, r"\AThe pages of the bundles: .*needs Node\.js")
        self.assertFalse((self.folder / "started").exists())

    def test_doctor_says_that_the_build_is_old(self) -> None:
        built = self.copied()
        program(self.tools / "lean", "echo 'Lean (a stand-in)'")
        asked = "The build is older than the sources."
        for name, body in (("current", "exit 0"), ("old", '[ "$1" = build ] || exit 0\necho "$*" >> asked\nexit 3')):
            with self.subTest(name):
                program(self.tools / "lake", body)
                self.assertNotIn(asked, self.command(built / "scripts/installed.py", "doctor").stderr)
                self.assertFalse((built / "asked").exists(), "Lake was asked before there was a build")
        for output in ("bin/arta-lean", "lib/lean/ArtaReader.olean"):
            (built / ".lake/build" / output).parent.mkdir(parents=True)
            (built / ".lake/build" / output).touch()
        done = self.command(built / "scripts/installed.py", "doctor")
        self.assertEqual(done.returncode, 1)
        self.assertIn(asked, done.stderr)
        self.assertEqual((built / "asked").read_text(encoding="utf-8"), "build --no-build\n")
        program(self.tools / "lake", "exit 0")
        self.assertNotIn(asked, self.command(built / "scripts/installed.py", "doctor").stderr)

    def test_a_run_ends_with_the_checker_that_started_it_but_not_with_a_shell(self) -> None:
        """A check of an indexed theorem is the child of the checker. A replay is started by the launcher itself, so
        its parent is the user's shell, which may end first: `nohup ./arta-lean replay &`."""
        checker = self.copied()
        built = checker / ".lake/build/bin/arta-lean"
        built.parent.mkdir(parents=True)
        # What the checker does for `check FILE --theorem NAME`, and Lake's `env`.
        program(built, f'{CHECKER_PID}=$$ python3 -I "$ARTA_LEAN_CHECKER/scripts/installed.py" check "$2" "$4"\nexit $?')
        program(self.tools / "lake", 'shift\nexec "$@"')
        program(self.tools / "python3", f"exec '{sys.executable}' \"$@\"")
        # The first command of both runs. It names its process and theirs, and outlasts the test.
        program(self.tools / "git", 'echo "$$ $PPID" > "$NAMED.part"\nmv "$NAMED.part" "$NAMED"\nexec sleep 600')
        reads = checker / "ArtaCore/Input/check_corpus.py"
        self.assertIn("timeout=30)", limited := reads.read_text(encoding="utf-8"))
        reads.write_text(limited.replace("timeout=30)", "timeout=600)"), encoding="utf-8")
        script = """
NAMED="$PWD/check" nohup checker/arta-lean check Mine.lean --theorem Any.theorem & echo $! > checker.pid
NAMED="$PWD/replay" nohup checker/arta-lean replay &
read the_end_of_the_input"""
        self.addCleanup(self.end_what_was_named)
        environment = {**git_environment(), "PATH": f"{self.tools}{os.pathsep}{os.environ['PATH']}"}
        # Not `run`, which ends whatever the shell leaves: it leaves both runs here. The block ends the shell.
        with (self.folder / "output").open("wb") as output, subprocess.Popen(
                ["/bin/sh", "-c", script], cwd=self.folder, stdin=subprocess.PIPE, stdout=output, stderr=output,
                env=environment, start_new_session=True):
            self.wait_until(lambda: bool(self.named("check") and self.named("replay")), "both runs start")
        time.sleep(2)  # A run that watched for the end of the shell looks once a second.
        os.kill(int((self.folder / "checker.pid").read_text()), signal.SIGTERM)
        self.wait_until(lambda: not self.alive("check"), "the check ends with its checker")
        self.assertEqual(len(self.alive("replay")), 2, "the replay ended with its shell")
        os.kill(self.named("replay")[1], signal.SIGTERM)
        self.wait_until(lambda: not self.alive("replay"), "a signal ends the replay")

    def test_the_watch_takes_no_signal(self) -> None:
        """The main thread would notice it even while that holds the signals back, as when it changes their handlers."""
        held: SimpleQueue[set[signal.Signals | int]] = SimpleQueue()
        with (patch("scripts.installed.end_with", lambda _checker: held.put(signal.pthread_sigmask(signal.SIG_BLOCK, ()))),
              patch.dict("os.environ", {CHECKER_PID: "0"})):
            end_with_the_checker()
            self.assertLessEqual({signal.SIGTERM, signal.SIGHUP, signal.SIGINT, signal.SIGALRM}, held.get(timeout=60))

    def named(self, run_name: str) -> list[int]:
        named = self.folder / run_name
        return [int(pid) for pid in named.read_text().split()] if named.exists() else []

    def alive(self, run_name: str) -> list[int]:
        return [pid for pid in self.named(run_name) if not dead(pid)]

    def end_what_was_named(self) -> None:
        for pid in (*self.alive("check"), *self.alive("replay")):
            os.kill(pid, signal.SIGKILL)

    def wait_until(self, holds: Callable[[], bool], what: str) -> None:
        limit = time.monotonic() + 60
        while not holds():
            if time.monotonic() > limit:
                self.fail(f"not after a minute: {what}\n" + (self.folder / "output").read_text(encoding="utf-8"))
            time.sleep(0.05)

    def test_the_shell_controls_remove_their_folders(self) -> None:
        for name in ("lake", "lean"):
            program(self.tools / name, "exit 0")
        kept = self.folder / "kept"
        kept.mkdir()
        environment = {"PATH": f"{self.tools}{os.pathsep}{os.environ['PATH']}", "TMPDIR": str(kept), "LEAN_PATH": "x"}
        for control, arguments, status in (("ArtaCore/Input/check-heading-input.sh", (), 0),
                                           ("ArtaCore/Examples/check-manuscript.sh", ("true",), 1)):
            with self.subTest(control):
                done = run(["/bin/bash", ROOT / control, *arguments], cwd=ROOT, env=environment, capture_output=True, text=True)
                self.assertEqual(done.returncode, status, done.stderr)
                self.assertEqual(list(kept.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
