"""The public theorem name selects one of the existing reviewed interfaces."""

from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from types import FrameType
from typing import Any
import unittest
from unittest.mock import patch

from ArtaCore import processes
from ArtaCore.Examples.check_release import (
    ROOT, prepare_proof, release_environment, render_document, run_driver, select_theorem, staged_proof)
from ArtaCore.Examples import check_release, replay_bundles
from ArtaCore.Examples.release_bundles import EXAMPLES, FILES, Run, verify_run
from ArtaCore.Input import check_corpus
from ArtaCore.Input.check_corpus import after_corpus_check, tracked_text
from ArtaCore.Input.justifications import justification_slots
from scripts import installed
from scripts.test_processes import heed_signals

# The Python of a release operation, for a test that builds a checker of its own. `ArtaCore/Input/check_corpus.py`
# belongs to it, but most of these tests write one that needs no Git.
OPERATION_FILES = ("scripts/installed.py", "scripts/publish.py", "ArtaCore/processes.py",
                   "ArtaCore/Examples/check_release.py", "ArtaCore/Examples/release_bundles.py",
                   "ArtaCore/Input/justifications.py")


def stand_in_corpus(sysroot: Path) -> str:
    """A `check_corpus.py` that finds nothing to check and gives the driver this folder in place of Lean's."""
    return (
        "from collections.abc import Callable\n"
        "import os\n"
        "from pathlib import Path\n"
        "from typing import TypeVar\n"
        "Result = TypeVar('Result')\n"
        "def git_environment() -> dict[str, str]:\n"
        "    return dict(os.environ)\n"
        "def manifest_entries(_manifest: str) -> dict[str, tuple[str, str]]:\n"
        "    return {}\n"
        "def tracked_text(_root: Path, file: str) -> str:\n"
        "    if file == 'lean-toolchain':\n"
        "        return 'leanprover/lean4:v4.36.0\\n'\n"
        "    if file == 'lake-manifest.json':\n"
        "        return '{\"packagesDir\": \".lake/packages\", \"packages\": []}'\n"
        "    raise ValueError(f'unexpected tracked_text: {file}')\n"
        "def after_corpus_check(_root: Path, driver: Callable[[Path], Result]) -> Result:\n"
        f"    return driver(Path({str(sysroot)!r}))\n"
    )


class ReleaseEnvironment(unittest.TestCase):
    def test_lean_panics_are_fatal_independently_of_the_caller(self) -> None:
        inherited = {key: value for key, value in os.environ.items() if key != "LEAN_ABORT_ON_PANIC"}
        for caller in (inherited, {**inherited, "LEAN_ABORT_ON_PANIC": "0"}):
            with self.subTest(caller=caller.get("LEAN_ABORT_ON_PANIC")), patch.dict(os.environ, caller, clear=True):
                self.assertEqual(release_environment().get("LEAN_ABORT_ON_PANIC"), "1")


class ReleaseTheoremIndex(unittest.TestCase):
    index = Path(__file__).with_name("release-theorems.tsv").read_text()
    modules = (ROOT / "ArtaCore/Input/release-corpus.tsv").read_text()

    def test_one_reviewed_interface_per_published_theorem(self) -> None:
        rows = [line.split() for line in self.index.splitlines() if line and not line.startswith("#")]
        self.assertEqual([row[2] for row in rows], [example.name for example in EXAMPLES])
        self.assertEqual(len({row[0] for row in rows}), 11)
        for qualified, module, key in rows:
            with self.subTest(target=qualified):
                entry = select_theorem(qualified, self.index, self.modules)
                self.assertEqual((entry.module, entry.example.name), (module, key))
                self.assertEqual(entry, select_theorem(qualified.rsplit(".", 1)[1], self.index, self.modules))

    def test_external_and_nonexample_theorems_have_no_interface(self) -> None:
        for name in ("ExternalBook.example", "Corpus.Axler.norm_coe_ne_zero"):
            with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, "new proofs of its indexed theorems, which `arta-lean theorems` lists"):
                select_theorem(name, self.index, self.modules)

    def test_timed_out_driver_preserves_its_checkpoint(self) -> None:
        entry = select_theorem("zero_smul", self.index, self.modules)
        for stage in (None, "startup", "parse", "heading", "kernel", "complete"):
            with self.subTest(stage=stage), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                proof = root / "Proof.arta"
                proof.write_bytes((ROOT / "manuscripts/zero_smul/proof.arta.lean").read_bytes())

                def expire(_sysroot: Path, run: Path, _driver: Path) -> None:
                    if stage is not None:
                        record = run / ".cache/prototype/parser/zero_smul.json"
                        record.write_text(json.dumps({"proof": entry.example.name, "stage": stage}))
                    raise subprocess.TimeoutExpired(["lean"], 1)

                with patch.object(check_release, "ROOT", root), patch.object(check_release, "run_driver", expire):
                    result = check_release.check_manuscript(root, proof, entry)
                self.assertEqual(result["stage"], stage or "startup")
                self.assertEqual(result["unanswered"], "timeout")
                self.assertFalse(result["unsupported"])
                self.assertTrue(result["error"])

    def test_timeout_checkpoint_requires_matching_proof_key(self) -> None:
        entry = select_theorem("zero_smul", self.index, self.modules)
        bad_records: tuple[tuple[str, dict[str, object]], ...] = (
            ("missing proof complete", {"stage": "complete"}),
            ("missing proof parse", {"stage": "parse"}),
            ("null proof complete", {"proof": None, "stage": "complete"}),
            ("wrong proof complete", {"proof": "scalar_neg_smul", "stage": "complete"}),
            ("non-string proof", {"proof": 7, "stage": "parse"}),
        )
        for label, payload in bad_records:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                proof = root / "Proof.arta"
                proof.write_bytes((ROOT / "manuscripts/zero_smul/proof.arta.lean").read_bytes())

                def expire(_sysroot: Path, run: Path, _driver: Path) -> None:
                    record = run / ".cache/prototype/parser/zero_smul.json"
                    record.write_text(json.dumps(payload))
                    raise subprocess.TimeoutExpired(["lean"], 1)

                with (patch.object(check_release, "ROOT", root),
                      patch.object(check_release, "run_driver", expire),
                      self.assertRaisesRegex(ValueError, "proof")):
                    check_release.check_manuscript(root, proof, entry)

    def test_installed_check_reports_timeout_before_parsing(self) -> None:
        entry = select_theorem("zero_smul", self.index, self.modules)
        proof = ROOT / "manuscripts/zero_smul/proof.arta.lean"
        for boundary, stage in (("selection", "selection"), ("corpus", "startup")):
            with self.subTest(boundary=boundary):
                out = StringIO()
                with (patch.object(installed, "theorem_entry", return_value=entry) as select,
                      patch.object(check_corpus, "tracked_text", side_effect=TimeoutError("corpus deadline")),
                      redirect_stdout(out)):
                    if boundary == "selection":
                        select.side_effect = TimeoutError("selection deadline")
                    self.assertEqual(installed.main(["check", str(proof), "zero_smul"]), 0)
                result = json.loads(out.getvalue())
                self.assertEqual(result["stage"], stage)
                self.assertEqual(result["target"], "zero_smul" if stage == "selection" else entry.target)
                self.assertEqual(result["unanswered"], "timeout")
                self.assertFalse(result["unsupported"])


class ReplayOneAtATime(unittest.TestCase):
    @staticmethod
    def _complete_verdict(key: str, *, mutation_rejected: bool = True) -> str:
        return json.dumps({
            "proof": key,
            "stage": "complete",
            "parsed": True,
            "headingChecked": True,
            "kernelChecked": True,
            "coreChecked": True,
            "surfaceChecked": True,
            "headingMutationRejected": True,
            "mutationRejected": mutation_rejected,
        })

    @staticmethod
    def _record_path(run: Path, key: str) -> Path:
        by_name = {example.name: example for example in EXAMPLES}
        example = by_name[key]
        prototype = run / ".cache/prototype"
        if example.kind == "parser":
            return prototype / "parser" / f"{key}.json"
        return prototype / "6ab" / key / "checker-record.json"

    def test_check_published_runs_one_driver_per_example(self) -> None:
        seen: list[str] = []
        read_back: list[tuple[Path, ...]] = []
        published_driver = Path(check_release.__file__).with_name("Published.lean")
        document_driver = published_driver.with_name("DocumentControls.lean")
        out = StringIO()

        def fake_driver(_sysroot: Path, run: Path, driver: Path, *operands: Path) -> None:
            if driver == document_driver:
                self.assertEqual(len(seen), len(EXAMPLES), "the documents are read back before the last check")
                read_back.append(operands)
                return
            self.assertEqual(driver, published_driver)
            selection = run / "published.json"
            self.assertTrue(selection.is_file(), "published.json must select the single proof to check")
            data = json.loads(selection.read_text())
            key = data["key"]
            self.assertIsInstance(key, str)
            seen.append(key)
            # Proofs after the current one must not have been prepared yet.
            later = EXAMPLES[len(seen):]
            for pending in later:
                folder = run / ".cache/prototype" / ("examples" if pending.kind == "parser" else "6ab") / pending.name
                self.assertFalse(folder.exists(), f"later proof {pending.name} prepared ahead of {key}")
            self._record_path(run, key).write_text(self._complete_verdict(key))

        with tempfile.TemporaryDirectory() as work:
            run = Path(work)
            with patch.object(check_release, "run_driver", fake_driver), redirect_stdout(out):
                check_release.check_published(Path("/sysroot"), run)
            self.assertFalse((run / "published.json").exists())

            expected_documents = tuple(
                path for example in EXAMPLES
                for path in (staged_proof(run / ".cache/prototype", example),
                             render_document(run / ".cache/prototype", example)))

        expected_names = [example.name for example in EXAMPLES]
        self.assertEqual(seen, expected_names)
        self.assertEqual(read_back, [expected_documents])
        self.assertEqual(
            out.getvalue().splitlines(),
            ["Checking every published proof and its heading and body controls.",
             *(f"Checked {name}" for name in expected_names)],
        )

    def test_check_published_stops_on_driver_failure_and_cleans_selection(self) -> None:
        seen: list[str] = []
        out = StringIO()

        def fail_on_second(_sysroot: Path, run: Path, _driver: Path) -> None:
            key = json.loads((run / "published.json").read_text())["key"]
            seen.append(key)
            if len(seen) == 2:
                raise subprocess.CalledProcessError(1, ["lean"])
            self._record_path(run, key).write_text(self._complete_verdict(key))

        with tempfile.TemporaryDirectory() as work:
            run = Path(work)
            with (patch.object(check_release, "run_driver", fail_on_second),
                  redirect_stdout(out),
                  self.assertRaises(subprocess.CalledProcessError)):
                check_release.check_published(Path("/sysroot"), run)
            self.assertFalse((run / "published.json").exists())

        self.assertEqual(seen, [EXAMPLES[0].name, EXAMPLES[1].name])

    def test_check_published_stops_on_incomplete_verdict(self) -> None:
        seen: list[str] = []
        out = StringIO()

        def bad_verdict(_sysroot: Path, run: Path, _driver: Path) -> None:
            key = json.loads((run / "published.json").read_text())["key"]
            seen.append(key)
            self._record_path(run, key).write_text(self._complete_verdict(key, mutation_rejected=False))

        with tempfile.TemporaryDirectory() as work:
            run = Path(work)
            with (patch.object(check_release, "run_driver", bad_verdict),
                  redirect_stdout(out),
                  self.assertRaisesRegex(ValueError, "incomplete proof check")):
                check_release.check_published(Path("/sysroot"), run)
            self.assertFalse((run / "published.json").exists())

        self.assertEqual(seen, [EXAMPLES[0].name])

    def test_check_published_refuses_replayed_and_missing_proof_verdict(self) -> None:
        first_key, second_key = EXAMPLES[0].name, EXAMPLES[1].name

        with self.subTest("replayed first verdict at second path"), tempfile.TemporaryDirectory() as work:
            run = Path(work)
            seen: list[str] = []
            out = StringIO()

            def replay_first_verdict(_sysroot: Path, run_dir: Path, _driver: Path) -> None:
                key = json.loads((run_dir / "published.json").read_text())["key"]
                seen.append(key)
                if key == first_key:
                    self._record_path(run_dir, first_key).write_text(self._complete_verdict(first_key))
                else:
                    first_bytes = self._record_path(run_dir, first_key).read_bytes()
                    self._record_path(run_dir, key).write_bytes(first_bytes)

            with (patch.object(check_release, "run_driver", replay_first_verdict),
                  redirect_stdout(out),
                  self.assertRaisesRegex(ValueError, "proof")):
                check_release.check_published(Path("/sysroot"), run)
            self.assertFalse((run / "published.json").exists())
            self.assertEqual(seen, [first_key, second_key])
            lines = out.getvalue().splitlines()
            self.assertIn(f"Checked {first_key}", lines)
            self.assertNotIn(f"Checked {second_key}", lines)

        with self.subTest("missing proof key"), tempfile.TemporaryDirectory() as work:
            run = Path(work)
            seen = []
            out = StringIO()

            def omit_proof_key(_sysroot: Path, run_dir: Path, _driver: Path) -> None:
                key = json.loads((run_dir / "published.json").read_text())["key"]
                seen.append(key)
                verdict = json.loads(self._complete_verdict(key))
                del verdict["proof"]
                self._record_path(run_dir, key).write_text(json.dumps(verdict))

            with (patch.object(check_release, "run_driver", omit_proof_key),
                  redirect_stdout(out),
                  self.assertRaisesRegex(ValueError, "proof")):
                check_release.check_published(Path("/sysroot"), run)
            self.assertFalse((run / "published.json").exists())
            self.assertEqual(seen, [first_key])
            self.assertNotIn(f"Checked {first_key}", out.getvalue().splitlines())

        with self.subTest("wrong record path"), tempfile.TemporaryDirectory() as work:
            run = Path(work)
            seen = []
            out = StringIO()

            def write_to_first_path_only(_sysroot: Path, run_dir: Path, _driver: Path) -> None:
                key = json.loads((run_dir / "published.json").read_text())["key"]
                seen.append(key)
                self._record_path(run_dir, first_key).write_text(self._complete_verdict(key))

            with (patch.object(check_release, "run_driver", write_to_first_path_only),
                  redirect_stdout(out),
                  self.assertRaises(FileNotFoundError)):
                check_release.check_published(Path("/sysroot"), run)
            self.assertFalse((run / "published.json").exists())
            self.assertEqual(seen, [first_key, second_key])
            self.assertNotIn(f"Checked {second_key}", out.getvalue().splitlines())

        with self.subTest("manuscript refuses mismatched proof verdict"), tempfile.TemporaryDirectory() as work:
            root = Path(work)
            entry = select_theorem(second_key, ReleaseTheoremIndex.index, ReleaseTheoremIndex.modules)
            proof = root / "Proof.arta"
            proof.write_bytes((ROOT / "manuscripts" / second_key / "proof.arta.lean").read_bytes())

            def wrong_manuscript_verdict(_sysroot: Path, run_dir: Path, _driver: Path) -> None:
                self._record_path(run_dir, second_key).write_text(self._complete_verdict(first_key))

            with (patch.object(check_release, "ROOT", root),
                  patch.object(check_release, "run_driver", wrong_manuscript_verdict),
                  self.assertRaisesRegex(ValueError, "proof")):
                check_release.check_manuscript(root, proof, entry)

    def test_run_driver_reaps_busy_descendant_on_timeout_and_cancellation(self) -> None:
        orig_wait = subprocess.Popen.wait

        def started(pid_file: Path) -> None:
            """Wait for the reader, which takes longer to start on a busy machine."""
            deadline = time.monotonic() + 60.0
            while not pid_file.is_file() and time.monotonic() < deadline:
                time.sleep(0.01)

        cases: tuple[tuple[str, str], ...] = (
            ("timeout", "busy"),
            ("timeout", "ignore-term"),
            ("cancel", "ignore-term"),
        )
        for trigger, mode in cases:
            with self.subTest(trigger=trigger, mode=mode), tempfile.TemporaryDirectory() as work:
                tmp = Path(work)
                run = tmp / "run"
                run.mkdir()
                sysroot = tmp / "sysroot"
                pid_file = run / "reader.pid"
                reader_script = tmp / "busy_reader.py"
                reader_script.write_text(
                    "import os, pathlib, signal, sys, time\n"
                    "if sys.argv[1] == 'ignore-term':\n"
                    "    signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
                    "pid_file = pathlib.Path(sys.argv[2])\n"
                    "tmp = pid_file.with_suffix('.tmp')\n"
                    "tmp.write_text(str(os.getpid()))\n"
                    "tmp.replace(pid_file)\n"
                    "deadline = time.monotonic() + 30.0\n"
                    "while time.monotonic() < deadline:\n"
                    "    time.sleep(0.05)\n"
                )
                driver_script = tmp / "fake_driver.py"
                driver_script.write_text(
                    "import pathlib, subprocess, sys, time\n"
                    "reader = subprocess.Popen(\n"
                    "    [sys.executable, sys.argv[1], sys.argv[2], sys.argv[3]],\n"
                    "    stdin=subprocess.PIPE, stdout=subprocess.PIPE,\n"
                    ")\n"
                    "pid_file = pathlib.Path(sys.argv[3])\n"
                    "while not pid_file.is_file():\n"
                    "    time.sleep(0.01)\n"
                    "time.sleep(30.0)\n"
                    "reader.wait()\n"
                )
                fake_lean = sysroot / "bin/lean"
                fake_lean.parent.mkdir(parents=True)
                fake_lean.write_text(
                    f"#!/bin/sh\nexec {shlex.quote(sys.executable)} {shlex.quote(str(driver_script))} "
                    f"{shlex.quote(str(reader_script))} {shlex.quote(mode)} {shlex.quote(str(pid_file))}\n"
                )
                fake_lean.chmod(0o755)
                driver_arg = run / "Published.lean"
                driver_arg.write_text("")

                def short_driver_wait(proc: subprocess.Popen[Any], timeout: float | None = None) -> int:
                    if timeout is not None and timeout >= 60:
                        started(pid_file)
                        timeout = 0.5
                    return orig_wait(proc, timeout=timeout)

                try:
                    if trigger == "timeout":
                        with (patch.object(subprocess.Popen, "wait", short_driver_wait),
                              self.assertRaises(subprocess.TimeoutExpired)):
                            check_release.run_driver(sysroot, run, driver_arg)
                    else:
                        def cancel(_sig: int, _frame: FrameType | None) -> None:
                            raise TimeoutError("cancelled")

                        def cancel_when_started() -> None:
                            started(pid_file)
                            os.kill(os.getpid(), signal.SIGALRM)

                        old_handler = signal.getsignal(signal.SIGALRM)
                        signal.signal(signal.SIGALRM, cancel)
                        canceler = threading.Thread(target=cancel_when_started)
                        canceler.start()
                        try:
                            with self.assertRaises(TimeoutError):
                                check_release.run_driver(sysroot, run, driver_arg)
                        finally:
                            canceler.join()
                            signal.signal(signal.SIGALRM, old_handler)
                    self.assertTrue(pid_file.is_file(), "busy reader did not start before driver shutdown")
                    elapsed = time.time() - pid_file.stat().st_mtime
                    reader_pid = int(pid_file.read_text().strip())
                    self.assertLess(elapsed, 15.0, "driver cleanup was not bounded")
                    with self.assertRaises(ProcessLookupError,
                                           msg=f"busy reader {reader_pid} survived driver {trigger}"):
                        os.kill(reader_pid, 0)
                finally:
                    if pid_file.is_file():
                        try:
                            os.kill(int(pid_file.read_text().strip()), signal.SIGKILL)
                        except ProcessLookupError:
                            pass

    @staticmethod
    def _pid_alive(pid: int) -> bool:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return False
        except PermissionError:
            return True
        return True

    @staticmethod
    def _pgid_alive(pgid: int) -> bool:
        try:
            os.killpg(pgid, 0)
        except ProcessLookupError:
            return False
        except PermissionError:
            return True
        return True

    @staticmethod
    def _prepare_fake_replay_tree(tmp: Path, *, driver_mode: str,
                                  driver_pid_file: Path, reader_pid_file: Path) -> tuple[Path, Path]:
        tree = tmp / "tree"
        for rel in OPERATION_FILES:
            dst = tree / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, dst)
        (tree / "manuscripts").symlink_to(ROOT / "manuscripts")
        sysroot = tmp / "sysroot"
        (tree / "ArtaCore/Input").mkdir(parents=True, exist_ok=True)
        (tree / "ArtaCore/Input/check_corpus.py").write_text(stand_in_corpus(sysroot))
        reader_script = tmp / "busy_reader.py"
        reader_script.write_text(
            "import os, pathlib, signal, sys, time\n"
            "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
            "pid_file = pathlib.Path(sys.argv[1])\n"
            "tmp = pid_file.with_suffix('.tmp')\n"
            "tmp.write_text(str(os.getpid()))\n"
            "tmp.replace(pid_file)\n"
            "deadline = time.monotonic() + 45.0\n"
            "while time.monotonic() < deadline:\n"
            "    time.sleep(0.05)\n"
        )
        driver_script = tmp / "fake_driver.py"
        driver_script.write_text(
            "import json, os, pathlib, subprocess, sys, time\n"
            "mode = sys.argv[1]\n"
            "reader_script = sys.argv[2]\n"
            "driver_pid_file = pathlib.Path(sys.argv[3])\n"
            "reader_pid_file = pathlib.Path(sys.argv[4])\n"
            "run_dir = pathlib.Path.cwd()\n"
            "selection = run_dir / 'published.json'\n"
            "if not selection.is_file():  # the driver that reads the documents back\n"
            "    raise SystemExit(0)\n"
            "key = json.loads(selection.read_text())['key']\n"
            "parser_keys = {'zero_smul', 'scalar_neg_smul', 'linear_map_zero',\n"
            "               'ordered_degrees_independent', 'pythagoras', 'bessel_6_26'}\n"
            "def write_verdict() -> None:\n"
            "    proto = run_dir / '.cache/prototype'\n"
            "    rec = (proto / 'parser' / f'{key}.json') if key in parser_keys else (proto / '6ab' / key / 'checker-record.json')\n"
            "    rec.write_text(json.dumps({\n"
            "        'proof': key, 'stage': 'complete', 'parsed': True,\n"
            "        'headingChecked': True, 'kernelChecked': True, 'coreChecked': True,\n"
            "        'surfaceChecked': True, 'headingMutationRejected': True, 'mutationRejected': True,\n"
            "    }))\n"
            "if not driver_pid_file.exists():\n"
            "    tmp_d = driver_pid_file.with_suffix('.tmp')\n"
            "    tmp_d.write_text(str(os.getpid()))\n"
            "    tmp_d.replace(driver_pid_file)\n"
            "    subprocess.Popen([sys.executable, reader_script, str(reader_pid_file)],\n"
            "                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)\n"
            "    while not reader_pid_file.is_file():\n"
            "        time.sleep(0.01)\n"
            "    if mode == 'normal':\n"
            "        write_verdict()\n"
            "        raise SystemExit(0)\n"
            "    if mode == 'error':\n"
            "        raise SystemExit(1)\n"
            "    time.sleep(45.0)\n"
            "    raise SystemExit(0)\n"
            "write_verdict()\n"
        )
        fake_lean = sysroot / "bin/lean"
        fake_lean.parent.mkdir(parents=True)
        fake_lean.write_text(
            f"#!/bin/sh\nexec {shlex.quote(sys.executable)} {shlex.quote(str(driver_script))} "
            f"{shlex.quote(driver_mode)} {shlex.quote(str(reader_script))} "
            f"{shlex.quote(str(driver_pid_file))} {shlex.quote(str(reader_pid_file))}\n"
        )
        fake_lean.chmod(0o755)
        return tree, sysroot

    def test_replay_all_exits_leave_zero_surviving_processes(self) -> None:
        heed_signals(self)
        cases = ("normal", "error", "timeout-alrm", "timeout-driver", "sigterm", "sigint", "sighup")
        for case in cases:
            with self.subTest(exit_mode=case), tempfile.TemporaryDirectory() as work:
                tmp = Path(work).resolve()
                driver_pid_file = tmp / "driver.pid"
                reader_pid_file = tmp / "reader.pid"
                driver_mode = case if case in ("normal", "error") else "block"
                tree, _ = self._prepare_fake_replay_tree(
                    tmp, driver_mode=driver_mode,
                    driver_pid_file=driver_pid_file, reader_pid_file=reader_pid_file,
                )
                if case == "timeout-driver":
                    cmd = [
                        sys.executable, "-I", "-c",
                        "import runpy, sys\n"
                        f"sys.path.insert(0, {str(tree)!r})\n"
                        "from ArtaCore.Examples import check_release\n"
                        "check_release.DRIVER_TIMEOUT = 0.5\n"
                        f"sys.argv = [{str(tree / 'scripts/installed.py')!r}, 'replay']\n"
                        f"runpy.run_path({str(tree / 'scripts/installed.py')!r}, run_name='__main__')\n",
                    ]
                else:
                    cmd = [sys.executable, "-I", str(tree / "scripts/installed.py"), "replay"]

                stdout_path = tmp / "launcher.out"
                stderr_path = tmp / "launcher.err"
                driver_pid: int | None = None
                reader_pid: int | None = None
                with stdout_path.open("wb") as out_f, stderr_path.open("wb") as err_f:
                    launcher = subprocess.Popen(
                        cmd, cwd=tree, stdout=out_f, stderr=err_f,
                        start_new_session=True,
                    )
                try:
                    if case in ("timeout-alrm", "sigterm", "sigint", "sighup"):
                        wait_until = time.monotonic() + 10.0
                        while (not driver_pid_file.is_file() or not reader_pid_file.is_file()) and time.monotonic() < wait_until:
                            self.assertIsNone(launcher.poll(), "launcher exited before driver and reader started")
                            time.sleep(0.02)
                        self.assertTrue(driver_pid_file.is_file(), "driver did not start")
                        self.assertTrue(reader_pid_file.is_file(), "reader did not start")
                        driver_pid = int(driver_pid_file.read_text().strip())
                        reader_pid = int(reader_pid_file.read_text().strip())
                        if case == "timeout-alrm":
                            os.kill(launcher.pid, signal.SIGALRM)
                        elif case == "sigterm":
                            os.killpg(launcher.pid, signal.SIGTERM)
                        elif case == "sighup":  # The terminal is closed.
                            os.killpg(launcher.pid, signal.SIGHUP)
                        else:
                            os.killpg(launcher.pid, signal.SIGINT)

                    launcher.wait(timeout=15)
                    stdout = stdout_path.read_text(errors="replace")
                    stderr = stderr_path.read_text(errors="replace")
                    self.assertTrue(driver_pid_file.is_file(), f"driver did not start ({stdout}{stderr})")
                    self.assertTrue(reader_pid_file.is_file(), f"reader did not start ({stdout}{stderr})")
                    driver_pid = int(driver_pid_file.read_text().strip())
                    reader_pid = int(reader_pid_file.read_text().strip())

                    if case == "normal":
                        self.assertEqual(launcher.returncode, 0, stdout + stderr)
                    elif case == "sigterm":
                        self.assertEqual(launcher.returncode, -signal.SIGTERM, stdout + stderr)
                    elif case == "sigint":
                        self.assertEqual(launcher.returncode, -signal.SIGINT, stdout + stderr)
                    elif case == "sighup":
                        self.assertEqual(launcher.returncode, -signal.SIGHUP, stdout + stderr)
                    else:
                        self.assertNotEqual(launcher.returncode, 0, stdout + stderr)

                    surviving_pids = [pid for pid in (launcher.pid, driver_pid, reader_pid) if self._pid_alive(pid)]
                    surviving_pgids = [pgid for pgid in (launcher.pid, driver_pid) if self._pgid_alive(pgid)]
                    self.assertEqual(len(surviving_pids), 0,
                                     f"{case}: surviving processes {surviving_pids} ({stderr})")
                    self.assertEqual(len(surviving_pgids), 0,
                                     f"{case}: surviving process groups {surviving_pgids} ({stderr})")
                finally:
                    if driver_pid is None and driver_pid_file.is_file():
                        driver_pid = int(driver_pid_file.read_text().strip())
                    if reader_pid is None and reader_pid_file.is_file():
                        reader_pid = int(reader_pid_file.read_text().strip())
                    for pgid in (launcher.pid, driver_pid):
                        if pgid is not None:
                            try:
                                os.killpg(pgid, signal.SIGKILL)
                            except (ProcessLookupError, PermissionError):
                                pass
                    for pid in (driver_pid, reader_pid):
                        if pid is not None:
                            try:
                                os.kill(pid, signal.SIGKILL)
                            except (ProcessLookupError, PermissionError):
                                pass
                    if launcher.poll() is None:
                        launcher.wait(timeout=5)

    def test_spawn_to_ownership_sigterm_reaps_driver_group(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            tmp = Path(work).resolve()
            driver_pid_file = tmp / "driver.pid"
            reader_pid_file = tmp / "reader.pid"
            tree, _ = self._prepare_fake_replay_tree(
                tmp, driver_mode="block",
                driver_pid_file=driver_pid_file, reader_pid_file=reader_pid_file,
            )
            harness = (
                "import os, pathlib, runpy, signal, subprocess, sys, time\n"
                f"sys.path.insert(0, {str(tree)!r})\n"
                f"reader_pid_file = pathlib.Path({str(reader_pid_file)!r})\n"
                "real_popen = subprocess.Popen\n"
                "def racy_popen(*args, **kwargs):\n"
                "    proc = real_popen(*args, **kwargs)\n"
                "    deadline = time.monotonic() + 10.0\n"
                "    while not reader_pid_file.is_file() and time.monotonic() < deadline:\n"
                "        time.sleep(0.01)\n"
                "    os.kill(os.getpid(), signal.SIGTERM)\n"
                "    return proc\n"
                "subprocess.Popen = racy_popen\n"
                f"sys.argv = [{str(tree / 'scripts/installed.py')!r}, 'replay']\n"
                f"runpy.run_path({str(tree / 'scripts/installed.py')!r}, run_name='__main__')\n"
            )
            stdout_path = tmp / "launcher.out"
            stderr_path = tmp / "launcher.err"
            driver_pid: int | None = None
            reader_pid: int | None = None
            with stdout_path.open("wb") as out_f, stderr_path.open("wb") as err_f:
                launcher = subprocess.Popen(
                    [sys.executable, "-I", "-c", harness], cwd=tree,
                    stdout=out_f, stderr=err_f, start_new_session=True,
                )
            try:
                launcher.wait(timeout=15)
                stdout = stdout_path.read_text(errors="replace")
                stderr = stderr_path.read_text(errors="replace")
                self.assertTrue(driver_pid_file.is_file(), stdout + stderr)
                self.assertTrue(reader_pid_file.is_file(), stdout + stderr)
                driver_pid = int(driver_pid_file.read_text().strip())
                reader_pid = int(reader_pid_file.read_text().strip())
                self.assertEqual(launcher.returncode, -signal.SIGTERM, stdout + stderr)
                surviving_pids = [pid for pid in (launcher.pid, driver_pid, reader_pid) if self._pid_alive(pid)]
                surviving_pgids = [pgid for pgid in (launcher.pid, driver_pid) if self._pgid_alive(pgid)]
                self.assertEqual(len(surviving_pids), 0, f"spawn-window SIGTERM left {surviving_pids}")
                self.assertEqual(len(surviving_pgids), 0, f"spawn-window SIGTERM left groups {surviving_pgids}")
            finally:
                if driver_pid is None and driver_pid_file.is_file():
                    driver_pid = int(driver_pid_file.read_text().strip())
                if reader_pid is None and reader_pid_file.is_file():
                    reader_pid = int(reader_pid_file.read_text().strip())
                for pgid in (launcher.pid, driver_pid):
                    if pgid is not None:
                        try:
                            os.killpg(pgid, signal.SIGKILL)
                        except (ProcessLookupError, PermissionError):
                            pass
                for pid in (driver_pid, reader_pid):
                    if pid is not None:
                        try:
                            os.kill(pid, signal.SIGKILL)
                        except (ProcessLookupError, PermissionError):
                            pass
                if launcher.poll() is None:
                    launcher.wait(timeout=5)

    def test_cleanup_budget_and_surviving_group_failure(self) -> None:
        class SimulatedClock:
            def __init__(self) -> None:
                self.now = 0.0

            def monotonic(self) -> float:
                return self.now

            def sleep(self, seconds: float) -> None:
                self.now += max(0.0, seconds)

        class StubbornProc:
            stdin = stdout = stderr = None

            def __init__(self, pid: int, clock: SimulatedClock, *, initial_rc: int | None,
                         reap_after_kill: float | None = None) -> None:
                self.pid = pid
                self._clock = clock
                self._initial_rc = initial_rc
                self._reap_after_kill = reap_after_kill
                self._first_wait = True
                self._rc: int | None = None
                self.killed_at: float | None = None

            def poll(self) -> int | None:
                if self._rc is None and self.killed_at is not None and self._reap_after_kill is not None:
                    if self._clock.now >= self.killed_at + self._reap_after_kill:
                        self._rc = -signal.SIGKILL
                return self._rc

            def wait(self, timeout: float | None = None) -> int:
                if self._first_wait:
                    self._first_wait = False
                    if self._initial_rc is not None:
                        self._rc = self._initial_rc
                        return self._initial_rc
                    raise subprocess.TimeoutExpired(["lean"], timeout or 0.0)
                if self.poll() is not None:
                    assert self._rc is not None
                    return self._rc
                wait_for = 0.0 if timeout is None else max(0.0, timeout)
                if self.killed_at is not None and self._reap_after_kill is not None:
                    until_reap = max(0.0, self.killed_at + self._reap_after_kill - self._clock.now)
                    if until_reap <= wait_for:
                        self._clock.now += until_reap
                        self._rc = -signal.SIGKILL
                        return self._rc
                self._clock.now += wait_for
                raise subprocess.TimeoutExpired(["lean"], wait_for)

            @property
            def returncode(self) -> int | None:
                return self._rc

            def communicate(self, _input: None, timeout: float) -> tuple[None, None]:
                self.wait(timeout)
                return None, None

        with self.subTest("timeout with unreaped driver and persistent group uses one 7s budget and names group"):
            clock = SimulatedClock()
            proc = StubbornProc(42424, clock, initial_rc=None)
            signals: list[tuple[int, int]] = []

            def fake_killpg(pgid: int, sig: int) -> None:
                signals.append((pgid, sig))
                if sig == signal.SIGKILL and proc.killed_at is None:
                    proc.killed_at = clock.now

            with (patch.object(check_release, "release_environment", return_value={}),
                  patch.object(subprocess, "Popen", return_value=proc),
                  patch.object(os, "killpg", side_effect=fake_killpg),
                  patch.object(time, "monotonic", side_effect=clock.monotonic),
                  patch.object(time, "sleep", side_effect=clock.sleep),
                  self.assertRaises(Exception) as raised):
                check_release.run_driver(Path("/sysroot"), Path("."), Path("Published.lean"))
            self.assertIn("42424", str(raised.exception))
            self.assertLessEqual(clock.now, 7.0 + 1e-6, f"cleanup consumed {clock.now:.2f}s")
            self.assertEqual([sig for _, sig in signals if sig == signal.SIGTERM], [signal.SIGTERM])
            self.assertIn((proc.pid, signal.SIGKILL), signals)

        with self.subTest("zero-exit driver with persistent group fails before next proof"):
            clock = SimulatedClock()
            proc = StubbornProc(42425, clock, initial_rc=0)
            signals = []
            spawn_count = 0
            out = StringIO()

            def fake_popen(*_args: Any, **_kwargs: Any) -> StubbornProc:
                nonlocal spawn_count
                spawn_count += 1
                return proc

            def fake_killpg(pgid: int, sig: int) -> None:
                signals.append((pgid, sig))
                if sig == signal.SIGKILL and proc.killed_at is None:
                    proc.killed_at = clock.now

            with tempfile.TemporaryDirectory() as work:
                run = Path(work)
                with (patch.object(check_release, "release_environment", return_value={}),
                      patch.object(subprocess, "Popen", side_effect=fake_popen),
                      patch.object(os, "killpg", side_effect=fake_killpg),
                      patch.object(time, "monotonic", side_effect=clock.monotonic),
                      patch.object(time, "sleep", side_effect=clock.sleep),
                      redirect_stdout(out),
                      self.assertRaises(Exception) as raised):
                    check_release.check_published(Path("/sysroot"), run)
                self.assertIn("42425", str(raised.exception))
                self.assertEqual(spawn_count, 1, "replay advanced to another proof despite surviving group")
                self.assertNotIn("Checked ", out.getvalue())
                self.assertLessEqual(clock.now, 7.0 + 1e-6, f"cleanup consumed {clock.now:.2f}s")
                self.assertEqual([sig for _, sig in signals if sig == signal.SIGTERM], [signal.SIGTERM])
                self.assertIn((proc.pid, signal.SIGKILL), signals)

        with self.subTest("reaping and group disappearance share one 5s escalation deadline"):
            clock = SimulatedClock()
            proc = StubbornProc(42426, clock, initial_rc=None, reap_after_kill=3.0)
            signals = []

            def fake_killpg(pgid: int, sig: int) -> None:
                signals.append((pgid, sig))
                if sig == signal.SIGKILL and proc.killed_at is None:
                    proc.killed_at = clock.now

            with (patch.object(check_release, "release_environment", return_value={}),
                  patch.object(subprocess, "Popen", return_value=proc),
                  patch.object(os, "killpg", side_effect=fake_killpg),
                  patch.object(time, "monotonic", side_effect=clock.monotonic),
                  patch.object(time, "sleep", side_effect=clock.sleep),
                  self.assertRaises(Exception) as raised):
                check_release.run_driver(Path("/sysroot"), Path("."), Path("Published.lean"))
            self.assertIn("42426", str(raised.exception))
            self.assertLessEqual(clock.now, 7.0 + 1e-6, f"escalation exceeded shared 5s deadline ({clock.now:.2f}s)")
            self.assertEqual([sig for _, sig in signals if sig == signal.SIGTERM], [signal.SIGTERM])
            self.assertIn((proc.pid, signal.SIGKILL), signals)

        with self.subTest("replay CLI exits nonzero and names surviving group on stderr"):
            with tempfile.TemporaryDirectory() as work:
                tmp = Path(work).resolve()
                tree, _ = self._prepare_fake_replay_tree(
                    tmp, driver_mode="normal",
                    driver_pid_file=tmp / "unused-d.pid", reader_pid_file=tmp / "unused-r.pid",
                )
                harness = (
                    "import json, os, pathlib, runpy, signal, subprocess, sys, time\n"
                    f"sys.path.insert(0, {str(tree)!r})\n"
                    "now = 0.0\n"
                    "def fake_monotonic():\n"
                    "    return now\n"
                    "def fake_sleep(dt):\n"
                    "    global now\n"
                    "    now += max(0.0, dt)\n"
                    "parser_keys = {'zero_smul', 'scalar_neg_smul', 'linear_map_zero',\n"
                    "               'ordered_degrees_independent', 'pythagoras', 'bessel_6_26'}\n"
                    "class PersistentProc:\n"
                    "    pid, returncode = 42427, 0\n"
                    "    stdin = stdout = stderr = None\n"
                    "    def __init__(self, cwd):\n"
                    "        run_dir = pathlib.Path(cwd)\n"
                    "        key = json.loads((run_dir / 'published.json').read_text())['key']\n"
                    "        proto = run_dir / '.cache/prototype'\n"
                    "        rec = (proto / 'parser' / f'{key}.json') if key in parser_keys else (proto / '6ab' / key / 'checker-record.json')\n"
                    "        rec.write_text(json.dumps({\n"
                    "            'proof': key, 'stage': 'complete', 'parsed': True,\n"
                    "            'headingChecked': True, 'kernelChecked': True, 'coreChecked': True,\n"
                    "            'surfaceChecked': True, 'headingMutationRejected': True, 'mutationRejected': True,\n"
                    "        }))\n"
                    "    def poll(self):\n"
                    "        return 0\n"
                    "    def wait(self, timeout=None):\n"
                    "        return 0\n"
                    "    def communicate(self, input, timeout):\n"
                    "        return None, None\n"
                    "subprocess.Popen = lambda *a, **kw: PersistentProc(kw['cwd'])\n"
                    "os.killpg = lambda pgid, sig: None\n"
                    "time.monotonic = fake_monotonic\n"
                    "time.sleep = fake_sleep\n"
                    f"sys.argv = [{str(tree / 'scripts/installed.py')!r}, 'replay']\n"
                    f"runpy.run_path({str(tree / 'scripts/installed.py')!r}, run_name='__main__')\n"
                )
                result = processes.run([sys.executable, "-I", "-c", harness], cwd=tree, capture_output=True,
                                       text=True, timeout=15)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("42427", result.stderr)


class CheckedProof(unittest.TestCase):
    """A bundle holds the bytes that were checked, whatever happens to the manuscript's file afterwards."""

    def test_manuscript_changed_after_its_check_is_not_packaged(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            shutil.copytree(ROOT / "manuscripts", root / "manuscripts")
            manuscripts = {example.name: root / "manuscripts" / example.name / "proof.arta.lean"
                           for example in EXAMPLES}
            checked = {name: manuscript.read_bytes() for name, manuscript in manuscripts.items()}
            prototype = root / ".cache/prototype"
            compared: list[Path] = []

            def check_then_edit(_sysroot: Path, run: Path, driver: Path, *operands: Path) -> None:
                """What Lean leaves behind for an accepted proof, and then an edit to its manuscript."""
                if driver.name == "DocumentControls.lean":
                    compared.extend(operands[::2])
                    return
                key = json.loads((run / "published.json").read_text())["key"]
                example = next(example for example in EXAMPLES if example.name == key)
                folder = render_document(prototype, example).parent
                folder.mkdir(parents=True, exist_ok=True)
                (folder / "checker-record.txt").write_text("SOURCE_NODE #[] LINE 1\n")
                (folder / "render-document.json").write_text("{}")
                record = (prototype / "parser" / f"{example.name}.json" if example.kind == "parser"
                          else prototype / "6ab" / example.name / "checker-record.json")
                record.write_text("{}")
                manuscripts[example.name].write_bytes(checked[example.name] + b"-- edited\n")

            with (patch.object(check_release, "ROOT", root), patch.object(check_release, "run_driver", check_then_edit),
                  patch.object(check_release, "require_verdict"), redirect_stdout(StringIO())):
                check_release.check_published(root, root)
            with self.subTest("the proofs that the documents are compared with"):
                self.assertEqual([path.read_bytes() for path in compared], list(checked.values()))
            with patch.object(replay_bundles, "ROOT", root), patch.object(processes, "run"):
                for example in EXAMPLES:
                    with self.subTest(example.name):
                        replay_bundles.prepare_bundle(prototype, example)
                        packaged = prototype / "examples" / example.name / "proof.arta.lean"
                        self.assertEqual(packaged.read_bytes(), checked[example.name])

    def test_listing_that_its_chapter_does_not_hold_stops_the_replay_before_the_proofs(self) -> None:
        index = tracked_text(ROOT, "ArtaCore/Examples/release-theorems.tsv")
        moved = index.replace("Ch6A\tpythagoras", "Ch1B\tpythagoras")
        self.assertNotEqual(moved, index)
        with (patch.object(replay_bundles, "tracked_text", return_value=moved),
              patch.object(replay_bundles, "check_published") as proofs,
              self.assertRaisesRegex(ValueError, "listing of pythagoras must occur once in its chapter")):
            replay_bundles.replay(ROOT, ROOT)
        proofs.assert_not_called()

    def test_record_answers_for_no_other_proof(self) -> None:
        for example in EXAMPLES:
            files = {name: (ROOT.parent / "examples" / example.name / name).read_text() for name in FILES}
            record = files["checker-record.json"]
            run = Run(original=files["original.lean"], proof=files["proof.arta.lean"],
                      record_text=files["checker-record.txt"], record_json=record.encode(), record=json.loads(record),
                      rendered=files["rendered.html"], closers=files["closers.txt"], source_map=files["source-map.tsv"])
            commit = str(run.record["recordCommit"])
            verify_run(example, run, commit)
            # As long as the checked proof, and different only in the last letter of its last justification.
            reason = justification_slots(run.proof)[-1].text
            edited = replace(run, proof=run.proof.replace(reason, re.sub("[a-z](?=[^a-z]*$)", "q", reason)))
            with self.subTest(example.name), self.assertRaisesRegex(ValueError, "checked source differs"):
                verify_run(example, edited, commit)


class PublishedDocument(unittest.TestCase):
    """The published run writes no render document for a manuscript it refuses. `check_published`
    reads back the documents it does write, one for each published manuscript."""

    # One manuscript of each kind. Each false step parses, so the refused run had a tree it could have written.
    false_steps = {"zero_smul": ("Hence 0 = 0 • v,", "Hence 0 = 1 • v,"),
                   "orthogonality_zero": ("v is orthogonal to v ↔ v = 0, as desired",
                                          "v is orthogonal to v ↔ v ≠ 0, as desired")}

    def test_a_refused_manuscript_has_no_document(self) -> None:
        after_corpus_check(ROOT, self.check_refusals)

    def check_refusals(self, sysroot: Path) -> None:
        examples = {example.name: example for example in EXAMPLES}
        (ROOT / ".cache").mkdir(exist_ok=True)
        for name, false_step in self.false_steps.items():
            published = (ROOT / "manuscripts" / name / "proof.arta.lean").read_text(encoding="utf-8")
            self.assertEqual(published.count(false_step[0]), 1)
            with (self.subTest(name=name),
                  tempfile.TemporaryDirectory(dir=ROOT / ".cache", prefix="arta-document-") as work):
                run = Path(work)
                prototype = run / ".cache/prototype"
                (prototype / "parser").mkdir(parents=True)
                record = prepare_proof(prototype, examples[name], published.replace(*false_step).encode())
                (run / "published.json").write_text(json.dumps({"key": name}))
                with self.assertRaises(subprocess.CalledProcessError):
                    run_driver(sysroot, run, Path(check_release.__file__).with_name("Published.lean"))
                result = json.loads(record.read_bytes())
                self.assertTrue(result["parsed"])
                self.assertIn("Show states a different goal", json.dumps(result))
                self.assertFalse(render_document(prototype, examples[name]).exists())
