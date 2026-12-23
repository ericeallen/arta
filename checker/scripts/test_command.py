"""Public command controls. Run from checker/ with the installed readers."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import shlex
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from ArtaCore.Examples import check_release
from ArtaCore.Examples.check_release import indexed_theorems, release_index
from ArtaCore.Examples.release_bundles import ROOT
from scripts.tracks import instance_of, usage_forms
from scripts.test_modes import (DRAFT, FIRST, FORMS, HEADING, PROOF, TARGET, replace_heading_line,
                                require_fresh_build, self_use)

TOOL = ROOT / "arta-lean"
BOOK = {"frontend": "passed", "validation": "passed", "scope": "passed"}
FRONTEND_FAILURE = {"frontend": "failed", "validation": "unreached", "scope": "unreached"}
INDEXED = {"selection": "passed", "parse": "passed", "heading": "passed", "produce": "passed",
           "kernel": "passed", "independent core check": "passed", "surface check": "passed"}
PARSE_FAILURE = {"selection": "passed", "parse": "failed", "heading": "unreached",
                 "produce": "unreached", "kernel": "unreached", "independent core check": "unreached",
                 "surface check": "unreached"}


class Command(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        require_fresh_build()

    def invoke(self, expected: int, *args: Path | str, cwd: Path = ROOT,
               tool: Path = TOOL) -> subprocess.CompletedProcess[str]:
        print(tool.name, *args, flush=True)
        result = subprocess.run([tool, *args], cwd=cwd, text=True, capture_output=True, timeout=900)
        self.assertEqual(result.returncode, expected, result.stderr + result.stdout)
        return result

    def test_help_and_arguments(self) -> None:
        for command in ("check", "new"):
            help_text = self.invoke(0, command, "--help").stdout
            for phrase in ("arta-lean", "cooperative", "Git", "--theorem", "Arta engine"):
                self.assertIn(phrase, help_text)
            self.assertNotIn("prototype", help_text.lower())
        self.assertIn("dev certify", self.invoke(0, "dev", "--help").stdout)
        self.assertIn("unknown arta-lean dev command tokensx", self.invoke(2, "dev", "tokensx").stderr)
        self.assertIn("not an option of arta-lean dev citations", self.invoke(2, "dev", "citations", "--json").stderr)
        self.assertIn("wrong number of operands for arta-lean dev citations", self.invoke(2, "dev", "citations").stderr)
        # The two-track check reads the usage lines as the commands' grammar, so no line may admit
        # what the parser refuses.
        forms = usage_forms(self.invoke(0, "--help").stdout)
        for flags in (("--theorem",), ("--json", "--json"), ("--engine-text",),
                      ("--theorem", TARGET, "--not-a-book"), ("--theorem", TARGET, "--junk=report"),
                      ("--theorem", TARGET, "--prose-strict"), ("--theorem", TARGET, "--theorem", TARGET)):
            self.invoke(2, "check", FIRST, *flags)
            shown = ["arta-lean", "check", "FILE", *("T" if flag == TARGET else flag for flag in flags)]
            self.assertFalse(any(instance_of(shown, form) for form in forms), shown)
        self.invoke(2, "check")
        self.invoke(2, "new", "--not-a-book", FIRST)
        self.invoke(2, "tokens", FIRST)
        self.invoke(2, "replay", "--json")
        self.invoke(2, "replay", "zero_smul")

    def test_modes_and_tools(self) -> None:
        result = self.invoke(2, "check", "absent", "--theorem", "Unknown", "--json")
        data = json.loads(result.stdout)
        self.assertEqual(data["status"], "unsupported")
        self.assertEqual(data["scope"], "no target selected")
        self.assertEqual(data["stages"], dict(PARSE_FAILURE, selection="failed", parse="unreached"))
        self.assertIn("checker/README.md", self.invoke(0, "explain", FIRST).stdout)
        self.assertIn("Indexed manuscripts", self.invoke(0, "vocabulary").stdout)
        self.assertIn("Theorem reflexive", self.invoke(0, "dev", "erase", FIRST).stdout)
        self.assertIn("ready for every indexed theorem", self.invoke(0, "doctor").stdout)

    def test_citations_command_names_itself(self) -> None:
        result = self.invoke(0, "dev", "citations", "Corpus.Axler.Counterparts")
        lines = result.stdout.splitlines() + result.stderr.splitlines()
        self.assertTrue(any(line.startswith("arta-lean dev citations: Corpus.Axler.Counterparts,") for line in lines))
        self.assertTrue(any(line.startswith("arta-lean dev citations: passes:") for line in lines))
        self.assertFalse(any(line.startswith("arta citations:") for line in lines))

    def test_incomplete_scope_and_empty_validation(self) -> None:
        book = FIRST.read_text()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Partial.lean"
            for source, scope, code in (
                (book.replace(":= rfl", ":= sorry"), "unreached", "admission"),
                (book.replace("Theorem reflexive", "example : True := True.intro\n\nTheorem reflexive"),
                 "unreached", "validation"),
                ("", "failed", "empty"),
            ):
                with self.subTest(code=code):
                    path.write_text(source)
                    data = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertEqual(data["status"], "defective")
                    self.assertEqual(data["stages"], {**BOOK, "validation": "failed", "scope": scope})
                    self.assertIn(code, [reason["code"] for reason in data["reasons"]])

    def test_exhausted_resources(self) -> None:
        proof = FIRST.read_text()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Budget.lean"
            path.write_text(proof)
            self.assertEqual(json.loads(self.invoke(0, "check", path, "--json").stdout)["stages"], BOOK)
            for setting, code in (("maxHeartbeats 1", "heartbeat-limit"), ("maxRecDepth 8", "recursion-depth-limit")):
                with self.subTest(setting=setting):
                    path.write_text(proof.replace("Theorem reflexive", f"set_option {setting} in\nTheorem reflexive"))
                    data = json.loads(self.invoke(3, "check", path, "--json").stdout)
                    self.assertEqual(data["status"], "inconclusive")
                    self.assertEqual(data["scope"], "no verdict")
                    self.assertEqual(data["stages"], {**FRONTEND_FAILURE, code: "failed"})
                    self.assertEqual(data["reasons"][0]["code"], code)

    def test_junk_walk_exhaustion(self) -> None:
        proof = FIRST.read_text().replace("n = n", "(n + 1) - 1 = n + 1 - 1")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Budget.lean"
            path.write_text(proof)
            self.assertEqual(json.loads(self.invoke(0, "check", path, "--json").stdout)["stages"], BOOK)
            path.write_text(proof.replace("Theorem reflexive",
                                         "set_option arta.junkValueWalkHeartbeats 1\n\nTheorem reflexive"))
            for flags in ([], ["--junk=report"]):
                with self.subTest(flags=flags):
                    data = json.loads(self.invoke(3, "check", path, "--json", *flags).stdout)
                    self.assertEqual(data["status"], "inconclusive")
                    self.assertEqual(data["scope"], "no verdict")
                    self.assertEqual(data["stages"], {**BOOK, "validation": "failed",
                                                     "scope": "unreached", "heartbeat-limit": "failed"})
                    self.assertEqual(data["reasons"][0]["code"], "heartbeat-limit")
                    self.assertIn("junk-value check", data["reasons"][0]["message"])

            # This theorem uses no application-domain operation that could supply a second error.
            with self.subTest(check="junk_checked"):
                path.write_text(proof.replace("Theorem reflexive",
                                             "set_option arta.junkValueWalkHeartbeats 1 in\n"
                                             "junk_checked Theorem reflexive"))
                data = json.loads(self.invoke(3, "check", path, "--json").stdout)
                self.assertEqual(data["status"], "inconclusive")
                self.assertEqual(data["scope"], "no verdict")
                self.assertEqual(data["stages"], {**FRONTEND_FAILURE, "heartbeat-limit": "failed"})
                self.assertEqual(data["reasons"][0]["code"], "heartbeat-limit")
                self.assertIn("junk-value check", data["reasons"][0]["message"])

    def test_application_domain_walk_exhaustion_in_frontend(self) -> None:
        proof = replace_heading_line(FIRST.read_text().replace("arta_book", """private def PositiveArgument (n : Nat) : Prop := 0 < n

@[application_domain PositiveArgument [0]]
private def restricted (n : Nat) : Nat := n

arta_book"""), "  Then n = n\n", "  Suppose 0 < n\n  Then restricted n = restricted n\n")
        proof = proof.replace("Then n = n,", "Then restricted n = restricted n,")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "DomainBudget.lean"
            path.write_text(proof)
            self.assertEqual(json.loads(self.invoke(0, "check", path, "--json").stdout)["stages"], BOOK)
            for command in ("Theorem reflexive", "junk_checked Theorem reflexive"):
                with self.subTest(command=command):
                    path.write_text(proof.replace("Theorem reflexive",
                                                  f"set_option arta.junkValueWalkHeartbeats 1 in\n{command}"))
                    data = json.loads(self.invoke(3, "check", path, "--json").stdout)
                    self.assertEqual(data["status"], "inconclusive")
                    self.assertEqual(data["scope"], "no verdict")
                    self.assertEqual(data["stages"], {**FRONTEND_FAILURE, "heartbeat-limit": "failed"})
                    self.assertEqual(data["reasons"][0]["code"], "heartbeat-limit")
                    self.assertIn("junk-value check", data["reasons"][0]["message"])

    def test_starters(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cwd = Path(tmp)
            name = "My proof α.lean"
            path = cwd / name
            self.invoke(1, "new", name, "--theorem", "Unknown", cwd=cwd)
            self.assertFalse(path.exists())
            self.invoke(0, "new", name, cwd=cwd)
            self.assertEqual(path.read_bytes(), FIRST.read_bytes())
            self.invoke(1, "new", name, "--theorem", TARGET, cwd=cwd)
            self.assertEqual(path.read_bytes(), FIRST.read_bytes())
            self.assertIn("accepted", self.invoke(0, "check", name, cwd=cwd).stdout)
            targets = self.invoke(0, "theorems", "Axler").stdout
            for entry in indexed_theorems(*release_index()):
                self.assertIn(entry.target, targets)
                output = cwd / entry.example.name
                self.invoke(0, "new", "--theorem", entry.target, output.name, cwd=cwd)
                proof = ROOT / "manuscripts" / output.name / "proof.arta.lean"
                self.assertTrue(proof.read_bytes().startswith(output.read_bytes()))
                self.assertTrue(output.read_text().splitlines()[-1].startswith("Proof"))
            self.assertEqual((cwd / "zero_smul").read_bytes(), HEADING.read_bytes())

    def test_verdicts(self) -> None:
        for status, code, mode, path, flags, phrase, scope, stages in (
            ("accepted", 0, "F", FIRST, [], "1 sentence justified", "book", BOOK),
            ("accepted", 0, "F", FORMS, [], "Cited.Basics.theorem_1", "book", BOOK),
            ("defective", 1, "F", DRAFT, [], "arta_book", "scope unchecked", dict(BOOK, scope="failed")),
            ("accepted", 0, "F", DRAFT, ["--not-a-book"], "scope unchecked", "scope unchecked",
             dict(BOOK, scope="unchecked")),
            ("accepted", 0, "M", PROOF, ["--theorem", TARGET], "independent artifact",
             "selected theorem only", INDEXED),
            ("defective", 1, "M", ROOT / "fixtures/ChangedHeading.arta",
             ["--theorem", TARGET], "parsed heading differs", "selected theorem only", PARSE_FAILURE),
        ):
            with self.subTest(path=path, flags=flags):
                result = self.invoke(code, "check", path, "--json", *flags)
                self.assertIn("cooperative", result.stderr)
                self.assertEqual(len(result.stdout.splitlines()), 1)
                data = json.loads(result.stdout)
                self.assertEqual((data["track"], data["trust"], data["schemaVersion"]),
                                 ("arta-lean", "cooperative", 1))
                self.assertEqual((data["mode"], data["status"]), (mode, status))
                self.assertEqual(data["target"], TARGET if mode == "M" else str(path))
                self.assertEqual(data["scope"], scope)
                self.assertEqual(data["stages"], stages)
                self.assertIn(phrase, result.stdout)
                if code:
                    self.assertGreater(data["reasons"][0]["span"]["line"], 0)
                else:
                    self.assertEqual(data["reasons"], [])
                text = self.invoke(code, "check", path, *flags).stdout
                for value in (data["summary"], data["scope"], status, phrase):
                    self.assertIn(value, text)

    def test_frontend_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Changed.lean"
            for source, scope, flags, line in (
                ("import\n", "scope unchecked", ["--not-a-book"], 2),
                (FIRST.read_text().replace(":= rfl", ":= True.intro"), "book", [], 12),
            ):
                with self.subTest(scope=scope):
                    path.write_text(source)
                    data = json.loads(self.invoke(1, "check", path, "--json", *flags).stdout)
                    self.assertEqual(data["status"], "defective")
                    self.assertEqual(data["scope"], scope)
                    self.assertEqual(data["reasons"][0]["code"], "frontend")
                    self.assertEqual(data["reasons"][0]["span"]["line"], line)
                    self.assertEqual(data["stages"], FRONTEND_FAILURE)

    def test_refusals(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Changed.lean"
            for code, source, line, stages in (
                ("spelling", replace_heading_line(FORMS.read_text(), "  Then a = a ∧ b = b\n",
                                                  "  Then a = a /\\ b = b\n"),
                 33, FRONTEND_FAILURE),
                ("setup", FIRST.read_text().replace("arta_book", "arta_book\n#eval 1"), 6, FRONTEND_FAILURE),
                ("setup", FIRST.read_text().replace("arta_book", "#eval 1\narta_book"),
                 5, dict(BOOK, validation="failed")),
            ):
                with self.subTest(code=code):
                    path.write_text(source)
                    data = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertEqual(data["status"], "defective")
                    self.assertEqual([r["code"] for r in data["reasons"]], [code])
                    self.assertEqual(data["scope"], "book")
                    self.assertEqual(data["stages"], stages)
                    reason = data["reasons"][0]
                    self.assertEqual(reason["span"], {"line": line, "endLine": line})
                    self.assertEqual(data["summary"], "1 error")
                    text = self.invoke(1, "check", path).stdout
                    self.assertIn("defective — 1 error", text)
                    self.assertEqual(text.count(reason["message"]), 1)

    def test_indexed_failures(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Changed.arta"
            for source, exit_code, status, code, phrase, stages in (
                (PROOF.read_text().replace("(0 + 0) • v", "(0 + 0) • v, since 0 = 0"), 2, "unsupported",
                 "indexed-grammar", "a claim link with a since clause", PARSE_FAILURE),
                (self_use(), 1, "defective", "manuscript-independent-core-check",
                 "identifier outside current signature: zero_smul",
                 {**INDEXED, "independent core check": "failed", "surface check": "unreached"}),
            ):
                with self.subTest(code=code):
                    path.write_text(source)
                    data = json.loads(self.invoke(exit_code, "check", path, "--theorem", TARGET, "--json").stdout)
                    self.assertEqual((data["mode"], data["status"], data["target"]), ("M", status, TARGET))
                    self.assertEqual(data["scope"], "selected theorem only")
                    self.assertEqual(data["stages"], stages)
                    self.assertEqual(data["reasons"][0]["code"], code)
                    self.assertIn(phrase, data["reasons"][0]["message"])

    def test_run_driver_records_parse_failure(self) -> None:
        proof = ROOT / "manuscripts/orthonormal_length_dim/proof.arta.lean"
        conclusion = "  Then IsOrthonormalBasis V e\n"
        source = proof.read_text()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Changed.arta"
            path.write_text(replace_heading_line(source, conclusion, "  Then ¬ IsOrthonormalBasis V e\n"))
            result = self.invoke(1, "check", path, "--theorem", "orthonormal_length_dim", "--json")
        data = json.loads(result.stdout)
        self.assertEqual(data["stages"], PARSE_FAILURE)
        self.assertIn("parsed heading differs", data["reasons"][0]["message"])

    def test_indexed_driver_records_elaborator_limits(self) -> None:
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True,
                                              timeout=30).strip())
        run_driver = check_release.run_driver
        command = "run_cmd Lean.Elab.Command.liftTermElabM ArtaCore.Examples.checkManuscriptFile"
        for name, limit, stage, context, action in (
            ("zero_smul", "recursionDepth", "parse", "maxRecDepth := 32", ""),
            ("parallelogram", "heartbeats", "startup", "maxHeartbeats := 1000", "Lean.withCurrHeartbeats "),
        ):
            with self.subTest(name=name, limit=limit):
                entry = check_release.theorem_entry(name)
                proof = ROOT / "manuscripts" / entry.example.name / "proof.arta.lean"

                def limited_driver(host: Path, run: Path, driver: Path) -> None:
                    source = driver.read_text()
                    self.assertEqual(source.count(command), 1)
                    # Constrain the real check without constraining elaboration of its run command.
                    modified = run / "Limited.lean"
                    modified.write_text(source.replace(command,
                        "run_cmd Lean.Elab.Command.liftTermElabM do\n"
                        "  Lean.tryCatchRuntimeEx (\n"
                        f"    withTheReader Lean.Core.Context ({{ · with {context} }}) <|\n"
                        f"      {action}ArtaCore.Examples.checkManuscriptFile) fun error => do\n"
                        f"    if Arta.ResourceLimit.ofException? error == some .{limit} then\n"
                        '      IO.FS.writeFile "typed-limit-observed" ""\n'
                        "    throw error"))
                    with self.assertRaises(subprocess.CalledProcessError) as failure:
                        run_driver(host, run, modified)
                    self.assertTrue((run / "typed-limit-observed").is_file(),
                                    f"the {name} driver did not rethrow its {limit} limit")
                    raise failure.exception

                with patch.object(check_release, "run_driver", limited_driver):
                    record = check_release.check_manuscript(sysroot, proof, entry)
                self.assertEqual(record["stage"], stage)
                self.assertEqual(record["resourceLimit"], limit)
                self.assertFalse(record["unsupported"])

    def test_published_driver_checks_one_proof_and_refuses_unregistered_keys(self) -> None:
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True,
                                               timeout=30).strip())
        driver = Path(check_release.__file__).with_name("Published.lean")
        zero_smul = check_release.theorem_entry("zero_smul").example
        with self.subTest("single proof"), tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            prototype = run / ".cache/prototype"
            (prototype / "parser").mkdir(parents=True)
            proof = ROOT / "manuscripts" / zero_smul.name / "proof.arta.lean"
            record = check_release.prepare_proof(prototype, zero_smul, proof.read_bytes())
            (run / "published.json").write_text(json.dumps({"key": zero_smul.name}))
            check_release.run_driver(sysroot, run, driver)
            check_release.require_verdict(record, zero_smul.name, published=True)
            self.assertTrue((prototype / "parser/zero_smul.record.txt").is_file())
            self.assertFalse((prototype / "parser/scalar_neg_smul.json").exists())

        for key, expected in (("inner_basic", "no published proof for inner_basic"),
                              ("no_such_proof", "unknown proof")):
            with self.subTest(key=key), tempfile.TemporaryDirectory() as tmp:
                run = Path(tmp)
                (run / "published.json").write_text(json.dumps({"key": key}))
                result = subprocess.run(
                    [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                     "-DmaxHeartbeats=1000000", driver],
                    cwd=run, env=check_release.release_environment(),
                    capture_output=True, text=True, timeout=300,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(expected, result.stdout + result.stderr)

    @staticmethod
    def _make_lean_wrapper(sysroot: Path, fake_sysroot: Path, wrapper_body: str, *extra_args: str) -> None:
        for entry in sysroot.iterdir():
            if entry.name != "bin":
                (fake_sysroot / entry.name).symlink_to(entry)
        fake_bin = fake_sysroot / "bin"
        fake_bin.mkdir(parents=True)
        for entry in (sysroot / "bin").iterdir():
            if entry.name != "lean":
                (fake_bin / entry.name).symlink_to(entry)
        wrapper = fake_sysroot / "lean_wrapper.py"
        wrapper.write_text(wrapper_body)
        fake_lean = fake_bin / "lean"
        quoted = " ".join(shlex.quote(arg) for arg in (sys.executable, str(wrapper),
                                                       str(sysroot / "bin/lean"), *extra_args))
        fake_lean.write_text(f'#!/bin/sh\nexec {quoted} "$@"\n')
        fake_lean.chmod(0o755)

    def test_failed_outer_module_load_reaps_prerequisite_reader(self) -> None:
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True,
                                               timeout=30).strip())
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp).resolve()
            fake_sysroot = tmp_path / "sysroot"
            fake_sysroot.mkdir()
            prereq_pid_file = tmp_path / "prereq.pid"
            wrapper_body = (
                "import json, os, pathlib, sys\n"
                "real_lean = sys.argv[1]\n"
                "pid_file = pathlib.Path(sys.argv[2])\n"
                "lean_args = sys.argv[3:]\n"
                "env = {k: v for k, v in os.environ.items() if k != 'LEAN_SYSROOT'}\n"
                "is_reader = False\n"
                "for i, arg in enumerate(lean_args[:-1]):\n"
                "    if arg == '--run':\n"
                "        script = pathlib.Path(lean_args[i + 1])\n"
                "        if script.is_file() and 'ArtaCore.Input.serveHeadings' in script.read_text():\n"
                "            is_reader = True\n"
                "            break\n"
                "if not is_reader:\n"
                "    os.execve(real_lean, [real_lean, *lean_args], env)\n"
                "try:\n"
                "    fd = os.open(str(pid_file), os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o644)\n"
                "except FileExistsError:\n"
                "    sys.stdin.readline()\n"
                "    print(json.dumps({'refused': {'message': 'forced outer reader refusal'}}), flush=True)\n"
                "    sys.stdin.read()\n"
                "    raise SystemExit(0)\n"
                "with os.fdopen(fd, 'w') as handle:\n"
                "    handle.write(str(os.getpid()))\n"
                "os.execve(real_lean, [real_lean, *lean_args], env)\n"
            )
            self._make_lean_wrapper(sysroot, fake_sysroot, wrapper_body, str(prereq_pid_file))
            driver = tmp_path / "OuterFailure.lean"
            driver.write_text(
                "import ArtaCore.Input.DeclarationContext\n"
                "import Corpus.Axler.Ch6A\n\n"
                "open Lean Elab Command\n\n"
                "run_cmd liftTermElabM do\n"
                "  let failure ← try\n"
                "    discard <| ArtaCore.Input.Parser.theoremClosure ``Corpus.Axler.pythagoras\n"
                "    pure none\n"
                "  catch error =>\n"
                "    pure (some (← error.toMessageData.toString))\n"
                '  let some message := failure | throwError "expected outer module load refusal"\n'
                '  unless (message.splitOn "forced outer reader refusal").length > 1 do\n'
                '    throwError "unexpected failure: {message}"\n'
                "  ArtaCore.Input.Parser.closeModuleReaders\n"
                '  IO.FS.writeFile "cleanup-done" message\n'
                "  for _ in [:300] do\n"
                '    if ← System.FilePath.pathExists "driver-exit" then\n'
                "      break\n"
                "    IO.sleep 50\n"
            )
            env = {**check_release.release_environment(), "LEAN_SYSROOT": str(fake_sysroot)}
            proc = subprocess.Popen(
                [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "-DmaxHeartbeats=1000000", driver],
                cwd=tmp_path, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, start_new_session=True,
            )
            cleanup_done = tmp_path / "cleanup-done"
            driver_exit = tmp_path / "driver-exit"
            prereq_pid: int | None = None
            alive_before_exit: bool | None = None
            try:
                deadline = time.monotonic() + 300.0
                while not cleanup_done.is_file() and proc.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.05)
                if not cleanup_done.is_file():
                    driver_exit.write_text("go")
                    stdout, stderr = proc.communicate(timeout=30)
                    self.fail(f"driver did not reach cleanup-done (rc={proc.returncode}): {stdout}{stderr}")
                self.assertIsNone(proc.poll(), "driver exited before checking prerequisite reader state")
                self.assertTrue(prereq_pid_file.is_file(), "prerequisite reader did not start")
                prereq_pid = int(prereq_pid_file.read_text().strip())
                try:
                    os.kill(prereq_pid, 0)
                    alive_before_exit = True
                except ProcessLookupError:
                    alive_before_exit = False
                driver_exit.write_text("go")
                stdout, stderr = proc.communicate(timeout=30)
                self.assertEqual(proc.returncode, 0, stdout + stderr)
            finally:
                driver_exit.write_text("go")
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    proc.wait(timeout=10)
                if prereq_pid is not None:
                    try:
                        os.kill(prereq_pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
            self.assertFalse(
                alive_before_exit,
                f"prerequisite reader {prereq_pid} was not reaped by closeModuleReaders before driver exit",
            )

    def test_close_module_readers_reports_shutdown_failure(self) -> None:
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True,
                                               timeout=30).strip())
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp).resolve()
            fake_sysroot = tmp_path / "sysroot"
            fake_sysroot.mkdir()
            wrapper_body = (
                "import os, pathlib, subprocess, sys\n"
                "real_lean = sys.argv[1]\n"
                "lean_args = sys.argv[2:]\n"
                "env = {k: v for k, v in os.environ.items() if k != 'LEAN_SYSROOT'}\n"
                "is_reader = False\n"
                "for i, arg in enumerate(lean_args[:-1]):\n"
                "    if arg == '--run':\n"
                "        script = pathlib.Path(lean_args[i + 1])\n"
                "        if script.is_file() and 'ArtaCore.Input.serveHeadings' in script.read_text():\n"
                "            is_reader = True\n"
                "            break\n"
                "if not is_reader:\n"
                "    os.execve(real_lean, [real_lean, *lean_args], env)\n"
                "subprocess.run([real_lean, *lean_args], env=env, check=False)\n"
                "raise SystemExit(42)\n"
            )
            self._make_lean_wrapper(sysroot, fake_sysroot, wrapper_body)
            driver = tmp_path / "CloseFailure.lean"
            driver.write_text(
                "import ArtaCore.Input.DeclarationContext\n"
                "import Corpus.Axler.Ch1B\n\n"
                "open Lean Elab Command\n\n"
                "run_cmd liftTermElabM do\n"
                "  discard <| ArtaCore.Input.Parser.theoremClosure ``Corpus.Axler.zero_smul\n"
                "  ArtaCore.Input.Parser.closeModuleReaders\n"
            )
            env = {**check_release.release_environment(), "LEAN_SYSROOT": str(fake_sysroot)}
            result = subprocess.run(
                [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "-DmaxHeartbeats=1000000", driver],
                cwd=tmp_path, env=env, capture_output=True, text=True, timeout=300,
            )
            self.assertNotEqual(result.returncode, 0, "closeModuleReaders swallowed non-zero reader exit")
            self.assertIn("42", result.stdout + result.stderr)

    def test_failed_script_removal_reaps_started_reader_before_driver_exit(self) -> None:
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True,
                                               timeout=30).strip())
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp).resolve()
            fake_sysroot = tmp_path / "sysroot"
            fake_sysroot.mkdir()
            script_tmp = tmp_path / "scripts"
            script_tmp.mkdir()
            reader_pid_file = tmp_path / "reader.pid"
            wrapper_body = (
                "import json, os, pathlib, sys, time\n"
                "real_lean = sys.argv[1]\n"
                "pid_file = pathlib.Path(sys.argv[2])\n"
                "lean_args = sys.argv[3:]\n"
                "env = {k: v for k, v in os.environ.items() if k != 'LEAN_SYSROOT'}\n"
                "script_path = None\n"
                "for i, arg in enumerate(lean_args[:-1]):\n"
                "    if arg == '--run':\n"
                "        candidate = pathlib.Path(lean_args[i + 1])\n"
                "        if candidate.is_file() and 'ArtaCore.Input.serveHeadings' in candidate.read_text():\n"
                "            script_path = candidate\n"
                "            break\n"
                "if script_path is None:\n"
                "    os.execve(real_lean, [real_lean, *lean_args], env)\n"
                "tmp_pid = pid_file.with_suffix('.tmp')\n"
                "tmp_pid.write_text(str(os.getpid()))\n"
                "tmp_pid.replace(pid_file)\n"
                "moved = script_path.with_name(script_path.name + '.moved')\n"
                "script_path.rename(moved)\n"
                "script_path.mkdir()\n"
                "(script_path / 'keep').write_text('block unlink')\n"
                "sys.stdin.readline()\n"
                "print(json.dumps({'read': {'value': []}}), flush=True)\n"
                "sys.stdin.read()\n"
                "time.sleep(1.0)\n"
                "raise SystemExit(0)\n"
            )
            self._make_lean_wrapper(sysroot, fake_sysroot, wrapper_body, str(reader_pid_file))
            driver = tmp_path / "ScriptRemovalFailure.lean"
            driver.write_text(
                "import ArtaCore.Input.DeclarationContext\n"
                "import Corpus.Axler.Ch1B\n\n"
                "open Lean Elab Command\n\n"
                "run_cmd liftTermElabM do\n"
                "  let failure ← try\n"
                "    discard <| ArtaCore.Input.Parser.theoremClosure ``Corpus.Axler.zero_smul\n"
                "    pure none\n"
                "  catch error =>\n"
                "    pure (some (← error.toMessageData.toString))\n"
                '  let some message := failure | throwError "expected temporary script removal failure"\n'
                "  ArtaCore.Input.Parser.closeModuleReaders\n"
                '  IO.FS.writeFile "cleanup-done" message\n'
                "  for _ in [:300] do\n"
                '    if ← System.FilePath.pathExists "driver-exit" then\n'
                "      break\n"
                "    IO.sleep 50\n"
            )
            env = {
                **check_release.release_environment(),
                "LEAN_SYSROOT": str(fake_sysroot),
                "TMPDIR": str(script_tmp),
            }
            proc = subprocess.Popen(
                [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "-DmaxHeartbeats=1000000", driver],
                cwd=tmp_path, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, start_new_session=True,
            )
            cleanup_done = tmp_path / "cleanup-done"
            driver_exit = tmp_path / "driver-exit"
            reader_pid: int | None = None
            alive_before_exit: bool | None = None
            try:
                deadline = time.monotonic() + 180.0
                while not cleanup_done.is_file() and proc.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.05)
                if not cleanup_done.is_file():
                    driver_exit.write_text("go")
                    stdout, stderr = proc.communicate(timeout=30)
                    self.fail(f"driver did not reach cleanup-done (rc={proc.returncode}): {stdout}{stderr}")
                self.assertIsNone(proc.poll(), "driver exited before checking reader state")
                self.assertTrue(reader_pid_file.is_file(), "reader did not start")
                failure_message = cleanup_done.read_text()
                self.assertIn(str(script_tmp), failure_message,
                              f"expected temporary script removal error, got: {failure_message}")
                reader_pid = int(reader_pid_file.read_text().strip())
                try:
                    os.kill(reader_pid, 0)
                    alive_before_exit = True
                except ProcessLookupError:
                    alive_before_exit = False
                driver_exit.write_text("go")
                stdout, stderr = proc.communicate(timeout=30)
                self.assertEqual(proc.returncode, 0, stdout + stderr)
            finally:
                driver_exit.write_text("go")
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
                    proc.wait(timeout=10)
                for stream in (proc.stdout, proc.stderr):
                    if stream is not None:
                        stream.close()
                if reader_pid is not None:
                    try:
                        os.kill(reader_pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
            self.assertFalse(
                alive_before_exit,
                f"reader {reader_pid} survived failed script removal after closeModuleReaders before driver exit",
            )

    def test_close_module_readers_kills_eof_ignoring_reader_and_reports_error(self) -> None:
        sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True,
                                               timeout=30).strip())
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp).resolve()
            fake_sysroot = tmp_path / "sysroot"
            fake_sysroot.mkdir()
            reader_pid_file = tmp_path / "reader.pid"
            wrapper_body = (
                "import json, os, pathlib, sys, time\n"
                "real_lean = sys.argv[1]\n"
                "pid_file = pathlib.Path(sys.argv[2])\n"
                "lean_args = sys.argv[3:]\n"
                "env = {k: v for k, v in os.environ.items() if k != 'LEAN_SYSROOT'}\n"
                "is_reader = False\n"
                "for i, arg in enumerate(lean_args[:-1]):\n"
                "    if arg == '--run':\n"
                "        script = pathlib.Path(lean_args[i + 1])\n"
                "        if script.is_file() and 'ArtaCore.Input.serveHeadings' in script.read_text():\n"
                "            is_reader = True\n"
                "            break\n"
                "if not is_reader:\n"
                "    os.execve(real_lean, [real_lean, *lean_args], env)\n"
                "tmp_pid = pid_file.with_suffix('.tmp')\n"
                "tmp_pid.write_text(str(os.getpid()))\n"
                "tmp_pid.replace(pid_file)\n"
                "sys.stdin.readline()\n"
                "print(json.dumps({'read': {'value': []}}), flush=True)\n"
                "sys.stdin.readline()\n"
                "print(json.dumps({'read': {'value': None}}), flush=True)\n"
                "time.sleep(45.0)\n"
                "raise SystemExit(0)\n"
            )
            self._make_lean_wrapper(sysroot, fake_sysroot, wrapper_body, str(reader_pid_file))
            driver = tmp_path / "EofHang.lean"
            driver.write_text(
                "import ArtaCore.Input.DeclarationContext\n"
                "import Corpus.Axler.Ch1B\n\n"
                "open Lean Elab Command\n\n"
                "run_cmd liftTermElabM do\n"
                "  discard <| ArtaCore.Input.Parser.theoremClosure ``Corpus.Axler.zero_smul\n"
                "  let closeError ← try\n"
                "    ArtaCore.Input.Parser.closeModuleReaders\n"
                "    pure none\n"
                "  catch error =>\n"
                "    pure (some (← error.toMessageData.toString))\n"
                '  IO.FS.writeFile "cleanup-done" (closeError.getD "")\n'
                "  for _ in [:300] do\n"
                '    if ← System.FilePath.pathExists "driver-exit" then\n'
                "      break\n"
                "    IO.sleep 50\n"
                "  if let some err := closeError then\n"
                '    throwError "{err}"\n'
            )
            env = {**check_release.release_environment(), "LEAN_SYSROOT": str(fake_sysroot)}
            proc = subprocess.Popen(
                [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "-DmaxHeartbeats=1000000", driver],
                cwd=tmp_path, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, start_new_session=True,
            )
            cleanup_done = tmp_path / "cleanup-done"
            driver_exit = tmp_path / "driver-exit"
            reader_pid: int | None = None
            alive_before_exit: bool | None = None
            try:
                deadline = time.monotonic() + 180.0
                # Wait for reader to start first, then bound closeModuleReaders completion to 15s.
                while not reader_pid_file.is_file() and proc.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.05)
                self.assertTrue(reader_pid_file.is_file(), "EOF-ignoring reader did not start")
                reader_pid = int(reader_pid_file.read_text().strip())
                close_deadline = time.monotonic() + 15.0
                while not cleanup_done.is_file() and proc.poll() is None and time.monotonic() < close_deadline:
                    time.sleep(0.05)
                if not cleanup_done.is_file():
                    self.fail("closeModuleReaders hung on EOF-ignoring reader beyond bounded grace wait")
                self.assertIsNone(proc.poll(), "driver exited before checking EOF-ignoring reader state")
                try:
                    os.kill(reader_pid, 0)
                    alive_before_exit = True
                except ProcessLookupError:
                    alive_before_exit = False
                error_text = cleanup_done.read_text()
                self.assertIn("Corpus.Axler.Ch1B", error_text)
                self.assertIn(str(reader_pid), error_text)
                driver_exit.write_text("go")
                stdout, stderr = proc.communicate(timeout=30)
                self.assertNotEqual(proc.returncode, 0, stdout + stderr)
            finally:
                driver_exit.write_text("go")
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
                    proc.wait(timeout=10)
                for stream in (proc.stdout, proc.stderr):
                    if stream is not None:
                        stream.close()
                if reader_pid is not None:
                    try:
                        os.kill(reader_pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError):
                        pass
            self.assertFalse(
                alive_before_exit,
                f"EOF-ignoring reader {reader_pid} remained alive after closeModuleReaders",
            )

    def test_arta_lean_replay_sigterm_and_sigint_leave_no_surviving_processes(self) -> None:
        for sig in (signal.SIGTERM, signal.SIGINT):
            with self.subTest(signal=sig.name), tempfile.TemporaryDirectory() as tmp:
                tmp_path = Path(tmp).resolve()
                tree = tmp_path / "tree"
                tree.mkdir()
                tool = tree / TOOL.name
                shutil.copyfile(TOOL, tool)
                tool.chmod(0o755)
                (tree / ".lake").symlink_to(ROOT / ".lake")
                (tree / "manuscripts").symlink_to(ROOT / "manuscripts")
                for rel in ("scripts/installed.py", "ArtaCore/Examples/check_release.py",
                            "ArtaCore/Examples/release_bundles.py", "ArtaCore/Input/justifications.py"):
                    dst = tree / rel
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / rel, dst)
                sysroot = tmp_path / "sysroot"
                (tree / "ArtaCore/Input").mkdir(parents=True, exist_ok=True)
                (tree / "ArtaCore/Input/check_corpus.py").write_text(
                    "from collections.abc import Callable\n"
                    "from pathlib import Path\n"
                    "from typing import TypeVar\n"
                    "Result = TypeVar('Result')\n"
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
                driver_pid_file = tmp_path / "driver.pid"
                reader_pid_file = tmp_path / "reader.pid"
                reader_script = tmp_path / "busy_reader.py"
                reader_script.write_text(
                    "import os, pathlib, signal, sys, time\n"
                    "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
                    "pid_file = pathlib.Path(sys.argv[1])\n"
                    "tmp_f = pid_file.with_suffix('.tmp')\n"
                    "tmp_f.write_text(str(os.getpid()))\n"
                    "tmp_f.replace(pid_file)\n"
                    "deadline = time.monotonic() + 45.0\n"
                    "while time.monotonic() < deadline:\n"
                    "    time.sleep(0.05)\n"
                )
                driver_script = tmp_path / "fake_driver.py"
                driver_script.write_text(
                    "import os, pathlib, subprocess, sys, time\n"
                    "tmp_d = pathlib.Path(sys.argv[2]).with_suffix('.tmp')\n"
                    "tmp_d.write_text(str(os.getpid()))\n"
                    "tmp_d.replace(pathlib.Path(sys.argv[2]))\n"
                    "subprocess.Popen([sys.executable, sys.argv[1], sys.argv[3]],\n"
                    "                 stdin=subprocess.PIPE, stdout=subprocess.PIPE)\n"
                    "while not pathlib.Path(sys.argv[3]).is_file():\n"
                    "    time.sleep(0.01)\n"
                    "time.sleep(45.0)\n"
                )
                fake_lean = sysroot / "bin/lean"
                fake_lean.parent.mkdir(parents=True)
                fake_lean.write_text(
                    f"#!/bin/sh\nexec {shlex.quote(sys.executable)} {shlex.quote(str(driver_script))} "
                    f"{shlex.quote(str(reader_script))} {shlex.quote(str(driver_pid_file))} "
                    f"{shlex.quote(str(reader_pid_file))}\n"
                )
                fake_lean.chmod(0o755)

                stdout_path = tmp_path / "arta.out"
                stderr_path = tmp_path / "arta.err"
                driver_pid: int | None = None
                reader_pid: int | None = None
                with stdout_path.open("wb") as out_f, stderr_path.open("wb") as err_f:
                    proc = subprocess.Popen(
                        [tool, "replay"], cwd=tree, stdout=out_f, stderr=err_f,
                        start_new_session=True,
                    )
                try:
                    deadline = time.monotonic() + 20.0
                    while (not driver_pid_file.is_file() or not reader_pid_file.is_file()) and time.monotonic() < deadline:
                        self.assertIsNone(proc.poll(), "arta-lean replay exited before driver and reader started")
                        time.sleep(0.02)
                    self.assertTrue(driver_pid_file.is_file(), "driver did not start")
                    self.assertTrue(reader_pid_file.is_file(), "reader did not start")
                    driver_pid = int(driver_pid_file.read_text().strip())
                    reader_pid = int(reader_pid_file.read_text().strip())
                    os.killpg(proc.pid, sig)
                    proc.wait(timeout=15)
                    stdout = stdout_path.read_text(errors="replace")
                    stderr = stderr_path.read_text(errors="replace")
                    self.assertEqual(proc.returncode, -sig, stdout + stderr)
                    for pid in (proc.pid, driver_pid, reader_pid):
                        with self.assertRaises(ProcessLookupError,
                                               msg=f"{sig.name}: process {pid} survived arta-lean replay exit"):
                            os.kill(pid, 0)
                    for pgid in (proc.pid, driver_pid):
                        with self.assertRaises(ProcessLookupError,
                                               msg=f"{sig.name}: process group {pgid} survived arta-lean replay exit"):
                            os.killpg(pgid, 0)
                finally:
                    if driver_pid is None and driver_pid_file.is_file():
                        driver_pid = int(driver_pid_file.read_text().strip())
                    if reader_pid is None and reader_pid_file.is_file():
                        reader_pid = int(reader_pid_file.read_text().strip())
                    for target_pgid in (proc.pid, driver_pid):
                        if target_pgid is not None:
                            try:
                                os.killpg(target_pgid, signal.SIGKILL)
                            except (ProcessLookupError, PermissionError):
                                pass
                    for target_pid in (driver_pid, reader_pid):
                        if target_pid is not None:
                            try:
                                os.kill(target_pid, signal.SIGKILL)
                            except (ProcessLookupError, PermissionError):
                                pass
                    if proc.poll() is None:
                        proc.wait(timeout=5)

    def test_without_git(self) -> None:
        # Share built dependencies without copying the cache or inheriting the checkout's .git.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            tool = root / TOOL.name
            tool.write_bytes(TOOL.read_bytes())
            tool.chmod(0o755)
            self.assertIn("doctor", self.invoke(3, "check", FIRST, tool=tool).stderr)
            for path in (".lake", "lakefile.lean", "lean-toolchain", "lake-manifest.json",
                         "correspondence", "starters", "ArtaReader", "ArtaReader.lean"):
                (root / path).symlink_to(ROOT / path)
            for path in ("scripts/installed.py", "ArtaCore/Examples/check_release.py",
                         "ArtaCore/Examples/release_bundles.py", "ArtaCore/Input/check_corpus.py",
                         "ArtaCore/Input/justifications.py"):
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_bytes((ROOT / path).read_bytes())
            self.assertIn("accepted", self.invoke(0, "check", FIRST, tool=tool).stdout)
            self.assertIn("Git", self.invoke(3, "check", PROOF, "--theorem", TARGET, tool=tool).stdout)
            data = json.loads(self.invoke(3, "check", PROOF, "--theorem", TARGET, "--json", tool=tool).stdout)
            self.assertEqual(data["status"], "inconclusive")
            self.assertEqual(data["scope"], "no verdict")
            self.assertEqual(data["stages"], dict.fromkeys([*INDEXED, "interface"], "unreached"))
            self.assertEqual(data["reasons"][0]["code"], "check-unavailable")
            self.assertIn("Git", data["reasons"][0]["message"])
            self.assertIn("Git", self.invoke(1, "replay", tool=tool).stderr)
            self.assertIn("Git", self.invoke(1, "doctor", tool=tool).stderr)
            (root / "scripts/installed.py").write_text("raise SystemExit(1)\n")
            data = json.loads(self.invoke(3, "check", PROOF, "--theorem", TARGET, "--json", tool=tool).stdout)
            self.assertEqual(data["status"], "inconclusive")
            self.assertEqual(data["reasons"][0]["code"], "check-unavailable")
            self.assertIn("exited 1", data["reasons"][0]["message"])
            kernel_failed = {**INDEXED, "kernel": "failed", "independent core check": "unreached",
                             "surface check": "unreached"}
            startup = {**dict.fromkeys([*INDEXED, "interface"], "unreached"), "selection": "passed"}
            for stage, limit, code, stages in (
                ("kernel", "timeout", "timeout", kernel_failed),
                ("kernel", "heartbeats", "heartbeat-limit", kernel_failed),
                ("kernel", "recursionDepth", "recursion-depth-limit", kernel_failed),
                ("startup", "timeout", "timeout", startup),
                ("startup", None, "check-unavailable", startup),
            ):
                with self.subTest(stage=stage, limit=limit):
                    worker_result = json.dumps({"error": "incomplete check", "resourceLimit": limit, "span": None,
                                                "stage": stage, "target": TARGET, "unsupported": False})
                    (root / "scripts/installed.py").write_text(f"print({worker_result!r})\n")
                    data = json.loads(self.invoke(3, "check", PROOF, "--theorem", TARGET, "--json", tool=tool).stdout)
                    self.assertEqual(data["status"], "inconclusive")
                    self.assertEqual(data["scope"], "no verdict")
                    expected = {**stages, code: "failed"} if limit is not None else stages
                    self.assertEqual(data["stages"], expected)
                    self.assertEqual(data["reasons"][0]["code"], code)
