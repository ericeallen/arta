"""Public command controls. Run from checker/ with the installed readers."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from ArtaCore.Examples import check_release
from ArtaCore.Examples.check_release import indexed_theorems, release_index
from ArtaCore.Examples.release_bundles import ROOT
from scripts.tracks import instance_of, usage_forms
from scripts.test_modes import DRAFT, FIRST, FORMS, HEADING, PROOF, TARGET, require_fresh_build, self_use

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
        proof = FIRST.read_text().replace("arta_book", """private def PositiveArgument (n : Nat) : Prop := 0 < n

@[application_domain PositiveArgument [0]]
private def restricted (n : Nat) : Nat := n

arta_book""").replace("  Then n = n.", "  Suppose 0 < n.\n  Then restricted n = restricted n.")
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
                ("spelling", FORMS.read_text().replace("Then a = a ∧ b = b.", r"Then a = a /\ b = b."),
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
        conclusion = "  Then IsOrthonormalBasis V e."
        source = proof.read_text()
        self.assertEqual(source.count(conclusion), 1)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Changed.arta"
            path.write_text(source.replace(conclusion, "  Then ¬ IsOrthonormalBasis V e."))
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
