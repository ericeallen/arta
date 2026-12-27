"""Public command controls. Run from checker/ with the installed readers."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import shlex
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from ArtaCore import processes
from ArtaCore.Examples import check_release
from ArtaCore.Examples.check_release import indexed_theorems, release_index
from ArtaCore.Examples.release_bundles import ROOT
from ArtaCore.Examples.test_check_release import OPERATION_FILES, stand_in_corpus
from scripts.installed import CHECKER_PID
from scripts.tracks import instance_of, usage_forms
from scripts.test_checked_file_name import NamedFilesWorkspace, library
from scripts.test_modes import (DRAFT, FIRST, FORMS, HEADING, PROOF, TARGET, replace_heading_line,
                                require_fresh_build, self_use)
from scripts.test_processes import heed_signals
from scripts.test_render_command import TEXT_ONLY, TEXT_ONLY_REPORT

TOOL = ROOT / "arta-lean"
BOOK = {"frontend": "passed", "validation": "passed", "scope": "passed"}
FRONTEND_FAILURE = {"frontend": "failed", "validation": "unreached", "scope": "unreached"}
INDEXED = {"selection": "passed", "parse": "passed", "heading": "passed", "produce": "passed",
           "kernel": "passed", "independent core check": "passed", "surface check": "passed"}
PARSE_FAILURE = {"selection": "passed", "parse": "failed", "heading": "unreached",
                 "produce": "unreached", "kernel": "unreached", "independent core check": "unreached",
                 "surface check": "unreached"}
# The codes that `check --json` can give a reason. Programs match on them, so a code that has been
# published keeps its spelling, and a new one is added here with its constructor of `Reason`.
REASON_CODES = [
    "frontend", "layout", "obligation", "alignment", "validation", "spelling", "setup", "prose", "kernel",
    "scope", "order", "axioms", "admission", "forged-chunk", "unresolved-transcription", "overlapping-chunk",
    "external-chunk", "empty", "book-required", "ambiguous-module", "misspelled-import",
    "unknown-theorem", "indexed-grammar", "manuscript-parse", "manuscript-heading",
    "manuscript-interface", "manuscript-produce", "manuscript-kernel",
    "manuscript-independent-core-check", "manuscript-surface-check",
    "heartbeat-limit", "recursion-depth-limit", "timeout", "memory-limit", "certificate-search-limit",
    "unknown-step", "stale-imports", "check-unavailable"]
# Only a limit that a check reached has a stage of its own in the record.
WITHOUT_A_STAGE = {"unknown-step", "check-unavailable"}
CLOSERS = ["rw", "simp only", "ring", "linarith", "nlinarith", "omega", "norm_num", "trans", "absurd"]
# The start of a program in the place of `lean` which is that `lean`, unless it is to be a heading reader.
READER_WRAPPER = (
    "import json, os, pathlib, signal, subprocess, sys\n"
    "real_lean, *lean_args = sys.argv[1:]\n"
    "os.environ.pop('LEAN_SYSROOT', None)\n"
    "script = pathlib.Path(lean_args[lean_args.index('--run') + 1]) if '--run' in lean_args else None\n"
    "if script is None or 'ArtaCore.Input.serveHeadings' not in script.read_text():\n"
    "    os.execv(real_lean, [real_lean, *lean_args])\n")
# The same, where only the process is the wrapper's that checks how a module was built, once it has read its input.
BUILD_CHECK_WRAPPER = (READER_WRAPPER.replace("ArtaCore.Input.serveHeadings", "read-only dependency check")
                       + "sys.stdin.read()\n")
# The fields of an object of `dev certify --json` that a program may rely on. A theorem's object has others,
# which describe the search and may change.
THEOREM_FIELDS = {
    "kind", "file", "name", "stage", "why", "validator", "validator_mismatches", "steps",
    "identifications", "open_results", "conventions", "reached_conventions", "pipeline_complete"}
SUMMARY_FIELDS = {"kind", "schema", "file", "status", "proofs", "error_count", "stages", "pipeline_complete"}


def two_chapter_book(name: str, first_proof: str, counterpart: str) -> dict[str, str]:
    """The sources of a book by module: its root, and two chapters. The first cites the book's own 2.1,
    which the second proves, and proves 1.1 by `first_proof`. The second also names `counterpart` as the
    library's version of 2.1."""
    statement = "  Let n ∈ ℕ\n  Then n + 0 = n\n"
    proof = "Proof\n  Then n + 0 = n, as desired\n    := "
    first = (f"Theorem 2.1 Deferred.late (cited: {name}, Theorem 2.1)\n{statement}\n"
             f"Theorem 1.1 early\n{statement}{proof}{first_proof}\n")
    second = (f"arta_counterparts 2.1 {counterpart}\n\nTheorem 2.1 late\n{statement}{proof}rfl\n\n"
              f"Theorem 2.1 of {name} is proved by late\n")

    def chapter(imports: str, body: str) -> str:
        return f"{imports}\n\nnamespace {name}\n\narta_book source {name}\n\n{body}\nend {name}\n"

    return {name: f"import {name}.Second\n",
            f"{name}.First": chapter("import ArtaReader\nimport ArtaReader.Almanac.LeanLibrary.Nat", first),
            f"{name}.Second": chapter(f"import {name}.First", second)}


def on_the_reals(statement: str, claim: str, proof: str = "rfl") -> str:
    """The starter with another theorem, whose proof is `claim` with `proof`, and with the chunks on real numbers."""
    text = FIRST.read_text()
    theorem = "Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n\n    := rfl\n"
    if theorem not in text:
        raise ValueError("the starter has another theorem")
    return text.replace(theorem, f"Theorem reflexive\n{statement}\nProof\n  Then {claim}\n    := {proof}\n").replace(
        "import ArtaReader\n",
        "import ArtaReader\nimport ArtaReader.Almanac.Reals\nimport ArtaReader.Almanac.ElementaryFunctions\n")


def shifted_quotient(setup: str = "", reason: str = "", imports: str = "") -> str:
    """A book that divides by `shifted x`, which is `x ^ 2 + 1` by its definition. Its lemma `x ^ 2 + 1 ≠ 0` is tagged for
    the condition of a division. `setup` stands before the book, and `reason` after the word `Then` of the theorem."""
    claim = "1 / shifted x = 1 / shifted x"
    return (f"{imports}import ArtaReader\nimport ArtaReader.Almanac.Reals\nimport ArtaReader.Almanac.OrderedArithmetic\n\n"
            f"namespace Shifted\n\nopen Arta.Almanac.Reals\n\n{setup}arta_book\n\n"
            "Definition shifted\n  Let x ∈ ℝ\n  Define shifted x = x ^ 2 + 1\n\n"
            "@[junk_condition]\nTheorem shifted_nonzero\n  Let x ∈ ℝ\n  Then x ^ 2 + 1 ≠ 0\nProof\n"
            "  We have 0 < x ^ 2 + 1\n    := by nlinarith [real_square_nonnegative x]\n"
            "  Hence x ^ 2 + 1 ≠ 0\n    := positive_nonzero this\n\n"
            f"Theorem quotient\n  Let x ∈ ℝ\n  Then{reason} {claim}\nProof\n  Then {claim}\n    := rfl\n\nend Shifted\n")


SHIFTED_CONDITION = "it needs `shifted x ≠ 0`, which is not in scope"
# An operation of a book's own whose domain is what a division asks of its denominator.
SEPARATED = "@[application_domain Ne [0, 1]]\ndef separated (a b : Nat) : Nat := a + b\n\n"


class Command(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        require_fresh_build()

    def invoke(self, expected: int, *args: Path | str, cwd: Path = ROOT,
               tool: Path = TOOL) -> subprocess.CompletedProcess[str]:
        print(tool.name, *args, flush=True)
        result = processes.run([tool, *args], cwd=cwd, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stderr + result.stdout)
        return result

    def test_help_and_arguments(self) -> None:
        for command in ("check", "new", "render"):
            help_text = self.invoke(0, command, "--help").stdout
            for phrase in ("arta-lean", "cooperative", "Git", "--theorem", "Arta engine"):
                self.assertIn(phrase, help_text)
            self.assertNotIn("prototype", help_text.lower())
        tools = self.invoke(0, "dev", "--help").stdout
        self.assertIn("arta-lean dev tokens FILE", tools)
        self.assertIn("unknown arta-lean dev command tokensx", self.invoke(2, "dev", "tokensx").stderr)
        # A tool has one spelling: a command of `dev` is no command beside `check`.
        for command, form in (("certify", "certify [--json] [--explain THEOREM] FILE [--not-a-book] "
                                          "[--junk=report|fail] [--prose-strict] [--trust-chunks PFX[,PFX…]]"),
                              ("citations", "citations ROOT [PREFIX]")):
            self.assertIn(f"arta-lean dev {form}\n", tools)
            self.assertIn(f"unknown arta-lean command {command}", self.invoke(2, command, FIRST).stderr)
            self.assertIn(f"wrong number of operands for arta-lean dev {command}",
                          self.invoke(2, "dev", command).stderr)
        self.assertIn("--json is not an option of arta-lean dev citations",
                      self.invoke(2, "dev", "citations", "--json", "A").stderr)
        # Read as no name at all, a mistyped prefix would select everything the root imports.
        book = "Corpus.Axler.Counterparts"
        for arguments in (("junk", "Sample."), ("junk", book, "Sample."), ("citations", "Sample."),
                          ("citations", book, "Sample."), ("scope", "Sample."), ("scope", "--index", "Sample."),
                          ("scope", "--assume", "Sample.", book)):
            with self.subTest(arguments=arguments):
                self.assertIn("`Sample.` cannot be read as a module's name", self.invoke(2, "dev", *arguments).stderr)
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
        self.assertIn("  FirstBook.reflexive: checked (", self.invoke(0, "dev", "certify", FIRST).stdout)
        self.assertIn("Indexed manuscripts", self.invoke(0, "vocabulary").stdout)
        self.assertIn("Theorem reflexive", self.invoke(0, "dev", "erase", FIRST).stdout)
        self.assertIn("ready for every indexed theorem", self.invoke(0, "doctor").stdout)
        self.assertIn("no indexed theorems for Unknown", self.invoke(1, "theorems", "Unknown").stderr)

    def test_vocabulary_cites_what_a_reader_has(self) -> None:
        text = self.invoke(0, "vocabulary").stdout
        self.assertTrue(text.startswith("<!-- Generated by `arta-lean vocabulary` "), text[:80])
        self.assertIn("the restricted grammar in `checker/README.md`", text)
        # The page is copied into other directories, where a relative link would break, and no
        # published document has a section "The artifact".
        for stale in ("lake exe", "](", "The artifact"):
            self.assertNotIn(stale, text)

    def test_reason_catalog(self) -> None:
        catalog = json.loads(self.invoke(0, "dev", "reasons", "--json").stdout)
        self.assertEqual(set(catalog), {"schemaVersion", "reasons"})
        self.assertEqual(catalog["schemaVersion"], 1)
        self.assertEqual([reason["code"] for reason in catalog["reasons"]], REASON_CODES)
        shown = self.invoke(0, "dev", "reasons").stdout
        for reason in catalog["reasons"]:
            with self.subTest(code=reason["code"]):
                self.assertEqual(set(reason), {"code", "meaning"})
                self.assertRegex(reason["meaning"], r"^[A-Z].*\.$")
                self.assertIn(f"{reason['code']}: {reason['meaning']}\n", shown)

    def test_indexed_summary(self) -> None:
        text = self.invoke(0, "dev", "mode-m-summary").stdout
        # Another page copies a section by its heading, so there are exactly these two.
        self.assertEqual([line for line in text.splitlines() if line.startswith("#")],
                         ["## Closers", "## Forms"])
        closers, forms = text.split("## Forms\n")
        self.assertIn(", ".join(f"`{name}`" for name in CLOSERS), closers)
        for row in ("| `Take t` | read |", "| `Suppose p` | read |", "| `Then q` | read |",
                    "| `If p, then q` | not read |", "| `Similarly, q` | not read |",
                    "| a sentence introduced by Because or Since | reasons |",
                    "| multiple witnesses in one Take | witnesses |",
                    "| names in one proof Let that do not share one type or set, as `u, v ∈ V` do: write one "
                    "`Let` for each | binders |"):
            with self.subTest(row=row):
                self.assertIn(row + "\n", forms)

    def test_opt_outs_and_standings_are_data(self) -> None:
        clean = json.loads(self.invoke(0, "check", FIRST, "--json").stdout)
        self.assertEqual((clean["optOuts"], clean["standings"]), ([], []))
        cited = json.loads(self.invoke(0, "check", FORMS, "--json").stdout)
        identity = {"name": "Cited.Basics.theorem_1", "source": "Basics", "item": "Theorem 1",
                    "notion": False}
        self.assertEqual(cited["optOuts"], [])
        # The cited result rests on its own citation, as the theorem that uses it does.
        self.assertEqual(cited["standings"], [
            {"declaration": f"Forms.{name}", "cited": [identity], "conjectures": [], "conjecturesWithin": [],
             "provedCitations": [], "chunkTheorems": [], "externalChunkTheorems": []}
            for name in ("identity", "use_identity")])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "OptOut.lean"
            option = 'set_option arta.types "off"'
            waived = FIRST.read_text().replace("Theorem reflexive", f"{option}\n\nTheorem reflexive")
            line = waived[:waived.index(option)].count("\n") + 1
            opt_out = {"text": option, "span": {"line": line, "endLine": line}}
            for source, code, standings in ((waived, 0, []),
                                            (waived.replace(":= rfl", ":= True.intro"), 1, None)):
                with self.subTest(code=code):
                    path.write_text(source)
                    data = json.loads(self.invoke(code, "check", path, "--json").stdout)
                    self.assertEqual((data["optOuts"], data["standings"]), ([opt_out], standings))
                    self.assertIn(f"  opt-out, line {line}: {option}", data["qualifications"])
            # A limit is no opt-out, for at most it leaves a text without a verdict.
            path.write_text(waived.replace(option, "set_option arta.comparisonHeartbeats 30000"))
            data = json.loads(self.invoke(0, "check", path, "--json").stdout)
            self.assertEqual((data["summary"], data["optOuts"]), (clean["summary"], []))
            # A check that left some of the text unread cannot say what that text switches off. An axiom that
            # it has read is refused here, since no formula may set an option. Its option switches nothing off,
            # for no check reads a refused command.
            axioms = ("Definition Magma (magma)\n  A magma is a set M\n  such that\n    (first) ∀ x : M, x = x;\n"
                      f"    (second) {option} in ∀ x : M, x = x\n\n")
            structure = waived.replace(f"{option}\n\n", axioms)
            path.write_text(structure)
            data = json.loads(self.invoke(1, "check", path, "--json").stdout)
            self.assertEqual([reason["code"] for reason in data["reasons"]], ["setup"])
            self.assertEqual(data["optOuts"], [])
            for unread, source in (
                ("after a terminal command", waived.replace(option, f"#exit\n\n{option}")),
                ("at a syntax error", waived.replace(option, f"Theorem\n\n{option}")),
                ("after a missing import", f"import Absent\n{waived}"),
                ("with a control character", waived.replace("n = n", "n = \u202en")),
                ("after an axiom that does not parse", structure.replace("x = x;", "x = ;")),
            ):
                with self.subTest(unread=unread):
                    path.write_text(source)
                    data = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertIsNone(data["optOuts"])
            # A check that stopped cannot say that the file has none.
            path.write_text(waived.replace("Theorem reflexive",
                                           "set_option maxHeartbeats 1 in\nTheorem reflexive"))
            for target, code in ((path, 3), (Path(tmp) / "Absent.lean", 3)):
                with self.subTest(target=target.name):
                    data = json.loads(self.invoke(code, "check", target, "--json").stdout)
                    self.assertEqual((data["optOuts"], data["standings"]), (None, None))
        unknown = json.loads(self.invoke(2, "check", "absent", "--theorem", "Unknown", "--json").stdout)
        self.assertEqual((unknown["optOuts"], unknown["standings"]), (None, None))

    def test_a_proved_citation_names_the_theorem_that_proves_it(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Uses.lean"
            path.write_text("""import Corpus.Axler.Ch4

namespace Uses

theorem degree_unique {p : ℝ → ℝ} {m n : ℕ} (hm : Corpus.Axler.HasDegree p m)
    (hn : Corpus.Axler.HasDegree p n) : m = n := Corpus.Axler.hasDegree_unique hm hn

end Uses
""")
            data = json.loads(self.invoke(0, "check", path, "--not-a-book", "--json").stdout)
        self.assertEqual([(standing["declaration"], standing["cited"], standing["provedCitations"])
                          for standing in data["standings"]],
                         [("Uses.degree_unique", [], [
                             {"cited": {"name": "Cited.Axler2024.theorem_4_8", "source": "Axler2024",
                                        "item": "Theorem 4.8", "notion": False},
                              "provedBy": "Corpus.Axler.zeros_le_degree"}])])

    def test_citations_command_names_itself(self) -> None:
        result = self.invoke(0, "dev", "citations", "Corpus.Axler.Counterparts")
        self.assertTrue(result.stdout.startswith("arta-lean dev citations: Corpus.Axler.Counterparts,"),
                        result.stdout)
        self.assertTrue(result.stderr.splitlines()[-1].startswith("arta-lean dev citations: passes:"),
                        result.stderr)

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

    def test_a_side_condition_that_no_closer_decides(self) -> None:
        # What closes `1 ≤ n + 1` stops first: the check has not seen that the subtraction lacks its condition.
        proof = FIRST.read_text().replace("n = n", "(n + 1) - 1 = n + 1 - 1").replace(
            "Theorem reflexive", "set_option arta.junkValueHeartbeats 1\n\nTheorem reflexive")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Undecided.lean"
            path.write_text(proof)
            data = json.loads(self.invoke(3, "check", path, "--json").stdout)
            self.assertEqual((data["status"], data["scope"]), ("inconclusive", "no verdict"))
            [reason] = data["reasons"]
            self.assertEqual(reason["code"], "heartbeat-limit")
            for said in ("it needs `1 ≤ n + 1` (a - b = 0 when a < b), and the check cannot tell whether that is in scope",
                         "Use `set_option arta.junkValueHeartbeats <num>`", "State the condition, or acknowledge"):
                self.assertIn(said, reason["message"])
            # The limit is no opt-out, and what the text acknowledges needs no answer.
            self.invoke(0, "check", path, "--json", "--junk=report")
            path.write_text(proof.replace("Theorem reflexive", '@[junk_ok "both sides are the same"] Theorem reflexive'))
            accepted = json.loads(self.invoke(0, "check", path, "--json").stdout)
            self.assertNotIn("arta.junkValueHeartbeats", str(accepted["optOuts"]))
            # A closer that ends without a proof has decided.
            path.write_text(proof.replace("n + 1", "n").replace("arta.junkValueHeartbeats 1", "arta.junkValueHeartbeats 5000"))
            refused = json.loads(self.invoke(1, "check", path, "--json").stdout)
            self.assertIn("it needs `1 ≤ n`, which is not in scope", refused["reasons"][0]["message"])

    def test_a_search_of_leans_own_that_stops_gives_no_verdict(self) -> None:
        # Lean puts the limit into an error of another kind, "failed to synthesize", which is no "there is none". The
        # zero of `Wrap 300` is behind a search that stops: whether a division by it has a junk value, and whether it
        # is a degenerate witness, has no answer. That of `Wrap 3` is found, and both texts are refused.
        def source(size: int, theorem: str) -> str:
            return ("import ArtaReader\n\nnamespace Slow\n\n"
                    "abbrev inner : Nat → Nat → Nat\n  | _, 0 => 0\n  | k, n + 1 => inner k n\n\n"
                    "abbrev outer : Nat → Nat\n  | 0 => 0\n  | k + 1 => outer k + inner k 100\n\n"
                    "class Same (a b : Nat) : Prop\ninstance {a : Nat} : Same a a := ⟨⟩\n\n"
                    "structure Wrap (n : Nat) where\n  v : Nat\n\n"
                    "instance {n : Nat} : Div (Wrap n) := ⟨fun a _ => a⟩\n"
                    "instance {n : Nat} [Same (outer n) 0] : Zero (Wrap n) := ⟨⟨0⟩⟩\n\n"
                    f"arta_book\n\n{theorem.replace('SIZE', str(size))}\nend Slow\n")

        division = ("Theorem quotient\n  Let x ∈ Wrap SIZE\n  Then x / x = x / x\n"
                    "Proof\n  Then x / x = x / x, as desired\n    := rfl\n")
        witness = ("Theorem witness\n  ∃ w : Wrap SIZE, w = w\n"
                   "Proof\n  Take ⟨1⟩\n  Then (⟨1⟩ : Wrap SIZE) = ⟨1⟩, as desired\n    := rfl\n")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Slow.lean"
            for theorem, said in ((division, "junk"), (witness, "witness")):
                with self.subTest(said):
                    path.write_text(source(300, theorem))
                    data = json.loads(self.invoke(3, "check", path, "--json").stdout)
                    self.assertEqual((data["status"], data["scope"]), ("inconclusive", "no verdict"))
                    self.assertIn(data["reasons"][0]["code"], ("heartbeat-limit", "recursion-depth-limit"))
                    path.write_text(source(3, theorem))
                    refused = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertIn(said, refused["reasons"][0]["message"])

    def test_a_limit_excuses_no_unused_convention(self) -> None:
        # A convention that covers no junk value is refused in either mode. Where a closer stops at its limit, the check
        # cannot tell what a convention covers, so a text that lowers the limit must not pass.
        def coverage(conventions: str) -> str:
            return f"cannot tell whether the conventions it cites, {conventions}, cover a junk value here: "

        nonnegative = "  Let x ∈ ℝ\n  Suppose 0 ≤ x\n"
        logarithm, division = "Real.log x = Real.log x", "total real division"
        zero, negative = "total logarithm at zero", "total logarithm at a negative argument"
        both = f"{zero} and {negative}"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Unused.lean"

            def undecided(text: str, question: str, *flags: str) -> None:
                path.write_text(text.replace("arta_book\n", "arta_book\n\nset_option arta.junkValueHeartbeats 1\n"))
                data = json.loads(self.invoke(3, "check", path, "--json", *flags).stdout)
                self.assertEqual((data["status"], data["scope"]), ("inconclusive", "no verdict"))
                [reason] = data["reasons"]
                self.assertEqual(reason["code"], "heartbeat-limit")
                for said in (question, "Use `set_option arta.junkValueHeartbeats <num>`"):
                    self.assertIn(said, reason["message"])

            for case, (variables, conventions, claim, unused, question) in {
                "of another operation": ("  Let n ∈ Nat\n", division, "(n + 1) - 1 = n + 1 - 1", division,
                                         "it needs `1 ≤ n + 1` (a - b = 0 when a < b), and the check cannot tell "
                                         "whether that is in scope: "),
                "where the condition holds": ("  Let x ∈ ℝ\n  Suppose 0 < x\n", division,
                                              "1 / (x + 1) = 1 / (x + 1)", division, coverage(division)),
                "beside the one that covers it": (nonnegative, both, logarithm, negative, coverage(both)),
            }.items():
                text = on_the_reals(f"{variables}  Then, under {conventions}, {claim}", claim)
                path.write_text(text)
                refused = json.loads(self.invoke(1, "check", path, "--json", "--junk=report").stdout)
                self.assertEqual(refused["status"], "defective")
                self.assertIn(f'the convention "{unused}" it cites covers: remove', refused["reasons"][0]["message"])
                for flags in ([], ["--junk=report"]):
                    with self.subTest(case=case, flags=flags):
                        undecided(text, question, *flags)
            # The convention is used, and the acknowledgment of the junk value does not say so.
            with self.subTest(case="where the text acknowledges the junk value"):
                text = on_the_reals(f"{nonnegative}  Then, under {zero}, {logarithm}", logarithm).replace(
                    "Theorem reflexive", '@[junk_ok "both sides are the same"] Theorem reflexive')
                path.write_text(text)
                self.invoke(0, "check", path, "--json")
                undecided(text, coverage(zero))

    def test_a_condition_on_a_numeral_or_a_cast_has_an_answer(self) -> None:
        # One of the chunks' lemmas for `0 < c` unfolded the reals on every numeral and cast, and met its limit there.
        # So a forgotten condition was not named, and the convention for it did not help.
        zero_logarithm, zero_base = "total logarithm at zero", "total real power at a zero base"
        natural, exponent = "  Let n ∈ ℕ\n", "  Let y ∈ ℝ\n  Suppose y ≠ 0\n"
        lemmas = "Arta.Almanac.ElementaryFunctions"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Numbers.lean"
            for variables, claim, convention in (
                    (natural, "Real.log n = Real.log n", zero_logarithm),
                    (natural + exponent, "(n : ℝ) ^ y = (n : ℝ) ^ y", zero_base)):
                with self.subTest(claim):
                    path.write_text(on_the_reals(f"{variables}  Then {claim}", claim))
                    refused = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertIn("it needs `0 < ↑n`, which is not in scope", refused["reasons"][0]["message"])
                with self.subTest(claim, convention=convention):
                    path.write_text(on_the_reals(f"{variables}  Then, under {convention}, {claim}", claim))
                    self.invoke(0, "check", path, "--json")
            for statement, claim, proof in (
                    (f"  Under {zero_logarithm}, Real.log 0 = 0", "Real.log 0 = 0", f"{lemmas}.logarithm_of_zero"),
                    (f"{exponent}  Then, under {zero_base}, (0 : ℝ) ^ y = 0", "(0 : ℝ) ^ y = 0",
                     f"{lemmas}.real_power_of_zero y (‹y ≠ 0›)")):
                with self.subTest(claim):
                    path.write_text(on_the_reals(statement, claim, proof))
                    self.invoke(0, "check", path, "--json")

    def test_a_lemma_for_a_domain_looks_behind_a_definition(self) -> None:
        # Axler's lemmas for "p is a polynomial" are about the book's own field, which is ℝ only by a definition.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Operators.lean"
            for variables, function, code in (
                    ("", "(fun z : ℝ ↦ z ^ 2)", 0), ("", "(fun _ : ℝ ↦ (2 : ℝ))", 0),
                    ("", "(fun z : ℝ ↦ Real.exp z)", 1), ("  Let p : ℝ → ℝ\n", "p", 1)):
                with self.subTest(function):
                    claim = f"{function}(T) = {function}(T)"
                    path.write_text(
                        "import ArtaReader\nimport Corpus.Axler.Ch8A\n\nnamespace Operators\n\nopen Corpus.Axler\n\n"
                        "arta_book\n\nThroughout, we apply polynomial functions to operators\n\nTheorem same\n"
                        "  Let V be a vector space over ℝ\n  Let T be a linear map from V to V\n"
                        f"{variables}  Then {claim}\nProof\n  Then {claim}\n    := rfl\n\nend Operators\n")
                    record = json.loads(self.invoke(code, "check", path, "--json").stdout)
                    if code:
                        self.assertRegex(record["reasons"][0]["message"],
                                         "application domain: .* needs `PolynomialFunction .*`, which is not in scope")

    def test_a_lemma_gives_a_condition_only_as_the_text_has_it(self) -> None:
        # A domain with the same predicate makes no lemma look behind a definition for a division. Where the text cites
        # the convention for division by zero, the convention is used, though the lemma would give the condition too.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Shifted.lean"
            for setup in ("", SEPARATED):
                for reason, code in (("", 1), (", under total real division,", 0)):
                    with self.subTest(setup=setup, reason=reason):
                        path.write_text(shifted_quotient(setup, reason))
                        record = json.loads(self.invoke(code, "check", path, "--json").stdout)
                        if code:
                            self.assertIn(SHIFTED_CONDITION, record["reasons"][0]["message"])

    def test_an_acknowledged_junk_value_excuses_no_other(self) -> None:
        # The same quotient in two places, and the text says of one that its junk value is meant.
        quotient, meant = "1 / x", 'junk_ok "it is meant" (1 / x)'
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Pairs.lean"
            for first, second, code in ((meant, quotient, 1), (quotient, meant, 1), (meant, meant, 0)):
                with self.subTest(first=first, second=second):
                    path.write_text("import ArtaReader\n\nnamespace Pairs\n\narta_book\n\nDefinition quotients\n"
                                    f"  Let x ∈ Nat\n  Define quotients x = ({first}, {second})\n\nend Pairs\n")
                    record = json.loads(self.invoke(code, "check", path, "--json").stdout)
                    if code:
                        self.assertIn("it needs `x ≠ 0`, which is not in scope", record["reasons"][0]["message"])

    def test_no_instance_is_too_large_for_the_junk_value_check(self) -> None:
        # Lean passes over an instance of 128 parts or more, and says so nowhere. The zero of `Wrap n` has 2 ^ (n + 1).
        claim = "x / x = x / x"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Size.lean"
            for size in (5, 7, 62, 124):
                with self.subTest(size=size):
                    path.write_text(
                        "import ArtaReader\n\nnamespace Size\n\nclass Ready (n : Nat) : Prop\ninstance : Ready 0 := ⟨⟩\n"
                        "instance {n : Nat} [Ready n] [Ready n] : Ready (n + 1) := ⟨⟩\n\n"
                        "structure Wrap (n : Nat) where\n  v : Nat\n\n"
                        "instance {n : Nat} : Div (Wrap n) := ⟨fun a _ => a⟩\n"
                        "instance {n : Nat} [Ready n] : Zero (Wrap n) := ⟨⟨0⟩⟩\n\n"
                        f"arta_book\n\nTheorem quotient\n  Let x ∈ Wrap {size}\n  Then {claim}\n"
                        f"Proof\n  Then {claim}, as desired\n    := rfl\n\nend Size\n")
                    refused = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertIn("it needs `x ≠ 0`, which is not in scope", refused["reasons"][0]["message"])

    def test_the_rule_of_a_case_that_a_replay_reads_again(self) -> None:
        # `succ` in `Case succ j` says which rule the case is for, whatever else has that name where the text says
        # `As in (A)`. In a formula of the case the word would mean that other thing there.
        def text(noted: str) -> str:
            return ("import ArtaReader\nimport ArtaReader.Almanac.LeanLibrary.Nat\n\nnamespace Replayed\n\nopen Nat\n\n"
                    "arta_book\n\nTheorem twice\n  Let k, m, n ∈ ℕ\n  Then (m = m) ∧ (n = n)\nProof\n"
                    "  (A) We claim that m = m\n    We consider the cases of k\n"
                    "    Case zero\n      Then m = m, as desired\n        := rfl\n"
                    f"    Case succ j\n      Note {noted}\n        := rfl\n"
                    "      Then m = m, as desired\n        := congrArg (fun _ ↦ m) this\n"
                    "  Define succ = 1\n  As in (A), n = n\n"
                    "  Thus (m = m) ∧ (n = n), as desired\n    := ⟨‹m = m›, this⟩\n\nend Replayed\n")

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Replayed.lean"
            path.write_text(text("Nat.succ j = j + 1"))
            self.invoke(0, "check", path, "--json")
            path.write_text(text("succ = succ"))
            self.assertIn("`succ` means another thing where a replay reads it again",
                          str(json.loads(self.invoke(1, "check", path, "--json").stdout)["reasons"]))

    def test_application_domain_walk_exhaustion_in_frontend(self) -> None:
        proof = replace_heading_line(FIRST.read_text().replace("arta_book", """private def PositiveArgument (n : Nat) : Prop := 0 < n

@[application_domain PositiveArgument [0]]
private def restricted (n : Nat) : Nat := n

arta_book"""), "  Let n ∈ Nat\n  Then n = n\n",
            "  Let n ∈ Nat\n  Suppose 0 < n\n  Then restricted n = restricted n\n")
        self.assertEqual(proof.count("  Then n = n\n"), 1)
        proof = proof.replace("  Then n = n\n", "  Then restricted n = restricted n\n")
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

    def test_certify_refuses_a_missing_reason(self) -> None:
        # Where a text leaves out a reason and a draft supplies it, the proof is whole and only the
        # text shows the gap. Each of these is certified as it stands, and refused without its reason:
        # a split by the certificate, which compares the two formulas, and the others at their line. No certificate
        # covers a proof of termination, so that text is refused with its reason too, but only without it at its line.
        for gap, definition, theorem, reason, refusal, whole in (
            ("a definition hides the negation", "def Nonzero (n : Nat) : Prop := n ≠ 0", """Theorem zero_or_not
  Let n ∈ Nat
  Then n = 0 ∨ n ≠ 0
Proof
  We consider the cases n = 0 and Nonzero n
    := Classical.em (n = 0)
  Case n = 0
    Then n = 0 ∨ n ≠ 0, as desired
      := Or.inl this
  Case Nonzero n
    Then n = 0 ∨ n ≠ 0, as desired
      := Or.inr this
""", "Classical.em (n = 0)", "refused at claims: claim 1: (conv): ", 0),
            ("a definition hides the equation", "def Twice (a b : Nat) : Prop := b = 2 ⋅ a", """Theorem twice
  Let a, b ∈ Nat
  Suppose Twice a b
  Then b + b = 2 ⋅ a + 2 ⋅ a
Proof
  Substituting 2 ⋅ a for b
    := ‹Twice a b›
  Then 2 ⋅ a + 2 ⋅ a = 2 ⋅ a + 2 ⋅ a, as desired
    := rfl
""", "‹Twice a b›", "Text.lean: line {line}: this obligation is not justified", 0),
            ("a statement notes a fact", "", """Theorem noted
  Let n ∈ Nat
  Note that 0 < n + 1
    := Nat.succ_pos n
  Then n + 0 = n
Proof
  Then n + 0 = n, as desired
    := rfl
""", "Nat.succ_pos n", "Text.lean: line {line}: sentence has no justification", 0),
            ("a definition proves that its recursion ends", "", """Definition halvings
  Define halvings by halvings 0 = 0, halvings (n + 1) = halvings ((n + 1) / 2) + 1
Proof of termination
  Then (n + 1) / 2 < n + 1, as desired
    := by omega
""", "by omega", "Text.lean: line {line}: sentence has no justification", 1),
        ):
            with self.subTest(gap), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp).resolve() / "Text.lean"
                drafts = path.with_suffix(".json")
                text = (f'import ArtaReader\n\nnamespace Probe\n\n{definition}\n'
                        f'set_option arta.draftCandidates "{drafts}"\n\n{theorem}\nend Probe\n')
                before, after = text.split(f"    := {reason}\n")
                line = before.count("\n")
                drafts.write_text(json.dumps({str(path): {f"{line}:2": [f"exact {reason}"]}}))
                path.write_text(text)
                self.assertNotIn(refusal.format(line=line), self.invoke(whole, "dev", "certify", path, "--not-a-book").stderr)
                path.write_text(before + after)
                result = self.invoke(1, "dev", "certify", path, "--not-a-book")
                self.assertIn(refusal.format(line=line), result.stderr)

    def test_the_advice_on_a_recursion_that_lean_does_not_see_end_is_accepted(self) -> None:
        # `check` accepts no proof of termination, so the message advises a recursion that needs none.
        def text(equations: str, proof: str = "") -> str:
            return f"""import ArtaReader
import ArtaReader.Almanac.IntegerArithmetic

namespace Probe

Definition steps
  Define steps by {equations}
{proof}
Theorem same
  0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

end Probe
"""
        euclid = "steps m 0 = m, steps m (n + 1) = steps (n + 1) (m % (n + 1))"
        halves = "steps 0 = 0, steps (n + 1) = steps ((n + 1) / 2) + 1"
        proof = "Proof of termination\n  Then (n + 1) / 2 < n + 1, as desired\n    := by omega\n"
        advice = "Define the function by one that Lean sees end: each call takes a part of its argument"
        for source, status, said in ((text(euclid), 1, "Lean does not see that this recursion ends. "),
                                     (text(halves, proof), 1, "`check` accepts no proof that a recursion ends. "),
                                     (text("steps 0 = 0, steps (n + 1) = steps n + 1"), 0, "")):
            with self.subTest(said or "the advice taken"), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp).resolve() / "Text.lean"
                path.write_text(source)
                result = self.invoke(status, "check", "--not-a-book", path)
                self.assertIn(said, result.stdout)
                self.assertEqual(advice in result.stdout, status == 1)
                self.assertNotIn("write `Proof of termination`", result.stdout)
                self.assertNotIn("not recursive", result.stdout)

    def test_certify_refuses_another_universe_level(self) -> None:
        # A split has the universe levels that its two formulas write between them: it certifies
        # whichever of them writes the theorem's level, or neither, and with another level in either
        # its cases no longer prove the theorem. (That the certificate compares the levels by
        # itself, whatever the reader does, is a control of ArtaReader.CaseWordingControls.)
        def theorem(name: str, first: str, second: str) -> str:
            return f"""Theorem {name}
  Nonempty PUnit.{{1}} ∨ ¬ Nonempty PUnit.{{1}}
Proof
  We consider the cases Nonempty PUnit{first} and ¬ Nonempty PUnit{second}
  Case Nonempty PUnit
    Then Nonempty PUnit.{{1}} ∨ ¬ Nonempty PUnit.{{1}}, as desired
      := Or.inl this
  Case ¬ Nonempty PUnit
    Then Nonempty PUnit.{{1}} ∨ ¬ Nonempty PUnit.{{1}}, as desired
      := Or.inr this
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / "Text.lean"
            def certify(expected: int, *theorems: str) -> subprocess.CompletedProcess[str]:
                path.write_text("\n".join(["import ArtaReader\n\nnamespace Probe\n", *theorems, "end Probe\n"]))
                return self.invoke(expected, "dev", "certify", path, "--not-a-book")
            accepted = certify(0, theorem("neither", "", ""), theorem("the_first", ".{1}", ""),
                               theorem("the_second", "", ".{1}"), theorem("both", ".{1}", ".{1}"))
            self.assertIn("4 ArtaReader proofs: 4 checked", accepted.stderr + accepted.stdout)
            for levels in ((".{2}", ""), ("", ".{2}")):
                with self.subTest(levels=levels):
                    refused = certify(1, theorem("another", *levels))
                    self.assertIn("Nonempty.{2} PUnit", refused.stderr + refused.stdout)

    def test_certify_calls_an_unnamed_value_by_the_reader_s_letter(self) -> None:
        # The reader calls the value of x + 0 by the first of its letters that is free: m where n has a meaning,
        # and beside aₙ, which has n below the line.
        def theorem(name: str, other: str, value: str) -> str:
            return f"""Theorem {name}
  Let f : ℕ → ℕ and x, {other} ∈ ℕ
  Suppose f 0 = 0
  Suppose ∀ j : ℕ, f (j + 1) = f j
  Then f (x + 0) = 0
Proof
  We use strong induction on x + 0
  We consider the cases {value} = 0 and 0 < {value}
    := Nat.eq_zero_or_pos {value}
  Case {value} = 0
    Then f (x + 0) = 0, as desired
      := by rw [‹x + 0 = {value}›, ‹{value} = 0›]; exact ‹f 0 = 0›
  Case 0 < {value}
    By the induction hypothesis, f ({value} - 1 + 0) = 0
      := ih ({value} - 1) (by omega) ({value} - 1) rfl
    Hence f (x + 0) = 0, as desired
      := by
        rw [‹x + 0 = {value}›, show {value} = {value} - 1 + 1 by omega, ‹∀ j : ℕ, f (j + 1) = f j›]
        exact ‹f ({value} - 1 + 0) = 0›
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / "Text.lean"
            path.write_text("\n".join([
                "import ArtaReader\nimport ArtaReader.Almanac.Naturals\n\nnamespace Probe\n",
                theorem("free", "y", "n"), theorem("taken", "n", "m"), theorem("below_the_line", "aₙ", "m"),
                "end Probe\n"]))
            result = self.invoke(0, "dev", "certify", path, "--not-a-book")
            self.assertIn("3 ArtaReader proofs: 3 checked", result.stderr + result.stdout)

    def test_certify_reads_a_decimal_that_two_results_have_as_their_number(self) -> None:
        # The certificate reads the numbers of a proof's formulas too, and there 1.1 is no citation: a number that
        # two results have is refused only where the text cites it (ArtaReader.NameControls, `sharedNumber`).
        def result(namespace: str, value: int) -> str:
            return f"""namespace {namespace}

Theorem 1.1 result
  ∃ k : Nat, k = {value}
Proof
  Take {value}
  Then ({value} : Nat) = {value}
    := rfl

end {namespace}
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / "Text.lean"
            path.write_text("\n".join([
                "import ArtaReader\n", result("One", 1), result("Two", 2), """namespace Three

open One Two

Theorem 1.2 decimal
  (1.1 : Rat) = 1.1
Proof
  Then (1.1 : Rat) = 1.1, as desired
    := rfl

end Three
"""]))
            certified = self.invoke(0, "dev", "certify", path, "--not-a-book")
            self.assertIn("3 ArtaReader proofs: 3 checked", certified.stderr + certified.stdout)

    def test_starters(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cwd = Path(tmp)
            name = "My proof α.lean"
            path = cwd / name
            self.invoke(1, "new", name, "--theorem", "Unknown", cwd=cwd)
            self.assertFalse(path.exists())
            self.invoke(0, "new", name, cwd=cwd)
            self.assertEqual(path.read_bytes(), FIRST.read_bytes())
            self.assertIn(f"{name}: destination already exists",
                          self.invoke(1, "new", name, "--theorem", TARGET, cwd=cwd).stderr)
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
                # A manuscript's grammar has no opt-out, and its check reports no standing.
                self.assertEqual(data["optOuts"], [])
                self.assertEqual(data["standings"] is None, mode == "M" or status != "accepted")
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
            for code, source, line in (
                ("spelling", replace_heading_line(FORMS.read_text(), "  Then a = a ∧ b = b\n",
                                                  "  Then a = a /\\ b = b\n"), 33),
                ("setup", FIRST.read_text().replace("arta_book", "arta_book\n#eval 1"), 6),
                # `arta_book` itself stops at this one, so that a build does too.
                ("setup", FIRST.read_text().replace("arta_book", "#eval 1\narta_book"), 5),
            ):
                with self.subTest(code=code):
                    path.write_text(source)
                    data = json.loads(self.invoke(1, "check", path, "--json").stdout)
                    self.assertEqual(data["status"], "defective")
                    self.assertEqual([r["code"] for r in data["reasons"]], [code])
                    self.assertEqual(data["scope"], "book")
                    self.assertEqual(data["stages"], FRONTEND_FAILURE)
                    reason = data["reasons"][0]
                    self.assertEqual(reason["span"], {"line": line, "endLine": line})
                    self.assertEqual(data["summary"], "1 error")
                    text = self.invoke(1, "check", path).stdout
                    self.assertIn("defective — 1 error", text)
                    self.assertEqual(text.count(reason["message"]), 1)

    def test_only_a_strict_finding_has_the_prose_code(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Draft.lean"
            draft = DRAFT.read_text()
            for code, source, message in (
                ("prose", draft.replace("  Then n = n\nProof\n  Then n = n, as desired\n    := rfl",
                                        "  Suppose n = n, and call this h\n  Then n = n\nProof\n"
                                        "  By h, n = n, as desired\n    := h"),
                 "prose: label in a theorem statement"),
                ("frontend", f'{draft}\nrun_cmd Lean.logError "prose: an error of the file\'s own"\n',
                 "prose: an error of the file's own"),
            ):
                with self.subTest(code=code):
                    path.write_text(source)
                    data = json.loads(self.invoke(1, "check", path, "--not-a-book", "--prose-strict", "--json").stdout)
                    self.assertEqual([reason["code"] for reason in data["reasons"]], [code])
                    self.assertTrue(data["reasons"][0]["message"].startswith(message), data["reasons"])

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
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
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
                self.assertEqual(record["unanswered"], limit)
                self.assertFalse(record["unsupported"])

    def test_a_heading_reader_that_ends_is_no_defect_of_the_manuscript(self) -> None:
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
        entry = check_release.theorem_entry("zero_smul")
        proof = ROOT / "manuscripts" / entry.example.name / "proof.arta.lean"
        with tempfile.TemporaryDirectory() as tmp:
            fake_sysroot = Path(tmp).resolve()
            # The real reader, until it gets the manuscript's own text.
            self._make_lean_wrapper(sysroot, fake_sysroot, READER_WRAPPER + (
                "reader = subprocess.Popen([real_lean, *lean_args], text=True,\n"
                "                          stdin=subprocess.PIPE, stdout=subprocess.PIPE)\n"
                "for question in sys.stdin:\n"
                "    if '\"parsePrefix\"' in question:\n"
                "        os.kill(os.getpid(), signal.SIGKILL)\n"
                "    reader.stdin.write(question)\n"
                "    reader.stdin.flush()\n"
                "    print(reader.stdout.readline(), end='', flush=True)\n"))
            environment = {**check_release.release_environment(), "LEAN_SYSROOT": str(fake_sysroot)}
            with patch.object(check_release, "release_environment", lambda: environment):
                record = check_release.check_manuscript(sysroot, proof, entry)
        self.assertEqual(record["stage"], "parse")
        self.assertIn(f"before it answered, the heading reader of {entry.module} ended with status 137, possibly signal 9",
                      record["error"])
        # `test_without_git` has what `check` makes of such a record.
        self.assertEqual(record["unanswered"], "fault")

    def test_the_error_says_which_heading_reader_ended_and_how(self) -> None:
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())

        def asked_after(end: str) -> list[str]:
            """What two questions to a reader say that has answered for its module and its theorem, and then ends."""
            with tempfile.TemporaryDirectory() as tmp:
                run = Path(tmp).resolve()
                (run / "sysroot").mkdir()
                self._make_lean_wrapper(sysroot, run / "sysroot", READER_WRAPPER + (
                    "for answer in ([], None):\n"
                    "    sys.stdin.readline()\n"
                    "    print(json.dumps({'read': {'value': answer}}), flush=True)\n" + end))
                (run / "Asked.lean").write_text(
                    "import ArtaCore.Input.DeclarationContext\n"
                    "import Corpus.Axler.Ch1B\n\n"
                    "open Lean Elab Command\n\n"
                    "run_cmd liftTermElabM do\n"
                    "  let closure ← ArtaCore.Input.Parser.theoremClosure ``Corpus.Axler.zero_smul\n"
                    # A reader that ends by itself has done so by the time of the question.
                    "  IO.sleep 1000\n"
                    "  let mut said := #[]\n"
                    "  for _ in [0:2] do\n"
                    "    try discard closure.standing\n"
                    "    catch error => said := said.push (← error.toMessageData.toString)\n"
                    '  IO.FS.writeFile "said" ("\\n".intercalate said.toList)\n')
                result = processes.run(
                    [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false", "Asked.lean"], cwd=run,
                    env={**check_release.release_environment(), "LEAN_SYSROOT": str(run / "sysroot")},
                    capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return (run / "said").read_text().splitlines()

        ends = {
            "": "ended with exit status 0",
            "sys.stdin.readline()\nsys.exit(3)\n": "ended with exit status 3",
            "sys.stdin.readline()\nos.kill(os.getpid(), signal.SIGKILL)\n": "ended with status 137, possibly signal 9",
        }
        with processes.command_pool(len(ends)) as pool:
            for end, said in zip(ends, pool.map(asked_after, ends)):
                with self.subTest(end=end):
                    self.assertEqual(said, [f"before it answered, the heading reader of Corpus.Axler.Ch1B {ends[end]}",
                                            "the heading reader of Corpus.Axler.Ch1B has been closed"])

    def test_the_error_says_how_the_check_of_a_build_ended(self) -> None:
        """The system can end the process of a check that runs out of memory, which then says nothing itself."""
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
        input_of = "heading closure: Corpus.Axler.Ch1B's source cannot be shown to be the compiled input: "

        def said_after(end: str) -> str:
            with tempfile.TemporaryDirectory() as tmp:
                run = Path(tmp).resolve()
                (run / "sysroot").mkdir()
                self._make_lean_wrapper(sysroot, run / "sysroot", BUILD_CHECK_WRAPPER + end)
                (run / "Asked.lean").write_text(
                    "import ArtaCore.Input.DeclarationContext\n"
                    "import Corpus.Axler.Ch1B\n\n"
                    "open Lean Elab Command\n\n"
                    "run_cmd liftTermElabM do\n"
                    "  try discard <| ArtaCore.Input.Parser.theoremClosure ``Corpus.Axler.zero_smul\n"
                    '  catch error => IO.FS.writeFile "said" (← error.toMessageData.toString)\n')
                result = processes.run(
                    [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false", "Asked.lean"], cwd=run,
                    env={**check_release.release_environment(), "LEAN_SYSROOT": str(run / "sysroot")},
                    capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return (run / "said").read_text()

        ends = {
            "os.kill(os.getpid(), signal.SIGKILL)\n":
                "the process that checks the build of Corpus.Axler.Ch1B ended with status 137, possibly signal 9",
            "print('half a line', flush=True)\nos.kill(os.getpid(), signal.SIGKILL)\n":
                "the process that checks the build of Corpus.Axler.Ch1B ended with status 137, possibly signal 9: half a line",
            # A process can also end so by itself, and its status does not tell which of the two it was.
            "sys.exit(137)\n":
                "the process that checks the build of Corpus.Axler.Ch1B ended with status 137, possibly signal 9",
            "sys.exit(5)\n": "the process that checks the build of Corpus.Axler.Ch1B ended with exit status 5",
            "sys.exit('the olean differs')\n": "the olean differs",
        }
        with processes.command_pool(len(ends)) as pool:
            for end, said in zip(ends, pool.map(said_after, ends)):
                with self.subTest(end=end):
                    self.assertEqual(said, input_of + ends[end])

    def test_published_driver_checks_one_proof_and_refuses_unregistered_keys(self) -> None:
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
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
                result = processes.run(
                    [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                     "-DmaxHeartbeats=1000000", driver],
                    cwd=run, env=check_release.release_environment(),
                    capture_output=True, text=True,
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
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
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
                '  IO.FS.writeFile "cleanup-part" message\n'
                '  IO.FS.rename "cleanup-part" "cleanup-done"\n'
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
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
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
            result = processes.run(
                [sysroot / "bin/lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "-DmaxHeartbeats=1000000", driver],
                cwd=tmp_path, env=env, capture_output=True, text=True,
            )
            self.assertNotEqual(result.returncode, 0, "closeModuleReaders swallowed non-zero reader exit")
            self.assertIn("42", result.stdout + result.stderr)

    def test_failed_script_removal_reaps_started_reader_before_driver_exit(self) -> None:
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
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
                '  IO.FS.writeFile "cleanup-part" message\n'
                '  IO.FS.rename "cleanup-part" "cleanup-done"\n'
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
        sysroot = Path(processes.output(["lean", "--print-prefix"], cwd=ROOT).strip())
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
                '  IO.FS.writeFile "cleanup-part" (closeError.getD "")\n'
                '  IO.FS.rename "cleanup-part" "cleanup-done"\n'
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
        heed_signals(self)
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
                for rel in OPERATION_FILES:
                    dst = tree / rel
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / rel, dst)
                sysroot = tmp_path / "sysroot"
                (tree / "ArtaCore/Input").mkdir(parents=True, exist_ok=True)
                (tree / "ArtaCore/Input/check_corpus.py").write_text(stand_in_corpus(sysroot))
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
            for path in (*OPERATION_FILES, "ArtaCore/Input/check_corpus.py"):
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
            # `doctor` goes on past Git: this copy has no renderer either, and it says so.
            doctor = self.invoke(1, "doctor", tool=tool).stderr
            for lacks in ("Git", "Temml"):
                self.assertIn(lacks, doctor)
            self.assertNotIn("Traceback", doctor)
            # A run watches its checker by this number, and ends with it (`scripts.test_installed`).
            (root / "scripts/installed.py").write_text(
                f"import os, sys\nsys.exit(f\"named {{os.environ.get({CHECKER_PID!r}) == str(os.getppid())}}\")\n")
            data = json.loads(self.invoke(3, "check", PROOF, "--theorem", TARGET, "--json", tool=tool).stdout)
            self.assertIn("named True", data["reasons"][0]["message"])
            (root / "scripts/installed.py").write_text("raise SystemExit(1)\n")
            data = json.loads(self.invoke(3, "check", PROOF, "--theorem", TARGET, "--json", tool=tool).stdout)
            self.assertEqual(data["status"], "inconclusive")
            self.assertEqual(data["reasons"][0]["code"], "check-unavailable")
            self.assertIn("exited 1", data["reasons"][0]["message"])
            kernel_failed = {**INDEXED, "kernel": "failed", "independent core check": "unreached",
                             "surface check": "unreached"}
            startup = {**dict.fromkeys([*INDEXED, "interface"], "unreached"), "selection": "passed"}
            for stage, why, code, stages in (
                ("kernel", "timeout", "timeout", kernel_failed),
                ("kernel", "heartbeats", "heartbeat-limit", kernel_failed),
                ("kernel", "recursionDepth", "recursion-depth-limit", kernel_failed),
                ("kernel", "memory", "memory-limit", kernel_failed),
                ("kernel", "unknownStep", "unknown-step", kernel_failed),
                ("parse", "fault", "check-unavailable", PARSE_FAILURE),
                ("startup", "timeout", "timeout", startup),
                ("startup", "fault", "check-unavailable", startup),
                ("startup", None, "check-unavailable", startup),
            ):
                with self.subTest(stage=stage, why=why):
                    worker_result = json.dumps({"error": "incomplete check", "unanswered": why, "span": None,
                                                "stage": stage, "target": TARGET, "unsupported": False})
                    (root / "scripts/installed.py").write_text(f"print({worker_result!r})\n")
                    data = json.loads(self.invoke(3, "check", PROOF, "--theorem", TARGET, "--json", tool=tool).stdout)
                    self.assertEqual(data["status"], "inconclusive")
                    self.assertEqual(data["scope"], "no verdict")
                    expected = stages if code in WITHOUT_A_STAGE else {**stages, code: "failed"}
                    self.assertEqual(data["stages"], expected)
                    self.assertEqual(data["reasons"][0]["code"], code)


class BookCommands(NamedFilesWorkspace):
    """The tools of `dev` for a book, in a Lake project of its own, which holds three books of two chapters.

    `Sample` proves its 1.1 by the 2.1 that it cites from itself, and `Ahead` by the library's version
    of 2.1, which only the later chapter names. `Renamed` is `Sample` with a name for that version that the
    library does not have. `Unsettled` holds the modules of one test."""

    libraries = "".join(library(name, ".", name) for name in ("Sample", "Ahead", "Renamed", "Unsettled"))
    warning = "Arta Lean is for cooperative authors."

    @classmethod
    def setUpClass(cls) -> None:
        require_fresh_build()
        super().setUpClass()
        for name, proof, counterpart in (("Sample", "Deferred.late n", "Nat.add_zero"),
                                         ("Ahead", "Nat.add_zero n", "Nat.add_zero"),
                                         ("Renamed", "Deferred.late n", "Nat.plus_zero")):
            for module, source in two_chapter_book(name, proof, counterpart).items():
                cls.write(".", module, source)
        built = cls.run_in_project("lake", "build", "Sample", "Ahead", "Renamed")
        if built.returncode != 0:
            raise AssertionError(f"the books do not build:\n{built.stdout}\n{built.stderr}")

    def test_citations_read_the_whole_book(self) -> None:
        for args, code, phrase in (
            (["Sample"], 0, "arta-lean dev citations: passes: 1 in-book citation discharged"),
            (["Sample", "Sample.First"], 1, "Cited.Sample.theorem_2_1 (Sample, Theorem 2.1) is cited in the book"),
            # A mistyped prefix selects nothing, and nothing is not a book that passes.
            (["Sample", "Sampel"], 1, "error: no imported module has a name that begins with Sampel"),
            # Every citation of this book is proved. Its order is still wrong.
            (["Ahead"], 1, "error: 1.1 `Ahead.early` reaches `Nat.add_zero`, the library's version of 2.1"),
            # A name that nothing has holds no proof to the order.
            (["Renamed"], 1, "error: `Nat.plus_zero` is declared as a counterpart, and nothing that the book imports"),
            (["Absent"], 1, "Absent"),
        ):
            for entry, result in self.entry_points("dev", "citations", *args).items():
                with self.subTest(args=args, entry=entry):
                    self.assertEqual(result.returncode, code, result.stderr + result.stdout)
                    self.assertIn(self.warning, result.stderr)
                    self.assertIn(phrase, result.stderr)
                    if args == ["Ahead"]:
                        self.assertIn("  Cited.Ahead.theorem_2_1 (Ahead, Theorem 2.1): proved by ", result.stdout)
                        self.assertTrue(result.stderr.rstrip().endswith("fails: 1 error"), result.stderr)
        # The check of a chapter cannot see what a later one says of the library.
        self.assertEqual(self.record(0, self.ws_dir / "Ahead/First.lean")["status"], "accepted")

    def certify(self, code: int, path: Path, *flags: str) -> tuple[list[dict[str, object]], str]:
        """The objects on stdout of `dev certify --json`, which must exit `code`, and its stderr."""
        result = self.run_in_project(str(TOOL), "dev", "certify", "--json", *flags, str(path))
        self.assertEqual(result.returncode, code, result.stderr + result.stdout)
        self.assertIn(self.warning, result.stderr)
        return [json.loads(line) for line in result.stdout.splitlines()], result.stderr

    def test_certify_reports_apart_from_the_file(self) -> None:
        source = FORMS.read_text()
        second, third = "Theorem use_identity", "Theorem zero_or_positive"
        # Lean turns what `#eval` prints into a message. What a definition's tactic prints, it leaves alone,
        # and so what a process or a thread prints that the tactic starts.
        noise = ("def noisy : True := by\n"
                 "  run_tac IO.println \"printed by a tactic\"\n"
                 "  run_tac IO.print \"printed without a line end\"\n"
                 "  run_tac discard <| (← IO.Process.spawn { cmd := \"echo\", args := #[\"{}\"] }).wait\n"
                 "  run_tac discard <| IO.wait (← IO.asTask (IO.println \"[]\"))\n"
                 "  trivial\n"
                 "#check noisy\n\n")
        path = self.write("Certified", "Noise",
                          source[:source.index(third)].replace(second, noise + second) + "end Forms\n")
        records, stderr = self.certify(0, path)
        # The result cited above the theorem states something and proves nothing, so it has no verdict.
        self.assertEqual([record["kind"] for record in records], ["theorem", "summary"])
        theorem, summary = records
        self.assertLessEqual(THEOREM_FIELDS, set(theorem))
        self.assertEqual(set(summary), SUMMARY_FIELDS)
        self.assertEqual((theorem["name"], theorem["stage"], theorem["validator"]),
                         ("Forms.use_identity", "checked", "accepted"))
        self.assertEqual((summary["schema"], summary["status"], summary["proofs"], summary["error_count"],
                          summary["stages"]), (2, "accepted", 1, 0, {"checked": 1}))
        self.assertEqual({theorem["file"], summary["file"]}, {str(path)})
        checked = self.run_in_project(str(TOOL), "check", "--json", str(path))
        self.assertEqual(json.loads(checked.stdout)["target"], str(path))
        for printed in ("printed by a tactic\n", "printed without a line end", "{}\n", "[]\n"):
            self.assertIn(printed, stderr)
            self.assertIn(printed, checked.stderr)
        for entry, result in self.entry_points("dev", "certify", str(path)).items():
            with self.subTest(entry=entry):
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                self.assertRegex(result.stdout, r"\A  Forms\.use_identity: checked \(.*\)\n\Z")
        explained = self.run_in_project(str(TOOL), "dev", "certify", "--explain", "use_identity", str(path))
        self.assertEqual(explained.returncode, 0, explained.stderr + explained.stdout)
        self.assertRegex(explained.stdout, r"\A  Forms\.use_identity: checked \(.*\)\n(    .+\n)+\Z")

    def test_the_junk_sweep_stops_where_a_check_would(self) -> None:
        # The sweep reads built modules under Lean's own options, so no text can lower its limits. But no closer finds
        # out whether `m` is at most a sum of so many terms before Lean's limit on recursion.
        many = "n" + " + 1" * 300
        deep = f"set_option maxRecDepth 100000 in\n{{}}def {{}} (m n : ℕ) : ℕ := ({many}) - m\n"
        head = "import ArtaReader\nimport ArtaReader.Almanac.Reals\n"
        self.module(".", "Unsettled.Plain", head + "\n" + deep.format("", "Unsettled.plain"))
        self.module(".", "Unsettled.Citing", head + "\n" + deep.format(
            '@[junk_convention "total real division"]\n', "Unsettled.citing"))
        self.module(".", "Unsettled.Observed", head + "import Unsettled.Plain\n\n"
                    "def Unsettled.observed (n : ℕ) : ℕ := n - 1\n")
        for args, code, phrases in (
            (["Unsettled.Plain"], 3, ("the check cannot tell whether that is in scope", "maximum recursion depth",
                                      "1 declarations under Unsettled.Plain, 0 findings, 1 undecided")),
            # The report lists a junk value either way, but a convention may be one that covers nothing.
            (["--junk=report", "Unsettled.Plain"], 0, ("0 findings, 1 undecided",)),
            (["--junk=report", "Unsettled.Citing"], 3, ("0 findings, 1 undecided",)),
            # An observed defect decides before a stop.
            (["Unsettled.Observed", "Unsettled"], 1, ("1 findings, 1 undecided",)),
        ):
            with self.subTest(args=args):
                result = self.run_in_project(str(TOOL), "dev", "junk", *args)
                self.assertEqual(result.returncode, code, result.stderr + result.stdout)
                for phrase in phrases:
                    self.assertIn(phrase, result.stderr)

    def test_a_domain_of_another_module_makes_no_lemma_look_further(self) -> None:
        claim = "separated n 1 = separated n 1"
        self.module(".", "Unsettled.Separated",
                    f"import ArtaReader\n\nnamespace Unsettled\n\n{SEPARATED}arta_book\n\nTheorem same_sum\n"
                    f"  Let n ∈ Nat\n  Suppose n ≠ 1\n  Then {claim}\nProof\n  Then {claim}\n    := rfl\n\nend Unsettled\n")
        for name, imports in (("Alone", ""), ("Importing", "import Unsettled.Separated\n")):
            with self.subTest(name):
                record = self.record(1, self.write("Unsettled", name, shifted_quotient(imports=imports)))
                self.assertIn(SHIFTED_CONDITION, str(record["reasons"]))

    def test_a_name_that_selects_nothing_is_an_error(self) -> None:
        for args, code, phrase in (
            (["junk", "Sample"], 0, "declarations under Sample, 0 findings"),
            (["junk", "Sample", "Sampel"], 1, "no imported module has a name that begins with Sampel"),
            (["junk", "--junk=report", "Sample", "Sampel"], 1, "no imported module has a name"),
        ):
            with self.subTest(args=args):
                result = self.run_in_project(str(TOOL), "dev", *args)
                self.assertEqual(result.returncode, code, result.stderr + result.stdout)
                self.assertIn(phrase, result.stderr)
        path = self.write("Certified", "Named", FIRST.read_text())
        for name, code in (("reflexive", 0), ("FirstBook.reflexive", 0), ("reflexiv", 1), ("lexive", 1)):
            with self.subTest(explain=name):
                (theorem, summary), stderr = self.certify(code, path, "--explain", name)
                # The proof itself is judged as without the flag.
                self.assertEqual((theorem["name"], theorem["stage"]), ("FirstBook.reflexive", "checked"))
                self.assertEqual((summary["proofs"], summary["error_count"]), (1, code))
                self.assertEqual(f"no Arta proof is named {name}\n" in stderr, code == 1, stderr)

    def test_certify_exit_codes(self) -> None:
        proof = FIRST.read_text()
        for name, source, code, stages in (
            ("Accepted", proof, 0, {"checked": 1}),
            ("Proofless", "import ArtaReader\n\n#check Nat\n", 1, {}),
            ("Empty", "", 1, {}),
            ("Admitted", proof.replace(":= rfl", ":= sorry"), 1, {"walk": 1}),
            ("Mistaken", proof.replace(":= rfl", ":= True.intro"), 1, {"operational": 1}),
            # Lean discards what an `example` proves, so there is nothing to certify.
            ("Anonymous", proof.replace("Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n",
                                        "example (n : Nat) : n = n := by\n"), 1, {}),
            # A book may not run code of its own while it is read, whatever its proofs are worth.
            ("Evaluated", proof.replace("Theorem reflexive", "run_cmd IO.println \"by a command\"\n"
                                        "#eval IO.println \"by eval\"\n\nTheorem reflexive"), 1, {"checked": 1}),
            ("Unbuilt", f"import Absent\n{proof}", 1, {}),
        ):
            with self.subTest(name=name):
                path = self.write("Certified", name, source)
                records, _ = self.certify(code, path)
                *theorems, summary = records
                self.assertEqual({record["kind"] for record in theorems}, {"theorem"} if stages else set())
                self.assertEqual(summary["kind"], "summary")
                checked = self.record(code, path)
                reasons = checked["reasons"]
                assert isinstance(reasons, list)
                self.assertEqual((summary["proofs"], summary["stages"], summary["status"], summary["error_count"]),
                                 (len(theorems), stages, checked["status"], len(reasons)))
        absent = path.with_name("Absent.lean")
        (summary,), stderr = self.certify(3, absent)
        self.assertEqual((summary["kind"], summary["status"]), ("summary", self.record(3, absent)["status"]))
        self.assertIn("Absent.lean", stderr)

    def test_certify_cut_short_gives_no_summary(self) -> None:
        proof = FIRST.read_text()
        # The file's own code can end the process, and not with a code that says it passes.
        path = self.write("Certified", "Stopped", proof.replace(
            "end FirstBook", "run_cmd (IO.Process.exit 0 : IO Unit)\n\nend FirstBook"))
        records, stderr = self.certify(3, path)
        self.assertEqual([(record["kind"], record["name"]) for record in records],
                         [("theorem", "FirstBook.reflexive")])
        self.assertIn("ended before its work was done", stderr)


def text_alone(title: str) -> str:
    """A text for the reader, which makes a page."""
    return f"/-! # {title}\n\nWhat this book is about. -/\n"


def plain_book(name: str, imports: str = "", proof: str = "rfl") -> str:
    """A chapter in the namespace NAME, with one theorem."""
    return FIRST.read_text().replace("import ArtaReader\n", f"import ArtaReader\n{imports}").replace(
        "FirstBook", name).replace(":= rfl", f":= {proof}")


class RenderBook(NamedFilesWorkspace):
    """`arta-lean render`, and what it asks the checker, for books of the library `Shelf`, in a project of its own.

    `dev chapters` reads headers alone, so only those of the chapters below that a check imports are built."""

    libraries = library("Shelf", ".", "Shelf")
    warning = BookCommands.warning
    header = ("/-\nCopyright (c) 2026 The author. All rights reserved.\nReleased under Apache 2.0 license as described in "
              "the file LICENSE.\nAuthors: The author\n-/\n")
    sources = {
        "Preface": "import ArtaReader\n\n/- # Preface\n\nTo the reader. -/\n",
        "Gathered": "import ArtaReader\n",
        "Words": f"import ArtaReader\n\n{text_alone('Words')}",
        "Plan": f"{header}{text_alone('The plan')}",
        "Signs": f"{header}{plain_book('Shelf.Signs')}",
        "Part1": f"{header}import Shelf.Signs\n",
        "Again": "import Shelf.Signs\n",
        "Late": plain_book("Shelf.Late", "import Corpus.Axler.Counterparts\nimport Shelf.Signs\nimport Shelf.Forgotten\n"),
        "Forgotten": plain_book("Shelf.Forgotten"),
        "Wrong": plain_book("Shelf.Wrong", proof="True.intro"),
        "Own": ("import ArtaReader\n\nnamespace Shelf.Own\n\narta_chunk external\n\n"
                "theorem add_zero_law (n : Nat) : n + 0 = n := Nat.add_zero n\n\nend Shelf.Own\n"),
        "Trusting": ("import ArtaReader\nimport Shelf.Own\n\nnamespace Shelf.Trusting\n\narta_book\n\n"
                     "Lemma zero_right\n  Let n ∈ Nat\n  Then n + 0 = n\nProof\n"
                     "  By Shelf.Own.add_zero_law, n + 0 = n, as desired\n    := Shelf.Own.add_zero_law n\n\n"
                     "end Shelf.Trusting\n"),
        "Base": plain_book("Shelf.Base"),
        "Rest": plain_book("Shelf.Rest", "import Shelf.Base\n", "Shelf.Base.reflexive n"),
    }

    @classmethod
    def setUpClass(cls) -> None:
        require_fresh_build()
        super().setUpClass()
        for name, source in cls.sources.items():
            cls.write(".", f"Shelf.{name}", source)
        built = cls.run_in_project("lake", "build", "Shelf.Own", "Shelf.Base")
        if built.returncode != 0:
            raise AssertionError(f"what the chapters import does not build:\n{built.stdout}\n{built.stderr}")
        # The author changes a chapter and does not build it again.
        cls.write(".", "Shelf.Base", cls.sources["Base"].replace("n = n", "n + 0 = n"))

    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory(prefix="arta-render-")
        self.addCleanup(folder.cleanup)
        self.out = Path(folder.name).resolve() / "pages"

    def path(self, name: str) -> Path:
        return self.ws_dir / "Shelf" / f"{name}.lean"

    def book(self, *modules: str) -> Path:
        """The file `Shelf.lean`, which imports MODULES."""
        return self.write(".", "Shelf", "".join(f"import {module}\n" for module in modules))

    def ask(self, code: int, *arguments: str | Path) -> subprocess.CompletedProcess[str]:
        """Run `arta-lean ARGUMENTS`, which must exit `code`, where the author stands: in their project."""
        done = self.run_in_project(str(TOOL), *map(str, arguments))
        self.assertEqual(done.returncode, code, done.stderr + done.stdout)
        return done

    def render(self, code: int, *arguments: str | Path) -> subprocess.CompletedProcess[str]:
        """Run `arta-lean render ARGUMENTS`, which must exit `code`, and write OUT if that is 0."""
        done = self.ask(code, "render", *arguments, "-o", self.out)
        self.assertEqual(done.stderr.count(self.warning), 1, done.stderr)
        self.assertEqual(self.out.exists(), code == 0)
        return done

    def test_what_a_file_that_imports_is_made_of(self) -> None:
        def chapter(name: str, *left_out: str) -> dict[str, object]:
            return {"module": f"Shelf.{name}", "path": str(self.path(name)), "leftOut": list(left_out)}

        book = self.book("ArtaReader", *(f"Shelf.{name}" for name in (
            "Preface", "Gathered", "Words", "Plan", "Part1", "Again", "Late")), "Corpus.Axler.Counterparts")
        self.assertEqual(json.loads(self.ask(0, "dev", "chapters", book).stdout), {
            "kind": "book",
            "chapters": [chapter("Words"), chapter("Plan"), chapter("Signs"), chapter("Late", "Shelf.Forgotten")],
            "importFiles": [{"path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
                            for path in (book, *map(self.path, ("Preface", "Gathered", "Part1", "Again")))],
            "pageless": ["Shelf.Preface", "Shelf.Gathered"],
            "elsewhere": ["Corpus.Axler.Counterparts"]})
        # What does not merely import is a chapter, also what cannot be read: its check says why.
        for path in (self.path("Signs"), self.path("Words"), self.path("Absent"), self.ws_dir):
            with self.subTest(path=path):
                self.assertEqual(json.loads(self.ask(0, "dev", "chapters", path).stdout), {"kind": "chapter"})

    def test_an_import_that_nobody_has_is_an_error(self) -> None:
        for module, why in (("Shelf.Absent", "which cannot be read: "),
                            ("Shlef.Signs", "which this project does not have, and no project that it requires has built")):
            with self.subTest(module=module):
                book = self.book("Shelf.Signs", module)
                answer = json.loads(self.ask(1, "dev", "chapters", book).stdout)
                self.assertEqual(list(answer), ["error"])
                self.assertIn(f"{book} imports {module}, {why}", answer["error"])
                self.assertTrue(self.render(1, book).stderr.endswith(f"\n{answer['error']}\n"))

    def test_what_the_check_says_of_a_file_of_text_alone(self) -> None:
        """The renderer knows such a file by these two reasons, and its tests give their stand-in these words."""
        for name in ("Words", "Plan"):
            with self.subTest(name=name):
                reasons = self.record(1, self.path(name))["reasons"]
                assert isinstance(reasons, list)
                self.assertEqual(tuple(sorted(reason["code"] for reason in reasons)), TEXT_ONLY)
                said = self.ask(1, "check", self.path(name)).stdout
                self.assertEqual(said.replace(str(self.path(name)), "MyBook/Preface.lean"), f"{TEXT_ONLY_REPORT}\n")

    def test_a_book_gets_its_pages(self) -> None:
        done = self.render(0, self.book(*(f"Shelf.{name}" for name in ("Preface", "Words", "Plan", "Signs"))))
        self.assertEqual(done.stdout, f"Wrote {self.out} (3 chapters). To read it, open {self.out}/index.html in a web "
                                      "browser.\n")
        self.assertEqual(re.sub(r"\d+ s\)", "1 s)", done.stderr).splitlines()[1:], [
            "No page for what holds only imports and plain comments, /- … -/: Shelf.Preface. Text in /-! … -/ makes a page.",
            "[1/3] Shelf.Words: checking", "[1/3] Shelf.Words: text only (1 s)",
            "[2/3] Shelf.Plan: checking", "[2/3] Shelf.Plan: text only (1 s)",
            "[3/3] Shelf.Signs: checking", "[3/3] Shelf.Signs: accepted (1 s)", "Making the pages"])
        pages = {path.name: path.read_text(encoding="utf-8") for path in self.out.iterdir()}
        self.assertEqual(sorted(pages), ["Shelf.Plan.html", "Shelf.Signs.html", "Shelf.Words.html", "index.html"])
        for name in ("Words", "Plan"):
            self.assertIn("This chapter is text only. Arta checked nothing in it.", pages[f"Shelf.{name}.html"])
        self.assertIn("Arta checked every step of the proof on this page.", pages["Shelf.Signs.html"])
        self.assertIn("Arta checked every step of the proof in this book.", pages["index.html"])
        for name, page in pages.items():
            self.assertNotIn("Copyright", page, name)

    def test_a_chapter_gets_its_page_and_a_draft_says_that_it_is_one(self) -> None:
        for name, options, said in (
                ("Signs", [], "Arta checked every step of the proof on this page."),
                ("Wrong", ["--draft"], "A draft. Nothing on this page has been checked.")):
            with self.subTest(name=name):
                self.out = self.out.with_name(f"{name}.html")
                done = self.render(0, f"Shelf/{name}.lean", *options)
                self.assertEqual(done.stdout, f"Wrote {self.out}. To read it, open it in a web browser.\n")
                self.assertIn(said, self.out.read_text(encoding="utf-8"))

    def test_a_refusal_has_the_words_and_the_code_of_the_check(self) -> None:
        for name in ("Wrong", "Trusting", "Absent"):
            path = self.path(name)
            checked = self.run_in_project(str(TOOL), "check", str(path))
            with self.subTest(name=name):
                self.assertNotEqual(checked.returncode, 0)
                self.assertTrue(checked.stdout.startswith("Arta Lean · author file"), checked.stdout)
                self.assertTrue(self.render(checked.returncode, path).stderr.endswith(
                    f"\n{checked.stdout}Nothing is written.\n"))
            if name == "Wrong":
                done = self.render(checked.returncode, self.book("Shelf.Signs", "Shelf.Wrong", "Shelf.Late"))
                self.assertTrue(done.stderr.endswith(
                    f"\n{checked.stdout}The later chapter was not checked. Nothing is written.\n"), done.stderr)

    def test_a_chunk_of_the_book_is_taken_on_trust_and_named(self) -> None:
        done = self.render(0, self.book("Shelf.Trusting"), "--trust-chunks", "Shelf.Own")
        self.assertIn("\nNo page for what only a chapter imports: Shelf.Own\n", done.stderr)
        for page, of in (("Shelf.Trusting.html", "page"), ("index.html", "book")):
            self.assertIn(f"The check took on trust one file that this {of} may use: Shelf.Own.",
                          (self.out / page).read_text(encoding="utf-8"))

    def test_a_book_whose_chapters_disagree_gets_no_page(self) -> None:
        """Chapter `Base` has changed since `Rest`, which cites it, could read it: `check Rest` gives no verdict."""
        checked = self.ask(3, "check", self.path("Rest"))
        done = self.render(3, self.book("Shelf.Base", "Shelf.Rest"))
        self.assertTrue(done.stderr.endswith(f"\n{checked.stdout}Nothing is written.\n"), done.stderr)

    def test_the_help_names_the_options_that_the_command_takes(self) -> None:
        # Asked in a process of its own: the command finds its modules in scripts/, and this suite's are elsewhere.
        taken = processes.run([sys.executable, "-c", "import render_command as c; print(c.command_line().format_usage())"],
                              cwd=ROOT / "scripts", capture_output=True, text=True, check=True).stdout
        for arguments in (["render", "--help"], ["--help", "render"]):
            [line] = re.findall(r"(?m)^usage: arta-lean (render FILE .*)", self.ask(0, *arguments).stdout)
            option = re.compile(r"\[(--?[a-z-]+)")
            self.assertEqual(option.findall(line), option.findall(taken))

    def test_lake_names_the_launcher(self) -> None:
        done = self.run_in_project("lake", "exe", "arta-lean", "render", "Shelf.lean")
        self.assertEqual((done.returncode, done.stdout), (2, ""), done.stderr)
        self.assertIn("render needs its launcher: start it as checker/arta-lean render FILE", done.stderr)
