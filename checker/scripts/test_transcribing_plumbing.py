"""Tests for Prop-valued instances of a transcribed library registered in arta_plumbing.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_transcribing_plumbing
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run
from scripts.external_manifest import make_external_manifest
from scripts.test_external_chunks import _unseen_by_the_build

CHECKER = Path(__file__).resolve().parents[1]
TOOL = CHECKER / "arta-lean"
BOOK = {"frontend": "passed", "validation": "passed", "scope": "passed"}
# Every fixture chunk is external, so each book below is checked with its reader's consent.
CONSENT = ("--trust-chunks", "FixtureChunks")

TRANSCRIBED_LIB_SOURCE = """namespace TranscribedLib

class PropFact (p : Prop) : Prop where
  out : p

class DefFact (p : Prop) : Prop where
  out : p

instance instRegistered (n : Nat) : PropFact (n = n) := ⟨rfl⟩

set_option linter.defProp false in
@[instance_reducible, instance] def instRegisteredDef (n : Nat) : DefFact (n = n) := ⟨rfl⟩

instance instUnregistered (n : Nat) : PropFact (0 = 0 ∧ n = n) := ⟨⟨rfl, rfl⟩⟩

theorem plainTheorem (n : Nat) : n = n := rfl

theorem registeredNonInstance (n : Nat) : n = n := rfl

theorem namedOnly (n : Nat) : PropFact (n = n) := ⟨rfl⟩

scoped instance scopedInst (n : Nat) : PropFact (n = n ∧ 0 = 0) := ⟨⟨rfl, rfl⟩⟩

scoped instance scopedUnregistered (n : Nat) : PropFact (0 = 0 ∧ 1 = 1 ∧ n = n) := ⟨⟨rfl, rfl, rfl⟩⟩

theorem laterTheorem (n : Nat) : n = n := plainTheorem n

end TranscribedLib
"""

CHUNK_SOURCE = """import ArtaReader.ScopeRegistry
import TranscribedLib.Basic

namespace FixtureChunks.TranscribedPlumbingFixture

arta_chunk external

arta_plumbing "fixture transcribed Prop-valued instances"
  TranscribedLib.instRegistered,
  TranscribedLib.instRegisteredDef,
  TranscribedLib.registeredNonInstance,
  TranscribedLib.namedOnly,
  TranscribedLib.scopedInst

theorem usePropFact {p : Prop} [h : TranscribedLib.PropFact p] : p := h.out

theorem useDefFact {p : Prop} [h : TranscribedLib.DefFact p] : p := h.out

end FixtureChunks.TranscribedPlumbingFixture
"""


class TranscribingPlumbingTests(unittest.TestCase):
    """A Prop-valued instance of a transcribed library registered in arta_plumbing is admitted;
    unregistered instances and non-instance theorems of the transcribed library remain refused."""

    _tmpdir: tempfile.TemporaryDirectory[str]
    ws_dir: Path
    src_dir: Path
    lib_dir: Path

    @classmethod
    def _run_lean(
        cls,
        *args: str,
        extra_env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        env = git_environment()
        if extra_env:
            env.update(extra_env)
        return run(
            [
                "lake",
                "env",
                "sh",
                "-c",
                'ws_lib="$1"; shift; export LEAN_PATH="$ws_lib${LEAN_PATH:+:$LEAN_PATH}"; exec lean "$@"',
                "_",
                str(cls.lib_dir),
                *args,
            ],
            cwd=CHECKER,
            env=env,
            text=True,
            capture_output=True,
        )

    @classmethod
    def _run_lean_in_ws(
        cls,
        *args: str,
        extra_env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        env = git_environment()
        if extra_env:
            env.update(extra_env)
        return run(
            [
                "lake",
                "env",
                "sh",
                "-c",
                'ws_dir="$1"; ws_lib="$2"; shift 2; export LEAN_PATH="$ws_lib${LEAN_PATH:+:$LEAN_PATH}"; cd "$ws_dir" && exec lean "$@"',
                "_",
                str(cls.ws_dir),
                str(cls.lib_dir),
                *args,
            ],
            cwd=CHECKER,
            env=env,
            text=True,
            capture_output=True,
        )

    @classmethod
    def _compile_module(
        cls,
        rel_source: str,
        rel_olean: str,
        *extra_args: str,
        extra_env: dict[str, str] | None = None,
    ) -> None:
        source_path = cls.src_dir / rel_source
        olean_path = cls.lib_dir / rel_olean
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        proc = cls._run_lean(
            "-DautoImplicit=false",
            "-DwarningAsError=true",
            *extra_args,
            "-R",
            str(cls.src_dir),
            "-o",
            str(olean_path),
            str(source_path),
            extra_env=extra_env,
        )
        if proc.returncode != 0:
            raise AssertionError(
                f"failed to compile {rel_source} (exit {proc.returncode}):\n"
                f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
            )

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmpdir = tempfile.TemporaryDirectory()
        root = Path(cls._tmpdir.name).resolve()
        cls.ws_dir = root / "ws"
        cls.src_dir = cls.ws_dir
        cls.lib_dir = cls.ws_dir / ".lake" / "build" / "lib" / "lean"

        checker = CHECKER.resolve()
        cls.ws_dir.mkdir(parents=True, exist_ok=True)
        (cls.ws_dir / "lean-toolchain").write_text((checker / "lean-toolchain").read_text())
        (cls.ws_dir / "lakefile.toml").write_text(
            f"""name = "transcribingPlumbingFixture"
allowNonModules = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
pp.unicode.fun = true
weak.linter.mathlibStandardSet = false

[[require]]
name = "arta"
path = {json.dumps(str(checker))}
"""
        )
        (cls.ws_dir / "lake-manifest.json").write_text(
            make_external_manifest(checker, name="transcribingPlumbingFixture")
        )
        (cls.ws_dir / ".lake").mkdir(parents=True, exist_ok=True)
        (cls.ws_dir / ".lake" / "packages").symlink_to((checker / ".lake" / "packages").resolve())
        cls.lib_dir.mkdir(parents=True, exist_ok=True)

        lib_file = cls.src_dir / "TranscribedLib" / "Basic.lean"
        lib_file.parent.mkdir(parents=True, exist_ok=True)
        lib_file.write_text(TRANSCRIBED_LIB_SOURCE)
        cls._compile_module("TranscribedLib/Basic.lean", "TranscribedLib/Basic.olean")

        chunk_file = cls.src_dir / "FixtureChunks" / "TranscribedPlumbingFixture.lean"
        chunk_file.parent.mkdir(parents=True, exist_ok=True)
        chunk_file.write_text(CHUNK_SOURCE)
        cls._compile_module(
            "FixtureChunks/TranscribedPlumbingFixture.lean",
            "FixtureChunks/TranscribedPlumbingFixture.olean",
        )

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmpdir.cleanup()

    def _run_tool(self, *args: str) -> subprocess.CompletedProcess[str]:
        return run(
            [str(TOOL), *args],
            cwd=self.ws_dir,
            text=True,
            capture_output=True,
        )

    def _run_check(self, path: Path, *flags: str) -> subprocess.CompletedProcess[str]:
        """Check a book with consent to its fixture chunks, so that a refusal is the guard's own."""
        return self._run_tool("check", str(path), *CONSENT, *flags)

    def _run_scope(self, *args: str) -> subprocess.CompletedProcess[str]:
        """Judge built books with consent to their fixture chunks."""
        return self._run_tool("dev", "scope", *CONSENT, *args)

    def _parse_scope_json(self, stdout: str) -> list[dict[str, object]]:
        return [json.loads(line) for line in stdout.splitlines() if line.strip()]

    def _assert_transcribed_outside_record(
        self,
        record: dict[str, object],
        const_name: str,
    ) -> None:
        self.assertEqual(record["status"], "defective", record)
        self.assertEqual(
            record["stages"],
            {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
            record,
        )
        reasons = record["reasons"]
        self.assertIsInstance(reasons, list, record)
        assert isinstance(reasons, list)
        phrase = "a result of `TranscribedLib`, which the book transcribes, in a proof that transcribes nothing"
        scope_hits = [
            r for r in reasons
            if r["code"] == "scope" and const_name in r["message"] and phrase in r["message"]
        ]
        self.assertTrue(scope_hits, f"expected scope transcribedOutside refusal for {const_name}: {reasons}")
        self.assertNotIn("external-chunk", [r["code"] for r in reasons], reasons)
        frontend_hits = [
            r for r in reasons
            if r["code"] == "frontend" and const_name in r["message"] and phrase in r["message"]
        ]
        self.assertTrue(frontend_hits, f"expected frontend transcribedOutside refusal for {const_name}: {reasons}")

    def _assert_transcribed_outside_refusal(
        self,
        book_path: Path,
        const_name: str,
    ) -> None:
        result = self._run_check(book_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
        record = json.loads(result.stdout)
        self._assert_transcribed_outside_record(record, const_name)

    def test_registered_prop_instance_of_transcribed_library_admitted(self) -> None:
        """A Prop-valued instance from a transcribed library registered in arta_plumbing is admitted."""
        source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace RegisteredInstanceBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_registered_instance_via_chunk
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := FixtureChunks.TranscribedPlumbingFixture.usePropFact

Lemma uses_registered_instance_via_projection
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := TranscribedLib.PropFact.out

Lemma uses_registered_def_instance
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := FixtureChunks.TranscribedPlumbingFixture.useDefFact

end RegisteredInstanceBook
"""
        book_path = self.src_dir / "RegisteredInstanceBook.lean"
        book_path.write_text(source)

        json_res = self._run_check(book_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(json_res.returncode, 0, json_res.stderr + json_res.stdout)
        record = json.loads(json_res.stdout)
        self.assertEqual(record["status"], "accepted", record)
        self.assertEqual(record["stages"], BOOK, record)
        self.assertEqual(record["scope"], "book (external chunks)", record)
        self.assertEqual(record["reasons"], [], record)

        text_res = self._run_check(book_path, "--prose-strict", "--junk=fail")
        self.assertEqual(text_res.returncode, 0, text_res.stderr + text_res.stdout)
        self.assertIn(
            "rests on fixture transcribed Prop-valued instances (FixtureChunks.TranscribedPlumbingFixture, external chunk)",
            text_res.stdout,
        )

        # Also verify post-hoc `arta-lean dev scope` on the compiled book module.
        self._compile_module("RegisteredInstanceBook.lean", "RegisteredInstanceBook.olean")
        scope_res = self._run_scope("RegisteredInstanceBook")
        self.assertEqual(scope_res.returncode, 0, scope_res.stderr + scope_res.stdout)
        self.assertIn("0 refusals", scope_res.stderr + scope_res.stdout)

    def test_unregistered_prop_instance_of_transcribed_library_refused(self) -> None:
        """Mutation: an unregistered Prop-valued instance of the transcribed library is still refused."""
        source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace UnregisteredInstanceBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_unregistered_instance
  Let n ∈ Nat
  Then 0 = 0 ∧ n = n
Proof
  Then 0 = 0 ∧ n = n, as desired
    := FixtureChunks.TranscribedPlumbingFixture.usePropFact

end UnregisteredInstanceBook
"""
        book_path = self.src_dir / "UnregisteredInstanceBook.lean"
        book_path.write_text(source)
        self._assert_transcribed_outside_refusal(book_path, "TranscribedLib.instUnregistered")

    def test_non_instance_theorem_of_transcribed_library_refused(self) -> None:
        """Mutation: a non-instance theorem of the transcribed library is still refused,
        both when unregistered and even if named in arta_plumbing."""
        for label, const_name in (
            ("unregistered", "TranscribedLib.plainTheorem"),
            ("registered_in_plumbing", "TranscribedLib.registeredNonInstance"),
        ):
            with self.subTest(case=label):
                source = f"""import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace NonInstanceBook_{label}

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_non_instance
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := {const_name} n

end NonInstanceBook_{label}
"""
                book_path = self.src_dir / f"NonInstanceBook_{label}.lean"
                book_path.write_text(source)
                self._assert_transcribed_outside_refusal(book_path, const_name)

    def test_transcribes_still_admits_earlier_library_results(self) -> None:
        """A @[transcribes] theorem still admits earlier results of the transcribed library."""
        source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace TranscribesStillWorksBook

arta_book source FixtureSource transcribing TranscribedLib

@[transcribes TranscribedLib.laterTheorem]
Lemma later_result
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := TranscribedLib.plainTheorem n

end TranscribesStillWorksBook
"""
        book_path = self.src_dir / "TranscribesStillWorksBook.lean"
        book_path.write_text(source)
        result = self._run_check(book_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        record = json.loads(result.stdout)
        self.assertEqual(record["status"], "accepted", record)
        self.assertEqual(record["stages"], BOOK, record)

    def test_scope_admit_decisions(self) -> None:
        """Direct Scope.admit check for transcribed Prop-valued instances and non-instances."""
        book_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace DirectAdmitBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma placeholder
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end DirectAdmitBook
"""
        check_source = """import DirectAdmitBook

open Lean Meta Arta.Prerequisites

#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `DirectAdmitBook
    | throwError "DirectAdmitBook module not found"
  let s ← scopeIn env (some idx.toNat)
  let expectPlumbing (c : Name) : MetaM Unit := do
    match ← s.admit { inTranscription := false } c with
    | .ok (.plumbing _) => pure ()
    | other => throwError s!"{c}: expected .ok (.plumbing _), got {describeAdmission other}"
  let expectTranscribedOutside (c : Name) : MetaM Unit := do
    match ← s.admit { inTranscription := false } c with
    | .error (.transcribedOutside `TranscribedLib) => pure ()
    | other => throwError s!"{c}: expected .error (.transcribedOutside TranscribedLib), got {describeAdmission other}"
  expectPlumbing ``TranscribedLib.instRegistered
  expectPlumbing ``TranscribedLib.instRegisteredDef
  expectPlumbing ``TranscribedLib.scopedInst
  expectTranscribedOutside ``TranscribedLib.instUnregistered
  expectTranscribedOutside ``TranscribedLib.scopedUnregistered
  expectTranscribedOutside ``TranscribedLib.plainTheorem
  expectTranscribedOutside ``TranscribedLib.registeredNonInstance
  expectTranscribedOutside ``TranscribedLib.namedOnly
  match ← s.admit { inTranscription := true } ``TranscribedLib.plainTheorem with
  | .ok (.transcribed `TranscribedLib) => pure ()
  | other => throwError s!"plainTheorem in transcription: got {describeAdmission other}"
  match ← s.admit { inTranscription := true } ``TranscribedLib.instRegistered with
  | .ok _ => pure ()
  | other => throwError s!"instRegistered in transcription: got {describeAdmission other}"
"""
        book_path = self.src_dir / "DirectAdmitBook.lean"
        book_path.write_text(book_source)
        self._compile_module("DirectAdmitBook.lean", "DirectAdmitBook.olean")
        probe_path = self.src_dir / "DirectAdmitCheck.lean"
        probe_path.write_text(check_source)
        proc = self._run_lean("-DautoImplicit=false", str(probe_path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_unrelated_module_instance_does_not_admit_for_first_book(self) -> None:
        """A book is judged by its own imports: a second module registering a theorem as an instance
        must not admit it for an unrelated book (both transcribed and non-transcribed proof branches)."""
        other_source = """import TranscribedLib.Basic

attribute [instance] TranscribedLib.namedOnly
"""
        (self.src_dir / "Other.lean").write_text(other_source)
        self._compile_module("Other.lean", "Other.olean")

        late_inst_source = """import TranscribedLib.Basic

attribute [instance] TranscribedLib.namedOnly
"""
        late_inst_path = self.src_dir / "TranscribedLib" / "LateInst.lean"
        late_inst_path.write_text(late_inst_source)
        self._compile_module("TranscribedLib/LateInst.lean", "TranscribedLib/LateInst.olean")

        solo_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace Solo

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_named_only
  Let n ∈ Nat
  Then TranscribedLib.PropFact (n = n)
Proof
  Then TranscribedLib.PropFact (n = n), as desired
    := TranscribedLib.namedOnly n

end Solo
"""
        solo_path = self.src_dir / "Solo.lean"
        solo_path.write_text(solo_source)
        self._assert_transcribed_outside_refusal(solo_path, "TranscribedLib.namedOnly")
        # Compile with -Darta.declarations=off only to produce the negative fixture's olean.
        self._compile_module("Solo.lean", "Solo.olean", "-Darta.declarations=off")

        solo_only = self._run_scope("--json", "Solo")
        self.assertEqual(solo_only.returncode, 1, solo_only.stderr + solo_only.stdout)
        solo_only_rows = self._parse_scope_json(solo_only.stdout)
        self.assertEqual(len(solo_only_rows), 1, solo_only_rows)
        self.assertEqual(solo_only_rows[0]["module"], "Solo", solo_only_rows)
        self.assertEqual(solo_only_rows[0]["reason"], "transcribedOutside", solo_only_rows)
        self.assertEqual(solo_only_rows[0]["constant"], "TranscribedLib.namedOnly", solo_only_rows)

        solo_with_other = self._run_scope("--json", "Solo", "Other")
        self.assertEqual(solo_with_other.returncode, 1, solo_with_other.stderr + solo_with_other.stdout)
        solo_with_other_rows = self._parse_scope_json(solo_with_other.stdout)
        self.assertEqual(len(solo_with_other_rows), 1, solo_with_other_rows)
        self.assertEqual(solo_with_other_rows[0]["module"], "Solo", solo_with_other_rows)
        self.assertEqual(solo_with_other_rows[0]["reason"], "transcribedOutside", solo_with_other_rows)
        self.assertEqual(solo_with_other_rows[0]["constant"], "TranscribedLib.namedOnly", solo_with_other_rows)

        # Positive control: a second book that imports TranscribedLib.LateInst admits namedOnly,
        # while Solo in the same `dev scope` invocation remains refused.
        book_with_late_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic
import TranscribedLib.LateInst

namespace BookWithLateInst

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_named_only
  Let n ∈ Nat
  Then TranscribedLib.PropFact (n = n)
Proof
  Then TranscribedLib.PropFact (n = n), as desired
    := TranscribedLib.namedOnly n

end BookWithLateInst
"""
        book_with_late_path = self.src_dir / "BookWithLateInst.lean"
        book_with_late_path.write_text(book_with_late_source)
        late_check = self._run_check(book_with_late_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(late_check.returncode, 0, late_check.stderr + late_check.stdout)
        self.assertEqual(json.loads(late_check.stdout)["status"], "accepted", late_check.stdout)
        self._compile_module("BookWithLateInst.lean", "BookWithLateInst.olean")

        both_books = self._run_scope("--json", "Solo", "BookWithLateInst")
        self.assertEqual(both_books.returncode, 1, both_books.stderr + both_books.stdout)
        both_rows = self._parse_scope_json(both_books.stdout)
        self.assertEqual(len(both_rows), 1, both_rows)
        self.assertEqual(both_rows[0]["module"], "Solo", both_rows)
        self.assertEqual(both_rows[0]["reason"], "transcribedOutside", both_rows)
        self.assertEqual(both_rows[0]["constant"], "TranscribedLib.namedOnly", both_rows)

        # Non-transcribed .proof branch (Prerequisites.lean:514-516): same isolation under Other.
        nontranscribed_solo_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture

namespace NonTranscribedSolo

arta_book source FixtureSource

Lemma uses_named_only
  Let n ∈ Nat
  Then TranscribedLib.PropFact (n = n)
Proof
  Then TranscribedLib.PropFact (n = n), as desired
    := TranscribedLib.namedOnly n

end NonTranscribedSolo
"""
        (self.src_dir / "NonTranscribedSolo.lean").write_text(nontranscribed_solo_source)
        # Compile under ARTA_SCOPE_MIGRATION=1 only to produce the negative fixture's olean;
        # `arta-lean dev scope` below runs without it and without `--assume`.
        self._compile_module(
            "NonTranscribedSolo.lean",
            "NonTranscribedSolo.olean",
            extra_env={"ARTA_SCOPE_MIGRATION": "1"},
        )
        nt_only = self._run_scope("--json", "NonTranscribedSolo")
        self.assertEqual(nt_only.returncode, 1, nt_only.stderr + nt_only.stdout)
        nt_only_rows = self._parse_scope_json(nt_only.stdout)
        self.assertEqual(len(nt_only_rows), 1, nt_only_rows)
        self.assertEqual(nt_only_rows[0]["reason"], "outside", nt_only_rows)
        self.assertEqual(nt_only_rows[0]["kind"], "proof", nt_only_rows)
        self.assertEqual(nt_only_rows[0]["constant"], "TranscribedLib.namedOnly", nt_only_rows)

        nt_with_other = self._run_scope("--json", "NonTranscribedSolo", "Other")
        self.assertEqual(nt_with_other.returncode, 1, nt_with_other.stderr + nt_with_other.stdout)
        nt_with_other_rows = self._parse_scope_json(nt_with_other.stdout)
        self.assertEqual(len(nt_with_other_rows), 1, nt_with_other_rows)
        self.assertEqual(nt_with_other_rows[0]["reason"], "outside", nt_with_other_rows)
        self.assertEqual(nt_with_other_rows[0]["kind"], "proof", nt_with_other_rows)
        self.assertEqual(nt_with_other_rows[0]["constant"], "TranscribedLib.namedOnly", nt_with_other_rows)

        # Direct scopeIn + Scope.admit in an environment importing all four roots together.
        probe_source = """import Solo
import NonTranscribedSolo
import BookWithLateInst
import Other

open Lean Meta Arta.Prerequisites

#eval show MetaM Unit from do
  let env ← getEnv
  let some soloIdx := env.getModuleIdx? `Solo | throwError "Solo missing"
  let soloScope ← scopeIn env (some soloIdx.toNat)
  match ← soloScope.admit { inTranscription := false } ``TranscribedLib.namedOnly with
  | .error (.transcribedOutside `TranscribedLib) => pure ()
  | other => throwError s!"Solo: expected transcribedOutside, got {describeAdmission other}"
  let some ntIdx := env.getModuleIdx? `NonTranscribedSolo | throwError "NonTranscribedSolo missing"
  let ntScope ← scopeIn env (some ntIdx.toNat)
  match ← ntScope.admit { inTranscription := false } ``TranscribedLib.namedOnly with
  | .error (.outside .proof `TranscribedLib.Basic) => pure ()
  | other => throwError s!"NonTranscribedSolo: expected outside proof, got {describeAdmission other}"
  let some lateIdx := env.getModuleIdx? `BookWithLateInst | throwError "BookWithLateInst missing"
  let lateScope ← scopeIn env (some lateIdx.toNat)
  match ← lateScope.admit { inTranscription := false } ``TranscribedLib.namedOnly with
  | .ok (.plumbing _) => pure ()
  | other => throwError s!"BookWithLateInst: expected plumbing, got {describeAdmission other}"
"""
        probe_path = self.src_dir / "IsolationProbe.lean"
        probe_path.write_text(probe_source)
        proc = self._run_lean("-DautoImplicit=false", str(probe_path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_scoped_instance_registered_in_plumbing_admitted_across_scopes_and_reimport(self) -> None:
        """A book is judged alike whatever namespaces are open: a genuine scoped instance registered by
        name in arta_plumbing stays admitted after its namespace closes and after reimport, on both
        transcribed and non-transcribed paths."""
        file_level_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

open scoped TranscribedLib

namespace ScopedFileLevelBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_scoped_instance
  Let n ∈ Nat
  Then n = n ∧ 0 = 0
Proof
  Then n = n ∧ 0 = 0, as desired
    := FixtureChunks.TranscribedPlumbingFixture.usePropFact

end ScopedFileLevelBook
"""
        file_level_path = self.src_dir / "ScopedFileLevelBook.lean"
        file_level_path.write_text(file_level_source)
        res = self._run_check(file_level_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        record = json.loads(res.stdout)
        self.assertEqual(record["status"], "accepted", record)
        self.assertEqual(record["stages"], BOOK, record)
        self._compile_module("ScopedFileLevelBook.lean", "ScopedFileLevelBook.olean")
        scope_res = self._run_scope("ScopedFileLevelBook")
        self.assertEqual(scope_res.returncode, 0, scope_res.stderr + scope_res.stdout)
        self.assertIn("0 refusals", scope_res.stderr + scope_res.stdout)

        ns_level_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace ScopedNamespaceBook

open scoped TranscribedLib

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_scoped_instance
  Let n ∈ Nat
  Then n = n ∧ 0 = 0
Proof
  Then n = n ∧ 0 = 0, as desired
    := FixtureChunks.TranscribedPlumbingFixture.usePropFact

end ScopedNamespaceBook
"""
        ns_level_path = self.src_dir / "ScopedNamespaceBook.lean"
        ns_level_path.write_text(ns_level_source)
        ns_res = self._run_check(ns_level_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(ns_res.returncode, 0, ns_res.stderr + ns_res.stdout)
        ns_record = json.loads(ns_res.stdout)
        self.assertEqual(ns_record["status"], "accepted", ns_record)
        self.assertEqual(ns_record["stages"], BOOK, ns_record)
        self._compile_module("ScopedNamespaceBook.lean", "ScopedNamespaceBook.olean")
        ns_scope = self._run_scope("ScopedNamespaceBook")
        self.assertEqual(ns_scope.returncode, 0, ns_scope.stderr + ns_scope.stdout)
        self.assertIn("0 refusals", ns_scope.stderr + ns_scope.stdout)

        # Non-transcribed .proof branch with namespace-scoped `open scoped TranscribedLib`.
        nt_scoped_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture

namespace NonTranscribedScopedBook

open scoped TranscribedLib

arta_book source FixtureSource

Lemma uses_scoped_instance
  Let n ∈ Nat
  Then n = n ∧ 0 = 0
Proof
  Then n = n ∧ 0 = 0, as desired
    := FixtureChunks.TranscribedPlumbingFixture.usePropFact

end NonTranscribedScopedBook
"""
        nt_scoped_path = self.src_dir / "NonTranscribedScopedBook.lean"
        nt_scoped_path.write_text(nt_scoped_source)
        nt_res = self._run_check(nt_scoped_path, "--prose-strict", "--junk=fail", "--json")
        self.assertEqual(nt_res.returncode, 0, nt_res.stderr + nt_res.stdout)
        nt_record = json.loads(nt_res.stdout)
        self.assertEqual(nt_record["status"], "accepted", nt_record)
        self.assertEqual(nt_record["stages"], BOOK, nt_record)
        self._compile_module("NonTranscribedScopedBook.lean", "NonTranscribedScopedBook.olean")
        nt_scope = self._run_scope("NonTranscribedScopedBook")
        self.assertEqual(nt_scope.returncode, 0, nt_scope.stderr + nt_scope.stdout)
        self.assertIn("0 refusals", nt_scope.stderr + nt_scope.stdout)

        # Mutation: an unregistered scoped instance remains refused.
        unreg_scoped_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

namespace UnregisteredScopedBook

open scoped TranscribedLib

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_unregistered_scoped_instance
  Let n ∈ Nat
  Then 0 = 0 ∧ 1 = 1 ∧ n = n
Proof
  Then 0 = 0 ∧ 1 = 1 ∧ n = n, as desired
    := FixtureChunks.TranscribedPlumbingFixture.usePropFact

end UnregisteredScopedBook
"""
        unreg_path = self.src_dir / "UnregisteredScopedBook.lean"
        unreg_path.write_text(unreg_scoped_source)
        self._assert_transcribed_outside_refusal(unreg_path, "TranscribedLib.scopedUnregistered")

    def test_book_cannot_promote_named_theorem_to_plumbing_instance(self) -> None:
        """Neither a book itself nor an imported book may promote a non-instance theorem
        into a plumbing instance via `attribute [instance]`. The build refuses such a book too."""
        self_attr_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

attribute [instance] TranscribedLib.namedOnly

namespace SelfAttrBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_self_promoted_theorem
  Let n ∈ Nat
  Then TranscribedLib.PropFact (n = n)
Proof
  Then TranscribedLib.PropFact (n = n), as desired
    := TranscribedLib.namedOnly n

end SelfAttrBook
"""
        self_attr_path = self.src_dir / "SelfAttrBook.lean"
        self_attr_path.write_text(self_attr_source)
        self._assert_transcribed_outside_refusal(self_attr_path, "TranscribedLib.namedOnly")
        build = ("SelfAttrBook.lean", "SelfAttrBook.olean", "-Darta.declarations=off")
        with self.assertRaisesRegex(AssertionError, "this says what `TranscribedLib.PropFact` means"):
            self._compile_module(*build)
        self_attr_path.write_text(_unseen_by_the_build(self_attr_source))
        self._compile_module(*build)
        self_scope = self._run_scope("--json", "SelfAttrBook")
        self.assertEqual(self_scope.returncode, 1, self_scope.stderr + self_scope.stdout)
        self_rows = self._parse_scope_json(self_scope.stdout)
        self.assertEqual(len(self_rows), 1, self_rows)
        self.assertEqual(self_rows[0]["reason"], "transcribedOutside", self_rows)
        self.assertEqual(self_rows[0]["constant"], "TranscribedLib.namedOnly", self_rows)

        helper_book_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic

attribute [instance] TranscribedLib.namedOnly

namespace AttrHelperBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma helper_placeholder
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end AttrHelperBook
"""
        (self.src_dir / "AttrHelperBook.lean").write_text(_unseen_by_the_build(helper_book_source))
        self._compile_module("AttrHelperBook.lean", "AttrHelperBook.olean")

        downstream_source = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic
import AttrHelperBook

namespace DownstreamAttrBook

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_imported_book_promoted_theorem
  Let n ∈ Nat
  Then TranscribedLib.PropFact (n = n)
Proof
  Then TranscribedLib.PropFact (n = n), as desired
    := TranscribedLib.namedOnly n

end DownstreamAttrBook
"""
        downstream_path = self.src_dir / "DownstreamAttrBook.lean"
        downstream_path.write_text(downstream_source)
        self._assert_transcribed_outside_refusal(downstream_path, "TranscribedLib.namedOnly")
        self._compile_module(
            "DownstreamAttrBook.lean",
            "DownstreamAttrBook.olean",
            "-Darta.declarations=off",
        )
        down_scope = self._run_scope("--json", "DownstreamAttrBook")
        self.assertEqual(down_scope.returncode, 1, down_scope.stderr + down_scope.stdout)
        down_rows = self._parse_scope_json(down_scope.stdout)
        self.assertEqual(len(down_rows), 1, down_rows)
        self.assertEqual(down_rows[0]["reason"], "transcribedOutside", down_rows)
        self.assertEqual(down_rows[0]["constant"], "TranscribedLib.namedOnly", down_rows)

    def _compile_late_and_neutral_siblings(self) -> None:
        """Compile sibling modules TranscribedLib.LateInst and TranscribedLib.Neutral
        that both import only TranscribedLib.Basic (identical module count)."""
        late_inst_source = """import TranscribedLib.Basic

attribute [instance] TranscribedLib.namedOnly
"""
        (self.src_dir / "TranscribedLib" / "LateInst.lean").write_text(late_inst_source)
        self._compile_module("TranscribedLib/LateInst.lean", "TranscribedLib/LateInst.olean")

        neutral_source = """import TranscribedLib.Basic
"""
        (self.src_dir / "TranscribedLib" / "Neutral.lean").write_text(neutral_source)
        self._compile_module("TranscribedLib/Neutral.lean", "TranscribedLib/Neutral.olean")

    def test_cached_scope_isolated_across_external_copies_in_one_process(self) -> None:
        """A cached scope serves only the environment it was computed in: two external copies of Solo
        in one Lean process both map to `_stdin` with identical module/library/theory/plumbing
        counts; whichever is checked first must not decide the other (tested in both orders)."""
        self._compile_late_and_neutral_siblings()

        external_dir = self.ws_dir.parent / "external_solo"
        external_dir.mkdir(parents=True, exist_ok=True)

        solo_template = """import ArtaReader
import FixtureChunks.TranscribedPlumbingFixture
import TranscribedLib.Basic
import TranscribedLib.{sibling}

namespace Solo

arta_book source FixtureSource transcribing TranscribedLib

Lemma uses_named_only
  Let n ∈ Nat
  Then TranscribedLib.PropFact (n = n)
Proof
  Then TranscribedLib.PropFact (n = n), as desired
    := TranscribedLib.namedOnly n

end Solo
"""
        solo_late = external_dir / "SoloLate.lean"
        solo_late.write_text(solo_template.format(sibling="LateInst"))
        solo_neutral = external_dir / "SoloNeutral.lean"
        solo_neutral.write_text(solo_template.format(sibling="Neutral"))

        runner_source = """import ArtaCli

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let checkerLib :: fileArgs := args | throw <| IO.userError "expected checkerLib and file paths"
  let options : Options := {}
  let options := options.setBool `autoImplicit false
  let options := options.setBool `relaxedAutoImplicit false
  let options := options.setBool `pp.unicode.fun true
  let options := options.setBool `weak.linter.mathlibStandardSet false
  let options := Arta.Prose.arta.prose.strict.set options true
  let options := ArtaCli.interpretedOptions options
  initSearchPath (← findSysroot)
  for arg in fileArgs do
    enableInitializersExecution
    -- No library of the workspace holds these files, so `arta-lean check` names each of them
    -- `_stdin` (`test_checked_file_name`), which gave them one key in the old cache.
    let setup : ArtaCli.FileSetup := { module := `_stdin, options, importFault? := fun _ => pure none }
    let result ← IO.withStdout (← IO.getStderr)
      (ArtaCli.check arg setup (junk := .fail) (checkerLib? := some (System.FilePath.mk checkerLib))
        (trust := { trustedPrefixes := #[`FixtureChunks] }))
    discard <| result.emit true
  return 0
"""
        runner_path = self.src_dir / "ExternalSoloMultiCheck.lean"
        runner_path.write_text(runner_source)
        checker_lib = str((CHECKER / ".lake" / "build" / "lib" / "lean").resolve())

        for order_name, paths in (
            ("late_then_neutral", (solo_late, solo_neutral)),
            ("neutral_then_late", (solo_neutral, solo_late)),
        ):
            with self.subTest(order=order_name):
                proc = self._run_lean_in_ws(
                    "--run",
                    str(runner_path),
                    checker_lib,
                    str(paths[0]),
                    str(paths[1]),
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                records = self._parse_scope_json(proc.stdout)
                self.assertEqual(len(records), 2, proc.stdout)
                by_target = {str(rec["target"]): rec for rec in records}
                late_rec = by_target[str(solo_late)]
                self.assertEqual(late_rec["status"], "accepted", late_rec)
                self.assertEqual(late_rec["stages"], BOOK, late_rec)
                self.assertEqual(late_rec["reasons"], [], late_rec)

                neutral_rec = by_target[str(solo_neutral)]
                self._assert_transcribed_outside_record(neutral_rec, "TranscribedLib.namedOnly")

    def test_a_cached_scope_is_of_these_imports_and_of_what_the_file_has_declared(self) -> None:
        """Direct `Arta.Prerequisites.scope` checks in one Lean process: no scope of one environment is given for
        another, where the counts collide (`LateInst` vs `Neutral` in both orders), and where the file, with the same
        imports, has declared another library that it transcribes, another kind of a library, or another transcription,
        accepted or refused. What the imports register, theories, plumbing and instances, changes only with them."""
        self._compile_late_and_neutral_siblings()

        probe_source = """import ArtaReader.Prerequisites

open Lean Meta Arta.Prerequisites

private def runScopeIn (env : Environment) : IO Scope := do
  let ctx : Core.Context := { fileName := "scope-cache-probe", fileMap := default }
  let ((s, _), _) ← (Arta.Prerequisites.scope.run {} {}).toIO ctx { env }
  return s

private unsafe def makeSoloEnv (sibling : Name) : IO Environment := do
  enableInitializersExecution
  let env ← importModules #[
    { module := `ArtaReader },
    { module := `FixtureChunks.TranscribedPlumbingFixture },
    { module := `TranscribedLib.Basic },
    { module := sibling }
  ] {} (loadExts := true)
  let env := env.setMainModule `_stdin
  let env := libraries.addEntry env (`_stdin, .book)
  let env := transcribedLibraries.addEntry env (`_stdin, `TranscribedLib)
  return env

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let envLate ← makeSoloEnv `TranscribedLib.LateInst
  let envNeutral ← makeSoloEnv `TranscribedLib.Neutral
  -- Confirm the exact old count-key collision between the two imported environments.
  unless envLate.mainModule == `_stdin && envNeutral.mainModule == `_stdin do
    throw <| IO.userError "expected both environments to map to _stdin"
  unless envLate.header.moduleNames.size == envNeutral.header.moduleNames.size do
    throw <| IO.userError s!"expected identical module counts, got {envLate.header.moduleNames.size} vs {envNeutral.header.moduleNames.size}"
  unless (libraries.getState envLate).size == (libraries.getState envNeutral).size &&
      (theoryExtension.getState envLate).size == (theoryExtension.getState envNeutral).size &&
      (plumbingExtension.getState envLate).size == (plumbingExtension.getState envNeutral).size &&
      libraryKindOf envLate == some .book && libraryKindOf envNeutral == some .book do
    throw <| IO.userError "expected identical legacy cache key counts"

  -- Order 1: LateInst then Neutral.
  let sLate1 ← runScopeIn envLate
  unless (sLate1.plumbingInstance? `TranscribedLib.namedOnly).isSome do
    throw <| IO.userError "order 1: expected LateInst scope to admit namedOnly"
  unless sLate1.moduleNames == envLate.header.moduleNames do
    throw <| IO.userError "order 1: expected LateInst moduleNames"
  let sNeutral1 ← runScopeIn envNeutral
  unless (sNeutral1.plumbingInstance? `TranscribedLib.namedOnly).isNone do
    throw <| IO.userError "order 1: cached LateInst scope leaked plumbingInstances into Neutral"
  unless sNeutral1.moduleNames == envNeutral.header.moduleNames do
    throw <| IO.userError "order 1: cached LateInst scope leaked moduleNames into Neutral"

  -- Order 2: Neutral then LateInst.
  let sLate2 ← runScopeIn envLate
  unless (sLate2.plumbingInstance? `TranscribedLib.namedOnly).isSome do
    throw <| IO.userError "order 2: cached Neutral scope hid LateInst plumbingInstances"
  unless sLate2.moduleNames == envLate.header.moduleNames do
    throw <| IO.userError "order 2: cached Neutral scope leaked moduleNames into LateInst"

  -- Same imported environment and counts, different `transcribed` list.
  enableInitializersExecution
  let envNoTrans ← importModules #[
    { module := `ArtaReader },
    { module := `FixtureChunks.TranscribedPlumbingFixture },
    { module := `TranscribedLib.Basic }
  ] {} (loadExts := true)
  let envNoTrans := libraries.addEntry (envNoTrans.setMainModule `_stdin) (`_stdin, .book)
  let sNoTrans ← runScopeIn envNoTrans
  unless sNoTrans.transcribed.isEmpty do
    throw <| IO.userError s!"expected empty transcribed, got {sNoTrans.transcribed}"
  let envWithTrans := transcribedLibraries.addEntry envNoTrans (`_stdin, `TranscribedLib)
  let sWithTrans ← runScopeIn envWithTrans
  unless sWithTrans.transcribed == #[`TranscribedLib] do
    throw <| IO.userError s!"expected transcribed #[TranscribedLib], got {sWithTrans.transcribed}"

  -- Same imported environment and identical `libraries.size`, different `libraries` kind value.
  let envLibBook := libraries.addEntry envWithTrans (`TranscribedLib.Basic, .book)
  let sLibBook ← runScopeIn envLibBook
  unless sLibBook.libraries.get? `TranscribedLib.Basic == some .book do
    throw <| IO.userError "expected TranscribedLib.Basic recorded as .book"
  let envLibChunk := libraries.addEntry envLibBook (`TranscribedLib.Basic, .chunk)
  unless (libraries.getState envLibBook).size == (libraries.getState envLibChunk).size do
    throw <| IO.userError "expected identical libraries.size after overwrite"
  let sLibChunk ← runScopeIn envLibChunk
  unless sLibChunk.libraries.get? `TranscribedLib.Basic == some .chunk do
    throw <| IO.userError "cached libraries map hid in-place kind overwrite"

  -- Same imported environment, and one declaration more that transcribes a result, or that was refused for one.
  let tag := (`TranscribedLib.plainTheorem, `mine)
  for (what, tagged) in [
      ("a transcription", Arta.Transcription.extension.addEntry envNoTrans tag),
      ("a refused transcription", Arta.Transcription.failedOverlapTagPairs.setState envNoTrans #[tag])] do
    unless (← runScopeIn envNoTrans).overlapTargets.isEmpty do
      throw <| IO.userError s!"expected no library transcribed before {what}"
    unless (← runScopeIn tagged).overlapTargets == #[`TranscribedLib] do
      throw <| IO.userError s!"the cached scope hid {what}"
  return 0
"""
        probe_path = self.src_dir / "ScopeCacheProbe.lean"
        probe_path.write_text(probe_source)
        proc = self._run_lean_in_ws("--run", str(probe_path))
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def _compile_field_data_fixture(self) -> None:
        """Compile FieldData and external chunk FixtureChunks.FieldFixture, in which the option
        `backward.whnf.reducibleClassField` decides whether class `UsesPick` carries a proof."""
        if (self.lib_dir / "FixtureChunks" / "FieldFixture.olean").exists():
            return
        field_data_source = """namespace FieldData

structure ProofBox : Type where
  proof : True

class Pick : Type 1 where
  T : Type

attribute [reducible] Pick.T

instance instPick : Pick where
  T := ProofBox

class UsesPick : Type where
  box : Pick.T

instance instUsesPick : UsesPick where
  box := ⟨trivial⟩

class Stable : Type where
  proof : True

theorem loose (n : Nat) : n = n := rfl

end FieldData
"""
        (self.src_dir / "FieldData.lean").write_text(field_data_source)
        self._compile_module("FieldData.lean", "FieldData.olean")

        field_chunk_source = """import ArtaReader.ScopeRegistry
import FieldData

namespace FixtureChunks.FieldFixture

arta_chunk external

arta_plumbing "class field pattern"
  classes in FieldData

theorem usePick (_b : FieldData.UsesPick) (n : Nat) : n = n := rfl

end FixtureChunks.FieldFixture
"""
        chunk_path = self.src_dir / "FixtureChunks" / "FieldFixture.lean"
        chunk_path.parent.mkdir(parents=True, exist_ok=True)
        chunk_path.write_text(field_chunk_source)
        self._compile_module(
            "FixtureChunks/FieldFixture.lean",
            "FixtureChunks/FieldFixture.olean",
        )

    def _compile_pattern_data_fixture(self) -> None:
        """Compile PatternData and external chunk FixtureChunks.PatternFixture, in which class `B`
        carries a proof only where the caller lets `Alias` unfold."""
        if (self.lib_dir / "FixtureChunks" / "PatternFixture.olean").exists():
            return
        pattern_data_source = """namespace PatternData

structure ProofBox : Type where
  proof : True

@[reducible] def Alias : Type := ProofBox

class A : Type where
  proof : True

class B : Type where
  box : Alias

instance instB : B where
  box := ⟨trivial⟩

def unregistered : ProofBox := ⟨trivial⟩

end PatternData
"""
        (self.src_dir / "PatternData.lean").write_text(pattern_data_source)
        self._compile_module("PatternData.lean", "PatternData.olean")

        pattern_chunk_source = """import ArtaReader.ScopeRegistry
import PatternData

namespace FixtureChunks.PatternFixture

arta_chunk external

arta_plumbing "custom unfold pattern"
  classes in PatternData

end FixtureChunks.PatternFixture
"""
        chunk_path = self.src_dir / "FixtureChunks" / "PatternFixture.lean"
        chunk_path.parent.mkdir(parents=True, exist_ok=True)
        chunk_path.write_text(pattern_chunk_source)
        self._compile_module(
            "FixtureChunks/PatternFixture.lean",
            "FixtureChunks/PatternFixture.olean",
        )

    def test_r3_f9_all_three_g2_fixtures_migrated_with_consent_on_negatives(self) -> None:
        """A book on each of the three external fixture chunks is refused without consent for that
        reason alone, passes with it and its disclosures, and, where the scope check refuses it, is
        still refused with consent for that check's reason and no other."""
        self._compile_field_data_fixture()
        self._compile_pattern_data_fixture()
        transcribing = "arta_book source FixtureSource transcribing TranscribedLib"
        nat = "  Let n ∈ Nat\n"
        # (chunk, imports, directive, lemma body for the positive and negative books, the refusal's words)
        fixtures: tuple[tuple[str, str, str, str, str, str], ...] = (
            (
                "FixtureChunks.TranscribedPlumbingFixture",
                "import TranscribedLib.Basic\n",
                transcribing,
                f"{nat}  Then n = n\nProof\n  Then n = n, as desired\n"
                "    := FixtureChunks.TranscribedPlumbingFixture.usePropFact",
                f"{nat}  Then 0 = 0 ∧ n = n\nProof\n  Then 0 = 0 ∧ n = n, as desired\n"
                "    := FixtureChunks.TranscribedPlumbingFixture.usePropFact",
                "a result of `TranscribedLib`, which the book transcribes",
            ),
            (
                "FixtureChunks.FieldFixture",
                "",
                "arta_book",
                f"{nat}  Then n = n\nProof\n  Then n = n, as desired\n"
                "    := FixtureChunks.FieldFixture.usePick FieldData.instUsesPick n",
                f"{nat}  Then n = n\nProof\n  Then n = n, as desired\n"
                "    := FieldData.loose n",
                "FieldData.loose",
            ),
            (
                "FixtureChunks.PatternFixture",
                "",
                "arta_book",
                "  PatternData.instB = PatternData.instB\nProof\n"
                "  Then PatternData.instB = PatternData.instB, as desired\n    := rfl",
                "  PatternData.unregistered = PatternData.unregistered\nProof\n"
                "  Then PatternData.unregistered = PatternData.unregistered, as desired\n    := rfl",
                "data that holds proofs from `PatternData`",
            ),
        )
        for index, (chunk, imports, directive, positive, negative, refusal) in enumerate(fixtures):
            for kind, lemma in (("Positive", positive), ("Negative", negative)):
                name = f"Consent{kind}{index}"
                path = self.src_dir / f"{name}.lean"
                path.write_text(
                    f"import ArtaReader\nimport {chunk}\n{imports}\nnamespace {name}\n\n"
                    f"{directive}\n\nLemma claim\n{lemma}\n\nend {name}\n"
                )
                with self.subTest(chunk=chunk, book=kind, consent=False):
                    res = self._run_tool("check", str(path), "--json")
                    self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                    record = json.loads(res.stdout)
                    codes = [r["code"] for r in record["reasons"]]
                    self.assertIn("external-chunk", codes, record)
                    if kind == "Positive":
                        self.assertEqual(codes, ["external-chunk"], record)
                        self.assertEqual(record["stages"], dict(BOOK, scope="failed"), record)
                with self.subTest(chunk=chunk, book=kind, consent=True):
                    res = self._run_check(path, "--json")
                    record = json.loads(res.stdout)
                    self.assertEqual(record["scope"], "book (external chunks)", record)
                    self.assertEqual(record["externalChunks"], [chunk], record)
                    if kind == "Positive":
                        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                        self.assertEqual(record["stages"], BOOK, record)
                        self.assertEqual(record["externalChunkChecking"], "consent-only", record)
                        self.assertIn(f"  external chunk trusted: {chunk}", record["qualifications"])
                    else:
                        self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                        self.assertNotIn("external-chunk", [r["code"] for r in record["reasons"]])
                        self.assertNotIn("externalChunkChecking", record)
                        self.assertTrue(
                            any(refusal in r["message"] for r in record["reasons"]), record
                        )

    def test_pattern_classes_cli_follows_reducible_class_field_option(self) -> None:
        """Four separate strict CLI runs setting `backward.whnf.reducibleClassField` before an `rfl`
        lemma and again before using `FieldData.instUsesPick`; the earlier lemma's option must never
        decide the later one. No book may set it, so each is refused for the option too, twice."""
        self._compile_field_data_fixture()

        book_template = """import ArtaReader
import FixtureChunks.FieldFixture

namespace FieldCheck

arta_book

set_option backward.whnf.reducibleClassField {first_flag}
Lemma warm
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

set_option backward.whnf.reducibleClassField {second_flag}
Lemma use_pick
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := FixtureChunks.FieldFixture.usePick FieldData.instUsesPick n

end FieldCheck
"""
        cases: tuple[tuple[str, bool, bool], ...] = (
            ("SameTrue", True, True),
            ("WarmTrue", False, True),
            ("SameFalse", False, False),
            ("WarmFalse", True, False),
        )
        for label, first_flag, second_flag in cases:
            with self.subTest(case=label, at_rfl=first_flag, at_use=second_flag):
                book_path = self.src_dir / f"Field{label}.lean"
                book_path.write_text(
                    book_template.format(
                        first_flag="true" if first_flag else "false",
                        second_flag="true" if second_flag else "false",
                    )
                )
                res = self._run_check(book_path, "--prose-strict", "--junk=fail", "--json")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                record = json.loads(res.stdout)
                self.assertEqual(record["status"], "defective", record)
                self.assertEqual(
                    record["stages"],
                    {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    record,
                )
                reasons = record["reasons"]
                self.assertIsInstance(reasons, list, record)
                assert isinstance(reasons, list)
                for_the_option = [r for r in reasons if r["code"] == "setup"]
                self.assertEqual(len(for_the_option), 2, record)
                for reason in for_the_option:
                    self.assertIn("may not set the option `backward.whnf.reducibleClassField`", reason["message"])
                at_the_use = [r for r in reasons if r["code"] != "setup"]
                self.assertEqual(len(at_the_use), 0 if second_flag else 1, record)
                for reason in at_the_use:
                    self.assertIn("FieldData.instUsesPick", reason["message"])
                    self.assertIn("data that holds proofs from `FieldData`", reason["message"])

    def test_pattern_classes_matches_fresh_across_reducible_class_field_pairs(self) -> None:
        """The classes that carry proofs are computed on every call, under the options in force
        there: for all four (first, second) pairs of `backward.whnf.reducibleClassField`, compare
        `Arta.Prerequisites.scope` against fresh `scopeIn env none` in separate Meta states with the
        same environment, and verify static Scope tables stay cached."""
        self._compile_field_data_fixture()

        probe_source = """import ArtaReader.Prerequisites
import FixtureChunks.FieldFixture

open Lean Meta Arta.Prerequisites

private def parseBool (s : String) : IO Bool := do
  match s with
  | "true" => return true
  | "false" => return false
  | _ => throw <| IO.userError s!"expected true/false, got {s}"

private def runWithFlag {α : Type} (env : Environment) (flag : Bool) (x : MetaM α) : IO α := do
  let options : Options := ({} : Options).setBool `backward.whnf.reducibleClassField flag
  let ctx : Core.Context := { fileName := "field-flags-probe", fileMap := default, options }
  let ((a, _), _) ← (x.run {} {}).toIO ctx { env }
  return a

private def checkStep (env : Environment) (flag : Bool) : IO Scope := do
  let cached ← runWithFlag env flag Arta.Prerequisites.scope
  let fresh ← runWithFlag env flag (Arta.Prerequisites.scopeIn env none)
  unless cached.patternClasses.contains ``FieldData.Stable &&
      fresh.patternClasses.contains ``FieldData.Stable do
    throw <| IO.userError s!"flag={flag}: expected FieldData.Stable in both patternClasses"
  unless cached.patternClasses.contains ``FieldData.UsesPick == flag do
    throw <| IO.userError s!"flag={flag}: cached UsesPick={cached.patternClasses.contains ``FieldData.UsesPick}, expected {flag}"
  unless fresh.patternClasses.contains ``FieldData.UsesPick == flag do
    throw <| IO.userError s!"flag={flag}: fresh UsesPick={fresh.patternClasses.contains ``FieldData.UsesPick}, expected {flag}"
  unless cached.patternClasses.toList == fresh.patternClasses.toList do
    throw <| IO.userError s!"flag={flag}: cached and fresh patternClasses disagree"
  let kind ← runWithFlag env flag (kindOf ``FieldData.instUsesPick)
  unless kind == .proofData do
    throw <| IO.userError s!"flag={flag}: expected instUsesPick kind .proofData, got {repr kind}"
  let cachedAdm ← runWithFlag env flag (cached.admit {} ``FieldData.instUsesPick)
  let freshAdm ← runWithFlag env flag (fresh.admit {} ``FieldData.instUsesPick)
  unless describeAdmission cachedAdm == describeAdmission freshAdm do
    throw <| IO.userError s!"flag={flag}: cached admission ({describeAdmission cachedAdm}) != fresh ({describeAdmission freshAdm})"
  if flag then
    unless cachedAdm matches .ok (.plumbing _) do
      throw <| IO.userError s!"flag=true: expected plumbing, got {describeAdmission cachedAdm}"
  else
    unless cachedAdm matches .error (.outside .proofData `FieldData) do
      throw <| IO.userError s!"flag=false: expected outside proofData FieldData, got {describeAdmission cachedAdm}"
  -- Verify static tables match fresh computation as well.
  unless cached.module == fresh.module &&
      cached.moduleIndex? == fresh.moduleIndex? &&
      cached.isBook == fresh.isBook &&
      cached.moduleNames == fresh.moduleNames &&
      cached.loaded?.isNone && fresh.loaded?.isNone &&
      cached.arta.toList == fresh.arta.toList &&
      cached.libraries.toList == fresh.libraries.toList &&
      cached.transcribed == fresh.transcribed &&
      cached.theories.size == fresh.theories.size &&
      cached.theoryConstants.toList == fresh.theoryConstants.toList &&
      cached.plumbing.size == fresh.plumbing.size &&
      cached.plumbingNames.toList == fresh.plumbingNames.toList &&
      cached.plumbingInstances.toList == fresh.plumbingInstances.toList &&
      cached.sourceNames.toList == fresh.sourceNames.toList &&
      cached.transcriptions.toList == fresh.transcriptions.toList do
    throw <| IO.userError s!"flag={flag}: cached and fresh static Scope tables disagree"
  return cached

unsafe def main (args : List String) : IO UInt32 := do
  let [s1, s2] := args | throw <| IO.userError "expected two boolean arguments"
  let flag1 ← parseBool s1
  let flag2 ← parseBool s2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `ArtaReader },
    { module := `FixtureChunks.FieldFixture }
  ] {} (loadExts := true)
  let env := libraries.addEntry (env.setMainModule `_stdin) (`_stdin, .book)
  let s1Scope ← checkStep env flag1
  let s2Scope ← checkStep env flag2
  -- Confirm the static tables stayed cached across both calls on the same environment.
  unless ptrAddrUnsafe s1Scope.moduleNames == ptrAddrUnsafe s2Scope.moduleNames &&
      ptrAddrUnsafe s1Scope.arta == ptrAddrUnsafe s2Scope.arta &&
      ptrAddrUnsafe s1Scope.libraries == ptrAddrUnsafe s2Scope.libraries &&
      ptrAddrUnsafe s1Scope.theories == ptrAddrUnsafe s2Scope.theories &&
      ptrAddrUnsafe s1Scope.theoryConstants == ptrAddrUnsafe s2Scope.theoryConstants &&
      ptrAddrUnsafe s1Scope.plumbing == ptrAddrUnsafe s2Scope.plumbing &&
      ptrAddrUnsafe s1Scope.plumbingNames == ptrAddrUnsafe s2Scope.plumbingNames &&
      ptrAddrUnsafe s1Scope.plumbingInstances == ptrAddrUnsafe s2Scope.plumbingInstances &&
      ptrAddrUnsafe s1Scope.sourceNames == ptrAddrUnsafe s2Scope.sourceNames do
    throw <| IO.userError "expected static Scope tables to remain cached across hits"
  return 0
"""
        probe_path = self.src_dir / "FieldFlagsProbe.lean"
        probe_path.write_text(probe_source)

        pairs: tuple[tuple[str, bool, bool], ...] = (
            ("true_then_true", True, True),
            ("false_then_true", False, True),
            ("false_then_false", False, False),
            ("true_then_false", True, False),
        )
        for label, flag1, flag2 in pairs:
            with self.subTest(pair=label):
                proc = self._run_lean_in_ws(
                    "--run",
                    str(probe_path),
                    "true" if flag1 else "false",
                    "true" if flag2 else "false",
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_pattern_classes_matches_fresh_under_withCanUnfoldPred(self) -> None:
        """The classes that carry proofs also follow what the caller lets unfold: `withCanUnfoldPred`
        probe in both directions with the same environment, comparing `Arta.Prerequisites.scope`
        against fresh `scopeIn env none`."""
        self._compile_pattern_data_fixture()

        probe_source = """import ArtaReader.Prerequisites
import FixtureChunks.PatternFixture

open Lean Meta Arta.Prerequisites

private def parseBool (s : String) : IO Bool := do
  match s with
  | "true" => return true
  | "false" => return false
  | _ => throw <| IO.userError s!"expected true/false, got {s}"

private def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "pattern-unfold-probe", fileMap := default }
  let ((a, _), _) ← (x.run {} {}).toIO ctx { env }
  return a

private def withUnfoldSetting {α : Type} (blockAlias : Bool) (x : MetaM α) : MetaM α :=
  if blockAlias then
    withCanUnfoldPred (fun _ info => pure (info.name != ``PatternData.Alias)) x
  else
    x

private def checkStep (env : Environment) (blockAlias : Bool) : IO Scope := do
  let cached ← runMeta env (withUnfoldSetting blockAlias Arta.Prerequisites.scope)
  let fresh ← runMeta env (withUnfoldSetting blockAlias (Arta.Prerequisites.scopeIn env none))
  let expectB := !blockAlias
  unless cached.patternClasses.contains ``PatternData.A &&
      fresh.patternClasses.contains ``PatternData.A do
    throw <| IO.userError s!"blockAlias={blockAlias}: expected PatternData.A in both patternClasses"
  unless cached.patternClasses.contains ``PatternData.B == expectB do
    throw <| IO.userError s!"blockAlias={blockAlias}: cached B={cached.patternClasses.contains ``PatternData.B}, expected {expectB}"
  unless fresh.patternClasses.contains ``PatternData.B == expectB do
    throw <| IO.userError s!"blockAlias={blockAlias}: fresh B={fresh.patternClasses.contains ``PatternData.B}, expected {expectB}"
  unless cached.patternClasses.toList == fresh.patternClasses.toList do
    throw <| IO.userError s!"blockAlias={blockAlias}: cached and fresh patternClasses disagree"
  let kind ← runMeta env (kindOf ``PatternData.instB)
  unless kind == .proofData do
    throw <| IO.userError s!"blockAlias={blockAlias}: expected instB kind .proofData, got {repr kind}"
  let cachedAdm ← runMeta env (cached.admit {} ``PatternData.instB)
  let freshAdm ← runMeta env (fresh.admit {} ``PatternData.instB)
  unless describeAdmission cachedAdm == describeAdmission freshAdm do
    throw <| IO.userError s!"blockAlias={blockAlias}: cached admission ({describeAdmission cachedAdm}) != fresh ({describeAdmission freshAdm})"
  if expectB then
    unless cachedAdm matches .ok (.plumbing _) do
      throw <| IO.userError s!"blockAlias=false: expected plumbing, got {describeAdmission cachedAdm}"
  else
    unless cachedAdm matches .error (.outside .proofData `PatternData) do
      throw <| IO.userError s!"blockAlias=true: expected outside proofData PatternData, got {describeAdmission cachedAdm}"
  return cached

unsafe def main (args : List String) : IO UInt32 := do
  let [s1, s2] := args | throw <| IO.userError "expected two boolean arguments"
  let block1 ← parseBool s1
  let block2 ← parseBool s2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `ArtaReader },
    { module := `FixtureChunks.PatternFixture }
  ] {} (loadExts := true)
  let env := libraries.addEntry (env.setMainModule `_stdin) (`_stdin, .book)
  let s1Scope ← checkStep env block1
  let s2Scope ← checkStep env block2
  unless ptrAddrUnsafe s1Scope.plumbing == ptrAddrUnsafe s2Scope.plumbing &&
      ptrAddrUnsafe s1Scope.libraries == ptrAddrUnsafe s2Scope.libraries &&
      ptrAddrUnsafe s1Scope.plumbingInstances == ptrAddrUnsafe s2Scope.plumbingInstances do
    throw <| IO.userError "expected static Scope tables to remain cached across withCanUnfoldPred calls"
  return 0
"""
        probe_path = self.src_dir / "PatternUnfoldProbe.lean"
        probe_path.write_text(probe_source)

        for label, block1, block2 in (
            ("allow_then_block", False, True),
            ("block_then_allow", True, False),
        ):
            with self.subTest(direction=label):
                proc = self._run_lean_in_ws(
                    "--run",
                    str(probe_path),
                    "true" if block1 else "false",
                    "true" if block2 else "false",
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)


class ShippedPatternClassesTests(unittest.TestCase):
    """The classes that the shipped chunks' patterns name, which every justification decides again."""

    def test_classes_are_those_of_a_plain_loop_and_cheap_to_decide(self) -> None:
        """`patternClasses` answers as the plain loop written out in the probe, for every pattern of
        every shipped chunk. A project that does not build the checker's package has Lean interpret
        the checker, and Lean counts the work against the author's limit, 200,000 thousand
        heartbeats, at every justification. All the patterns together stay under 1.5% of it: books
        that had compiled ran out when one decision took 3%."""
        chunks = [
            ".".join(path.relative_to(CHECKER).with_suffix("").parts)
            for path in sorted((CHECKER / "ArtaReader" / "Almanac").rglob("*.lean"))
        ]
        built = run(
            ["lake", "build", *(f"+{chunk}" for chunk in chunks)],
            cwd=CHECKER, text=True, capture_output=True)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        probe = """import ArtaReader.Prerequisites

open Lean Meta Arta.Prerequisites

def plainLoop (modules : Array Name) : MetaM (Array Name × Array (Name × String)) := do
  let env ← getEnv
  let mut admitted := #[]
  let mut refused := #[]
  for index in [0:env.header.moduleNames.size] do
    unless modules.any (·.isPrefixOf env.header.moduleNames[index]!) do continue
    for name in env.header.moduleData[index]!.constNames do
      unless isClass env name do continue
      match ← patternRefusal name with
      | some why => refused := refused.push (name, why)
      | none => admitted := admitted.push name
  return (admitted, refused)

unsafe def main (chunks : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (chunks.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let decided : MetaM Json := do
    let mut patterns := 0
    let mut differing := #[]
    let mut cost := 0
    for entry in plumbingExtension.getState env do
      let .classes modules _ := entry.rule | continue
      let start ← IO.getNumHeartbeats
      let classes ← patternClasses modules
      cost := cost + ((← IO.getNumHeartbeats) - start)
      patterns := patterns + 1
      unless classes == (← plainLoop modules) do
        differing := differing.push s!"{entry.chunk}: {entry.description}"
    return Json.mkObj [("patterns", toJson patterns), ("differing", toJson differing),
      ("thousandHeartbeats", toJson (cost / 1000))]
  let context : Core.Context := { fileName := "pattern-classes", fileMap := default, maxHeartbeats := 0 }
  let ((found, _), _) ← (decided.run {} {}).toIO context { env }
  IO.println found.compress
  return 0
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "PatternClasses.lean"
            path.write_text(probe)
            res = run(
                ["lake", "env", "lean", "--run", str(path), *chunks],
                cwd=CHECKER, text=True, capture_output=True)
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        found = json.loads(res.stdout)
        self.assertGreater(found["patterns"], 0, found)
        self.assertEqual(found["differing"], [], found)
        self.assertLess(found["thousandHeartbeats"], 3000, found)


if __name__ == "__main__":
    unittest.main()
