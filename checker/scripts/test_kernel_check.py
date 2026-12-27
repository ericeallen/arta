"""Controls for what an accepted verdict says of Lean's kernel, and of a project's own options.

`accepted` means that the kernel, asked by the check itself, accepted every declaration the file adds
but those declared `unsafe`, an axiom among them, and `partial` definitions: Lean also adds
declarations that the kernel never saw. No Arta item is built while Lean's `debug.skipKernelTC` is on,
a verdict names each check that the project's lakefile relaxes, and a failure that is only collected
still fails the check.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_kernel_check
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import tempfile
from typing import ClassVar
import unittest

from ArtaCore import processes
from scripts.external_manifest import CHECKER, init_external_workspace

TOOL = CHECKER / "arta-lean"
STOPPED = {"frontend": "failed", "validation": "unreached", "scope": "unreached"}
PASSED = {"frontend": "passed", "validation": "passed", "scope": "passed"}
OPTION = "`debug.skipKernelTC` is on"
# Each check loads the library, so a few run side by side.
WORKERS = 4

# Two commands that add a constant without asking the kernel, as a package of macros could:
# `assume_result` a theorem, which rests on itself if it is given no proof, and `assume_value` a
# definition. A draft may define them or import them; a book may do neither.
UNCHECKED = """\
syntax "assume_result " ident " : " term (" from " term)? : command

open Lean Elab Command in
elab_rules : command
  | `(assume_result $name : $type $[from $proof?]?) => do
    let name := (← getCurrNamespace) ++ name.getId
    let declaration ← liftTermElabM do
      let type ← Term.elabTermAndSynthesize type none
      let value ← match proof? with
        | some proof => Term.elabTermAndSynthesize proof type
        | none => pure (mkConst name)
      return Declaration.thmDecl { name, levelParams := [], type, value }
    match (← getEnv).addDeclCore 0 0 declaration none (doCheck := false) with
    | .ok env => setEnv env
    | .error _ => throwError "not added"

open Lean Elab Command in
elab "assume_value " name:ident " : " type:term " from " value:term : command => do
  let name := (← getCurrNamespace) ++ name.getId
  let declaration ← liftTermElabM do
    let type ← Term.elabTermAndSynthesize type none
    let value ← Term.elabTermAndSynthesize value none
    return Declaration.defnDecl
      { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 0 0 declaration none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "not added"
"""

FALSE = """\
Theorem one_is_two
  (1 : Nat) = 2
Proof
  Then (1 : Nat) = 2, as desired
    := by decide +kernel"""

USES_FALSE = """\
Theorem two_is_one
  (2 : Nat) = 1
Proof
  By one_is_two, (2 : Nat) = 1, as desired
    := one_is_two.symm"""

REFLEXIVE = """\
Theorem reflexive
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl"""

SKIP = "set_option debug.skipKernelTC true"

# A proof, and a definition, that turn the option on for a part of themselves.
SKIPS_INSIDE = ('set_option arta.justification.structural "off"\n\n'
                + FALSE.replace("by decide", f"by {SKIP} in decide"))
SKIPS_IN_A_TERM = f"""\
/-- Two, by a bound that is false. -/
def two : Fin 2 :=
  {SKIP} in ⟨2, by decide +kernel⟩"""

# A relation declared to be an identification, and then an adoption of it: each adds theorems of its
# own, with no heading.
IDENTIFIED = """\
open Arta.Almanac.Sets

/-- The natural numbers under another name. -/
structure Copy where
  val : Nat

instance : Coe Copy Nat := ⟨Copy.val⟩

theorem val_injective : Function.Injective Copy.val :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg Copy.mk h

Definition embedding
  Let X be a set
  Let Y be a set
  Let f : X → Y
  X is an embedding of Y via f iff Function.Injective f

arta_identification embedding"""

ADOPTED = f"""\
{IDENTIFIED}

Theorem copy_embedded
  Copy is an embedding of Nat via Copy.val
Proof
  By val_injective, Function.Injective Copy.val, as desired
    := val_injective

Throughout, we think of Copy as an embedding of Nat"""

# A definition with a proof argument, and the wrapper that `@[fills_proofs]` defines for it.
WRAPPED = """\
/-- The difference of two numbers, the second no larger. -/
def difference (m n : Nat) (_ : n ≤ m) : Nat := m - n

namespace Filled

attribute [fills_proofs] difference

end Filled"""

# A term that proves its claim by a lemma of the theorem's own, which it adds unchecked.
TRUSTING = """\
open Lean Elab Term in
elab "trust_me" : term <= type => do
  let some owner ← getDeclName? | throwError "no declaration"
  let name := owner ++ `_trusted
  let value : Expr := .const ``True.intro []
  let declaration := Declaration.thmDecl { name, levelParams := [], type, value }
  match (← getEnv).addDeclCore 0 0 declaration none (doCheck := false) with
  | .ok env => setEnv env; return mkConst name
  | .error _ => throwError "not added"

set_option arta.justification.structural "off"

set_option maxHeartbeats 400000 in
""" + FALSE.replace("by decide +kernel", "trust_me")

# What an ordinary book holds: mutual, structural and well-founded recursion, a `where` clause, a
# structure, an instance, a private lemma, and theorems.
ORDINARY = """\
mutual

/-- Whether a number is even. -/
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n

/-- Whether a number is odd. -/
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n

end

/-- Twice a number, counted up. -/
def double (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, total => total
    | m + 1, total => go m (total + 2)

/-- How often a number can be halved before it is below two. -/
def halvings (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + halvings (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_of_not_lt h)) Nat.one_lt_two

/-- Two bounds. -/
structure Interval where
  low : Nat
  high : Nat

instance : Inhabited Interval := ⟨⟨0, 1⟩⟩

private theorem isEven_zero : isEven 0 = true := by
  Then isEven 0 = true, as desired
    := rfl

Theorem double_zero
  double 0 = 0
Proof
  Then double 0 = 0, as desired
    := rfl

Theorem even_zero
  isEven 0 = true
Proof
  By isEven_zero, isEven 0 = true, as desired
    := isEven_zero"""


def book(name: str, body: str, imports: str = "import ArtaReader",
         directive: str = "arta_book\n\n") -> str:
    return f"{imports}\n\nnamespace {name}\n\n{directive}{body}\n\nend {name}\n"


NATURALS = "import ArtaReader\nimport ArtaReader.Almanac.LeanLibrary.Nat"
SETS = "import ArtaReader\nimport ArtaReader.Almanac.Identifications"
ORDINARY_BOOK = book("Ordinary", ORDINARY, NATURALS)


def draft(body: str, imports: str = "import ArtaReader") -> str:
    """A file that is no book, whose own commands may run code."""
    return book("Kernel", body, imports, directive="")


@dataclass(frozen=True)
class Refused:
    """A file that must be refused with one reason: its `code`, at the line that begins with `at`,
    in a message that has each of `says`. A reason beside it is one whose code `beside` names."""

    source: str
    code: str
    at: str
    says: tuple[str, ...]
    flags: tuple[str, ...] = ()
    beside: tuple[str, ...] = ()

    def line(self) -> int:
        [line] = [number for number, text in enumerate(self.source.splitlines(), 1)
                  if text.startswith(self.at)]
        return line


# A false theorem that the kernel never saw, and a proof that uses it.
ASSUMED = draft(f"{UNCHECKED}\nassume_result one_is_two : (1 : Nat) = 2 from True.intro\n\n"
                f"{USES_FALSE}")

# Logs an error and marks it as one that Lean has shown already, which it has not.
MARKS_AN_ERROR = """\
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.logError "probe"
  discard Lean.Core.getAndEmptyMessageLog"""

# Adds an imported theorem again, with the import's statement and itself for a proof.
ADDS_AN_IMPORT_AGAIN = """\
open Lean

run_cmd do
  let env ← getEnv
  let some (.thmInfo imported) := env.find? `Nat.succ_ne_zero | throwError "missing"
  let again := Declaration.thmDecl { imported with value := mkConst imported.name }
  let .ok env := env.addDeclCore 0 0 again none (doCheck := false) | throwError "not added"
  setEnv env"""


# Adds a theorem that later commands see, and never sends it to the kernel.
ADDS_A_GHOST = """\
open Lean

run_cmd do
  let job ← (← getEnv).addConstAsync `ghost .thm
  let declaration := Declaration.thmDecl
    { name := `ghost, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  let .ok env := job.asyncEnv.addDeclCore 0 0 declaration none (doCheck := false)
    | throwError "not added"
  job.commitConst env
  setEnv job.mainEnv

#check ghost"""

# A definition under a name that the check could ask the kernel by, and that no source text can write.
TAKES_A_NAME = """\
import ArtaReader

open Lean

run_cmd Elab.Command.liftCoreM <| addDecl <| .defnDecl {
  name := .num `Arta.KernelCheck.trial INDEX, levelParams := [], type := mkConst ``Nat
  value := mkNatLit 0, hints := .abbrev, safety := .safe }
"""


def under_an_imported_name(commands: str, command: str) -> str:
    """A draft that defines `commands` and then runs `command` outside its namespace."""
    return draft(f"{commands}\nend Kernel\n\n{command}\n\nnamespace Kernel\n\n{REFLEXIVE}")


DRAFT = ("--not-a-book",)
# Beside the kernel's reason, the option itself is refused, except in a justification: no text may set it.
NO_OPTION = ("setup",)
IMPORTED_NAME = ("`Nat.succ_ne_zero`", "already")
REFUSED: Mapping[str, Refused] = {
    # The option, however it is set, around a false theorem and around a true one.
    "option for the rest of a book": Refused(
        book("Kernel", f"{SKIP}\n\n{FALSE}"), "frontend", "Theorem one_is_two", (OPTION,), (), NO_OPTION),
    "option around one theorem": Refused(
        book("Kernel", f"{SKIP} in\n{FALSE}\n\n{REFLEXIVE}"), "frontend", "Theorem one_is_two",
        (OPTION,), (), NO_OPTION),
    "option in a draft": Refused(
        draft(f"{SKIP}\n\n{FALSE}"), "frontend", "Theorem one_is_two", (OPTION,), DRAFT, NO_OPTION),
    "option set by a macro": Refused(
        draft('macro "quietly " c:command : command =>\n'
              f"  `(command| {SKIP} in $c)\n\nquietly {FALSE}"),
        "frontend", "quietly Theorem", (OPTION,), DRAFT, NO_OPTION),
    "option around a true theorem": Refused(
        book("Kernel", f"{SKIP} in\n{REFLEXIVE}"), "frontend", "Theorem reflexive",
        (OPTION, "Remove the option", "lakefile", "split the step"), (), NO_OPTION),
    "option around a definition": Refused(
        book("Kernel", f"{SKIP} in\nDefinition twice\n  Let n ∈ Nat\n  Define twice n = n + n"),
        "frontend", "Definition", (OPTION,), (), NO_OPTION),
    "option around a plain Lean definition": Refused(
        book("Kernel", f"{SKIP} in\ndef two : Nat := 2\n\n{REFLEXIVE}"),
        "frontend", "def two", (OPTION,), (), NO_OPTION),
    "option around an identification": Refused(
        draft(IDENTIFIED.replace("arta_identification", f"{SKIP} in\narta_identification"), SETS),
        "frontend", "arta_identification", (OPTION,), DRAFT, NO_OPTION),
    "option around an adoption": Refused(
        draft(ADOPTED.replace("Throughout", f"{SKIP} in\nThroughout"), SETS),
        "frontend", "Throughout", (OPTION,), DRAFT, NO_OPTION),
    "option around a wrapper": Refused(
        draft(WRAPPED.replace("attribute", f"{SKIP} in\nattribute")),
        "frontend", "attribute", (OPTION,), DRAFT, NO_OPTION),
    "option inside a justification": Refused(
        book("Kernel", SKIPS_INSIDE), "frontend", f"    := by {SKIP}", (OPTION,)),
    "option inside a plain Lean definition": Refused(
        book("Kernel", f"{SKIPS_IN_A_TERM}\n\n{REFLEXIVE}"), "frontend", f"  {SKIP}", (OPTION,), (), NO_OPTION),
    # Declarations that Lean code adds without asking the kernel.
    "unchecked false theorem": Refused(
        ASSUMED, "kernel", "assume_result", ("`Kernel.one_is_two`", "1 = 2"), DRAFT),
    # An error counts whether or not Lean takes it for reported.
    "error marked as reported": Refused(
        f"{ASSUMED}\n{MARKS_AN_ERROR}\n", "frontend", "run_cmd", ("probe",), DRAFT),
    "theorem that rests on itself": Refused(
        draft(f"{UNCHECKED}\nassume_result one_is_two : (1 : Nat) = 2\n\n{USES_FALSE}"),
        "kernel", "assume_result", ("Kernel.one_is_two",), DRAFT),
    "theorem that rests on an unsafe one": Refused(
        draft(f"{UNCHECKED}\nunsafe def oops : False := oops\n\n"
              f"assume_result one_is_two : (1 : Nat) = 2 from oops.elim\n\n{USES_FALSE}"),
        "kernel", "assume_result", ("`Kernel.one_is_two`", "unsafe", "Kernel.oops"), DRAFT),
    "ill-typed definition": Refused(
        draft(f"{UNCHECKED}\nassume_value helper : Nat from True.intro\n\n{REFLEXIVE}"),
        "kernel", "assume_value", ("`Kernel.helper`", "True"), DRAFT),
    # A constant under a name that an import holds, whatever its statement, proof or kind. Lean goes
    # on using the imported one, so nothing can rest on this one. But no kernel has accepted it.
    "false theorem under an imported name": Refused(
        under_an_imported_name(UNCHECKED, "assume_result Nat.succ_ne_zero : (1 : Nat) = 2"),
        "kernel", "assume_result", IMPORTED_NAME, DRAFT),
    "true theorem under an imported name": Refused(
        under_an_imported_name(
            UNCHECKED, "assume_result Nat.succ_ne_zero : (1 : Nat) = 1 from rfl"),
        "kernel", "assume_result", IMPORTED_NAME, DRAFT),
    "unsafe definition under an imported name": Refused(
        under_an_imported_name(UNCHECKED.replace("safety := .safe", "safety := .unsafe"),
                               "assume_value Nat.succ_ne_zero : Nat from 0"),
        "kernel", "assume_value", IMPORTED_NAME, DRAFT),
    "imported theorem that rests on itself": Refused(
        f"import ArtaReader\n\n{ADDS_AN_IMPORT_AGAIN}\n",
        "kernel", "run_cmd", IMPORTED_NAME, DRAFT),
    "theorem that the kernel never gets": Refused(
        f"import ArtaReader\n\n{ADDS_A_GHOST}\n", "kernel", "run_cmd", ("`ghost`", "never given"), DRAFT),
    # Its own form of term is one that formulas may have, which no file may add.
    "unchecked lemma inside a proof": Refused(
        draft(TRUSTING), "kernel", "Theorem one_is_two", ("`Kernel.one_is_two`", "1 = 2"), DRAFT, ("setup",)),
}


Job = Callable[[], subprocess.CompletedProcess[str]]


def in_parallel(jobs: Mapping[str, Job]) -> dict[str, subprocess.CompletedProcess[str]]:
    """What each job returns."""
    with processes.command_pool(WORKERS) as pool:
        futures = {key: pool.submit(job) for key, job in jobs.items()}
        return {key: future.result() for key, future in futures.items()}


def run(cwd: Path, *command: str | Path) -> subprocess.CompletedProcess[str]:
    return processes.run(command, cwd=cwd, text=True, capture_output=True)


def running(cwd: Path, *command: str | Path) -> Job:
    return lambda: run(cwd, *command)


class KernelCheckCase(unittest.TestCase):
    """What the tests below share. It holds no test."""

    root: ClassVar[Path]

    @classmethod
    def setUpClass(cls) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmpdir.cleanup)
        cls.root = Path(tmpdir.name).resolve()

    def record(self, code: int, res: subprocess.CompletedProcess[str]) -> dict[str, object]:
        """The JSON record of a check that must exit `code`."""
        self.assertEqual(res.returncode, code, res.stderr + res.stdout)
        record = json.loads(res.stdout)
        assert isinstance(record, dict)
        return record

    def assert_refused(self, case: Refused, res: subprocess.CompletedProcess[str]) -> None:
        record = self.record(1, res)
        self.assertEqual((record["status"], record["stages"]), ("defective", STOPPED), record)
        reasons = record["reasons"]
        assert isinstance(reasons, list)
        [reason] = [reason for reason in reasons if reason["code"] not in case.beside]
        self.assertEqual({reason["code"] for reason in reasons}, {case.code, *case.beside}, record)
        line = case.line()
        self.assertEqual(
            (reason["code"], reason["span"]), (case.code, {"line": line, "endLine": line}), record)
        for said in case.says:
            self.assertIn(said, reason["message"])


class SingleFileTests(KernelCheckCase):
    """Files checked from the checker's own package."""

    @classmethod
    def write(cls, name: str, source: str) -> Path:
        path = cls.root / f"{name.title().replace(' ', '').replace('-', '')}.lean"
        path.write_text(source)
        return path

    def test_what_the_kernel_has_not_accepted_is_refused(self) -> None:
        results = in_parallel({
            name: running(
                CHECKER, TOOL, "check", self.write(name, case.source), "--json", *case.flags)
            for name, case in REFUSED.items()})
        for name, case in REFUSED.items():
            with self.subTest(case=name):
                self.assert_refused(case, results[name])

    def test_no_name_is_kept_from_a_file(self) -> None:
        sources = {"trial": "import ArtaReader\n\ndef Arta.KernelCheck.trial : Nat := 0\n"} | {
            f"trial {index}": TAKES_A_NAME.replace("INDEX", str(index)) for index in (0, 1)}
        results = in_parallel({
            name: running(CHECKER, TOOL, "check", self.write(name, source), "--json", *DRAFT)
            for name, source in sources.items()})
        for name, res in results.items():
            with self.subTest(case=name):
                self.record(0, res)

    def test_an_ordinary_book_keeps_its_record(self) -> None:
        path = self.write("ordinary", ORDINARY_BOOK)
        record = self.record(0, run(CHECKER, TOOL, "check", path, "--json"))
        self.assertEqual(record, {
            "schemaVersion": 1, "track": "arta-lean", "trust": "cooperative", "mode": "F",
            "scope": "book", "target": str(path), "stages": PASSED, "qualifications": [
                "  Ordinary.halvings: uses Lean's library of ℕ (ArtaReader.Almanac.LeanLibrary.Nat)"],
            "optOuts": [], "standings": [], "reasons": [], "status": "accepted", "externalChunks": [],
            "summary": "3 sentences justified, proofs correspond to their text, standard axioms only",
        })


LIBRARY = '\n[[lean_lib]]\nname = "Book"\nsrcDir = "."\nroots = ["Book"]\n'
HIDDEN_SPLIT = """\
Theorem zero_or_positive
  Let n ∈ Nat
  Then n = 0 ∨ 0 < n
Proof
  Then n = 0 ∨ 0 < n, as desired
    := by
      cases n with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr (Nat.succ_pos m)"""
STAR = """\
Theorem star
  Let n ∈ Nat
  Then n * 0 = 0
Proof
  Then n * 0 = 0, as desired
    := rfl"""
VISIBLE_FALSE = """\
Theorem not_below_zero
  Let n ∈ Nat
  Suppose n < 0
  Then False
Proof
  By Nat.not_lt_zero, False, as desired
    := Nat.not_lt_zero n ‹n < 0›"""
WRONG_LAYOUT = """\
Theorem indented
  Let n ∈ Nat
  Then n = n → n = n
Proof
  Suppose n = n
    Then n = n, as desired
      := rfl"""


class ProjectTests(KernelCheckCase):
    """Files of projects whose lakefiles set options for the whole package."""

    # What each project's lakefile adds to `[leanOptions]`.
    projects: ClassVar[Mapping[str, str]] = {
        "plain": "",
        "skip": "debug.skipKernelTC = true\n",
        "off": 'weak.arta.justification.structural = "off"\nweak.arta.spelling = "off"\n',
        "collect": "weak.arta.collectFailures = true\n",
        "strict": "weak.arta.prose.strict = true\n",
        "lenient": "weak.arta.prose.strict = false\n",
        "quiet": ('weak.arta.names.trace = true\nweak.arta.cache = ""\n'
                  "weak.arta.junkValueWalkHeartbeats = 4000000\n"
                  "weak.arta.collectFailures = true\n"),
    }

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        for name, options in cls.projects.items():
            project = cls.root / name
            init_external_workspace(project, name, LIBRARY)
            lakefile = project / "lakefile.toml"
            text = lakefile.read_text()
            assert "[leanOptions]\n" in text
            lakefile.write_text(text.replace("[leanOptions]\n", f"[leanOptions]\n{options}"))

    @classmethod
    def write(cls, project: str, module: str, source: str) -> Path:
        path = cls.root / project / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        return path

    @classmethod
    def check(cls, project: str, module: str, body: str, *flags: str) -> Job:
        """A check, from the project's directory, of its module `module`, a book of `body`."""
        path = cls.write(project, module, book(module, body, NATURALS))
        return running(cls.root / project, TOOL, "check", path, "--json", *flags)

    @classmethod
    def build(cls, project: str, module: str) -> Job:
        return running(cls.root / project, "lake", "build", module)

    def test_an_option_of_the_lakefile_does_not_switch_the_kernel_off(self) -> None:
        self.write("skip", "Book.True", book("Book.True", REFLEXIVE))
        chapters = {"Book.Skipped": f"{SKIP} in\n{FALSE}", "Book.Inside": SKIPS_INSIDE,
                    "Book.Term": SKIPS_IN_A_TERM}
        for module, body in chapters.items():
            self.write("plain", module, book(module, body))
        builds = {f"build of {module}": self.build("plain", module) for module in chapters}
        results = in_parallel(builds | {
            "check": self.check("skip", "Book.False", FALSE),
            "build": self.build("skip", "Book.True")})
        with self.subTest(case="check"):
            self.assert_refused(
                Refused(book("Book.False", FALSE, NATURALS), "frontend", "Theorem one_is_two",
                        (OPTION, "lakefile")),
                results["check"])
        for case in ("build", *builds):
            with self.subTest(case=case):
                built = results[case]
                self.assertNotEqual(built.returncode, 0, built.stdout)
                self.assertIn(OPTION, built.stdout + built.stderr)

    def test_the_build_asks_the_kernel_whichever_part_of_the_reader_comes_last(self) -> None:
        declarations = {"One": "def two : Nat := 2", "Mutual": "mutual\n\ndef two : Nat := 2\n\nend"}
        modules = {
            f"Book.{part}{form}": f"import {part and 'ArtaReader.' + part or 'ArtaReader'}\n\n{{option}}{declared}\n"
            for part in ("", "ProofArguments", "RealizeCases", "Phase", "SkippedKernel")
            for form, declared in declarations.items()}
        for module, source in modules.items():
            self.write("plain", module, source.format(option=f"{SKIP} in\n"))
            self.write("plain", f"{module}Asked", source.format(option=""))
        built = in_parallel({name: self.build("plain", name)
                             for module in modules for name in (module, f"{module}Asked")})
        for module in modules:
            with self.subTest(module=module):
                self.assertIn(OPTION, built[module].stdout + built[module].stderr)
                self.assertNotEqual(built[module].returncode, 0)
                self.assertEqual(built[f"{module}Asked"].returncode, 0, built[f"{module}Asked"].stdout)

    def test_an_imported_command_does_not_go_round_the_kernel(self) -> None:
        self.write("plain", "Book.Unchecked", f"import Lean\n\n{UNCHECKED}")
        built = self.build("plain", "Book.Unchecked")()
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        source = draft(f"assume_result one_is_two : (1 : Nat) = 2 from True.intro\n\n{USES_FALSE}",
                       "import ArtaReader\nimport Book.Unchecked")
        path = self.write("plain", "Book.Assumed", source)
        self.assert_refused(
            Refused(source, "kernel", "assume_result", ("`Kernel.one_is_two`", "1 = 2")),
            run(self.root / "plain", TOOL, "check", path, "--json", *DRAFT))

    def test_a_verdict_names_a_check_that_an_imported_command_switches_off(self) -> None:
        structural = "arta.justification.structural"
        self.write("plain", "Book.Quiet",
                   f'import ArtaReader\n\nmacro "quiet" : command => `(set_option {structural} "off")\n')
        built = self.build("plain", "Book.Quiet")()
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        source = draft(f"quiet\n\n{HIDDEN_SPLIT}", f"{NATURALS}\nimport Book.Quiet")
        path = self.write("plain", "Book.Silent", source)
        record = self.record(0, run(self.root / "plain", TOOL, "check", path, "--json", *DRAFT))
        notes = record["optOuts"]
        assert isinstance(notes, list)
        [note] = notes
        self.assertEqual(note["text"], f'set_option {structural} "off"')
        self.assertEqual("quiet", source.splitlines()[note["span"]["line"] - 1])

    def test_a_verdict_names_what_the_lakefile_switches_off(self) -> None:
        results = in_parallel({
            "split": self.check("off", "Book.Hidden", HIDDEN_SPLIT),
            "star": self.check("off", "Book.Star", STAR),
            "split in a plain project": self.check("plain", "Book.Hidden", HIDDEN_SPLIT),
            "stricter": self.check("strict", "Book.Reflexive", REFLEXIVE),
            "options without effect": self.check("quiet", "Book.Reflexive", REFLEXIVE),
            "option without effect in the file": self.check(
                "plain", "Book.Collected", f"set_option arta.collectFailures true\n\n{REFLEXIVE}"),
        })
        for case in ("split", "star"):
            with self.subTest(case=case):
                record = self.record(0, results[case])
                self.assertEqual(record["qualifications"], [
                    '  opt-out, set by the lakefile: arta.justification.structural = "off"',
                    '  opt-out, set by the lakefile: arta.spelling = "off"'])
                self.assertEqual(str(record["summary"]).split("; ")[0], "passes with opt-outs")
        with self.subTest(case="split in a plain project"):
            self.record(1, results["split in a plain project"])
        for case in ("stricter", "options without effect", "option without effect in the file"):
            with self.subTest(case=case):
                record = self.record(0, results[case])
                self.assertEqual(record["qualifications"], [])
                self.assertNotIn("opt-out", str(record["summary"]))

    def test_a_lakefile_does_not_undo_a_flag(self) -> None:
        results = in_parallel({
            "plain": self.check("lenient", "Book.Plain", VISIBLE_FALSE),
            "strict": self.check("lenient", "Book.Strict", VISIBLE_FALSE, "--prose-strict")})
        self.assertEqual(self.record(0, results["plain"])["qualifications"], [])
        for reason in self.reasons(results["strict"]):
            self.assertIn("prose: visible False", reason)

    def test_a_collected_failure_still_fails_the_check(self) -> None:
        results = in_parallel({
            "plain": self.check("plain", "Book.Layout", WRONG_LAYOUT),
            "lakefile": self.check("collect", "Book.Layout", WRONG_LAYOUT),
            "file": self.check(
                "plain", "Book.Collecting",
                f"set_option arta.collectFailures true in\n{WRONG_LAYOUT}"),
        })
        [reason] = self.reasons(results["plain"])
        self.assertIn("unindent", reason)
        for case in ("lakefile", "file"):
            with self.subTest(case=case):
                [collected] = self.reasons(results[case])
                self.assertIn("unindent", collected)

    def reasons(self, res: subprocess.CompletedProcess[str]) -> list[str]:
        reasons = self.record(1, res)["reasons"]
        assert isinstance(reasons, list)
        return [str(reason["message"]) for reason in reasons]


if __name__ == "__main__":
    unittest.main()
