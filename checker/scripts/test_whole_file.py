"""Controls for a whole file: what stands in it is checked, or the verdict names it, or the file is refused.

Each text says for itself what is expected of it. A line that ends in `-- REFUSED words` must be refused, for a
reason that says the words, and one that ends in `-- NAMED words` must be named in the verdict. No other line may
be refused, and no other line named, so the lines without a mark are the controls of those that have one.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_whole_file
"""
from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
import re
from typing import Final
import unittest

from scripts.render.hazards import hazard_kind
from scripts.external_manifest import CHECKER
from scripts.test_kernel_check import (
    DRAFT, NATURALS, REFLEXIVE, TOOL, KernelCheckCase, book, draft, in_parallel, run, running)
from scripts.test_setup import theorem

MARK: Final = re.compile(r"-- (REFUSED|NAMED) (.+)$")
NAMED: Final = re.compile(r"^  (?:renaming|hidden name|proof in Lean|conjecture|another book|opt-out), line (\d+): ")

LAST_SENTENCE = "ends with its last sentence"
# What Lean lets follow a proof, and what an Arta proof ends without: each states or proves something that no
# sentence of the proof shows.
SUFFIXES = f"""\
{theorem("with_a_helper", "0 + m = m", "helper m  -- REFUSED helper", "  Let m ∈ Nat" + chr(10))}
where  -- REFUSED {LAST_SENTENCE}
  helper (m : Nat) : 0 + m = m := by
    induction m with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih

{theorem("2.1 under_a_number", "(2 : Nat) = 2")}
where  -- REFUSED {LAST_SENTENCE}
  unseen : (1 : Nat) + 1 = 2 := rfl

{theorem("with_a_measure", "(2 : Nat) = 2")}
termination_by 0  -- REFUSED {LAST_SENTENCE}

{theorem("with_a_descent", "(2 : Nat) = 2")}
decreasing_by exact Nat.zero_lt_one  -- REFUSED {LAST_SENTENCE}

Theorem two_facts
  the following hold:
    (a) (1 : Nat) + 1 = 2;
    (b) (2 : Nat) + 2 = 4
Proof of (a)
  Then (1 : Nat) + 1 = 2, as desired
    := rfl
Proof of (b)
  Then (2 : Nat) + 2 = 4, as desired
    := rfl
where  -- REFUSED {LAST_SENTENCE}
  unseen : (1 : Nat) + 1 = 2 := rfl

Definition 1.1 Steady (steady map)
  A steady map is a function f : Nat → Nat such that
    (zero) f 0 = 0;
    (order) for all m, n ∈ Nat, m ≤ n → f m ≤ f n

Definition 1.2 same (identity map)
  Define same : Steady by same n = n
Proof of (zero)
  Then 0 = 0, as desired
    := rfl
Proof of (order)
  Let m, n ∈ Nat
  Suppose m ≤ n
  Then m ≤ n, as desired
    := ‹m ≤ n›
where  -- REFUSED {LAST_SENTENCE}
  unseen : (1 : Nat) + 1 = 2 := rfl

theorem in_lean (m : Nat) : m = m := by  -- REFUSED in Lean
  Then m = m, as desired
    := rfl
where  -- REFUSED {LAST_SENTENCE}
  unseen : (1 : Nat) + 1 = 2 := rfl

/-- A number, by a local definition, which is no proof. -/
def three : Nat := next 2
where
  next (n : Nat) : Nat := n + 1

{REFLEXIVE}"""

INDUCTION = """by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih"""
# Data whose text does not show that they hold a proof made in Lean, and data that hold none.
DATA = f"""\
/-- A number with a property that Lean proves. -/
def packed : {{n : Nat // ∀ m : Nat, n + m = m}} :=  -- NAMED proof in Lean
  ⟨0, {INDUCTION}⟩

/-- A number that can be added without effect. -/
structure Rule where
  number : Nat
  holds : ∀ m : Nat, number + m = m

/-- The rule for zero. -/
def rule : Rule where  -- NAMED proof in Lean
  number := 0
  holds := {INDUCTION.replace(chr(10), chr(10) + "  ")}

/-- Two. -/
def two : Nat := 2

/-- A number, with what is supposed of it. -/
def keeps (n : Nat) (h : 0 < n) : {{m : Nat // 0 < m}} := ⟨n, h⟩

{theorem("packed_adds_nothing", "packed.1 + m = m", "packed.2 m", "  Let m ∈ Nat" + chr(10))}

{theorem("rule_adds_nothing", "rule.number + m = m", "rule.holds m", "  Let m ∈ Nat" + chr(10))}"""

IN_LEAN = "in Lean"
# Above `arta_book` as below it: a result proved in Lean is refused, whatever word declares it.
RESULTS_ABOVE = f"""\
def turned (a b : Nat) (h : a = b) : b = a := h.symm  -- REFUSED {IN_LEAN}

theorem added : ∀ m : Nat, 0 + m = m := Nat.zero_add  -- REFUSED {IN_LEAN}

abbrev shortly : ∀ m : Nat, 0 + m = m :=  -- REFUSED {IN_LEAN}
  {INDUCTION}

/-- Addition from the left changes nothing. -/
class AddsNothing : Prop where
  adds : ∀ m : Nat, 0 + m = m

instance : AddsNothing :=  -- REFUSED {IN_LEAN}
  ⟨{INDUCTION}⟩

/-- Two. -/
def two : Nat := 2

"""

OUTSIDE = "is not in the book"
# What a book states stands below its `arta_book`, in its namespace.
PLACES = f"""\
import ArtaReader

{REFLEXIVE.replace("reflexive", f"before_the_book  -- REFUSED {OUTSIDE}")}

namespace Places

{REFLEXIVE.replace("reflexive", f"above_the_line  -- REFUSED {OUTSIDE}")}

arta_book

{REFLEXIVE}

{REFLEXIVE.replace("reflexive", f"_root_.at_the_root  -- REFUSED {OUTSIDE}")}

namespace Within

{REFLEXIVE}

end Within

end Places

namespace Elsewhere

{REFLEXIVE.replace("reflexive", f"in_another_namespace  -- REFUSED {OUTSIDE}")}

end Elsewhere

{REFLEXIVE.replace("reflexive", f"after_the_book  -- REFUSED {OUTSIDE}")}
"""
TWO_BOOKS = f"""\
import ArtaReader

namespace First

arta_book

{REFLEXIVE}

arta_book

{theorem("again", "(2 : Nat) = 2")}

end First

namespace Second

arta_book  -- NAMED another book

{REFLEXIVE}

end Second
"""

CONJECTURES = f"""\
Conjecture one_is_two  -- NAMED conjecture
  (1 : Nat) = 2

Conjecture two_is_three  -- NAMED conjecture
  (2 : Nat) = 3

{theorem("supposes_one", "(2 : Nat) = 1", "Eq.symm ‹one_is_two›", "  Suppose one_is_two" + chr(10))}

{theorem("supposes_both", "(2 : Nat) = 1", "Eq.symm ‹one_is_two ∧ two_is_three›.1",
         "  Suppose one_is_two ∧ two_is_three" + chr(10))}

{REFLEXIVE}"""

STRUCTURAL = "arta.justification.structural"
OFF = f'set_option {STRUCTURAL} "off"'
SUDO = "import ArtaReader\nimport Mathlib.Tactic.SudoSetOption"
# A check that is off, in every way that the reviewers found to turn one off. The command that turns it off for what
# follows is named, or, where no word of the file does, what the check read. An option that a text sets where no check
# reads it turns nothing off, and an option under which no check passes more is no opt-out.
OPT_OUTS = f"""\
open Lean Elab Command

elab "unasked " command:command : command =>
  withScope (fun scope => {{ scope with opts := scope.opts.set `{STRUCTURAL} "off" }}) (elabCommand command)

unasked {REFLEXIVE.replace("reflexive", "around_a_command").replace("as desired", f"as desired  -- NAMED {STRUCTURAL}")}

macro "quiet" : command => `({OFF})

elab "silence" : command =>
  modifyScope fun scope => {{ scope with opts := scope.opts.set `{STRUCTURAL} "off" }}

section ByAMacro

quiet  -- NAMED {STRUCTURAL}

{REFLEXIVE.replace("reflexive", "by_a_macro")}

end ByAMacro

section ByAnElaborator

silence  -- NAMED {STRUCTURAL}

{REFLEXIVE.replace("reflexive", "by_an_elaborator")}

end ByAnElaborator

section BySudo

sudo {OFF}  -- NAMED {STRUCTURAL}

{REFLEXIVE.replace("reflexive", "by_sudo")}

end BySudo

private theorem where_no_check_reads_it : True := by sym => {OFF} in exact True.intro

set_option arta.names.trace true
set_option arta.cache ""
set_option arta.junkValueWalkHeartbeats 4000000

{REFLEXIVE}"""
# Under `--prose-strict` a file can give the strict prose rules up again, for what follows or for the text after an
# `in`. Where a scope ends, what held around it holds again, and nothing is given up.
STRICT_PROSE = f"""\
macro "leave" : command => `(end set_option arta.prose.strict false)

section

set_option arta.prose.strict false  -- NAMED arta.prose.strict

end

set_option arta.prose.strict false in  -- NAMED arta.prose.strict
{REFLEXIVE.replace("reflexive", "after_in")}

section

set_option arta.prose.strict true

{REFLEXIVE.replace("reflexive", "strict")}

leave  -- NAMED arta.prose.strict

{REFLEXIVE}"""
SUDO_IN_A_BOOK = f"""\
sudo {OFF}  -- REFUSED a book may not write `sudo`

{REFLEXIVE}"""

ZERO_SMUL = CHECKER / "manuscripts/zero_smul/proof.arta.lean"
ORTHOGONAL_ZERO = CHECKER / "manuscripts/orthogonality_zero/proof.arta.lean"
HEADING = "Theorem 1.30 zero_smul (the number 0 times a vector)"
UNSEEN = "\nwhere\n  unseen : (1 : Nat) = 2 := sorry\n"

# Books and drafts by what becomes of their run. A name with `_hyg` for a component makes Lean panic, after which
# it goes on with a default value.
ENDED: Mapping[str, tuple[str, tuple[str, ...]]] = {
    "panic": (book("x._hyg", REFLEXIVE), ()),
    "exit": (draft(f"{REFLEXIVE}\n\nrun_cmd (IO.Process.exit 0 : IO Unit)"), DRAFT),
}
NO_PROGRAM = draft(f"""{REFLEXIVE}\n\nrun_cmd discard (IO.Process.output {{ cmd := "no-such-program" }}).toBaseIO""")


def expected(source: str) -> dict[str, dict[int, str]]:
    """The lines that a text marks as refused and as named, each with the words to be said there."""
    marks: dict[str, dict[int, str]] = {"REFUSED": {}, "NAMED": {}}
    for number, line in enumerate(source.split("\n"), 1):
        if mark := MARK.search(line):
            marks[mark[1]][number] = mark[2]
    return marks


BOOKS: Mapping[str, str] = {
    "suffixes": book("Suffixes", SUFFIXES),
    "data": book("Data", DATA),
    "data above the line": f"import ArtaReader\n\nnamespace Data\n\n{DATA.split('/-- Two. -/')[0]}arta_book\n\n"
                           f"{REFLEXIVE}\n\nend Data\n",
    "results above the line": f"import ArtaReader\n\nnamespace Above\n\n{RESULTS_ABOVE}arta_book\n\n"
                              f"{REFLEXIVE}\n\nend Above\n",
    "results below the line": book("Below", f"{RESULTS_ABOVE}{REFLEXIVE}"),
    "places": PLACES,
    "two books": TWO_BOOKS,
    "conjectures": book("Conjectures", CONJECTURES, NATURALS),
    "sudo": book("Sudo", SUDO_IN_A_BOOK, SUDO,
                 "arta_book  -- REFUSED this book imports `Mathlib.Tactic.SudoSetOption`\n\n"),
}
# Texts that are no books.
DRAFTS: Mapping[str, str] = {
    "opt-outs": draft(OPT_OUTS, SUDO),
    "open namespace": f"import ArtaReader\n\nnamespace Draft\n\n{REFLEXIVE}\n",
}
# Files whose refusal has no line of its own, with the words said of each.
WHOLE_FILES: Mapping[str, tuple[str, str]] = {
    "empty book": (book("Empty", ""), "no declarations to check"),
    "empty file": ("", "no declarations to check"),
    "open namespace": (book("Open", REFLEXIVE).replace("end Open\n", ""), "`namespace Open`"),
    "open section": (book("Open", f"section Inner\n\n{REFLEXIVE}").replace("end Open\n", ""), "`section Inner`"),
}


class WholeFileTests(KernelCheckCase):
    """What `check` says of an author's file."""

    def checked(self, sources: Mapping[str, str], *flags: str) -> dict[str, dict[str, object]]:
        """The record of each text's check."""
        jobs = {}
        for name, source in sources.items():
            path = self.root / ("".join(c for c in name.title() if c.isalnum()) + ".lean")
            path.write_text(source, newline="")
            jobs[name] = running(CHECKER, TOOL, "check", path, "--json", *flags)
        return {name: self.record(result.returncode, result) for name, result in in_parallel(jobs).items()}

    def test_every_part_is_checked_or_named_or_refused(self) -> None:
        self.assert_marked(BOOKS)

    def test_a_draft_names_each_check_that_is_off_and_may_leave_a_scope_open(self) -> None:
        self.assert_marked(DRAFTS, *DRAFT)

    def test_a_draft_names_where_it_gives_up_strict_prose(self) -> None:
        self.assert_marked({"strict prose": draft(STRICT_PROSE)}, *DRAFT, "--prose-strict")

    def assert_marked(self, texts: Mapping[str, str], *flags: str) -> None:
        """Each text is refused, or named, at the lines that say so of themselves, and at no other."""
        for name, record in self.checked(texts, *flags).items():
            marks = expected(texts[name])
            with self.subTest(text=name):
                self.assertEqual(record["status"], "defective" if marks["REFUSED"] else "accepted", record)
                reasons, notes = record["reasons"], record["qualifications"]
                assert isinstance(reasons, list) and isinstance(notes, list)
                said: dict[int, str] = {}
                for reason in reasons:
                    said[reason["span"]["line"]] = f"{said.get(reason['span']['line'], '')}\n{reason['message']}"
                if not marks["REFUSED"]:
                    said = {int(note[1]): line for line in notes if (note := NAMED.match(line))}
                words = marks["REFUSED"] or marks["NAMED"]
                self.assertEqual(sorted(said), sorted(words), said)
                for line, phrase in words.items():
                    self.assertIn(phrase, said[line])

    def test_a_file_that_holds_no_book_or_does_not_end_is_refused(self) -> None:
        for name, record in self.checked({name: source for name, (source, _) in WHOLE_FILES.items()}).items():
            with self.subTest(file=name):
                self.assertEqual(record["status"], "defective", record)
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertIn(WHOLE_FILES[name][1], " ".join(reason["message"] for reason in reasons))

    def test_a_file_that_declares_nothing_and_passes_names_on_is_not_empty(self) -> None:
        exports = self.root / "Exports.lean"
        exports.write_text(book("Exports", "export Nat (le_of_lt_succ)"))
        for path in (exports, CHECKER / "ArtaReader/Almanac/Calculation.lean"):
            with self.subTest(file=path.name):
                record = self.record(0, run(CHECKER, TOOL, "check", path, "--json"))
                self.assertEqual(record["summary"], "no declarations; commands checked", record)

    def test_a_run_that_ends_before_the_check_does_has_no_verdict(self) -> None:
        binary = CHECKER / ".lake/build/bin/arta-lean"
        jobs = {}
        for name, (source, flags) in ENDED.items():
            path = self.root / f"{name.title()}.lean"
            path.write_text(source)
            jobs[f"{name}, launcher"] = running(CHECKER, TOOL, "check", path, "--json", *flags)
            jobs[f"{name}, lake"] = running(CHECKER, "lake", "env", binary, "check", path, "--json", *flags)
            jobs[f"{name}, page"] = running(CHECKER, TOOL, "dev", "render-document", path, *flags)
        for name, result in in_parallel(jobs).items():
            with self.subTest(run=name):
                record = self.record(3, result)
                if name.endswith("page"):
                    self.assertIsNone(record["document"])
                    check = record["check"]
                    assert isinstance(check, dict)
                    record = check
                self.assertEqual(record["status"], "inconclusive")
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                [reason] = reasons
                self.assertEqual(reason["code"], "check-unavailable")
                self.assertIn("ended before its work was done", reason["message"])
        # The child that cannot start the program ends too, and is not the run.
        self.assertEqual(self.checked({"no program": NO_PROGRAM}, *DRAFT)["no program"]["status"], "accepted")

    def test_a_supposed_conjecture_is_said_of_its_theorem(self) -> None:
        standings = self.checked({"conjectures": BOOKS["conjectures"]})["conjectures"]["standings"]
        assert isinstance(standings, list)
        both = ["Conjectures.one_is_two", "Conjectures.two_is_three"]
        self.assertEqual(
            {s["declaration"].split(".")[-1]: (s["conjectures"], sorted(s["conjecturesWithin"])) for s in standings},
            {"supposes_one": (both[:1], []), "supposes_both": ([], both)})

    def test_a_verdict_names_the_books_that_the_file_imports(self) -> None:
        records = self.checked({"on two books": book("Later", REFLEXIVE, "import Corpus.Axler.Ch1B"),
                                "on none": book("First", REFLEXIVE)})
        named = {}
        for name, record in records.items():
            self.assertEqual(record["status"], "accepted", record)
            notes = record["qualifications"]
            assert isinstance(notes, list)
            named[name] = [note for note in notes if "imports" in note]
        self.assertEqual(named, {"on none": [], "on two books": [
            "  rests on 2 books that it imports, not checked again here: Corpus.Axler.Ch1B, Corpus.Axler.Scalars"]})

    def test_a_character_that_a_page_does_not_show_is_refused_wherever_it_stands(self) -> None:
        """The checker and the renderer hold one list, which leaves out no character and has none too many."""
        points = [chr(point) for point in range(0x110000) if not 0xD800 <= point < 0xE000]
        hidden = [c for c in points if hazard_kind(c)]
        shown = "".join(c for c in points if not hazard_kind(c) and c not in "\n\r-/")
        files = {
            "hidden": book("Hidden", "\n".join(f"-- {c} -- REFUSED {hazard_kind(c)}" for c in hidden)
                           + f"\n{REFLEXIVE}"),
            "shown": book("Shown", f"/- {shown} -/\n{REFLEXIVE}"),
            "title": book("Title", theorem("1.1 titled (a\u00adtitle)  -- REFUSED an invisible character", "(2 : Nat) = 2")),
        }
        for name, record in self.checked(files).items():
            with self.subTest(file=name):
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                said = {reason["span"]["line"]: reason["message"] for reason in reasons}
                marks = expected(files[name])["REFUSED"]
                self.assertEqual(sorted(said), sorted(marks))
                for line, kind in marks.items():
                    self.assertIn(kind, said[line])


class ManuscriptTests(KernelCheckCase):
    """What `check` says of a new proof of a reviewed theorem."""

    def test_a_manuscript_says_nothing_that_the_reviewed_heading_does_not(self) -> None:
        zero, orthogonal = ZERO_SMUL.read_text(), ORTHOGONAL_ZERO.read_text()
        self.assertIn(HEADING, zero)
        cases: Mapping[str, tuple[Path, str, str]] = {
            "title": (ZERO_SMUL, zero.replace("the number 0 times a vector", "every vector is zero"), HEADING),
            "no title": (ZERO_SMUL, zero.replace(" (the number 0 times a vector)", ""), HEADING),
            "number": (ZERO_SMUL, zero.replace("1.30", "9.99"), HEADING),
            "kind": (ZERO_SMUL, zero.replace("Theorem", "Conjecture"), HEADING),
            "name": (ZERO_SMUL, zero.replace("zero_smul", "all_vectors"), HEADING),
            "convention": (ZERO_SMUL, zero.replace("  For all v", "  Under total real division, for all v"),
                           "total real division"),
            "soft hyphen": (ZERO_SMUL, zero.replace("the number 0", "the num\u00adber 0"), "an invisible character"),
            "comment": (ZERO_SMUL, zero.replace("Proof\n", "Proof  -- a\u2028remark\n"), "a line or paragraph separator"),
            "after one proof": (ZERO_SMUL, zero.rstrip("\n") + UNSEEN, LAST_SENTENCE),
            "after a proof in parts": (ORTHOGONAL_ZERO, orthogonal.rstrip("\n") + UNSEEN, LAST_SENTENCE),
        }
        jobs = {}
        for name, (published, source, _) in cases.items():
            self.assertNotEqual(source, published.read_text())
            path = self.root / f"{name.replace(' ', '_')}.arta.lean"
            path.write_text(source)
            jobs[name] = running(CHECKER, TOOL, "check", path, "--theorem", published.parent.name, "--json")
        for name, result in in_parallel(jobs).items():
            with self.subTest(case=name):
                record = self.record(1, result)
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertEqual(record["status"], "defective")
                self.assertIn(cases[name][2], reasons[0]["message"])

    def test_a_form_that_the_release_does_not_read_is_no_defect(self) -> None:
        published = ZERO_SMUL.read_text()
        first = "  Let v ∈ V\n"
        self.assertEqual(published.count(first), 1)
        cases_of = "  We consider the cases (0 : F) = 0, (0 : F) = 1 and (1 : F) = 1\n" + "".join(
            f"  Case {case}\n    Then 0 • v = 0, as desired\n      := rfl\n"
            for case in ("(0 : F) = 0", "(0 : F) = 1", "(1 : F) = 1"))
        forms: Mapping[str, tuple[str, str]] = {
            "goal": ("  To prove that 0 • v = 0, we claim that 0 • v = 0 • v\n    Then 0 • v = 0 • v := rfl\n",
                     "a sentence of the form `To prove"),
            "cases": (cases_of, "a split on propositions into other than two cases"),
            "opening": ("  Clearly, (0 : F) = 0\n    := rfl\n", "an opening that is neither"),
            "variable": ("  Let w ≠ v\n", "a variable with a relation or a noun"),
            "definition": ("  Define f x = x + 0\n", "a Define other than `Define x = t`"),
        }
        jobs = {}
        for name, (sentence, _) in forms.items():
            path = self.root / f"unread_{name}.arta.lean"
            path.write_text(published.replace(first, first + sentence))
            jobs[name] = running(CHECKER, TOOL, "check", path, "--theorem", ZERO_SMUL.parent.name, "--json")
        for name, result in in_parallel(jobs).items():
            with self.subTest(form=name):
                record = self.record(2, result)
                self.assertEqual(record["status"], "unsupported")
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertEqual(reasons[0]["code"], "indexed-grammar")
                self.assertIn(forms[name][1], reasons[0]["message"])

    def test_a_check_with_no_folder_for_its_files_is_no_defect(self) -> None:
        record = self.record(3, run(CHECKER, "env", "TMPDIR=/nonexistent", TOOL, "check", ZERO_SMUL, "--theorem",
                                    ZERO_SMUL.parent.name, "--json"))
        self.assertEqual(record["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
