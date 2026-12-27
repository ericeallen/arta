"""Controls for a proof that rests on an open result: on a declaration with a `sorry` of its own.

The certified check reads the text of such a proof as that of any other, with the open statement taken as
given. `check` reports what it refuses there, and never accepts the file. Where the text cannot be read, the
message says why.

Run from checker/ after building ArtaReader, the chunk ArtaReader.Almanac.LeanLibrary.Nat, and arta-lean:
    python3 -m unittest -v scripts.test_open_results
"""
from __future__ import annotations

import json
from pathlib import Path
import unittest

from scripts.external_manifest import CHECKER
from scripts.test_checked_file_name import NamedFilesWorkspace, book, library

SMALL = """/-- `Small n` does not say which bound it means. -/
def Small {bound : Nat} (n : Nat) : Prop := n ≤ n + bound"""
EXACT = "if Small (bound := 3) n, then "
# Lean reads this one as it reads EXACT. The certified check alone refuses it, since the text does not say so.
VAGUE = "if Small n, then "

# The certified check knows no loss of generality at the beginning of a case that puts another value into the claim, so it
# stops in this proof, which rests on `due` in its other case.
STOPS = """\
/-- Every number is fine. -/
inductive Fine (n : Nat) : Prop
  | ok : Fine n

theorem fine (a b : Nat) : Fine a ∧ Fine b := ⟨.ok, .ok⟩
theorem fine_since {p : Prop} (_ : p) (a b : Nat) : Fine a ∧ Fine b := fine a b
theorem due (a b : Nat) : Fine a ∧ Fine b := sorry

Theorem stops
  Let n ∈ Nat
  Let q ∈ Nat
  Then Fine n ∧ Fine q
Proof
  We consider the cases of n
  Case 0
    Without loss of generality, suppose 0 < q
      := fine _ _
    Then Fine 0 ∧ Fine q, as desired
      := fine_since ‹0 < q› _ _
  Case k + 1
    Then Fine (k + 1) ∧ Fine q, as desired
      := due _ _"""
# The statement does not say that it supposes `hidden`, so the check ends at the fact that it notes.
ENDS_AT_ITS_STATEMENT = """\
section
variable (hidden : True)
include hidden

Theorem ends
  Let n ∈ Nat
  Note that 0 < n + 1
    := Nat.succ_pos n
  Then 0 + n = n
Proof
  Then 0 + n = n, as desired
    := Early.later n

end"""

OPEN_PROOF = "NAME: the proof is open: it has a `sorry`; finish the proof"
OPEN_DEFINITION = "NAME: the definition is open: it has a `sorry`; finish the definition"
READ = ". The certified check read its text, with what is open taken as given, and "
UNREAD = ". The certified check did not read its text: "


def theorem(name: str, proof: str, claim: str = "0 + n = n", condition: str = "") -> str:
    """A theorem that `claim` holds, under the `condition` EXACT or VAGUE as its proof writes it."""
    return (f"Theorem {name}\n  Let n ∈ Nat\n  Then {condition and EXACT}{claim}\nProof\n"
            f"  Then {condition}{claim}, as desired\n    := {proof}")


def rests(results: str) -> str:
    """The words for a declaration that rests on the open `results`, which stand there with their files."""
    several = "," in results or ";" in results
    return f"NAME rests on {'open results' if several else 'an open result'}: {results}"


class OpenResults(NamedFilesWorkspace):
    """`Early` holds an open theorem, which a theorem of `Middle` cites."""

    libraries = library("Early", ".", "Early") + library("Middle", ".", "Middle")

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        results = "\n\n".join(theorem(name, "sorry") for name in ("later", "proof_1"))
        cls.write(".", "Early", book("Early", "", f"{SMALL}\n\n{results}"))
        cls.module(".", "Middle", book("Middle", "import Early\n", theorem("next", "Early.later n")))

    def file(self, name: str, *parts: str, imports: str = "") -> Path:
        body = "\n\n".join(("open Early (Small)", *parts))
        return self.write(".", name, book(name, f"import Middle\n{imports}", body))

    def reasons(self, path: Path) -> dict[tuple[str, str], str]:
        """What `check` has against a file that it must not accept. Each message stands under its code and the
        declaration that it names first, for which it then says NAME."""
        record = self.record(1, path)
        self.assertEqual(record["status"], "defective")
        reasons = record["reasons"]
        assert isinstance(reasons, list)
        found: dict[tuple[str, str], str] = {}
        for reason in reasons:
            message = str(reason["message"]).removeprefix("the certified check refused ")
            name = message.split()[0].rstrip(":")
            key = str(reason["code"]), name.removeprefix(f"{path.stem}.")
            self.assertTrue(name.startswith(f"{path.stem}.") and key not in found, reasons)
            found[key] = message.replace(name, "NAME", 1)
        return found

    def certificates(self, path: Path) -> tuple[dict[str, dict[str, object]], dict[str, object]]:
        """What `dev certify --json` says of each proof of a file that it must refuse, and its summary."""
        result = self.run_in_project(str(CHECKER / "arta-lean"), "dev", "certify", "--json", str(path))
        self.assertEqual(result.returncode, 1, result.stderr + result.stdout)
        *theorems, summary = [json.loads(line) for line in result.stdout.splitlines()]
        return {each["name"].removeprefix(f"{path.stem}."): each for each in theorems}, summary

    def test_a_finished_text_is_checked_and_its_file_refused(self) -> None:
        path = self.file("Alone", theorem("later", "sorry"), theorem("last", "sorry"),
                         theorem("right", "Early.later n"),
                         theorem("three", "⟨Early.later n, later n, last n⟩", claim=" ∧ ".join(["0 + n = n"] * 3)))
        self.assertEqual(self.reasons(path), {("admission", name): message for name, message in {
            "later": OPEN_PROOF, "last": OPEN_PROOF,
            "right": rests("Early.later (Early.lean)") + READ + "found no fault",
            "three": rests("Alone.last, Alone.later (this file); Early.later (Early.lean)") + READ + "found no fault",
        }.items()})
        theorems, summary = self.certificates(path)
        right = theorems["right"]
        self.assertEqual((right["stage"], right["validator"]), ("relative", "accepted"))
        self.assertEqual(right["why"], "text checked relative to open results: Early.later (Early.lean)")
        self.assertEqual(right["open_results"], [{"name": "Early.later", "module": "Early"}])
        self.assertEqual(theorems["three"]["open_results"], [
            {"name": "Alone.last", "module": None}, {"name": "Alone.later", "module": None},
            {"name": "Early.later", "module": "Early"}])
        self.assertEqual(summary["stages"], {"walk": 2, "relative": 2})

    def test_a_fault_is_refused_as_in_a_finished_proof(self) -> None:
        cited = {"finished": "finished", "same": "later", "imported": "Early.later", "second": "Middle.next"}
        behind = {"same": "Cites.later (this file)", "imported": "Early.later (Early.lean)",
                  "second": "Early.later (Early.lean)"}
        path = self.file("Cites", theorem("later", "sorry"), theorem("finished", "Nat.zero_add n"), *(
            theorem(f"{kind}_{way}", f"{name} n", condition=condition)
            for way, name in cited.items() for kind, condition in (("exact", EXACT), ("vague", VAGUE))),
            imports="import ArtaReader.Almanac.LeanLibrary.Nat\n")
        reasons = self.reasons(path)
        fault = reasons[("validation", "vague_finished")]
        self.assertIn("`Small n`", fault)
        expected = {("validation", "vague_finished"): fault, ("admission", "later"): OPEN_PROOF}
        for way, result in behind.items():
            expected[("validation", f"vague_{way}")] = fault
            expected[("admission", f"vague_{way}")] = rests(result) + READ + "refused it"
            expected[("admission", f"exact_{way}")] = rests(result) + READ + "found no fault"
        self.assertEqual(reasons, expected)
        theorems, _ = self.certificates(path)
        verdicts = {name: (each["stage"], each["why"]) for name, each in theorems.items()}
        for way in behind:
            with self.subTest(way=way):
                self.assertEqual(verdicts[f"vague_{way}"], verdicts["vague_finished"])
                self.assertEqual(verdicts[f"exact_{way}"][0], "relative")
        self.assertEqual({name for name, (stage, _) in verdicts.items() if stage == "checked"},
                         {"finished", "exact_finished"})

    def test_what_the_check_unfolds_must_not_have_a_sorry(self) -> None:
        path = self.file(
            "Kinds", theorem("later", "sorry"),
            "structure Number where\n  value : Nat",
            "def unknown : Nat := sorry",
            "instance guess : Inhabited Number := ⟨sorry⟩",
            "def pair : { n : Nat // 0 + n = n } := ⟨3, later 3⟩",
            "def gap : { n : Nat // 0 + n = n } := ⟨3, sorry⟩",
            theorem("own", "⟨later n, sorry⟩", claim="0 + n = n ∧ n + 0 = n"),
            theorem("of_unknown", "rfl", claim="unknown = unknown"),
            theorem("of_guess", "rfl", claim="(default : Number).value = (default : Number).value"),
            theorem("of_pair", "rfl", claim="pair.val = 3"),
            theorem("of_gap", "rfl", claim="gap.val = 3"),
            theorem("vague_gap", "rfl", claim="gap.val = 3", condition=VAGUE))
        unknown, guess, gap, later = (f"Kinds.{name} (this file)" for name in ("unknown", "guess", "gap", "later"))
        unread = UNREAD + "the check unfolds {}, which computes with a `sorry`"
        reasons = self.reasons(path)
        self.assertIn("`Small n`", reasons.pop(("validation", "vague_gap")))
        # Lean makes a lemma of the proof that `pair` holds.
        self.assertEqual(reasons.pop(("admission", "pair._proof_1")), rests(later))
        self.assertEqual(reasons, {("admission", name): message for name, message in {
            "later": OPEN_PROOF, "own": OPEN_PROOF,
            "unknown": OPEN_DEFINITION, "guess": OPEN_DEFINITION, "gap": OPEN_DEFINITION,
            "pair": rests(later),
            "of_unknown": rests(unknown) + unread.format(unknown),
            "of_guess": rests(guess) + unread.format(guess),
            "of_pair": rests(later) + READ + "found no fault",
            "of_gap": rests(gap) + READ + "found no fault",
            "vague_gap": rests(gap) + READ + "refused it"}.items()})
        theorems, summary = self.certificates(path)
        own = theorems["own"]
        self.assertEqual(own["why"], "the proof has a `sorry` of its own")
        self.assertEqual(own["open_results"],
                         [{"name": f"Kinds.{name}", "module": None} for name in ("own", "later")])
        self.assertEqual(summary["stages"], {"walk": 4, "relative": 2, theorems["vague_gap"]["stage"]: 1})

    def test_an_author_may_name_a_result_as_lean_names_a_lemma(self) -> None:
        path = self.file("Numbered", theorem("proof_1", "sorry"), theorem("proof_2", "proof_1 n"), theorem(
            "both", "⟨proof_1 n, Early.proof_1 n⟩", claim="0 + n = n ∧ 0 + n = n"))
        both = "Early.proof_1 (Early.lean); Numbered.proof_1 (this file)"
        self.assertEqual(self.reasons(path), {("admission", name): message for name, message in {
            "proof_1": OPEN_PROOF,
            "proof_2": rests("Numbered.proof_1 (this file)") + READ + "found no fault",
            "both": rests(both) + READ + "found no fault"}.items()})
        theorems, _ = self.certificates(path)
        self.assertEqual({name: each["open_results"] for name, each in theorems.items()}, {
            "proof_1": [{"name": "Numbered.proof_1", "module": None}],
            "proof_2": [{"name": "Numbered.proof_1", "module": None}],
            "both": [{"name": "Early.proof_1", "module": "Early"}, {"name": "Numbered.proof_1", "module": None}]})

    def test_a_check_that_ends_early_names_the_open_results(self) -> None:
        # The sentence that begins without loss of generality needs a tactic of Mathlib's.
        path = self.file("Ends", STOPS, ENDS_AT_ITS_STATEMENT, imports="import ArtaReader.Almanac.Naturals\n")
        theorems, _ = self.certificates(path)
        self.assertEqual({name: (each["stage"], each["open_results"]) for name, each in theorems.items()}, {
            "stops": ("operational", [{"name": "Ends.due", "module": None}]),
            "ends": ("statement", [{"name": "Early.later", "module": "Early"}])})

    def test_an_error_in_a_proof_is_not_a_sorry_of_its_author(self) -> None:
        path = self.file("Mistaken", theorem(
            "mistaken", "⟨Early.later n, absent n⟩", claim="0 + n = n ∧ n + 0 = n"))
        record = self.record(1, path)
        self.assertIn("absent", self.refusal(record, "frontend"))
        self.assertEqual(self.refusal(record, "admission"), (
            rests("Early.later (Early.lean)") + UNREAD + "Lean reports an error in the proof"
        ).replace("NAME", "Mistaken.mistaken"))

    def test_a_unique_object_may_rest_on_an_open_result(self) -> None:
        double = theorem("one_double", "sorry", claim=(
            "there exists k ∈ Nat such that k = n + n ∧ (for every j ∈ Nat, if j = n + n, then j = k)"))

        def uses(name: str, proof: str) -> str:
            claim = "Then there exists m ∈ Nat such that m = n + n"
            return (f"Theorem {name}\n  Let n ∈ Nat\n  {claim}\nProof\n"
                    f"  Define k to be the unique k ∈ Nat such that k = n + n\n    := {proof}\n"
                    f"  {claim}, as desired\n    := ⟨k, ‹k = n + n›⟩")

        path = self.file("Unique", double, uses("cites", "one_double n"))
        self.assertEqual(self.reasons(path), {
            ("admission", "one_double"): OPEN_PROOF,
            ("admission", "cites"): rests("Unique.one_double (this file)") + READ + "found no fault"})
        path = self.file("UniqueOwn", uses("own", "sorry"))
        self.assertIn("the unique-existence justification uses nonstandard axioms",
                      self.refusal(self.record(1, path), "validation"))


if __name__ == "__main__":
    unittest.main()
