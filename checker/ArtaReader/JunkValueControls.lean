import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

/-!
# What the junk-value check says where a closing tactic has no answer, and what a lemma has to say

A tactic that stops at a limit has not shown that a side condition fails, and neither has one that stops at a fault
of its own. `scripts/test_command.py` has the limits. No tactic of the check has a fault to show, so this control
gives the simplifier one.

A lemma marked `@[junk_condition]` gives the condition of an operation only as the text has it, and the domain of an
application convention also behind a definition: the same condition can be both.

The check misses no instance for its size, which Lean passes over without a word. And what the text acknowledges in one
place it does not acknowledge in another.
-/

namespace Arta.JunkValueControls

open Lean Elab Command

/-- A simplification procedure that cannot answer for any `a ≤ b` where an equation is supposed, and says so. Closing
tactics that argue by contradiction suppose other things. -/
simproc withoutAnswer ((_ : ℕ) ≤ _) := fun _ => do
  let supposed := (← getLCtx).any fun h => !h.isImplementationDetail && h.type.isAppOf ``Eq
  if supposed then throwError (Unanswered.fault.tagMessage m!"its table is not loaded") else return .continue

/-- The findings of `name`, each with why it is no answer. The message of each that is none has to say that. -/
def findingsOf (name : Name) : CommandElabM (Array (Option Unanswered × Junk.Finding.Kind)) := do
  let findings ← liftTermElabM (junkValueFindings #[name])
  for finding in findings do
    let said := ((← finding.messageData.toString).splitOn "the check cannot tell whether that is in scope: its table \
      is not loaded").length == 2
    unless said == finding.unanswered?.isSome do throwError "JUNK_VALUE_CONTROL_FAILED: {finding.messageData}"
  return findings.map fun finding => (finding.unanswered?, finding.kind)

theorem subtraction (a b : ℕ) (_ : a = 7) : a - b = a - b := rfl

run_cmd do
  let found ← findingsOf ``subtraction
  unless found == #[(some .fault, .unacknowledged)] do
    throwError "JUNK_VALUE_CONTROL_FAILED: a fault is taken for an answer, or the finding is lost: {found.size}"

/-! The same formula in two places: no equation is supposed in the first, so the check has an answer there. -/

theorem two_places (a b : ℕ) : a - b = a - b ∧ (a = 7 → a - b = a - b) := ⟨rfl, fun _ => rfl⟩

run_cmd do
  let found ← findingsOf ``two_places
  unless found == #[(none, .unacknowledged), (some .fault, .unacknowledged)] do
    throwError "JUNK_VALUE_CONTROL_FAILED: a finding without an answer is lost beside one with: {found.size}"

def successor (n : ℕ) : ℕ := n + 1
def next (n : ℕ) : ℕ := successor n
def Positive (n : ℕ) : Prop := 0 < n

@[application_domain Positive [0]] def half (n : ℕ) : ℕ := n / 2

@[junk_condition] theorem successor_ne_zero (n : ℕ) : successor n ≠ 0 := Nat.succ_ne_zero n
@[junk_condition] theorem successor_positive (n : ℕ) : Positive (successor n) := Nat.succ_pos n

theorem as_the_text_has_it (n : ℕ) : 1 / successor n = 1 / successor n := rfl
theorem behind_a_definition (n : ℕ) : 1 / next n = 1 / next n := rfl
theorem domain_behind_a_definition (n : ℕ) : half (next n) = half (next n) := rfl

run_cmd do
  for (name, expected) in #[(``as_the_text_has_it, #[]), (``behind_a_definition, #[(none, .unacknowledged)]),
      (``domain_behind_a_definition, #[])] do
    let found ← findingsOf name
    unless found == expected do throwError "JUNK_VALUE_CONTROL_FAILED: {name} has {found.size} findings"

/-! ## A condition of a division that is also a domain

From here on the predicate of a domain is that of a division's condition, and a lemma for it still answers each question
as the question is asked, whichever comes first. -/

@[application_domain Ne [0, 1]] def gap (a b : ℕ) : ℕ := a + b

theorem domain_first (n : ℕ) : gap (next n) 0 = gap (next n) 0 ∧ 1 / next n = 1 / next n := ⟨rfl, rfl⟩
theorem division_first (n : ℕ) : 1 / next n = 1 / next n ∧ gap (next n) 0 = gap (next n) 0 := ⟨rfl, rfl⟩

run_cmd do
  for name in #[``domain_first, ``division_first] do
    let found ← findingsOf name
    unless found == #[(none, .unacknowledged)] do
      throwError "JUNK_VALUE_CONTROL_FAILED: a domain and a condition are one question in {name}: {repr (found.map (·.2))}"

/-! ## An instance of more parts than Lean looks for -/

/-- Each number is ready by the one before it, twice, so an instance for 7 has 255 parts. -/
class Ready (n : ℕ) : Prop
instance : Ready 0 := ⟨⟩
set_option linter.overlappingInstances false in
instance {n : ℕ} [Ready n] [Ready n] : Ready (n + 1) := ⟨⟩

structure Wrapped (n : ℕ) where
  value : ℕ

instance {n : ℕ} : Div (Wrapped n) := ⟨fun a _ => a⟩
instance {n : ℕ} [Ready n] : Zero (Wrapped n) := ⟨⟨0⟩⟩

theorem small_instance (x : Wrapped 5) : x / x = x / x := rfl
theorem large_instance (x : Wrapped 7) : x / x = x / x := rfl
set_option synthInstance.maxSize 512 in
theorem large_instance_with_premise (x : Wrapped 7) (_ : x ≠ 0) : x / x = x / x := rfl

run_cmd do
  for (name, expected) in #[(``small_instance, #[(none, .unacknowledged)]),
      (``large_instance, #[(none, .unacknowledged)]), (``large_instance_with_premise, #[])] do
    let found ← findingsOf name
    unless found == expected do
      throwError "JUNK_VALUE_CONTROL_FAILED: a zero is missed for its size in {name}: {repr (found.map (·.2))}"

run_cmd do
  let found ← liftTermElabM do junkWitnesses? (← Term.elabType (← `(∃ x : Wrapped 7, x = x)))
  unless found == some #["0"] do
    throwError "JUNK_VALUE_CONTROL_FAILED: a degenerate witness is missed for its size: {found}"

/-! ## The same formula, acknowledged in one place only -/

theorem acknowledged_first (a b : ℕ) : junk_ok "it is meant" (a - b) = a - b := rfl
theorem acknowledged_second (a b : ℕ) : a - b = junk_ok "it is meant" (a - b) := rfl

run_cmd do
  for (name, expected) in #[(``acknowledged_first, #[(none, .acknowledged), (none, .unacknowledged)]),
      (``acknowledged_second, #[(none, .unacknowledged), (none, .acknowledged)])] do
    let found ← findingsOf name
    unless found == expected do
      throwError "JUNK_VALUE_CONTROL_FAILED: one place speaks for the other in {name}: {repr (found.map (·.2))}"

/-! ## A tactic that only logs why it has no answer -/

run_cmd liftTermElabM do
  let said := Unanswered.fault.tagMessage m!"its table is not loaded"
  let goal := (← Meta.mkFreshExprMVar (mkConst ``True)).mvarId!
  discard <| Tactic.run goal do
    for (way, run) in #[("throws", throwError said), ("logs", logError said),
        ("logs, and then fails with an error of its own", do logError said; throwError "it fails")] do
      unless (← Junk.closesSoundlyBy goal run) matches .stopped _ do
        throwError "JUNK_VALUE_CONTROL_FAILED: a fault is lost that a tactic {way}"

end Arta.JunkValueControls
