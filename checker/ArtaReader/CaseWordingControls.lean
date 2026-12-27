import ArtaReader
import ArtaReader.Certify.Certify
import Mathlib.Data.Set.Defs

/-!
# A case split names both cases, in books

`We consider the cases q = 0 and q ≠ 0`, with no reason, where the second formula is the
negation of the first: the excluded middle, each case's `if`s on the first formula reduced and a
case that closes omitted. Each control puts a theorem through what `arta-lean check` puts it
through: its elaboration, the record of what it leaves without a reason, the validator, and its
certificate. A control of a refusal names the one of these that refuses and what it says, for each
must refuse by itself.

1. The pair is accepted, by whatever words its second formula is a negation.
2. Its proof is by the first formula alone: whatever words the second denies it by, the proof is
   structurally the same term.
3. A pair whose second formula is not the negation owes a reason, as any list does; one that is a
   negation only once a definition is unfolded owes it too.
4. The second formula is checked by itself: with the proof and the cases as they were, a text
   whose second formula is another is refused by the validator, and by the certificate where the
   proof omits the second case, so that no case states it. A negation only by a definition is
   refused there too, and by the certificate where only the reason is gone from the text.
5. Each formula of a split, listed or stated by a case, is the proof's with its universe levels: a
   level the text leaves open is the proof's, whichever formula writes it, and another level is
   refused by the reader, by the validator, and by the certificate, whose claims have no levels. In a
   block read once for each of several cases, or read again by a replay, that holds each time the
   formula is read. So does it for what a sentence leaves implicit in a block read for several cases.
6. A list with a reason is a list as before: `p and ¬ p := Classical.em p` reduces no `if`.
7. `We consider the cases of p`, for `p` a proposition, is refused. The refusal prints what to write,
   which states `p` as the text does and can be pasted over the sentence refused.
-/

namespace Arta.CaseWordingControls

open Lean Elab Command
open Arta.Certify.Certificates (Stage)

/-! ## What the texts speak of -/

/-- A notion a text states with a phrase, whose denial is `n is not vanishing`. -/
@[phrase "n is vanishing"] def Vanishing (n : Nat) : Prop := n = 0

/-- A negation only once it is unfolded, which a reader of the page cannot see. -/
def Nonzero (n : Nat) : Prop := n ≠ 0

/-- The same by an abbreviation, which stands for what it abbreviates. -/
abbrev NotZero (n : Nat) : Prop := n ≠ 0

/-- A function whose definition a text unfolds to reach the `if` it hides. -/
def cut (n : Nat) : Nat := if n = 0 then 0 else 1

/-- Another, equal to `cut` once each case is known. -/
def orOne (n : Nat) : Nat := if n = 0 then n else 1

open Classical in
/-- One whose `if` is on a formula with a universe level. -/
noncomputable def pointsOfOne : Nat := if Nonempty PUnit.{1} then 1 else 0

/-- That formula by a definition, which a case may state for it. -/
def HasPoint.{u} : Prop := Nonempty PUnit.{u}

/-- A disjunction known at each universe level. -/
theorem point_or_none.{u} : Nonempty PUnit.{u} ∨ ¬ Nonempty PUnit.{u} := Or.inl ⟨PUnit.unit⟩

/-- Two numbers that decide a universe level: 2 where they are one number, and 1 elsewhere. So a
replay that takes one for the other is at another level than its block. -/
class LevelAt.{u} (m n : Nat) : Prop where
  point : Nonempty PUnit.{u}

instance (priority := low) (m n : Nat) : LevelAt.{1} m n := ⟨⟨PUnit.unit⟩⟩

instance (n : Nat) : LevelAt.{2} n n := ⟨⟨PUnit.unit⟩⟩

/-- The disjunction at the level that two numbers decide. -/
theorem point_or_none_at.{u} (m n : Nat) [LevelAt.{u} m n] :
    Nonempty PUnit.{u} ∨ ¬ Nonempty PUnit.{u} := Or.inl (LevelAt.point m n)

/-- A proposition with a universe level that makes no difference to it, as its definition shows. -/
def ZeroAt.{u} (n : Nat) : Prop := (fun _ : PUnit.{u} => n = 0) PUnit.unit

/-- The type of a value, so that a formula of `x` has the universe level of the type of `x`. -/
abbrev TypeOf.{u} {α : Sort u} (_ : α) : Sort u := α

/-- A type whose first constructor binds a variable, and whose second does not. -/
inductive Sighting where
  | seen (k : Nat)
  | unseen

/-! ## Reading a text -/

/-- `action` where a proof is elaborated before its command ends, so that what the command
reports and records is all there to read, and where a warning is one whatever this run's options
make of it. -/
def inOrder (action : CommandElabM Unit) : CommandElabM Unit :=
  withScope (fun scope => { scope with
    opts := warningAsError.set (Elab.async.set scope.opts false) false }) action

/-- The command `text` writes, in the scope the controls are in. -/
def parse (text : String) : CommandElabM Syntax := do
  let scope ← getScope
  let context : Parser.ParserModuleContext := {
    env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  let (stx, _, messages) := Parser.parseCommand (Parser.mkInputContext text "<case-wording>") context {} {}
  if messages.hasErrors then
    throwError "{"\n".intercalate (← messages.toList.mapM (·.toString))}"
  return stx

/-- `action` at the positions of `text`, which its errors and its certificate quote. -/
def reading {α : Type} (text : String) (action : CommandElabM α) : CommandElabM α :=
  withReader ({ · with fileMap := text.toFileMap, fileName := "<case-wording>" }) action

/-- What the two independent checks say of a text, given the proof its theorem already has. -/
structure Checks where
  /-- Each mismatch the validator finds. -/
  validator : List String
  /-- The stage each certificate stops at, and why. A verdict also counts the validator's
  mismatches, which are the validator's to report. -/
  certificate : List (Stage × String)

def Checks.pass (checks : Checks) : Bool :=
  checks.validator.isEmpty && !checks.certificate.isEmpty &&
    checks.certificate.all (·.1 == .checked)

def Checks.summary (checks : Checks) : String :=
  s!"the validator says {checks.validator}; the certificate, {
    checks.certificate.map fun (stage, why) => s!"{stage.name}: {why}"}"

/-- `text` checked against the proof its theorem already has. -/
def checksOf (text : String) : CommandElabM Checks := do
  let stx ← parse text
  reading text do
    let (names, mismatches) ← Arta.Validate.validateCommand stx
    let found ← mismatches.toList.mapM (·.message.toString)
    let verdicts ← Arta.Certify.Certificates.certifyCommand stx
    return {
      validator := if names.isEmpty then ["the validator found no theorem"] else found
      certificate := verdicts.toList.map fun verdict => (verdict.stage, verdict.why) }

/-- What comes of reading a text by itself. -/
structure Reading where
  /-- The lines of the sentences recorded as left without a reason they owe. -/
  owed : List Nat
  /-- The errors and warnings reported. -/
  reports : List String
  /-- The proof and what the two checks say of it, where there is nothing of either. -/
  proof? : Option (Expr × Checks)

/-- Read `text`, leaving the environment and the messages as they are. -/
def readText (text : String) : CommandElabM Reading := do
  let saved ← get
  let obligations ← Arta.unjustifiedObligations.get
  try
    let stx ← try parse text catch e => return ⟨[], [← e.toMessageData.toString], none⟩
    Arta.unjustifiedObligations.set (some #[])
    modify ({ · with messages := {} })
    reading text (elabCommandTopLevel stx)
    let owed := ((← Arta.unjustifiedObligations.get).getD #[]).toList.map fun obligation =>
      (text.toFileMap.toPosition (obligation.position?.getD 0)).line
    let reports ← ((← get).messages.toList.filter (·.severity != .information)).mapM
      (·.data.toString)
    unless owed.isEmpty && reports.isEmpty do return ⟨owed.eraseDups, reports, none⟩
    let some (id, _) := Arta.Validate.theoremBlockIn? (← getEnv) stx
      | return ⟨[], ["no theorem"], none⟩
    let some (.thmInfo info) := (← getEnv).find? ((← getCurrNamespace) ++ id.getId)
      | return ⟨[], ["no proof"], none⟩
    return ⟨[], [], some (info.value, ← checksOf text)⟩
  finally
    set saved
    Arta.unjustifiedObligations.set obligations

/-- The proof of a text that is accepted, or what stands against it. -/
def Reading.accepted (found : Reading) : Except String Expr :=
  match found.proof? with
  | some (proof, checks) => if checks.pass then .ok proof else .error checks.summary
  | none => .error s!"a reason is owed on lines {found.owed}; reported: {found.reports}"

/-- What the two checks say of `changed` with the proof of `text`, which passes both. -/
def checksWithProofOf (text changed : String) : CommandElabM (Except String Checks) := do
  let saved ← get
  try
    let stx ← parse text
    modify ({ · with messages := {} })
    reading text (elabCommandTopLevel stx)
    if (← get).messages.hasErrors then
      let messages ← (← get).messages.toList.mapM (·.data.toString)
      return .error s!"the original is refused: {messages}"
    let original ← checksOf text
    unless original.pass do return .error s!"the original fails a check: {original.summary}"
    return .ok (← checksOf changed)
  finally set saved

/-! ## The controls -/

/-- Log `label`'s verdict: that it passed, or an error saying what was found instead. -/
def verdict (label : String) (problem? : Option String) : CommandElabM Unit :=
  match problem? with
  | none => logInfo m!"CASE_WORDING/{label}"
  | some problem => logError m!"{label}: {problem}"

def accepts (label text : String) : CommandElabM Unit := do
  verdict label <| match (← readText text).accepted with
    | .ok _ => none
    | .error why => some s!"refused: {why}"

/-- Both texts are accepted, with structurally the same proof. -/
def sameProof (label text other : String) : CommandElabM Unit := do
  verdict label <| match (← readText text).accepted, (← readText other).accepted with
    | .ok a, .ok b => if a.equal b then none else some "the two proofs differ"
    | .error why, _ | _, .error why => some s!"refused: {why}"

/-- The reader refuses `text`, saying `fragment`. -/
def readerRefuses (label text fragment : String) : CommandElabM Unit := do
  let found ← readText text
  verdict label <| if found.reports.any (·.contains fragment) then none
    else some s!"the reader does not say {fragment}: {found.reports}"

/-- `text` is recorded as leaving the sentence on `line`, and no other, without the reason it
owes. How that is reported is not asked: it depends on whether a draft proves it. -/
def owesReason (label text : String) (line : Nat) : CommandElabM Unit := do
  let found ← readText text
  verdict label <| if found.owed == [line] then none
    else some s!"a reason is owed on lines {found.owed}, not on {line}; reported: {found.reports}"

/-- With the proof of `text`, the validator refuses `changed`, saying `fragment`. -/
def validatorRefuses (label text changed fragment : String) : CommandElabM Unit := do
  verdict label <| match ← checksWithProofOf text changed with
    | .error why => some why
    | .ok checks => if checks.validator.any (·.contains fragment) then none
      else some s!"the validator does not say {fragment}: {checks.summary}"

/-- With the proof of `text`, the certificate of `changed` stops at `stage`, saying `fragment`. -/
def certificateRefuses (label text changed : String) (stage : Stage) (fragment : String) :
    CommandElabM Unit := do
  verdict label <| match ← checksWithProofOf text changed with
    | .error why => some why
    | .ok checks =>
      if checks.certificate.length == 1 && checks.certificate.all fun (found, why) =>
          found == stage && why.contains fragment then none
      else some s!"the certificate does not stop at {stage.name}, saying {fragment}: {
        checks.summary}"

/-- The reader accepts `text`, and the later checks each refuse it by itself: the validator, saying
`fragment`, and the certificate at `stage`, saying `why`. -/
def onlyChecksRefuse (label text fragment : String) (stage : Stage) (why : String) :
    CommandElabM Unit := do
  verdict label <| match (← readText text).proof? with
    | none => some "the reader refuses it"
    | some (_, checks) =>
      if checks.validator.any (·.contains fragment) && checks.certificate.length == 1 &&
          checks.certificate.all fun (found, reason) => found == stage && reason.contains why then none
      else some s!"not refused by both checks as expected: {checks.summary}"

/-- Why the certificate refuses `¬ ZeroAt n` as the second formula of a pair, both its universe levels
left open, where the proof's formulas are at the levels `first` and `second`; none if it fits. -/
def openPairMismatch? (first second : Nat) : CommandElabM (Option String) := liftTermElabM do
  Meta.withLocalDeclD `n (mkConst ``Nat) fun n => do
    let zeroAt (level : Level) : Expr := .app (mkConst ``ZeroAt [level]) n
    let (written, denied) := (zeroAt (← Meta.mkFreshLevelMVar), zeroAt (← Meta.mkFreshLevelMVar))
    Arta.Certify.Formulas.splitMismatch? (mkNot written) (mkNot (zeroAt (.ofNat second)))
      (some (denied, zeroAt (.ofNat first)))

/-! ## The texts -/

/-- A theorem command of these lines. -/
def lines (text : List String) : String := "\n".intercalate text ++ "\n"

/-- A theorem of two cases, `opening` the sentence that splits them. -/
def zeroOrNot (opening : String) (second := "n ≠ 0") (first := "n = 0") : String := lines [
  "Theorem the_zero_or_not",
  "  Let n ∈ Nat",
  "  Then n = 0 ∨ n ≠ 0",
  "Proof",
  s!"  {opening}",
  s!"  Case {first}",
  "    Then n = 0 ∨ n ≠ 0, as desired",
  "      := Or.inl this",
  s!"  Case {second}",
  "    Then n = 0 ∨ n ≠ 0, as desired",
  "      := Or.inr this"]

/-- A theorem whose two cases reach the goal only once its `if` is reduced. -/
def reducedIf (opening : String) : String := lines [
  "Theorem the_reduced_if",
  "  Let p : Prop",
  "  Suppose Decidable p",
  "  Let a, b ∈ Nat",
  "  Then (if p then a else b) ≤ a + b",
  "Proof",
  s!"  {opening}",
  "  Case p",
  "    Then a ≤ a + b, as desired",
  "      := Nat.le_add_right a b",
  "  Case ¬ p",
  "    Then b ≤ a + b, as desired",
  "      := Nat.le_add_left b a"]

/-- The same, its cases stating the goal with its `if`, as a list with a reason leaves it. -/
def writtenIf (opening : String) : String := lines [
  "Theorem the_written_if",
  "  Let p : Prop",
  "  Suppose Decidable p",
  "  Let a, b ∈ Nat",
  "  Then (if p then a else b) ≤ a + b",
  "Proof",
  s!"  {opening}",
  "  Case p",
  "    Then (if p then a else b) ≤ a + b, as desired",
  "      := by simp [‹p›]",
  "  Case ¬ p",
  "    Then (if p then a else b) ≤ a + b, as desired",
  "      := by simp [‹¬ p›]"]

/-- A theorem whose first case closes once its `if`s are reduced, so that the proof omits it. -/
def omittedCase (opening : String) : String := lines [
  "Theorem the_omitted_case",
  "  Let n ∈ Nat",
  "  Then (if n = 0 then 1 else n) = if n = 0 then 1 else 0 + n",
  "Proof",
  s!"  {opening}",
  "  Case n ≠ 0",
  "    Then n = 0 + n, as desired",
  "      := (Nat.zero_add n).symm"]

/-- A theorem whose second case the proof omits, so that no case states the second formula. -/
def omittedNegative (opening : String) : String := lines [
  "Theorem the_omitted_negative",
  "  Let n ∈ Nat",
  "  Then (if n = 0 then n else 1) = if n = 0 then 0 else 1",
  "Proof",
  s!"  {opening}",
  "  Case n = 0",
  "    Then n = 0, as desired",
  "      := this"]

/-- A theorem of the denial of a notion a phrase states. -/
def notion (opening : String) : String := lines [
  "Theorem the_notion",
  "  Let n ∈ Nat",
  "  Then (n is vanishing) ∨ (n is not vanishing)",
  "Proof",
  s!"  {opening}",
  "  Case n is vanishing",
  "    Then (n is vanishing) ∨ (n is not vanishing), as desired",
  "      := Or.inl this",
  "  Case n is not vanishing",
  "    Then (n is vanishing) ∨ (n is not vanishing), as desired",
  "      := Or.inr this"]

def member (opening : String) : String := lines [
  "Theorem the_member",
  "  Let S : Set Nat",
  "  Let n : Nat",
  "  Then n ∈ S ∨ n ∉ S",
  "Proof",
  s!"  {opening}",
  "  Case n ∈ S",
  "    Then n ∈ S ∨ n ∉ S, as desired",
  "      := Or.inl this",
  "  Case n ∉ S",
  "    Then n ∈ S ∨ n ∉ S, as desired",
  "      := Or.inr this"]

/-- A theorem of a proposition that needs parentheses after `¬`. -/
def conjunction (opening : String) : String := lines [
  "Theorem the_conjunction",
  "  Let m, n ∈ Nat",
  "  Then (m = 0 ∧ n = 0) ∨ ¬ (m = 0 ∧ n = 0)",
  "Proof",
  s!"  {opening}",
  "  Case m = 0 ∧ n = 0",
  "    Then (m = 0 ∧ n = 0) ∨ ¬ (m = 0 ∧ n = 0), as desired",
  "      := Or.inl this",
  "  Case ¬ (m = 0 ∧ n = 0)",
  "    Then (m = 0 ∧ n = 0) ∨ ¬ (m = 0 ∧ n = 0), as desired",
  "      := Or.inr this"]

/-- A theorem of a proposition with the word `and` in it, which ends a formula of a list. -/
def wordAnd (opening : String) : String := lines [
  "Theorem the_word_and",
  "  Let n ∈ Nat",
  "  Then (for every x : Nat and y : Nat, x + y = n) ∨",
  "      ¬ (for every x : Nat and y : Nat, x + y = n)",
  "Proof",
  s!"  {opening}",
  "  Case (for every x : Nat and y : Nat, x + y = n)",
  "    Then (for every x : Nat and y : Nat, x + y = n) ∨",
  "        ¬ (for every x : Nat and y : Nat, x + y = n), as desired",
  "      := Or.inl this",
  "  Case ¬ (for every x : Nat and y : Nat, x + y = n)",
  "    Then (for every x : Nat and y : Nat, x + y = n) ∨",
  "        ¬ (for every x : Nat and y : Nat, x + y = n), as desired",
  "      := Or.inr this"]

/-- A theorem whose split follows an unfolding made before it. -/
def unfolded (opening : String) : String := lines [
  "Theorem the_unfolded",
  "  Let n ∈ Nat",
  "  Then cut n ≤ 1",
  "Proof",
  s!"  {opening}",
  "  Case n = 0",
  "    Then 0 ≤ 1, as desired",
  "      := Nat.zero_le 1",
  "  Case n ≠ 0",
  "    Then 1 ≤ 1, as desired",
  "      := Nat.le_refl 1"]

/-- The same where the proof omits the second case, so that no case states the second formula. -/
def unfoldedNegative (opening : String) : String := lines [
  "Theorem the_unfolded_negative",
  "  Let n ∈ Nat",
  "  Then orOne n = if n = 0 then 0 else 1",
  "Proof",
  s!"  {opening}",
  "  Case n = 0",
  "    Then n = 0, as desired",
  "      := this"]

/-- A theorem of the formula `p`, which speaks of what `names` introduces, and its denial, `p` on
lines of its own but in `opening`. -/
def either (names p opening : String) : String :=
  let p := s!"(\n          {p})"
  lines [
    "Theorem the_formula_or_not",
    s!"  {names}",
    s!"  Then {p} ∨ ¬ {p}",
    "Proof",
    s!"  {opening}",
    s!"  Case {p}",
    s!"    Then {p} ∨ ¬ {p}, as desired",
    "      := Or.inl this",
    s!"  Case ¬ {p}",
    s!"    Then {p} ∨ ¬ {p}, as desired",
    "      := Or.inr this"]

/-- A formula whose universe level the theorem fixes, `opening` the sentence that splits it, and
`first` and `second` what its cases suppose, each as `heading` says it, which leave the level open or
write it. -/
def openLevel (opening : String) (first := "Nonempty PUnit") (second := "¬ Nonempty PUnit")
    (heading : String → String := ("Case " ++ ·)) : String := lines [
  "Theorem a_point_or_none",
  "  Nonempty PUnit.{1} ∨ ¬ Nonempty PUnit.{1}",
  "Proof",
  s!"  {opening}",
  s!"  {heading first}",
  "    Then Nonempty PUnit.{1} ∨ ¬ Nonempty PUnit.{1}, as desired",
  "      := Or.inl this",
  s!"  {heading second}",
  "    Then Nonempty PUnit.{1} ∨ ¬ Nonempty PUnit.{1}, as desired",
  "      := Or.inr this"]

/-- The same with a function to unfold before the cases, whose `if` is on the formula. -/
def openLevelUnfolded (opening : String) : String := lines [
  "Theorem a_point_counted",
  "  pointsOfOne ≤ 1",
  "Proof",
  s!"  {opening}",
  "  Case Nonempty PUnit",
  "    Then 1 ≤ 1, as desired",
  "      := Nat.le_refl 1",
  "  Case ¬ Nonempty PUnit",
  "    Then 0 ≤ 1, as desired",
  "      := Nat.zero_le 1"]

/-- Two splits on one formula, each at a universe level of its own, which its first formula writes. -/
def twoLevels (first second : Nat) : String :=
  let claimed (level written : Nat) : List String :=
    let claim := s!"Nonempty PUnit.\{{level}} ∨ ¬ Nonempty PUnit.\{{level}}"
    [s!"  We claim that {claim}",
     s!"    We consider the cases Nonempty PUnit.\{{written}} and ¬ Nonempty PUnit",
     "    Case Nonempty PUnit",
     s!"      Then {claim}, as desired",
     "        := Or.inl this",
     "    Case ¬ Nonempty PUnit",
     s!"      Then {claim}, as desired",
     "        := Or.inr this"]
  lines <| ["Theorem a_point_at_two_levels",
    "  (Nonempty PUnit.{1} ∨ ¬ Nonempty PUnit.{1}) ∧ (Nonempty PUnit.{2} ∨ ¬ Nonempty PUnit.{2})",
    "Proof"] ++ claimed 1 first ++ claimed 2 second ++ [
    "  Then (Nonempty PUnit.{1} ∨ ¬ Nonempty PUnit.{1}) ∧",
    "      (Nonempty PUnit.{2} ∨ ¬ Nonempty PUnit.{2}), as desired",
    "    := ⟨‹Nonempty PUnit.{1} ∨ ¬ Nonempty PUnit.{1}›,",
    "      ‹Nonempty PUnit.{2} ∨ ¬ Nonempty PUnit.{2}›⟩"]

/-- One split read in each of two cases, where `this` is a disjunction at the universe level `outer`
and then at `other`: `opening` is the sentence that splits it, and `first` and `second` what its
cases suppose, each as `heading` says it. -/
def splitInEach (outer other : Nat) (opening : String) (first := "Nonempty PUnit")
    (second := "¬ Nonempty PUnit") (heading : String → String := ("Case " ++ ·)) : String :=
  let known (level : Nat) := s!"(Nonempty PUnit.\{{level}} ∨ ¬ Nonempty PUnit.\{{level}})"
  lines [
    "Theorem a_point_or_none_in_each",
    "  ∃ p : Prop, p",
    "Proof",
    s!"  We consider the cases {known outer} and {known other}",
    "    := Or.inl point_or_none",
    "  In each case,",
    s!"    {opening}",
    s!"    {heading first}",
    "      Then ∃ p : Prop, p, as desired",
    "        := ⟨_, this⟩",
    s!"    {heading second}",
    "      Then ∃ p : Prop, p, as desired",
    "        := ⟨_, this⟩"]

/-- One split read in each of two cases that choose a point `x`, at the universe level `outer` and then
at `other`: `p` is what it splits on, and `first` and `second` are what its cases suppose. -/
def pointInEach (outer other : Nat) (p first second : String) : String := lines [
  "Theorem a_point_in_each",
  "  ∃ p : Prop, p",
  "Proof",
  s!"  We consider the cases (∃ x : PUnit.\{{outer}}, x = x) and (∃ x : PUnit.\{{other}}, x = x)",
  "    := Or.inl ⟨PUnit.unit, rfl⟩",
  "  In each case,",
  "    Choose x such that x = x",
  "      := this",
  s!"    Then {p} ∨ ¬ {p}",
  "      := Classical.em _",
  "    We consider the cases of this",
  s!"    Case {first}",
  "      Then ∃ p : Prop, p, as desired",
  "        := ⟨_, And.intro this ‹x = x›⟩",
  s!"    Case {second}",
  "      Then ∃ p : Prop, p, as desired",
  "        := ⟨_, And.intro this ‹x = x›⟩"]

/-- One split read in each of two cases, which the text names in the order opposite to the proof's:
the case of its last reading binds a variable that the case of its first does not. -/
def sightingInEach : String := lines [
  "Theorem a_proposition_in_each",
  "  Let m ∈ Sighting",
  "  Let n ∈ Nat",
  "  Then ∃ p : Prop, p",
  "Proof",
  "  We consider the cases of m",
  "  In the cases unseen and seen,",
  "    We consider the cases n = 0 and n ≠ 0",
  "    Case n = 0",
  "      Then ∃ p : Prop, p, as desired",
  "        := ⟨_, this⟩",
  "    Case n ≠ 0",
  "      Then ∃ p : Prop, p, as desired",
  "        := ⟨_, this⟩"]

/-- A split whose cases a replay reads again. -/
def replayedSplit : String := lines [
  "Theorem each_is_zero_or_not",
  "  Let m, n ∈ Nat",
  "  Then (m = 0 ∨ m ≠ 0) ∧ (n = 0 ∨ n ≠ 0)",
  "Proof",
  "  We claim that m = 0 ∨ m ≠ 0",
  "    We consider the cases m = 0 and m ≠ 0",
  "    Case m = 0",
  "      Then m = 0 ∨ m ≠ 0, as desired",
  "        := Or.inl this",
  "    Case m ≠ 0",
  "      Then m = 0 ∨ m ≠ 0, as desired",
  "        := Or.inr this",
  "  Similarly, n = 0 ∨ n ≠ 0",
  "  Thus (m = 0 ∨ m ≠ 0) ∧ (n = 0 ∨ n ≠ 0), as desired",
  "    := ⟨‹m = 0 ∨ m ≠ 0›, this⟩"]

/-- The same after an unfolding, which the replay reads again too. -/
def replayedUnfolding : String := lines [
  "Theorem each_cut_is_at_most_one",
  "  Let m, n ∈ Nat",
  "  Then cut m ≤ 1 ∧ cut n ≤ 1",
  "Proof",
  "  We claim that cut m ≤ 1",
  "    Unfolding cut, we consider the cases m = 0 and m ≠ 0",
  "    Case m = 0",
  "      Then 0 ≤ 1, as desired",
  "        := Nat.zero_le 1",
  "    Case m ≠ 0",
  "      Then 1 ≤ 1, as desired",
  "        := Nat.le_refl 1",
  "  Similarly, cut n ≤ 1",
  "  Thus cut m ≤ 1 ∧ cut n ≤ 1, as desired",
  "    := ⟨‹cut m ≤ 1›, this⟩"]

/-- A split at the universe level 1 that a replay reads again at the level 2: `opening` is the
sentence that splits, and `first` and `second` are what its cases suppose, each as `heading` says it.
-/
def replayedLevel (opening : String) (first := "Nonempty PUnit") (second := "¬ Nonempty PUnit")
    (heading : String → String := ("Case " ++ ·)) : String := lines [
  "Theorem a_point_or_none_replayed",
  "  Let m, n ∈ Nat",
  "  Then (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n)",
  "Proof",
  "  We claim that ∃ p : Prop, p ∧ m = m",
  s!"    {opening}",
  s!"    {heading first}",
  "      Then ∃ p : Prop, p ∧ m = m, as desired",
  "        := ⟨_, this, rfl⟩",
  s!"    {heading second}",
  "      Then ∃ p : Prop, p ∧ m = m, as desired",
  "        := ⟨_, this, rfl⟩",
  "  Similarly, ∃ p : Prop, p ∧ n = n",
  "  Thus (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n), as desired",
  "    := ⟨‹∃ p : Prop, p ∧ m = m›, this⟩"]

/-- A number defined by its property, `u = k`, in a block read in each of two cases. The second case
calls its own number `name`: if that is `k` too, the property speaks there of another number. -/
def uniqueInEach (name : String) : String := lines [
  "Theorem a_number_defined_in_each",
  "  Let k, m ∈ Nat",
  "  Then ∃ p : Prop, p",
  "Proof",
  "  We consider the cases of m",
  s!"  In the cases zero and succ {name},",
  "    Define u to be the unique u ∈ Nat such that u = k",
  "      := ⟨k, rfl, fun _ h ↦ h⟩",
  "    Then ∃ p : Prop, p, as desired",
  "      := ⟨_, ‹u = k›⟩"]

/-- What two numbers agree on, the first of them read by a function. -/
def readsAs (parse : Nat → Option Nat) : Option Nat → Nat → Bool
  | none, _ => false
  | some x, written => match parse x with
    | none => false
    | some stored => if written = stored then true else false

/-- A computation whose third case names one value twice, `written` by its pattern and `stored` by a
premise; as it stands, or in a block read in each of two cases, where each has a value of its own. -/
def namedTwice (inEach : Bool) : String :=
  let closing := ["  Then ∃ p : Prop, p, as desired", "    := ⟨True, trivial⟩"]
  let cases := ["We consider how readsAs parse q n was computed", "Case none, w"] ++ closing ++
    ["Case some x, w, where parse x = none"] ++ closing ++
    ["Case some x, written, where parse x = some stored, and written = stored"] ++ closing ++
    ["Case some x, w, where parse x = some stored, and ¬ w = stored"] ++ closing
  let (numbers, proof) :=
    if inEach then ("m, n", ["We consider the cases of m", "In the cases zero and succ i,"] ++
      cases.map ("  " ++ ·))
    else ("n", cases)
  lines <| [
    "Theorem a_value_named_twice",
    "  Let parse : Nat → Option Nat",
    s!"  Let q : Option Nat and {numbers} ∈ Nat",
    "  Then ∃ p : Prop, p",
    "Proof"] ++ proof.map ("  " ++ ·)

/-- Two cases by a disjunction the text already knows. -/
def knownDisjunction (opening : String) : String := lines [
  "Theorem the_known_disjunction",
  "  Let p, q : Prop",
  "  Suppose p ∨ q, and call this h",
  "  Then q ∨ p",
  "Proof",
  s!"  {opening}",
  "  Case p",
  "    Then q ∨ p, as desired",
  "      := Or.inr this",
  "  Case q",
  "    Then q ∨ p, as desired",
  "      := Or.inl this"]

/-- Three cases by a disjunction the text already knows. -/
def threeCases (opening : String) : String := lines [
  "Theorem the_three_cases",
  "  Let p, q, r : Prop",
  "  Suppose p ∨ q ∨ r, and call this h",
  "  Then r ∨ q ∨ p",
  "Proof",
  s!"  {opening}",
  "  Case p",
  "    Then r ∨ q ∨ p, as desired",
  "      := Or.inr (Or.inr this)",
  "  Case q",
  "    Then r ∨ q ∨ p, as desired",
  "      := Or.inr (Or.inl this)",
  "  Case r",
  "    Then r ∨ q ∨ p, as desired",
  "      := Or.inl this"]

def constructors : String := lines [
  "Theorem the_constructors",
  "  Let n ∈ Nat",
  "  Then n = 0 ∨ 0 < n",
  "Proof",
  "  We consider the cases of n",
  "  Case 0",
  "    Then 0 = 0 ∨ 0 < 0, as desired",
  "      := Or.inl rfl",
  "  Case m + 1",
  "    Then m + 1 = 0 ∨ 0 < m + 1, as desired",
  "      := Or.inr (Nat.succ_pos m)"]

/-! ## What a refusal says to write -/

/-- The sentence a refusal says to write. -/
def suggested? (refusal : String) : Option String :=
  match refusal.splitOn "Write " with
  | _ :: written@(_ :: _) => some (("Write ".intercalate written).dropEnd 1).toString
  | _ => none

/-- Formulas whose text is easily spoiled, each with what introduces its names: a token that holds
white space or the word `and`, a formula of several lines, which can read otherwise once they are
joined, one with a comment, one that has parentheses already, and one whose denial has words of its
own. -/
def awkward : List (String × String) := [
  ("Let s ∈ String", "s = \"a  b\""),
  ("Let s ∈ String", "s = \"a\tb\""),
  ("Let s ∈ String", "s = \"a\n          b\""),
  ("Let s ∈ String", "s = \"this and  that\""),
  ("Let s ∈ String", "s = r\"a  b\""),
  ("Let n ∈ Nat", "s!\"{n}  {n + 1}\" = \"0  1\""),
  ("Let «a  b» ∈ Nat", "«a  b» = 0"),
  ("Let n ∈ Nat", "n =\n          0"),
  ("Let n ∈ Nat", "n = -- a  comment\n          0"),
  ("Let n ∈ Nat", "let m := n\n          m = 0"),
  ("Let n ∈ Nat", "n = /- a  comment -/ 0"),
  ("Let n ∈ Nat", "(n = 0)"),
  ("Let n ∈ Nat", "¬ n = 0"),
  ("Let n ∈ Nat", "n is vanishing"),
  ("Let n ∈ Nat", "for every x : Nat and y : Nat, x + y = n")]

/-- A proof in a formula, which a book refuses once it has read it. -/
def tactics : String := "n = by\n          have m := n\n          exact m"

/-- A formula whose lines are aligned with a word of the sentence it stands in, which another
sentence moves. -/
def aligned : String := "let m := n\n                           m = 0"

partial def unparen (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.paren then unparen stx[1] else stx

/-- The case split that `sentence` is where it stands in a proof, and the text around it. -/
def splitIn (sentence : String) : CommandElabM (Syntax × String) := do
  let text := zeroOrNot sentence
  let some split := (← parse text).find? fun stx =>
      stx.isOfKind ``casesSentence || stx.isOfKind ``enumeratedCases
    | throwError "no case split in {text}"
  return (split, text)

/-- The formula `p` as `the cases of p` states it, and why that is refused. -/
def refusalOf (p : String) : CommandElabM (Syntax × String) := do
  let (split, text) ← splitIn s!"We consider the cases of {p}"
  return (split[5], casesOfPropositionMessage (← getEnv) text "We consider the cases" split[5])

/-- What a refusal says to write for `p` parses where the sentence refused stands, with `p` its
first formula. -/
def suggestionReads (p : String) : CommandElabM Unit := do
  let problem? ← try
      let (stated, refusal) ← refusalOf p
      let some sentence := suggested? refusal | throwError "nothing to write in {refusal}"
      if (unjustifiedPair? (← splitIn sentence).1).any fun (first, _) =>
          (unparen first).structEq (unparen stated) then pure none
      else pure (some s!"`{sentence}` does not split on the formula")
    catch e => pure (some (← e.toMessageData.toString))
  verdict s!"what to write reads: {p}" problem?

/-- For `p`, of which no text can be pasted, a refusal says in words what to write. -/
def suggestionInWords (p : String) : CommandElabM Unit := do
  let (_, refusal) ← refusalOf p
  verdict s!"what to write is said in words: {p}" <|
    if refusal.endsWith "Write We consider the cases p and ¬ p, where p is the proposition." then none
    else some s!"the refusal gives a text to paste: {refusal}"

/-- What a refusal says to write for `p`, pasted over the sentence refused, is accepted. -/
def suggestionPasted (names p : String) : CommandElabM Unit := do
  let label := s!"what to write is pasted: {p}"
  let refusal ← readText (either names p s!"We consider the cases of {p}")
  match refusal.reports.findSome? suggested? with
  | none => verdict label (some s!"nothing to write in {refusal.reports}")
  | some sentence => accepts label (either names p sentence)

/-! ## The controls' run -/

elab "#case_wording_controls" : command => inOrder do
  -- 1. The pair, by whatever words its second formula is a negation.
  accepts "a disequality" (zeroOrNot "We consider the cases n = 0 and n ≠ 0")
  accepts "a negation" (zeroOrNot "We consider the cases n = 0 and ¬ n = 0")
  accepts "the case stated in the other words"
    (zeroOrNot "We consider the cases n = 0 and ¬ n = 0" "¬ (n = 0)")
  accepts "a notion that `is not`" (notion "We consider the cases n is vanishing and n is not vanishing")
  accepts "a point not in a set" (member "We consider the cases n ∈ S and n ∉ S")
  accepts "a conjunction denied"
    (conjunction "We consider the cases m = 0 ∧ n = 0 and ¬ (m = 0 ∧ n = 0)")
  accepts "formulas that hold the word `and`" (wordAnd
    "We consider the cases (for every x : Nat and y : Nat, x + y = n) and\n      \
      ¬ (for every x : Nat and y : Nat, x + y = n)")
  accepts "each `if` is reduced" (reducedIf "We consider the cases p and ¬ p")
  accepts "the first case omitted" (omittedCase "We consider the cases n = 0 and n ≠ 0")
  accepts "the second case omitted" (omittedNegative "We consider the cases n = 0 and n ≠ 0")
  accepts "after an unfolding" (unfolded "Unfolding cut, we consider the cases n = 0 and n ≠ 0")
  accepts "a universe level left open"
    (openLevel "We consider the cases Nonempty PUnit and ¬ Nonempty PUnit")
  -- 2. The proof is by the first formula alone.
  let (unequal, denied) := ("n = 0 and n ≠ 0", "n = 0 and ¬ n = 0")
  sameProof "one proof for both spellings" (zeroOrNot s!"We consider the cases {unequal}")
    (zeroOrNot s!"We consider the cases {denied}")
  sameProof "one proof for both spellings, a case omitted"
    (omittedCase s!"We consider the cases {unequal}") (omittedCase s!"We consider the cases {denied}")
  sameProof "one proof for both spellings, after an unfolding"
    (unfolded s!"Unfolding cut, we consider the cases {unequal}")
    (unfolded s!"Unfolding cut, we consider the cases {denied}")
  -- 3. A pair that is not a proposition and its negation owes its reason, at the split.
  owesReason "another equation denied" (zeroOrNot "We consider the cases n = 0 and n ≠ 1") 5
  owesReason "another equation denied, its case omitted"
    (omittedNegative "We consider the cases n = 0 and n ≠ 1") 5
  owesReason "the negation first" (zeroOrNot "We consider the cases n ≠ 0 and n = 0") 5
  owesReason "a comma before `and`" (zeroOrNot "We consider the cases n = 0, and n ≠ 0") 5
  owesReason "three cases" (threeCases "We consider the cases p, q, and r") 6
  readerRefuses "another equation denied, after an unfolding"
    (unfolded "Unfolding cut, we consider the cases n = 0 and n ≠ 1")
    "after an unfolding, the second case denies the first. Here it is to be `n ≠ 0`"
  readerRefuses "the negation first, after an unfolding"
    (unfolded "Unfolding cut, we consider the cases n ≠ 0 and n = 0")
    "Put n = 0 first: `Unfolding cut, we consider the cases n = 0 and n ≠ 0`"
  -- A definition that hides the negation owes it too, and an abbreviation does not.
  owesReason "a negation by a definition"
    (zeroOrNot "We consider the cases n = 0 and Nonzero n" "Nonzero n") 5
  owesReason "a negation by a definition, its case omitted"
    (omittedNegative "We consider the cases n = 0 and Nonzero n") 5
  accepts "a negation by a definition, with its reason" (zeroOrNot
    "We consider the cases n = 0 and Nonzero n\n    := Classical.em (n = 0)" "Nonzero n")
  accepts "a negation by an abbreviation"
    (zeroOrNot "We consider the cases n = 0 and NotZero n" "NotZero n")
  accepts "a negation by an abbreviation, its case omitted"
    (omittedNegative "We consider the cases n = 0 and NotZero n")
  accepts "a negation by an abbreviation, after an unfolding, its case omitted"
    (unfoldedNegative "Unfolding orOne, we consider the cases n = 0 and NotZero n")
  -- 4. Each check reads the second formula, whatever the proof and the cases are: the validator,
  let stated := "the case the text states"
  validatorRefuses "the validator reads the second formula"
    (zeroOrNot "We consider the cases n = 0 and n ≠ 0")
    (zeroOrNot "We consider the cases n = 0 and n ≠ 1") stated
  validatorRefuses "the validator reads the second formula, its case omitted"
    (omittedNegative "We consider the cases n = 0 and n ≠ 0")
    (omittedNegative "We consider the cases n = 0 and n ≠ 1") stated
  validatorRefuses "the validator reads the first formula, its case omitted"
    (omittedCase "We consider the cases n = 0 and n ≠ 0")
    (omittedCase "We consider the cases n = 1 and n ≠ 0") stated
  validatorRefuses "the validator reads the second formula, after an unfolding"
    (unfolded "Unfolding cut, we consider the cases n = 0 and n ≠ 0")
    (unfolded "Unfolding cut, we consider the cases n = 0 and n ≠ 1") stated
  validatorRefuses "the validator unfolds no definition to find a negation"
    (zeroOrNot "We consider the cases n = 0 and n ≠ 0")
    (zeroOrNot "We consider the cases n = 0 and Nonzero n") "the proof applies no claim rule"
  -- and the certificate, which compares the two by a claim of its own; what the cases of another
  -- first formula suppose is refused before that.
  let conversion := "(conv)"
  certificateRefuses "the certificate reads the second formula, its case omitted"
    (omittedNegative "We consider the cases n = 0 and n ≠ 0")
    (omittedNegative "We consider the cases n = 0 and n ≠ 1") .claims conversion
  certificateRefuses "the certificate reads the first formula, its case omitted"
    (omittedCase "We consider the cases n = 0 and n ≠ 0")
    (omittedCase "We consider the cases n = 1 and n ≠ 0") .readings "has a different type"
  certificateRefuses
    "the certificate reads the second formula, after an unfolding, its case omitted"
    (unfoldedNegative "Unfolding orOne, we consider the cases n = 0 and n ≠ 0")
    (unfoldedNegative "Unfolding orOne, we consider the cases n = 0 and n ≠ 1") .claims conversion
  certificateRefuses "the certificate unfolds no definition to find a negation"
    (zeroOrNot "We consider the cases n = 0 and Nonzero n\n    := Classical.em (n = 0)"
      "Nonzero n")
    (zeroOrNot "We consider the cases n = 0 and Nonzero n" "Nonzero n") .claims conversion
  certificateRefuses "the certificate unfolds no definition to find a negation, its case omitted"
    (omittedNegative "We consider the cases n = 0 and n ≠ 0")
    (omittedNegative "We consider the cases n = 0 and Nonzero n") .claims conversion
  certificateRefuses
    "the certificate unfolds no definition to find a negation, after an unfolding, its case omitted"
    (unfoldedNegative "Unfolding orOne, we consider the cases n = 0 and n ≠ 0")
    (unfoldedNegative "Unfolding orOne, we consider the cases n = 0 and Nonzero n")
    .claims conversion
  -- 5. Each formula is the proof's with its universe levels. A level left open is the proof's,
  -- whichever formula writes it,
  let pair (first second : String) := s!"We consider the cases {first} and {second}"
  let unfolding (first second : String) :=
    openLevelUnfolded s!"Unfolding pointsOfOne, we consider the cases {first} and {second}"
  let (point, none_) := ("Nonempty PUnit", "¬ Nonempty PUnit")
  let (point1, none1) := ("Nonempty PUnit.{1}", "¬ Nonempty PUnit.{1}")
  let (point2, none2) := ("Nonempty PUnit.{2}", "¬ Nonempty PUnit.{2}")
  let reason := "\n    := Classical.em _"
  for (label, first, second) in [("in the first formula", point1, none_),
      ("in the second formula", point, none1), ("in both formulas", point1, none1)] do
    accepts s!"a level written {label}" (openLevel (pair first second))
    accepts s!"a level written {label}, after an unfolding" (unfolding first second)
  accepts "a level written in the headings" (openLevel (pair point none_) point1 none1)
  accepts "a level written in both formulas and the headings"
    (openLevel (pair point1 none1) point1 none1)
  accepts "a level written in a heading, by a definition"
    (openLevel (pair point none_) "HasPoint.{1}")
  accepts "a level written in a list with a reason"
    (openLevel (pair point1 none1 ++ reason) point1 none1)
  accepts "a level written in a disjunction known"
    (openLevel "We consider the cases of point_or_none.{1}")
  accepts "a level written after a lead word" (openLevel "Now we consider the cases \
    Nonempty PUnit and ¬ Nonempty PUnit.{1}")
  accepts "two splits, each at its own level" (twoLevels 1 2)
  -- and another level is refused by the reader, and by each check with the proof as it was.
  let mismatch := ".{2} PUnit"
  let levels := "with its universe levels it is not the proof's formula"
  let original := openLevel (pair point none_)
  let unfoldedOriginal := unfolding point1 none_
  for (label, first, second) in [("the first formula", point2, none_),
      ("the second formula", point, none2), ("both formulas", point2, none2)] do
    let written := pair first second
    readerRefuses s!"another level in {label}" (openLevel written) mismatch
    validatorRefuses s!"the validator reads the level in {label}" original (openLevel written) stated
    certificateRefuses s!"the certificate reads the level in {label}" original (openLevel written)
      .formulas levels
    readerRefuses s!"another level in {label}, not in the headings" (openLevel written point1 none1)
      "the next case is"
    certificateRefuses s!"the certificate reads the level in {label}, not in the headings" original
      (openLevel written point1 none1) .formulas levels
    certificateRefuses s!"the certificate reads the level in {label}, after an unfolding"
      unfoldedOriginal (unfolding first second) .formulas levels
    certificateRefuses s!"the certificate reads the level in {label}, after a lead word"
      (openLevel "Now we consider the cases Nonempty PUnit and ¬ Nonempty PUnit")
      (openLevel s!"Now we consider the cases {first} and {second}") .formulas levels
  -- (A list that leaves the level open takes the first heading's, which the proof then refutes. A
  -- heading that needs a definition unfolded has a claim, whose discharge reads it with its levels.)
  for (label, first, second, fragment, stage, why) in [
      ("the first heading", point2, none_, mismatch, .formulas, levels),
      ("the second heading", point, none2, "the next case is", .formulas, levels),
      ("a heading, by a definition", "HasPoint.{2}", none_, mismatch, .claims, conversion)] do
    let written := openLevel (pair point none_) first second
    readerRefuses s!"another level in {label}" written fragment
    certificateRefuses s!"the certificate reads the level in {label}" original written stage why
  -- The reader finds a group's case by its formula while a list's levels are still open, and does not
  -- keep the level that fits. So it accepts another level in the first group, and only the later checks
  -- refuse it.
  let group (p : String) := s!"In the case {p},"
  accepts "a level left open in groups" (openLevel (pair point none_) point none_ group)
  onlyChecksRefuse "another level in the first group" (openLevel (pair point none_) point2 none_ group)
    "but the text gives none" .slots "the walk read no sentence that contains it"
  for (label, opening, changed) in [
      ("the first formula, with a reason", pair point1 none1 ++ reason, pair point2 none1 ++ reason),
      ("the second formula, with a reason", pair point1 none1 ++ reason, pair point1 none2 ++ reason),
      ("a disjunction known", "We consider the cases of point_or_none",
        "We consider the cases of point_or_none.{2}")] do
    certificateRefuses s!"the certificate reads the level in {label}"
      (openLevel opening point1 none1) (openLevel changed point1 none1) .formulas levels
  certificateRefuses "the certificate reads the level of each split by itself" (twoLevels 1 2)
    (twoLevels 2 1) .formulas levels
  -- A split read in each of two cases is of a disjunction of each, so that a level written in a
  -- heading is another in one of them, whichever comes first.
  for (outer, other) in [(1, 2), (2, 1)] do
    for (form, opening) in [("the cases of", "We consider the cases of this"),
        ("a list", pair point none_ ++ "\n      := this")] do
      let shared := splitInEach outer other opening
      let read := s!"by {form}, in cases at levels {outer} and {other}"
      accepts s!"one split {read}" shared
      for (label, first, second) in [
          ("the first heading at 1", point1, none_), ("the second heading at 1", point, none1),
          ("both headings at 1", point1, none1), ("the first heading at 2", point2, none_),
          ("the second heading at 2", point, none2), ("both headings at 2", point2, none2)] do
        certificateRefuses s!"the certificate reads {label}, one split {read}" shared
          (splitInEach outer other opening first second) .formulas levels
      -- A group names its case, and with another level it names none.
      let grouped := splitInEach outer other opening (heading := group)
      accepts s!"one split {read}, its cases in groups" grouped
      for (label, first, second) in [
          ("the first group at 1", point1, none_), ("the second group at 2", point, none2)] do
        certificateRefuses s!"the certificate reads {label}, one split {read}" grouped
          (splitInEach outer other opening first second group) .readings "no source case"
  -- What a heading says of a variable has the level of that case's variable, also where the two
  -- cases differ in nothing else. (With the levels in the other order, a claim refuses the changes.)
  let (typed, untyped) := ("Nonempty (TypeOf x)", "¬ Nonempty (TypeOf x)")
  for (outer, other) in [(1, 2), (2, 1)] do
    accepts s!"one split on a variable's type, in cases at levels {outer} and {other}"
      (pointInEach outer other typed typed untyped)
  for (label, first, second) in [("first", typed, none1), ("second", point1, untyped)] do
    certificateRefuses s!"the certificate reads the level of a variable in the {label} heading"
      (pointInEach 1 2 point1 point1 none1) (pointInEach 1 2 point1 first second) .formulas levels
  -- A reading's own case is found in whatever order the text names the cases above it, and what a
  -- replay reads again is no case of the text.
  accepts "one split read in cases named in the order opposite to the proof's" sightingInEach
  accepts "a split whose cases a replay reads again" replayedSplit
  accepts "a split whose cases a replay reads again, after an unfolding" replayedUnfolding
  -- A replay reads its block again at the levels of a proof of its own, where a level written is
  -- another. The levels left open are each proof's.
  let forms : List (String × (String → String → String)) := [
    ("a list", fun first second => pair first second ++ "\n      := point_or_none_at m n"),
    ("a list after a lead word", fun first second =>
      s!"Now we consider the cases {first} and {second}\n      := point_or_none_at m n"),
    ("the cases of", fun _ _ => "Then Nonempty PUnit ∨ ¬ Nonempty PUnit\n      \
      := point_or_none_at m n\n    We consider the cases of this")]
  for (form, opening) in forms do
    let shared := replayedLevel (opening point none_)
    accepts s!"a split that a replay reads at another level, by {form}" shared
    for (label, first, second) in [
        ("the first heading", point1, none_), ("the second heading", point, none1)] do
      certificateRefuses s!"the certificate reads the level in {label} in a replay, by {form}" shared
        (replayedLevel (opening point none_) first second) .formulas levels
    let grouped := replayedLevel (opening point none_) (heading := group)
    accepts s!"a split that a replay reads at another level, by {form}, its cases in groups" grouped
    for (label, first, second) in [
        ("the first group", point1, none_), ("the second group", point, none1)] do
      certificateRefuses s!"the certificate reads the level in {label} in a replay, by {form}" grouped
        (replayedLevel (opening point none_) first second group) .readings "no source case"
    for (label, first, second) in [
        ("the first formula", point1, none_), ("the second formula", point, none1)] do
      unless form == "the cases of" do
        certificateRefuses s!"the certificate reads the level in {label} in a replay, by {form}"
          shared (replayedLevel (opening first second)) .formulas levels
  -- What the text leaves implicit is read in each case too.
  accepts "a case that names one value twice" (namedTwice (inEach := false))
  accepts "a case that names one value twice, read in each of two cases" (namedTwice (inEach := true))
  accepts "a number defined in each of two cases" (uniqueInEach "i")
  certificateRefuses "the certificate reads a definition's property in the second case"
    (uniqueInEach "i") (uniqueInEach "k") .formulas "differs"
  -- Two levels that differ deny nothing without a reason, though a definition ignores them.
  owesReason "two levels that differ" (openLevel (pair point1 none2)) 4
  let ignored := "We consider the cases ZeroAt.{1} n and ¬ ZeroAt.{2} n"
  let ignoring (opening : String) := zeroOrNot opening "¬ ZeroAt.{2} n" "ZeroAt.{1} n"
  let justified := ignoring s!"{ignored}\n    := Classical.em (ZeroAt.\{1} n)"
  accepts "two levels that differ, with a reason" justified
  owesReason "two levels that differ, which a definition ignores" (ignoring ignored) 5
  let notDenied := "with its universe levels it is not the negation of the first formula"
  certificateRefuses "the certificate unfolds no definition to find a negation at another level"
    justified (ignoring ignored) .formulas notDenied
  -- (No reader's proof has its two formulas at different levels where the text leaves both open, so
  -- this asks the comparison itself.)
  verdict "the certificate chooses the levels of a pair together" <|
    match ← openPairMismatch? 1 1, ← openPairMismatch? 1 2 with
    | none, some why => if why.contains notDenied then none else some why
    | alike?, apart? => some s!"at one level it says {alike?}, and at two, {apart?}"
  -- 6. A list with a reason is a list as before.
  accepts "a reason leaves each `if`" (writtenIf "We consider the cases p and ¬ p\n    := Classical.em p")
  readerRefuses "a reason leaves each `if` unreduced"
    (reducedIf "We consider the cases p and ¬ p\n    := Classical.em p") "if p then a else b"
  readerRefuses "no reason reduces each `if`" (writtenIf "We consider the cases p and ¬ p")
    "a ≤ a + b"
  validatorRefuses "a reason removed from a list"
    (writtenIf "We consider the cases p and ¬ p\n    := Classical.em p")
    (writtenIf "We consider the cases p and ¬ p") "not marked where its text begins"
  validatorRefuses "a reason removed from a pair whose disjunction is not by the excluded middle"
    (zeroOrNot "We consider the cases n = 0 and n ≠ 0\n    := Decidable.em (n = 0)")
    (zeroOrNot "We consider the cases n = 0 and n ≠ 0")
    "its cases are a proposition and its negation, by the excluded middle, but the proof is by"
  validatorRefuses "a reason given to a pair"
    (reducedIf "We consider the cases p and ¬ p")
    (reducedIf "We consider the cases p and ¬ p\n    := Classical.em p")
    "the proof applies no claim rule"
  accepts "a disjunction known, listed" (knownDisjunction "We consider the cases p and q using h\n    := h")
  accepts "three cases listed" (threeCases "We consider the cases p, q, and r using h\n    := h")
  accepts "a disjunction known, by its name" (knownDisjunction "We consider the cases of h")
  accepts "a value's constructors" constructors
  -- 7. The refusal of `the cases of` a proposition.
  readerRefuses "`the cases of` an equation" (zeroOrNot "We consider the cases of n = 0")
    "Write We consider the cases n = 0 and n ≠ 0."
  readerRefuses "`the cases of` a notion" (notion "We consider the cases of n is vanishing")
    "Write We consider the cases n is vanishing and n is not vanishing."
  readerRefuses "`the cases of` a membership" (member "We consider the cases of n ∈ S")
    "Write We consider the cases n ∈ S and n ∉ S."
  readerRefuses "`the cases of` a conjunction" (conjunction "We consider the cases of m = 0 ∧ n = 0")
    "Write We consider the cases m = 0 ∧ n = 0 and ¬ (m = 0 ∧ n = 0)."
  readerRefuses "`the cases of` a formula with the word `and`"
    (wordAnd "We consider the cases of for every x : Nat and y : Nat, x + y = n")
    "Write We consider the cases (for every x : Nat and y : Nat, x + y = n) and \
      ¬ (for every x : Nat and y : Nat, x + y = n)."
  readerRefuses "`the cases of` a formula in parentheses"
    (zeroOrNot "We consider the cases of (n = 0)")
    "Write We consider the cases (n = 0) and ¬ (n = 0)."
  readerRefuses "`the cases of` a formula on the next line"
    (reducedIf "We consider the cases of\n    p") "Write We consider the cases p and ¬ p."
  readerRefuses "`the cases of` a proposition, one case omitted"
    (omittedCase "We consider the cases of n = 0") "Write We consider the cases n = 0 and n ≠ 0."
  readerRefuses "`the cases of` a proposition, after an unfolding"
    (unfolded "Unfolding cut, we consider the cases of n = 0")
    "Write Unfolding cut, we consider the cases n = 0 and n ≠ 0."
  -- Each later check refuses it by itself, over the proof of the pair, and where it is written as a
  -- disjunction that the text knows.
  let (both, one) := (zeroOrNot "We consider the cases n = 0 and n ≠ 0",
    zeroOrNot "We consider the cases of n = 0")
  let named := zeroOrNot "We consider the cases of Classical.em (n = 0)"
  validatorRefuses "the validator reads no pair in `the cases of` a proposition" both one
    "so the text names both cases"
  certificateRefuses "the certificate reads no pair in `the cases of` a proposition" both one
    .slots "the walk read no sentence that contains it"
  onlyChecksRefuse "`the cases of` the excluded middle" named "so the text names both cases"
    .derivation "no row reads a split.cases against a disjunction"
  for (names, p) in awkward do
    suggestionReads p
    suggestionPasted names p
  suggestionReads tactics
  suggestionInWords aligned

#case_wording_controls

end Arta.CaseWordingControls
