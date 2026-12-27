import ArtaReader
import ArtaReader.Certify.Certify
import ArtaReader.Almanac.LeanLibrary.Nat

/-!
# What the validator and the certified check refuse by themselves

The reader refuses most wrong texts itself, so a file that `arta-lean check` refuses says little about
the two checks behind the reader. Each control here asks those two alone. A theorem is proved from one
text and then read against another text of the same theorem, which its proof does not follow. The
validator must refuse the other text, and so must the certified check, which reads no statement, no
justification and no name that a proof gives a variable: where the texts differ only there, the control
says that the validator is alone. Both must take the text that the proof was made from.
-/

namespace Arta.ValidatorControls

open Lean Elab Command

-- A changed text is only read, and none of its tactics runs: that is no fault of theirs.
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- `text` with each name that `made` declares as `made` writes it, position included, since both checks
find a declaration by the place of its name. -/
def declaringAs (made text : Syntax) : CommandElabM Syntax := do
  let env ← getEnv
  let mut declared := #[]
  for part in made.topDown do declared := declared ++ (Validate.theoremBlocksIn env part).map (·.1)
  let names := declared
  return Id.run <| text.replaceM fun part =>
    return if part.isIdent then names.find? (·.getId == part.getId) else none

/-- What the validator says against `text`, if anything; it is an error if it finds no theorem there. -/
def validatorRefusal? (text : Syntax) : CommandElabM (Option String) := do
  let (names, mismatches) ← Validate.validateCommand text
  if names.isEmpty then throwError "the validator finds no theorem in the text"
  mismatches[0]?.mapM (·.message.toString)

/-- What the certified check says against `text`, if anything, apart from the mismatches that the
validator finds, which its verdict counts too. -/
def certificateRefusal? (text : Syntax) : CommandElabM (Option String) := do
  let verdicts ← try Certify.Certificates.certifyCommand text
    catch error => return some (← error.toMessageData.toString)
  if verdicts.isEmpty then throwError "the certified check finds no theorem in the text"
  return (verdicts.find? (·.stage != .checked)).map fun verdict => s!"{verdict.stage.name}: {verdict.why}"

def failed (what : StrLit) (said : MessageData) : CommandElabM Unit :=
  logErrorAt what m!"VALIDATOR_CONTROL_FAILED/{what.getString}: {said}"

/-- The proof that is declared must be no proof of `text`, which differs from it in `what`: for the `validator`, and for
the certified check (`certificate`). One of them that is not to notice the change has to take the text. -/
def mustRefuse (what : StrLit) (text : Syntax) (validator certificate := true) : CommandElabM Unit := do
  for (check, tag, notices, said?) in
      [("validator", "VALIDATOR_CONTROL", validator, ← validatorRefusal? text),
       ("certified check", "CERTIFICATE_CONTROL", certificate, ← certificateRefusal? text)] do
    match said?, notices with
    | none, true => failed what m!"the {check} takes the other text"
    | some said, false => failed what m!"the {check} refuses the other text too: {said}"
    | some said, true => logInfoAt what m!"{tag}/{what.getString}: {said}"
    | none, false => pure ()

/-- The proof of `made` must be no proof of `other` (`mustRefuse`). -/
def control (what : StrLit) (made other : Syntax) (validator certificate := true) : CommandElabM Unit := do
  elabCommand made
  if let some said ← validatorRefusal? made then
    failed what m!"the validator refuses the proof's own text: {said}"
  if let some said ← certificateRefusal? made then
    failed what m!"the certified check refuses the proof's own text: {said}"
  mustRefuse what (← declaringAs made other) validator certificate

/-- Both checks notice the change. -/
elab "#notices " what:str made:command "#changed " other:command : command => control what made other

/-- The validator alone notices the change. -/
elab "#validator_notices " what:str made:command "#changed " other:command : command =>
  control what made other (certificate := false)

/-- The certified check alone notices the change, since each value is the same and a name in it is another thing's. -/
elab "#certificate_notices " what:str made:command "#changed " other:command : command =>
  control what made other (validator := false)

/-! ## A proof that no text gives

A step can close the goal with a claim that is not the goal, and the kernel takes it. The reader writes no
such step, so a control forges one. -/

/-- Declare the theorem of `text` with the statement and the proof of `made`, each as `change` makes it. The kernel
takes the proof, or this is an error. -/
def declareChanged (made text : Syntax) (change : Expr → TermElabM Expr) : CommandElabM Unit := do
  let theoremOf (command : Syntax) : CommandElabM (Syntax × Name) := do
    let some (id, _) := Validate.theoremBlockIn? (← getEnv) command | throwError "no theorem is found in the text"
    return (id, (← getCurrNamespace) ++ id.getId)
  let saved ← get
  elabCommand made
  let some (.thmInfo info) := (← getEnv).find? (← theoremOf made).2 | throwError "the theorem to forge has no proof"
  -- The linter on names reads what the sentences of `made` cite from the information that they leave.
  set { saved with messages := (← get).messages, infoState := (← get).infoState }
  let (type, value) ← liftTermElabM do return (← change info.type, ← change info.value)
  if value.equal info.value then throwError "the theorem's proof has nothing to forge"
  liftCoreM <| addDecl (.thmDecl { info with type, value })
  addDeclarationRangesFromSyntax info.name text (← theoremOf text).1

/-- Both checks refuse the text with the proof of `made`, but with `closing` for the step that closes the goal: a Lean
term, elaborated where that step stands. -/
elab "#notices_forged " what:str closing:term:max made:command "#read_as " text:command : command => do
  declareChanged made text (Meta.transform · (pre := fun e => do
    unless e.isAppOfArity ``Rule.closesWith 4 || e.isAppOfArity ``Rule.closes 4 do return .continue
    let step ← Term.elabTermEnsuringType closing (← Meta.inferType e)
    Term.synthesizeSyntheticMVarsNoPostponing
    return .done (← instantiateMVars step)))
  mustRefuse what text

/-- Both checks refuse the text with the proof of `made`, but with the name `new` for its variables `old`, which are
the same to the kernel. -/
elab "#notices_renamed " what:str old:ident new:ident made:command "#read_as " text:command : command => do
  let name (n : Name) : Name := if n == old.getId then new.getId else n
  declareChanged made text (Core.transform · (pre := fun e => return .continue <| match e with
    | .lam n type body info => some (.lam (name n) type body info)
    | .forallE n type body info => some (.forallE (name n) type body info)
    | .letE n type value body nondep => some (.letE (name n) type value body nondep)
    | _ => none))
  mustRefuse what text

/-! ## The texts -/

#notices "claim"
Theorem claim
  Let a, b ∈ ℕ
  Suppose a = b
  Then b + 1 = a + 1
Proof
  Then b = a
    := (‹a = b›).symm
  Hence b + 1 = a + 1, as desired
    := congrArg Nat.succ this
#changed
Theorem claim
  Let a, b ∈ ℕ
  Suppose a = b
  Then b + 1 = a + 1
Proof
  Then b ≤ a
    := (‹a = b›).symm
  Hence b + 1 = a + 1, as desired
    := congrArg Nat.succ this

#notices "cited result"
Theorem cited_result
  Let a, b ∈ ℕ
  Then a + b = b + a
Proof
  Then a + b = b + a, as desired
    := Nat.add_comm a b
#changed
Theorem cited_result
  Let a, b ∈ ℕ
  Then a + b = b + a
Proof
  By Nat.mul_comm, a + b = b + a, as desired
    := Nat.add_comm a b

#notices "hence"
Theorem hence_word
  Let n ∈ ℕ
  Suppose n = 0
  Then n = n
Proof
  Then n = n, as desired
    := rfl
#changed
Theorem hence_word
  Let n ∈ ℕ
  Suppose n = 0
  Then n = n
Proof
  Hence n = n, as desired
    := rfl

-- The other text is a proof too: a variable has the name that the text gives it, and the kernel reads none.
#validator_notices "variable name"
Theorem variable_name
  ∀ k : ℕ, k = k
Proof
  Let k ∈ ℕ
  Then k = k, as desired
    := rfl
#changed
Theorem variable_name
  ∀ k : ℕ, k = k
Proof
  Let j ∈ ℕ
  Then j = j, as desired
    := rfl

#notices "supposition"
Theorem supposition
  Let n ∈ ℕ
  Then n = 0 → n + 0 = 0
Proof
  Suppose n = 0
  Hence n + 0 = 0, as desired
    := this
#changed
Theorem supposition
  Let n ∈ ℕ
  Then n = 0 → n + 0 = 0
Proof
  Suppose n = 1
  Hence n + 0 = 0, as desired
    := this

#notices "witness"
Theorem witness
  Let n ∈ ℕ
  Then ∃ k : ℕ, n = k
Proof
  Take n
  Then n = n, as desired
    := rfl
#changed
Theorem witness
  Let n ∈ ℕ
  Then ∃ k : ℕ, n = k
Proof
  Take n + 1
  Then n = n, as desired
    := rfl

#notices "choice"
Theorem choice
  Let n ∈ ℕ
  Suppose ∃ k : ℕ, n = k + 1
  Then 0 < n
Proof
  Choose k ∈ ℕ such that n = k + 1
    := ‹∃ k : ℕ, n = k + 1›
  Hence 0 < n, as desired
    := by rw [this]; exact Nat.succ_pos k
#changed
Theorem choice
  Let n ∈ ℕ
  Suppose ∃ k : ℕ, n = k + 1
  Then 0 < n
Proof
  Choose k ∈ ℕ such that n = k + 2
    := ‹∃ k : ℕ, n = k + 1›
  Hence 0 < n, as desired
    := by rw [this]; exact Nat.succ_pos k

#notices "case claim"
Theorem case_claim
  Let n ∈ ℕ
  Then n = 0 ∨ 0 < n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0 ∨ 0 < 0, as desired
      := Or.inl rfl
  Case m + 1
    Then m + 1 = 0 ∨ 0 < m + 1, as desired
      := Or.inr (Nat.succ_pos m)
#changed
Theorem case_claim
  Let n ∈ ℕ
  Then n = 0 ∨ 0 < n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0 ∨ 0 < 1, as desired
      := Or.inl rfl
  Case m + 1
    Then m + 1 = 0 ∨ 0 < m + 1, as desired
      := Or.inr (Nat.succ_pos m)

#notices "missing case"
Theorem missing_case
  Let n ∈ ℕ
  Then n = 0 ∨ 0 < n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0 ∨ 0 < 0, as desired
      := Or.inl rfl
  Case m + 1
    Then m + 1 = 0 ∨ 0 < m + 1, as desired
      := Or.inr (Nat.succ_pos m)
#changed
Theorem missing_case
  Let n ∈ ℕ
  Then n = 0 ∨ 0 < n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0 ∨ 0 < 0, as desired
      := Or.inl rfl

#notices "induction"
Theorem induction_word
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    By the induction hypothesis, 0 + (n + 1) = n + 1, as desired
      := congrArg Nat.succ ih
#changed
Theorem induction_word
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We consider the cases of n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    Then 0 + (n + 1) = n + 1, as desired
      := congrArg Nat.succ ih

#notices "chain link"
Theorem chain_link
  Let a, b, c ∈ ℕ
  Suppose a = b
  Suppose b = c
  Then a = c
Proof
  Then a = b
           := ‹a = b›
         = c, as desired
           := ‹b = c›
#changed
Theorem chain_link
  Let a, b, c ∈ ℕ
  Suppose a = b
  Suppose b = c
  Then a = c
Proof
  Then a = c
           := ‹a = b›
         = c, as desired
           := ‹b = c›

#notices "clearly"
Theorem clearly_word
  Let n ∈ ℕ
  Suppose 0 < n
  Suppose n ⋅ n = 2 ⋅ n
  Then n = 2
Proof
  Then n = 2, as desired
    := Nat.eq_of_mul_eq_mul_right ‹0 < n› ‹n ⋅ n = 2 ⋅ n›
#changed
Theorem clearly_word
  Let n ∈ ℕ
  Suppose 0 < n
  Suppose n ⋅ n = 2 ⋅ n
  Then n = 2
Proof
  Clearly n = 2, as desired
    := Nat.eq_of_mul_eq_mul_right ‹0 < n› ‹n ⋅ n = 2 ⋅ n›

#validator_notices "statement"
Theorem statement_changed
  Let n ∈ ℕ
  Then n = n
Proof
  Then n = n, as desired
    := rfl
#changed
Theorem statement_changed
  Let n ∈ ℕ
  Then n ≤ n
Proof
  Then n = n, as desired
    := rfl

#notices "extra sentence"
Theorem extra_sentence
  Let n ∈ ℕ
  Then n = n
Proof
  Then n = n, as desired
    := rfl
#changed
Theorem extra_sentence
  Let n ∈ ℕ
  Then n = n
Proof
  Then n = n, as desired
    := rfl
  Then n ≤ n
    := Nat.le_refl n

#notices "missing sentence"
Theorem missing_sentence
  Let a, b ∈ ℕ
  Suppose a = b
  Then b + 1 = a + 1
Proof
  Then b = a
    := (‹a = b›).symm
  Hence b + 1 = a + 1, as desired
    := congrArg Nat.succ this
#changed
Theorem missing_sentence
  Let a, b ∈ ℕ
  Suppose a = b
  Then b + 1 = a + 1
Proof
  Then b + 1 = a + 1, as desired
    := congrArg Nat.succ this

#notices "since"
Theorem since_reason
  Let a, b, c ∈ ℕ
  Suppose a = b
  Suppose b = c
  Then b = a
Proof
  Since a = b, b = a, as desired
    := (‹a = b›).symm
#changed
Theorem since_reason
  Let a, b, c ∈ ℕ
  Suppose a = b
  Suppose b = c
  Then b = a
Proof
  Since b = c, b = a, as desired
    := (‹a = b›).symm

#notices "sufficiency"
Theorem sufficiency
  Let a, b ∈ ℕ
  Suppose a = b
  Then a + 1 = b + 1
Proof
  It suffices to show that a = b
    := congrArg Nat.succ
  Then a = b, as desired
    := ‹a = b›
#changed
Theorem sufficiency
  Let a, b ∈ ℕ
  Suppose a = b
  Then a + 1 = b + 1
Proof
  It suffices to show that b = a
    := congrArg Nat.succ
  Then a = b, as desired
    := ‹a = b›

#notices "definition"
Theorem definition_changed
  Let n ∈ ℕ
  Then ∃ m : ℕ, m = n + 1
Proof
  Define k = n + 1
  Take k
  Then k = n + 1, as desired
    := rfl
#changed
Theorem definition_changed
  Let n ∈ ℕ
  Then ∃ m : ℕ, m = n + 1
Proof
  Define k = n
  Take k
  Then k = n + 1, as desired
    := rfl

#notices "part"
Theorem both_directions
  Let a, b ∈ ℕ
  Then a = b ↔ b = a
Proof
  First suppose a = b
    Hence b = a, as desired
      := this.symm
  Conversely, suppose b = a
    Hence a = b, as desired
      := this.symm
#changed
Theorem both_directions
  Let a, b ∈ ℕ
  Then a = b ↔ b = a
Proof
  First suppose b = a
    Hence b = a, as desired
      := this.symm
  Conversely, suppose b = a
    Hence a = b, as desired
      := this.symm

#notices "contradiction"
Theorem contradiction_changed
  Let n ∈ ℕ
  Suppose n < 0
  Then n = 5
Proof
  Then ¬ n < 0
    := Nat.not_lt_zero n
  This is a contradiction
#changed
Theorem contradiction_changed
  Let n ∈ ℕ
  Suppose n < 0
  Then n = 5
Proof
  Then n = 5, as desired
    := Nat.not_lt_zero n

#notices "a contradiction under an `If`, where an implication is open"
Theorem contradiction_in_implication
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Then the following are equivalent:
    (a) f n ≠ 5;
    (b) n ≠ 5
Proof
  Suppose (a) holds
    If n = 5, then f n = 5, a contradiction
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›
    Hence n ≠ 5, proving that (a) implies (b)
      := this
  Suppose (b) holds
    Then f n ≠ 5, proving that (b) implies (a)
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n ≠ 5›
#changed
Theorem contradiction_in_implication
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Then the following are equivalent:
    (a) f n ≠ 5;
    (b) n ≠ 5
Proof
  Suppose (a) holds
    If n = 5, then f n ≤ 5, a contradiction
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›
    Hence n ≠ 5, proving that (a) implies (b)
      := this
  Suppose (b) holds
    Then f n ≠ 5, proving that (b) implies (a)
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n ≠ 5›

#notices_forged "a goal that a claim under a contradiction only helps to prove"
  (Rule.closesWith (n = 0 → False) (fun h => Or.inl h)
    (fun this => Rule.contradiction (φ := n ≤ 0) (Nat.le_of_eq this)
      (fun le => absurd ‹0 < n› (Nat.not_lt_of_le le))))
Theorem under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n ≠ 0 ∨ n = 5
Proof
  Then n ≠ 0 ∨ n = 5, as desired
    := Or.inl (by omega)
#read_as
Theorem under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n ≠ 0 ∨ n = 5
Proof
  If n = 0, then n ≤ 0, a contradiction
    := by omega

#notices_forged "a goal equal, as a proposition, to a claim under a contradiction"
  (Rule.closes (n = 0 → False) (propext ⟨fun h => Or.inl h, fun h => h.elim id (fun five zero => by omega)⟩)
    (fun this => Rule.contradiction (φ := n ≤ 0) (Nat.le_of_eq this)
      (fun le => absurd ‹0 < n› (Nat.not_lt_of_le le))))
Theorem equal_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n ≠ 0 ∨ n = 5
Proof
  Then n ≠ 0 ∨ n = 5, as desired
    := Or.inl (by omega)
#read_as
Theorem equal_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n ≠ 0 ∨ n = 5
Proof
  If n = 0, then n ≤ 0, a contradiction
    := by omega

#notices_forged "a goal that a claim under a contradiction states, which is no contradiction"
  (Rule.closes (n = 0 → n = 5) (Eq.refl _)
    (fun this => Rule.contradiction (φ := n ≤ 0) (Nat.le_of_eq this)
      (fun le => absurd ‹0 < n› (Nat.not_lt_of_le le))))
Theorem conclusion_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n = 0 → n = 5
Proof
  Then n = 0 → n = 5, as desired
    := fun _ ↦ by omega
#read_as
Theorem conclusion_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n = 0 → n = 5
Proof
  If n = 0, then n ≤ 0, a contradiction
    := by omega

#notices_forged "a goal that a claim under a contradiction helps to prove, which is no contradiction"
  (Rule.closesWith (n = 0 → n = 5) (fun h => h)
    (fun this => Rule.contradiction (φ := n ≤ 0) (Nat.le_of_eq this)
      (fun le => absurd ‹0 < n› (Nat.not_lt_of_le le))))
Theorem helping_conclusion_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n = 0 → n = 5
Proof
  Then n = 0 → n = 5, as desired
    := fun _ ↦ by omega
#read_as
Theorem helping_conclusion_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then n = 0 → n = 5
Proof
  If n = 0, then n ≤ 0, a contradiction
    := by omega

#notices_forged "a fact that a claim under a contradiction leaves, which is no contradiction"
  (Rule.note (φ := n = 0 → n = 5)
    (fun this => Rule.contradiction (φ := n ≤ 0) (Nat.le_of_eq this)
      (fun le => absurd ‹0 < n› (Nat.not_lt_of_le le)))
    (fun this => Rule.closes ((n = 0 → n = 5) ∧ 0 < n) (Eq.refl _) ⟨this, ‹0 < n›⟩))
Theorem fact_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then (n = 0 → n = 5) ∧ 0 < n
Proof
  Then (n = 0 → n = 5) ∧ 0 < n, as desired
    := ⟨fun _ ↦ by omega, ‹0 < n›⟩
#read_as
Theorem fact_under_contradiction
  Let n ∈ ℕ
  Suppose 0 < n
  Then (n = 0 → n = 5) ∧ 0 < n
Proof
  If n = 0, then n ≤ 0, a contradiction
    := by omega
  Then (n = 0 → n = 5) ∧ 0 < n, as desired
    := ⟨this, ‹0 < n›⟩

#notices_forged "a goal that a claim for a range states, which is no contradiction"
  (Rule.closes (∀ k < n, k = 5) (Eq.refl _)
    (fun i below => Rule.contradiction (φ := i < 0) (‹∀ k < n, k < 0› i below)
      (fun low => absurd low (Nat.not_lt_zero i))))
Theorem conclusion_over_range
  Let n ∈ ℕ
  Suppose ∀ k < n, k < 0
  Suppose ∀ k < n, k = 5
  Then ∀ k < n, k = 5
Proof
  Then ∀ k < n, k = 5, as desired
    := ‹∀ k < n, k = 5›
#read_as
Theorem conclusion_over_range
  Let n ∈ ℕ
  Suppose ∀ k < n, k < 0
  Suppose ∀ k < n, k = 5
  Then ∀ k < n, k = 5
Proof
  Then k < 0 for every k < n, a contradiction
    := ‹∀ k < n, k < 0› k ‹k < n›

#notices "a contradiction under an `If`, from a reason"
Theorem reasoned_contradiction
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Suppose f n ≠ 5
  Then n ≠ 5 ∧ f n ≠ 5
Proof
  Because ∀ m : ℕ, f m = m, if n = 5, then f n = 5, a contradiction
    := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›
  Then n ≠ 5 ∧ f n ≠ 5, as desired
    := ⟨this, ‹f n ≠ 5›⟩
#changed
Theorem reasoned_contradiction
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Suppose f n ≠ 5
  Then n ≠ 5 ∧ f n ≠ 5
Proof
  Because ∀ m : ℕ, f m = m, if n = 5, then f n ≤ 5, a contradiction
    := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›
  Then n ≠ 5 ∧ f n ≠ 5, as desired
    := ⟨this, ‹f n ≠ 5›⟩

#notices "a contradiction for a range, from a reason"
Theorem reasoned_contradiction_over_range
  Let n ∈ ℕ
  Suppose ∀ k < n, k < 0
  Then (∀ k < n, False) ∧ 0 ≤ n
Proof
  Because ∀ k < n, k < 0, k < 0 for every k < n, a contradiction
    := ‹∀ k < n, k < 0› k ‹k < n›
  Then (∀ k < n, False) ∧ 0 ≤ n, as desired
    := ⟨this, Nat.zero_le _⟩
#changed
Theorem reasoned_contradiction_over_range
  Let n ∈ ℕ
  Suppose ∀ k < n, k < 0
  Then (∀ k < n, False) ∧ 0 ≤ n
Proof
  Because ∀ k < n, k < 0, k ≤ 0 for every k < n, a contradiction
    := ‹∀ k < n, k < 0› k ‹k < n›
  Then (∀ k < n, False) ∧ 0 ≤ n, as desired
    := ⟨this, Nat.zero_le _⟩

#notices_forged "a goal that a claim under a contradiction states, from a reason, which is no contradiction"
  (Rule.closes (n = 0 → n = 5) (Eq.refl _)
    (fun this => Rule.contradiction (φ := n = 5) (‹∀ m : ℕ, m = 0 → m = 5› n this)
      (fun five => absurd (this.symm.trans five) (by decide))))
Theorem reasoned_conclusion
  Let n ∈ ℕ
  Suppose ∀ m : ℕ, m = 0 → m = 5
  Then n = 0 → n = 5
Proof
  Because ∀ m : ℕ, m = 0 → m = 5, n = 0 → n = 5, as desired
    := ‹∀ m : ℕ, m = 0 → m = 5› n
#read_as
Theorem reasoned_conclusion
  Let n ∈ ℕ
  Suppose ∀ m : ℕ, m = 0 → m = 5
  Then n = 0 → n = 5
Proof
  Because ∀ m : ℕ, m = 0 → m = 5, if n = 0, then n = 5, a contradiction
    := ‹∀ m : ℕ, m = 0 → m = 5› n ‹n = 0›

#notices "a claim from a reason, where an implication is open"
Theorem reasoned_claim_in_implication
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  Suppose (a) holds
    Because ∀ m : ℕ, f m = m, n = 5
      := by rw [← ‹∀ m : ℕ, f m = m› n]; exact ‹f n = 5›
    Hence n = 5, proving that (a) implies (b)
      := this
  Suppose (b) holds
    Then f n = 5, proving that (b) implies (a)
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›
#changed
Theorem reasoned_claim_in_implication
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  Suppose (a) holds
    Because ∀ m : ℕ, f m = m, n ≤ 5
      := by rw [← ‹∀ m : ℕ, f m = m› n]; exact ‹f n = 5›
    Hence n = 5, proving that (a) implies (b)
      := this
  Suppose (b) holds
    Then f n = 5, proving that (b) implies (a)
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›

#notices "after in"
set_option maxRecDepth 1000 in
Theorem after_in
  Let a, b ∈ ℕ
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := (‹a = b›).symm
#changed
set_option maxRecDepth 1000 in
Theorem after_in
  Let a, b ∈ ℕ
  Suppose a = b
  Then b = a
Proof
  Then b ≤ a, as desired
    := (‹a = b›).symm

#notices "inside another command"
#guard_msgs (drop all) in
Theorem inside_command
  Let a, b ∈ ℕ
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := (‹a = b›).symm
#changed
#guard_msgs (drop all) in
Theorem inside_command
  Let a, b ∈ ℕ
  Suppose a = b
  Then b = a
Proof
  Then b ≤ a, as desired
    := (‹a = b›).symm

#notices "private theorem"
private theorem private_theorem (a b : ℕ) (h : a = b) : b = a := by
  Then b = a
    := h.symm
#changed
private theorem private_theorem (a b : ℕ) (h : a = b) : b = a := by
  Then b ≤ a
    := h.symm

#notices "second theorem"
mutual
theorem second_a (a b : ℕ) (h : a = b) : b = a := by
  Then b = a
    := h.symm
theorem second_b (a b : ℕ) (h : a = b) : b = a := by
  Then b = a
    := h.symm
end
#changed
mutual
theorem second_a (a b : ℕ) (h : a = b) : b = a := by
  Then b = a
    := h.symm
theorem second_b (a b : ℕ) (h : a = b) : b = a := by
  Then b ≤ a
    := h.symm
end

#notices "unused part"
Theorem unused_part
  Let a, b, c, d ∈ ℕ
  Suppose a = b ∧ c = d
  Then c = d
Proof
  Remark: Then a = b
    := (‹a = b ∧ c = d›).left
  Then c = d, as desired
    := (‹a = b ∧ c = d›).right
#changed
Theorem unused_part
  Let a, b, c, d ∈ ℕ
  Suppose a = b ∧ c = d
  Then c = d
Proof
  Then a = b
    := (‹a = b ∧ c = d›).left
  Then c = d, as desired
    := (‹a = b ∧ c = d›).right

#validator_notices "justification"
Theorem justification_kind
  Let a, b ∈ ℕ
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := (‹a = b›).symm
#changed
Theorem justification_kind
  Let a, b ∈ ℕ
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := by cases ‹a = b›; rfl

#notices "variables of a chain"
Theorem chain_variables
  Let f : ℕ → ℕ
  Suppose ∀ k : ℕ, f k = k
  Then ∀ k : ℕ, f k = k + 0
Proof
  Then ∀ k : ℕ, f k = k
                      := ‹∀ k : ℕ, f k = k› k
                    = k + 0, as desired
                      := rfl
#changed
Theorem chain_variables
  Let f : ℕ → ℕ
  Suppose ∀ k : ℕ, f k = k
  Then ∀ k : ℕ, f k = k + 0
Proof
  Then ∀ k : Fin 5, f k = k
                          := ‹∀ k : ℕ, f k = k› k
                        = k + 0, as desired
                          := rfl

/-! ## A replay whose text means another thing

`As in (A)` reads the sentences of a block again where it stands. The certified check takes what they say from the
block's own reading, but a name that meant a constant there can be a variable's or a fact's here. Then the text says
another thing than the proof. -/

/-- What a variable below is named after. -/
def origin : ℕ := 0

/-- What a fact below is named after. -/
theorem origin_fact : 0 = 0 := rfl

#notices "a formula that a replay reads of another name"
Theorem replayed_formula
  Let m, n ∈ ℕ
  Then (ValidatorControls.origin = 0 ∧ m = m) ∧ (ValidatorControls.origin = 0 ∧ n = n)
Proof
  (A) We claim that ValidatorControls.origin = 0 ∧ m = m
    Note ValidatorControls.origin = 0
      := rfl
    Then ValidatorControls.origin = 0 ∧ m = m, as desired
      := ⟨this, rfl⟩
  Define origin = 1
  As in (A), ValidatorControls.origin = 0 ∧ n = n
  Thus (ValidatorControls.origin = 0 ∧ m = m) ∧ (ValidatorControls.origin = 0 ∧ n = n), as desired
    := ⟨‹ValidatorControls.origin = 0 ∧ m = m›, this⟩
#changed
Theorem replayed_formula
  Let m, n ∈ ℕ
  Then (ValidatorControls.origin = 0 ∧ m = m) ∧ (ValidatorControls.origin = 0 ∧ n = n)
Proof
  (A) We claim that ValidatorControls.origin = 0 ∧ m = m
    Note origin = 0
      := rfl
    Then ValidatorControls.origin = 0 ∧ m = m, as desired
      := ⟨this, rfl⟩
  Define origin = 1
  As in (A), ValidatorControls.origin = 0 ∧ n = n
  Thus (ValidatorControls.origin = 0 ∧ m = m) ∧ (ValidatorControls.origin = 0 ∧ n = n), as desired
    := ⟨‹ValidatorControls.origin = 0 ∧ m = m›, this⟩

#notices "a definition that a replay reads of another name"
Theorem replayed_definition
  Let m, n ∈ ℕ
  Then (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n)
Proof
  (A) We claim that ∃ p : Prop, p ∧ m = m
    Define u to be the unique u ∈ ℕ such that u = ValidatorControls.origin
      := ⟨_, rfl, fun _ h ↦ h⟩
    Then ∃ p : Prop, p ∧ m = m, as desired
      := ⟨_, ‹u = ValidatorControls.origin›, rfl⟩
  Define origin = 1
  As in (A), ∃ p : Prop, p ∧ n = n
  Thus (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n), as desired
    := ⟨‹∃ p : Prop, p ∧ m = m›, this⟩
#changed
Theorem replayed_definition
  Let m, n ∈ ℕ
  Then (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n)
Proof
  (A) We claim that ∃ p : Prop, p ∧ m = m
    Define u to be the unique u ∈ ℕ such that u = origin
      := ⟨_, rfl, fun _ h ↦ h⟩
    Then ∃ p : Prop, p ∧ m = m, as desired
      := ⟨_, ‹u = ValidatorControls.origin›, rfl⟩
  Define origin = 1
  As in (A), ∃ p : Prop, p ∧ n = n
  Thus (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n), as desired
    := ⟨‹∃ p : Prop, p ∧ m = m›, this⟩

#notices "a citation that a replay reads of another name"
Theorem replayed_citation
  Let m, n ∈ ℕ
  Then (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n))
Proof
  (A) We claim that 0 = 0 ∧ m = m
    By ValidatorControls.origin_fact, we have 0 = 0
      := ValidatorControls.origin_fact
    Then 0 = 0 ∧ m = m, as desired
      := ⟨this, rfl⟩
  Note 1 = 1, and call this origin_fact
    := rfl
  By origin_fact, we have 1 = 1
    := origin_fact
  As in (A), 0 = 0 ∧ n = n
  Thus (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n)), as desired
    := ⟨‹0 = 0 ∧ m = m›, ‹1 = 1›, this⟩
#changed
Theorem replayed_citation
  Let m, n ∈ ℕ
  Then (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n))
Proof
  (A) We claim that 0 = 0 ∧ m = m
    By origin_fact, we have 0 = 0
      := ValidatorControls.origin_fact
    Then 0 = 0 ∧ m = m, as desired
      := ⟨this, rfl⟩
  Note 1 = 1, and call this origin_fact
    := rfl
  By origin_fact, we have 1 = 1
    := origin_fact
  As in (A), 0 = 0 ∧ n = n
  Thus (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n)), as desired
    := ⟨‹0 = 0 ∧ m = m›, ‹1 = 1›, this⟩

#notices "cases that a replay reads of another name"
Theorem replayed_cases
  Let m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider the cases of ValidatorControls.origin
    Case zero
      Then m = m, as desired
        := rfl
    Case succ j
      Then m = m, as desired
        := rfl
  Define origin = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩
#changed
Theorem replayed_cases
  Let m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider the cases of origin
    Case zero
      Then m = m, as desired
        := rfl
    Case succ j
      Then m = m, as desired
        := rfl
  Define origin = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩

#notices_renamed "a formula that a replay reads of another variable" i k
Theorem replayed_variable
  Let i, m, n ∈ ℕ
  Then (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n)
Proof
  (A) We claim that ∃ p : Prop, p ∧ m = m
    Note i = i
      := rfl
    Then ∃ p : Prop, p ∧ m = m, as desired
      := ⟨_, this, rfl⟩
  Define k = 1
  As in (A), ∃ p : Prop, p ∧ n = n
  Thus (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n), as desired
    := ⟨‹∃ p : Prop, p ∧ m = m›, this⟩
#read_as
Theorem replayed_variable
  Let k, m, n ∈ ℕ
  Then (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n)
Proof
  (A) We claim that ∃ p : Prop, p ∧ m = m
    Note k = k
      := rfl
    Then ∃ p : Prop, p ∧ m = m, as desired
      := ⟨_, this, rfl⟩
  Define k = 1
  As in (A), ∃ p : Prop, p ∧ n = n
  Thus (∃ p : Prop, p ∧ m = m) ∧ (∃ p : Prop, p ∧ n = n), as desired
    := ⟨‹∃ p : Prop, p ∧ m = m›, this⟩

attribute [ref 7.1] origin_fact

#notices "a number that a replay reads of a display"
Theorem replayed_number
  Let m, n ∈ ℕ
  Then (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n))
Proof
  (A) We claim that 0 = 0 ∧ m = m
    By ValidatorControls.origin_fact, we have 0 = 0
      := ValidatorControls.origin_fact
    Then 0 = 0 ∧ m = m, as desired
      := ⟨this, rfl⟩
  (7.1) Note 1 = 1
    := rfl
  By 7.1, we have 1 = 1
    := «7.1»
  As in (A), 0 = 0 ∧ n = n
  Thus (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n)), as desired
    := ⟨‹0 = 0 ∧ m = m›, ‹1 = 1›, this⟩
#changed
Theorem replayed_number
  Let m, n ∈ ℕ
  Then (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n))
Proof
  (A) We claim that 0 = 0 ∧ m = m
    By 7.1, we have 0 = 0
      := ValidatorControls.origin_fact
    Then 0 = 0 ∧ m = m, as desired
      := ⟨this, rfl⟩
  (7.1) Note 1 = 1
    := rfl
  By 7.1, we have 1 = 1
    := «7.1»
  As in (A), 0 = 0 ∧ n = n
  Thus (0 = 0 ∧ m = m) ∧ (1 = 1 ∧ (0 = 0 ∧ n = n)), as desired
    := ⟨‹0 = 0 ∧ m = m›, ‹1 = 1›, this⟩

/-! A case's heading is no sentence of its own, and a formula binds some of its names itself. A replay reads both again
in the same way, though another thing has the name there, so both checks take these texts too. -/

#notices "a case of a part that a replay reads again"
Theorem two_parts_with_cases
  Let a, b ∈ ℕ
  Then the following hold:
    (a) a = 0 ∨ a ≠ 0;
    (b) b = 0 ∨ b ≠ 0
Proof
  (a) We consider the cases a = 0 and a ≠ 0
  Case a = 0
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inl this
  Case a ≠ 0
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inr this
  (b) As in (a), b = 0 ∨ b ≠ 0, as desired
#changed
Theorem two_parts_with_cases
  Let a, b ∈ ℕ
  Then the following hold:
    (a) a = 0 ∨ a ≠ 0;
    (b) b = 0 ∨ b ≠ 0
Proof
  (a) We consider the cases a = 0 and a ≠ 0
  Case a = 1
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inl this
  Case a ≠ 0
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inr this
  (b) As in (a), b = 0 ∨ b ≠ 0, as desired

#notices "a case's heading that a replay reads of another name"
Theorem replayed_heading
  Let a, b ∈ ℕ
  Then the following hold:
    (a) a = 0 ∨ a ≠ 0;
    (b) b = 0 ∨ b ≠ 0
Proof
  (a) We consider the cases a = ValidatorControls.origin and a ≠ ValidatorControls.origin
  Case a = ValidatorControls.origin
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inl this
  Case a ≠ ValidatorControls.origin
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inr this
  (b) Define origin = 1
  As in (a), b = 0 ∨ b ≠ 0, as desired
#changed
Theorem replayed_heading
  Let a, b ∈ ℕ
  Then the following hold:
    (a) a = 0 ∨ a ≠ 0;
    (b) b = 0 ∨ b ≠ 0
Proof
  (a) We consider the cases a = ValidatorControls.origin and a ≠ ValidatorControls.origin
  Case a = origin
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inl this
  Case a ≠ ValidatorControls.origin
    Then a = 0 ∨ a ≠ 0, as desired
      := Or.inr this
  (b) Define origin = 1
  As in (a), b = 0 ∨ b ≠ 0, as desired

section
open Nat

/-! In `Case succ j` the word `succ` says which rule the case is for, at the replay too, and nothing else does so. -/

#notices "a rule's name in a formula of its case, where another thing has the name at the replay"
Theorem replayed_rule
  Let k, m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider the cases of k
    Case zero
      Then m = m, as desired
        := rfl
    Case succ j
      Note Nat.succ j = j + 1
        := rfl
      Then m = m, as desired
        := congrArg (fun _ ↦ m) this
  Define succ = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩
#changed
Theorem replayed_rule
  Let k, m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider the cases of k
    Case zero
      Then m = m, as desired
        := rfl
    Case succ j
      Note succ j = j + 1
        := rfl
      Then m = m, as desired
        := congrArg (fun _ ↦ m) this
  Define succ = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩

#notices "another name in a rule's case, where other things have both names at the replay"
Theorem replayed_in_rule
  Let k, m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider the cases of k
    Case zero
      Then m = m, as desired
        := rfl
    Case succ j
      Note ValidatorControls.origin = 0
        := rfl
      Then m = m, as desired
        := congrArg (fun _ ↦ m) this
  Define succ = 1
  Define origin = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩
#changed
Theorem replayed_in_rule
  Let k, m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider the cases of k
    Case zero
      Then m = m, as desired
        := rfl
    Case succ j
      Note origin = 0
        := rfl
      Then m = m, as desired
        := congrArg (fun _ ↦ m) this
  Define succ = 1
  Define origin = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩
end

/-- Zero, by a name whose last word is also what Lean calls the first branch of `sign`. -/
def z.case1 : ℕ := 0

def sign : ℕ → ℕ
  | 0 => 0
  | _ + 1 => 1

structure Boxed where
  case1 : ℕ

/-! A case of a computation gives the value of each argument, so a name there is looked up. -/

#certificate_notices "a value in a case of a computation, where another thing has its name at the replay"
Theorem replayed_branch
  Let k, m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider how sign k was computed
    Case ValidatorControls.z.case1
      Then m = m, as desired
        := rfl
    Case j + 1
      Then m = m, as desired
        := rfl
  Define z = Boxed.mk 0
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩
#changed
Theorem replayed_branch
  Let k, m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    We consider how sign k was computed
    Case z.case1
      Then m = m, as desired
        := rfl
    Case j + 1
      Then m = m, as desired
        := rfl
  Define z = Boxed.mk 0
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩

#notices "a name that a formula binds, which another thing has at the replay"
Theorem bound_id_in_replay
  Let a, b ∈ ℕ
  Then (a = a) ∧ (b = b)
Proof
  (A) We claim that a = a
    Note ∀ id : ℕ, id = id
      := fun _ ↦ rfl
    Then a = a, as desired
      := this a
  Define id = 1
  As in (A), b = b
  Thus (a = a) ∧ (b = b), as desired
    := ⟨‹a = a›, this⟩
#changed
Theorem bound_id_in_replay
  Let a, b ∈ ℕ
  Then (a = a) ∧ (b = b)
Proof
  (A) We claim that a = a
    Note ∀ id : ℕ, id = 0 + id
      := fun _ ↦ rfl
    Then a = a, as desired
      := this a
  Define id = 1
  As in (A), b = b
  Thus (a = a) ∧ (b = b), as desired
    := ⟨‹a = a›, this⟩

#notices "a name that a formula binds in one place and not in another"
Theorem half_bound_in_replay
  Let m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    Note (∀ origin : ℕ, origin = origin) ∧ ValidatorControls.origin = 0
      := ⟨fun _ ↦ rfl, rfl⟩
    Then m = m, as desired
      := this.1 m
  Define origin = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩
#changed
Theorem half_bound_in_replay
  Let m, n ∈ ℕ
  Then (m = m) ∧ (n = n)
Proof
  (A) We claim that m = m
    Note (∀ origin : ℕ, origin = origin) ∧ origin = 0
      := ⟨fun _ ↦ rfl, rfl⟩
    Then m = m, as desired
      := this.1 m
  Define origin = 1
  As in (A), n = n
  Thus (m = m) ∧ (n = n), as desired
    := ⟨‹m = m›, this⟩

/-! ## A claim that concludes an implication, whatever sentence states it -/

/-- The validator notices the change. The certified check has no row yet that reads such a sentence, so it refuses the
proof's own text too. Once it takes that text this fails, and the control is one for `#notices`. -/
elab "#validator_reads " what:str made:command "#changed " other:command : command => do
  elabCommand made
  if let some said ← validatorRefusal? made then failed what m!"the validator refuses the proof's own text: {said}"
  if (← certificateRefusal? made).isNone then failed what "the certified check takes the proof's own text now"
  match ← validatorRefusal? (← declaringAs made other) with
  | none => failed what "the validator takes the other text"
  | some said => logInfoAt what m!"VALIDATOR_CONTROL/{what.getString}: {said}"

/-- `h`, by a proof that uses a fact beside it. -/
theorem beside {p q : Prop} (_ : p) (h : q) : q := h

#notices "a replay, where an implication is open"
Theorem replay_in_implication
  Let f : ℕ → ℕ and m, n ∈ ℕ
  Suppose ∀ k : ℕ, f k = k
  Suppose f m = 5
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  Suppose (a) holds
    We claim that m = 5
      Then m = 5, as desired
        := by rw [← ‹∀ k : ℕ, f k = k› m]; exact ‹f m = 5›
    Similarly, n = 5
    Hence n = 5, proving that (a) implies (b)
      := beside ‹m = 5› this
  Suppose (b) holds
    Then f n = 5, proving that (b) implies (a)
      := by rw [‹∀ k : ℕ, f k = k›]; exact ‹n = 5›
#changed
Theorem replay_in_implication
  Let f : ℕ → ℕ and m, n ∈ ℕ
  Suppose ∀ k : ℕ, f k = k
  Suppose f m = 5
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  Suppose (a) holds
    We claim that m = 5
      Then m = 5, as desired
        := by rw [← ‹∀ k : ℕ, f k = k› m]; exact ‹f m = 5›
    Similarly, n ≤ 5
    Hence n = 5, proving that (a) implies (b)
      := beside ‹m = 5› this
  Suppose (b) holds
    Then f n = 5, proving that (b) implies (a)
      := by rw [‹∀ k : ℕ, f k = k›]; exact ‹n = 5›

#validator_reads "a claim from a reason that concludes an implication"
Theorem reasoned_implication
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  Suppose (a) holds
    Because ∀ m : ℕ, f m = m, n = 5, proving that (a) implies (b)
      := by rw [← ‹∀ m : ℕ, f m = m› n]; exact ‹f n = 5›
  Suppose (b) holds
    Then f n = 5, proving that (b) implies (a)
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›
#changed
Theorem reasoned_implication
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose ∀ m : ℕ, f m = m
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  Suppose (a) holds
    Because ∀ m : ℕ, f m = m, n = 5, proving that (b) implies (a)
      := by rw [← ‹∀ m : ℕ, f m = m› n]; exact ‹f n = 5›
  Suppose (b) holds
    Then f n = 5, proving that (b) implies (a)
      := by rw [‹∀ m : ℕ, f m = m›]; exact ‹n = 5›

#validator_reads "a replay that concludes an implication"
Theorem replay_labeled
  Let f : ℕ → ℕ and m, n ∈ ℕ
  Suppose ∀ k : ℕ, f k = k
  Suppose f m = 5
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  (A) We claim that m = 5
    Then m = 5, as desired
      := by rw [← ‹∀ k : ℕ, f k = k› m]; exact ‹f m = 5›
  Suppose (a) holds
    As in (A), n = 5, proving that (a) implies (b)
  Suppose (b) holds
    Hence f n = 5, proving that (b) implies (a)
      := beside ‹m = 5› (by rw [‹∀ k : ℕ, f k = k›]; exact ‹n = 5›)
#changed
Theorem replay_labeled
  Let f : ℕ → ℕ and m, n ∈ ℕ
  Suppose ∀ k : ℕ, f k = k
  Suppose f m = 5
  Then the following are equivalent:
    (a) f n = 5;
    (b) n = 5
Proof
  (A) We claim that m = 5
    Then m = 5, as desired
      := by rw [← ‹∀ k : ℕ, f k = k› m]; exact ‹f m = 5›
  Suppose (a) holds
    As in (A), n = 5
  Suppose (b) holds
    Hence f n = 5, proving that (b) implies (a)
      := beside ‹m = 5› (by rw [‹∀ k : ℕ, f k = k›]; exact ‹n = 5›)

/-! ## A formula is read against each of its goals

A goal can give a value its type: `Take 1` against "there is an integer". Wherever a text has one sentence read twice
today, the contexts differ too, so no text shows that the goals count. The check of the formulas is asked by itself,
with one reading more. -/

/-- The certified check has to take the formulas of `made` as they are read, and to refuse them where the first
sentence is also read against `goal`. -/
elab "#reads_against " what:str goal:term:max made:command : command => do
  elabCommand made
  let some (id, block) := Validate.theoremBlockIn? (← getEnv) made | throwError "no theorem is found in the text"
  let name := (← getCurrNamespace) ++ id.getId
  let some (.thmInfo info) := (← getEnv).find? name | throwError "the theorem has no proof"
  let refusals ← liftTermElabM do
    let statement := Validate.statementSource (← getEnv) made id
    let .ok assembled ← Certify.Certificates.assemble name statement block info.type info.value #[]
      | throwError "no certificate is assembled"
    let { signature, auxiliaries, slots, sourceReads, .. } := assembled
    let { context, goal := G, text, skeleton, derivation } := assembled.candidate
    let audit := Certify.Diagnostics.inspect signature auxiliaries context G text skeleton derivation (complete := true)
    let readings := ArtaSemantics.readingsOf signature auxiliaries context G text skeleton derivation
    let some first := readings.head? | throwError "the text has no sentence"
    let .ok goal := Certify.eraseShared {} (← instantiateMVars (← Term.withSynthesize (Term.elabType goal)))
      | throwError "the goal does not erase"
    let inputs ← Certify.Inputs.ofSlots slots (readings.map (·.ctx))
    [readings, { first with goal } :: readings].mapM fun readings => do
      match ← Certify.Formulas.check block slots text readings inputs sourceReads audit.replays audit.handedOn with
      | .ok _ => return none
      | .error (.readings why) | .error (.formulas why) => return some why
  match refusals with
  | [none, some why] => logInfoAt what m!"CERTIFICATE_CONTROL/{what.getString}: {why}"
  | [some why, _] => failed what m!"the certified check refuses the proof's own text: {why}"
  | _ => failed what "the certified check does not read the formula against the other goal"

#reads_against "a value whose type the goal gives" (∃ x : ℕ, x = 1)
Theorem takes_one
  ∃ x : Int, x = 1
Proof
  Take 1
  Then the desired result
    := rfl

#notices "a variable whose type an aim gives"
Theorem aim_let
  Let k ∈ ℕ
  Suppose 0 < k
  Then k = k + 0
Proof
  To prove that ∀ n : ℕ, 0 < n → n = n + 0, let n such that 0 < n
    Then n = n + 0, as desired
      := rfl
  Hence k = k + 0, as desired
    := this k ‹0 < k›
#changed
Theorem aim_let
  Let k ∈ ℕ
  Suppose 0 < k
  Then k = k + 0
Proof
  To prove that ∀ n : ℕ, 0 < n → n = n + 0, let n such that 0 ≤ n
    Then n = n + 0, as desired
      := rfl
  Hence k = k + 0, as desired
    := this k ‹0 < k›

#notices "a variable whose type the aim for a part gives"
Theorem aim_parts
  (∀ n : ℕ, 0 < n → n = n) ∧ ∀ m : ℕ, m + 0 = m
Proof
  To prove that ∀ n : ℕ, 0 < n → n = n, let n such that 0 < n
    Then n = n, as desired
      := rfl
  To prove that ∀ m : ℕ, m + 0 = m, let m ∈ ℕ
    Then m + 0 = m, as desired
      := rfl
#changed
Theorem aim_parts
  (∀ n : ℕ, 0 < n → n = n) ∧ ∀ m : ℕ, m + 0 = m
Proof
  To prove that ∀ n : ℕ, 0 < n → n = n, let n such that 0 ≤ n
    Then n = n, as desired
      := rfl
  To prove that ∀ m : ℕ, m + 0 = m, let m ∈ ℕ
    Then m + 0 = m, as desired
      := rfl

/-! ## A set, where the book has a `Set` of its own

Any two sets of this one are equal. `Let A, B ⊆ ℕ` speaks of the library's sets whatever the book defines, so a proof
about the book's own is no proof of that text. -/

namespace OwnSet

/-- One thing. -/
abbrev Set (_ : Type) : Type := Unit

#notices "a set of the library, where the book has a `Set`"
Theorem all_equal
  ∀ A B : Set ℕ, A = B
Proof
  Let A, B : Set ℕ
  Then A = B, as desired
    := rfl
#changed
Theorem all_equal
  ∀ A B : Set ℕ, A = B
Proof
  Let A, B ⊆ ℕ
  Then A = B, as desired
    := rfl

end OwnSet

end Arta.ValidatorControls
