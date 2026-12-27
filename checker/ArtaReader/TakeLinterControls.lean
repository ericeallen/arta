import ArtaReader.ControlTexts

/-!
# Where a file states a text, the reader refuses it for want of a `Take`

The reader completes a claim to the goal with a witness by the names in scope, and the checks refuse some of these
(`Validate.checkGlue`). In a file, the reader refuses the same (`Validate.takeLinter`). `WitnessControls` asks this of
every text there that needs a `Take`. Here: that the reader says what the validator says, that it does so whatever
command the theorem stands in, that it takes a witness that a letter does give, and that it says nothing where the
validator has no answer, for the check of the file says that. And that a later part of a proof without an answer takes
back no `Take` that is wanted: in the reader, the validator and the certificate.
-/

namespace Arta.WitnessControls

open Lean Elab Command

/-- The reader makes a proof of the text, and in a file says against it what the validator says, no more and no less:
`times` times, `words`. -/
elab "#refuses_in_a_file " what:str " saying " times:num words:str text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader makes no proof: {errors}"
  | .ok info =>
    let errors ← errorsInFile text
    let (validator, _) ← objectionsTo text info
    let same := validator.all (·.unanswered?.isNone) && errors == validator.map (·.message)
    verdict what <| if same && errors.length == times.getNat && errors.all (·.contains words.getString)
      then none else some s!"in a file the reader says {errors}; the validator, {validator}"

/-- In a file, the reader says `words` against the text, once, and nothing else. -/
elab "#wants_a_take " what:str " saying " words:str text:command : command => do
  let errors ← errorsInFile text
  verdict what <| if errors.length == 1 && errors.all (·.contains words.getString) then none
    else some s!"in a file the reader says {errors}"

/-- The `Take`s that the reader asks for in a file where the proof that it made of the text is that of `info`. -/
def takesWanted (text : Syntax) (info : TheoremVal) : CommandElabM (List String) := undone do
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) <| liftCoreM <|
    addDecl (.thmDecl info)
  addDeclarationRangesFromSyntax info.name text (← theoremOf text).1
  modify ({ · with messages := {} })
  Validate.takeLinter.run text
  ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)

/-- `proof` with a fact more after its last substitution, of which the text says nothing. -/
def addingAFact (proof : Expr) : Meta.MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOf ``Rule.substituted do return .continue
    let fact := mkConst ``three_le_seven
    return .done (.app (.lam `added (← Meta.inferType fact) e .default) fact))

/-- With what `edit` makes of its proof, the text has no verdict, since the validator does not know a step of that. The
reader asks the validator of this proof, and says nothing against it. -/
elab "#says_nothing_in_a_file " what:str edit:term:max text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader makes no proof: {errors}"
  | .ok info =>
    let info ← edited edit info
    unless Validate.suppliesWitness info.value do return ← verdict what "the reader does not ask of this proof"
    let (validator, _) ← objectionsTo text info
    unless validator.any (·.unanswered? == some .unknownStep) do
      return ← verdict what s!"the validator knows each step, and says {validator}"
    let errors ← takesWanted text info
    verdict what (if errors.isEmpty then none else some s!"in a file the reader says {errors}")

/-- The text wants one `Take`, as `words` say. The reader, the validator and the certificate still say so with what `edit`
makes of its proof, which has later a step that they do not know: alone (`#says_nothing_in_a_file`), it leaves the text
without a verdict. -/
elab "#still_wants_a_take " what:str " saying " words:str edit:term:max text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader makes no proof: {errors}"
  | .ok info => verdict what (← [info, ← edited edit info].findSomeM? fun info => do
      let reader ← takesWanted text info
      let (validator, certificate) ← objectionsTo text info
      let wanted := reader.length == 1 && reader.all (·.contains words.getString) &&
        validator.all (·.refuses) && validator.map (·.message) == reader && certificate.any (·.refuses)
      return if wanted then none else
        some s!"in a file the reader says {reader}; the validator, {validator}; the certificate, {certificate}")

/-- The text wants a `Take`, and the certificate says so also where its search stops at the first step. -/
elab "#wants_a_take_beyond_the_search " what:str " saying " words:str text:command : command => do
  let (errors, verdicts) ← reading text (Certify.Certificates.certifyCommand text { rows := 1 })
  verdict what <| if errors.isEmpty && verdicts.size == 1 &&
      verdicts.all (fun found => found.unanswered.isNone && found.stage == .walk && found.why.contains words.getString)
    then none else some s!"the reader says {errors}; the certificate, {verdicts.map (·.line)}"

/-- The reader, in a file, and both checks take the text. -/
elab "#takes_in_a_file " what:str text:command : command => do
  let errors ← errorsInFile text
  unless errors.isEmpty do return ← verdict what s!"in a file the reader says {errors}"
  verdict what (← accepted text)

/-! ## What the reader says -/

#refuses_in_a_file "a number that only a case names" saying 1 "no sentence introduces k here"
Theorem cases_own
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then there exists k ∈ ℕ such that n = k + 1
Proof
  We consider the cases of n
  Case k + 1
    Then k + 1 = k + 1, as desired
      := rfl

#refuses_in_a_file "a number that the proof binds again" saying 1 "no sentence introduces n here"
Theorem bound_again
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  Without loss of generality, suppose 0 < n
    := ⟨5, Nat.mul_zero 5⟩
  Then n ⋅ 0 = 0, as desired
    := mul_zero_of ‹0 < n› n

#refuses_in_a_file "the letters of a definition, each in its case" saying 2 "no claim writes this ∃ itself"
Theorem by_condition
  Let n ∈ ℕ
  Then Settled n
Proof
  Unfolding Settled, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Define least = 0
    Then least = 0, as desired
      := rfl
  Case n ≠ 0
    Define half = n
    Then half = n, as desired
      := rfl

#says_nothing_in_a_file "a fact that the proof adds after a substitution" addingAFact
Theorem below_another
  Let k, m, n ∈ ℕ
  Suppose n = m + 1
  Suppose m + 1 ≤ k
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  Substituting m + 1 for n
  Then m + 1 ≤ k, as desired
    := ‹m + 1 ≤ k›

#still_wants_a_take "before a fact that the proof adds" saying "no sentence introduces k here" addingAFact
Theorem earlier
  Let n, m, j ∈ ℕ
  Suppose n ≠ 0
  Suppose j = m + 1
  Then j ⋅ 0 = 0
Proof
  We claim that ∃ k : ℕ, n = k + 1
    We consider the cases of n
    Case k + 1
      Then k + 1 = k + 1, as desired
        := rfl
  Substituting m + 1 for j
  Then (m + 1) ⋅ 0 = 0, as desired
    := mul_zero_of ‹∃ k : ℕ, n = k + 1› _

#wants_a_take_beyond_the_search "a search that stops" saying "no sentence introduces k here"
Theorem cases_own
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then there exists k ∈ ℕ such that n = k + 1
Proof
  We consider the cases of n
  Case k + 1
    Then k + 1 = k + 1, as desired
      := rfl

/-! ## Where the theorem stands -/

#wants_a_take "under a namespace that is open for it" saying "no sentence introduces k here"
open Nat in
Theorem cases_own
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then there exists k ∈ ℕ such that n = k + 1
Proof
  We consider the cases of n
  Case k + 1
    Then k + 1 = k + 1, as desired
      := rfl

#wants_a_take "under an option that switches every linter off" saying "no sentence introduces k here"
set_option linter.all false in
Theorem cases_own
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then there exists k ∈ ℕ such that n = k + 1
Proof
  We consider the cases of n
  Case k + 1
    Then k + 1 = k + 1, as desired
      := rfl

#wants_a_take "in a theorem of Lean's" saying "no sentence introduces k here"
theorem cases_own (n : ℕ) (hn : n ≠ 0) : ∃ k, n = k + 1 := by
  We consider the cases of n
  Case k + 1
    Then k + 1 = k + 1, as desired
      := rfl

/-! ## What the letters give -/

#takes_in_a_file "a number that a sentence introduces"
Theorem chosen
  Let n ∈ ℕ
  Suppose ∃ j : ℕ, n = 2 ⋅ j
  Then ∃ k : ℕ, n = 2 ⋅ k
Proof
  Choose k ∈ ℕ such that n = 2 ⋅ k
    := ‹∃ j : ℕ, n = 2 ⋅ j›
  Then n = 2 ⋅ k, as desired
    := ‹n = 2 ⋅ k›

#takes_in_a_file "a number that a sentence introduces, in a case"
Theorem in_each
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Define k = 5
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case j + 1
    Define k = j
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

end Arta.WitnessControls
