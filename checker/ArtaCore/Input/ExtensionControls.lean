import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.SurfaceCheck
import ArtaCore.Input.Interfaces

/-! Controls consume source bytes. Every positive is kernel typed and checked
again without a producer; mutations are refused at the claimed boundary. -/
namespace ArtaCore.Input
open Lean Meta Elab Term Command

private def refuses (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let failure ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let some message := failure | throwError "extension mutation unexpectedly accepted: {fragment}"
  unless (message.splitOn fragment).length > 1 do
    throwError "extension mutation expected {fragment}, got {message}"

private def verify (source goalText : String) : TermElabM Unit := do
  let ambient ← getEnv
  let roots := NameSet.ofList (coreResults.toList ++
    [``Nat, ``Ne, ``Eq.refl, ``Eq.trans, ``And.intro, ``Iff.intro,
     ``ExistsUnique, ``existsUnique_of_exists_of_unique, ``Arta.Rule.uniqueParts,
     ``Or.inl, ``Or.inr, ``Or.elim, ``OfNat.ofNat, ``instOfNatNat])
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := pilotRawKinds,
    eliminators := #[{
      name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)],
      positions := #[0, 1, 2, 5, 3, 4] }] }
  let goal ← withoutErrToSorry <| elabType (← match Lean.Parser.runParserCategory ambient `term goalText with
    | .ok node => pure node
    | .error error => throwError "{error}")
  synthesizeSyntheticMVarsNoPostponing
  let goal ← instantiateMVars goal
  let parsed ← try Parser.parseProof source (some (interface, goal))
    catch error => throwError "control parse: {error.toMessageData}"
  let initial ← getLCtx
  let context : Context := {
    interface, signature, telescope := initial, leaves := #[],
    recordDerivation := true }
  let context ← (produceContext context (fun c => checkProof c parsed.proof goal)).run' {}
  let (produced, _) ← (checkProof context parsed.proof goal).run {}
  let (_, checked) ← (checkControlArtifact context parsed.proof goal goal produced.term).run {}
  Parser.validateParsedSurface interface initial parsed checked.judgments

private def partsSource : String :=
  "Theorem parts_control\n  the following hold:\n    (a) ∀ n : ℕ, n = n;\n    (b) ∀ n : ℕ, n = n\nProof of (a)\n  Let n ∈ ℕ\n  Then n = n := Eq.refl n\nProof of (b)\n  Let n ∈ ℕ\n  Then n = n := Eq.refl n\n"

private def groupedSource : String :=
  "Theorem grouped_parts_control\n  the following hold:\n    (a) (0 : ℕ) = 0;\n    (b) (1 : ℕ) = 1;\n    (c) (0 : ℕ) = 0\nProof of (a) and (b)\n  Then (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 := ⟨Eq.refl 0, Eq.refl 1⟩\nProof of (c)\n  By (a), (0 : ℕ) = 0 := ‹(0 : ℕ) = 0›\n"

private def quantifiedSource : String :=
  "Theorem quantified_parts_control\n  ∀ n : ℕ, ∃! m : ℕ, m = n\nProof of existence\n  Let n ∈ ℕ\n  Then ∃ m : ℕ, m = n := ⟨n, Eq.refl n⟩\nProof of uniqueness\n  Let n ∈ ℕ\n  Let a ∈ ℕ\n  Let b ∈ ℕ\n  Suppose a = n\n  Suppose b = n\n  Then a = b := Eq.trans ‹a = n› (Eq.symm ‹b = n›)\n"

private def scopeSource : String :=
  "Theorem scope_control\n  (0 : ℕ) = 0 ↔ (0 : ℕ) = 0\nProof\n  First suppose (0 : ℕ) = 0\n    Then (0 : ℕ) = 0 := this\n  Conversely, suppose (0 : ℕ) = 0\n    Then (0 : ℕ) = 0 := this\n"

private def claimBlockSource : String :=
  "Theorem claim_block_control\n  (0 : ℕ) = 0\nProof\n  We claim that (0 : ℕ) = 0\n    Then (0 : ℕ) = 0 := Eq.refl 0\n  Then (0 : ℕ) = 0 := this\n"

private def loneIndentedSource : String :=
  "Theorem lone_scope_control\n  ∀ n : ℕ, n = n\nProof\n  Let n ∈ ℕ\n    Then n = n := Eq.refl n\n"

private def negativeCaseSource : String :=
  "Theorem negative_case_control\n  ∀ n : ℕ, n = 0 ∨ n ≠ 0\nProof\n  Let n ∈ ℕ\n  We consider the cases n = 0 and n ≠ 0\n  Case n = 0\n    Then n = 0 ∨ n ≠ 0 := Or.inl this\n  Case n ≠ 0\n    Then n = 0 ∨ n ≠ 0 := Or.inr ‹n ≠ 0›\n"

private def thusSource : String :=
  "Theorem thus_control\n  (0 : ℕ) = 0\nProof\n  We have (0 : ℕ) = 0\n    := Eq.refl 0\n  Thus (0 : ℕ) = 0\n    := this\n"

elab "#extension_controls" : command => liftTermElabM do
  refuses "the earlier binder `existence` is still in scope" do
    let text := quantifiedSource.replace "Theorem quantified_parts_control\n" "Theorem quantified_parts_control\n  Let existence ∈ ℕ\n"
    discard <| Parser.parseProof text
  verify partsSource "(∀ n : ℕ, n = n) ∧ (∀ n : ℕ, n = n)"
  logInfo "EXTENSION_ACCEPTED: multipart source, core, kernel, surface"
  refuses "named twice" do
    let _ ← Parser.parseProof (partsSource.replace "Proof of (b)" "Proof of (a)")
    pure ()
  refuses "never named" do
    let [first, _] := partsSource.splitOn "Proof of (b)" | throwError "missing test heading"
    let _ ← Parser.parseProof first
    pure ()
  logInfo "EXTENSION_START: grouped parts"
  verify groupedSource "(0 : ℕ) = 0 ∧ (1 : ℕ) = 1 ∧ (0 : ℕ) = 0"
  logInfo "EXTENSION_ACCEPTED: grouped part remains available by its source label"
  logInfo "EXTENSION_START: quantified parts"
  verify quantifiedSource "∀ n : ℕ, ∃! m : ℕ, m = n"
  logInfo "EXTENSION_ACCEPTED: quantified parts introduce binders separately"
  verify scopeSource "(0 : ℕ) = 0 ↔ (0 : ℕ) = 0"
  logInfo "EXTENSION_ACCEPTED: sibling scoped directions"
  verify claimBlockSource "(0 : ℕ) = 0"
  logInfo "EXTENSION_ACCEPTED: claim block proves its stated obligation"
  verify (claimBlockSource.replace "\n" "\r\n") "(0 : ℕ) = 0"
  logInfo "EXTENSION_ACCEPTED: source slices preserve CRLF byte positions"
  refuses "end of input" do
    let _ ← Parser.parseProof (claimBlockSource ++ "\n#check Nat\n")
    pure ()
  logInfo "EXTENSION_REFUSED: trailing command cannot escape the byte read"
  refuses "an indented block of sentences, other than a claim's proof" do
    verify loneIndentedSource "∀ n : ℕ, n = n"
  logInfo "EXTENSION_REFUSED: lone terminal scope is indented"
  refuses "Show states a different goal" do
    verify (scopeSource.replace "Then (0 : ℕ) = 0" "Then (0 : ℕ) = 1")
      "(0 : ℕ) = 0 ↔ (0 : ℕ) = 0"
  refuses "raw: unresolved identifier firstAssumption" do
    let escaping := (scopeSource.replace "First suppose (0 : ℕ) = 0"
      "First suppose (0 : ℕ) = 0, and call this firstAssumption").replace
      "Then (0 : ℕ) = 0 := this\n  Conversely" "By firstAssumption, (0 : ℕ) = 0 := this\n  Conversely"
      |>.replace ":= this" ":= firstAssumption"
    verify escaping "(0 : ℕ) = 0 ↔ (0 : ℕ) = 0"
  verify negativeCaseSource "∀ n : ℕ, n = 0 ∨ n ≠ 0"
  refuses "case heading differs" do
    let _ ← Parser.parseProof (negativeCaseSource.replace "Case n ≠ 0" "Case n ≠ 1")
    pure ()
  logInfo "EXTENSION_ACCEPTED: disequality case heading; changed proposition refused"
  for word in ["Thus", "So", "Hence"] do
    verify (thusSource.replace "Thus" word) "(0 : ℕ) = 0"
  logInfo "EXTENSION_ACCEPTED: Thus, So and Hence use an argument fact"
  refuses "hence has no fact occurrence" do
    verify (thusSource.replace ":= this" ":= Eq.refl 0") "(0 : ℕ) = 0"
  logInfo "EXTENSION_REFUSED: duplicate/missing part, changed scoped goal, empty Thus dependence"

#extension_controls
end ArtaCore.Input
