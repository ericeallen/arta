import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.SurfaceCheck
import ArtaCore.Input.Interfaces

/-! The partition controls use source bytes and the independent core/kernel/surface
checks. Equal condition formulas do not identify their distinct source labels. -/
namespace ArtaCore.Input.PartsControls
open Lean Meta Elab Term Command

private def refuses (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let failure ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let some message := failure | throwError "parts mutation unexpectedly accepted: {fragment}"
  unless (message.splitOn fragment).length > 1 do
    throwError "parts mutation expected {fragment}, got {message}"

private def formula (text : String) : TermElabM Expr := do
  let .ok stx := Lean.Parser.runParserCategory (← getEnv) `term text
    | throwError "parts control formula did not parse: {text}"
  let value ← withoutErrToSorry <| elabType stx
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

private def verify (source goalText : String) (surfaceInput : Parser.ParsedProof → Parser.ParsedProof := id) :
    TermElabM Unit := do
  let ambient ← getEnv
  let roots := NameSet.ofList (coreResults.toList ++ [``Nat, ``Eq.refl, ``Eq.trans,
    ``And.intro, ``Iff.intro, ``True.intro, ``Arta.Equivalent, ``ExistsUnique,
    ``existsUnique_of_exists_of_unique, ``OfNat.ofNat, ``instOfNatNat])
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature, rawKinds := pilotRawKinds }
  let goal ← formula goalText
  let parsed ← Parser.parseProof source (some (interface, goal))
  let initial ← getLCtx
  let context : Context := {
    interface, signature, telescope := initial, leaves := #[], recordDerivation := true }
  let context ← (produceContext context (fun c => checkProof c parsed.proof goal)).run' {}
  let (produced, _) ← (checkProof context parsed.proof goal).run {
    environments := #[(signature, ambient)] }
  let binders := initial.foldl (init := #[]) fun values declaration => values.push declaration.toExpr
  let acceptedType := initial.mkForall binders goal false
  let acceptedValue := initial.mkLambda binders produced.term false
  let (_, measurements) ← (do
    typed ambient signature {} acceptedValue acceptedType
    let _ ← checkControlArtifact context parsed.proof goal acceptedType acceptedValue
    : CheckM Unit).run { environments := #[(signature, ambient)] }
  Parser.validateParsedSurface interface initial (surfaceInput parsed) measurements.judgments

private def formulaSource : String :=
  "Theorem formula_parts_control\n  the following hold:\n    (a) (0 : ℕ) = 0;\n    (b) (1 : ℕ) = 1.\nProof that (0 : ℕ) = 0\n  Then (0 : ℕ) = 0 := Eq.refl 0\nProof of (b)\n  Then (1 : ℕ) = 1 := Eq.refl 1\n"

private def quantifiedFormulaSource : String :=
  "Theorem quantified_formula_parts_control\n  ∀ n : ℕ, ∃! m : ℕ, m = n.\nProof that ∀ n : ℕ, ∃ m : ℕ, m = n\n  Let n ∈ ℕ\n  Then ∃ m : ℕ, m = n := ⟨n, Eq.refl n⟩\nProof of uniqueness\n  Let n ∈ ℕ\n  Let a ∈ ℕ\n  Let b ∈ ℕ\n  Suppose a = n\n  Suppose b = n\n  Then a = b := Eq.trans ‹a = n› (Eq.symm ‹b = n›)\n"

private def aliasSource : String :=
  "Theorem aliases_control\n  (0 : ℕ) = 0 ↔ (0 : ℕ) = 0.\nProof of the converse\n  Suppose (0 : ℕ) = 0\n  Then (0 : ℕ) = 0 := this\nProof of the  forward direction\n  Suppose (0 : ℕ) = 0\n  By the converse, (0 : ℕ) = 0\n    := ‹(0 : ℕ) = 0 → (0 : ℕ) = 0› this\n"

private def conditionsHeader : String :=
  "Theorem conditions_parts_control\n  the following are equivalent:\n    (a) (0 : ℕ) = 0;\n    (b) (0 : ℕ) = 0;\n    (c) (0 : ℕ) = 0.\n"

private def edgeBlock (left right : String) : String :=
  s!"Proof that {left} implies {right}\n  Suppose (0 : ℕ) = 0\n  Then (0 : ℕ) = 0 := this\n"

private def conditionsSource : String :=
  conditionsHeader ++ edgeBlock "(a)" "(b)" ++ edgeBlock "(b)" "(a)" ++
    edgeBlock "(a)" "(c)" ++ edgeBlock "(c)" "(a)"

private def groupedConditionsSource : String :=
  conditionsHeader ++
    "Proof that (b) implies (a) and (a) implies (b)\n  Then ((0 : ℕ) = 0 → (0 : ℕ) = 0) ∧ ((0 : ℕ) = 0 → (0 : ℕ) = 0)\n    := ⟨fun h ↦ h, fun h ↦ h⟩\n" ++
    edgeBlock "(c)" "(a)" ++ edgeBlock "(a)" "(c)"

-- These declarations occur after the imported table was frozen. Explicit
-- fixtures below inspect the matcher; the book reader cannot adopt them.
private def Wrapped (proposition : Prop) : Prop := proposition
private theorem wrappedIntro {proposition : Prop} (proof : proposition) : Wrapped proposition := proof
attribute [premise_name "wrapped proof" 0] wrappedIntro

private theorem higherOrderIntro {predicate : Nat → Prop} (all : ∀ n, predicate n) :
    ∀ n, predicate n := all
attribute [premise_name "all values" 0] higherOrderIntro
attribute [local premise_name "the late reverse" 1] Iff.intro

elab "#parts_controls" : command => liftTermElabM do
  verify formulaSource "(0 : Nat) = 0 ∧ (1 : Nat) = 1"
  verify quantifiedFormulaSource "∀ n : Nat, ∃! m : Nat, m = n"
  logInfo "PARTS_ACCEPTED: formula headings, including quantified formulas with binder commas"
  let goal := "(∃ old : ℕ, old = 0) ∧ (1 : ℕ) = 1"
  let part (heading witness : String) := "Theorem part_binder\n  the following hold:\n" ++
    "    (a) ∃ fresh : ℕ, fresh = 0;\n    (b) (1 : ℕ) = 1.\n" ++ heading ++
    "\n  Take " ++ witness ++ "\n  Then (0 : ℕ) = 0 := Eq.refl 0\nProof of (b)\n  Then (1 : ℕ) = 1 := Eq.refl 1\n"
  let restated := "Proof that ∃ zzz : ℕ, zzz = 0"
  verify (part restated "zzz = 0") goal
  verify (part restated "0") goal
  verify (part "Proof of (a)" "fresh = 0") goal
  refuses "write `Take zzz = 0`" (verify (part restated "fresh = 0") goal)
  logInfo "PARTS_ACCEPTED: the nearest written statement names a part's witness"
  refuses "binder names differ from its heading" do
    verify (part restated "zzz = 0") goal fun parsed =>
      {parsed with proof := {parsed.proof with headingBinders := some #[`fresh]}}
  let named := quantifiedFormulaSource.replace "Then ∃ m : ℕ, m = n := ⟨n, Eq.refl n⟩"
    "Take m = n\n  Then n = n := Eq.refl n"
  refuses "binder names differ from its parts" do
    verify named "∀ n : Nat, ∃! m : Nat, m = n" fun parsed =>
      {parsed with proof := {parsed.proof with partBinders := none}}
  logInfo "PARTS_REFUSED: the surface check catches altered binder names in direct and derived parts"
  refuses "names no declared part" do
    let _ ← Parser.parseProof (formulaSource.replace "Proof that (0 : ℕ) = 0" "Proof that (0 : ℕ) = 1")
    pure ()
  logInfo "PARTS_REFUSED: mutated formula heading"
  verify aliasSource "(0 : Nat) = 0 ↔ (0 : Nat) = 0"
  logInfo "PARTS_ACCEPTED: reordered headings, whitespace normalization, alternate alias citation"
  refuses "names no declared part" do
    let _ ← Parser.parseProof (aliasSource.replace "Proof of the converse" "Proof of the late reverse")
    pure ()
  logInfo "PARTS_REFUSED: a late alias cannot extend the frozen imported table"
  let conditionsGoal := "Arta.Equivalent [(0 : Nat) = 0, (0 : Nat) = 0, (0 : Nat) = 0]"
  verify conditionsSource conditionsGoal
  verify groupedConditionsSource conditionsGoal
  logInfo "PARTS_ACCEPTED: grouped and noncanonical source graphs with deterministic path bridges"
  refuses "no source implication path" do
    let _ ← Parser.parseProof (conditionsHeader ++ edgeBlock "(a)" "(b)" ++ edgeBlock "(b)" "(a)")
    pure ()
  refuses "named twice" do
    let _ ← Parser.parseProof (conditionsSource ++ edgeBlock "(a)" "(b)")
    pure ()
  logInfo "PARTS_REFUSED: disconnected equal-formula label and repeated source edge"
  for (rule, text, premiseName) in #[
      (``wrappedIntro, "(0 : Nat) = 0", "wrapped proof"),
      (``higherOrderIntro, "∀ n : Nat, n = n", "all values")] do
    let target ← formula text
    let legacy ← withoutModifyingState do
      return (← Arta.ProofParts.fromRule? rule target).isSome
    unless legacy do throwError "legacy matcher did not demonstrate the expected broader match"
    let fixture : Array Arta.PremiseNames.Declaration := #[{
      rule, words := premiseName.splitOn " ", premise := 0, kind := .goal }]
    unless (← Parser.firstOrderRuleParts? rule target fixture).isNone do
      throwError "first-order matcher accepted unfolding or higher-order abstraction"
    if Parser.importedPartDeclarations.any (·.rule == rule) then
      throwError "late declaration enlarged the imported part registry"
  logInfo "PARTS_REFUSED: reducible-head and higher-order rule matches; legacy acceptance observed"
  let target ← formula "Wrapped ((0 : Nat) = 0)"
  let fixture : Array Arta.PremiseNames.Declaration := #[{
    rule := ``wrappedIntro, words := ["wrapped", "proof"], premise := 0, kind := .goal }]
  unless (← Parser.firstOrderRuleParts? ``wrappedIntro target fixture).isSome do
    throwError "first-order matcher refused its literal declared conclusion"
  logInfo "PARTS_ACCEPTED: literal first-order rule match"
  let directions ← formula "(0 : Nat) = 0 ↔ (0 : Nat) = 0"
  let incomplete : Array Arta.PremiseNames.Declaration := #[{
    rule := ``Iff.intro, words := ["second", "direction"], premise := 1, kind := .goal }]
  unless (← Parser.firstOrderRuleParts? ``Iff.intro directions incomplete).isNone do
    throwError "part rule accepted an unnamed propositional premise"
  logInfo "PARTS_REFUSED: introduction rule with an unnamed propositional premise"

#parts_controls
end ArtaCore.Input.PartsControls
