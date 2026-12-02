import ArtaCore.Checker

/-! Native reading must finish before records can supply universe levels. These
controls also pin the checker-computed universe instances of rule constants. -/
set_option autoImplicit false
namespace ArtaCore.NativeReadingTests
open Lean Meta Elab Term Command

syntax (name := generatedReflSyntax) "generatedRefl" : term
macro_rules
  | `(generatedRefl) => `(Eq.refl (_ : True))

theorem _root_.Nat.nativeReadingLock (_n : Nat) (h : True) (_eq : h = True.intro) : True := h

class DiamondZero (A : Type) where zero : A
class DiamondAdd (A : Type) where add : A → A → A
class DiamondPair (A : Type) extends DiamondZero A, DiamondAdd A
class DiamondLaw (A : Type) extends DiamondPair A
structure DiamondBox (A : Type) [DiamondPair A] where value : A
def diamondBoxFunction {A : Type} [DiamondPair A] (_box : DiamondBox A) : A → Prop :=
  fun _ => True
instance diamondBoxCoeFun {A : Type} [DiamondPair A] : CoeFun (DiamondBox A) (fun _ => A → Prop) where
  coe := diamondBoxFunction
def diamondFormula {A : Type} [DiamondPair A] (_box : DiamondBox A) : Prop := True
def typeFormula {F : Type} (_value : F) : Prop := True

namespace EliminatorOverload
def selected (n : Nat) : Nat := n
end EliminatorOverload
namespace DataOverload
def selected (b : Bool) : Bool := b
end DataOverload
open EliminatorOverload DataOverload

class Compound (n : Nat) (_h : n = n) : Type where
attribute [instance] Compound.mk
abbrev CompoundAlias := Compound 0 (Eq.refl 0)
def compoundFormula [CompoundAlias] : Prop := True

class ProofBox : Prop where
  proof : True
class CompoundProjection (_h : True) : Type where
attribute [instance] CompoundProjection.mk
-- Construct the alias through the kernel API so proof extraction cannot replace
-- the projection with an auxiliary theorem constant before the reader sees it.
elab "#native_projection_fixture" : command => liftCoreM do
  let box := mkApp (Lean.mkConst ``ProofBox.mk) (Lean.mkConst ``True.intro)
  let proof := Expr.proj ``ProofBox 0 box
  addDecl (.defnDecl {
    name := `ArtaCore.NativeReadingTests.ProjectionAlias, levelParams := [],
    type := .sort (.succ .zero),
    value := mkApp (Lean.mkConst ``CompoundProjection) proof,
    hints := .abbrev, safety := .safe })
  setReducibilityStatus `ArtaCore.NativeReadingTests.ProjectionAlias .reducible

#native_projection_fixture

def projectionFormula [ProjectionAlias] : Prop := True

elab "#native_reading_fixture" : command => liftCoreM do
  addDecl (.defnDecl {
    name := `Nat.nativeReadingPhantom, levelParams := [`u],
    type := .forallE `n (Lean.mkConst ``Nat) (Lean.mkConst ``Nat) .default,
    value := .lam `n (Lean.mkConst ``Nat) (.bvar 0) .default,
    hints := .regular 0, safety := .safe })

#native_reading_fixture

private def makeReading (source : String) (term : Expr) : RecordedReading :=
  {source, levels := constantUniverseVectors term}

private def expectRefusal (action : CheckM Unit) (expected : Option String := none) : CheckM Unit := do
  let saved ← Term.saveState
  let failure ← try let _ ← action.run {}; pure none
    catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  match failure with
  | some actual =>
    if let some expected := expected then
      unless actual == expected do throwError "expected `{expected}`, got `{actual}`"
  | none => throwError "an inconsistent rule universe instance was accepted"

private def requireCanonicalHeads (term : Expr) (names : Array Name) (level : Level) : CheckM Unit := do
  term.forEach fun node => do
    if let .const name levels := node then
      if names.contains name && levels != [level] then
        throwError "noncanonical computed rule head {name}: {levels}, expected {[level]}"

private def diamondTelescope : CheckM (Telescope × Expr × Expr) := do
  let (ctx, carrier) ← addVariable {} `A (.sort (.succ .zero))
  let (ctx, law) ← addVariable ctx `law (mkApp (Lean.mkConst ``DiamondLaw) carrier)
  let ctx := ctx.setBinderInfo law.fvarId! .instImplicit
  let pair := mkApp2 (Lean.mkConst ``DiamondLaw.toDiamondPair) carrier law
  let zeroPart := mkApp2 (Lean.mkConst ``DiamondPair.toDiamondZero) carrier pair
  let addPart := mkApp2 (Lean.mkConst ``DiamondPair.toDiamondAdd) carrier pair
  let composite := mkApp3 (Lean.mkConst ``DiamondPair.mk) carrier zeroPart addPart
  let boxType := mkApp2 (Lean.mkConst ``DiamondBox) carrier composite
  let (ctx, _) ← addVariable ctx `box boxType
  return (ctx, boxType, composite)

private def explicitDiamondDictionary : String :=
  "(@DiamondPair.mk A " ++
  "(@DiamondPair.toDiamondZero A (@DiamondLaw.toDiamondPair A law)) " ++
  "(@DiamondPair.toDiamondAdd A (@DiamondLaw.toDiamondPair A law)))"

private def explicitDiamondFormula : String :=
  s!"@typeFormula (@DiamondBox A {explicitDiamondDictionary}) box"

elab "#native_reading_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← match closure ambient {``True, ``True.intro, ``False, ``Nat, ``Nat.zero,
      ``Nat.nativeReadingPhantom, ``Nat.nativeReadingLock, ``OfNat.ofNat, ``instOfNatNat,
      ``Eq, ``Eq.refl, ``Exists, ``Exists.intro,
      ``CompoundAlias, ``Compound.mk, ``compoundFormula,
      ``diamondFormula, ``typeFormula, ``DiamondLaw, ``DiamondBox, ``diamondBoxCoeFun,
      ``EliminatorOverload.selected, ``DataOverload.selected,
      ``ProjectionAlias, ``CompoundProjection.mk, ``projectionFormula,
      ``Rule.choose, ``Rule.take, ``Rule.note} with
    | .ok value => pure value
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_» |>.insert `«term‹_›» |>.insert ``generatedReflSyntax}
  let base : Context := {interface, signature, telescope := {}, leaves := #[]}
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let nat := Lean.mkConst ``Nat
  let zero := Lean.mkConst ``Nat.zero
  let one := Level.succ .zero
  let noncanonical := Level.max one .zero
  let otherNoncanonical := Level.imax one one
  let existsGoal := mkApp2 (Lean.mkConst ``Exists [one]) nat
    (.lam `n nat truth .default)
  let letDefProof := Proof.letDef `n (.supplied zero)
    (.show {} (.supplied truth) (.supplied evidence))
  let chooseProof := Proof.choose {} `n (.supplied nat) `h (.supplied truth)
    (.supplied (mkAppN (Lean.mkConst ``Exists.intro [one])
      #[nat, .lam `n nat truth .default, zero, evidence]))
    (.show {} (.supplied truth) (.term "(fun _ : Nat => True.intro) n"))
  let takeProof := Proof.take (.supplied zero) (.show {} (.supplied truth) (.supplied evidence))
  let controls : Array (String × CheckM Unit) := #[
    ("L2/overloaded-selected-eliminator-refused", do
      let candidates := ResolveName.resolveGlobalName ambient (← getOptions)
        (← getCurrNamespace) (← getOpenDecls) `selected
      let allowed := candidates.filter fun (name, _) => signature.contains name
      unless allowed.length == 2 &&
          allowed.any (·.1 == ``EliminatorOverload.selected) &&
          allowed.any (·.1 == ``DataOverload.selected) do
        throwError "selected eliminator control requires both allowed overloads"
      let i := {interface with eliminators := #[{
        name := ``EliminatorOverload.selected, cases := #[], positions := #[]}]}
      expectRefusal (do
        let _ ← readLeanTerm i signature {} "selected (0 : Nat)" (some nat))
        (some "raw: declared eliminator ArtaCore.NativeReadingTests.EliminatorOverload.selected cannot occur in a term")),
    ("U1/generated-proof-placeholder-is-not-written", do
      let goal := mkApp3 (Lean.mkConst ``Eq [.zero]) truth evidence evidence
      let fixed := mkApp2 (Lean.mkConst ``Eq.refl [.zero]) truth evidence
      let generated ← checkProducedJustification base (.term "generatedRefl") goal
      let explicit ← checkProducedJustification base (.term "Eq.refl True.intro") goal
      unless sameTerm generated.term fixed && sameTerm explicit.term fixed do
        throwError "generated placeholder and explicit proof have different native readings"),
    ("L3/postponed-written-proof-hole-unified-natively", do
      let source := "(0).nativeReadingLock _ (Eq.refl True.intro)"
      let checked ← checkProducedJustification base (.term source) truth
      unless (constants checked.term).contains ``Nat.nativeReadingLock &&
          !checked.term.hasExprMVar do
        throwError "postponed native proof placeholder was not completed"),
    ("U3/Choose-noncanonical-record-refused", do
      let c ← produceContext base (fun c => checkProof c chooseProof truth)
      let c := {c with constantInstances := c.constantInstances.map fun record =>
        if record.name == ``Exists then {record with levels := [noncanonical]}
        else if record.name == ``Rule.choose then {record with levels := [otherNoncanonical]}
        else record}
      expectRefusal (expected := some "computed rule universe instance differs from record") do
        let _ ← checkProof c chooseProof truth),
    ("U3/Take-noncanonical-record-refused", do
      let c ← produceContext base (fun c => checkProof c takeProof existsGoal)
      let c := {c with constantInstances := c.constantInstances.map fun record =>
        if record.name == ``Rule.take then {record with levels := [noncanonical]} else record}
      expectRefusal (expected := some "computed rule universe instance differs from record") do
        let _ ← checkProof c takeProof existsGoal),
    ("U3/LetDef-noncanonical-record-refused", do
      let c ← produceContext base (fun c => checkProof c letDefProof truth)
      let c := {c with constantInstances := c.constantInstances.map fun record =>
        if record.name == ``Eq then {record with levels := [noncanonical]}
        else if record.name == ``Eq.refl then {record with levels := [otherNoncanonical]}
        else record}
      expectRefusal (expected := some "computed rule universe instance differs from record") do
        let _ ← checkProof c letDefProof truth),
    ("U3/shared-canonical-rule-heads", do
      for (proof, goal, names) in #[(chooseProof, truth, #[``Exists, ``Rule.choose]),
          (takeProof, existsGoal, #[``Rule.take]), (letDefProof, truth, #[``Eq, ``Eq.refl])] do
        let c ← produceContext base (fun c => checkProof c proof goal)
        let checked ← (checkProof c proof goal).run' {}
        requireCanonicalHeads checked.term names one),
    ("U3/inconsistent-rule-vectors-refused", do
      for (proof, goal, names) in #[(chooseProof, truth, #[``Exists, ``Rule.choose]),
          (takeProof, existsGoal, #[``Rule.take]), (letDefProof, truth, #[``Eq, ``Eq.refl])] do
        let c ← produceContext base (fun c => checkProof c proof goal)
        for name in names do
          expectRefusal do
            let wrong := {c with constantInstances := c.constantInstances.map fun record =>
              if record.name == name then {record with levels := [.zero]} else record}
            let _ ← checkProof wrong proof goal),
    ("U4/postponed-dot-notation", do
      let source := "(0).nativeReadingPhantom = 0"
      -- Use native elaboration for every node except the unconstrained phantom
      -- level; the record still contains only the occurrence-level vectors.
      let observation ← withOptions (·.setBool `artaCore.compareNative true) <|
        NativeOracle.observe ambient signature {} {} {} source (some (.sort .zero))
      let some (.ok pattern) := observation | throwError "fixture has no native reading"
      let native := pattern.term
      let fixed := native.replace fun node =>
        if node.isConstOf ``Nat.nativeReadingPhantom then
          some (Lean.mkConst ``Nat.nativeReadingPhantom [one]) else none
      let c := {base with readingInstances := #[makeReading source fixed]}
      c.beginJudgment truth
      let checked ← c.readWritten (.text source) (some (.sort .zero))
      unless sameTerm checked fixed do throwError "postponed notation lost its recorded level"),
    ("U4/superclass-diamond-preserves-native-instance", do
      let (ctx, _, composite) ← diamondTelescope
      let checked ← readStated interface signature ctx "diamondFormula box" (some (.sort .zero))
      unless sameTerm checked.getAppArgs[1]! composite do
        throwError "the native superclass instance was replaced by a new resolution result"),
    ("U4/inferred-type-preserves-native-dictionary", do
      let (ctx, boxType, _) ← diamondTelescope
      let checked ← readStated interface signature ctx "typeFormula box" (some (.sort .zero))
      unless sameTerm checked.getAppArgs[0]! boxType do
        throwError "the inferred type's native dictionary was replaced"),
    ("L4/native-function-coercion-preserves-inherited-dictionary", do
      let (ctx, boxType, composite) ← diamondTelescope
      let carrier := boxType.getAppArgs[0]!
      let some box := ctx.findFromUserName? `box | throwError "missing native coercion fixture"
      let (ctx, element) ← addVariable ctx `element carrier
      let checked ← readStated interface signature ctx "box element" (some (.sort .zero))
      let expected := mkAppN (Lean.mkConst ``diamondBoxFunction)
        #[carrier, composite, box.toExpr, element]
      unless sameTerm checked expected do
        throwError "native function coercion changed its inherited dictionary"),
    ("L4/explicit-inherited-dictionary-refused", do
      let (ctx, _, _) ← diamondTelescope
      expectRefusal (do
        let _ ← readStated interface signature ctx explicitDiamondFormula (some (.sort .zero)))
        (some s!"stated read `{explicitDiamondFormula}` failed: stated: instance argument differs from native instance resolution")),
    ("L4/inferred-argument-does-not-authenticate-explicit-copy", do
      let (ctx, _, _) ← diamondTelescope
      let source := s!"typeFormula box = ({explicitDiamondFormula})"
      expectRefusal (do
        let _ ← readStated interface signature ctx source (some (.sort .zero)))
        (some s!"stated read `{source}` failed: stated: instance argument differs from native instance resolution")),
    ("L4/native-coercion-does-not-authenticate-explicit-copy", do
      let (ctx, boxType, _) ← diamondTelescope
      let (ctx, _) ← addVariable ctx `element boxType.getAppArgs[0]!
      let source := s!"box element = (@diamondBoxFunction A {explicitDiamondDictionary} box element)"
      expectRefusal (do
        let _ ← readStated interface signature ctx source (some (.sort .zero)))
        (some s!"stated read `{source}` failed: stated: instance argument differs from native instance resolution")),
    ("U4/synthesized-constructor-proof-parameter", do
      let checked ← readStated interface signature {} "compoundFormula" (some (.sort .zero))
      unless checked.isAppOf ``compoundFormula do throwError "compound instance was not synthesized"),
    ("U4/synthesized-proposition-projection", do
      let checked ← readStated interface signature {} "projectionFormula" (some (.sort .zero))
      unless checked.isAppOf ``projectionFormula do throwError "projection instance was not synthesized"
      unless (checked.find? Expr.isProj).isSome do
        throwError "projection fixture lost its primitive projection"),
    ("U4/quotation-under-term-binder", do
      let (ctx, _) ← addVariable {} `P (.sort .zero)
      let p := (ctx.findFromUserName? `P).get!.toExpr
      let (ctx, _) ← addVariable ctx `Q (.sort .zero)
      let q := (ctx.findFromUserName? `Q).get!.toExpr
      let (ctx, h) ← addVariable ctx `h p
      let c := {base with telescope := ctx}
      let target := .forallE `x q p .default
      let checked ← checkProducedJustification c (.term "fun x : Q => ‹P›") target
      unless sameTerm checked.term (.lam `x q h .default) do
        throwError "quotation failed to resolve in the sentence telescope"),
    ("U4/extended-ambient-environment", do
      let name := `ArtaCore.NativeReadingTests.extendedProof
      let decl := Declaration.axiomDecl {name, levelParams := [], type := truth, isUnsafe := false}
      let extended ← match ambient.addDeclCore 0 0 decl none with
        | .ok environment => pure environment
        | .error _ => throwError "cannot construct extended ambient fixture"
      unless (← getEnv).find? name |>.isNone do throwError "extended fixture leaked into command environment"
      let sig := signature.insert name
      let extendedInterface := {interface with
        ambient := extended, signature := sig, base := sig, results := sig}
      let c := {base with
        interface := extendedInterface, signature := sig, cachedClosures := #[]
        constantInstances := #[{path := #[], name, levels := []}]}
      let checked ← checkJustification c (.app (.label name) #[]) truth
      unless checked.term.isConstOf name do throwError "extended ambient theorem changed"
      let source := name.toString
      let written := {c with
        constantInstances := #[], readingInstances := #[{source, levels := #[[]]}]}
      let read ← (checkJustification written (.term source) truth).run' {}
      unless read.term.isConstOf name do throwError "extended ambient written theorem changed")]
  let mut failures : Nat := 0
  for (label, action) in controls do
    let saved ← Term.saveState
    let failure ← try let _ ← action.run {}; pure none
      catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match failure with
    | none => logInfo m!"NATIVE_READING_PASSED/{label}"
    | some message =>
      failures := failures + 1
      logError m!"NATIVE_READING_FAILED/{label}: {message}"
  if failures > 0 then throwError "{failures}/{controls.size} native reading controls failed"
  logInfo m!"NATIVE_READING_CONTROLS_PASSED: {controls.size}"

#native_reading_controls
end ArtaCore.NativeReadingTests
