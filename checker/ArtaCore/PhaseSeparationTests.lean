import ArtaCore.RecordFuzzer

/-! Reading and artifact controls. Each test changes only a derivation's
records. Positive controls compare the checked term with its native reading. -/
set_option autoImplicit false
namespace ArtaCore.PhaseSeparationTests
open Lean Meta Elab Term Command

/-- error: failed to synthesize -/
#guard_msgs (error, substring := true) in
example : ReadM HostCache := get

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example (c : Context) : ReadM Expr := c.constant ``True

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example (ambient : Environment) (ctx : Telescope) (contextClean : telescopeHasMVars ctx = false)
    (expected : Option Expr) (expectedClean : expected.any Expr.hasMVar = false) : Reading := {
  ambient, source := "unfinished", telescope := ctx, term := .mvar ⟨`unfinished⟩, expected,
  noMVars := (rfl : false = false), noTelescopeMVars := contextClean,
  noExpectedMVars := expectedClean }

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example (ambient : Environment) (term : Expr) (clean : term.hasMVar = false) (ctx : Telescope)
    (expected : Option Expr) (expectedClean : expected.any Expr.hasMVar = false) : Reading := {
  ambient, source := "unfinished context", telescope := ctx, term, expected, noMVars := clean,
  noTelescopeMVars := (rfl : true = true), noExpectedMVars := expectedClean }

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example (ambient : Environment) (term : Expr) (clean : term.hasMVar = false) (ctx : Telescope)
    (contextClean : telescopeHasMVars ctx = false) (expected : Option Expr) : Reading := {
  ambient, source := "unfinished expected type", telescope := ctx, term, expected, noMVars := clean,
  noTelescopeMVars := contextClean, noExpectedMVars := (rfl : true = true) }

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example : CheckM Expr := readExpressionPhase (do mkFreshExprMVar none)


structure Box where
  A : Type
  value : A
def pack {A : Type} (x : A) : Box := ⟨A, x⟩
theorem consumeNat (_n : Nat) : True := True.intro
theorem acceptTrue (h : True) : True := h
theorem explicitEchoType.{u} (A : Type u) (_x : A) : True := True.intro
theorem requireIntCloser (b : Box) (_h : b.A = Int) : True := True.intro
class Marker (A : Type) : Prop where valid : True
instance instMarkerNat : Marker Nat := ⟨True.intro⟩
instance unitZero : OfNat PUnit 0 := ⟨PUnit.unit⟩
theorem secretLemma : Marker PUnit := ⟨True.intro⟩
attribute [instance] secretLemma
structure MarkedBox where
  A : Type
  value : A
  marker : Marker A
def packMarker {A : Type} (x : A) [h : Marker A] : MarkedBox := ⟨A, x, h⟩
theorem relay (b : MarkedBox) (h : b.A = PUnit ∧ Marker PUnit) : Marker PUnit := h.2
structure ProofBox : Type where
  P : Prop
  proof : P
def packImplicitProof {P : Prop} {h : P} : ProofBox := ⟨P, h⟩
theorem takeProofBox (b : ProofBox) (_eq : b.proof = b.proof) : True := True.intro
structure NatBox where value : Nat
def packData (n : Nat) : NatBox := ⟨n⟩
theorem takeDataBox (b : NatBox) (_eq : b.value = 0) : True := True.intro
theorem eliminateBox (b : Box) (C : b.A → Prop) (minor : ∀ y, C y) (x : b.A) : C x := minor x
theorem proofLock (h : True) (_eq : h = True.intro) : True := h

abbrev NatAlias := Nat

def _root_.Nat.phaseAutoData (_n : Nat) (x : Nat := by exact 0) : Nat := x
def autoData (x : Nat := by exact 0) : Nat := x
theorem autoProof (n : Nat) (h : n ≠ 0 := by assumption) : n ≠ 0 := h
class PhaseDictionary where value : Nat
instance nativeDictionary : PhaseDictionary := ⟨0⟩
def dictionaryData [PhaseDictionary] : Nat := 0
def hiddenNatFormula {n : Nat} : Prop := n = n
syntax (name := forgedImplicitSyntax) "forgedImplicit" : term
elab_rules : term
  | `(forgedImplicit) =>
    return mkApp (Lean.mkConst ``hiddenNatFormula)
      (mkApp (Lean.mkConst ``dictionaryData)
        (mkApp (Lean.mkConst ``PhaseDictionary.mk) (mkNatLit 1)))

class DiamondZero (A : Type) where zero : A
class DiamondAdd (A : Type) where add : A → A → A
class DiamondPair (A : Type) extends DiamondZero A, DiamondAdd A
class DiamondLaw (A : Type) extends DiamondPair A
structure DiamondBox (A : Type) [DiamondPair A] where value : A
def diamondFormula {A : Type} [DiamondPair A] (_box : DiamondBox A) : Prop := True
def familyFormula {F : Unit → Type} (_value : (u : Unit) → F u) : Prop := True
namespace InScope
def overloaded : Nat := 0
end InScope
namespace AmbientOnly
def overloaded : Bool := false
end AmbientOnly
open InScope AmbientOnly

/-- Keep legal phantom parameters that the declaration elaborator would drop. -/
elab "#phase_fixtures" : command => liftCoreM do
  let pick := `ArtaCore.PhaseSeparationTests.Pick
  let pickType := Expr.forallE `A (.sort (.succ .zero)) (.sort (.succ .zero)) .default
  let ctor := Expr.forallE `A (.sort (.succ .zero))
    (.forallE `val (Lean.mkConst ``Nat) (mkApp (Lean.mkConst pick [.param `u]) (.bvar 1)) .default) .implicit
  addDecl (.inductDecl [`u] 1 [{name := pick, type := pickType, ctors := [{name := pick ++ `mk, type := ctor}]}] false)
  compileDecls #[pick]
  setEnv <| classExtension.addEntry (log := .decl pick) (← getEnv)
    {name := pick, outParams := #[], outLevelParams := #[]}
  let tag := `ArtaCore.PhaseSeparationTests.PhantomTag
  addDecl (.inductDecl [`u] 0 [{name := tag, type := .sort .zero, ctors := [{name := tag ++ `intro, type := Lean.mkConst tag [.param `u]}]}] false)
  compileDecls #[tag]
  addDecl (.defnDecl {
    name := `ArtaCore.PhaseSeparationTests.ExposedConstructor, levelParams := [],
    type := .sort .zero,
    value := mkApp (Lean.mkConst ``Nonempty [.max (.succ .zero) .zero]) (Lean.mkConst ``Nat),
    hints := .abbrev, safety := .safe })

#phase_fixtures
instance pickZero : Pick.{0} Nat := Pick.mk 0
instance pickOne : Pick.{1} Nat := Pick.mk 1
noncomputable def chosenPair.{u} {A : Type} (_x : A) [p : Pick.{u} A] : Prop × Nat :=
  (PhantomTag.{u}, @Pick.rec A (fun _ => Nat) (fun val => val) p)
@[instance_reducible] def choosePick.{u} [p : Pick.{u} Nat] : Pick.{u} Nat := p
theorem laterInstance.{u} (_f : PUnit.{u} → True) (_p : Pick.{u} Nat) : True := True.intro
theorem checkPickTag (x : Prop × Nat) {_hTag : x.1 = PhantomTag.{0}} (_h : True) : True := True.intro

private def abstractLocals (ctx : Telescope) (term : Expr) : Expr :=
  term.abstract (ctx.foldl (init := #[]) fun values d => values.push d.toExpr)

private def expectRefusal (action : CheckM Unit) (fragment : String := "") : CheckM Unit := do
  let saved ← Term.saveState
  let failure ← try action; pure none
    catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  match failure with
  | none => throwError "FALSE_ACCEPTANCE: forged records were accepted"
  | some message =>
    unless fragment.isEmpty || (message.splitOn fragment).length > 1 do
      throwError "unrelated refusal: expected `{fragment}`, got `{message}`"
    logInfo m!"PHASE_REFUSAL: {message}"

private structure FuzzJob where
  label : String
  context : Context
  proof : Proof
  goal : Expr
  acceptedType : Expr
  acceptedValue : Expr

private def checkNativeArtifact (fuzzJobs : IO.Ref (Array FuzzJob)) (label : String) (c : Context) (proof : Proof) (goal native : Expr) : CheckM Unit := do
  typed c.interface.ambient c.signature c.telescope native goal
  let frozen ← produceContext c (fun c => checkProof c proof goal)
  let locals := c.telescope.foldl (init := #[]) fun values d => values.push d.toExpr
  let acceptedType := c.telescope.mkForall locals goal false
  let acceptedValue := c.telescope.mkLambda locals native false
  try
    let _ ← (checkArtifact frozen proof goal acceptedType acceptedValue).run' {}
  catch error =>
    let actual ← (checkProof frozen proof goal).run' {}
    throwError "{error.toMessageData}; expected native {repr native}; assembled {repr actual.term}"
  fuzzJobs.modify (·.push {label, context := frozen, proof, goal, acceptedType, acceptedValue})

private def checkNativeJustification (fuzzJobs : IO.Ref (Array FuzzJob)) (label : String) (c : Context) (j : Justification)
    (goal native : Expr) : CheckM Unit :=
  checkNativeArtifact fuzzJobs label c (.show {} (.supplied (abstractLocals c.telescope goal)) j) goal native

private def checkCloserProduction (fuzzJobs : IO.Ref (Array FuzzJob)) (label : String)
    (c : Context) (j : Justification) (goal native : Expr) : CheckM Unit := do
  let producer := fun (_ : Name) (_ : Telescope) (_ : Array Expr) (_ : Expr) =>
    pure (Lean.mkConst ``True.intro : Expr)
  let proof : Proof := .show {} (.supplied (abstractLocals c.telescope goal)) j
  let (produced, measurements) ← (checkProof
    {c with producer := some producer, produceUniverses := true} proof goal).run {}
  unless sameTerm (← instantiateMVars produced.term) native do
    throwError "closer producer changed the native proof"
  let leaves ← measurements.generatedLeaves.mapM fun (path, term) => do
    pure {path, term := ← instantiateMVars term : Leaf}
  let frozen ← c.withUniverseRecords measurements
  checkNativeArtifact fuzzJobs label {frozen with leaves} proof goal native

private def nativeTerm (c : Context) (source : String) (expected : Option Expr) : CheckM Expr := do
  let sourceTree ← match Parser.runParserCategory c.interface.ambient `term source with
    | .ok sourceTree => pure sourceTree
    | .error message => throwError "native fixture parse: {message}"
  withEnv c.interface.ambient <| withTelescope c.telescope do
    let term ← withSynthesize (elabTerm sourceTree expected)
    instantiateMVars term

private def diamondTelescope : CheckM (Telescope × Expr) := do
  let (ctx, carrier) ← addVariable {} `A (.sort (.succ .zero))
  let (ctx, law) ← addVariable ctx `law (mkApp (Lean.mkConst ``DiamondLaw) carrier)
  let ctx := ctx.setBinderInfo law.fvarId! .instImplicit
  let pair := mkApp2 (Lean.mkConst ``DiamondLaw.toDiamondPair) carrier law
  let zero := mkApp2 (Lean.mkConst ``DiamondPair.toDiamondZero) carrier pair
  let add := mkApp2 (Lean.mkConst ``DiamondPair.toDiamondAdd) carrier pair
  let composite := mkApp3 (Lean.mkConst ``DiamondPair.mk) carrier zero add
  let boxType := mkApp2 (Lean.mkConst ``DiamondBox) carrier composite
  let (ctx, _) ← addVariable ctx `box boxType
  return (ctx, composite)

elab "#phase_separation_controls" : command => liftTermElabM do
  let fuzzJobs ← IO.mkRef (#[] : Array FuzzJob)
  let ambient ← getEnv
  let roots : NameSet := {``True, ``True.intro, ``False, ``Nat, ``Nat.zero, ``Nat.rec,
    ``Int, ``instOfNat, ``PUnit, ``PUnit.unit, ``Unit, ``instOfNatNat, ``OfNat.ofNat,
    ``Eq, ``Eq.refl, ``And, ``And.intro, ``Exists, ``Exists.intro, ``Nonempty, ``Nonempty.intro, ``ExposedConstructor,
    ``LE.le, ``LT.lt, ``instLENat, ``instLTNat, ``congrArg, ``absurd,
    ``pack, ``consumeNat, ``acceptTrue, ``explicitEchoType, ``requireIntCloser, ``instMarkerNat, ``unitZero, ``secretLemma, ``packMarker,
    ``relay, ``packImplicitProof, ``takeProofBox, ``packData, ``takeDataBox, ``eliminateBox,
    ``NatAlias, ``proofLock, ``Nat.phaseAutoData, ``autoData, ``autoProof, ``diamondFormula, ``familyFormula,
    ``DiamondLaw, ``DiamondBox, ``InScope.overloaded,
    ``nativeDictionary, ``dictionaryData, ``hiddenNatFormula,
    ``pickZero, ``pickOne, ``chosenPair, ``choosePick, ``laterInstance, ``checkPickTag, ``Rule.note, ``Rule.take}
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_» |>.insert `«term_≠_» |>.insert `«term‹_›»
      |>.insert `«term_≤_» |>.insert `«term_<_» |>.insert ``forgedImplicitSyntax,
    closers := #[{name := `evidence, theory := #[]}],
    eliminators := #[{name := ``eliminateBox, cases := #[(`one, 1)], positions := #[0, 1, 2, 3], hasMajor := false}] }
  let base : Context := {interface, signature, telescope := {}, leaves := #[]}
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let nat := Lean.mkConst ``Nat
  let zero := Lean.mkConst ``Nat.zero
  let one := Level.succ .zero
  let refl := fun level type value => mkApp2 (Lean.mkConst ``Eq.refl [level]) type value
  let equation := fun level type left right => mkApp3 (Lean.mkConst ``Eq [level]) type left right
  let truthEquation := equation .zero truth evidence evidence
  let truthRefl := refl .zero truth evidence
  let intWitness := refl (.succ one) (.sort one) (Lean.mkConst ``Int)
  let marker := mkApp (Lean.mkConst ``Marker) (Lean.mkConst ``PUnit [one])
  let secret := Lean.mkConst ``secretLemma
  let unitRefl := refl (.succ one) (.sort one) (Lean.mkConst ``PUnit [one])
  let markerWitness := mkAppN (Lean.mkConst ``And.intro)
    #[equation (.succ one) (.sort one) (Lean.mkConst ``PUnit [one]) (Lean.mkConst ``PUnit [one]),
      marker, unitRefl, secret]
  let attacked := Justification.app (.label ``requireIntCloser)
    #[.term "pack 0", .closer `evidence #[]]
  let controls : Array (String × CheckM Unit) := #[
    ("L4/native-error-recovery", do
      -- Scope must not hide native recovery behind missing labeled-sorry support.
      let recoverySignature ← match closure ambient (signature.insert ``sorryAx |>.insert ``Unit.unit
          |>.insert ``Function.const |>.insert ``Lean.Name) with
        | .ok selected => pure selected
        | .error message => throwError "{message}"
      let recoveryInterface := {interface with signature := recoverySignature, base := recoverySignature}
      expectRefusal (fragment := "type mismatch") do
        let _ ← monadMap (m := TermElabM)
          (fun action => withReader (fun (context : Term.Context) =>
            {context with errToSorry := true}) action) <|
          readLeanTerm recoveryInterface recoverySignature {} "Nat.succ True.intro" (some nat)
        pure ()),
    ("L1/unregistered-native-result", do
      expectRefusal (fragment := "unresolved native phase result") do
        let _ ← readExpressionPhase (do mkFreshExprMVar none)
        pure ()),
    ("L1/standalone-closer-production", do
      checkCloserProduction fuzzJobs "standalone-closer-production" base
        (.closer `evidence #[]) truth evidence),
    ("L1/application-closer-production", do
      checkCloserProduction fuzzJobs "application-closer-production" base
        (.app (.label ``acceptTrue) #[.closer `evidence #[]]) truth
        (mkApp (Lean.mkConst ``acceptTrue) evidence)),
    ("L1/each-written-argument-is-read-alone", do
      expectRefusal (fragment := "unresolved written term") do
        let _ ← checkProducedJustification base
          (.app (.label ``explicitEchoType) #[.term "_", .term "0"]) truth),
    ("L1/numeral-default", do
      let native ← readLeanTerm interface signature {} "pack 0"
      unless native.getAppArgs[0]!.isConstOf ``Nat do throwError "native numeral fixture did not default to Nat"
      let goal := equation (.succ one) (Lean.mkConst ``Box) native native
      checkNativeJustification fuzzJobs "numeral-native" base (.term "Eq.refl (pack 0)") goal
        (refl (.succ one) (Lean.mkConst ``Box) native)
      typed ambient signature {} intWitness (equation (.succ one) (.sort one) (Lean.mkConst ``Int) (Lean.mkConst ``Int))
      expectRefusal do
        let _ ← checkProducedJustification {base with leaves := #[{path := #[1], term := intWitness}]} attacked truth),
    ("L1/polymorphic-instance", do
      let native ← readLeanTerm interface signature {} "chosenPair 0"
      unless (constants native).contains ``pickOne do throwError "native fixture did not choose pickOne"
      let type ← ArtaCore.infer ambient signature {} native
      let goal := equation one type native native
      checkNativeJustification fuzzJobs "polymorphic-instance-native" base (.term "Eq.refl (chosenPair 0)") goal
        (refl one type native)
      let tag := Lean.mkConst ``PhantomTag [.zero]
      let tagRefl := refl one (.sort .zero) tag
      let c := {base with leaves := #[{path := #[1], term := tagRefl}, {path := #[2], term := evidence}]}
      expectRefusal do
        let _ ← checkProducedJustification c (.app (.label ``checkPickTag)
          #[.term "chosenPair 0", .closer `evidence #[]]) truth),
    ("L1/earlier-reading-level-cannot-steer-later-instance", do
      let j := Justification.app (.label ``laterInstance)
        #[.term "fun _ => True.intro", .term "choosePick"]
      let frozen ← produceContext base (fun c => checkJustification c j truth)
      let native ← (checkJustification frozen j truth).run' {}
      unless (constants native.term).contains ``pickOne do
        throwError "later native instance fixture did not choose pickOne"
      let expected := mkAppN (Lean.mkConst ``laterInstance [one])
        #[.lam `x (Lean.mkConst ``PUnit [one]) evidence .default,
          mkApp (Lean.mkConst ``choosePick [one]) (Lean.mkConst ``pickOne)]
      checkNativeJustification fuzzJobs "later-instance-native" base j truth expected
      -- The head fixes the expected types. Only change the reading vectors.
      let wrong := {frozen with
        readingInstances := frozen.readingInstances.map fun record =>
          {record with levels := record.levels.map fun vector => vector.map fun _ => .zero}}
      expectRefusal do
        let _ ← (checkJustification wrong j truth).run' {}),
    ("L1/closer-C-smuggling", do
      let c := {base with interface := {interface with base := signature.erase ``secretLemma}, leaves := #[{path := #[1], term := markerWitness}]}
      expectRefusal do
        let _ ← checkProducedJustification c (.app (.label ``relay)
          #[.term "packMarker 0", .closer `evidence #[]]) marker),
    ("L1/closer-Gamma-smuggling", do
      let (ctx, localFact) ← addVariable {} `localFact marker
      let ctx := ctx.setBinderInfo localFact.fvarId! .instImplicit
      let witness := markerWitness.replace fun e => if e == secret then some localFact else none
      typed ambient signature ctx witness (← ArtaCore.infer ambient signature ctx witness)
      let c := {base with telescope := ctx, leaves := #[{path := #[1], term := abstractLocals ctx witness}]}
      expectRefusal do
        let _ ← checkProducedJustification c (.app (.label ``relay)
          #[.term "packMarker 0", .closer `evidence #[]]) marker),
    ("L1/unwritten-proof-implicit", do
      let c := {base with leaves := #[{path := #[1], term := truthRefl}]}
      expectRefusal (fragment := "unresolved written term") do
        let _ ← checkProducedJustification c (.app (.label ``takeProofBox)
          #[.term "packImplicitProof", .closer `evidence #[]]) truth),
    ("L1/written-data-hole", do
      let c := {base with leaves := #[{path := #[1], term := refl one nat zero}]}
      expectRefusal do
        let _ ← checkProducedJustification c (.app (.label ``takeDataBox)
          #[.term "packData (_ : Nat)", .closer `evidence #[]]) truth),
    ("L1/Cases-parameter", do
      let (ctx, _) ← addVariable {} `x (Lean.mkConst ``Int)
      expectRefusal do
        let _ ← checkProducedProof {base with telescope := ctx}
          (.cases #[`x] ``eliminateBox #["pack 0"] none
            #[(`one, #[`y], .show {} "True" (.term "True.intro"))]) truth),
    ("L2/dot-eliminator", do
      let (ctx, _) ← addVariable {} `n nat
      let i := {interface with eliminators := #[{name := ``Nat.rec, cases := #[], positions := #[]}]}
      expectRefusal (fragment := "eliminator") do
        let _ ← readLeanTerm i signature ctx "n.rec True.intro (fun _ _ => True.intro)" (some truth)),
    ("L2/projection-eliminator", do
      let i := {interface with eliminators := #[{name := ``Nat.rec, cases := #[], positions := #[]}]}
      expectRefusal (fragment := "eliminator") do
        let _ ← readLeanTerm i signature {} "(0 : Nat).rec True.intro (fun _ _ => True.intro)" (some truth)),
    ("L3/native-proof-placeholder", do
      checkNativeJustification fuzzJobs "native-proof-placeholder" base (.term "Eq.refl (_ : True)") truthEquation truthRefl),
    ("L3/native-dependent-proof-placeholder", do
      checkNativeJustification fuzzJobs "native-dependent-proof-placeholder" base
        (.term "proofLock _ (Eq.refl True.intro)") truth
        (mkApp2 (Lean.mkConst ``proofLock) evidence truthRefl)),
    ("L4/inherited-instance-under-binder", do
      let (ctx, _) ← diamondTelescope
      let c := {base with telescope := ctx}
      let source := "∀ (_ : Nat), diamondFormula box"
      let formula ← nativeTerm c source (some (.sort .zero))
      checkNativeArtifact fuzzJobs "inherited-instance-under-binder" c
        (.show {} source (.term "fun _ : Nat => True.intro")) formula (.lam `n nat evidence .default)),
    ("L4/inherited-instance-nonSort-implicit", do
      let (ctx, _) ← diamondTelescope
      let c := {base with telescope := ctx}
      let source := "familyFormula (fun _ => box)"
      let formula ← nativeTerm c source (some (.sort .zero))
      checkNativeArtifact fuzzJobs "inherited-instance-nonSort-implicit" c
        (.show {} source (.term "True.intro")) formula evidence),
    ("L4/explicit-implicit-dictionary-refused", do
      for source in #["forgedImplicit", "hiddenNatFormula (n := @dictionaryData (PhaseDictionary.mk 1))"] do
        expectRefusal (fragment := "instance argument differs from native instance resolution") do
          let _ ← readStated interface signature {} source (some (.sort .zero))),
    -- H6 reads at the expected type before any default runs, as Lean's
    -- `elabTermEnsuringType` does: Lean refuses `example : (0 : Nat) = 0 :=
    -- Eq.refl autoData` ("Type mismatch", `autoData ?m = autoData ?m` against
    -- `0 = 0`), so the reader refuses it too.
    ("L4/autoParam-data-direct", do
      let source := "Eq.refl autoData"
      let goal := equation one nat zero zero
      expectRefusal (fragment := "Type mismatch") do
        let _ ← checkJustification base (.term source) goal
        pure ()),
    ("L4/autoParam-data", do
      let source := "Eq.refl ((0).phaseAutoData)"
      let goal := equation one nat zero zero
      let native ← nativeTerm base source (some goal)
      checkNativeJustification fuzzJobs "autoParam-data" base (.term source) goal native),
    ("L4/autoParam-proof", do
      let (ctx, n) ← addVariable {} `n nat
      let notZero := mkApp (Lean.mkConst ``Not) (equation one nat n zero)
      let (ctx, h) ← addVariable ctx `h notZero
      let native := mkApp2 (Lean.mkConst ``autoProof) n h
      checkNativeJustification fuzzJobs "autoParam-proof" {base with telescope := ctx} (.term "autoProof n") notZero native),
    ("L4/shadowed-quotation", do
      let (ctx, p) ← addVariable {} `P (.sort .zero)
      let (ctx, q) ← addVariable ctx `Q (.sort .zero)
      let (ctx, h) ← addVariable ctx `h p
      checkNativeJustification fuzzJobs "shadowed-quotation" {base with telescope := ctx}
        (.term "fun h : Q => ‹P›") (.forallE `h q p .default) (.lam `h q h .default)),
    ("L4/shadowed-this", do
      let (ctx, p) ← addVariable {} `P (.sort .zero)
      let (ctx, q) ← addVariable ctx `Q (.sort .zero)
      let (ctx, h) ← addVariable ctx `h p
      checkNativeJustification fuzzJobs "shadowed-this" {base with telescope := ctx}
        (.term "fun h : Q => this") (.forallE `h q p .default) (.lam `h q h .default)),
    ("L4/ambient-overload", do
      let value := Lean.mkConst ``InScope.overloaded
      checkNativeJustification fuzzJobs "ambient-overload" base (.app (.label ``consumeNat) #[.term "overloaded"])
        truth (mkApp (Lean.mkConst ``consumeNat) value)),
    ("L4/ambient-overload-inside-application", do
      let value := Lean.mkConst ``InScope.overloaded
      let goal := equation one nat value value
      checkNativeJustification fuzzJobs "ambient-overload-inside-application" base
        (.term "Eq.refl overloaded") goal (refl one nat value)),
    ("L4/constructor-exposed-nonnormalized-level", do
      let level := Level.max one .zero
      let goal := Lean.mkConst ``ExposedConstructor
      let native := mkApp2 (Lean.mkConst ``Nonempty.intro [level]) nat zero
      typed ambient signature {} native goal
      let c := {base with constantInstances := #[{path := #[], name := ``Nonempty.intro, levels := [level]}]}
      let tuple := Justification.tuple #[.supplied zero]
      let checked ← checkJustification c tuple goal
      unless sameTerm checked.term native do throwError "constructor changed the exposed level"
      checkNativeJustification fuzzJobs "constructor-exposed-nonnormalized-level" base tuple goal native
      expectRefusal (fragment := "universe instance") do
        let canonical := {c with constantInstances := #[{path := #[], name := ``Nonempty.intro, levels := [one]}]}
        let _ ← (checkJustification canonical tuple goal).run' {})]
  let mut controls := controls
  let natCases := {interface with eliminators := #[{name := ``Nat.rec, cases := #[(`zero, 0), (`succ, 2)], positions := #[0, 1, 2, 3], hasMajor := false}]}
  let natProof := Proof.cases #[`n] ``Nat.rec #[] none
    #[(`zero, #[], .show {} "True" (.term "True.intro")),
      (`succ, #[`k, `ih], .show {} "True" (.term "True.intro"))]
  controls := controls.push ("L4/Cases-target-domain", do
    let (ctx, n) ← addVariable {} `n (Lean.mkConst ``NatAlias)
    let motive := Expr.lam `n nat truth .default
    let step := Expr.lam `k nat (.lam `ih (mkApp motive (.bvar 0)) evidence .default) .default
    let native := mkAppN (Lean.mkConst ``Nat.rec [.zero]) #[motive, evidence, step, n]
    checkNativeArtifact fuzzJobs "Cases-target-domain" {base with interface := natCases, telescope := ctx} natProof truth native)
  controls := controls.push ("L4/Cases-dependent-binder-info", do
    let (ctx, n) ← addVariable {} `n nat
    let (ctx, h) ← addVariable ctx `h (equation one nat n n)
    let ctx := ctx.setBinderInfo h.fvarId! .instImplicit
    let motive := Expr.lam `n nat
      (.forallE `h (equation one nat (.bvar 0) (.bvar 0)) truth .instImplicit) .default
    let start := Expr.lam `h (equation one nat zero zero) evidence .instImplicit
    let successor := mkApp (Lean.mkConst ``Nat.succ) (.bvar 1)
    let step := Expr.lam `k nat (.lam `ih (mkApp motive (.bvar 0))
      (.lam `h (equation one nat successor successor) evidence .instImplicit) .default) .default
    let native := mkAppN (Lean.mkConst ``Nat.rec [.zero]) #[motive, start, step, n, h]
    checkNativeArtifact fuzzJobs "Cases-dependent-binder-info" {base with interface := natCases, telescope := ctx} natProof truth native)
  -- Each named surface callback is checked with a semantically equal but
  -- syntactically noncanonical universe record after a canonical control passes.
  let noncanonical := fun c (name : Name) => {c with constantInstances := c.constantInstances.map fun record =>
    if record.name == name then {record with levels := record.levels.map fun u => .max u .zero} else record}
  let (bridgeCtx, _) ← (addVariable {} `h truth).run' {}
  let bridgeBase := {base with telescope := bridgeCtx}
  let existsGoal := mkApp2 (Lean.mkConst ``Exists [one]) nat (.lam `n nat truth .default)
  let bridge := Justification.bridge (.exists zero (.fact (.label `h) #[]))
  controls := controls.push ("L2/Bridge-Exists.intro", do
    let h := (bridgeCtx.findFromUserName? `h).get!.toExpr
    let native := mkAppN (Lean.mkConst ``Exists.intro [one])
      #[nat, .lam `n nat truth .default, zero, h]
    checkNativeJustification fuzzJobs "Bridge-Exists.intro" bridgeBase bridge existsGoal native
    let canonical ← produceContext bridgeBase (fun c => checkJustification c bridge existsGoal)
    let _ ← (checkJustification canonical bridge existsGoal).run' {}
    expectRefusal (fragment := "universe instance") do
      let _ ← (checkJustification (noncanonical canonical ``Exists.intro) bridge existsGoal).run' {})
  for (name, links) in #[( ``Eq, #["Nat.zero = Nat.zero", "= Nat.zero"]),
      (``LE.le, #["Nat.zero ≤ Nat.zero", "≤ Nat.zero"]),
      (``LT.lt, #["Nat.zero < Nat.zero", "< Nat.zero"])] do
    controls := controls.push (s!"L2/chain-{name}", do
      let formula ← nativeTerm base links[0]! (some (.sort .zero))
      let (ctx, h) ← addVariable {} `chainFact formula
      checkNativeArtifact fuzzJobs s!"chain-{name}" {base with telescope := ctx}
        (.show {} (.chainFormula links) (.term "chainFact")) formula h
      let read := fun c => do
        c.beginJudgment truth
        c.readWritten (.chainFormula links) (some (.sort .zero))
      let canonical ← produceContext base read
      let _ ← (read canonical).run' {}
      expectRefusal (fragment := "universe instance") do
        let _ ← (read (noncanonical canonical name)).run' {})
  let eqZero := equation one nat zero zero
  let (operationCtx, _) ← (addVariable {} `h eqZero).run' {}
  let operationBase := {base with telescope := operationCtx}
  let operation := Justification.operation "fun n : Nat => n"
  controls := controls.push ("L2/operation-congrArg", do
    let native ← nativeTerm operationBase "congrArg (fun n : Nat => n) h" (some eqZero)
    checkNativeJustification fuzzJobs "operation-congrArg" operationBase operation eqZero native
    let canonical ← produceContext operationBase (fun c => checkJustification c operation eqZero)
    let _ ← (checkJustification canonical operation eqZero).run' {}
    expectRefusal (fragment := "universe instance") do
      let _ ← (checkJustification (noncanonical canonical ``congrArg) operation eqZero).run' {})
  let ((contradictionCtx, _, _), _) ← (do
    let (ctx, p) ← addVariable {} `positive truth
    let (ctx, n) ← addVariable ctx `negative (mkApp (Lean.mkConst ``Not) truth)
    pure (ctx, p, n) : CheckM (Telescope × Expr × Expr)).run {}
  let contradictionBase := {base with telescope := contradictionCtx}
  let contradiction := Justification.contradiction (.label `positive) true #[] #[]
  controls := controls.push ("L2/contradiction-absurd", do
    let native ← nativeTerm contradictionBase "absurd positive negative" (some truth)
    checkNativeJustification fuzzJobs "contradiction-absurd" contradictionBase contradiction truth native
    let canonical ← produceContext contradictionBase (fun c => checkJustification c contradiction truth)
    let _ ← (checkJustification canonical contradiction truth).run' {}
    expectRefusal (fragment := "universe instance") do
      let _ ← (checkJustification (noncanonical canonical ``absurd) contradiction truth).run' {})
  let mut failures : Nat := 0
  for (label, action) in controls do
    let saved ← Term.saveState
    let failure ← try let _ ← withCurrHeartbeats (action.run {}); pure none
      catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match failure with
    | none => logInfo m!"PHASE_PASSED/{label}"
    | some message =>
      failures := failures + 1
      logError m!"PHASE_FAILED/{label}: {message}"
  if failures > 0 then throwError "{failures}/{controls.size} phase separation controls failed"
  logInfo m!"PHASE_CONTROLS_PASSED: {controls.size}"
  logInfo m!"PHASE_FUZZ_JOBS: {(← fuzzJobs.get).size}"
  -- Keep fuzzing after all native controls, so its independent mutant budgets
  -- cannot consume a later control's unchanged heartbeat allowance.
  for job in (← fuzzJobs.get) do
    withCurrHeartbeats <| fuzzRecords job.label job.context job.proof job.goal
      job.acceptedType job.acceptedValue

#phase_separation_controls
end ArtaCore.PhaseSeparationTests
