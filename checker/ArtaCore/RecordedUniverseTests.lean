import ArtaCore.ControlFuzzer

/-! Universe records are untrusted, fully fixed inputs to the independent checker.
These controls include valid instances whose discovery formerly failed, and malformed
records that must never be repaired by inference. -/
set_option autoImplicit false
set_option pp.universes true
namespace ArtaCore.RecordedUniverseTests
open Lean Meta Elab Term Command

theorem branchElim.{u} (C : Prop) (minor : ∀ _ : PUnit.{u}, C) : C :=
  minor PUnit.unit

set_option linter.checkUnivs false in
theorem twoImax.{u,m,n,v} (_X : Sort (imax (max m u) v))
    (_Y : Sort (imax (max n u) v)) (_M : Sort m) (_N : Sort n)
    (_V : Sort v) (_h : True) : True := True.intro

class RecordedMarker (A : Type) : Prop where valid : True
instance instRecordedMarkerNat : RecordedMarker Nat := ⟨True.intro⟩
theorem alternateMarker : RecordedMarker Nat := instRecordedMarkerNat
theorem usesMarker {A : Type} (_x : A) [RecordedMarker A] : True := True.intro

theorem useCarrier.{u} (A : Sort u) (_x : A) : True := True.intro

theorem usePUnit.{u} (_x : PUnit.{u}) : True := True.intro

private def expectRefusal (label expected : String) (action : CheckM Unit) : TermElabM Unit := do
  let saved ← Term.saveState
  let refusal ← try
    let _ ← action.run {}
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  match refusal with
  | none => throwError "{label}: malformed universe record was accepted"
  | some actual =>
    unless actual == expected do throwError "{label}: expected `{expected}`, got `{actual}`"
    logInfo m!"RECORDED_UNIVERSE_REFUSED/{label}: {actual}"

elab "#recorded_universe_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← match closure ambient {``branchElim, ``twoImax, ``usePUnit, ``useCarrier,
      ``True, ``False, ``False.elim, ``Eq, ``Eq.refl, ``Rule.note, ``Nat, ``Nat.zero,
      ``usesMarker, ``alternateMarker, ``instRecordedMarkerNat, ``OfNat.ofNat, ``instOfNatNat} with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_»,
    eliminators := #[{name := ``branchElim, cases := #[(`one, 1)], hasMajor := false, positions := #[0, 1]}] }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let base : Context := {interface, signature, telescope := {}, leaves := #[]}
  -- N4's archived counterexample: at level zero the branch binder is a fact,
  -- so the unmodified author text's `this` must resolve to that binder.
  let zeroDomain := Lean.mkConst ``PUnit [.zero]
  let zeroBody := mkApp (.lam `ignored zeroDomain evidence .default) (.bvar 0)
  let zeroMinor := Expr.lam `x zeroDomain zeroBody .default
  let zeroFixed := mkApp2 (Lean.mkConst ``branchElim [.zero]) truth zeroMinor
  let _ ← (typed ambient signature {} zeroFixed truth).run {}
  let zeroProof : Proof := .cases #[] ``branchElim #[] none #[
    (`one, #[`x], .show {} "True" (.term "(fun _ : PUnit.{0} => True.intro) this"))]
  let zeroContext := {base with constantInstances := #[{path := #[], name := ``branchElim, levels := [.zero]}]}
  let zeroChecked ← (checkProducedControlProof zeroContext zeroProof truth).run' {}
  unless sameTerm zeroChecked.term zeroFixed do throwError "N4 level-zero reconstruction differs from its kernel witness"
  logInfo "RECORDED_UNIVERSE_ACCEPTED/N4-level-zero-this"
  let two := Level.succ (.succ .zero)
  let domain := Lean.mkConst ``PUnit [two]
  let (withFalse, hFalse) ← (addVariable {} `hFalse (Lean.mkConst ``False)).run' {}
  let (telescope, aa) ← (addVariable withFalse `a domain).run' {}
  let fixedMinor ← withLCtx telescope #[] <| withLocalDeclD `x domain fun x => do
    let equation ← mkEq x aa
    let impossible := mkApp2 (Lean.mkConst ``False.elim [.zero]) equation hFalse
    let continuation := Expr.lam `h equation evidence .default
    let body := mkApp4 (Lean.mkConst ``Rule.note) equation truth impossible continuation
    mkLambdaFVars #[x] body
  let fixed := mkApp2 (Lean.mkConst ``branchElim [two]) truth fixedMinor
  let _ ← (typed ambient signature telescope fixed truth).run {}
  let branchProof : Proof := .cases #[] ``branchElim #[] none #[
    (`one, #[`x], .have true {} `h "x = a" (.term "False.elim hFalse")
      (.show {} "True" (.term "True.intro")))]
  let branchContext := {base with
    telescope := telescope
    constantInstances := #[{path := #[], name := ``branchElim, levels := [two]}]}
  let branchChecked ← (checkProducedControlProof branchContext branchProof truth).run' {}
  unless sameTerm branchChecked.term fixed do throwError "N4 branch-only reconstruction differs from its kernel witness"
  logInfo "RECORDED_UNIVERSE_ACCEPTED/N4-branch-only-level-two"
  -- The shared max a z is no syntactic subterm of either normalized bound.
  -- Old finite max/succ completion rejects these residual imax constraints.
  let a := Level.param `a
  let m := Level.param `m
  let n := Level.param `n
  let v := Level.param `v
  let z := Level.param `z
  let common := mkLevelMax a z
  let ((imaxContext, arguments), _) ← (do
    let (telescope, x) ← addVariable {} `X (.sort (mkLevelIMax (mkLevelMax (mkLevelMax a m) z) v))
    let (telescope, y) ← addVariable telescope `Y (.sort (mkLevelIMax (mkLevelMax (mkLevelMax a n) z) v))
    let (telescope, mm) ← addVariable telescope `M (.sort m)
    let (telescope, nn) ← addVariable telescope `N (.sort n)
    let (telescope, vv) ← addVariable telescope `V (.sort v)
    let context := {base with
      telescope := telescope
      universeParams := [`a, `m, `n, `v, `z]
      constantInstances := #[{path := #[], name := ``twoImax, levels := [common, m, n, v]}]}
    pure (context, #[x, y, mm, nn, vv, evidence])
    : CheckM (Context × Array Expr)).run {}
  let fixedImax := mkAppN (Lean.mkConst ``twoImax [common, m, n, v]) arguments
  let _ ← (typed ambient signature imaxContext.telescope fixedImax truth).run {}
  let locals := imaxContext.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
  let argumentRecords := arguments.map fun arg => Argument.supplied (arg.abstract locals)
  let checked ← (checkJustification imaxContext (.app (.label ``twoImax) argumentRecords) truth).run' {}
  let _ ← (typed ambient signature imaxContext.telescope checked.term truth).run {}
  unless sameTerm checked.term fixedImax do throwError "residual-imax reconstruction differs from its kernel witness"
  let textualImax := Justification.app (.label ``twoImax)
    #[.term "X", .term "Y", .term "M", .term "N", .term "V", .term "True.intro"]
  let textualChecked ← (checkProducedJustification imaxContext textualImax truth).run' {}
  unless sameTerm textualChecked.term fixedImax do
    throwError "textual residual-imax reconstruction differs from its kernel witness"
  logInfo "RECORDED_UNIVERSE_ACCEPTED/residual-imax-supplied-and-written"
  let imaxSource := "twoImax X Y M N V True.intro"
  let imaxReading := {imaxContext with
    constantInstances := #[]
    readingInstances := #[{source := imaxSource, levels := constantUniverseVectors fixedImax}]}
  let imaxProof := Proof.show {} (.supplied truth) (.term imaxSource)
  let _ ← (checkControlArtifact imaxReading imaxProof truth
    (imaxContext.telescope.mkForall locals truth false)
    (imaxContext.telescope.mkLambda locals fixedImax false)).run {}
  logInfo "RECORDED_UNIVERSE_ACCEPTED/residual-imax-J-Term"
  expectRefusal "missing"
    s!"missing constant universe instance for {``usePUnit} at []" do
      let _ ← base.constant ``usePUnit
  expectRefusal "mis-sized"
    s!"wrong number of recorded universe levels for {``usePUnit}: expected 1, got 0" do
      let context := {base with constantInstances := #[{path := #[], name := ``usePUnit, levels := []}]}
      let _ ← context.constant ``usePUnit
  expectRefusal "too-many-levels"
    s!"wrong number of recorded universe levels for {``usePUnit}: expected 1, got 2" do
      let context := {base with constantInstances := #[{path := #[], name := ``usePUnit, levels := [.zero, .zero]}]}
      let _ ← context.constant ``usePUnit
  expectRefusal "unresolved" "unresolved recorded universe instance" do
    let unresolved ← mkFreshLevelMVar
    let context := {base with constantInstances := #[{path := #[], name := ``usePUnit, levels := [unresolved]}]}
    let _ ← context.constant ``usePUnit
  expectRefusal "out-of-context"
    "recorded universe parameter outside item context: rogue" do
      let context := {base with constantInstances := #[{path := #[], name := ``usePUnit, levels := [.param `rogue]}]}
      let _ ← context.constant ``usePUnit
  expectRefusal "normalization-cannot-hide-out-of-context"
    "recorded universe parameter outside item context: rogue" do
      let context := {base with
        constantInstances := #[{path := #[], name := ``usePUnit, levels := [.imax (.param `rogue) .zero]}]}
      let _ ← context.constant ``usePUnit
  expectRefusal "normalization-cannot-hide-unresolved" "unresolved recorded universe instance" do
    let unresolved ← mkFreshLevelMVar
    let context := {base with
      constantInstances := #[{path := #[], name := ``usePUnit, levels := [.imax unresolved .zero]}]}
    let _ ← context.constant ``usePUnit
  withLevelNames [`rogue] <| expectRefusal "ambient-parameter-is-not-item-context"
    "recorded universe parameter outside item context: rogue" do
      let context := {base with constantInstances := #[{path := #[], name := ``usePUnit, levels := [.param `rogue]}]}
      let _ ← context.constant ``usePUnit
  expectRefusal "extra-unused" "unused constant universe instance records" do
    let context := {base with constantInstances := #[{path := #[99], name := ``usePUnit, levels := [.zero]}]}
    let proof := Proof.show {} (.supplied truth) (.supplied evidence)
    let _ ← checkControlArtifact context proof truth truth evidence
  expectRefusal "missing-LetDef-primitive" "missing constant universe instance for Eq at []" do
    let proof := Proof.letDef `n (.supplied (Lean.mkConst ``Nat.zero))
      (.show {} (.supplied truth) (.supplied evidence))
    let _ ← checkProof base proof truth
  expectRefusal "missing-direct-justification-reading"
    "read at [], `True.intro`: missing recorded reading at 0: True.intro" do
      let _ ← checkJustification base (.term "True.intro") truth
  expectRefusal "missing-reading"
    "stated read `True` failed: missing recorded reading at 0: True" do
      let proof := Proof.show {} "True" (.supplied evidence)
      let _ ← checkControlArtifact base proof truth truth evidence
  expectRefusal "extra-unused-reading" "unused recorded readings" do
    let context := {base with readingInstances := #[{source := "True", levels := constantUniverseVectors truth}]}
    let proof := Proof.show {} (.supplied truth) (.supplied evidence)
    let _ ← checkControlArtifact context proof truth truth evidence
  expectRefusal "wrong-reading"
    "stated read `True` failed: wrong number of recorded universe levels for True: expected 0, got 1" do
      let context := {base with readingInstances := #[{source := "True", levels := #[[.zero]]}]}
      let proof := Proof.show {} "True" (.supplied evidence)
      let _ ← checkControlArtifact context proof truth truth evidence
  expectRefusal "missing-constant-occurrence"
    "stated read `True` failed: missing recorded constant occurrence at 0:0: True" do
      let c := {base with readingInstances := #[{source := "True", levels := #[]}]}
      let _ ← checkProof c (.show {} "True" (.supplied evidence)) truth
  expectRefusal "unused-constant-occurrence"
    "stated read `True` failed: unused recorded constant occurrences at 0: True" do
      let c := {base with readingInstances := #[{source := "True", levels := #[[], []]}]}
      let _ ← checkProof c (.show {} "True" (.supplied evidence)) truth
  expectRefusal "reading-source-mismatch"
    "stated read `True` failed: recorded reading source differs at 0: True" do
      let c := {base with readingInstances := #[{source := "False", levels := #[[]]}]}
      let _ ← checkProof c (.show {} "True" (.supplied evidence)) truth
  expectRefusal "native-fixed-level-mismatch"
    "read at [], `PUnit.{1}`: wrong recorded reading at 0: PUnit.{1}" do
      let c := {base with readingInstances := #[{source := "PUnit.{1}", levels := #[[.zero]]}]}
      c.beginJudgment truth
      let _ ← c.readLeanTerm "PUnit.{1}"
  let repeatedSource := "Nat → Nat"
  let repeatedContext := {base with readingInstances := #[{source := repeatedSource, levels := #[[], []]}]}
  let ((repeated, consumed), _) ← (do
    repeatedContext.beginJudgment truth
    let term ← repeatedContext.readLeanTerm repeatedSource
    pure (term, (← get).readingCursor) : CheckM (Expr × Nat)).run {}
  unless repeated.isForall && consumed == 1 do throwError "repeated constant occurrences were lost"
  logInfo "RECORDED_UNIVERSE_ACCEPTED/repeated-constant-occurrences"
  expectRefusal "mis-sized-supplied"
    s!"wrong number of recorded universe levels for {``PUnit}: expected 1, got 0" do
      let _ ← base.supplied (Lean.mkConst ``PUnit)
  let nat := Lean.mkConst ``Nat
  let identityType := Expr.forallE `x nat nat .default
  let identitySource := "fun x : Nat => _"
  expectRefusal "record-cannot-fill-lambda-hole"
    "read at [], `fun x : Nat => _`: unresolved written term" do
      let context := {base with readingInstances := #[{source := identitySource, levels := #[[]]}]}
      let _ ← checkJustification context (.term identitySource) identityType
  let recordArgument := Lean.mkConst ``PUnit.unit [two]
  let correct := {base with constantInstances := #[{path := #[], name := ``usePUnit, levels := [two]}]}
  let application := Justification.app (.label ``usePUnit) #[.supplied recordArgument]
  let _ ← (checkJustification correct application truth).run {}
  let fixedUse := mkApp (Lean.mkConst ``usePUnit [two]) recordArgument
  let _ ← (typed ambient signature {} fixedUse truth).run {}
  expectRefusal "unresolved-supplied-before-unification" "unresolved recorded universe instance" do
    let unresolved ← mkFreshLevelMVar
    let unfixedArgument := Lean.mkConst ``PUnit.unit [unresolved]
    let _ ← checkJustification correct (.app (.label ``usePUnit) #[.supplied unfixedArgument]) truth
  expectRefusal "unresolved-supplied-term-before-unification" "unresolved recorded term" do
    let unknownCarrier ← mkFreshExprMVar (some (.sort two))
    let context := {base with constantInstances := #[{path := #[], name := ``useCarrier, levels := [two]}]}
    let application := Justification.app (.label ``useCarrier)
      #[.supplied unknownCarrier, .supplied recordArgument]
    let _ ← checkJustification context application truth
  expectRefusal "wrong-instance"
    "kernel type mismatch: PUnit.unit.{2} has PUnit.{2}, expected PUnit.{0}" do
      let wrong := {correct with constantInstances := #[{path := #[], name := ``usePUnit, levels := [.zero]}]}
      let _ ← checkJustification wrong application truth
  let instanceSource := "usesMarker 0"
  let native ← (readLeanTerm interface signature {} instanceSource (some truth)).run' {}
  let forged := native.replace fun node =>
    if node.isConstOf ``instRecordedMarkerNat then some (Lean.mkConst ``alternateMarker) else none
  unless !sameTerm native forged do throwError "instance control did not change its witness"
  let _ ← (typed ambient signature {} forged truth).run {}
  -- A level-only record cannot encode alternateMarker. Native synthesis
  -- retains instRecordedMarkerNat and structural artifact comparison refuses it.
  expectRefusal "record-does-not-replace-instance-resolution"
    "artifact value differs structurally" do
      let context := {base with readingInstances := #[{source := instanceSource, levels := constantUniverseVectors forged}]}
      let proof := Proof.show {} (.supplied truth) (.term instanceSource)
      let _ ← checkControlArtifact context proof truth truth forged
  logInfo "RECORDED_UNIVERSE_CONTROLS_PASSED"

#recorded_universe_controls
end ArtaCore.RecordedUniverseTests

namespace ArtaCore
open Lean in
example : let u := Level.param `u
          let v := Level.param `v
          let l := Level.succ (.max u v)
          let k := Level.max (.succ u) (.succ v)
          sameTerm (.sort l) (.sort k) && sameQuotedFormula (.const `T [k]) (.const `T [l]) &&
            !sameTerm (.sort l) (.sort (.succ k)) := by native_decide
end ArtaCore
