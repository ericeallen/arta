import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.CompletenessTests
open Lean Meta Elab Term Command

def Ignore.{u} : Prop := let _carrier := PUnit.{u}; True
theorem polyOrder.{u} (_f : PUnit.{u} → True) (_x : PUnit.{u}) (_h : True) : True := True.intro
theorem ignoreOrder.{u} (_h : Ignore.{u}) (_x : PUnit.{u}) : True := True.intro
theorem maxOrder.{u,v} (_X : Type (max u v)) (_A : Type u) (_B : Type v) : True := True.intro
theorem goalOrder.{u} (_f : PUnit.{u} → True) : Nonempty PUnit.{u} := ⟨PUnit.unit⟩
theorem emptyLen.{u} (h : False) : (@List.nil PUnit.{u+1}).length = 0 := False.elim h
/-- Imported declarations may retain parameters absent from their type/value.
Install kernel-checked declarations directly: Lean's declaration elaborator
otherwise removes or refuses these legal phantom universe parameters. -/
elab "#phantom_fixtures" : command => do
  liftCoreM <| addDecl (.thmDecl {
    name := `ArtaCore.CompletenessTests.phantom, levelParams := [`u],
    type := .forallE `h (Lean.mkConst ``False) (Lean.mkConst ``True) .default,
    value := .lam `h (Lean.mkConst ``False) (Lean.mkConst ``True.intro) .default })
  liftCoreM <| addDecl (.thmDecl {
    name := `ArtaCore.CompletenessTests.phantomElim, levelParams := [`u],
    type := .forallE `C (.sort .zero) (.forallE `h (.bvar 0) (.bvar 1) .default) .default,
    value := .lam `C (.sort .zero) (.lam `h (.bvar 0) (.bvar 0) .default) .default })

#phantom_fixtures

elab "#completeness_universe_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := ([``True, ``False, ``Nat, ``PUnit, ``Nonempty, ``polyOrder, ``ignoreOrder,
    ``maxOrder, ``goalOrder, ``emptyLen, ``phantom, ``phantomElim] : List Name).foldl (·.insert ·) {}
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := (rootRawKinds.insert `«term_=_»), closers := #[{name := `evidence, theory := #[]}] }
  let (telescope, hFalse) ← (addVariable {} `hFalse (Lean.mkConst ``False)).run' {}
  let context : Context := { interface, signature, telescope, leaves := #[] }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let zero := Lean.mkConst ``Nat.zero
  let eqZero := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) (Lean.mkConst ``Nat) zero zero
  let one := Level.succ .zero
  let two := Level.succ one
  let function := fun level => Expr.lam `x (Lean.mkConst ``PUnit [level]) evidence .default
  let instances : Array (String × Expr × Expr) := #[
    ("polyOrder", mkAppN (Lean.mkConst ``polyOrder [one])
      #[function one, Lean.mkConst ``PUnit.unit [one], evidence], truth),
    ("Ignore", mkApp2 (Lean.mkConst ``ignoreOrder [one]) evidence (Lean.mkConst ``PUnit.unit [one]), truth),
    ("Type max", mkAppN (Lean.mkConst ``maxOrder [one, .zero])
      #[.sort one, .sort one, Lean.mkConst ``Nat], truth),
    ("goal", mkApp (Lean.mkConst ``goalOrder [two]) (function two),
      mkApp (Lean.mkConst ``Nonempty [two]) (Lean.mkConst ``PUnit [two])),
    ("emptyLen", mkApp (Lean.mkConst ``emptyLen [.zero]) hFalse, eqZero),
    ("phantom", mkApp (Lean.mkConst ``phantom [.zero]) hFalse, truth),
    ("Cases", mkApp2 (Lean.mkConst ``phantomElim [.zero]) truth evidence, truth)]
  for (name, term, goal) in instances do
    let _ ← (typed ambient signature telescope term goal).run {}
    logInfo m!"fixed instance kernel accepted: {name}"
  let controls : Array (String × CheckM Unit) := #[
    ("polyOrder later argument", do
      let c := {context with
        leaves := #[{path := #[2], term := Lean.mkConst ``True.intro}],
        constantInstances := #[{path := #[], name := ``polyOrder, levels := [one]}]}
      let _ ← checkProducedJustification c (.app (.label ``polyOrder)
        #[.term "(fun _ => True.intro)", .term "PUnit.unit", .closer `evidence #[]]) (Lean.mkConst ``True)),
    ("R1 Ignore closer before later argument", do
      let c := {context with
        leaves := #[{path := #[0], term := Lean.mkConst ``True.intro}],
        constantInstances := #[{path := #[], name := ``ignoreOrder, levels := [one]}]}
      let _ ← checkProducedJustification c (.app (.label ``ignoreOrder)
        #[.closer `evidence #[], .term "PUnit.unit"]) (Lean.mkConst ``True)),
    ("max universe later arguments", do
      let c := {context with
        constantInstances := #[{path := #[], name := ``maxOrder, levels := [one, .zero]}]}
      let _ ← checkProducedJustification c (.app (.label ``maxOrder)
        #[.term "Type 0", .term "Type 0", .term "Nat"]) (Lean.mkConst ``True)),
    ("universe fixed by goal", do
      let two := Level.succ (.succ .zero)
      let goal := mkApp (Lean.mkConst ``Nonempty [two]) (Lean.mkConst ``PUnit [two])
      let c := {context with
        constantInstances := #[{path := #[], name := ``goalOrder, levels := [two]}]}
      let _ ← checkProducedJustification c (.app (.label ``goalOrder)
        #[.term "(fun _ => True.intro)"]) goal),
    ("emptyLen reduced conclusion", do
      let c := {context with
        leaves := #[{path := #[0], term := .bvar 0}],
        constantInstances := #[{path := #[], name := ``emptyLen, levels := [.zero]}]}
      let goal ← context.readLeanTerm "Nat.zero = Nat.zero"
      let _ ← checkProducedJustification c (.app (.label ``emptyLen) #[.closer `evidence #["hFalse"]]) goal),
    ("phantom unconstrained universe", do
      let c := {context with
        leaves := #[{path := #[0], term := .bvar 0}],
        constantInstances := #[{path := #[], name := ``phantom, levels := [.zero]}]}
      let _ ← checkProducedJustification c (.app (.label ``phantom) #[.closer `evidence #["hFalse"]]) (Lean.mkConst ``True)),
    ("R1 J-Term phantom", do
      let witness := mkApp (Lean.mkConst ``phantom [.zero]) hFalse
      let _ ← checkProducedJustification context (.supplied witness) (Lean.mkConst ``True)),
    ("closer witness phantom universe", do
      let witness := mkApp (Lean.mkConst ``phantom [.zero]) (.bvar 0)
      let c := {context with
        leaves := #[{path := #[], term := witness}]}
      let _ ← checkProducedJustification c (.closer `evidence #["hFalse"]) (Lean.mkConst ``True)),
    ("R1 Cases phantom eliminator", do
      let c := {context with
        constantInstances := #[{path := #[], name := ``phantomElim, levels := [.zero]}],
        interface := {interface with eliminators := #[{
        name := ``phantomElim, cases := #[(`one, 0)], hasMajor := false, positions := #[0, 1]}]}}
      let _ ← checkProducedControlProof c (.cases #[] ``phantomElim #[] none
        #[(`one, #[], .show {} "True" (.term "True.intro"))]) (Lean.mkConst ``True))]
  let mut failed := false
  for (name, action) in controls do
    let saved ← Term.saveState
    let outcome ← try
      let _ ← action.run {}
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match outcome with
    | none => logInfo m!"{name}: passed"
    | some message =>
      failed := true
      logError m!"{name}: {message}"
  if failed then throwError "universe completeness controls failed"

#completeness_universe_controls
end ArtaCore.CompletenessTests
