import ArtaCore.Checker
import ArtaCore.Input.Texts
import ArtaCore.Input.Bessel
import ArtaCore.Input.Grammar
import ArtaCore.Input.Interfaces
import ArtaCore.Input.Closers
import ArtaCore.Input.Frozen
import ArtaCore.Input.Locations
import ArtaCore.Input.Export

/-! Direct-AST pilot driver. The first pass produces an untrusted artifact and
leaf records. A separate pass must check the same AST against a frozen interface
and frozen theories. Production is never an acceptance verdict. -/
open Lean Meta Elab Term Command ArtaCore
open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets
open Arta.Almanac.Sets
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions
open scoped Arta.Almanac.Degrees
open Corpus.Axler

namespace ArtaCore.Input

/-- Explicit reader setup at the driver call site; `open` is not exported by imports. -/
elab "#core_pilot_context" : command => do
  elabCommand (← `(command| open Corpus.Axler))
  let hidden := mkIdent `RCLike
  elabCommand (← `(command| open Arta.Almanac.RealOrComplex hiding $hidden:ident))
  elabCommand (← `(command| open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets Arta.Almanac.Sets))
  elabCommand (← `(command| open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions Arta.Almanac.Degrees))

private def progress (message : String) : TermElabM Unit := do
  let stream ← IO.getStderr
  stream.putStrLn message
  stream.flush

private def allNames (env : Environment) : Signature :=
  env.constants.fold (init := {}) fun names name _ => names.insert name

private def productionInterface (env : Environment) : Interface := Id.run do
  let names := allNames env
  return {
    ambient := env
    signature := names
    base := names
    results := names
    rawKinds := pilotRawKinds
    closers := generalClosers
    eliminators := #[
      { name := ``Arta.Rule.cases, cases := #[( `positive, 1), (`negative, 1)],
        positions := #[0, 1, 3, 2], hasMajor := false },
      { name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)],
        positions := #[0, 1, 2, 5, 3, 4] }]
  }

/-- Build the declared interface before inspecting any generated leaf. -/
def interfaceFromRoots (ambient : Environment) (roots : Signature)
    (closers : Array Closer) (eliminators : Array Eliminator) : TermElabM Interface := do
  let core := coreResults.foldl (·.insert ·) ({} : Signature)
  let theoryNames := closers.foldl (fun ns closer => closer.theory.foldl (·.insert ·) ns) core
  let sig ← match closure ambient (roots ++ theoryNames) with
    | .ok s => pure s
    | .error e => throwError "{e}"
  let mut results : Signature := {}
  let mut data := core
  for n in sig do
    let some ci := ambient.toKernelEnv.find? n | throwError "unknown interface constant"
    if ← isProp ci.type then results := results.insert n else data := data.insert n
  let base ← match closure ambient data with
    | .ok s => pure s
    | .error e => throwError "{e}"
  for closer in closers do
    for n in closer.theory do
      unless results.contains n do throwError "closer theory names data instead of a result: {n}"
  return {
    ambient := ambient
    signature := sig
    base := base
    results := results
    closers := closers
    eliminators := eliminators
    rawKinds := pilotRawKinds }

/-- Record the elaborated prefix of an intentionally changed source. A bad
candidate may stop production at its semantic error; independent checking must
still reproduce the expected refusal. This supplies records, never a verdict. -/
def recordCandidateUniverses (context : Context) (proof : ProofInput) (goal : Expr) : CheckM Context :=
  produceContext context fun candidate => do
    try
      let _ ← checkProof candidate proof goal
      pure ()
    catch _ => pure ()

private def pilot (name : String) : Option (Name × Proof × Nat × Array Name) :=
  match name with
  | "bessel_6_26" => some (``Corpus.Axler.bessel, bessel, 0, #[`hOrthonormal])
  | "zero_smul" => some (``Corpus.Axler.zero_smul, zeroSmul, 1, #[])
  | "scalar_neg_smul" => some (``Corpus.Axler.scalar_neg_smul, scalarNegSmul, 0, #[])
  | "linear_map_zero" => some (``Corpus.Axler.linear_map_zero, linearMapZero, 0, #[])
  | "ordered_degrees_independent" => some (``Corpus.Axler.ordered_degrees_independent,
      orderedDegreesIndependent, 0, #[`hDegree])
  | "pythagoras" => some (``Corpus.Axler.pythagoras, pythagoras, 0, #[`hOrth])
  | _ => none

elab "#core_produce " name:str : command => liftTermElabM <| withTheReader Core.Context (fun ctx => { ctx with currNamespace := `Corpus.Axler }) do
  let name := name.getString
  let some (target, proof, keep, labels) := pilot name | throwError "unknown pilot"
  let info ← getConstInfo target
  let headingCount ← forallTelescope info.type fun xs _ => pure (xs.size - keep)
  forallBoundedTelescope info.type (some headingCount) fun _ goal => do
    let mut ctx ← getLCtx
    let facts ← ctx.foldlM (init := #[]) fun fs d => do
      if ← isProp d.type then pure (fs.push d.fvarId) else pure fs
    if labels.size > facts.size then throwError "not enough heading facts"
    for idx in [:labels.size] do
      ctx := ctx.setUserName facts[facts.size - labels.size + idx]! labels[idx]!
    let env ← getEnv
    let interface := productionInterface env
    let c : Context := {
      interface := interface
      signature := interface.signature
      telescope := ctx
      leaves := #[]
      universeParams := info.levelParams
      producer := some (produceGeneral env)
    }
    let start ← IO.monoMsNow
    progress s!"== producing {name}, heading binders {headingCount}"
    let (value, measurements) ← (checkProof c proof goal).run {
      environments := #[(interface.signature, env)] }
    let closedValue := ctx.mkLambda (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) value.term false
    let acceptedType := info.type
    let accepted := Declaration.thmDecl {
      name := `ArtaCore.Input.Produced ++ Name.mkSimple name
      levelParams := info.levelParams
      type := acceptedType
      value := closedValue
    }
    match env.addDeclCore 0 0 accepted none with
    | .error ex => throwError "producer's completed artifact rejected by kernel: {ex.toMessageData {}}"
    | .ok _ => pure ()
    logInfo m!"PRODUCED {name}, leaves {measurements.generatedLeaves.size}, kernel calls {measurements.kernelCalls}, elapsed ms {(← IO.monoMsNow) - start}"
    let some roots := frozenInput name | throwError "pilot has no declared interface"
    let checkedInterface ← interfaceFromRoots env
      ((roots ++ generalInterfaceSeeds).foldl (·.insert ·) {})
      generalClosers (productionInterface env).eliminators

    for (path, e) in measurements.generatedLeaves do
      let some (_, closerName) := measurements.generatedNames.find? (·.1 == path) | throwError "missing name"
      let theory := ((constants e) ∩ checkedInterface.results) \ checkedInterface.base
      logInfo m!"MEASURED THEORY {closerName}: {theory.toList}"
    let leaves := measurements.generatedLeaves.map fun (path, term) => { path, term : Leaf }
    let c : Context := {
      interface := checkedInterface, signature := checkedInterface.signature, telescope := ctx
      leaves, universeParams := info.levelParams
      recordDerivation := true }
    let c ← (c.withUniverseRecords measurements).run' {}
    let c ← (produceContext c (fun c => checkProof c proof goal)).run' {}
    progress s!"== independently checking {name}"
    let checkStart ← IO.monoMsNow
    let (_, checkedMeasurements) ← (checkArtifact c proof goal acceptedType closedValue).run {}
    logInfo m!"FROZEN_CHECKED {name}, signature {checkedInterface.signature.size}, base {checkedInterface.base.size}, results {checkedInterface.results.size}, leaves {leaves.size}, kernel calls {checkedMeasurements.kernelCalls}, replays {checkedMeasurements.environments.size}, replay ms {checkedMeasurements.replayMillis}, check ms {(← IO.monoMsNow) - checkStart}"
    for (path, nanos) in checkedMeasurements.sentences do
      logInfo m!"SENTENCE {name} {path} exclusive ns {nanos}"
    let locations ← match sourceLocations name with
      | .ok entries => pure entries
      | .error error => throwError "{error}"
    unless locations.size == checkedMeasurements.sentences.size do throwError "source timing count differs"
    for (path, _) in locations do
      unless (checkedMeasurements.sentences.filter (·.1 == path)).size == 1 do
        throwError "missing or duplicate timing at {path}"
    let lines := (locations.map (·.2)).toList.mergeSort (· ≤ ·) |>.eraseDups
    for line in lines do
      let paths := locations.filter (·.2 == line) |>.map (·.1)
      let cost := checkedMeasurements.sentences.foldl (fun total entry =>
        if paths.contains entry.1 then total + entry.2 else total) 0
      logInfo m!"SOURCE_SENTENCE {name} line {line} exclusive ns {cost}"
    for (path, required) in checkedMeasurements.leafRequirements do
      let some (_, closerName) := measurements.generatedNames.find? (·.1 == path) | throwError "missing closer name"
      logInfo m!"REQUIRED THEORY {name} {closerName}: {required.toList}"
    progress s!"== exporting {name}"
    exportExample name (← implementationCommit) proof ctx goal info.levelParams acceptedType closedValue checkedInterface checkedMeasurements locations

end ArtaCore.Input
