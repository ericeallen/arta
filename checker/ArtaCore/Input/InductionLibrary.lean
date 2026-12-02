import ArtaCore.Input.Grammar
import ArtaCore.Checker
import ArtaReader.Cases

/-! Induction permissions belong to imported modules. The module snapshot is
fixed here, before any author's input is read. A descriptor is a deterministic
reading of an imported declaration's type, independent of any proof's success.
The unchanged core rechecks its roles, D0–D2, motive and minor premises. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term Command

run_cmd do
  let modules := (← getEnv).header.moduleNames
  let mut expression ← `(term| (#[] : Array Name))
  for start in [:modules.size:32] do
    let name := mkIdent (.mkSimple s!"importedInductionModules{start}")
    let entries : Array (TSyntax `term) := (modules.extract start (start + 32)).map quote
    elabCommand (← `(@[noinline] private def $name : Array Name := #[$entries,*]))
    expression ← `(term| $expression ++ $name)
  elabCommand (← `(def $(mkIdent `importedInductionModules) : Array Name := $expression))

run_cmd do
  let environment ← getEnv
  let entries := (Lean.Meta.customEliminatorExt.getState environment).map.toList
  let globals := entries.filterMap fun ((induction, types), name) =>
    if induction then some (types, name) else none
  let value := quote globals.toArray
  elabCommand (← `(def $(mkIdent `importedInductionDefaults) : Array (Array Name × Name) := $value))
  let scopedEntries := (Lean.Meta.customEliminatorExt.ext.getState environment).scopedEntries.map.toList
    |>.toArray.flatMap (fun entry => entry.2.toArray)
  let mappings := globals.toArray ++ scopedEntries.filterMap fun entry =>
    if entry.induction then some (entry.typeNames, entry.elimName) else none
  let value := quote mappings
  elabCommand (← `(def $(mkIdent `importedInductionMappings) : Array (Array Name × Name) := $value))

/-- Defaults use the imported attribute snapshot. A late attribute on an
otherwise imported theorem cannot change what an unwritten `using` means. -/
def defaultInductionPrinciple (targets : Array Expr) : TermElabM Name := do
  let mut types := #[]
  for target in targets do
    let type ← instantiateMVars (← inferType target)
    let type := type.headBeta
    let some name := type.getAppFn.constName?
      | throwError "pilot induction: target has no imported inductive type"
    types := types.push name
  if let some name ← getCustomEliminator? targets true then
    unless importedInductionMappings.contains (types, name) do
      throwError "pilot induction: default principle was not declared for these types by the frozen imports"
    return name
  if let some (_, name) := importedInductionDefaults.find? (·.1 == types) then return name
  unless types.size == 1 do throwError "pilot induction: several values require an imported named principle"
  let type ← whnf (← inferType targets[0]!)
  let some name := type.getAppFn.constName?
    | throwError "pilot induction: target has no imported inductive type"
  let some (.inductInfo _) := (← getEnv).find? name
    | throwError "pilot induction: default target type is not inductive"
  return mkRecName name

/-- A late declaration cannot grant itself induction permission, even if its
type has the expected shape or it carries an induction attribute. -/
def importedInductionDeclaration (environment : Environment) (name : Name) : Bool :=
  match environment.getModuleIdxFor? name with
  | none => false
  | some index => importedInductionModules.contains environment.header.moduleNames[index.toNat]!

structure InductionDescriptor where
  declaration : Eliminator
  parameterPositions : Array Nat
  motivePosition : Nat
  minorPositions : Array Nat
  caseLabels : Array Name
  targetPositions : Array Nat
  majorPosition : Option Nat

/-- Read the generic conclusion C z̄ and its minor premises. Only imported
declarations can be considered. No inferred field comes from an author term. -/
def importedInductionDescriptor (name : Name) : TermElabM InductionDescriptor := do
  unless importedInductionDeclaration (← getEnv) name do
    throwError "pilot induction: principle is not declared by the frozen imports: {name}"
  let constant ← mkConstWithFreshMVarLevels name
  forallTelescope (← inferType constant) fun formal conclusion => do
    let conclusion ← whnf conclusion
    let some motive := formal.findIdx? (· == conclusion.getAppFn)
      | throwError "pilot induction: imported principle has no generic motive conclusion: {name}"
    let targets ← conclusion.getAppArgs.mapM fun argument => do
      let some position := formal.findIdx? (· == argument)
        | throwError "pilot induction: principle conclusion has a computed target: {name}"
      return position
    if targets.isEmpty then throwError "pilot induction: principle has no induction target: {name}"
    let motiveId := formal[motive]!.fvarId!
    let mut minors := #[]
    for index in [:formal.size] do
      if index != motive && !targets.contains index &&
          (freeVars (← inferType formal[index]!)).contains motiveId then
        minors := minors.push index
    if minors.isEmpty then throwError "pilot induction: principle has no minor premises: {name}"
    let remaining := (Array.range formal.size).filter fun index =>
      index != motive && !targets.contains index && !minors.contains index
    let mut dependentIds := FVarIdSet.ofArray (targets.map fun index => formal[index]!.fvarId!)
    let mut dependentPositions := #[]
    for index in remaining do
      if (freeVars (← inferType formal[index]!)).toList.any dependentIds.contains then
        dependentPositions := dependentPositions.push index
        dependentIds := dependentIds.insert formal[index]!.fvarId!
    let major ← match dependentPositions.toList with
      | [] => pure none
      | [position] =>
        unless ← isProp (← inferType formal[position]!) do
          throwError "pilot induction: a target-dependent side premise is not a proposition: {name}"
        pure (some position)
      | _ => throwError "pilot induction: more than one target-dependent side premise: {name}"
    let parameters := remaining.filter fun index => major != some index
    let canonical := parameters ++ #[motive] ++ minors ++ targets ++ major.toArray
    unless canonical.size == formal.size do throwError "pilot induction: invalid imported binder partition"
    let mut positions := Array.replicate formal.size 0
    for (actual, canonicalPosition) in canonical.zipIdx do
      positions := positions.set! actual canonicalPosition
    let parameterIds := FVarIdSet.ofArray (parameters.map fun index => formal[index]!.fvarId!)
    let minorIds := FVarIdSet.ofArray (minors.map fun index => formal[index]!.fvarId!)
    let forbidden := FVarIdSet.ofArray ((targets ++ major.toArray).map fun index => formal[index]!.fvarId!)
    let allIds := FVarIdSet.ofArray (formal.map Expr.fvarId!)
    for index in [:formal.size] do
      let dependencies := freeVars (← inferType formal[index]!)
      if parameters.contains index &&
          dependencies.toList.any (fun id => allIds.contains id && !parameterIds.contains id) then
        throwError "pilot induction: imported principle violates D0: {name}"
      if (index == motive || minors.contains index) && dependencies.toList.any forbidden.contains then
        throwError "pilot induction: imported principle violates D1: {name}"
      if dependencies.toList.any minorIds.contains then
        throwError "pilot induction: imported principle violates D2: {name}"
    let rawCases ← minors.mapM fun index => do
      let declaration ← formal[index]!.fvarId!.getDecl
      let count ← forallTelescopeReducing declaration.type fun fields result => do
        let result ← whnf result
        unless result.getAppFn == formal[motive]! do
          throwError "pilot induction: a minor has no generic motive conclusion: {name}"
        return fields.size
      return (declaration.userName, count)
    let labels := rawCases.map (·.1)
    let cases := rawCases.mapIdx fun index (label, count) =>
      (if (labels.filter (· == label)).size == 1 then label else Name.num label index, count)
    return {
      declaration := { name, cases, positions, hasMajor := major.isSome, scopesHypotheses := true }
      parameterPositions := parameters
      motivePosition := motive
      minorPositions := minors
      caseLabels := labels
      targetPositions := targets
      majorPosition := major }

/-- Only kernel recursors and the generated `casesOn` of a type in the frozen
signature supplement the manifest's Cases rules. A motive-shaped conclusion
alone confers no induction permission. -/
def freezeInductionInterface (i : Interface) : TermElabM Interface := do
  let mut catalog := #[]
  for name in i.signature do
    let some info := i.ambient.toKernelEnv.find? name | throwError "unknown interface constant {name}"
    let ruled := match info with
      | .recInfo recursor => recursor.all.any fun type => i.signature.contains type && name == mkRecName type
      | _ => name == mkCasesOnName name.getPrefix && isCasesOnRecursor i.ambient name &&
          i.signature.contains name.getPrefix &&
          (i.ambient.toKernelEnv.find? name.getPrefix matches some (.inductInfo _))
    if ruled && !i.eliminators.any (·.name == name) then
      if let some descriptor ← observing? (importedInductionDescriptor name) then
        catalog := catalog.push descriptor.declaration
  return {i with inductionSchemas := catalog}

/-- A source name selects an existing schema. Both its name and its roles belong to the
frozen interface, including when the source relies on an imported default. -/
def frozenInductionDescriptor (i : Interface) (name : Name) : TermElabM InductionDescriptor := do
  unless i.signature.contains name do
    throwError "pilot induction: principle outside the frozen interface: {name}"
  let some declared := i.eliminatorRules.find? (·.name == name)
    | throwError "pilot induction: no frozen induction schema for {name}"
  let descriptor ← importedInductionDescriptor name
  unless declared == descriptor.declaration do
    throwError "pilot induction: imported principle differs from the configured declaration: {name}"
  return descriptor

/-- A type's native recursor is its default when its library's convenience principle
is outside the reviewed signature. An explicitly written principle has no fallback. -/
def readInductionPrinciple (i : Interface) (clause : Syntax) (targets : Array Expr) : TermElabM Name := do
  if clause.getNumArgs != 0 then
    let written := clause[1].getId
    let candidates := ResolveName.resolveGlobalName i.ambient (← getOptions)
      (← getCurrNamespace) (← getOpenDecls) written
    match candidates.filter (fun (name, fields) => fields.isEmpty && i.signature.contains name) with
    | [(name, _)] =>
      unless i.eliminatorRules.any (·.name == name) do
        throwError "pilot induction: no frozen induction schema for {name}"
      return name
    | [] => throwError "pilot induction: principle outside the frozen interface: {written}"
    | _ => throwError "pilot induction: ambiguous principle in the frozen interface: {written}"
  let name ← defaultInductionPrinciple targets
  if i.eliminatorRules.any (·.name == name) then return name
  if let #[target] := targets then
    let type ← whnf (← inferType target)
    if let some owner := type.getAppFn.constName? then
      let recursor := mkRecName owner
      if i.eliminatorRules.any (·.name == recursor) then return recursor
  throwError "pilot induction: principle outside the frozen interface: {name}"

end ArtaCore.Input.Parser
