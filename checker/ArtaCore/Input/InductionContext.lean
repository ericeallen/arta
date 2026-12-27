import ArtaCore.Input.Induction
import ArtaCore.Input.InductionLibrary
import ArtaReader.GeneralizedBinders
import ArtaCore.Input.InductionComputation

/-! Contextual surface computations for induction. Their output is untrusted:
the frozen core reconstructs Cases and the bridge, and the parsed-surface
validator separately verifies every written generalization annotation. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

structure GeneralizationFact where
  position : Nat
  name : Name
  projections : Array Bool := #[]

structure GeneralizationEvidence where
  source : String
  telescopeSize : Nat
  binding : Syntax
  names : Array Name
  facts : Array GeneralizationFact

def telescopeValues (context : Telescope) : Array Expr :=
  context.foldl (init := #[]) fun values declaration => values.push declaration.toExpr

def readingContext (interface : Interface) (context : Telescope) : Context := {
  interface, signature := interface.signature, telescope := context, leaves := #[] }

def withReadingTelescope {α : Type} (context : Telescope) (action : TermElabM α) : TermElabM α :=
  withLCtx context #[] <| withNewLocalInstances (telescopeValues context) 0 action

/-- Author annotations are read through the same raw/stated boundary as other
written formulas. Host reflection classifies a membership side; kernel reading
and equality decide its assertion. -/
def generalizationAssertions (context : Context) (source : String) (binding : Syntax) :
    TermElabM (Array Name × Array Expr) := withReadingTelescope context.telescope do
  let context := annotationContext context
  authenticateFrozenReadings binding
  let mut names := #[]
  let mut conditions := #[]
  for group in Arta.Binders.groupsOf binding do
    if let some error := Arta.Binders.nounNumberError? group then throwError "{error}"
    let typeSide ← match group.domain with
      | .type type => pure (some type)
      | .pred _ "∈" side => do
        let value ← context.readWritten (.text (← inductionSourceText source side)) none |>.run' {}
        let type ← infer context.interface.ambient context.signature context.telescope value |>.run' {}
        let type ← context.whnf type |>.run' {}
        pure (if type.isSort then some side else none)
      | _ => pure none
    for name in group.names do
      let some actual := context.telescope.findFromUserName? name.getId
        | throwError "pilot induction: unknown generalized variable {name.getId}"
      if actual.isLet || (← context.prop actual.type |>.run' {}) then
        throwError "pilot induction: generalization names a nonvariable {name.getId}"
      if names.contains name.getId then throwError "pilot induction: repeated generalized variable {name.getId}"
      names := names.push name.getId
      if let some stated := typeSide then
        let written ← context.readType (.text (← inductionSourceText source stated)) |>.run' {}
        unless ← context.defeq written actual.type |>.run' {} do
          throwError "pilot induction: stated generalization type differs for {name.getId}"
      else
        match group.domain with
        | .pred predicate relation side =>
          conditions := conditions.push (← readGeneralizedBound context source name predicate relation side)
        | .noun .. => conditions := conditions.push (← readGeneralizedNoun context source group name)
        | _ => pure ()
  if let some property := Arta.Binders.suchThat? binding then
    conditions := conditions.push (← (annotationContext context).readWritten (.text (← inductionSourceText source property))
      (some (.sort .zero)) |>.run' {})
  return (names, conditions)

private partial def conditionProjection (context : Context) (formula desired : Expr)
    (path : Array Bool := #[]) : TermElabM (Option (Array Bool)) := do
  if ← context.defeq formula desired |>.run' {} then return some path
  let formula ← context.whnf formula |>.run' {}
  unless formula.isAppOfArity ``And 2 do return none
  if let some found ← conditionProjection context formula.getAppArgs[0]! desired (path.push false) then
    return some found
  conditionProjection context formula.getAppArgs[1]! desired (path.push true)

/-- Evidence production may look for a witness. The verdict only verifies the
recorded fact and projection path; it never repeats this search. -/
def prepareGeneralization (context : Context) (source : String) (slot : Syntax) :
    TermElabM (Array Name × Option GeneralizationEvidence) := do
  let context := annotationContext context
  let some clause := Arta.optionalArg slot | return (#[], none)
  let binding := clause[3]
  let (names, conditions) ← generalizationAssertions context source binding
  let mut witnesses := #[]
  for condition in conditions do
    let mut witness := none
    let declarations := context.telescope.foldl (init := #[]) fun entries d => entries.push d
    for (fact, position) in declarations.zipIdx do
      unless fact.isLet || !(← context.prop fact.type |>.run' {}) do
        if let some path ← conditionProjection context fact.type condition then
          witness := some { position, name := fact.userName, projections := path : GeneralizationFact }
          break
    let some selected := witness
      | throwError "pilot induction: generalization condition has no fact/conjunct witness; the frozen library declares no evident inspection interface"
    witnesses := witnesses.push selected
  return (names, some { source, telescopeSize := (context.telescope.foldl (init := 0) fun n _ => n + 1), binding, names, facts := witnesses })

def verifyGeneralization (context : Context) (evidence : GeneralizationEvidence) : TermElabM Unit := do
  let context := annotationContext context
  let mut originalContext : Telescope := {}
  let mut count := 0
  for declaration in context.telescope do
    if count < evidence.telescopeSize then originalContext := originalContext.addDecl declaration
    count := count + 1
  unless count ≥ evidence.telescopeSize do throwError "surface induction: original annotation telescope is missing"
  let context := { context with telescope := originalContext }
  let (names, conditions) ← generalizationAssertions context evidence.source evidence.binding
  unless names == evidence.names && conditions.size == evidence.facts.size do
    throwError "surface induction: generalization evidence does not match its written assertions"
  for (condition, witness) in conditions.zip evidence.facts do
    let declarations := context.telescope.foldl (init := #[]) fun entries d => entries.push d
    let some fact := declarations[witness.position]?
      | throwError "surface induction: condition witness is outside the checked telescope"
    unless fact.userName == witness.name && !fact.isLet && (← context.prop fact.type |>.run' {}) do
      throwError "surface induction: condition witness is not the recorded telescope fact"
    -- These projections are monomorphic: this supplemental surface check
    -- uses their sole empty universe vector, without choosing any levels.
    let term ← witness.projections.foldlM (fun value right =>
      withReadingTelescope context.telescope <| mkAppM'
        (Lean.mkConst (if right then ``And.right else ``And.left)) #[value]) fact.toExpr
    typed context.interface.ambient context.signature context.telescope term condition |>.run' {}

structure SpecializedInduction where
  targets : Array Name
  parameters : Array Written

/-- Target types and the goal's existing functional call determine fixed
parameters. Unassigned parameters, computed indices and proof-valued targets
are refused; these have no representation in the unchanged Cases interface. -/
def specializeInduction (context : Context) (descriptor : InductionDescriptor)
    (writtenTargets : Array Name) (goal : Expr) : TermElabM SpecializedInduction :=
    withReadingTelescope context.telescope do
  let constant ← mkConstWithFreshMVarLevels descriptor.declaration.name
  let type ← inferType constant
  let explicit ← forallTelescope type fun formal _ =>
    descriptor.targetPositions.filterM fun position => do
      return (← formal[position]!.fvarId!.getDecl).binderInfo.isExplicit
  let suppliedPositions := if writtenTargets.size == descriptor.targetPositions.size then
      descriptor.targetPositions else explicit
  unless writtenTargets.size == suppliedPositions.size do
    throwError "pilot induction: the written values do not match the principle's explicit targets"
  let (metas, _, _) ← forallMetaTelescopeReducing type
  for (position, name) in suppliedPositions.zip writtenTargets do
    let some target := context.telescope.findFromUserName? name
      | throwError "pilot induction: target is not in scope: {name}"
    if target.isLet || (← context.prop target.type |>.run' {}) then
      throwError "pilot induction: target is not a data variable: {name}"
    unless ← isDefEq metas[position]! target.toExpr do
      throwError "pilot induction: target type does not match the imported principle"
  let targets ← descriptor.targetPositions.mapM fun position => do
    let target ← instantiateMVars metas[position]!
    unless target.isFVar && (context.telescope.find? target.fvarId!).isSome do
      throwError "pilot induction: an inferred target is not an existing variable"
    let declaration := context.telescope.get! target.fvarId!
    if declaration.isLet || (← context.prop declaration.type |>.run' {}) then
      throwError "pilot induction: an inferred target is not a data variable"
    return target
  let parameters := descriptor.parameterPositions.map (metas[·]!)
  Arta.Cases.assignFixedFromCall descriptor.declaration.name parameters targets goal
  let parameters ← parameters.mapM fun parameter => do
    let value ← instantiateMVars parameter
    if value.hasMVar then throwError "pilot induction: goal and target types leave an imported parameter undetermined"
    let type ← infer context.interface.ambient context.signature context.telescope value |>.run' {}
    if ← context.prop type |>.run' {} then
      return Written.supplied (value.abstract (telescopeValues context.telescope))
    -- The unchanged core's textual reader solves the fresh universe of a
    -- polymorphic parameter's expected domain. Supplied terms intentionally
    -- do no metavariable assignment, so data parameters use bounded raw text.
    -- This is a computed expression, never a replacement for author bytes.
    let source ← withOptions (fun options => options.setBool `pp.fullNames true
        |>.setBool `pp.universes false |>.setBool `pp.explicit true) do
      return (← PrettyPrinter.ppExpr value).pretty
    let written := Written.text source
    let reread ← context.readWritten written (formulaRoot := some false) |>.run' {}
    unless ← context.defeq reread value |>.run' {} do
      throwError "pilot induction: computed parameter does not round-trip through the frozen raw reader"
    return written
  return {
    targets := targets.map fun target => (context.telescope.get! target.fvarId!).userName
    parameters := parameters }

structure InductionCaseContext where
  copies : Array (FVarId × FVarId)
  telescope : Telescope
  inductionNames : NameSet
  goal : Expr
  goalSource : GoalSource
  values : Array Expr
  binders : Array Expr
  hypothesisIndices : Array Nat
  hypothesisFor : Array (Option Nat)
  explicitFields : Array Bool

def InductionCaseContext.bodyContext (branch : InductionCaseContext) (outer : Context) : Context :=
  {outer with telescope := branch.telescope, inductionNames := branch.inductionNames, goalSource := branch.goalSource}

private def copyInductionDependents (branchContext : Telescope)
    (targets values dependents : Array Expr) : CheckM (Telescope × Array Expr × Array Expr) := do
  let mut current := branchContext
  let mut oldDependents : Array Expr := #[]
  let mut newDependents : Array Expr := #[]
  for dependent in dependents do
    let original := branchContext.get! dependent.fvarId!
    let domain := original.type.replaceFVars (targets ++ oldDependents) (values ++ newDependents)
    let (newContext, copy) ← match original.value? with
      | some value =>
        addDefinition current original.userName domain
          (value.replaceFVars (targets ++ oldDependents) (values ++ newDependents))
      | none => addVariable current original.userName domain
    current := newContext
    oldDependents := oldDependents.push dependent
    newDependents := newDependents.push copy
  return (current, oldDependents, newDependents)

/-- Compute exactly the telescope and goal that Cases will independently
reconstruct. Reads, kernel head exposure and declaration extension use the
existing Context/Host operations; this function never checks an arm's proof. -/
def inductionCaseContext (context : Context) (declaration : Eliminator)
    (targetNames generalizedNames : Array Name) (parameters : Array Written)
    (minorIndex : Nat) (names : Array Name) (goal : Expr) : TermElabM InductionCaseContext :=
    (do
      let constant ← withTelescope context.telescope <| mkConstWithFreshMVarLevels declaration.name
      let constantType ← withTelescope context.telescope <| inferType constant
      withTelescope context.telescope <| forallTelescope constantType fun formal _ => do
        let mut positions := Array.replicate declaration.positions.size 0
        for (canonical, actual) in declaration.positions.zipIdx do
          positions := positions.set! canonical actual
        let mut replacements := formal
        for index in [:parameters.size] do
          let position := positions[index]!
          let domain ← instantiateMVars <| (← inferType formal[position]!).replaceFVars formal replacements
          replacements := replacements.set! position
            (← context.readWritten parameters[index]! (some domain) (formulaRoot := some targetNames.isEmpty))
        let motivePosition := positions[parameters.size]!
        let motiveType ← instantiateMVars <| (← inferType formal[motivePosition]!).replaceFVars formal replacements
        let mut targets := #[]
        let mut targetType := motiveType
        for name in targetNames do
          let some target := context.telescope.findFromUserName? name
            | throwError "pilot induction: unknown target {name}"
          let .forallE _ domain body _ ← withTelescope context.telescope (whnf targetType)
            | throwError "pilot induction: too many targets"
          unless ← withTelescope context.telescope (isDefEq target.type domain) do
            throwError "pilot induction: target type differs"
          targets := targets.push target.toExpr
          targetType := body.instantiate1 target.toExpr
        unless ← withTelescope context.telescope (isDefEq targetType (.sort .zero)) do
          throwError "pilot induction: motive is not proposition valued"
        let mut needed := FVarIdSet.ofArray (targets.map Expr.fvarId!)
        let mut generalized := #[]
        for name in generalizedNames do
          let some generalizedVariable := context.telescope.findFromUserName? name
            | throwError "pilot induction: unknown generalized variable {name}"
          generalized := generalized.push generalizedVariable.toExpr
          needed := needed.insert generalizedVariable.fvarId
        let mut dependents := #[]
        for localDeclaration in context.telescope do
          let dependencies := (freeVars localDeclaration.type).union
            (localDeclaration.value?.map freeVars |>.getD {})
          if !targets.contains localDeclaration.toExpr &&
              (generalized.contains localDeclaration.toExpr || dependencies.toList.any needed.contains) then
            dependents := dependents.push localDeclaration.toExpr
            needed := needed.insert localDeclaration.fvarId
        let motive := context.telescope.mkLambda targets (context.telescope.mkForall dependents goal false) false
        let motiveType ← instantiateMVars motiveType
        withEnv context.interface.ambient <| withTelescope context.telescope do
          unless ← isDefEq (← inferType motive) motiveType do
            throwError "pilot induction: the inferred motive has a different type"
        let (schemaContext, schemaMotive) ← addVariable context.telescope `C motiveType
        let minorPosition := positions[parameters.size + 1 + minorIndex]!
        let minorType ← inferType formal[minorPosition]!
        let mut schema := { context with telescope := schemaContext }
        let mut schemaType ← instantiateMVars <| minorType.replaceFVars formal
          (replacements.set! motivePosition schemaMotive)
        let mut branchContext := context.telescope
        let mut schemaFields := #[]
        let mut branchFields := #[]
        let mut hypotheses := #[]
        let mut hypothesisFor := #[]
        let mut explicitFields := #[]
        for (name, index) in names.zipIdx do
          let .forallE _ domain body binderInfo ← schema.whnf schemaType
            | throwError "pilot induction: minor has too few fields"
          let (isHypothesis, fieldIndex) ← withTelescope schema.telescope <|
            inductionHypothesisRole domain schemaMotive schemaFields targetNames.size
          if isHypothesis then hypotheses := hypotheses.push index
          hypothesisFor := hypothesisFor.push fieldIndex
          explicitFields := explicitFields.push binderInfo.isExplicit
          let (newSchemaContext, schemaField) ← addVariable schema.telescope name domain
          let branchDomain := (domain.replaceFVar schemaMotive motive).replaceFVars schemaFields branchFields
          let (newBranchContext, branchField) ← addVariable branchContext name branchDomain
          schema := { schema with telescope := newSchemaContext }
          branchContext := newBranchContext
          schemaFields := schemaFields.push schemaField
          branchFields := branchFields.push branchField
          schemaType := body.instantiate1 schemaField
        let conclusion ← schema.whnf schemaType
        unless conclusion.getAppFn == schemaMotive && conclusion.getAppArgs.size == targets.size do
          throwError "pilot induction: minor has no generic motive conclusion"
        let values := conclusion.getAppArgs.map (·.replaceFVars schemaFields branchFields)
        let fields := names.zipIdx.filterMap fun (name, index) => if hypotheses.contains index then none else some name
        let armContext := context.enterInductionArm branchContext declaration fields (hypotheses.map (names[·]!))
        let (finalContext, oldDependents, newDependents) ←
          copyInductionDependents armContext.telescope targets values dependents
        return {
          copies := (oldDependents.zip newDependents).map fun (old, new) => (old.fvarId!, new.fvarId!)
          telescope := finalContext
          inductionNames := armContext.inductionNames
          goal := goal.replaceFVars (targets ++ oldDependents) (values ++ newDependents)
          goalSource := context.goalSource.replaceFVars (targets ++ oldDependents) (values ++ newDependents)
          values, binders := branchFields, hypothesisIndices := hypotheses
          hypothesisFor, explicitFields }
      : CheckM InductionCaseContext).run' {}

structure ExpressionInduction where
  computationRoots : Signature := {}
  formula : Written
  bridge : Justification
  valueName : Name
  equationName : Name
  equation : Written
  telescope : Telescope
  generalized : Array Name
  annotation : Option GeneralizationEvidence

/-- An internal binder has a numeric name component, which no source identifier
can name. Nested inductions choose the first unused index in their telescope. -/
def hiddenInductionName (context : Telescope) (stem : Name) : Name := Id.run do
  let mut index := 0
  while (context.findFromUserName? (.num stem index)).isSome do index := index + 1
  return .num stem index

/-- The name written for the value, or else the letter that a value gets (`Arta.Names.forValue?`). Only the
internal fallback and the equation of an unnamed induction have no source spelling. -/
def inductionValueName (context : Telescope) (scope : NameSet) (written : Option Name) : MetaM Name := do
  if let some name := written then return name
  return (← Arta.Names.forValue? (namesIn scope)).getD (hiddenInductionName context `artaInductionValue)

def inductionEquationName (context : Telescope) (written : Option Name) : Name :=
  match written with
  | some name => name.appendBefore "h"
  | none => hiddenInductionName context `artaInductionEquation

def inferredInductionGeneralization (context : Context) (value : Expr) : TermElabM (Array Name) := do
  let instances ← withReadingTelescope context.telescope getLocalInstances
  let mut inferred : Option LocalDecl := none
  for id in (freeVars value).toList do
    let declaration := context.telescope.get! id
    unless declaration.isLet || (← context.prop declaration.type |>.run' {}) ||
        instances.any (·.fvar == declaration.toExpr) do
      if inferred.all (·.index < declaration.index) then inferred := some declaration
  let inferredNames := inferred.toArray.map (·.userName)
  return inferredNames

/-- S11's computed equality bridge; S12 supplies sizeOf x as the expression.
Every supplied expression is abstracted over precisely the telescope at its
core position, following the existing supplied-leaf convention. -/
private def prepareInductionValue (context : Context) (scope : NameSet) (value : Expr)
    (writtenName : Option Name) (writtenGeneralized : Array Name)
    (annotation : Option GeneralizationEvidence) (goal : Expr) : TermElabM ExpressionInduction := do
  let valueName ← inductionValueName context.telescope scope writtenName
  let scope ← enterSentenceBinder scope (← getRef) valueName
  let equationName := inductionEquationName context.telescope writtenName
  discard <| enterSentenceBinder scope (← getRef) equationName
  let equality ← (inductionEquality context valueName equationName value goal).run' {}
  let inferredNames ← inferredInductionGeneralization context value
  let generalized := inferredNames ++ writtenGeneralized.filter (!inferredNames.contains ·)
  return {
    formula := .supplied equality.statement
    bridge := .supplied equality.bridge
    valueName, equationName
    equation := .supplied equality.equation
    telescope := equality.telescope, generalized, annotation }

/-- Read the original expression bytes before constructing the equality bridge. -/
def prepareExpressionInduction (context : Context) (scope : NameSet) (source : String) (expression : Syntax)
    (writtenName : Option Name) (slot : Syntax) (goal : Expr) : TermElabM ExpressionInduction := do
  let (generalized, annotation) ← prepareGeneralization context source slot
  authenticateFrozenReadings expression
  let text ← inductionSourceText source expression
  let value ← previewStated context.interface context.signature context.telescope text (some (mkConst ``Nat))
  let plan ← prepareInductionValue context scope value writtenName generalized annotation goal
  return {plan with formula := .inductionSubject text, bridge := .inductionBridge, equation := .inductionEquation}

/-- Size induction authenticates and reads x itself, then computes only the
library-owned sizeOf application. The generated term passes the frozen kernel. -/
def prepareSizeInduction (context : Context) (scope : NameSet) (source : String) (expression : Syntax)
    (writtenName : Option Name) (slot : Syntax) (goal : Expr) : TermElabM ExpressionInduction := do
  let (generalized, annotation) ← prepareGeneralization context source slot
  let computation ← readSizeComputation context source expression
  let plan ← prepareInductionValue context scope computation.value writtenName generalized annotation goal
  return { plan with computationRoots := computation.roots }

def ExpressionInduction.wrap (plan : ExpressionInduction) (body : Proof) : Proof :=
  .suffices {} plan.formula plan.bridge <|
    .let plan.valueName (.carrier "Nat") <| .suppose plan.equationName plan.equation body

end ArtaCore.Input.Parser
