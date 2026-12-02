import ArtaCore.Input.InductionContext

/-! Structural induction reads its parameters and minor telescopes from an
imported principle. Original Case patterns name those minor premises through
Arta's existing case reader. No arm proof participates in that computation. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

structure GenericInductionArm where
  source : Syntax
  minorIndex : Nat
  arm : InductionArm
  context : InductionCaseContext

structure GenericInductionPlan where
  descriptor : InductionDescriptor
  targets : Array Name
  generalized : Array Name
  annotation : Option GeneralizationEvidence
  parameters : Array Written
  side : Option (Reason × Justification) := none
  arms : Array GenericInductionArm

private partial def genericBare (node : Syntax) : Syntax :=
  if node.isOfKind ``Lean.Parser.Term.paren then genericBare node[1] else node

private def temporaryFieldNames (context : Telescope) (minor count : Nat) : Array Name :=
  (Array.range count).map fun field =>
    hiddenInductionName context (.num (.num `artaInductionField minor) field)

private def caseAlternative (descriptor : InductionDescriptor) (minor : Nat)
    (branch : InductionCaseContext) : TermElabM Arta.Cases.Alt := do
  let some value := branch.values.back?
    | throwError "pilot induction: imported minor has no target value"
  return {
    name := descriptor.caseLabels[minor]!
    value
    values := branch.values
    binders := branch.binders
    hypothesisFor := branch.hypothesisFor
    isHypothesis := (Array.range branch.binders.size).map branch.hypothesisIndices.contains
    isExplicit := branch.explicitFields }

private def isPatternConstructor (signature : Signature) (identifier : Syntax) : TermElabM Bool := do
  let some name ← observing? (resolveGlobalConstNoOverload identifier) | return false
  let env ← getEnv
  unless (env.find? name).any (·.isCtor) do return false
  unless signature.contains name && importedInductionDeclaration env name do
    throwErrorAt identifier "pilot induction: constructor outside the frozen interface: {name}"
  return true

/-- Only fixed imported structural pattern syntax reaches the host's pattern
reader. In particular, a tactic or a late notation cannot compute a Case. -/
partial def authenticateStructuralPattern (signature : Signature) (descriptor : InductionDescriptor)
    (pattern : Syntax) (typeAnnotation : Bool := false) : TermElabM Unit := do
  if pattern.isIdent || pattern.isAtom then return
  let kind := pattern.getKind
  let permitted := ([`null, `group, `num, `Lean.Parser.Term.num,
    `Lean.Parser.Term.paren, `Lean.Parser.Term.hygienicLParen,
    `Lean.Parser.Term.app, `Lean.Parser.Term.explicit,
    `Lean.Parser.Term.hole, `Lean.Parser.Term.typeAscription,
    `Lean.Parser.Term.tuple, `Lean.Parser.Term.anonymousCtor,
    `«term_::_», `«term[_]», `«term_+_»] : List Name)
  unless permitted.contains kind || (typeAnnotation &&
      ([`Lean.Parser.Term.type, `Lean.Parser.Term.sort, `Lean.Parser.Term.arrow] : List Name).contains kind) do
    throwErrorAt pattern "pilot induction: structural pattern syntax is not imported: {kind}"
  if kind == ``Lean.Parser.Term.typeAscription then
    authenticateStructuralPattern signature descriptor pattern[1]
    authenticateStructuralPattern signature descriptor pattern[3] true
    return
  if kind == ``Lean.Parser.Term.app && !typeAnnotation then
    let head := if pattern[0].isOfKind ``Lean.Parser.Term.explicit then pattern[0][1] else pattern[0]
    if head.isIdent then
      let rule := descriptor.caseLabels.any (Arta.Cases.namesRule head.getId)
      let constructor ← if rule then pure true else isPatternConstructor signature head
      unless constructor do
        throwErrorAt head "pilot induction: a structural application must name an imported constructor or minor premise"
    else
      throwErrorAt head "pilot induction: a structural application has no constructor head"
  for child in pattern.getArgs do authenticateStructuralPattern signature descriptor child typeAnnotation

private partial def sourceFieldNames (signature : Signature) (descriptor : InductionDescriptor) (pattern : Syntax) :
    TermElabM (Array Name) := do
  if pattern.isIdent then
    let name := pattern.getId
    if descriptor.caseLabels.any (Arta.Cases.namesRule name) then return #[]
    if ← isPatternConstructor signature pattern then return #[]
    unless name.isAtomic do
      throwErrorAt pattern "pilot induction: a qualified structural name is not an imported constructor"
    return #[name]
  if pattern.isOfKind ``Lean.Parser.Term.typeAscription then
    return ← sourceFieldNames signature descriptor pattern[1]
  if pattern.isOfKind ``Lean.Parser.Term.dotIdent then return #[]
  let children := if pattern.isOfKind ``Lean.Parser.Term.app then pattern[1].getArgs else pattern.getArgs
  return (← children.mapM (sourceFieldNames signature descriptor)).flatten

private partial def renameSourceFields (fieldMap : Array (Name × Name)) (pattern : Syntax) : Syntax :=
  if pattern.isIdent then
    match fieldMap.find? (·.1 == pattern.getId) with
    | some (_, name) => (mkIdentFrom pattern name).raw
    | none => pattern
  else if pattern.isOfKind ``Lean.Parser.Term.typeAscription then
    pattern.setArg 1 (renameSourceFields fieldMap pattern[1])
  else if pattern.isOfKind ``Lean.Parser.Term.app then
    pattern.setArg 1 (pattern[1].setArgs (pattern[1].getArgs.map (renameSourceFields fieldMap)))
  else pattern.setArgs (pattern.getArgs.map (renameSourceFields fieldMap))

private partial def validatePatternAnnotations (context : Context) (source : String)
    (pattern : Syntax) : TermElabM Unit := do
  if pattern.isOfKind ``Lean.Parser.Term.typeAscription then
    let _ ← context.readType (.text (← inductionSourceText source pattern[3])) |>.run' {}
    validatePatternAnnotations context source pattern[1]
  else
    for child in pattern.getArgs do validatePatternAnnotations context source child

private partial def freshPatternName : TermElabM Name := do
  let name := Name.mkSimple s!"artaPattern{← mkFreshId}"
  let global ← try
    let _ ← resolveGlobalConstNoOverload (mkIdent name)
    pure true
    catch _ => pure false
  if global || ((← getLCtx).findFromUserName? name).isSome then freshPatternName else pure name

private def patternFieldNames (signature : Signature) (descriptor : InductionDescriptor) (minor : Nat)
    (branch : InductionCaseContext) (sentence : Syntax) :
    TermElabM (Option (Array Name)) := do
  unless sentence.isOfKind ``Arta.caseSentence do
    throwErrorAt sentence "pilot induction: structural induction requires terminal Case blocks"
  unless sentence[1].getNumArgs == 0 && (Arta.caseLabel? sentence).isNone &&
      (Arta.caseClause sentence).getNumArgs == 0 do
    throwErrorAt sentence "pilot induction: a structural Case cannot introduce an inversion premise or label"
  let patterns := Arta.casePatterns sentence
  for pattern in patterns do
    authenticateFrozenReadings pattern
    authenticateStructuralPattern signature descriptor pattern
  let fields := (← patterns.mapM (sourceFieldNames signature descriptor)).flatten.toList.eraseDups.toArray
  -- Auto-bound pattern variables must be atomic; mkFreshUserName gives scoped
  -- qualified names, which the host correctly refuses to auto-bind.
  let fresh ← fields.mapM fun _ => freshPatternName
  let fieldMap := fields.zip fresh
  -- Bind source fields afresh even when they shadow locals or constants.
  -- Type annotations retain their original parameter/index names.
  let patterns := patterns.map fun pattern => renameSourceFields fieldMap (genericBare pattern)
  withReadingTelescope branch.telescope do
    let alternative ← caseAlternative descriptor minor branch
    let first := patterns[0]!
    let head := if first.isOfKind ``Lean.Parser.Term.app then first[0] else first
    let head := if head.isOfKind ``Lean.Parser.Term.explicit then head[1] else head
    let rule := patterns.size == 1 && head.isIdent &&
      Arta.Cases.namesRule head.getId descriptor.caseLabels[minor]!
    let names ← if rule || (patterns.size == 1 && branch.values.size == 1) then
        Arta.Cases.patternNames? patterns[0]! alternative
      else if patterns.size == branch.values.size then do
        let some fields ← Arta.Cases.computationPatternNames? patterns alternative | pure none
        let mut names := fields
        for index in branch.hypothesisIndices do
          let name := match branch.hypothesisFor[index]!.map (fields[·]!) with
            | some field => if field.isAnonymous then .anonymous else alternative.hypothesisNameFor index field
            | none => `ih
          names := names.set! index name
        pure (some names)
      else pure none
    let some names := names | return none
    return some <| names.map fun name =>
      if let some (original, _) := fieldMap.find? (·.2 == name) then original
      else if let some (original, _) := fieldMap.find? (fun (_, fresh) => Arta.Cases.hypothesisName fresh == name) then
        Arta.Cases.hypothesisName original
      else name

/-- The independent surface check replays only this deterministic source
mapping. It verifies existing annotation evidence separately, without choosing
new witnesses or examining an arm proof. -/
def readGenericInductionArms (context : Context) (descriptor : InductionDescriptor)
    (targets generalized : Array Name) (parameters : Array Written)
    (following : List Syntax) (goal : Expr) (source : String := "") :
    TermElabM (Array GenericInductionArm) := do
  if following.length != descriptor.minorPositions.size then
    throwError "pilot induction: provide exactly one Case for each imported minor premise"
  let mut matched : Array Nat := #[]
  let mut arms : Array GenericInductionArm := #[]
  for minor in [:descriptor.minorPositions.size] do
    let count := descriptor.declaration.cases[minor]!.2
    let temporary := temporaryFieldNames context.telescope minor count
    let skeleton ← inductionCaseContext context descriptor.declaration targets generalized
      parameters minor temporary goal
    let mut candidates : Array (Nat × Syntax × Array Name) := #[]
    for (original, index) in following.toArray.zipIdx do
      if let some names ← patternFieldNames context.signature descriptor minor skeleton original then
        candidates := candidates.push (index, original, names)
    unless candidates.size == 1 do
      throwError "pilot induction: each imported minor must have one unambiguous original Case: {descriptor.caseLabels[minor]!}; matched {candidates.size}"
    let (index, original, writtenNames) := candidates[0]!
    if matched.contains index then
      throwErrorAt original "pilot induction: original Case matches more than one imported minor"
    matched := matched.push index
    let visible := writtenNames.filter (fun name => !name.isAnonymous)
    unless visible.toList.eraseDups.length == visible.size do
      throwErrorAt original "pilot induction: a Case repeats a field or hypothesis name"
    let names := writtenNames.mapIdx fun index name =>
      if name.isAnonymous then temporary[index]! else name
    let branch ← inductionCaseContext context descriptor.declaration targets generalized
      parameters minor names goal
    for pattern in Arta.casePatterns original do
      validatePatternAnnotations { context with telescope := branch.telescope } source pattern
    let hypotheses := branch.hypothesisIndices.map (names[·]!)
    let arm : InductionArm := {
      caseName := descriptor.declaration.cases[minor]!.1
      binders := names
      hypotheses
      sentences := Arta.Blocks.itemsOf (Arta.caseBlock original) }
    arms := arms.push { source := original, minorIndex := minor, arm, context := branch }
  return arms

/-- Parameters come from the goal's functional call and target types. Cases
name an imported minor or its complete vector of values, in source syntax;
the returned arms follow the principle's canonical minor order. -/
def prepareGenericInduction (context : Context) (source : String) (sentence : Syntax)
    (following : List Syntax) (goal : Expr) (targetNames : Array Name) (principle : Name) :
    TermElabM GenericInductionPlan := do
  unless targetNames.toList.eraseDups.length == targetNames.size do
    throwErrorAt sentence "pilot induction: structural targets must be distinct variables"
  let descriptor ← frozenInductionDescriptor context.interface principle
  if descriptor.majorPosition.isSome then
    throwErrorAt sentence "pilot induction: an imported side premise requires a written justification"
  let specialized ← specializeInduction context descriptor targetNames goal
  let (generalized, annotation) ← prepareGeneralization context source sentence[7]
  let arms ← readGenericInductionArms context descriptor specialized.targets generalized
    specialized.parameters following goal source
  return {
    descriptor
    targets := specialized.targets
    generalized
    annotation
    parameters := specialized.parameters
    arms }

end ArtaCore.Input.Parser
