import ArtaCore.Input.InductionContext
import ArtaCore.Input.GenericInduction
import ArtaCore.Input.SurfaceCheck

/-! Independent surface premises for contextual induction. The core judgment
supplies Γ and G. Imported schemas determine which fields are hypotheses;
metadata identifies source annotations but cannot invent an induction rule. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

structure PendingInduction where
  computationRoots : Signature := {}
  sentence : Syntax
  eliminator : Name
  targets : Array Name
  annotation : Option GeneralizationEvidence := none

structure ParsedInduction extends PendingInduction where
  path : Array Nat

structure LocatedInduction where
  path : Array Nat
  targets : Array Name
  generalized : Array Name
  eliminator : Name
  parameters : Array Written
  arms : Array (Name × Array Name × Proof)

mutual
private partial def locateInductions (path : Array Nat) (proof : Proof) : Array LocatedInduction :=
  match proof with
  | .have _ _ _ _ justification rest | .suffices _ _ justification rest =>
    locateObligation (path.push 0) justification ++ locateInductions (path.push 1) rest
  | .choose _ _ _ _ _ justification rest =>
    locateObligation (path.push 0) justification ++ locateInductions (path.push 1) rest
  | .show _ _ justification => locateObligation (path.push 0) justification
  | .let _ _ rest | .suppose _ _ rest | .take _ rest | .letDef _ _ rest =>
    locateInductions (path.push 0) rest
  | .split parts => (parts.mapIdx fun index part => locateInductions (path.push index) part.2).flatten
  | .cases targets eliminator parameters side arms | .casesFor targets _ eliminator parameters side arms =>
    let generalized := match proof with | .casesFor _ names .. => names | _ => #[]
    let self := if targets.isEmpty then #[] else
      #[{ path, targets, generalized, eliminator, parameters, arms : LocatedInduction }]
    self ++ (side.map (fun (_, justification) => locateObligation (path.push 0) justification) |>.getD #[]) ++
      (arms.mapIdx fun index arm => locateInductions (path.push (index + 1)) arm.2.2).flatten
private partial def locateObligation (path : Array Nat) : Justification → Array LocatedInduction
  | .block proof => locateInductions path proof
  | _ => #[]
end

/-- Pair parser events with paths in the final translated tree, after bridges,
scoped blocks and multipart partitions have established their actual nesting. -/
def attachInductionPaths (proof : Proof) (pending : Array PendingInduction) :
    TermElabM (Array ParsedInduction) := do
  let located := locateInductions #[] proof
  unless located.size == pending.size do
    throwError "pilot induction: source annotations and translated induction nodes differ"
  (located.zip pending).mapM fun (node, source) => do
    unless node.targets == source.targets && node.eliminator == source.eliminator do
      throwError "pilot induction: source annotation has no corresponding induction node"
    return { source with path := node.path }

private def checkedAt (judgments : Array CheckedJudgment) (path : Array Nat) : TermElabM CheckedJudgment := do
  let entries := judgments.filter (·.path == path)
  -- O-Block and its body's first rule intentionally share a path. Cases and
  -- branch roots are selected by their non-obligation derivation rule.
  let entries := entries.filter fun entry => entry.rule != "O-Block" && entry.rule != "O-Just"
  unless entries.size == 1 do
    throwError "surface induction: expected one checked rule at {path}, got {entries.size}"
  let some entry := entries[0]? | throwError "surface induction: checked rule missing"
  return entry

/-- Verify the proof's induction choices against the frozen catalog. The additional
dependency walk sees opaque proofs solely to detect an excluded declaration. -/
def checkInductionPermissions (interface : Interface) (induction : Array ParsedInduction)
    (forbidden : Signature) : TermElabM Unit := do
  let mut roots : Signature := {}
  for item in induction do
    discard <| frozenInductionDescriptor interface item.eliminator
    if item.sentence.isOfKind ``Arta.sizeInductionSentence then
      unless item.computationRoots.contains ``sizeOf do
        throwError "surface induction: size computation lacks its fixed method permission"
      checkSizeRoots interface interface.signature item.computationRoots
    else unless item.computationRoots.isEmpty do
      throwError "surface induction: non-size sentence has computation permissions"
    roots := (roots.insert item.eliminator) ++ item.computationRoots
  if !forbidden.isEmpty then
    let eligibility ← match closureWith (fun declaration =>
        sourceDependencies interface.ambient declaration ++
          (declaration.value? (allowOpaque := true) |>.map constants |>.getD {}))
        interface.ambient roots with
      | .ok dependencies => pure dependencies
      | .error error => throwError "{error}"
    for name in forbidden do
      if eligibility.contains name then
        throwError "surface induction: imported principle proof depends on excluded declaration {name}"

/-- The production boundary checks each permission against the original manifest interface. -/
def checkFrozenSubset (manifest checked : Interface) (forbidden : Signature) : TermElabM Unit := do
  for (field, names, allowed) in [("signature", checked.signature, manifest.signature),
      ("base", checked.base, manifest.base), ("results", checked.results, manifest.results),
      ("raw syntax", checked.rawKinds, manifest.rawKinds)] do
    for name in names do
      unless allowed.contains name do throwError "{field} outside the frozen interface: {name}"
  unless checked.eliminators.all manifest.eliminators.contains &&
      checked.inductionSchemas.all manifest.inductionSchemas.contains &&
      checked.closers.all manifest.closers.contains && checked.equations.all manifest.equations.contains do
    throwError "checking added a declaration to the frozen interface"
  for name in forbidden do
    if checked.signature.contains name then throwError "excluded declaration in frozen interface: {name}"

private partial def sourceBare (node : Syntax) : Syntax :=
  if node.isOfKind ``Lean.Parser.Term.paren then sourceBare node[1] else node

private partial def sourceSentence (node : Syntax) : Syntax :=
  if node.isOfKind ``Arta.generalSentence then sourceSentence node[2]
  else if node.isOfKind ``Arta.inductionProduction then sourceSentence node[0]
  else if node.getNumArgs == 1 &&
      (node[0].isOfKind ``Arta.inductionSentence || node[0].isOfKind ``Arta.strongInductionSentence ||
        node[0].isOfKind ``Arta.sizeInductionSentence) then node[0]
  else node

/-- Recover terminal siblings from the original parsed block, rather than
trusting the producer's stored Case origins. -/
def originalInductionFollowing (actual : Syntax) (sentence : Syntax) : TermElabM (List Syntax) := do
  let mut locations : Array (List Syntax) := #[]
  for block in actual.topDown do
    if block.isOfKind ``Lean.Parser.Tactic.tacticSeq1Indented ||
        block.isOfKind ``Lean.Parser.Tactic.tacticSeqBracketed then
      let items := Arta.Blocks.itemsOf block |>.toArray
      for (item, index) in items.zipIdx do
        let item := sourceSentence item
        if item.getKind == sentence.getKind && item.getPos? == sentence.getPos? &&
            item.getTailPos? == sentence.getTailPos? then
          locations := locations.push (items.extract (index + 1) items.size).toList
  unless locations.size == 1 do
    throwError "surface induction: original induction does not occupy one source block slot"
  return locations[0]!

private def sourceDescendant (items : List Syntax) (sentence : Syntax) : Bool := Id.run do
  for item in items do
    for child in item.topDown do
      if child.getKind == sentence.getKind && child.getPos? == sentence.getPos? &&
          child.getTailPos? == sentence.getTailPos? then return true
  return false

private def requireSourceArms (node : LocatedInduction) (expected : Array (Name × Array Name)) :
    TermElabM Unit := do
  unless node.arms.map (fun (name, fields, _) => (name, fields)) == expected do
    throwError "surface induction: case identities or field names differ from the original Case patterns"

private def sourceClause (sentence : Syntax) : Syntax :=
  if sentence.isOfKind ``Arta.strongInductionSentence then sentence[6]
  else if sentence.isOfKind ``Arta.sizeInductionSentence then sentence[10]
  else sentence[7]

private def annotationSourceNames (context : Context) (source : String) (sentence : Syntax)
    (evidence : Option GeneralizationEvidence) : TermElabM (Array Name) := do
  let clause := Arta.optionalArg (sourceClause sentence)
  match clause, evidence with
  | none, none => return #[]
  | some actual, some evidence =>
    let original := actual[3]
    unless original.getPos? == evidence.binding.getPos? && original.getTailPos? == evidence.binding.getTailPos? &&
        (← inductionSourceText source original) == (← inductionSourceText source evidence.binding) do
      throwError "surface induction: evidence is for a different written generalization binding"
    unless evidence.source == source && evidence.telescopeSize == (telescopeValues context.telescope).size do
      throwError "surface induction: generalization evidence has a different original context"
    verifyGeneralization context { evidence with binding := original }
    return (← generalizationAssertions context source original).1
  | _, _ => throwError "surface induction: written generalization and annotation presence differ"

private def validateInductionSource (interface : Interface) (source : String)
    (ancestors : Array ParsedInduction) (node : LocatedInduction) (annotation : ParsedInduction) (actualSource : Syntax) (actualSentences : Array Syntax)
    (judgments : Array CheckedJudgment) : TermElabM Unit := do
  let matching := actualSentences.filter fun sentence =>
    sentence.getPos? == annotation.sentence.getPos? && sentence.getTailPos? == annotation.sentence.getTailPos? &&
      sentence.getKind == annotation.sentence.getKind
  unless matching.size == 1 do throwError "surface induction: annotation lacks its original source sentence"
  let sentence := matching[0]!
  unless (← inductionSourceText source sentence) == (← inductionSourceText source annotation.sentence) do
    throwError "surface induction: induction sentence bytes differ"
  let outer ← checkedAt judgments node.path
  let context := { readingContext interface outer.telescope with signature := outer.signature }
  let target := sourceBare (if sentence.isOfKind ``Arta.strongInductionSentence then sentence[5]
    else if sentence.isOfKind ``Arta.sizeInductionSentence then sentence[9] else sentence[4])
  let directStrong ← if sentence.isOfKind ``Arta.strongInductionSentence && target.isIdent then do
      if let some declaration := context.telescope.findFromUserName? target.getId then
        if declaration.isLet then pure false
        else context.defeq declaration.type (mkConst ``Nat) |>.run' {}
      else pure false
    else pure false
  let expression := sentence.isOfKind ``Arta.sizeInductionSentence ||
    (sentence.isOfKind ``Arta.strongInductionSentence && !directStrong)
  if expression then
    unless node.path.size ≥ 3 && node.path.extract (node.path.size - 3) node.path.size == #[1, 0, 0] do
      throwError "surface induction: expression induction lacks its equality bridge"
    let rootPath := node.path.extract 0 (node.path.size - 3)
    let original ← checkedAt judgments rootPath
    unless original.rule == "Suffices" &&
        (← checkedAt judgments (rootPath.push 1)).rule == "Let" &&
        (← checkedAt judgments (rootPath ++ #[1, 0])).rule == "Suppose" do
      throwError "surface induction: expression bridge has different binders"
    let before := { readingContext interface original.telescope with signature := original.signature }
    let (writtenName, term) := if sentence.isOfKind ``Arta.sizeInductionSentence then
        (Arta.sizeName? sentence |>.map Syntax.getId, target)
      else if target.isOfKind `«term_=_» && target[0].isIdent then
        (some target[0].getId, target[2]) else (none, target)
    let input := readingContext interface original.telescope
    let value ← if sentence.isOfKind ``Arta.sizeInductionSentence then do
        let computation ← readSizeComputation before source sentence[9] (some input.signature)
        unless computation.roots.toList.all annotation.computationRoots.contains &&
            annotation.computationRoots.toList.all computation.roots.contains do
          throwError "surface induction: computation permissions differ from the original size expression"
        pure computation.value
      else do
        let some record := original.inductionSubject
          | throwError "surface induction: missing checked reading of the written subject"
        let text ← inductionSourceText source term
        input.readWritten (.text text) (some (mkConst ``Nat)) |>.run' {
          readingInstances := some #[record], universeParams := universeParameters original.telescope original.goal}
    let values := telescopeValues outer.telescope
    let prefixSize := (telescopeValues original.telescope).size
    unless values.size == prefixSize + 2 && node.targets.size == 1 do
      throwError "surface induction: expression bridge has a different telescope"
    let variableValue := values[prefixSize]!
    let equation := outer.telescope.get! values[prefixSize + 1]!.fvarId!
    let declaration := outer.telescope.get! variableValue.fvarId!
    -- Replay consumption by the identity of the eliminated variable. A new
    -- branch field with the same name is a different binder and remains visible.
    let mut consumed : FVarIdSet := {}
    for ancestor in ancestors do
      let atCases ← checkedAt judgments ancestor.path
      for name in ancestor.targets do
        if let some d := atCases.telescope.findFromUserName? name then
          consumed := consumed.insert d.fvarId
    let names := original.telescope.foldl (init := ({} : NameSet)) fun scope d =>
      if consumed.contains d.fvarId then scope else scope.insert d.userName
    let valueName ← inductionValueName original.telescope names writtenName
    unless declaration.userName == node.targets[0]! && declaration.userName == valueName &&
        equation.userName == inductionEquationName original.telescope writtenName do
      throwError "surface induction: expression value or equation has a different source name"
    let expected ← withReadingTelescope outer.telescope <| mkEq variableValue value
    unless (← context.defeq expected equation.type |>.run' {}) &&
        (← context.defeq outer.goal original.goal |>.run' {}) do
      throwError "surface induction: expression bridge differs from the original expression or goal"
    let written ← annotationSourceNames input source sentence annotation.annotation
    let inferred ← inferredInductionGeneralization before value
    unless node.generalized == inferred ++ written.filter (!inferred.contains ·) do
      throwError "surface induction: expression generalized variables differ from the written and inferred list"
    requireSourceArms node #[(`ind, #[node.targets[0]!, `ih])]
    unless node.eliminator == ``Nat.strongRecOn do
      throwError "surface induction: expression induction has a different imported strong principle"
  else
    let input := readingContext interface outer.telescope
    let written ← annotationSourceNames input source sentence annotation.annotation
    unless node.generalized == written do
      throwError "surface induction: generalized variables differ from the written list"
    if sentence.isOfKind ``Arta.strongInductionSentence then
      unless target.isIdent && node.targets == #[target.getId] && node.eliminator == ``Nat.strongRecOn do
        throwError "surface induction: strong induction target or principle differs from the source"
      requireSourceArms node #[(`ind, #[target.getId, `ih])]
    else if sentence.isOfKind ``Arta.inductionSentence then
      let writtenTargets := #[target] ++ Arta.furtherTargetsOf sentence |>.map sourceBare
      unless writtenTargets.all Syntax.isIdent do
        throwError "surface induction: structural targets must be written variables"
      let targetNames := writtenTargets.map Syntax.getId
      let targets ← targetNames.mapM fun name => do
        let some declaration := context.telescope.findFromUserName? name
          | throwError "surface induction: written target is absent from the checked context"
        return declaration.toExpr
      let principle ← withReadingTelescope context.telescope <|
        readInductionPrinciple interface sentence[6] targets
      unless principle == node.eliminator do
        throwError "surface induction: principle differs from the written or imported default principle"
      let descriptor ← frozenInductionDescriptor interface principle
      if principle == ``Nat.recAux || principle == ``Nat.rec then
        let following ← originalInductionFollowing actualSource sentence
        let plan ← readInduction (sentence.setArg 7 (mkNullNode #[])) following (some principle)
        requireSourceArms node (plan.arms.map fun arm => (arm.caseName, arm.binders))
      let specialized ← specializeInduction context descriptor targetNames outer.goal
      unless principle == ``Nat.recAux || principle == ``Nat.rec do
        let following ← originalInductionFollowing actualSource sentence
        let arms ← readGenericInductionArms context descriptor specialized.targets node.generalized
          specialized.parameters following outer.goal source
        requireSourceArms node (arms.map fun item => (item.arm.caseName, item.arm.binders))
      unless node.targets == specialized.targets && node.parameters.size == specialized.parameters.size do
        throwError "surface induction: targets or parameter count differ from the source"
      for (actual, expected) in node.parameters.zip specialized.parameters do
        let actual ← context.readWritten actual (formulaRoot := some false) |>.run' {}
        let expected ← context.readWritten expected (formulaRoot := some false) |>.run' {}
        unless ← context.defeq actual expected |>.run' {} do
          throwError "surface induction: parameter differs from target types and the goal's call"

/-- The independent derivation determines telescope positions and minor order.
A normalized occurrence of at least one actual schema hypothesis is required. -/
def validateInductionSurface (interface : Interface) (source : String) (proof : Proof)
    (metadata : Array ParsedInduction) (judgments : Array CheckedJudgment)
    (forbidden : Signature) (actualSource : Syntax) (actualSentences : Array Syntax) : TermElabM Unit := do
  checkInductionPermissions interface metadata forbidden
  let nodes := locateInductions #[] proof
  unless nodes.size == metadata.size do
    throwError "surface induction: translated nodes and source annotations differ"
  let mut validated : Array ParsedInduction := #[]
  for (node, annotation) in nodes.zip metadata do
    unless node.path == annotation.path && node.targets == annotation.targets &&
        node.eliminator == annotation.eliminator do
      throwError "surface induction: annotation is attached to a different Cases node"
    let descriptor ← frozenInductionDescriptor interface node.eliminator
    unless node.arms.map (·.1) == descriptor.declaration.cases.map (·.1) do
      throwError "surface induction: arms are not in the imported principle's minor order"
    let outer ← checkedAt judgments node.path
    unless outer.rule == "Cases" do throwError "surface induction: annotation lacks checked Cases"
    let context := { readingContext interface outer.telescope with signature := outer.signature }
    let ancestors := validated.filter fun previous =>
      previous.path.size < node.path.size && node.path.extract 0 previous.path.size == previous.path
    for ancestor in ancestors do
      let following ← originalInductionFollowing actualSource ancestor.sentence
      unless sourceDescendant following annotation.sentence do
        throwError "surface induction: translated induction ancestor is not an original source ancestor"
    validateInductionSource interface source ancestors node annotation actualSource actualSentences judgments
    validated := validated.push annotation
    let mut used := false
    for (arm, index) in node.arms.zipIdx do
      let some minorIndex := descriptor.declaration.cases.findIdx? (·.1 == arm.1)
        | throwError "surface induction: case is not declared by the imported principle"
      let computed ← inductionCaseContext context descriptor.declaration node.targets node.generalized
        node.parameters minorIndex arm.2.1 outer.goal
      let branch ← checkedAt judgments (node.path.push (index + 1))
      let before := outer.telescope.foldl (init := 0) fun count _ => count + 1
      let actual := telescopeValues branch.telescope
      for field in computed.hypothesisIndices do
        let some hypothesis := actual[before + field]?
          | throwError "surface induction: checked branch lacks its declared hypothesis field"
        let declaration := branch.telescope.get! hypothesis.fvarId!
        unless declaration.userName == arm.2.1[field]! do
          throwError "surface induction: checked hypothesis occupies a different field"
        let (usedLocals, _) ← withLCtx branch.telescope #[] <|
          surfaceOccurrences (checkedEliminators judgments) branch.value
        if usedLocals.contains hypothesis.fvarId! then used := true
    unless used do
      throwError "surface induction: no induction hypothesis used after normalization at {node.path}"

end ArtaCore.Input.Parser
