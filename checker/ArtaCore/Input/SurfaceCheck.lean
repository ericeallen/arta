import ArtaCore.Checker
import ArtaReader.Assertions

/-!
Normalized occurrence checks for the parser subset. This module does no search and unfolds no constants.
Induction copies preserve each fact's argument or heading provenance.
For the supported Nat.rec, Nat.recAux and Nat.strongRecOn principles, V4
requires some arm to use a checked induction hypothesis after normalization.
For a label or a quotation in a reason, the core supplies the identity of the
fact it resolved. This check tests its occurrence in the normalized proof.
-/
namespace ArtaCore.Input
open Lean Meta Elab Term

/-- Remove unused source claims innermost first, then contract head beta/zeta
redexes top down. The resulting term is for inspection, never kernel checking. -/
def surfaceNormalized (term : Expr) (declared : NameSet := {}) : TermElabM Expr := do
  let term ← Core.transform term (post := fun part => do
    if let some rest := Arta.unusedCutRest? part then return .done rest
    match part with
    | .letE _ _ _ body _ =>
      unless body.hasLooseBVar 0 do return .done (body.lowerLooseBVars 1 1)
    | _ => pure ()
    if part.isAppOfArity ``ArtaCore.Rule.note 4 then
      if let .lam _ _ body _ := part.appArg!.consumeMData then
        unless body.hasLooseBVar 0 do return .done (body.lowerLooseBVars 1 1)
    return .done part)
  let term ← Core.transform term (pre := fun part => do
    if part.isHeadBetaTarget (useZeta := true) then
      return .visit (part.getAppFn.betaRev part.getAppRevArgs (useZeta := true))
    return .continue)
  -- Declaration-derived primitive-recursors and authenticated branch copies
  -- use today's inspection functions; these functions never invoke an oracle.
  Arta.dependencyView term declared

def surfaceOccurrences (declared : NameSet) (term : Expr) : TermElabM (FVarIdSet × NameSet) := do
  let mut pending := #[← surfaceNormalized term declared]
  let mut seen : Array Expr := #[]
  let mut locals : FVarIdSet := {}
  let mut names : NameSet := {}
  while !pending.isEmpty do
    let view := pending.back!
    pending := pending.pop
    unless seen.contains view do
      seen := seen.push view
      locals := locals.union (freeVars view)
      names := names.union (constants view)
      for rebound in ← Arta.reboundCitationViews view do
        let rebound ← surfaceNormalized rebound declared
        unless seen.contains rebound do pending := pending.push rebound
  return (locals, names)

/-- Only heads of independently checked Cases judgments may discard generalized arguments. -/
def checkedEliminators (judgments : Array CheckedJudgment) : NameSet :=
  judgments.foldl (init := {}) fun names entry =>
    if entry.rule == "Cases" then
      (entry.value.getAppFn.constName?.map names.insert).getD names
    else names

private def ruleName (proof : Proof) : String := proof.ruleName

private def judgmentAt (judgments : Array CheckedJudgment) (path : Array Nat)
    (rule : String) : TermElabM CheckedJudgment := do
  let entries := judgments.filter (fun entry => entry.path == path && entry.rule == rule)
  unless entries.size == 1 do
    throwError "surface check: expected one {rule} judgment at {path}, got {entries.size}"
  let some entry := entries[0]?
    | throwError "surface check: missing {rule} judgment at {path}"
  return entry

private def requireBinder (declared : NameSet) (entry : CheckedJudgment) (name : Name) : TermElabM Unit := do
  let some binder := entry.telescope.findFromUserName? name
    | throwError "surface check: absent binder {name} at {entry.path}"
  let (locals, _) ← withLCtx entry.telescope #[] (surfaceOccurrences declared entry.value)
  unless locals.contains binder.fvarId do
    throwError "surface check: {name} unused after normalization at {entry.path}"

/-- The latest fact of a judgment's telescope, which `this` names: the last hypothesis that is
neither a definition nor a definition's equation, whether the text named it or not (a heading's
unnamed supposition, the membership `Let x ∈ S` supposes), with its position. -/
private def latestFact? (entry : CheckedJudgment) : TermElabM (Option (Nat × LocalDecl)) :=
  withLCtx entry.telescope #[] do
    let mut found := none
    for (d, index) in (entry.telescope.foldl (init := #[]) fun ds d => ds.push d).zipIdx do
      if !d.isLet && !entry.equationMarks.any (·.1 == d.fvarId) && (← isProp d.type) then
        found := some (index, d)
    return found

/-- A sentence whose reason cites the latest fact past definitions made since it must
mention each such definition's variable in what it states, `readings`: the definition's local
occurs free in one of them. The latest fact and the definitions are the telescope's, not the
names the text wrote, and a variable bound inside a formula is not the definition's. -/
private def requireThisMentions (entry : CheckedJudgment) (reason : Reason) (readings : Array Expr) :
    TermElabM Unit := do
  let citesThis := match reason.facts with
    | .only references => references.any fun | .this => true | _ => false
    | .all => false
  unless citesThis do return
  let some (start, _) ← latestFact? entry | return
  let mut mentioned : FVarIdSet := {}
  for reading in readings do mentioned := mentioned.union (freeVars (← instantiateMVars reading))
  let declarations := entry.telescope.foldl (init := #[]) fun ds d => ds.push d
  for d in declarations.extract (start + 1) declarations.size do
    if d.isLet && !mentioned.contains d.fvarId then
      throwError "surface check: a sentence that speaks of the latest fact past the definition of \
        {d.userName} must mention {d.userName}, at {entry.path}"

/-- V4 classifies a written claim using the checked obligation and verifies
that the continuation uses the claim or a fact it restates. -/
private def checkedRestatementMark (declared : NameSet) (obligation continuation : CheckedJudgment)
    (name : Name) (justification : Justification) : TermElabM Bool := do
  let some binder := continuation.telescope.findFromUserName? name
    | throwError "surface check: absent binder {name} at {continuation.path}"
  let restated ← restatedFacts obligation.telescope obligation.goal justification obligation.value
  let (locals, _) ← withLCtx continuation.telescope #[] (surfaceOccurrences declared continuation.value)
  if !restated.isEmpty then
    unless locals.contains binder.fvarId || restated.any locals.contains do
      throwError "surface check: the restating claim {name} and the fact it restates are unused \
        after normalization at {continuation.path}"
  else
    unless locals.contains binder.fvarId do
      throwError "surface check: the claim {name} restates no fact as read, and is unused after \
        normalization at {continuation.path}"
  return !restated.isEmpty

private def telescopeIds (context : Telescope) : FVarIdSet :=
  context.foldl (init := {}) fun ids declaration => ids.insert declaration.fvarId

/-- Recompute Cases' ordered dependency closure from its checked telescope.
Only checked branch declarations at the corresponding positions inherit origin;
matching a user name by itself never authenticates a copy. -/
private def branchExclusions (excluded : FVarIdSet) (outer branch : CheckedJudgment)
    (targets generalized binders : Array Name) : TermElabM FVarIdSet := do
  let mut needed : FVarIdSet := {}
  let mut targetIds : FVarIdSet := {}
  let mut generalizedIds : FVarIdSet := {}
  for name in targets ++ generalized do
    let some declaration := outer.telescope.findFromUserName? name
      | throwError "surface check: missing checked Cases variable {name}"
    needed := needed.insert declaration.fvarId
    if targets.contains name then targetIds := targetIds.insert declaration.fvarId
    else generalizedIds := generalizedIds.insert declaration.fvarId
  let mut dependents : Array LocalDecl := #[]
  for declaration in outer.telescope do
    let dependencies := (freeVars declaration.type).union
      (declaration.value?.map freeVars |>.getD {})
    if !targetIds.contains declaration.fvarId &&
        (generalizedIds.contains declaration.fvarId || dependencies.toList.any needed.contains) then
      dependents := dependents.push declaration
      needed := needed.insert declaration.fvarId
  let before := outer.telescope.foldl (init := #[]) fun entries declaration => entries.push declaration
  let after := branch.telescope.foldl (init := #[]) fun entries declaration => entries.push declaration
  unless after.size == before.size + binders.size + dependents.size &&
      (before.zip (after.extract 0 before.size)).all (fun (a, b) => a.fvarId == b.fvarId) do
    throwError "surface check: checked Cases branch has an unexpected telescope layout at {branch.path}"
  for (binder, index) in binders.zipIdx do
    unless after[before.size + index]!.userName == binder do
      throwError "surface check: checked Cases constructor binder differs at {branch.path}"
  let mut result := excluded
  for (original, index) in dependents.zipIdx do
    let copy := after[before.size + binders.size + index]!
    unless copy.userName == original.userName && copy.isLet == original.isLet do
      throwError "surface check: checked Cases dependent copy differs at {branch.path}"
    if excluded.contains original.fvarId then result := result.insert copy.fvarId
  return result

/-- Identify the hypothesis by its checked recursor field position. Looking
up the spelling `ih` could instead select a copied outer fact with that name. -/
private def usesNaturalInductionHypothesis (declared : NameSet) (outer branch : CheckedJudgment)
    (binders : Array Name) : TermElabM Bool := do
  unless binders.size == 2 do
    throwError "surface check: natural-number induction has an unexpected minor"
  let before := outer.telescope.foldl (init := 0) fun count _ => count + 1
  let declarations := branch.telescope.foldl (init := #[]) fun entries d => entries.push d
  let some hypothesis := declarations[before + 1]?
    | throwError "surface check: checked induction hypothesis is missing"
  unless hypothesis.userName == binders[1]! do
    throwError "surface check: checked induction hypothesis field differs"
  let (locals, _) ← withLCtx branch.telescope #[] (surfaceOccurrences declared branch.value)
  return locals.contains hypothesis.fvarId

private def checkReason (declared : NameSet) (equations : Array (Name × Array Name)) (excluded : FVarIdSet) (entry : CheckedJudgment)
    (reason : Reason) : TermElabM Unit := withLCtx entry.telescope #[] do
  let (locals, usedConstants) ← surfaceOccurrences declared entry.value
  if let .only references := reason.facts then
    unless references.size == entry.citedFacts.size do
      throwError "surface check: checked citation count differs at {entry.path}"
    for (reference, id) in references.zip entry.citedFacts do
      match reference with
      | .telescopeFact index =>
        let some fact := entry.telescope.getAt? index
          | throwError "surface check: absent contradiction witness"
        unless locals.contains fact.fvarId do throwError "surface check: unused contradiction witness"
      | .label _ | .formula _ =>
        let some fact := entry.telescope.find? id
          | throwError "surface check: cited fact absent at {entry.path}"
        unless locals.contains id do
          throwError "surface check: cited fact {fact.userName} absent after normalization at {entry.path}"
      | .this =>
        let last ← entry.telescope.foldlM (init := none) fun found d => do
          if !d.isLet && !entry.equationMarks.any (·.1 == d.fvarId) && (← isProp d.type) then
            return some d.fvarId
          return found
        unless last.any locals.contains do
          throwError "surface check: this is absent after normalization at {entry.path}"
  if let .only names := reason.results then
    for name in names do
      if let some definition := entry.telescope.findFromUserName? name then
        let marked := entry.equationMarks.any fun (fact, owner) =>
          owner == definition.fvarId && locals.contains fact
        unless definition.isLet && (locals.contains definition.fvarId || marked) do
          throwError "surface check: cited definition absent after normalization at {entry.path}"
      else
        let equationUsed := equations.any fun (owner, members) =>
          owner == name && members.any usedConstants.contains
        unless usedConstants.contains name || equationUsed do
          throwError "surface check: cited result {name} absent after normalization at {entry.path}"
  if reason.hence then
    let mut hasArgumentFact := false
    for declaration in entry.telescope do
      if !declaration.isLet && !excluded.contains declaration.fvarId &&
          locals.contains declaration.fvarId && (← isProp declaration.type) then
        hasArgumentFact := true
    unless hasArgumentFact do
      throwError "surface check: Hence has no normalized fact of the argument at {entry.path}"

/-- S7's two surface premises of a supposition for a contradiction, checked on the
elaborated derivation: the goal after the supposition is `False`, and its label
occurs in the term of what follows by the normalized-use test that claims have. -/
private def requireContradiction (declared : NameSet) (judgments : Array CheckedJudgment) (path : Array Nat)
    (label : Name) (rest : Proof) : TermElabM Unit := do
  let continuation ← judgmentAt judgments (path.push 0) (ruleName rest)
  unless continuation.goal.consumeMData.isConstOf ``False do
    throwError "surface check: a supposition for a contradiction must leave the goal False, \
      not {continuation.goal}, at {path}"
  let some binder := continuation.telescope.findFromUserName? label
    | throwError "surface check: absent supposition {label} at {path}"
  let (locals, _) ← withLCtx continuation.telescope #[] (surfaceOccurrences declared continuation.value)
  unless locals.contains binder.fvarId do
    throwError "surface check: the supposition for a contradiction {label} is unused after \
      normalization at {path}"

mutual
private partial def validateNode (declared : NameSet) (equations : Array (Name × Array Name)) (excluded : FVarIdSet) (judgments : Array CheckedJudgment)
    (contradictions variablesAlone : Array (Array Nat)) (restatements : Array (Name × Reference))
    (path : Array Nat) (proof : Proof) : TermElabM Proof := do
  let checked ← judgmentAt judgments path (ruleName proof)
  let child := fun (index : Nat) (body : Proof) (baseline : FVarIdSet) =>
    validateNode declared equations baseline judgments contradictions variablesAlone restatements (path.push index) body
  let obligation := validateObligation declared equations excluded judgments contradictions variablesAlone
    restatements (path.push 0)
  let binderDomain (written : Written) (name : Name) (continuation : CheckedJudgment) := do
    unless written matches .goalBinderDomain do return written
    let some d := continuation.telescope.findFromUserName? name
      | throwError "surface check: missing domain of {name} at {path}"
    return .supplied (d.type.abstract checked.telescope.getFVars)
  match proof with
  | .have remark reason name formula justification rest =>
    let witness ← obligation reason justification formula.isChainFormula
    let continuation ← judgmentAt judgments (path.push 1) (ruleName rest)
    let authored := formula matches .authoredClaim _
    let mark ← if authored || (remark && restatements.any (·.1 == name)) then do
        let rule := match justification with | .block _ => "O-Block" | _ => "O-Just"
        let first ← judgmentAt judgments (path.push 0) rule
        checkedRestatementMark declared first continuation name justification
      else do
        unless remark do requireBinder declared continuation name
        pure remark
    let stated := match formula with | .authoredClaim value => value | _ => formula
    return .have mark reason name stated witness (← child 1 rest excluded)
  | .show reason (.authoredClaim .contradictionGoal) _ =>
    let some selection := checked.contradiction | throwError "missing checked contradiction witness at {path}"
    let witness ← ofExcept <| Surface.contradictionWitness checked.telescope reason selection
    return .show reason .contradictionGoal (← obligation reason witness false)
  | .show reason formula justification =>
    let stated := if formula matches .currentGoal then
      Written.supplied (checked.goal.abstract checked.telescope.getFVars) else formula
    return .show reason stated (← obligation reason justification formula.isChainFormula)
  | .suffices reason formula justification rest =>
    let formula := match formula with
      | .doubleNegatedGoal => Written.supplied ((mkNot (mkNot checked.goal)).abstract checked.telescope.getFVars)
      | explicit => explicit
    return .suffices reason formula (← obligation reason justification false) (← child 1 rest excluded)
  | .let name type rest =>
    let continuation ← judgmentAt judgments (path.push 0) (ruleName rest)
    -- An authored variable alone ends an argument. Generated induction and paired binders do not.
    let baseline := if variablesAlone.contains path then telescopeIds continuation.telescope else excluded
    return .let name (← binderDomain type name continuation) (← child 0 rest baseline)
  | .suppose label formula rest =>
    if contradictions.contains path then requireContradiction declared judgments path label rest
    let continuation ← judgmentAt judgments (path.push 0) (ruleName rest)
    return .suppose label (← binderDomain formula label continuation) (← child 0 rest excluded)
  | .letDef name value rest => return .letDef name value (← child 0 rest excluded)
  | .take value rest =>
    let witness := match value with | .namedWitness _ source => Written.text source | other => other
    return .take witness (← child 0 rest excluded)
  | .choose reason name type label formula justification rest =>
    let witness ← obligation reason justification false
    let continuation ← judgmentAt judgments (path.push 1) (ruleName rest)
    requireBinder declared continuation label
    return .choose reason name type label formula witness (← child 1 rest excluded)
  | .split parts =>
    return .split (← parts.zipIdx.mapM fun ((name, body), index) => do
      return (name, ← child index body excluded))
  | .cases targets eliminator parameters side arms | .casesFor targets _ eliminator parameters side arms =>
    let generalized := match proof with | .casesFor _ names .. => names | _ => #[]
    let outer ← judgmentAt judgments path "Cases"
    let naturalInduction := !targets.isEmpty &&
      #[``Nat.rec, ``Nat.recAux, ``Nat.strongRecOn].contains eliminator
    let mut inductionUsed := false
    let side ← side.mapM fun (reason, witness) => do return (reason, ← obligation reason witness false)
    let mut checkedArms := #[]
    for index in [:arms.size] do
      let (caseName, binders, body) := arms[index]!
      let branch ← judgmentAt judgments (path.push (index + 1)) (ruleName body)
      -- Case suppositions must be used individually. V4 requires an induction
      -- hypothesis in at least one arm, rather than in every arm.
      if targets.isEmpty then
        for binder in binders do requireBinder declared branch binder
      let baseline ← branchExclusions excluded outer branch targets generalized binders
      if naturalInduction &&
          ((eliminator == ``Nat.strongRecOn && caseName == `ind) || caseName == `succ) then
        inductionUsed := inductionUsed || (← usesNaturalInductionHypothesis declared outer branch binders)
      checkedArms := checkedArms.push (caseName, binders, ← child (index + 1) body baseline)
    if naturalInduction && !inductionUsed then
      throwError "surface check: no induction hypothesis used after normalization at {path}"
    return match proof with
      | .cases .. => .cases targets eliminator parameters side checkedArms
      | _ => .casesFor targets generalized eliminator parameters side checkedArms

private partial def validateObligation (declared : NameSet) (equations : Array (Name × Array Name)) (excluded : FVarIdSet)
    (judgments : Array CheckedJudgment) (contradictions variablesAlone : Array (Array Nat))
    (restatements : Array (Name × Reference)) (path : Array Nat)
    (reason : Reason) (justification : Justification) (chain : Bool) : TermElabM Justification := do
  let rule := match justification with | .block _ => "O-Block" | _ => "O-Just"
  let entry ← judgmentAt judgments path rule
  checkReason declared equations excluded entry reason
  -- What the sentence states: its formula as read, and for a chain each link's too.
  let links := if chain then
      (judgments.filter fun j => j.path.size > path.size && j.path.extract 0 path.size == path).map (·.goal)
    else #[]
  requireThisMentions entry reason (#[entry.goal] ++ links)
  if let .block body := justification then
    return .block (← validateNode declared equations excluded judgments contradictions variablesAlone restatements path body)
  return justification
end

/-- Verify the surface premises and return the concrete proof they select.
The judgments must come from this tree with its recorded readings. -/
def checkedSurfaceProof (proof : Proof)
    (judgments : Array CheckedJudgment) (contradictions : Array (Array Nat) := #[])
    (equations : Array (Name × Array Name) := #[])
    (variablesAlone : Array (Array Nat) := #[]) (restatements : Array (Name × Reference) := #[]) :
    TermElabM Proof := do
  -- Every recorded supposition for a contradiction must be a Suppose node of this tree.
  for path in contradictions do
    let _ ← judgmentAt judgments path "Suppose"
  for path in variablesAlone do
    let _ ← judgmentAt judgments path "Let"
  -- The heading's variables do not end the argument; its hypotheses count.
  validateNode (checkedEliminators judgments) equations {} judgments contradictions variablesAlone restatements #[] proof

/-- Check the surface premises of a supplied derivation. -/
def validateSurface (_initialCtx : Telescope) (proof : Proof)
    (judgments : Array CheckedJudgment) (contradictions : Array (Array Nat) := #[])
    (equations : Array (Name × Array Name) := #[])
    (variablesAlone : Array (Array Nat) := #[]) (restatements : Array (Name × Reference) := #[]) :
    TermElabM Unit := do
  discard <| checkedSurfaceProof proof judgments contradictions equations variablesAlone restatements

end ArtaCore.Input
