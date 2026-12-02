import ArtaCore.Input.Grammar
import ArtaCore.Syntax

/-! The natural-number fragment of . The surface
reader computes constructor names and field names from the written cases;
the core checks the recursor, its motive, dependency closure and each arm.
No proof search or extra assumption is introduced by a generalizing clause.

This syntax-only helper handles bare-name natural-number induction. The
telescope-aware reader in Parser also handles expression and size induction
and checks stated generalization types and known-fact conditions. Other
principles require a checked imported descriptor and contextual case mapping. -/
namespace ArtaCore.Input.Parser
open Lean Elab Term

structure InductionArm where
  caseName : Name
  binders : Array Name
  hypotheses : Array Name := #[]
  sentences : List Syntax

structure InductionPlan where
  target : Name
  generalized : Array Name
  eliminator : Name
  arms : Array InductionArm

/-- Imported library declarations, fixed before any proof is read. -/
def inductionEliminators : Array Eliminator := #[
  { name := ``Nat.recAux, cases := #[(`zero, 0), (`succ, 2)],
    positions := #[0, 1, 2, 3], hasMajor := false, scopesHypotheses := true },
  { name := ``Nat.rec, cases := #[(`zero, 0), (`succ, 2)],
    positions := #[0, 1, 2, 3], hasMajor := false, scopesHypotheses := true },
  { name := ``Nat.strongRecOn, cases := #[(`ind, 2)],
    positions := #[0, 2, 1], hasMajor := false, scopesHypotheses := true }]

private def refuse {α : Type} (node : Syntax) (message : String) : TermElabM α :=
  throwError "pilot induction: {message}; syntax kind {node.getKind} at byte {(node.getPos?.getD 0).byteIdx}"

private partial def unparen (node : Syntax) : Syntax :=
  if node.isOfKind ``Lean.Parser.Term.paren then unparen node[1] else node

private def readGeneralization (target : Name) (slot : Syntax) : TermElabM (Array Name) := do
  let some clause := Arta.optionalArg slot | return #[]
  let binding := clause[3]
  if (Arta.Binders.suchThat? binding).isSome then
    refuse binding "a stated generalization condition requires a telescope-aware surface premise"
  let mut names := #[]
  for group in Arta.Binders.groupsOf binding do
    match group.domain with
    | .none => pure ()
    | _ => refuse group.ref "an annotated generalization requires a telescope-aware surface premise"
    for name in group.names do
      if name.getId == target then refuse name "generalization repeats the induction target"
      if names.contains name.getId then refuse name "generalization repeats a variable"
      names := names.push name.getId
  return names

private def structuralArm (arm : Syntax) : TermElabM InductionArm := do
  unless arm[1].getNumArgs == 0 && arm[2][1].getNumArgs == 0 &&
      arm[2][2].getNumArgs == 0 && arm[3].getNumArgs == 0 do
    refuse arm "case labels, additional patterns and where premises are outside natural-number induction"
  let pattern := unparen (Arta.casePattern arm)
  let sentences := Arta.Blocks.itemsOf arm[4]
  if pattern.isNatLit? == some 0 then
    return { caseName := `zero, binders := #[], sentences }
  unless pattern.isOfKind `«term_+_» && (unparen pattern[0]).isIdent &&
      (unparen pattern[2]).isNatLit? == some 1 do
    refuse pattern "a natural-number induction case must state 0 or n + 1"
  let name := (unparen pattern[0]).getId
  if name == `ih then refuse pattern "the step variable cannot shadow its induction hypothesis"
  return { caseName := `succ, binders := #[name, `ih], hypotheses := #[`ih], sentences }

/-- Translate the written induction and its terminal case blocks. A strong
induction has one implicit arm: its following sentences are that arm's body.
Names in a bare generalizing list are independently checked as variables by
Cases; their dependency closure is computed there, rather than guessed here. -/
def readInduction (node : Syntax) (following : List Syntax) (selected : Option Name := none) :
    TermElabM InductionPlan := do
  let strong := node.isOfKind ``Arta.strongInductionSentence
  unless strong || node.isOfKind ``Arta.inductionSentence do
    refuse node "unsupported induction sentence"
  let targetNode := unparen (if strong then node[5] else node[4])
  unless targetNode.isIdent do
    refuse targetNode "expression and size induction require their computed equality bridge"
  let target := targetNode.getId
  let generalized ← readGeneralization target (if strong then node[6] else node[7])
  if strong then
    if target == `ih then refuse targetNode "the target cannot shadow its induction hypothesis"
    if following.isEmpty then refuse node "strong induction has no proof body"
    return {
      target, generalized, eliminator := ``Nat.strongRecOn
      arms := #[{ caseName := `ind, binders := #[target, `ih], hypotheses := #[`ih],
                  sentences := following }] }
  unless node[5].getNumArgs == 0 do refuse node "induction on several values requires its declared principle"
  let eliminator ← match selected with
    | some name => pure name
    | none => if node[6].getNumArgs != 0 then resolveGlobalConstNoOverload node[6][1] else pure ``Nat.recAux
  unless eliminator == ``Nat.rec || eliminator == ``Nat.recAux do
    refuse node[6] "the named principle is outside the declared natural-number induction fragment"
  unless following.length == 2 && following.all (·.isOfKind ``Arta.caseSentence) do
    refuse node "natural-number induction requires two terminal Case blocks"
  let arms ← following.toArray.mapM structuralArm
  unless (arms.filter (·.caseName == `zero)).size == 1 &&
      (arms.filter (·.caseName == `succ)).size == 1 do
    refuse node "natural-number induction requires one zero case and one successor case"
  -- Core derivation paths follow the principle's minor order. Preserve each
  -- source block's contents while putting the independently named arms in
  -- that same order, even when the author writes the successor case first.
  let arms := arms.filter (·.caseName == `zero) ++ arms.filter (·.caseName == `succ)
  return { target, generalized, eliminator, arms }

end ArtaCore.Input.Parser
