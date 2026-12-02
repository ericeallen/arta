import ArtaReader.Claims

/-! Read the alignment of a displayed relation in the environment whose
notation parsed the chain. Used by the CLI and the theorem reader. -/
namespace ArtaCli
open Lean

/-- The column of the first atom in `stx`, such as a relation. -/
partial def firstAtomColumn (fileMap : FileMap) (stx : Syntax) : Option Nat :=
  if stx.isAtom then stx.getPos?.map (fileMap.toPosition · |>.column)
  else stx.getArgs.findSome? (firstAtomColumn fileMap)

/-- The written infix token of the relation being continued. Parentheses and
type ascriptions preserve the relation they enclose. -/
private partial def chainRelationToken? (env : Environment) (stx : Syntax) : Option Syntax :=
  if Arta.isChainRelationIn env stx then some stx[1]
  else if stx.isOfKind ``Lean.Parser.Term.paren || stx.isOfKind ``Lean.Parser.Term.typeAscription
    then chainRelationToken? env stx[1]
  else none

inductive ChainAlignmentProblem where
  | missingInfix (line : Nat)
  | misalignedLink (line : Nat)
  deriving Inhabited

def ChainAlignmentProblem.line : ChainAlignmentProblem → Nat
  | .missingInfix n | .misalignedLink n => n

def ChainAlignmentProblem.message : ChainAlignmentProblem → String
  | .missingInfix _ => "a chain's first link writes its relation as an infix symbol"
  | .misalignedLink _ => "this link's relation is not aligned with the relation in the chain's first line"

/-- A displayed chain aligns each continuation under its first written relation.
A quantified chain aligns under its body's relation. Each consequence starts its own chain. -/
partial def chainAlignmentProblems (env : Environment) (fileMap : FileMap) (stx : Syntax) :
    Array ChainAlignmentProblem := Id.run do
  if stx.getKind == `Arta.consequence then
    return chainAlignmentProblems env fileMap (Arta.consequenceChain stx [])
  if stx.getKind != `Arta.claimChain then
    return stx.getArgs.flatMap (chainAlignmentProblems env fileMap)
  let consequences := (Arta.consequencesOf stx).toArray.flatMap (chainAlignmentProblems env fileMap)
  if let some (_, inner) := Arta.forallChain? env stx then
    return chainAlignmentProblems env fileMap inner ++ consequences
  let shape := Arta.regroupChainShape env stx
  let first := shape[0][0]
  let steps := shape[1].getArgs
  if steps.isEmpty then return consequences
  let some token := chainRelationToken? env first
    | return #[.missingInfix (fileMap.toPosition (first.getPos?.getD 0)).line] ++ consequences
  let column := firstAtomColumn fileMap token
  let misaligned := steps.filter (fun step => firstAtomColumn fileMap step != column)
  return misaligned.filterMap (fun step =>
    step.getPos?.map (fun pos => .misalignedLink (fileMap.toPosition pos).line)) ++ consequences

end ArtaCli
