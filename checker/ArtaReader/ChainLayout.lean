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

/-- A chain as a page displays it: the claim it begins with, the relation in that claim that the links
stand under, if the claim writes one as an infix token, and the links. -/
structure ChainHead where
  claim : Syntax
  relation? : Option Syntax
  links : Array Syntax

/-- The chains in `stx` that have links, in order. A quantified chain stands under its body's relation.
Each consequence starts its own chain. -/
partial def chainHeads (env : Environment) (stx : Syntax) : Array ChainHead :=
  if stx.getKind == `Arta.consequence then chainHeads env (Arta.consequenceChain stx [])
  else if stx.getKind != `Arta.claimChain then stx.getArgs.flatMap (chainHeads env)
  else if let some (_, inner) := Arta.forallChain? env stx then chainHeads env inner
  else
    let shape := Arta.regroupChainShape env stx
    let claim := shape[0][0]
    let links := shape[1].getArgs
    let chain := if links.isEmpty then #[] else #[{ claim, relation? := chainRelationToken? env claim, links }]
    chain ++ (Arta.consequencesOf stx).toArray.flatMap (chainHeads env)

/-- A displayed chain aligns each continuation under its first written relation. -/
def chainAlignmentProblems (env : Environment) (fileMap : FileMap) (stx : Syntax) :
    Array ChainAlignmentProblem :=
  (chainHeads env stx).flatMap fun chain => match chain.relation? with
    | none => #[.missingInfix (fileMap.toPosition (chain.claim.getPos?.getD 0)).line]
    | some relation =>
      let column := firstAtomColumn fileMap relation
      let misaligned := chain.links.filter (firstAtomColumn fileMap · != column)
      misaligned.filterMap (·.getPos?.map fun pos => .misalignedLink (fileMap.toPosition pos).line)

end ArtaCli
