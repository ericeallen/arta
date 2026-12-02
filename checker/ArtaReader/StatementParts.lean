import ArtaReader.Numbering

/-! The parts of a theorem statement, its written labels and descriptors, and
the fields of a proposition-valued structure. These operations use the native
statement and its type. They install no sentence or tactic elaborators. -/
namespace Arta
open Lean Meta

namespace LabelledLists
/-- The words of a label, as written. -/
def itemLabelWords (label : Syntax) : List String :=
  label[1].getArgs.toList.map fun w => if w.isIdent then w.getId.toString else w.getAtomVal

/-- The items of a statement's list, each its label and its formula. -/
def itemsOf (body : Syntax) : Array (Syntax × Syntax) :=
  body[1][0].getSepArgs.map fun item => (item[0], item[1])

/-- Where a labelled conclusion's list stands. -/
def siteOf (body : Syntax) : Numbering.ListSite :=
  match body[0].getOptional? with
  | some head =>
    if head.getKind == `Arta.LabelledLists.iffLeft then .iffRight
    else if head[2].getNumArgs == 2 then .equivalent else .conjunction
  | none => .conjunction

end LabelledLists

namespace ProofParts

/-- Aliases name a premise's identity, not another part. -/
structure Part where
  names : Array String
  proposition : Expr
  deriving Inhabited

/-- The declared parts and their checked introduction function, in declaration order. -/
structure Obligation where
  parts : Array Part
  introduce : Expr

/-- A descriptor list uses the ordinary comma/and separators, outside parentheses. -/
def splitDescriptors (text : String) : Array String := Id.run do
  let mut result := #[]
  let mut start := 0
  let mut depth := 0
  let chars := text.toList.toArray
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    if c == '(' || c == '[' || c == '{' then depth := depth + 1
    if c == ')' || c == ']' || c == '}' then depth := depth - 1
    let andHere := (String.ofList (chars.extract i (i + 5)).toList) == " and "
    if depth == 0 && (c == ',' || andHere) then
      let item := (String.ofList (chars.extract start i).toList).trimAscii.toString
      if !item.isEmpty then result := result.push item
      i := i + (if andHere then 5 else 1)
      start := i
    else i := i + 1
  let last := (String.ofList (chars.extract start chars.size).toList).trimAscii.toString
  if !last.isEmpty then result := result.push (if last.startsWith "and " then last.drop 4 |>.toString else last)
  return result

def descriptors (heading : Syntax) : Array String := splitDescriptors heading[2].getAtomVal

end ProofParts

/-- A proposition that is a structure of at least two propositions, as `Both p q`, as the
conjunction of its fields' statements, with the function building it from a proof of the
conjunction: none if it is not one, or a field's statement mentions an earlier field. -/
def structureAsConjunction? (target : Expr) : MetaM (Option (Expr × Expr)) := do
  let target ← whnfR target
  let some name := target.getAppFn.constName? | return none
  let env ← getEnv
  unless isStructure env name do return none
  let some (.inductInfo info) := env.find? name | return none
  let some (.ctorInfo ctor) := env.find? info.ctors[0]! | return none
  let params := target.getAppArgs.extract 0 info.numParams
  let ctorType ← instantiateForall
    ((ConstantInfo.ctorInfo ctor).instantiateTypeLevelParams target.getAppFn.constLevels!) params
  forallTelescope ctorType fun fields _ => do
    unless fields.size ≥ 2 do return none
    let types ← fields.mapM inferType
    for (t, i) in types.zipIdx do
      unless ← isProp t do return none
      if t.hasAnyFVar (fun f => (fields.extract 0 i).contains (.fvar f)) then return none
    let conjunction := types.pop.foldr (fun t rest => mkAnd t rest) types.back!
    -- The function from the conjunction to the structure, projecting each field's proof.
    let build ← withLocalDeclD `parts conjunction fun c => do
      let mut proofs := #[]
      let mut rest := c
      let mut restType := conjunction
      for i in [:types.size] do
        if i + 1 == types.size then proofs := proofs.push rest
        else
          let some (a, b) := restType.and? | return none
          proofs := proofs.push (mkApp3 (mkConst ``And.left) a b rest)
          rest := mkApp3 (mkConst ``And.right) a b rest
          restType := b
      let built := mkAppN (mkAppN (mkConst ctor.name target.getAppFn.constLevels!) params) proofs
      return some (← mkLambdaFVars #[c] built)
    return build.map (conjunction, ·)

end Arta
