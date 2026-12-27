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

/-- The `(label, formula)` pair of a `statementItem` node (`(a) p`). -/
def statementItemParts? (item : Syntax) : Option (Syntax × Syntax) :=
  if item.isOfKind `Arta.LabelledLists.statementItem && item.getNumArgs ≥ 2 then
    some (item[0], item[1])
  else none

/-- The left-side formula of an `iffLeft` node (`P iff`). -/
def iffLeftFormula? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind `Arta.LabelledLists.iffLeft && stx.getNumArgs ≥ 1 then some stx[0] else none

/-- The items of a statement's list, each its label and its formula. -/
def itemsOf (body : Syntax) : Array (Syntax × Syntax) :=
  body[1][0].getSepArgs.map fun item =>
    (statementItemParts? item).getD (item[0], item[1])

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

/-- The items of the descriptor list `text`, each as the part of `text` it is. A list uses the
ordinary comma/and separators, outside parentheses. -/
def descriptorItems (text : String) : Array Substring.Raw := Id.run do
  let separator := " and "
  let mut items : Array Substring.Raw := #[]
  let mut depth := 0
  let mut start : String.Pos.Raw := 0
  let mut pos := start
  while pos < text.rawEndPos do
    let c := String.Pos.Raw.get text pos
    if c == '(' || c == '[' || c == '{' then depth := depth + 1
    if c == ')' || c == ']' || c == '}' then depth := depth - 1
    let andHere := String.Pos.Raw.substrEq text pos separator 0 separator.utf8ByteSize
    if depth == 0 && (c == ',' || andHere) then
      items := items.push { str := text, startPos := start, stopPos := pos }
      start := if andHere then ⟨pos.byteIdx + separator.utf8ByteSize⟩
        else String.Pos.Raw.next text pos
      pos := start
    else pos := String.Pos.Raw.next text pos
  let last := ({ str := text, startPos := start, stopPos := text.rawEndPos } : Substring.Raw).trim
  items := items.push (if last.toString.startsWith "and " then last.drop 4 else last)
  return (items.map (·.trim)).filter (!·.isEmpty)

/-- The items of a descriptor list, as text. -/
def splitDescriptors (text : String) : Array String :=
  (descriptorItems text).map (·.toString)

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
