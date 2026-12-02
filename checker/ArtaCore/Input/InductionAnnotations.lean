import ArtaCore.Input.InductionLibrary
import ArtaCore.Input.FrozenReadings
import ArtaReader.NounBinders

/-! Imported annotation readings, frozen before author input. Noun authorization
includes words, named holes, number, article and the position of the bound names;
merely reusing an imported predicate constant does not authorize a late alias. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term Command

/-- Exact original-node bytes. Synthetic formulas use supplied expressions and
never pass through this function or through pretty printing. -/
def inductionSourceText (source : String) (node : Syntax) : TermElabM String := do
  match node.getPos?, node.getTailPos? with
  | some first, some last =>
    unless first < last && last ≤ source.rawEndPos do
      throwError "pilot induction: original annotation has an invalid byte range"
    return (String.Pos.Raw.extract source first last).trimAscii.toString
  | _, _ => throwError "pilot induction: original annotation has no source bytes"

/-- Authentication precedes construction. Original hole terms pass the raw
reader separately; only the imported named application itself is computed. -/
def readGeneralizedNoun (context : Context) (source : String)
    (group : Arta.Binders.Group) (name : Ident) : TermElabM Expr := do
  authenticateFrozenReadings group.ref
  let .noun constant _ holes := group.domain | throwError "pilot induction: expected a noun annotation"
  for hole in holes do
    let _ ← context.readWritten (.text (← inductionSourceText source hole)) (formulaRoot := some false) |>.run' {}
  let some _ := Arta.Binders.nounArguments holes group.ref
    | throwError "pilot induction: noun annotation lost its imported argument names"
  let computed := Arta.Binders.nounProposition constant name holes group.ref
  let value ← withLCtx context.telescope #[] <|
    withNewLocalInstances (context.telescope.foldl (init := #[]) fun values d => values.push d.toExpr) 0 do
      let value ← withoutErrToSorry (elabTerm computed (some (.sort .zero)))
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars value
  typed context.interface.ambient context.signature context.telescope value (.sort .zero) |>.run' {}
  return value

/-- Binder predicates add the notation for annotations. Their constants are read in the
theorem's frozen mathematical signature. -/
def annotationContext (context : Context) : Context :=
  let kinds := ([`«term_>_», `«term_∈_», `«term_∉_», `«term_⊆_»,
    `«term_⊂_», `«term_⊇_», `«term_⊃_»] : List Name).foldl
      (fun kinds kind => kinds.insert kind) context.interface.rawKinds
  { context with interface := {context.interface with rawKinds := kinds} }

/-- These relations are declared by pinned Init/BinderPredicates.lean. A late
binder-predicate macro cannot change their meaning: the ordinary written
relation and original side are reread through the frozen raw grammar. -/
def readGeneralizedBound (context : Context) (source : String)
    (name : Ident) (predicate : Syntax) (relation : String) (side : Syntax) : TermElabM Expr := do
  unless [">", "≥", "<", "≤", "≠", "∈", "∉", "⊆", "⊂", "⊇", "⊃"].contains relation &&
      predicate.getNumArgs == 2 && predicate[0].isAtom &&
      predicate[0].getAtomVal.trimAscii.toString == relation do
    throwError "pilot induction: unsupported imported bound relation"
  let _ ← context.readWritten (.text (← inductionSourceText source side)) (formulaRoot := some false) |>.run' {}
  let formula := s!"{← inductionSourceText source name} {relation} {← inductionSourceText source side}"
  (annotationContext context).readWritten (.text formula) (some (.sort .zero)) |>.run' {}

end ArtaCore.Input.Parser
