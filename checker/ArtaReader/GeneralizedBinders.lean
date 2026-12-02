import ArtaReader.Words
import ArtaReader.Preamble

namespace Arta

open Lean Meta Elab Term

/-- Whether a binder's membership side is a type, with no change to elaboration state. -/
def generalizedTypeSide (g : Binders.Group) : TermElabM (Option Term) := do
  match g.domain with
  | .type τ => return some τ
  | .pred _ "∈" side =>
    return if ← Preamble.isType side then some side else none
  | _ => return none

/-- The existing variable's type, independently of an induction's proof. -/
def generalizedVariableType (x : Syntax) : TermElabM Expr := do
  let some decl := (← getLCtx).findFromUserName? x.getId
    | throwErrorAt x m!"`{x.getId}` is no variable in scope: a generalization names a variable \
        already in scope"
  return ← instantiateMVars decl.type

/-- What the domains of generalized binders state of the variables already in scope.
Membership in a type restates its type; every other predicate is a known condition. -/
def generalizedDomainProperty (binding : Syntax) : TermElabM (Option Expr) := do
  let mut properties : Array Expr := #[]
  for g in Binders.groupsOf binding do
    if (← generalizedTypeSide g).isSome then continue
    for x in g.names do
      if let some p ← liftMacroM (g.property x) then
        let p ← withoutErrToSorry (elabTerm p (some (mkSort .zero)))
        synthesizeSyntheticMVarsNoPostponing
        properties := properties.push (← instantiateMVars p)
  return properties.toList.foldr (fun p rest => some (rest.map (mkApp2 (mkConst ``And) p) |>.getD p)) none

/-- An induction's domain annotations restate existing variables and known facts; they
introduce no extra assumptions. This check is repeated by the independent validator. -/
def checkGeneralizedBindingSource (binding : Syntax) : TermElabM Unit := do
  for g in Binders.groupsOf binding do
    if let some error := Binders.nounNumberError? g then throwErrorAt g.ref error
    for x in g.names do
      let actual ← generalizedVariableType x
      if let some τ ← generalizedTypeSide g then
        let stated ← withoutErrToSorry (elabType τ)
        synthesizeSyntheticMVarsNoPostponing
        unless ← isDefEq actual stated do
          throwErrorAt τ m!"the generalization states the type{indentExpr stated}\nbut {x.getId} has type{indentExpr actual}"
  let checkKnown (p : Expr) : TermElabM Unit := do
    if (← knownPart? p).isSome || (← knownByStructure? p).isSome || (← inspects p) then return
    throwErrorAt binding m!"the generalization states{indentExpr p}\nas known, but it is not known here"
  if let some p ← generalizedDomainProperty binding then checkKnown p
  if let some p := Binders.suchThat? binding then
    let p ← withoutErrToSorry (elabTerm p (some (mkSort .zero)))
    synthesizeSyntheticMVarsNoPostponing
    checkKnown (← instantiateMVars p)

end Arta
