import Lean.Elab.Extra

/-!
# Equality of values that name types

When a value coerces to a type, a named type on the other side of `=` can name a
value of the same type through an explicit `CoeDep` instance for that source.
Prefer that value equality to equality of the carriers, provided the
representative's carrier is definitionally the written type. Type names can be
local or global, parenthesized, or introduced by notation.

The type name and its dependent coercion are recognized before elaborating the
other operand. All other equalities use Lean's elaborator unchanged, preserving
its inference, operator coercions, quotation holes, and source information. Both
operand types must already be determined, and an explicit carrier coercion still
requests equality of types. This rule applies in either order and introduces no
notation or book-specific elaborator.
-/

namespace Arta.CarrierEquality

open Lean Meta Elab Term

/-- Recognize an already determined type name without elaborating either operand or
creating universe metavariables. Ordinary relation elaboration must retain control of
placeholders and the common type of its operands. -/
private partial def namedType? (stx : Syntax) : TermElabM (Option Expr) := withRef stx do
  if stx.isIdent then
    let e ← if let some (e, projections) ← resolveLocalName stx.getId then
        if projections.isEmpty then pure e else return none
      else
        let name ← resolveGlobalConstNoOverload stx
        let info ← getConstInfo name
        unless info.levelParams.isEmpty do return none
        pure (mkConst name)
    let type ← instantiateMVars (← whnf (← inferType e))
    if type.isSort && !e.hasMVar && !type.hasMVar then return some e else return none
  match stx with
  | `(($h:hygieneInfo $e)) =>
    if hasCDot e h.getHygieneInfo then return none else namedType? e
  | _ =>
    match ← liftMacroM <| expandMacroImpl? (← getEnv) stx with
    | some (_, expanded) =>
      let expanded ← liftMacroM <| liftExcept expanded
      withPushMacroExpansionStack stx expanded <| namedType? expanded
    | none => return none

/-- An explicit source in a dependent coercion declaration. A generic coercion such as
`Prop → Bool` does not register every proposition as a named carrier. -/
private partial def hasNamedSource (type instanceType : Expr) : MetaM Bool := do
  match instanceType with
  | .forallE _ _ body _ => hasNamedSource type body
  | _ =>
    unless instanceType.isAppOfArity ``CoeDep 3 do return false
    let source := instanceType.getArg! 1
    if source.hasLooseBVars || source.hasMVar then return false
    isDefEq source type

/-- Check only the dependent-coercion index and the current local instances. This
preflight neither synthesizes a class nor elaborates a value or its quotation holes. -/
private partial def hasNamedRepresentative (type : Expr) : MetaM Bool := do
  let instances ← getGlobalInstancesIndex
  let erased ← getErasedInstances
  if let some entries := instances.root.find? (.const ``CoeDep 3) then
    if ← visit entries erased then return true
  for inst in ← getLocalInstances do
    if inst.className == ``CoeDep then
      if ← hasNamedSource type (← inferType inst.fvar) then return true
  return false
where
  visit (entries : DiscrTree.Trie InstanceEntry) (erased : PHashSet Name) : MetaM Bool := do
    let (values, children) := entries.asNode
    for entry in values do
      unless entry.globalName?.any erased.contains do
        if ← hasNamedSource type (← inferType entry.val) then return true
    for (_, child) in children do
      if ← visit child erased then return true
    return false

/-- Read a written type as a value only when its dependent coercion returns a
representative with exactly that carrier. The known value's own carrier need not
be known: choosing it is precisely what the equality states. -/
private def representative? (value valueType type typeType : Expr) : TermElabM (Option Expr) := do
  if valueType.isSort || !typeType.isSort then return none
  if value.hasMVar || valueType.hasMVar || type.hasMVar || typeType.hasMVar then return none
  unless (← coerceToSort? value).isSome do return none
  let coercionType ← mkAppM ``CoeDep #[typeType, type, valueType]
  let .some coercionInstance ← trySynthInstance coercionType | return none
  let representative ← instantiateMVars
    (← mkAppOptM ``CoeDep.coe #[some typeType, some type, some valueType, some coercionInstance])
  if representative.hasMVar then return none
  let some carrier ← coerceToSort? representative | return none
  unless ← isDefEq carrier type do return none
  return some representative

/-- `=` expands to `binrel% Eq`; intercept only a registered named carrier, before
Lean's common-type search prefers the coercion from the value to its carrier. -/
@[term_elab Lean.Parser.Term.binrel]
def elabCarrierEquality : TermElab := fun stx expectedType? => do
  let saved ← saveState
  try
    withoutErrToSorry do
      -- Resolve only the name here: resolving polymorphic `Eq` as a term would allocate
      -- universe metavariables even for ordinary equalities that we leave to Lean.
      unless stx[1].isIdent do throwUnsupportedSyntax
      if (← resolveLocalName stx[1].getId).isSome then throwUnsupportedSyntax
      unless (← resolveGlobalConstNoOverload stx[1]) == ``Eq do throwUnsupportedSyntax
      let lhsType? ← namedType? stx[2]
      let rhsType? ← namedType? stx[3]
      let (valueStx, typeStx, type, reversed) ← match lhsType?, rhsType? with
        | none, some type => pure (stx[2], stx[3], type, false)
        | some type, none => pure (stx[3], stx[2], type, true)
        | _, _ => throwUnsupportedSyntax
      unless ← hasNamedRepresentative type do throwUnsupportedSyntax
      let value ← elabTerm valueStx none
      synthesizeSyntheticMVars (postpone := .yes)
      let value ← instantiateMVars value
      let valueType ← instantiateMVars (← whnf (← inferType value))
      let typeType ← instantiateMVars (← whnf (← inferType type))
      let some representative ← representative? value valueType type typeType
        | throwUnsupportedSyntax
      addTermInfo' typeStx type
      let equality ← if reversed then mkEq representative value else mkEq value representative
      ensureHasType expectedType? equality
  catch ex =>
    saved.restore (restoreInfo := true)
    if ex.isInterrupt then throw ex
    throwUnsupportedSyntax

end Arta.CarrierEquality
