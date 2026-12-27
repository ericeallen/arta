import Lean

/-! The scoped registry and shared elaboration of a function with checked properties.
This layer deliberately does not import sentence elaborators: definition headings and map
structures need constructor information without enabling unrelated command elaborators. -/

namespace Arta

open Lean Meta Elab Term

/-- The constructors that build a value from a function, in scope. -/
initialize defineByExtension : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun constructors name => constructors.push name
    initial := #[]
  }

/-- `@[define_by]`: this constructor builds a value from a function, its first explicit
argument, and propositions about it, its other explicit arguments: what `Define x : τ by
x v = e` uses for a `τ` that is not a function type, as `IsLinearMap.mk'` for linear
maps. -/
syntax (name := defineBy) "define_by" : attr

initialize registerBuiltinAttribute {
  name := `defineBy
  descr := "a constructor that `Define x : τ by x v = e` uses to build a value from a function"
  add := fun decl _ kind => defineByExtension.add decl kind
}

/-- The parts of a formula `x v₁ … vₙ = e` defining `x`: the arguments and the value. -/
def formulaParts (x : Ident) (formula : Syntax) : MetaM (Array Ident × Term) := do
  let `($lhs = $rhs) := formula
    | throwErrorAt formula "a definition by a formula is written `{x.getId} v = e`"
  let `($f:ident $args*) := lhs
    | throwErrorAt lhs "a definition by a formula applies `{x.getId}` to its arguments"
  unless f.getId == x.getId do
    throwErrorAt f "the formula defines `{f.getId}`, but the sentence defines `{x.getId}`"
  let vs : Array Ident ← args.mapM fun arg =>
    if arg.raw.isIdent then pure (⟨arg.raw⟩ : Ident)
    else throwErrorAt arg "an argument of a defining formula is a variable"
  let mut names := ({} : NameSet).insert x.getId
  for v in vs do
    if names.contains v.getId then
      throwErrorAt v "the names of a defining formula must be distinct; `{v.getId}` is repeated"
    names := names.insert v.getId
  return (vs, rhs)

/-- The arguments `v₁ … vₙ` of a formula `x v₁ … vₙ = e`; none for a formula of another form, which
`formulaParts` refuses. -/
def formulaArguments (formula : Syntax) : Array Syntax :=
  match formula with
  | `($_:ident $args* = $_) => args.map (·.raw)
  | _ => #[]

/-- The defining property of `x : τ` that a formula states: `fun x => ∀ v, x v = e`. -/
def formulaSpec (x : Ident) (type formula : Syntax) : TermElabM Expr := do
  let (vs, value) ← formulaParts x formula
  let equation ← `($x $vs* = $value)
  let body ← vs.foldrM (fun v body => `(∀ $v:ident, $body)) equation
  let spec ← elabTerm (← `(fun ($x : $(⟨type⟩)) => $body)) none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars spec

/-- The function a formula gives, of type `type`: `fun v => e`. -/
def formulaFunction (x : Ident) (formula : Syntax) (type : Expr) : TermElabM Expr := do
  let (vs, value) ← formulaParts x formula
  -- Strictly: a function of the wrong shape is an error, not a `sorry`, so that a
  -- constructor whose function it is not is passed over.
  Term.withoutErrToSorry do
    let function ← Term.elabTermEnsuringType (← `(fun $vs* => $value)) type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars function

/-- The direct value prescribed by a formula, and the constructor's still unproved properties.
Only proof fields may remain open; the displayed function supplies all computational data. -/
structure FunctionConstruction where
  value : Expr
  properties : Array Expr

/-- Plan the direct construction without proving its properties. Both local definitions and
definitions under headings use this same selection of a declared constructor. -/
def functionConstruction (ref : Syntax) (x : Ident) (formula : Syntax) (type : Expr) :
    TermElabM FunctionConstruction := do
  if (← whnf type).isForall then
    return ⟨← formulaFunction x formula type, #[]⟩
  for constructor in defineByExtension.getState (← getEnv) do
    let saved ← saveState
    -- The first constructor that builds the type and takes the formula's function.
    let matched ← try
        let c ← mkConstWithFreshMVarLevels constructor
        let (args, binders, result) ← forallMetaTelescopeReducing (← inferType c)
        unless ← isDefEq result type do throwError "the constructor builds another type"
        -- The function: the first explicit argument the type does not determine that is a
        -- function, as the ring `R` of `LinearMap.mk₂` is determined and the next is not.
        let explicit := (Array.range args.size).filter (binders[·]! == .default)
        let some first ← explicit.findM? fun i => do
            if ← args[i]!.mvarId!.isAssigned then return false
            return (← whnf (← instantiateMVars (← inferType args[i]!))).isForall
          | throwError "the constructor takes no function"
        args[first]!.mvarId!.assign
          (← formulaFunction x formula (← instantiateMVars (← inferType args[first]!)))
        pure (some (c, args, binders, explicit, first))
      catch _ =>
        saved.restore
        pure none
    let some (c, args, binders, explicit, first) := matched | continue
    -- What it requires of the function: the sentence's obligation, their conjunction if
    -- there are several, as a bilinear form must be linear in each slot.
    let obligations ← explicit.filterM fun i => do
      return i != first && !(← args[i]!.mvarId!.isAssigned)
    for i in obligations do
      unless ← isProp (← instantiateMVars (← inferType args[i]!)) do
        throwErrorAt ref m!"the constructor `{constructor}` requires data besides its function; \
          a definition by a formula supplies only the function and proofs of its properties"
    for i in [:args.size] do
      if binders[i]! == .instImplicit && !(← args[i]!.mvarId!.isAssigned) then
        args[i]!.mvarId!.assign (← synthInstance (← inferType args[i]!))
    return ⟨mkAppN c args, obligations.map (args[·]!)⟩
  throwErrorAt ref m!"the text defines a value of type{indentExpr type}\nby a formula, but no \
    constructor declared `@[define_by]` builds one from a function"

/-- The exact conjunction of the properties the selected constructor requires. -/
def FunctionConstruction.requirements (construction : FunctionConstruction) : MetaM Expr := do
  return mkAndN (← construction.properties.toList.mapM fun property => do
    instantiateMVars (← inferType property))

/-- Fill the constructor's proof fields from a proof of its exact requirements. -/
def FunctionConstruction.finish (construction : FunctionConstruction) (proof? : Option Expr) :
    MetaM Expr := do
  if !construction.properties.isEmpty then
    let some proof := proof? | throwError "the constructor's properties need their proof"
    let mut rest := proof
    for k in [:construction.properties.size] do
      let property := construction.properties[k]!
      if k + 1 == construction.properties.size then property.mvarId!.assign rest
      else
        property.mvarId!.assign (← mkAppM ``And.left #[rest])
        rest ← mkAppM ``And.right #[rest]
  let value ← instantiateMVars construction.value
  if value.hasExprMVar then
    throwError "the constructor leaves the value undetermined"
  return value

end Arta
