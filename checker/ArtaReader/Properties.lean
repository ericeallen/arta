import ArtaReader.Structure

/-!
# Definitions by properties

A local definition by properties names the uniquely specified object. Its
justification proves existence and uniqueness, rather than supplying a
presentation-specific constructor. Ordinary `Choose` remains the form for
properties that may have several witnesses. No computational reduction rule is
introduced; the object is known by its property and its uniqueness.
-/

namespace Arta

open Lean Meta Elab Term Tactic

/-- A unique specification, proved by its justification before its object is introduced. -/
syntax (name := definePropertiesSentence) Definitions.defineLeft Definitions.uniqueBinding
  formula (citation)? (justification)? : arta_definition

/-- A unique specification with a visible construction. The block proves the complete
existence-and-uniqueness claim with ordinary ArtaReader sentences. -/
syntax (name := definePropertiesBlock) (priority := high)
  Definitions.defineLeft Definitions.uniqueBinding blockHead
  colGt Lean.Parser.Tactic.tacticSeq1Indented : arta_definition

/-- Read the local binding name as an identifier. It is a binding site, independently of
the term readers for fixed names, phrases, and labels. -/
private def localDefinitionIdent (env : Environment) (left : Syntax) : Except String Ident := do
  let input := left.getAtomVal.trimAscii.toString
  let context := Parser.mkInputContext input "<local definition>"
  let parser := Parser.andthenFn Parser.whitespace Parser.ident.fn
  let state := parser.run context { env, options := {} } (Parser.getTokenTable env)
    (Parser.mkParserState input)
  if !state.allErrors.isEmpty then return ← .error (state.toErrorMsg context)
  unless context.atEnd state.pos && state.stxStack.back.isIdent do
    return ← .error "a local definition names one object; write a name on the left"
  return mkIdentFrom left state.stxStack.back.getId

/-- The `Arta.Preamble.binding` node (`y : T` or `y ∈ S`) of a `definePropertiesSentence` or
`definePropertiesBlock`. -/
def propertyDefinitionBinding? (stx : Syntax) : Option Syntax :=
  if stx.getNumArgs ≥ 3 && stx[2].getNumArgs ≥ 5 then some stx[2][4] else none

/-- The local name, the bound witness, its type, and its defining predicate. Syntax is
checked by the elaborator; the validator and certificate read the same source fields. -/
def propertyDefinitionParts (env : Environment) (stx : Syntax) : Ident × Ident × Syntax × Syntax := Id.run do
  let left := stx[1]
  let x := (localDefinitionIdent env left).toOption.getD (mkIdentFrom left .anonymous)
  let binding := (propertyDefinitionBinding? stx).getD stx[2][4]
  let (names, stated?) := Preamble.bindingParts binding
  let stated := stated?.getD .missing
  let type := if stated.getKind == ``Preamble.typeBinding then stated[1]
    else (Preamble.boundedBy? stated[0]).map (·.2.raw) |>.getD .missing
  -- A sentence that did not parse whole, which Lean still elaborates after reporting the error,
  -- names no witness: a name made from nothing, never an index out of bounds.
  return (x, names[0]?.getD (mkIdentFrom stx .anonymous), type, stx[3])

/-- A proof-local definition names one object and characterizes exactly one witness. -/
def checkPropertyDefinition (stx : Syntax) : TermElabM Unit := do
  let left := stx[1]
  match localDefinitionIdent (← getEnv) left with
  | .ok _ => pure ()
  | .error message => throwErrorAt left message
  let (names, _) := Preamble.bindingParts stx[2][4]
  unless names.size == 1 do
    throwErrorAt stx[2] "a definition characterises one value: write one name here"
  let (_, stated?) := Preamble.bindingParts stx[2][4]
  if let some stated := stated? then
    unless stated.getKind == ``Preamble.typeBinding ||
        (Preamble.boundedBy? stated[0]).any (·.1 == "∈") do
      throwErrorAt stated "a definition characterises a value of a type, `y : T` or `y ∈ T`, \
        or of a set, `y ∈ S`"

namespace Construction

/-- The proof `stx` of a construction's obligation `type`, elaborated without error recovery,
which must leave nothing unproved. -/
def completeTerm (stx : Syntax) (type : Expr) : TermElabM Expr := do
  let value ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  if value.hasSorry || value.hasExprMVar then
    throwErrorAt stx "the construction's obligation was not fully proved"
  return value

end Construction

/-- Elaborate the predicate in a context binding its object at the already elaborated type.
Reusing the type preserves universe constraints across the property and certificate. -/
def propertySpecForType (x : Ident) (type : Expr) (property : Syntax) : TermElabM Expr :=
  withLocalDeclD x.getId type fun value => do
    let source : Term := ⟨property⟩
    let statement ← Term.elabTermEnsuringType source (mkSort Level.zero)
    synthesizeSyntheticMVarsNoPostponing
    let spec ← instantiateMVars (← mkLambdaFVars #[value] statement)
    if spec.hasExprMVar then throwErrorAt property "the defining property is not fully determined"
    return spec

/-- Elaborate a predicate from its written type; constructors should reuse their type expression. -/
def propertySpec (x : Ident) (type property : Syntax) : TermElabM Expr := do
  propertySpecForType x (← elabType type) property

/-- Elaborate a unique binder exactly as a heading does: membership in a type types the
witness; membership in a set is part of its defining predicate. An omitted type is inferred
from that predicate. Both elaboration and independent checking read the source this way. -/
def uniqueDefinitionSpecification (stx : Syntax) : TermElabM (Expr × Expr) := do
  checkPropertyDefinition stx
  let (_, y, _, property) := propertyDefinitionParts (← getEnv) stx
  let (_, stated?) := Preamble.bindingParts stx[2][4]
  let typed (typeStx : Syntax) : TermElabM (Expr × Expr) := do
    let type ← instantiateMVars (← elabType typeStx)
    let spec ← propertySpecForType y type property
    return (← instantiateMVars type, spec)
  if let some stated := stated? then
    if stated.getKind == ``Preamble.typeBinding then return ← typed stated[1]
    if let some ("∈", domain) := Preamble.boundedBy? stated[0] then
      if ← Preamble.isType domain then return ← typed domain
  let condition : Term := ⟨property⟩
  let predicate ← match stated? with
    | none => `(fun $y:ident => $condition)
    | some stated =>
      let some ("∈", domain) := Preamble.boundedBy? stated[0]
        | throwErrorAt stated "a unique definition binds one value of a type or set"
      `(fun $y:ident => $y ∈ $domain ∧ $condition)
  let type ← mkFreshExprMVar (some (mkSort (← mkFreshLevelMVar)))
  let spec ← Term.elabTermEnsuringType predicate (← mkArrow type (mkSort .zero))
  synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let spec ← instantiateMVars spec
  if type.hasExprMVar || spec.hasExprMVar then
    throwErrorAt property "the defining property is not fully determined"
  return (type, spec)

/-- Uniqueness of `value` among the objects satisfying `spec`. -/
def propertyUniqueness (type spec value : Expr) : MetaM Expr :=
  withLocalDeclD `other type fun other => do
    mkForallFVars #[other] (← mkArrow (mkApp spec other).headBeta (← mkEq other value))

/-- Raw unique existence keeps the core independent of Mathlib's ExistsUnique notation. -/
def uniquePropertyClaim (type spec : Expr) : MetaM Expr :=
  withLocalDeclD `value type fun value => do
    let property := (mkApp spec value).headBeta
    let unique ← propertyUniqueness type spec value
    mkAppM ``Exists #[← mkLambdaFVars #[value] (← mkAppM ``And #[property, unique])]

/-- The predictable name for the uniqueness fact, independent of tactic elaboration. -/
def propertyUniqueIdent (x : Ident) : Ident := mkIdent (x.getId.appendAfter "_unique")

/-- Install a certified local definition; shared by inline fills and visible blocks. -/
def introducePropertyDefinition (x : Ident) (type spec proof : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← goal.getType
  let bodyType ← withLocalDeclD x.getId type fun value => do
    mkForallFVars #[value] (← mkArrow (← propertyUniqueness type spec value)
      (← mkArrow (mkApp spec value).headBeta target))
  let body ← mkFreshExprSyntheticOpaqueMVar bodyType
  goal.assign (mkAppN (mkConst ``Rule.defineProperties [← getLevel type])
    #[type, target, spec, proof, body])
  let (_, inner) ← body.mvarId!.intro x.getId
  let (_, inner) ← inner.intro (propertyUniqueIdent x).getId
  let (_, inner) ← inner.intro (← Hygiene.generatedIdent x).getId
  replaceMainGoal [inner]

@[tactic definePropertiesSentence] def elabDefineProperties : Tactic := fun stx => classically <| withMainContext do
  let (x, _, _, _) := propertyDefinitionParts (← getEnv) stx
  let (type, spec) ← uniqueDefinitionSpecification stx
  let claim ← uniquePropertyClaim type spec
  let proof ← discharge stx claim ((← usingCited stx[4])) (justificationTerm stx[5])
    ((← lineIndent stx) + 2)
  introducePropertyDefinition x type spec proof

@[tactic definePropertiesBlock] def elabDefinePropertiesBlock : Tactic := fun stx => classically <| withMainContext do
  let (x, _, _, _) := propertyDefinitionParts (← getEnv) stx
  let (type, spec) ← uniqueDefinitionSpecification stx
  let claim ← uniquePropertyClaim type spec
  let proof ← mkFreshExprSyntheticOpaqueMVar claim
  let remaining ← evalTacticAt stx[4] proof.mvarId!
  unless remaining.isEmpty do
    throwErrorAt stx "the construction block has not proved existence and uniqueness"
  let proof ← instantiateMVars proof
  if proof.hasExprMVar then
    throwErrorAt stx "the construction block leaves an unresolved obligation"
  introducePropertyDefinition x type spec proof

end Arta
