import Lean.Elab.App
import Lean.Meta.Coe

/-!
# Applications with values that name types

A closed implicit parameter can name its carrier through `CoeSort`. For uniquely resolved
constant applications with such a parameter, a concrete argument or expected result type can recover its value
through `CoeDep`, provided that representative's carrier agrees definitionally. Lean elaborates
the application first; recovery is limited to already determined arguments when that fails.
Explicit parameter choices, overload resolution, and arguments needing an expected type remain
Lean's responsibility. Concrete carriers in a successful application's result type are exposed
with an ordinary definitional type hint, without changing the carrier's reducibility.
-/

namespace Arta.CarrierApplications

open Lean Meta Elab Term

/-- A declaration with no closed implicit value domain cannot recover a carrier. This
test uses the declaration's type directly, before allocating universe metavariables,
argument arrays, or completion information for an ordinary application. -/
private partial def hasClosedImplicitValueDomain : Expr → Bool
  | .forallE _ domain body bi =>
    ((bi.isImplicit || bi.isStrictImplicit) && !domain.isSort && !domain.hasLooseBVars) ||
      hasClosedImplicitValueDomain body
  | _ => false

/-- Reject a known noncandidate before searching the local context. A local shadow
also cannot be a carrier-recovery head: recovery only accepts global constants. Name
resolution here creates neither metavariables nor errors for unknown or overloaded heads;
those still use the full original elaborator below. -/
private def mayHaveCarrierParameter (head : Syntax) : TermElabM Bool := do
  unless head.isIdent do return false
  let names ← preprocessSyntaxAndResolve head fun name => do
    let candidates ← resolveGlobalName name (enableLog := false)
    return candidates.filterMap fun
      | (name, []) => some name
      | _ => none
  let [name] := names | return true
  let some info := (← getEnv).find? name | return true
  return hasClosedImplicitValueDomain info.type

/-- A cheap preflight over closed implicit domains. Dependent domains, ordinary implicit types,
and instance arguments do not opt an application into carrier recovery. -/
private partial def hasCarrierParameter (type : Expr) : MetaM Bool := do
  let .forallE _ domain body bi := type | return false
  if (bi.isImplicit || bi.isStrictImplicit) && !domain.isSort && !domain.hasLooseBVars then
    let found ← withNewMCtxDepth do
      return (← coerceToSort? (← mkFreshExprMVar domain)).isSome
    if found then return true
  hasCarrierParameter body

/-- Align only identical type constructors and function types. An unknown type, or one
depending on an unopened binder, supplies no evidence for choosing a carrier. -/
private partial def matchingTypes (carrier expected actual : Expr) : Array Expr :=
  if actual.hasExprMVar || actual.hasLooseBVars then #[]
  else if expected == carrier then #[actual]
  else match expected, actual with
    | .forallE _ d b _, .forallE _ d' b' _ =>
      matchingTypes carrier d d' ++ matchingTypes carrier b b'
    | .app .., .app .. =>
      let sameHead := expected.getAppFn == actual.getAppFn ||
        (expected.getAppFn.isConst && actual.getAppFn.isConst &&
          expected.getAppFn.constName! == actual.getAppFn.constName!)
      if !sameHead || expected.getAppNumArgs != actual.getAppNumArgs then #[]
      else (expected.getAppArgs.zip actual.getAppArgs).foldl
        (fun found (a, b) => found ++ matchingTypes carrier a b) #[]
    | _, _ => #[]

/-- A type's dependent representative, only when its carrier is definitionally that type.
The probe cannot assign metavariables belonging to the original application. -/
private def representative? (domain actual : Expr) : MetaM (Option Expr) :=
    withNewMCtxDepth do
  if domain.hasMVar || actual.hasMVar then return none
  let sort ← whnfR (← inferType actual)
  unless sort.isSort do return none
  let coercion ← mkAppM ``CoeDep #[sort, actual, domain]
  let .some inst ← trySynthInstance coercion | return none
  let rep ← instantiateMVars (← mkAppOptM ``CoeDep.coe
    #[some sort, some actual, some domain, some inst])
  if rep.hasMVar then return none
  let some carrier ← coerceToSort? rep | return none
  unless ← isDefEq carrier actual do return none
  return some rep

private inductive ArgumentSource where
  | positional (index : Nat)
  | named (name : Name)
  deriving BEq

private structure CarrierInference where
  args : Array NamedArg := #[]
  evidence : Array ArgumentSource := #[]

/-- Recover choices from a carrier-shaped type or a value already present in an argument's
known type. Universe alignment is checked by Lean when it elaborates the resulting application.
Only arguments supplying validated evidence may be reused without their expected type. -/
private def inferCarrierArguments (f : Expr) (namedArgs : Array NamedArg) (actualArgs : Array Expr)
    (expectedType? : Option Expr := none) : MetaM CarrierInference := withNewMCtxDepth do
  let (params, infos, result) ← forallMetaTelescope (← inferType f)
  let mut arguments : Array (Expr × Expr × ArgumentSource) := #[]
  let mut next := 0
  let mut fullyApplied := true
  for p in params, bi in infos do
    let name := (← p.mvarId!.getDecl).userName
    if let some named := namedArgs.find? (·.name == name) then
      if let .expr value := named.val then
        arguments := arguments.push (p, value, .named name)
    else if bi.isExplicit && next < actualArgs.size then
      arguments := arguments.push (p, actualArgs[next]!, .positional next)
      next := next + 1
    else if bi.isExplicit then fullyApplied := false
  let mut inferred : CarrierInference := {}
  for p in params, bi in infos do
    unless bi.isImplicit || bi.isStrictImplicit do continue
    let name := (← p.mvarId!.getDecl).userName
    if namedArgs.any (·.name == name) then continue
    let domain ← instantiateMVars (← inferType p)
    if domain.hasMVar || (← whnfR domain).isSort then continue
    let some carrier ← coerceToSort? p | continue
    let mut candidates : Array (Expr × Option ArgumentSource) := #[]
    for (expected, actual, source) in arguments do
      let actualType ← instantiateMVars (← inferType actual)
      let expectedType ← inferType expected
      for value in matchingTypes p expectedType actualType do
        if value.hasMVar then continue
        unless ← isDefEq (← inferType value) domain do continue
        candidates := candidates.push (value, some source)
      for type in matchingTypes carrier expectedType actualType do
        if let some rep ← representative? domain type then
          candidates := candidates.push (rep, some source)
    -- A fully applied result can identify a carrier when its inputs are only vectors.
    if fullyApplied then
      if let some expected := expectedType? then
        for type in matchingTypes carrier result (← instantiateMVars expected) do
          if let some rep ← representative? domain type then
            candidates := candidates.push (rep, none)
    let mut choice? : Option Expr := none
    for (rep, source?) in candidates do
      if let some previous := choice? then
        unless ← isDefEq previous rep do return {}
      else choice? := some rep
      if let some source := source? then
        inferred := { inferred with evidence := inferred.evidence.push source }
    if let some rep := choice? then
      inferred := { inferred with args := inferred.args.push { name, val := .expr rep } }
  return inferred

/-- Propose implicit carrier arguments from known argument types or a complete expected result.
Explicitly named choices are never replaced, and conflicting proposals leave the application to Lean. -/
def inferCarrierArgs (f : Expr) (namedArgs : Array NamedArg) (actualArgs : Array Expr)
    (expectedType? : Option Expr := none) : MetaM (Array NamedArg) := do
  return (← inferCarrierArguments f namedArgs actualArgs expectedType?).args

/-- Keep generic instance keys intact, but expose a known representative's concrete carrier
in a successful application's result type. `id` records the definitionally equal type. -/
def exposeAppliedCarriers (app : Expr) : MetaM Expr := do
  let before ← instantiateMVars (← inferType app)
  let mut type := before
  for arg in app.getAppArgs do
    let domain ← instantiateMVars (← inferType arg)
    if arg.hasMVar || domain.hasMVar || (← whnfR domain).isSort then continue
    let some carrier ← coerceToSort? arg | continue
    let concrete ← whnf carrier
    if concrete == carrier || concrete.hasMVar then continue
    let some rep ← representative? domain concrete | continue
    unless ← isDefEq rep arg do continue
    type ← Meta.transform type (pre := fun part => do
      if part.hasMVar then return .continue
      if part == carrier then return .done concrete
      if part.getAppFn == carrier.getAppFn && part.getAppNumArgs == carrier.getAppNumArgs then
        if ← isDefEq part carrier then return .done concrete
      return .continue)
  if before == type then return app
  mkExpectedTypeHint app type

/-- Recovery requires an argument that can already be read without an expected type. -/
private def determinedArg (arg : Arg) : TermElabM Expr := do
  let value ← match arg with
    | .expr e => pure e
    | .stx s => elabTerm s none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let type ← instantiateMVars (← inferType value)
  -- A known argument may still have universe levels for Lean to infer or generalize.
  if value.hasExprMVar || type.hasExprMVar then throwUnsupportedSyntax
  return value

/-- Native elaboration can postpone the argument mismatch while leaving the carrier unknown.
An ordinary argument placeholder with an already chosen carrier is still native success. -/
private def hasUnresolvedCarrier (app : Expr) : MetaM Bool := do
  for arg in app.getAppArgs do
    unless arg.hasMVar do continue
    let domain ← instantiateMVars (← inferType arg)
    if domain.hasMVar || (← whnfR domain).isSort then continue
    if (← coerceToSort? arg).isSome then return true
  return false

/-- Native application elaboration, narrowly augmented for implicit carrier values. The
source node and all original argument syntax retain their ordinary source information. -/
@[term_elab Lean.Parser.Term.app]
def elabCarrierApplication : TermElab := fun stx expectedType? => do
  unless ← mayHaveCarrierParameter stx[0] do throwUnsupportedSyntax
  let saved ← saveState
  try
    withoutErrToSorry do
      let (head, namedArgs, args, ellipsis) ← expandApp stx
      unless head.isIdent && !ellipsis do throwUnsupportedSyntax
      let .ident _ _ name preresolved := head | throwUnsupportedSyntax
      let [(f, [], [])] ← resolveName head name preresolved [] | throwUnsupportedSyntax
      unless f.isConst && (← hasCarrierParameter (← inferType f)) do throwUnsupportedSyntax
      -- A bare unknown contributes no expected-type information. Assign it only after the
      -- result's concrete carrier is exposed, before a surrounding membership infers its type.
      let nativeExpected ← match expectedType? with
        | some type => do
          if (← instantiateMVars type).isMVar then pure none else pure expectedType?
        | none => pure none
      let nativeStart ← saveState
      let native? ← try
        let app ← Term.elabApp stx nativeExpected
        synthesizeSyntheticMVars (postpone := .yes)
        let app ← instantiateMVars app
        if ← hasUnresolvedCarrier app then throwUnsupportedSyntax
        pure (some (← ensureHasType expectedType? (← exposeAppliedCarriers app)))
      catch ex =>
        if ex.isInterrupt then throw ex
        nativeStart.restore (restoreInfo := true)
        pure none
      if let some app := native? then return app
      let actualArgs ← args.mapM determinedArg
      let evidenceNamed ← namedArgs.mapM fun arg => do
        return { arg with val := .expr (← determinedArg arg.val) }
      let inferred ← inferCarrierArguments f evidenceNamed actualArgs expectedType?
      if inferred.args.isEmpty then throwUnsupportedSyntax
      -- Keep the known evidence (including nested applications), but read other arguments
      -- with the recovered expected types. In particular, numerals must not acquire casts
      -- from being defaulted to Nat or Int during the independent evidence probe.
      let applyArgs := args.mapIdx fun i arg =>
        if inferred.evidence.contains (.positional i) then .expr actualArgs[i]! else arg
      let applyNamed := namedArgs.mapIdx fun i arg =>
        if inferred.evidence.contains (.named arg.name) then evidenceNamed[i]! else arg
      discard <| addTermInfo head f
      checkDeprecated head f
      let app ← elabAppArgs f (applyNamed ++ inferred.args) applyArgs
        nativeExpected false false
      synthesizeSyntheticMVars (postpone := .yes)
      ensureHasType expectedType? (← exposeAppliedCarriers (← instantiateMVars app))
  catch ex =>
    saved.restore (restoreInfo := true)
    if ex.isInterrupt then throw ex
    throwUnsupportedSyntax

end Arta.CarrierApplications
