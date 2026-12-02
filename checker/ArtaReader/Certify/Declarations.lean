import ArtaReader.Certify.Discharge
import ArtaReader.DefinitionUse

/-! The formal auxiliary environment is conditional on actual declaration data. Emission records
candidates; verification checks every body and equation ownership against Lean's environment. -/

namespace Arta.Certify.Declarations

open Lean Meta
open ArtaSemantics hiding Term

/-- The actual compiler equations and unfolding equation of one definition, never siblings
selected merely because their names share a prefix. Each lookup gets the configured finite
allowance independently of earlier auxiliary-body erasure. Verification uses the same boundary. -/
def equationsFor (owner : Name) : MetaM (List Name) :=
  withCurrHeartbeats <| Arta.definitionEquationsFor owner

/-- An admission in the actual source term or any declaration it reaches. A matching theorem
name lets Lean collect its whole footprint in one memoized walk; arbitrary API inputs are
checked by their actual constants instead, never by trusting a supplied name. -/
def hasAdmission (name : Name) (type value : Expr) : MetaM Bool := do
  if type.hasSorry || value.hasSorry then return true
  if let some (.thmInfo info) := (← getEnv).find? name then
    if info.type == type && info.value == value then
      return (← collectAxioms name).contains ``sorryAx
  for constant in (type.getUsedConstants ++ value.getUsedConstants).toList do
    if (← collectAxioms constant).contains ``sorryAx then return true
  return false

/-- Add authentic definition families to the emitted candidate environment. -/
def withDefinitionEquations (aux : Auxiliaries) (names : List Name) : MetaM Auxiliaries := do
  let mut families := []
  for owner in names.eraseDups do
    for equation in ← equationsFor owner do
      families := (owner, equation) :: families
  return { aux with definitionEquations := families }

/-- Whether a reached helper's authentic body closure is missing a declaration on this branch.
Already available async declarations need no regeneration, which may be impossible on a sibling
branch where their matchers' realization contexts were never registered. -/
private partial def unavailableHelper (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Bool :=
  match pending with
  | [] => false
  | name :: rest =>
    if seen.contains name then unavailableHelper env rest seen else
    match env.find? name with
    | none => true
    | some info =>
      let more := (info.value? (allowOpaque := true)).map
        (fun value => value.getUsedConstants.toList.filter (·.isInternalDetail)) |>.getD []
      unavailableHelper env (more ++ rest) (seen.insert name)

/-- Replay a reserved declaration only when its authentic body closure needs it. Lean can expose
an imported splitter without its nested helpers; the registered action brings those declarations
onto this branch. A complete async closure is read directly, as ordinary lookup permits. -/
def declaration? (name : Name) : CoreM (Option ConstantInfo) := do
  let env ← getEnv
  if !env.containsOnBranch name && isReservedName env name && unavailableHelper env [name] then
    executeReservedNameAction name
  return (← getEnv).find? name

/-- Read only a genuine kernel eliminator declaration, never inferred metadata on an arbitrary
function. The native reference checker uses this same declaration-derived description. -/
def citationSchema? (name : Name) : MetaM (Option CitationSchema) := withCurrHeartbeats do
  let _ ← declaration? name
  let some (arity, minors) ← Arta.reboundCitationSchema? (← mkConstWithFreshMVarLevels name)
    | return none
  return some { arity, minors := minors.toList }

/-- The complete schemas required by the actual kernel proof and actual bodies of reached
internal helpers. This closure never relies on the caller's optional auxiliary-body list. -/
partial def requiredCitationSchemas (proof : ArtaSemantics.Term) :
    MetaM (List (Name × CitationSchema)) := do
  let names := proof.refsDistinct.filterMap fun
    | .const name => some name
    | .fvar _ => none
  let rec visit (pending : List Name) (seen : NameSet)
      (schemas : List (Name × CitationSchema)) : MetaM (List (Name × CitationSchema)) := do
    match pending with
    | [] => return schemas
    | name :: rest =>
      if seen.contains name then return ← visit rest seen schemas
      let seen := seen.insert name
      let schemas ← match ← citationSchema? name with
        | some schema => pure ((name, schema) :: schemas)
        | none => pure schemas
      let env ← getEnv
      let more := if name.isInternalDetail then
          (env.find? name).bind (·.value? (allowOpaque := true))
            |>.map (·.getUsedConstants.toList) |>.getD []
        else []
      visit (more ++ rest) seen schemas
  visit names {} []

/-- Record complete declaration-derived schemas, independently of supplied helper metadata. -/
def withCitationSchemas (aux : Auxiliaries) (proof : ArtaSemantics.Term) : MetaM Auxiliaries := do
  return { aux with citationSchemas := ← requiredCitationSchemas proof }

/-- Independently verify all supplied environment data. No accepted record can invent a body,
change an equation's owner, or turn an unrelated declaration into an implementation equation.
Operational exceptions propagate, rather than turning into mathematical claim feedback. -/
def check (aux : Auxiliaries) (kernelProof : ArtaSemantics.Term) : MetaM (Except String Unit) := do
  tryCatchRuntimeEx
    (do
      for (name, expected) in aux.proofs do
        unless name.isInternalDetail do
          return .error s!"the auxiliary declaration {name} is not internal"
        let some info ← declaration? name
          | return .error s!"the auxiliary declaration {name} does not exist"
        let some value := info.value? (allowOpaque := true)
          | return .error s!"the auxiliary declaration {name} has no body"
        let .ok actual := eraseShared {} value
          | return .error s!"the auxiliary declaration {name} does not erase"
        unless actual == expected do
          return .error s!"the auxiliary declaration {name} has another body"
      for (owner, equation) in aux.definitionEquations do
        unless (← equationsFor owner).contains equation do
          return .error s!"{equation} is not a registered equation of {owner}"
      for (name, expected) in aux.citationSchemas do
        let some actual ← citationSchema? name
          | return .error s!"{name} is not a genuine kernel eliminator"
        unless actual == expected do
          return .error s!"the citation schema for {name} differs from its kernel declaration"
      for (name, required) in ← requiredCitationSchemas kernelProof do
        unless (aux.citationSchemas.lookup name).any (· == required) do
          return .error s!"the kernel proof's citation schema for {name} is missing"
      return .ok ())
    fun error => do
      if Discharge.isResourceFailure error then throw error
      return .error (← error.toMessageData.toString)

end Arta.Certify.Declarations
