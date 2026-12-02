import Lean

/-!
# Required domains of application conventions

An application convention may give a total Lean operation a restricted mathematical domain.
The operation records that domain as a predicate on selected explicit arguments. Readers check
the predicate after the whole statement or formula is elaborated, so quantified antecedents
and neighboring conjuncts can supply it. Registration is independent of syntax adoption.
-/

namespace Arta.ApplicationDomains

open Lean Meta

/-- A predicate applied to selected explicit arguments, numbered from zero. -/
structure Domain where
  predicate : Name
  arguments : Array Nat
  /-- The predicate abstracted over every parameter of the operation. Its implicit arguments
  are inferred at registration, where the operation's generic parameter types are available. -/
  condition : Expr
  levelParams : List Name
  explicitPositions : Array Nat
  deriving Inhabited

initialize registrations : SimplePersistentEnvExtension Name Bool ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ _ => true
    addImportedFn := fun modules => modules.any (!·.isEmpty)
  }

/-- `@[application_domain predicate [0, …]]` requires the predicate of these explicit
arguments wherever a reader encounters the registered operation. -/
syntax (name := applicationDomainAttr) "application_domain " ident " [" num,* "]" : attr

initialize domainAttribute : ParametricAttribute Domain ← registerParametricAttribute {
  name := `applicationDomainAttr
  descr := "the mandatory domain of a mathematical application convention"
  getParam := fun declaration stx => do
    let `(attr| application_domain $predicate:ident [$indices:num,*]) := stx
      | throwError "write `@[application_domain predicate [0, …]]`"
    let predicate ← realizeGlobalConstNoOverload predicate
    let arguments := indices.getElems.map (·.getNat)
    if arguments.isEmpty then throwError "an application domain names at least one argument"
    MetaM.run' do
      let info ← getConstInfo declaration
      forallTelescope info.type fun parameters _ => do
        let explicit ← parameters.filterM fun p => return (← p.fvarId!.getDecl).binderInfo.isExplicit
        let explicitPositions := parameters.size.fold (init := #[]) fun i _ positions =>
          if explicit.contains parameters[i] then positions.push i else positions
        let mut selected := #[]
        for index in arguments do
          let some value := explicit[index]?
            | throwError "application domain argument {index} is out of range; \
                `{declaration}` has {explicit.size} explicit arguments"
          selected := selected.push value
        let condition ← mkAppM predicate selected
        unless ← isProp condition do
          throwError "an application domain must be a proposition"
        let condition ← instantiateMVars (← mkLambdaFVars parameters condition)
        if condition.hasMVar then throwError "an application domain has unresolved parameters"
        return {
          predicate := predicate
          arguments := arguments
          condition := condition
          levelParams := info.levelParams
          explicitPositions := explicitPositions }
  afterSet := fun declaration _ => modifyEnv (registrations.addEntry · declaration)
}

/-- The required domain registered on this operation, if any. -/
def domain? (env : Environment) (operation : Name) : Option Domain :=
  domainAttribute.getParam? env operation

/-- A generated proof belonging to the source module. Lean abstracts proofs carried by data
into internal theorems and can reuse one across declarations in that module. Ordinary named
results and imported implementation proofs are not part of the source being read. -/
def auxiliaryProof? (env : Environment) (source name : Name) : Option TheoremVal := do
  guard ((privateToUserName name).isInternalDetail)
  guard (env.getModuleIdxFor? source == env.getModuleIdxFor? name)
  let .thmInfo proof ← env.find? name | none
  return proof

/-- Follow generated proof references without repeatedly reading a shared helper. The cache is
local to this pure preflight, so neither later registrations nor a changed environment stale it. -/
private partial def mentionsDomainCore (env : Environment) (source : Name) (expression : Expr) :
    StateM (Std.HashMap Name Bool) Bool := do
  for name in expression.getUsedConstants do
    if (domain? env name).isSome then return true
    if let some proof := auxiliaryProof? env source name then
      let found ← match (← get)[name]? with
        | some found => pure found
        | none => do
          let found ← mentionsDomainCore env source proof.value
          modify (·.insert name found)
          pure found
      if found then return true
  return false

/-- A preflight: ordinary formulas do not enter the domain-condition walk. Proofs abstracted
out of data are still mathematical text, read in the original declaration's context. -/
def mentionsDomain (env : Environment) (expression : Expr) (source : Name := .anonymous) : Bool :=
  registrations.getState env && (mentionsDomainCore env source expression).run' {}

end Arta.ApplicationDomains
