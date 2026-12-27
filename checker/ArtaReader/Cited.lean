import Lean

/-!
# Cited results and conjectures

A book may rest on a published result it does not prove (the specification, §11). It states the result
under a heading marked `(cited: Source, Item)` and gives no proof:

    Theorem 3.8 low_influence_bound (cited: KhotNaor2009, Theorem 3.8)
      Let …
      Then ….

The result becomes a class, `Cited.KhotNaor2009.theorem_3_8`, whose one field states it, and a
theorem of the book, `low_influence_bound`, citing it through an instance parameter
(`ArtaReader.Theories`). It is never a Lean `axiom`, so an inconsistent citation cannot leak into
another book: every theorem that rests on it says so in its statement, as an instance parameter,
and a book that imports it must cite the result too, or import a proof of it.

**The key.** A cited result is named by its citation key, in the shared namespace `Cited`
: the source's key, an identifier as a
bibliography names a work (`KhotNaor2009`, `HardyWright`, `Euclid.ElementsIX`), then the item,
its words lowercased and every run of other characters an underscore (`Theorem 3.8` is
`theorem_3_8`, `Proposition 20` is `proposition_20`). Two books that cite the same item of the
same source name the same class, and the second must state what the first states.

**Notions.** A citation whose conclusion is the word layer `there exist(s) …` introduces the
notions it names, as a structure's axioms do: "(cited: HardyWright, Theorem 263) there exists
μ : ℕ → ℤ such that …" is a class with the data field `μ`, beside the field that states the
property (resolution 15). An existence written as a formula, `Then ∃ p, …`, stays a proposition.

**Discharge.** Another book, or a later part of this one, proves a cited result with an adaptor
line, `Theorem 3.8 of KhotNaor2009 is proved by thm_5_1.`, which declares an instance of the class
(`ArtaReader.Theories`). Where it is imported, instance synthesis supplies the class, so a theorem
that uses the cited result no longer takes it as a parameter. A discharge whose own theorem cites
other results is an instance with those parameters: a partial discharge, which proves the result
once they are proved. Discharges that prove two results from each other prove neither, since
instance synthesis cannot close the cycle.

**The book's own results.** A book that transcribes a work declares its source key,
`arta_book source Axler2024` (`sourceOf?`), so that a citation of that key is the book citing
itself, a forward reference, as Axler's chapter 2 cites his 4.8. Each module checks its own text;
that every such citation is discharged somewhere in the book is checked over the whole book, by
`arta-lean dev citations` (`ArtaReader.CitedCheck`).

**Conjectures.** A `Conjecture` heading is a `Prop` definition, and a result that rests on it says
so in its statement, `Suppose RH.`, as an ordinary hypothesis. ArtaReader records which definitions
are conjectures, so that `arta-lean check` reports the results that suppose one.

**Reports.** What a theorem rests on is read from its type (`standingOf`): its cited parameters,
and the conjectures it supposes. `arta-lean check` lists them for each theorem of the file, and, for
each discharge a proof uses, the cited result it proves.
-/

namespace Arta.Cited

open Lean Meta

/-- The three axioms of Lean's logic, which every proof may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether a proof may rest on the axiom `name`, as `arta-lean check` judges it: only the standard
axioms. A cited result is a class parameter, never an axiom. The environment is kept in the
signature for the validator's call sites. -/
def isAdmissibleAxiom (_env : Environment) (name : Name) : Bool :=
  standardAxioms.contains name

/-- A cited result's citation: the source's key, the item within it, and whether it introduces
notions (a data class) rather than stating a proposition. -/
structure Citation where
  source : Name
  item : String
  data : Bool := false
  deriving Inhabited, BEq, Repr

/-- How the report writes a citation: `KhotNaor2009, Theorem 3.8`. -/
def Citation.text (c : Citation) : String :=
  s!"{c.source}, {c.item}"

/-- The item's part of a key: its words lowercased, every run of other characters one
underscore, none leading or trailing. `Theorem 3.8` is `theorem_3_8`. -/
def itemKey (item : String) : String := Id.run do
  let mut out := ""
  let mut gap := false
  for c in item.toList do
    if c.isAlphanum then
      if gap && !out.isEmpty then out := out.push '_'
      out := out.push c.toLower
      gap := false
    else gap := true
  return out

/-- The class that names the item `item` of the source `source`: `Cited.<source>.<item key>`. -/
def classOf (source : Name) (item : String) : Name :=
  Name.str (`Cited ++ source) (itemKey item)

/-- A record of what results may rest on. -/
inductive Entry where
  /-- The class `cls` states the result cited at `citation`. -/
  | cited (cls : Name) (citation : Citation)
  /-- The instance `inst`, declared by an adaptor line, proves the cited result `cls` by the theorem
  `proof`. -/
  | discharged (cls : Name) (inst : Name) (proof : Name)
  /-- The definition `name` is a conjecture. -/
  | conjecture (name : Name)
  /-- The book module `module` transcribes the work whose source key is `source`, so that a
  citation of `source` in the book cites the book itself (`arta_book source Axler2024`). -/
  | source (module : Name) (source : Name)
  deriving Inhabited

/-- The cited results, their discharges and the conjectures of the imported modules and this one. -/
structure State where
  citations : NameMap Citation := {}
  /-- The instances that discharge each cited result, in the order they were declared. -/
  discharges : NameMap (Array Name) := {}
  /-- Each discharging instance, with the result it discharges and the theorem that proves it. -/
  dischargers : NameMap (Name × Name) := {}
  conjectures : NameSet := {}
  /-- Each book module that declares its source key, with the key. -/
  sources : NameMap Name := {}
  deriving Inhabited

/-- `state` with `entry` recorded. -/
def State.record (state : State) : Entry → State
  | .cited cls citation => { state with citations := state.citations.insert cls citation }
  | .discharged cls inst proof =>
    { state with
      discharges := state.discharges.insert cls ((state.discharges.getD cls #[]).push inst)
      dischargers := state.dischargers.insert inst (cls, proof) }
  | .conjecture name => { state with conjectures := state.conjectures.insert name }
  | .source module source => { state with sources := state.sources.insert module source }

initialize extension : SimplePersistentEnvExtension Entry State ←
  registerSimplePersistentEnvExtension {
    addEntryFn := State.record
    addImportedFn := fun modules =>
      modules.foldl (init := {}) fun state entries => entries.foldl State.record state
  }

/-- The citation of the class `cls`, if it states a cited result. -/
def citation? (env : Environment) (cls : Name) : Option Citation :=
  (extension.getState env).citations.find? cls

/-- Whether the class `cls` states a cited result. -/
def isCitedClass (env : Environment) (cls : Name) : Bool :=
  (citation? env cls).isSome

/-- The instances that discharge the cited result `cls`. -/
def dischargesOf (env : Environment) (cls : Name) : Array Name :=
  (extension.getState env).discharges.getD cls #[]

/-- The cited result the instance `inst` discharges, with the theorem that proves it, if it is a
discharge. -/
def discharged? (env : Environment) (inst : Name) : Option (Name × Name) :=
  (extension.getState env).dischargers.find? inst

/-- Whether the definition `name` is a conjecture. -/
def isConjecture (env : Environment) (name : Name) : Bool :=
  (extension.getState env).conjectures.contains name

/-- The source key the book module `module` declares, if it declares one. -/
def sourceOf? (env : Environment) (module : Name) : Option Name :=
  (extension.getState env).sources.find? module

/-- Record an entry. -/
def record {m : Type → Type} [Monad m] [MonadEnv m] (entry : Entry) : m Unit :=
  modifyEnv (extension.addEntry · entry)

/-- What a theorem rests on beyond its own proof, read from its statement. -/
structure Standing where
  /-- The cited results it takes as parameters, in the order of its parameters. -/
  cited : Array Name := #[]
  /-- The conjectures it supposes, in the order of its parameters. -/
  conjectures : Array Name := #[]
  /-- The other conjectures that a formula it supposes speaks of, as `RH ∧ p` and `¬ RH` do. -/
  conjecturesWithin : Array Name := #[]
  deriving Inhabited, BEq, Repr

/-- The class or definition a parameter's type applies, if any. -/
private def headOf (type : Expr) : Option Name :=
  type.consumeMData.getAppFn.constName?

/-- Reduce a parameter type, including opaque aliases. This is a disclosure view only: an
opaque value is not a definitional equality used to construct a proof. -/
partial def premiseType (type : Expr) : MetaM Expr := do
  let type ← withTransparency .all (whnf type)
  let head := type.getAppFn
  if let .const name levels := head then
    if let some info@(.opaqueInfo _) := (← getEnv).find? name then
      return ← premiseType ((← instantiateValueLevelParams info levels
        (allowOpaque := true)).beta type.getAppArgs)
  if let .proj structure_ index value := head then
    let value' ← premiseType value
    if value' != value then
      return ← premiseType (mkAppN (.proj structure_ index value') type.getAppArgs)
  return type

/-- The cited class a parameter's type unfolds to, regardless of alias transparency. -/
def citedClass? (type : Expr) : MetaM (Option Name) := do
  let some head := headOf (← premiseType type) | return none
  return if isCitedClass (← getEnv) head then some head else none

/-- What is `sought`, a cited class or a conjecture, among the constants reachable from a parameter type.
Inspect all expression positions (including
connectives, functions and equalities), definition and opaque values, and constructor field
types and result indices, including structure and class parents. Stop at what is sought: its
own statement is no additional premise. The visited set bounds recursive definitions and recursive fields;
no theorem proofs are unfolded. This conservative graph is local to this traversal. -/
private def reachableFrom (env : Environment) (sought : Name → Bool) (roots : List Name) :
    Array Name := Id.run do
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut found := #[]
  repeat
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if sought name then
      found := found.push name
      continue
    let some info := env.find? name | continue
    match info with
    | .defnInfo value => pending := value.value.getUsedConstants.toList ++ pending
    | .opaqueInfo value => pending := value.value.getUsedConstants.toList ++ pending
    | .inductInfo value =>
      for ctor in value.ctors do
        if let some constructor := env.find? ctor then
          pending := constructor.type.getUsedConstants.toList ++ pending
    | _ => pure ()
  return found

/-- A query for cited classes reachable from a premise type, except through the `disclosed` free
variables: the statement's own cited parameters, whose citations its report already gives. -/
abbrev Reachability := FVarIdSet → Expr → MetaM (Array Name)

private abbrev PotentialClasses := List Name → MetaM (Array Name)

/-- Include local types and let values in the conservative constant graph. The graph cannot
inspect free variables itself; omitting this closure could prune a real cited premise. A
`disclosed` variable is not followed, as the precise walk does not follow it. -/
private def potentialRoots (disclosed : FVarIdSet) (expression : Expr) : MetaM (List Name) := do
  let mut pending := [expression]
  let mut visited : FVarIdSet := {}
  let mut roots : Array Name := #[]
  let mut constants : NameSet := {}
  repeat
    let next :: rest := pending | break
    pending := rest
    for name in next.getUsedConstants do
      unless constants.contains name do
        constants := constants.insert name
        roots := roots.push name
    for id in (collectFVars {} next).fvarIds do
      if visited.contains id || disclosed.contains id then continue
      visited := visited.insert id
      let decl ← id.getDecl
      pending := decl.type :: pending
      if let some value := decl.value? then pending := value :: pending
  return roots.toList

private structure ReachabilityState where
  seen : Std.HashSet Expr := {}
  found : Array Name := #[]

private def addClasses (state : IO.Ref ReachabilityState) (classes : Array Name) : IO Unit :=
  state.modify fun s =>
    let found := classes.foldl
      (fun found cls => if found.contains cls then found else found.push cls) s.found
    { s with found }

private partial def cleanBetaHead (expression : Expr) : Expr :=
  let next := expression.consumeMData.headBeta.consumeMData
  if next == expression then next else cleanBetaHead next

/-- Follow actual applications, rather than treating a definition's unused generic cited
parameter as a fresh premise. The constant graph prunes citation-free subexpressions. When a
declaration recurs along a path, its arguments keep their exact walk and the graph stands in for
the declaration alone: a nested quantifier re-enters `Exists` without being recursion, and the
graph of the whole expression would read a closed discharge's generic parameter as a premise. -/
private partial def visitPremise (env : Environment) (potential : PotentialClasses)
    (disclosed : FVarIdSet) (state : IO.Ref ReachabilityState) (active : NameSet)
    (expression : Expr) : MetaM Unit := do
  let expression := cleanBetaHead expression
  if (← state.get).seen.contains expression then return
  state.modify fun s => { s with seen := s.seen.insert expression }
  if let .const name _ := expression.getAppFn then
    if isCitedClass env name then
      addClasses state #[name]
      return
  let possible ← potential (← potentialRoots disclosed expression)
  if possible.isEmpty then return
  if let .const name levels := expression.getAppFn then
    if let some info := env.find? name then
      match info with
      | .defnInfo _ | .opaqueInfo _ =>
        if active.contains name then
          for arg in expression.getAppArgs do visitPremise env potential disclosed state active arg
          addClasses state (← potential [name])
          return
        let value ← instantiateValueLevelParams info levels (allowOpaque := true)
        visitPremise env potential disclosed state (active.insert name)
          (value.beta expression.getAppArgs)
        return
      | .inductInfo inductive_ =>
        for arg in expression.getAppArgs do visitPremise env potential disclosed state active arg
        if active.contains name then
          addClasses state (← potential [name])
          return
        let active := active.insert name
        let parameters := expression.getAppArgs.take inductive_.numParams
        for constructorName in inductive_.ctors do
          let constructor ← getConstInfo constructorName
          let mut fields := constructor.instantiateTypeLevelParams levels
          for parameter in parameters do
            if let .forallE _ _ body _ := fields then
              fields := body.instantiate1 parameter
          forallTelescope fields fun fields resultType => do
            for field in fields do
              visitPremise env potential disclosed state active (← inferType field)
            -- An index can identify an abstract premise with a cited class, without a field.
            for index in resultType.consumeMData.getAppArgs.drop inductive_.numParams do
              visitPremise env potential disclosed state active index
        return
      | _ =>
        -- Closed theorem proofs and constructor/recursor metadata are not fresh premises.
        for arg in expression.getAppArgs do visitPremise env potential disclosed state active arg
        return
  if let .proj _ _ _ := expression.getAppFn then
    let reduced ← premiseType expression
    if reduced != expression then
      visitPremise env potential disclosed state active reduced
      return
  match expression with
  | .forallE name domain body kind | .lam name domain body kind =>
    visitPremise env potential disclosed state active domain
    withLocalDecl name kind domain fun bound =>
      visitPremise env potential disclosed state active (body.instantiate1 bound)
  | .letE _ _ value body _ =>
    visitPremise env potential disclosed state active (body.instantiate1 value)
  | .app function argument =>
    visitPremise env potential disclosed state active function
    visitPremise env potential disclosed state active argument
  | .proj _ _ value => visitPremise env potential disclosed state active value
  | .fvar id =>
    if disclosed.contains id then return
    let decl ← id.getDecl
    visitPremise env potential disclosed state active (decl.value?.getD decl.type)
  | _ => pure ()

private def reachableUsing (potential : PotentialClasses) : Reachability := fun disclosed type => do
  let state ← IO.mkRef ({} : ReachabilityState)
  visitPremise (← getEnv) potential disclosed state {} type
  return (← state.get).found

/-- Reachability in the current environment, without sharing results between queries. -/
def currentReachability : Reachability := fun disclosed type => do
  let env ← getEnv
  reachableUsing (fun roots => pure (reachableFrom env (isCitedClass env) roots)) disclosed type

/-- Share only the pure conservative graph during one computation in a fixed environment.
Its complete input is the ordered constant list, including local types and let values.
Actual argument-sensitive traversals remain uncached. The cache ends with `k`. -/
def withReachabilityCache {α : Type} (k : Reachability → MetaM α) : MetaM α := do
  let env ← getEnv
  let cache ← IO.mkRef ({} : Std.HashMap (List Name) (Array Name))
  k (reachableUsing fun roots => do
    if let some found := (← cache.get).get? roots then return found
    let found := reachableFrom env (isCitedClass env) roots
    cache.modify (·.insert roots found)
    return found)

/-- `found` with each class of `more` it lacks, in order. -/
private def withClasses (found more : Array Name) : Array Name :=
  more.foldl (fun found cls => if found.contains cls then found else found.push cls) found

/-- The cited classes the arguments of a cited premise `type`, exactly a cited class, reach
other than through `disclosed`. A cited class instantiated at another cited result supposes that
result too: `Cited.Src.theorem_2 Cited.HardyWright.theorem_418` states 418. -/
def argumentClasses (type : Expr) (reachable : Reachability := currentReachability)
    (disclosed : FVarIdSet := {}) : MetaM (Array Name) := do
  (← premiseType type).getAppArgs.foldlM (init := #[]) fun found argument => do
    return withClasses found (← reachable disclosed argument)

/-- The cited classes other than its own that a cited premise `type`, exactly a cited class,
packages, other than through `disclosed`: those its arguments reach, and those its fields and
parents reach at those arguments. A notion "there exists T : Prop such that T ↔ HW 418"
packages 418, so supposing `T` supposes 418. -/
def packagedClasses (type : Expr) (reachable : Reachability := currentReachability)
    (disclosed : FVarIdSet := {}) : MetaM (Array Name) := do
  let type ← premiseType type
  let .const cls levels := type.getAppFn | return #[]
  let some (.inductInfo info) := (← getEnv).find? cls | return #[]
  let arguments := type.getAppArgs
  let mut found ← argumentClasses type reachable disclosed
  for constructorName in info.ctors do
    let mut fields := (← getConstInfo constructorName).instantiateTypeLevelParams levels
    for parameter in arguments.take info.numParams do
      if let .forallE _ _ body _ := fields then fields := body.instantiate1 parameter
    found ← forallTelescope fields fun fields resultType => do
      let mut found := found
      for field in fields do found := withClasses found (← reachable disclosed (← inferType field))
      for index in resultType.consumeMData.getAppArgs.drop info.numParams do
        found := withClasses found (← reachable disclosed index)
      return found
  return found.filter (· != cls)

/-- Exact cited premises retain their citation after reduction, followed by the classes their
arguments reach (`argumentClasses`). Otherwise disclose the reachable classes. A book must refuse
either kind of packaging. -/
def premiseClasses (type : Expr) (reachable : Reachability := currentReachability) :
    MetaM (Array Name) := do
  if let some cls ← citedClass? type then
    return withClasses #[cls] (← argumentClasses type reachable)
  reachable {} type

/-- Whether a parameter reaches a cited class without being exactly a cited class, or is a
cited class whose arguments reach one, other than through `disclosed`, the statement's own cited
parameters. "Suppose μ 2 = 0" of a cited notion `μ` reaches its class only through the
parameter that cites it, so it packages nothing. -/
def isNestedPremise (type : Expr) (reachable : Reachability := currentReachability)
    (disclosed : FVarIdSet := {}) : MetaM Bool := do
  if (← citedClass? type).isSome then
    return !(← argumentClasses type reachable disclosed).isEmpty
  return !(← reachable disclosed type).isEmpty

/-- The parameters among `xs` whose types are exactly cited classes that package
(`packagedClasses`) only the classes of other such parameters: the statement's own cited
premises, whose citations its report discloses, so that a premise about one supposes nothing
undisclosed. A premise about a notion that packages another cited class, which the statement
does not take itself, is judged as any premise. The set grows from the parameters that package
nothing, so that two which package each other do not vouch for each other. -/
def citedBinders (xs : Array Expr) (reachable : Reachability := currentReachability) :
    MetaM FVarIdSet := do
  let cited ← xs.filterMapM fun x => do return (← citedClass? (← inferType x)).map (x, ·)
  let mut disclosed : FVarIdSet := {}
  let mut classes : NameSet := {}
  repeat
    let mut grown := false
    for (x, cls) in cited do
      if disclosed.contains x.fvarId! then continue
      let packaged ← packagedClasses (← inferType x) reachable disclosed
      if packaged.all classes.contains then
        disclosed := disclosed.insert x.fvarId!
        classes := classes.insert cls
        grown := true
    if !grown then break
  return disclosed

/-- Whether `type` is a negation, `¬ P` or `a ≠ b`. Both unfold to `P → False`, but `P` is what the
conclusion denies, not a supposition: a theorem concluding `¬ RH` does not suppose `RH`. -/
private def isNegation (type : Expr) : Bool :=
  type.isAppOf ``Not || type.isAppOf ``Ne

/-- Run `k` on the premises the conclusion `conclusion` supposes once its lets are zeta-reduced
and its definitions unfolded at the current transparency, as `Suppose` would introduce them: the
binders `forallTelescopeReducing` adds, except that a negation is a conclusion to its end. A `let`
at the head of a statement, or an abbreviation of its conclusion, must not hide a premise that
the written-out statement shows. -/
partial def conclusionPremises {α : Type} (conclusion : Expr) (k : Array Expr → MetaM α) :
    MetaM α :=
  go conclusion #[]
where
  go (type : Expr) (premises : Array Expr) : MetaM α := do
    match ← whnfHeadPred type (fun e => return !isNegation e) with
    | .forallE name domain body info =>
      withLocalDecl name info domain fun premise =>
        go (body.instantiate1 premise) (premises.push premise)
    | _ => k premises

/-- Why a book refuses the premises of the statement `type`, one reason for each premise that
packages a cited result. A parameter may be a cited result itself, but may not otherwise reach
one, except through the statement's own cited parameters. A premise that only reducing the
conclusion reveals, behind a `let` or a definition, may not be a cited result or package one:
the report reads the parameters. -/
def packagedPremises (type : Expr) (reachable : Reachability := currentReachability) :
    MetaM (Array String) :=
  forallTelescope type fun xs conclusion => do
    let disclosed ← citedBinders xs reachable
    let shown (premise : Expr) : MetaM String := do return (← ppExpr premise).pretty 1000
    let mut found := #[]
    for x in xs do
      let premise ← inferType x
      if ← isNestedPremise premise reachable disclosed then
        found := found.push s!"a cited result reaches this theorem inside `{← shown premise}`: \
          take the cited result itself as a premise or heading"
    conclusionPremises conclusion fun hidden => do
      let mut found := found
      for x in hidden do
        let premise ← inferType x
        if (← citedClass? premise).isSome || (← isNestedPremise premise reachable disclosed) then
          found := found.push s!"a cited result is supposed inside the statement's conclusion, \
            in `{← shown premise}`: take the cited result itself as a premise or heading"
      return found

/-- The section variables introduced by cited headings, by `Command.Scope.varUIds`. The marker
is local to the heading's section, like the variable itself; a handwritten variable of the same
class is not evidence that the reader saw the cited statement. -/
initialize citedVariables : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    addEntry := NameSet.insert
    initial := {}
  }

/-- Whether the section variable `uid` was introduced by a cited heading in this scope. -/
def isCitedVariable (env : Environment) (uid : Name) : Bool :=
  (citedVariables.getState env).contains uid

/-- What the statement `type` rests on: every cited class reachable from each premise's type, each
conjecture that is a premise, and each that a premise speaks of. The premises are the parameters, then
those that reducing the conclusion reveals (`conclusionPremises`), which stops at a negation: concluding
`¬ RH` does not suppose `RH`. -/
def standingOf (type : Expr) (reachable : Reachability := currentReachability) : MetaM Standing := do
  let env ← getEnv
  let anyConjecture := !(extension.getState env).conjectures.isEmpty
  forallTelescope type fun xs conclusion => conclusionPremises conclusion fun hidden => do
    let mut standing : Standing := {}
    for x in xs ++ hidden do
      let type ← inferType x
      for cls in ← premiseClasses type reachable do
        unless standing.cited.contains cls do
          standing := { standing with cited := standing.cited.push cls }
      unless anyConjecture do continue
      let found := reachableFrom env (isConjecture env) type.getUsedConstants.toList
      if (headOf type).any found.contains then
        standing := { standing with conjectures := withClasses standing.conjectures found }
      else standing := { standing with conjecturesWithin := withClasses standing.conjecturesWithin found }
    return { standing with
      conjecturesWithin := standing.conjecturesWithin.filter (!standing.conjectures.contains ·) }

/-- The standing of the declaration `name`. -/
def standingOfDeclaration (name : Name) : MetaM Standing := do
  standingOf (← getConstInfo name).type

/-- The cited results whose discharges the declaration `name` uses, each with the theorem that
proves it, looking inside the auxiliary declarations Lean makes for it but not into other
results. -/
partial def dischargesUsed (env : Environment) (name : Name) : Array (Name × Name) :=
  let rec visit (pending : List Name) (seen : NameSet) (found : Array (Name × Name)) :
      Array (Name × Name) :=
    match pending with
    | [] => found
    | n :: rest =>
      if seen.contains n then visit rest seen found else
      let seen := seen.insert n
      match discharged? env n with
      | some discharge =>
        visit rest seen (if found.contains discharge then found else found.push discharge)
      | none =>
        let inner := if n == name || n.isInternalDetail then
            match env.find? n with
            | some info => (info.type.getUsedConstants ++
                ((info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])).toList
            | none => []
          else []
        visit (inner ++ rest) seen found
  visit [name] {} #[]

end Arta.Cited
