import Lean
import Lean.Replay
import Lean.Util.ForEachExpr

/-! Lean’s host operations for the core checker.
An interface exports theorem statements, transparent definitions and inductive packages.
Kernel environments are rebuilt with Lean's public, checked replay API. -/
namespace ArtaCore
open Lean Meta Elab Term

abbrev Signature := NameSet

/-- Syntactic declaration names, including a primitive projection's structure
name. No projection-function constant is invented for an `Expr.proj` node. -/
def constants (e : Expr) : NameSet :=
  runST fun region => do
    let found : ST.Ref region NameSet ← ST.mkRef {}
    e.forEach (ω := region) (m := ST region) fun node =>
      match node with
      | .const name _ | .proj name _ _ => found.modify (·.insert name)
      | _ => pure ()
    found.get

def freeVars (e : Expr) : FVarIdSet := (collectFVars {} e).fvarSet

/-- Bound names alone are ignored; metadata, binder information and all nodes remain. -/
partial def sameTerm : Expr → Expr → Bool
  | .bvar a, .bvar b => a == b
  | .fvar a, .fvar b => a == b
  | .mvar a, .mvar b => a == b
  | .sort a, .sort b => a.isEquiv b
  | .const a ls, .const b ms => a == b && ls.length == ms.length && (ls.zip ms).all (fun (u, v) => u.isEquiv v)
  | .app f a, .app g b => sameTerm f g && sameTerm a b
  | .lam _ a b i, .lam _ c d j => i == j && sameTerm a c && sameTerm b d
  | .forallE _ a b i, .forallE _ c d j => i == j && sameTerm a c && sameTerm b d
  | .letE _ a v b n, .letE _ c w d m => n == m && sameTerm a c && sameTerm v w && sameTerm b d
  | .lit a, .lit b => a == b
  | .mdata a e, .mdata b f => a == b && sameTerm e f
  | .proj a i e, .proj b j f => a == b && i == j && sameTerm e f
  | _, _ => false

/-- Visit bound names in the same order when reading the heading and when
putting its names on a copy of the imported conclusion. -/
private partial def mapBinderNamesM {m : Type → Type} [Monad m] (visit : Name → m Name)
    (e : Expr) : m Expr := do
  let e : Expr ← match e with
    | .lam n d b i => pure (.lam (← visit n) d b i)
    | .forallE n d b i => pure (.forallE (← visit n) d b i)
    | .letE n t v b d => pure (.letE (← visit n) t v b d)
    | other => pure other
  e.traverseChildren (mapBinderNamesM visit)

/-- Read the names on a source copy, in the order used by the chapter protocol. -/
def binderNames (e : Expr) : Array Name :=
  let collect (name : Name) : StateM (Array Name) Name := do
    modify (·.push name)
    return name
  ((mapBinderNamesM collect e).run #[]).2

def mapBinderNames (rename : Name → Name) (e : Expr) : Expr :=
  Id.run <| mapBinderNamesM (pure ∘ rename) e

def anonymousBinders : Expr → Expr := mapBinderNames fun _ => .anonymous

/-- A copy for binder lookup retains every non-name component of the kernel goal. -/
def withWrittenBinderNames (goal : Expr) (names : Array Name) : Except String Expr := do
  let next (_ : Name) : StateT (List Name) (Except String) Name := do
    let head :: tail ← get | throw "heading has fewer binder names than the verified conclusion"
    set tail
    return head
  let (written, []) ← (mapBinderNamesM next goal).run names.toList
    | throw "heading has more binder names than the verified conclusion"
  return written

/-- A quotation compares the written expression up to bound names and binder visibility.
Only the comparison of universe levels differs between lookup and the record check. -/
private def compareQuotedFormula {m : Type → Type} [Monad m] (levels : Level → Level → m Bool) :
    Expr → Expr → m Bool
  | .sort u, .sort v => levels u v
  | .const a us, .const b vs => do
    unless a == b && us.length == vs.length do return false
    (us.zip vs).allM fun (u, v) => levels u v
  | .app f a, .app g b
  | .lam _ f a _, .lam _ g b _
  | .forallE _ f a _, .forallE _ g b _ => do
    return (← compareQuotedFormula levels f g) && (← compareQuotedFormula levels a b)
  | .letE _ a v b n, .letE _ c w d k => do
    return n == k && (← compareQuotedFormula levels a c) &&
      (← compareQuotedFormula levels v w) && (← compareQuotedFormula levels b d)
  | .mdata a e, .mdata b f => do return a == b && (← compareQuotedFormula levels e f)
  | .proj a i e, .proj b j f => do return a == b && i == j && (← compareQuotedFormula levels e f)
  | a, b => pure (sameTerm a b)

def sameQuotedFormula (formula fact : Expr) : Bool :=
  Id.run (compareQuotedFormula (fun u v => pure (u.isEquiv v)) formula fact)

/-- Resolve the quotation in the original telescope. Trial assignments of native-open levels
belong only to this comparison. Even a successful lookup leaves the reading's levels open. -/
def quotedFact? (ctx : LocalContext) (formula : Expr) : MetaM (Option LocalDecl) :=
  ctx.findDeclRevM? fun fact => do
    if fact.isLet || fact.type.hasMVar then return none
    let agrees ← if formula.hasLevelMVar then withoutModifyingState do
      unless ← compareQuotedFormula isLevelDefEq formula fact.type do return false
      unless ← processPostponed (mayPostpone := false) do return false
      return sameQuotedFormula (← instantiateMVars formula) fact.type
    else pure (sameQuotedFormula formula fact.type)
    return if agrees then some fact else none

/-- Native recursors of one family member, including the first member's nested
auxiliary recursors. This is Lean's `numNested` naming convention. -/
def unitRecursors (value : InductiveVal) : Signature := Id.run do
  let primary := mkRecName value.name
  let mut recursors : Signature := {primary}
  if value.all.head? == some value.name then
    for index in [:value.numNested] do
      recursors := recursors.insert (primary.appendIndexAfter (index + 1))
  return recursors

/-- Inductive packages are indivisible in Lean's public kernel API. -/
def hostDependencies (ci : ConstantInfo) : NameSet := Id.run do
  let mut ds := constants ci.type
  if let .defnInfo v := ci then ds := ds ++ constants v.value
  match ci with
  | .inductInfo v =>
    for n in v.all ++ v.ctors do ds := ds.insert n
    ds := ds ++ unitRecursors v
  | .ctorInfo v => ds := ds.insert v.induct
  | .recInfo v =>
    for n in v.all do ds := ds.insert n
    for r in v.rules do ds := ds.insert r.ctor
  | .quotInfo _ => ds := ds.insert ``Eq
  | _ => pure ()
  return ds

partial def closureWith (dependencies : ConstantInfo → NameSet) (env : Environment) (seeds : Signature) : Except String Signature := do
  let mut seen : Signature := {}
  let mut todo := seeds.toList
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    let some ci := env.toKernelEnv.find? n | throw s!"signature names unknown constant {n}"
    seen := seen.insert n
    for d in dependencies ci do
      if !seen.contains d then todo := d :: todo
  return seen

/-- The declaration unit contains the entire mutual family and its native
recursors. Structure metadata supplies direct and auxiliary parent projections;
ordinary theorems in the same namespace are not members of the unit. -/
def declarationUnit (env : Environment) (owner : Name) : Signature := Id.run do
  let some (.inductInfo root) := env.toKernelEnv.find? owner | return {}
  let mut members : Signature := {}
  for name in root.all do
    let some (.inductInfo family) := env.toKernelEnv.find? name | continue
    members := members.insert name ++ unitRecursors family
    for constructor in family.ctors do members := members.insert constructor
    if let some record := getStructureInfo? env name then
      for field in record.fieldInfo do members := members.insert field.projFn
      for parent in record.parentInfo do members := members.insert parent.projFn
  return members

/-- Auxiliary parent projections have public metadata but no constructor link.
Their source argument follows the recorded number of parameters. -/
private def auxiliaryProjectionOwner? (env : Environment) (ci : ConstantInfo) : Option Name := do
  let info ← env.getAuxParentProjectionInfo? ci.name
  let sourceBinder ← (List.range info.numParams).foldlM (init := ci.type) fun type _ =>
    match type with
    | .forallE _ _ body _ => some body
    | _ => none
  match sourceBinder with
  | .forallE _ sourceType _ _ => sourceType.getAppFn.constName?
  | _ => none

def constantUnit (env : Environment) (ci : ConstantInfo) : Signature :=
  match ci with
  | .quotInfo _ => {``Quot, ``Quot.mk, ``Quot.ind, ``Quot.lift}
  | .inductInfo value => declarationUnit env value.name
  | .ctorInfo value => declarationUnit env value.induct
  | .recInfo value =>
    match value.all.head? with
    | some owner => declarationUnit env owner
    | none => {}
  | _ =>
    let projectionOwner := do
      let info ← env.getProjectionFnInfo? ci.name
      let .ctorInfo constructor ← env.toKernelEnv.find? info.ctorName | none
      pure constructor.induct
    match projectionOwner <|> auxiliaryProjectionOwner? env ci with
    | some owner => declarationUnit env owner
    | none => {}

/-- Closure: types, transparent values and complete declaration units. -/
def sourceDependencies (env : Environment) (ci : ConstantInfo) : Signature :=
  constants ci.type ++ constantUnit env ci ++ match ci with
    | .defnInfo value => constants value.value
    | _ => {}

def closure (env : Environment) (seeds : Signature) : Except String Signature :=
  closureWith (sourceDependencies env) env seeds

/-- An immutable memo entry for one ambient environment. A cached scope can
only contain the result of running the ordinary closure on these seeds. -/
structure SignatureClosure (ambient : Environment) where
  seeds : Signature
  scope : Signature
  verified : closure ambient seeds = .ok scope

/-- Imported opaque results are assumptions of the interface, not transparent proofs. -/
def interfaceConstant : ConstantInfo → ConstantInfo
  | .thmInfo v => .axiomInfo (mkAxiomValEx v.name v.levelParams v.type false)
  | .opaqueInfo v => .axiomInfo (mkAxiomValEx v.name v.levelParams v.type v.isUnsafe)
  | ci => ci

def replaySignature (ambient : Environment) (sig : Signature) : IO Environment := do
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for n in sig do
    let some ci := ambient.toKernelEnv.find? n | throw <| IO.userError s!"unknown {n}"
    cs := cs.insert n (interfaceConstant ci)
  (← mkEmptyEnvironment).replay cs

/-- A telescope contains genuine Lean local declarations in source order. -/
abbrev Telescope := LocalContext

/-- Contextual declarations carry metavariables too. Consume existing
assignments without performing elaboration or consulting derivation records. -/
def instantiateReadingTelescope (ctx : Telescope) : MetaM Telescope :=
  ctx.foldlM (init := ctx) fun telescope declaration => do
    let type ← instantiateMVars declaration.type
    if type.hasExprMVar then throwError "unresolved written telescope type"
    let declaration := declaration.setType type
    let declaration ← match declaration.value? (allowNondep := true) with
      | none => pure declaration
      | some value => do
        let value ← instantiateMVars value
        if value.hasExprMVar then throwError "unresolved written telescope value"
        pure (declaration.setValue value)
    return telescope.modifyLocalDecl declaration.fvarId fun _ => declaration

def restrictTelescope (ctx : Telescope) (keep : FVarIdSet) (goal : Expr) : Telescope := Id.run do
  let mut needed := keep.union (freeVars goal)
  let mut changed := true
  while changed do
    changed := false
    for d in ctx do
      if needed.contains d.fvarId then
        let deps := (freeVars d.type).union (d.value?.map freeVars |>.getD {})
        for dep in deps do
          if !needed.contains dep then
            needed := needed.insert dep
            changed := true
  return ctx.foldl (init := {}) fun acc d =>
    if needed.contains d.fvarId then acc.addDecl d else acc

/-- The choice made by a written contradiction ending in its sealed telescope. -/
inductive ContradictionSelection where
  | pair (partner : Nat) (order : Bool) (latestPath partnerPath : Array Bool)
  | list (negator : Nat) (positive : Option Nat)
  | inspection
  deriving Inhabited

/-- One universe vector per constant occurrence of a native reading, in preorder.
No expression, carrier, implicit term, proof, or instance witness is recorded. -/
structure RecordedReading where
  source : String
  levels : Array (List Level)
  deriving Inhabited

/-- A successful judgment, retained only when a caller requests a derivation export. -/
structure CheckedJudgment where
  path : Array Nat
  rule : String
  signature : Signature
  telescope : Telescope
  equationMarks : Array (FVarId × FVarId) := #[]
  /-- The facts selected by the written reason, in citation order. -/
  citedFacts : Array FVarId := #[]
  contradiction : Option ContradictionSelection := none
  inductionSubject : Option RecordedReading := none
  goal : Expr
  value : Expr

/-- Prop-valued instance arguments inserted by host reading, including their
full terms so an export shows every constant rather than just the class. -/
structure ReadInstance where
  source : String
  telescope : Telescope
  callee : Expr
  argument : Expr
  domain : Expr

/-- A rule head records its complete universe vector, even when empty. -/
structure ConstantInstance where
  path : Array Nat
  name : Name
  levels : List Level
  ordinal : Nat := 0
  deriving Inhabited

/-- Visit occurrences, including repeated subterms, rather than a shared DAG.
Applications visit function then argument; binders visit type then body;
lets visit type, value, then body; metadata and projections visit their body. -/
def constantUniverseOccurrences (term : Expr) : Array (Name × List Level) :=
  visit term #[]
where
  visit (term : Expr) (vectors : Array (Name × List Level)) : Array (Name × List Level) :=
    match term with
    | .const name levels => vectors.push (name, levels)
    | .app f a => visit a (visit f vectors)
    | .lam _ type body _ | .forallE _ type body _ => visit body (visit type vectors)
    | .letE _ type value body _ => visit body (visit value (visit type vectors))
    | .mdata _ value | .proj _ _ value => visit value vectors
    | _ => vectors

/-- The record omits names: those are determined by the native reading. -/
def constantUniverseVectors (term : Expr) : Array (List Level) :=
  (constantUniverseOccurrences term).map fun (_, levels) => levels.map Level.normalize

/-- A reading's context is part of its elaborated result. Let values include
nondependent declarations so no hidden contextual expression remains open. -/
def telescopeHasMVars (ctx : Telescope) : Bool :=
  ctx.any fun declaration => declaration.type.hasMVar ||
    (declaration.value? (allowNondep := true)).any Expr.hasMVar

/-- The input and output of an isolated native elaboration share the same
open universes and any equations Lean postponed between them. -/
structure NativeObservation where
  input : Expr
  term : Expr
  universeEquations : Array (Level × Level)

/-- Every expression that leaves a reading has concrete universes, including
sorts that have no entry of their own in a constant-occurrence record. -/
structure ClosedExpression where
  term : Expr
  noMVars : term.hasMVar = false

/-- The term and both inputs of a sealed reading are independent of the
metavariable context in which Lean elaborated this particular string. -/
structure Reading extends ClosedExpression where
  ambient : Environment
  source : String
  telescope : Telescope
  /-- The fuzzer's isolated, pre-record pattern. Its level variables are
  matched using fresh copies and are never consulted by the checker. -/
  independent : Option (Except String NativeObservation) := none
  stated : Bool := false
  expected : Option Expr := none
  noTelescopeMVars : telescopeHasMVars telescope = false
  noExpectedMVars : expected.any Expr.hasMVar = false

/-- Native elaboration has kernel infrastructure but no derivation inputs. -/
structure ReadingState where
  environments : Array (Signature × Environment) := #[]
  kernelCalls : Nat := 0
  replayMillis : Nat := 0
  readInstances : Array ReadInstance := #[]
  deriving Inhabited

abbrev ReadM := StateRefT ReadingState TermElabM

structure HostCache where
  environments : Array (Signature × Environment) := #[]
  /-- Present only while measuring the frozen artifact's closure inputs. -/
  closureInputs : Option (Array Signature) := none
  kernelCalls : Nat := 0
  replayMillis : Nat := 0
  usedLeaves : Array (Array Nat) := #[]
  generatedLeaves : Array (Array Nat × Expr) := #[]
  generatedNames : Array (Array Nat × Name) := #[]
  leafRequirements : Array (Array Nat × Signature) := #[]
  sentences : Array (Array Nat × Nat) := #[]
  judgments : Array CheckedJudgment := #[]
  leafInputs : Array CheckedJudgment := #[]
  readInstances : Array ReadInstance := #[]
  usedConstantInstances : Array Nat := #[]
  constantInstances : Array ConstantInstance := #[]
  constantCalls : Array (Array Nat × Name) := #[]
  generatedConstantInstances : Array ConstantInstance := #[]
  completedReadings : Array Reading := #[]
  readingInstances : Option (Array RecordedReading) := none
  /-- Only theorem headings generalize native-open universe levels.
  An artifact judgment always supplies occurrence records. -/
  generalizeOpenLevels : Bool := false
  readingCursor : Nat := 0
  universeParams : List Name := []
  deriving Inhabited

abbrev CheckM := StateRefT HostCache TermElabM

/-- Instantiation consumes existing assignments only. A derivation cannot ask
its checker to choose a universe, including an otherwise unconstrained level. -/
def requireUniverseInstance (e : Expr) : CheckM Expr := do
  let e ← instantiateMVars e
  if e.hasLevelMVar then throwError "unresolved recorded universe instance"
  return e

/-- Universe parameters visible in a heading or local telescope. -/
def universeParameters (ctx : Telescope) (goal : Expr) : List Name := Id.run do
  let mut found := collectLevelParams {} goal
  for d in ctx do
    found := collectLevelParams found d.type
    if let some value := d.value? then found := collectLevelParams found value
  return found.params.toList

private def checkRecordedLevel (parameters : List Name) : Level → Except String Unit
  | .zero => pure ()
  | .succ level => checkRecordedLevel parameters level
  | .max left right | .imax left right => do
    checkRecordedLevel parameters left
    checkRecordedLevel parameters right
  | .param name => unless parameters.contains name do
      throw s!"recorded universe parameter outside item context: {name}"
  | .mvar _ => throw "unresolved recorded universe instance"

/-- Check every occurrence, including constants under binders and metadata.
The Expr itself is the record for supplied data and closer witnesses. -/
def checkRecordedUniverses (ambient : Environment) (parameters : List Name) (e : Expr) : CheckM Unit := do
  if e.hasExprMVar then throwError "unresolved recorded term"
  e.forEach fun node => do
    let levels ← match node with
      | .const name levels =>
        let some info := ambient.toKernelEnv.find? name |
          throwError "recorded constant is unknown: {name}"
        unless levels.length == info.levelParams.length do
          throwError "wrong number of recorded universe levels for {name}: expected {info.levelParams.length}, got {levels.length}"
        pure levels
      | .sort level => pure [level]
      | _ => pure []
    for level in levels do
      if let .error message := checkRecordedLevel parameters level then throwError "{message}"

def closed (env : Environment) (sig : Signature) : CheckM Signature :=
  match closure env sig with
  | .ok s => pure s
  | .error e => throwError "{e}"

/-- Avoid allocating identical signature lists on repeated checks in one scope. -/
def sameSignature (a b : Signature) : Bool :=
  withPtrEq a b (fun _ => a.size == b.size && a.toList == b.toList) (by
    intro h
    subst b
    simp)

def kernelEnv (ambient : Environment) (sig : Signature) : CheckM Environment := do
  for (s, env) in (← get).environments do
    if sameSignature s sig then return env
  let start ← IO.monoMsNow
  let support ← match closureWith hostDependencies ambient sig with
    | .ok support => pure support
    | .error e => throwError "{e}"
  let env ← replaySignature ambient support
  let elapsed := (← IO.monoMsNow) - start
  modify fun st => { st with
    environments := st.environments.push (sig, env)
    replayMillis := st.replayMillis + elapsed }
  return env

/-- H1 is checked explicitly as kernel debug APIs assume a well-formed local context. -/
def ensureScoped (sig : Signature) (ctx : Telescope) (e : Expr) : CheckM Unit := do
  if e.hasMVar || e.hasLooseBVars then throwError "unresolved or loose variable in {e} ({repr e})"
  for n in constants e do
    unless sig.contains n do throwError "constant outside signature: {n}"
  for id in freeVars e do
    unless (ctx.find? id).isSome do throwError "fact or variable outside telescope: {id.name}"

def infer (ambient : Environment) (sig : Signature) (ctx : Telescope) (e : Expr) : CheckM Expr := do
  ensureScoped sig ctx e
  let env ← kernelEnv ambient sig
  modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
  match Kernel.check env ctx e with
  | .ok ty =>
    ensureScoped sig ctx ty
    pure ty
  | .error ex => throwError "{ex.toMessageData {}}"

def equivalent (ambient : Environment) (sig : Signature) (ctx : Telescope)
    (a b : Expr) : CheckM Bool := do
  let _ ← infer ambient sig ctx a
  let _ ← infer ambient sig ctx b
  let env ← kernelEnv ambient sig
  modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
  match Kernel.isDefEq env ctx a b with
  | .ok v => pure v
  | .error ex => throwError "{ex.toMessageData {}}"

def typed (ambient : Environment) (sig : Signature) (ctx : Telescope)
    (e ty : Expr) : CheckM Unit := do
  let actual ← infer ambient sig ctx e
  unless ← equivalent ambient sig ctx actual ty do
    throwError "kernel type mismatch: {e} has {actual}, expected {ty}"

def proposition (ambient : Environment) (sig : Signature) (ctx : Telescope)
    (e : Expr) : CheckM Bool := do
  let ty ← infer ambient sig ctx e
  equivalent ambient sig ctx ty (.sort .zero)

def restrictFacts (ambient : Environment) (sig : Signature) (ctx : Telescope)
    (keep : FVarIdSet) (goal : Expr) : CheckM Telescope := do
  let mut initial := keep
  for d in ctx do
    if d.isLet || !(← proposition ambient sig ctx d.type) then
      initial := initial.insert d.fvarId
  return restrictTelescope ctx initial goal

def telescopeConstants (ctx : Telescope) (goal : Expr) : Signature :=
  ctx.foldl (init := constants goal) fun s d =>
    s ++ constants d.type ++ (d.value?.map constants |>.getD {})

/-- Every local declaration is checked in its telescopePrefix, including an unused definition. -/
def wellFormed (ambient : Environment) (sig : Signature) (ctx : Telescope) : CheckM Unit := do
  let mut telescopePrefix : Telescope := {}
  for d in ctx do
    let ty ← infer ambient sig telescopePrefix d.type
    let env ← kernelEnv ambient sig
    modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
    let reduced ← match Kernel.whnf env telescopePrefix ty with
      | .ok e => pure e
      | .error ex => throwError "{ex.toMessageData {}}"
    unless reduced.isSort do throwError "local type is not a type"
    if let some v := d.value? then typed ambient sig telescopePrefix v d.type
    telescopePrefix := telescopePrefix.addDecl d

end ArtaCore
