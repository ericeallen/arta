module
public import ArtaEngine.Rules.Parts

/-!
# Case Analysis and Induction Planning (`Cases`)

Plans and assembles the `Cases` proof step for any registered eliminator (such as structural
induction, disjunction elimination, or a principle carrying a side condition). The module
implements dependent motive synthesis with automatic generalization of context entries that depend
on the scrutinee targets.

**Design choices:**
- **Two-phase plan and assemble.** `casesAt` validates the eliminator's signature, reads its
  parameters, synthesizes the generalized motive, checks any side condition, and plans every arm's
  context and subgoal. It encodes the eliminator's argument order in `CasesPlan.spine` using
  dependent indices (`Fin input.arms.size` for minors and `condition = some q` for the optional
  side condition), so `CasesPlan.assemble` applies the finished arm and side proofs with no
  remaining runtime lookups or error branches.
- **Role-agnostic eliminators via canonical display.** Registered eliminators may order their
  parameters, motive, minors, targets, and side premise differently. `display` validates the
  inter-role dependency constraints and constructs a canonical reordered wrapper (`canonical`) to
  check the eliminator's conclusion and specialize its parameters uniformly.
- **Automatic dependency generalization (`dependentLocals`).** Any local declaration whose type or
  value transitively references a target (or an explicitly generalized variable) is swept into
  `delta`, folded into the motive as a Pi/`let` prefix, copied into each branch under fresh binder
  IDs, and re-applied (`deltaArguments`, skipping `let`-definitions) after the eliminator call.

**Map:**
- `CaseArm`, `CasesInput`: surface inputs to a `Cases` step.
- `openFormals`, `display`, `declaredFrame`, `dependentLocals`, `copyDelta`, `exposeArm`:
  eliminator inspection, motive generalization, and branch planning.
- `PlannedArgument`, `SideTerm`, `CasesPlan`: typed assembly plan.
- `casesAt`, `CasesPlan.assemble`: entry points for planning and final term construction.

Lean notation: `Fin n` is a natural number paired with a proof that it is `< n`; `(q : A) ×' P q`
is a type-and-proof pair (`PSigma`); `List.finRange n` lists all `Fin n` indices `0, …, n - 1`.
-/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core
variable {I : Frozen} {u : Nat} {s : Scope}

/-- One user-written case arm: the declared arm name and the binders introduced in that branch. -/
structure CaseArm where
  name : Lean.Name
  binders : Array Binder

/-- Resolved surface inputs to a `Cases` step: source site, eliminator constant and universe
levels, written parameter trees, target and generalized local variables, and written case arms. -/
structure CasesInput (p : Profile I u) (s : Scope) where
  site : BinderId
  principle : Global I
  levels : Vector (Level u) principle.header.arity
  parameters : Array (p.reader.Tree s .stated)
  targets : Array (LocalRef s)
  generalize : Array (LocalRef s)
  arms : Array CaseArm

/-- Derives a deterministic synthetic `BinderId` scoped to `site`, tagged with `kind` and `index`,
so internal formals and copied context entries cannot collide with written or sibling binders. -/
private def freshAt (site : BinderId) (kind : Lean.Name) (index : Nat) : BinderId :=
  match site.path with
  | .written steps => BinderId.made site.owner (`Arta.cases.written ++ kind) (index :: site.ordinal :: steps)
  | .made maker steps => BinderId.made site.owner (`Arta.cases.made ++ kind ++ maker) (index :: site.ordinal :: steps)

/-! ## Eliminator Inspection and Dependency Generalization -/

/-- One formal parameter of the eliminator opened into a symbolic context with its declared role. -/
private structure Formal where
  id : BinderId
  role : CaseRole

/-- The eliminator's Pi telescope opened one binder per registered `CaseRole`, together with its
remaining conclusion `result`. -/
private structure OpenDeclaration (I : Frozen) (u : Nat) where
  scope : Scope
  ctx : Ctx I u scope
  formals : Array Formal
  result : Tm I u scope

/-- Peels one Pi binder per entry in `roles` off the eliminator's type, assigning each formal a
fresh `BinderId` and assuming it in `ctx`. -/
private def openFormals (p : Profile I u) (site : BinderId) {w : Scope} (ctx : Ctx I u w)
    (type : Tm I u w) (roles : List CaseRole) (opened : Array Formal) : Work (OpenDeclaration I u) := do
  match roles with
  | [] => return ⟨w, ctx, opened, type⟩
  | role :: rest =>
    let .bind .pi _ _ domain body ← type.view | refuse "eliminator role has no declared product"
    let id := freshAt site `formal opened.size
    let inner ← ctx.assume (p.reader.formation ctx) id {} domain (← p.reader.domainClass ctx domain)
    openFormals p site inner (← openAtBinder id body) rest (opened.push ⟨id, role⟩)

private def OpenDeclaration.assumption (d : OpenDeclaration I u) (f : Formal) : Work (Class u × Tm I u d.scope) := do
  match ← d.ctx.lookup (← localPosition d.scope f.id).pos with
  | .assumption cls ty => return (cls, ty)
  | .definition .. => refuse "an eliminator formal cannot be a definition"

private def OpenDeclaration.domain (d : OpenDeclaration I u) (f : Formal) : Work (Tm I u d.scope) :=
  Prod.snd <$> d.assumption f

private structure Display where
  parameters : Array Formal
  motive : Formal
  minors : Array Formal
  targets : Array Formal
  side : Option Formal

/-- Groups opened formals by role after checking dependency hygiene: no formal may depend on a
minor premise, parameters may depend only on earlier parameters, and neither the motive nor any
minor may depend on targets or the side premise. -/
private def display (p : Profile I u) (d : OpenDeclaration I u) (reg : Eliminator)
    (targetCount : Nat) : Work Display := do
  let mut declared : Std.HashMap BinderId CaseRole := {}
  let mut parameters := #[]
  let mut motive := none
  let mut targets : Array (Option Formal) := .replicate targetCount none
  let mut minors : Array (Option Formal) := .replicate reg.arms.size none
  let mut side := none
  for f in d.formals do
    Work.spend
    for ref in (← p.data.support (← d.domain f)).locals do
      Work.spend
      if let some prior := declared[ref.id]? then
        match prior, f.role with
        | .minor _, _ => refuse "a later formal depends on a minor premise"
        | .parameter, _ => pure ()
        | _, .parameter => refuse "an eliminator parameter depends on a nonparameter"
        | .target _, .motive | .target _, .minor _ | .side, .motive | .side, .minor _ =>
          refuse "the motive or minor depends on a target or side premise"
        | _, _ => pure ()
    match f.role with
    | .parameter => parameters := parameters.push f
    | .motive =>
      if motive.isSome then refuse "multiple motives"
      motive := some f
    | .minor i =>
      let some none := minors[i]? | refuse "duplicate or out-of-range minor"
      minors := minors.setIfInBounds i (some f)
    | .target i =>
      let some none := targets[i]? | refuse "duplicate or out-of-range target"
      targets := targets.setIfInBounds i (some f)
    | .side =>
      if side.isSome then refuse "multiple side premises"
      side := some f
    declared := declared.insert f.id f.role
  let some m := motive | refuse "missing motive"
  let get (f : Option Formal) := match f with | some v => pure v | none => refuse "missing indexed role"
  return ⟨parameters, m, ← minors.mapM get, ← targets.mapM get, side⟩

private def declaredFrame (p : Profile I u) (d : OpenDeclaration I u) (start : Branch I u s)
    (formals : Array Formal) : Work (Branch I u s) := do
  let mut frame := start
  for f in formals do
    let (cls, domain) ← d.assumption f
    frame ← frame.assumeWritten p ⟨f.id, none⟩ (← transport frame.assign domain) cls
  return frame

private def actualVariable (ctx : Ctx I u s) (ref : LocalRef s) : Work (Tm I u s) := do
  let .assumption (.data _) _ ← ctx.lookup ref.pos | refuse "Cases requires an undefined data variable"
  Tm.build (.var ref.pos)

/-- Computes the ordered list `delta` of non-target locals in `ctx` that must be generalized into
the motive: every explicitly generalized variable plus any local whose type or value transitively
depends on a target or on an already-generalized local. -/
private def dependentLocals (p : Profile I u) (ctx : Ctx I u s) (targets generalized : Array (LocalRef s)) :
    Work (Array (LocalRef s)) := do
  if targets.isEmpty && !generalized.isEmpty then refuse "Cases without targets cannot generalize variables"
  let mut seeds : Std.HashSet BinderId := {}
  for ref in targets ++ generalized do
    Work.spend
    if seeds.contains ref.id then refuse "repeated target or generalized variable"
    discard <| actualVariable ctx ref
    seeds := seeds.insert ref.id
  let targetIds := targets.foldl (fun (set : Std.HashSet BinderId) r => set.insert r.id) {}
  let mut delta := #[]
  -- Walk oldest-first so a single forward sweep computes the transitive dependency closure.
  for ref in ← positions s do
    if targetIds.contains ref.id then continue
    let terms := match ← ctx.lookup ref.pos with
      | .assumption _ ty => #[ty]
      | .definition _ ty v => #[ty, v]
    let mut depends := seeds.contains ref.id
    for t in terms do
      for used in (← p.data.support t).locals do
        Work.spend
        if seeds.contains used.id then depends := true
    if depends then
      delta := delta.push ref
      seeds := seeds.insert ref.id
  return delta

private def copyDelta (p : Profile I u) (ctx : Ctx I u s) (frame : Branch I u s) (site : BinderId)
    (delta : Array (LocalRef s)) (arm : Nat) : Work (Branch I u s) := do
  let mut out := frame
  for h : i in [:delta.size] do
    out ← out.copy p ctx delta[i] (freshAt site (Lean.Name.num `copy arm) i)
  return out

/-- A planned arm names the written arm that proves it, among `sources` written arms. -/
structure ArmPlan (I : Frozen) (u : Nat) (s : Scope) (sources : Nat) where
  sourceIndex : Fin sources
  branch : Branch I u s
  goal : Goal I u branch.scope

/-- Peels `binders` off one minor premise's type in parallel across a symbolic context (where
`motive` stays abstract so WHNF cannot unfold it) and the actual branch (where `motive` maps to
the concrete synthesized motive), then verifies the minor ends in `motive t₁ … tₖ`, updates
`assign` with those target terms, copies `delta`, and specializes the branch goal. -/
private def exposeArm (p : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) (site motive : BinderId)
    (targets delta : Array (LocalRef s)) {sources : Nat} (index : Fin sources) (actual : Branch I u s) {w : Scope}
    (symbolic : Ctx I u w) (type : Tm I u w) (binders : List Binder) : Work (ArmPlan I u s sources) := do
  let exposed ← type.whnf (p.reader.reduction symbolic)
  match binders with
  | b :: rest =>
    let .bind .pi _ _ domain body ← exposed.view | refuse "missing minor binder"
    let cls ← p.reader.domainClass symbolic domain
    let inner ← introduceWritten p symbolic b domain (pure cls)
    let next ← actual.assumeWritten p b (← transport actual.assign domain) cls
    exposeArm p ctx goal site motive targets delta index next inner (← openAtBinder b.id body) rest
  | [] =>
    let (head, args) ← p.data.spine exposed
    let .var (b := m) _ ← head.view | refuse "minor does not conclude with the motive"
    unless m == motive && args.size == targets.size do refuse "wrong minor conclusion"
    let mut assign := actual.assign
    for h : i in [:args.size] do
      let some x := targets[i]? | refuse "missing minor target"
      let t := args[i]
      for ref in (← p.data.support t).locals do
        Work.spend
        if ref.id == motive then refuse "motive occurs in a minor target"
      assign := assign.set x.id (← transport actual.assign t)
    let branch ← copyDelta p ctx {actual with assign} site delta (index.val + 1)
    return ⟨index, branch, ← goal.subst (fun {id} _ => branch.assign id)⟩

/-! ## Plan Construction and Assembly -/

/-- One user-written eliminator parameter paired with its expected type and sealed reading. -/
structure ParameterRead (p : Profile I u) (ctx : Ctx I u s) where
  tree : p.reader.Tree s .stated
  expected : Tm I u s
  read : Written p ctx tree (some expected)

/-- One declared argument of the eliminator. The plan fixes the parameters, the motive and the
targets. A minor names the planned arm that proves it. A side premise exists only together with
the plan's side condition. -/
inductive PlannedArgument (I : Frozen) (u : Nat) (s : Scope) (arms : Nat)
    (condition : Option (Goal I u s)) where
  | fixed (value : Tm I u s)
  | minor (arm : Fin arms)
  | side (q : Goal I u s) (present : condition = some q)

/-- The side proof, present exactly when the plan has a side condition. -/
inductive SideTerm (I : Frozen) (u : Nat) (s : Scope) : Option (Goal I u s) → Type where
  | absent : SideTerm I u s none
  | present {q : Goal I u s} (value : Tm I u s) : SideTerm I u s (some q)

-- Distinguish the Option constructors directly, as SideProof.childAt does.
def SideTerm.get : {condition : Option (Goal I u s)} → SideTerm I u s condition →
    (q : Goal I u s) → condition = some q → Tm I u s
  | _, .absent, q, h => (Option.some_ne_none q h.symm).elim
  | _, .present value, _, _ => value

/-- A side condition together with the fact that it is the one stated. -/
private def stated (condition : Option (Goal I u s)) : Option ((q : Goal I u s) ×' condition = some q) :=
  match condition with
  | some q => some ⟨q, rfl⟩
  | none => none

/-- Complete validated plan for a `Cases` step, holding the read parameters, canonical wrapper,
synthesized motive, optional side condition, per-arm branch plans, and pre-resolved argument
spine. -/
structure CasesPlan (p : Profile I u) (ctx : Ctx I u s) where
  input : CasesInput p s
  parameters : Array (ParameterRead p ctx)
  canonical : Tm I u s
  specializedType : Tm I u s
  motive : Tm I u s
  side : Option (Goal I u s)
  /-- One plan for each written arm, in the declared order of the minors. -/
  arms : Vector (ArmPlan I u s input.arms.size) input.arms.size
  /-- The eliminator's declared arguments, in order. -/
  spine : Array (PlannedArgument I u s input.arms.size side)
  deltaArguments : Array (Tm I u s)

/-- Validates the eliminator in `input`, elaborates its parameters, synthesizes the generalized
motive, checks any side condition, and produces an `ArmPlan` for each case arm. -/
def casesAt (p : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) (input : CasesInput p s) :
    Work (CasesPlan p ctx) := do
  let some reg ← p.data.eliminator input.principle | refuse "unregistered eliminator"
  let head ← Tm.build (.const input.principle input.levels)
  let d ← openFormals p input.site ctx (← p.reader.typeOf ctx head) reg.roles.toList #[]
  Work.spend (reg.arms.size + input.targets.size)
  let order ← display p d reg input.targets.size
  -- Build a canonical wrapper `parameters → motive → minors → targets → side` to verify the
  -- eliminator concludes with `motive targets…` regardless of its raw formal order.
  let formals := order.parameters ++ #[order.motive] ++ order.minors ++ order.targets ++ order.side.toArray
  let displayed ← declaredFrame p d (.root ctx) formals
  let applied ← applyTerms (← Tm.build (.const input.principle input.levels))
    (← d.formals.mapM (fun f => displayed.assign f.id))
  let canonical ← displayed.close .lam applied
  let declaredResult ← applyTerms (← displayed.assign order.motive.id) (← order.targets.mapM (fun f => displayed.assign f.id))
  unless ← declaredResult.sameKernel (← transport displayed.assign d.result) do refuse "wrong eliminator conclusion"
  let mut specializedType ← displayed.close .pi declaredResult
  p.reader.checkType ctx canonical specializedType
  unless input.parameters.size == order.parameters.size do refuse "wrong number of eliminator parameters"
  let mut parameters : Array (ParameterRead p ctx) := #[]
  let mut parameterGoals : Std.HashMap BinderId (Goal I u s) := {}
  let mut assign : Assignment I u s := .locals
  for h : i in [:order.parameters.size] do
    let f := order.parameters[i]
    let some tree := input.parameters[i]? | refuse "missing parameter"
    let expected ← transport assign (← d.domain f)
    let read ← readWritten p.reader ctx tree (some expected)
    parameters := parameters.push ⟨tree, expected, read⟩
    parameterGoals := parameterGoals.insert f.id read.goal
    assign := assign.set f.id read.term
    let .bind .pi _ _ _ body ← specializedType.view | refuse "missing displayed parameter"
    specializedType ← body.instantiate read.term
  p.reader.checkType ctx (← applyTerms canonical (parameters.map (·.read.term))) specializedType
  let (motiveClass, formalType) ← d.assumption order.motive
  let motiveType ← transport assign formalType
  let zFrame ← declaredFrame p d (.root ctx assign) order.targets
  let expectedMotive ← zFrame.close .pi (← Tm.build (.sort .zero))
  unless ← motiveType.sameKernel expectedMotive do refuse "wrong declared motive type"
  let delta ← dependentLocals p ctx input.targets input.generalize
  let mut actuals := assign
  let mut targetNames := zFrame.assign
  for h : i in [:order.targets.size] do
    let f := order.targets[i]
    let some x := input.targets[i]? | refuse "missing target"
    let v ← actualVariable ctx x
    p.reader.checkType ctx v (← transport actuals (← d.domain f))
    actuals := actuals.set f.id v
    targetNames := targetNames.set x.id (← zFrame.assign f.id)
  -- Generalized locals form a product inside the target lambdas.
  let mut generalized := Branch.root zFrame.ctx targetNames
  for h : i in [:delta.size] do
    generalized ← generalized.copy p ctx delta[i] (freshAt input.site `motiveCopy i)
  let motive ← zFrame.close .lam (← generalized.close .pi (← transport generalized.assign goal.claim))
  p.reader.checkType ctx motive motiveType
  let symbolic ← ctx.assume (p.reader.formation ctx) order.motive.id {} motiveType motiveClass
  let symbolicAssign : Assignment I u (order.motive.id :: s) := fun id => do
    if id == order.motive.id then Tm.build (.var .here) else (← assign id).weaken order.motive.id
  let side ← order.side.mapM fun f => do
    let ty ← d.domain f
    for ref in (← p.data.support ty).locals do
      Work.spend
      if ref.id == order.motive.id then refuse "motive occurs in the side condition"
    -- In its symbolic prefix the targets are arbitrary, before substituting
    -- the actual variables. Declared minors cannot supply evidence here.
    p.reader.checkType zFrame.ctx (← transport zFrame.assign ty) (← Tm.build (.sort .zero))
    let q ← Goal.specialize ty fun {id} _ => do
      if let some parameter := parameterGoals[id]? then return parameter
      return .supplied (← actuals id)
    p.reader.checkType ctx q.claim (← Tm.build (.sort .zero))
    return q
  unless reg.arms.size == input.arms.size do refuse "wrong number of case arms"
  let mut named : Lean.NameMap (Fin input.arms.size) := {}
  for j in List.finRange input.arms.size do
    Work.spend
    let arm := input.arms[j]
    if named.contains arm.name then refuse "duplicate case name"
    named := named.insert arm.name j
  let mut arms : Array (ArmPlan I u s input.arms.size) := #[]
  for h : i in [:reg.arms.size] do
    let hdr := reg.arms[i]
    let some j := named.find? hdr.name | refuse "missing named case"
    named := named.erase hdr.name
    let arm := input.arms[j]
    let some minor := order.minors[i]? | refuse "missing minor"
    unless arm.binders.size == hdr.binders do refuse "wrong number of named minor binders"
    checkWrittenGroup p ctx arm.binders
    arms := arms.push (← exposeArm p ctx goal input.site order.motive.id input.targets delta j
      (.root ctx (Assignment.locals.set order.motive.id motive)) symbolic
      (← transport symbolicAssign (← d.domain minor)) arm.binders.toList)
  let mut deltaArgs := #[]
  for ref in delta do
    -- Local `let`-definitions in `delta` were closed as `let` binders inside the motive, so only
    -- assumptions (not definitions) take explicit arguments after applying the eliminator.
    if (← ctx.lookup ref.pos).slot.role != .definition then deltaArgs := deltaArgs.push (← Tm.build (.var ref.pos))
  -- The registered roles were checked against the written parameters, targets and arms above. Fix
  -- each declared argument here, once, so that assembly has nothing left to ask.
  let sidePremise := stated side
  let mut spine : Array (PlannedArgument I u s input.arms.size side) := #[]
  let mut parameter := 0
  for role in reg.roles do
    Work.spend
    match role with
    | .parameter =>
      let some read := parameters[parameter]? | Work.engineFault "a parameter role without its reading"
      spine := spine.push (.fixed read.read.term)
      parameter := parameter + 1
    | .motive => spine := spine.push (.fixed motive)
    | .minor i =>
      if planned : i < input.arms.size then spine := spine.push (.minor ⟨i, planned⟩)
      else Work.engineFault "a minor role without its arm"
    | .target i =>
      let some x := input.targets[i]? | Work.engineFault "a target role without its variable"
      spine := spine.push (.fixed (← Tm.build (.var x.pos)))
    | .side =>
      let some ⟨q, present⟩ := sidePremise | Work.engineFault "a side role without its condition"
      spine := spine.push (.side q present)
  if sized : arms.size = input.arms.size then
    return ⟨input, parameters, canonical, specializedType, motive, side, ⟨arms, sized⟩, spine, deltaArgs⟩
  else Work.engineFault "the planned arms differ from the written arms"

/-- Apply the principle to its planned arguments. An arm's proof and the side proof are there by
their types, so nothing is looked up or refused here. -/
def CasesPlan.assemble {p : Profile I u} {ctx : Ctx I u s} (plan : CasesPlan p ctx)
    (minors : Vector (Tm I u s) plan.input.arms.size) (side : SideTerm I u s plan.side) :
    Work (Tm I u s) := do
  let mut term ← Tm.build (.const plan.input.principle plan.input.levels)
  for argument in plan.spine do
    let value := match argument with
      | .fixed value => value
      | .minor arm => minors[arm]
      | .side q present => side.get q present
    term ← Tm.build (.app term value)
  applyTerms term plan.deltaArguments

end ArtaEngine.Rules
