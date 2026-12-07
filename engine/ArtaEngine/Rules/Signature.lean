module
public import ArtaEngine.Rules.Brackets
public import ArtaEngine.Closer.Restriction

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core

variable {I : Frozen} {u : Nat} {s : Scope}

structure Binder where
  id : BinderId
  name : Option Ident

inductive HaveMode where | argument | remark

inductive Head (I : Frozen) (u : Nat) (s : Scope) where
  | fact (ref : LocalRef s)
  | result (global : Global I) (levels : Vector (Level u) global.header.arity)

inductive ArgumentForm (I : Frozen) (u : Nat) (s : Scope) where
  | term (fixed : Tm I u s) | hole (fixed : Tm I u s) | closer (site : BinderId)

inductive AppSlot (I : Frozen) (u : Nat) (s : Scope) where
  | implicitArg (value : Tm I u s)
  | written (form : ArgumentForm I u s) (domain : Tm I u s)

/-- The reader fixes these positions, including the domains of rigid closer
slots, before any child runs. Ordinary terms and fillers keep their fixed
values. A closer is identified by its source position. -/
structure Application (I : Frozen) (u : Nat) (s : Scope) where
  head : Head I u s
  slots : Array (AppSlot I u s)

inductive CaseRole where | parameter | motive | minor (index : Nat) | target (index : Nat) | side
  deriving BEq

structure ArmHeader where
  name : Lean.Name
  binders : Nat

structure Eliminator where
  roles : Array CaseRole
  arms : Array ArmHeader

/-- The closer's bounds at one goal and source position (§3, "The closer's bounds"). Γ″ is the
retained subsequence of this very context, with the goal lowered to it. Σ″ is one set: it is the
helper's signature and the bound on the constants of its answer. K and R are the facts and results
the brackets cite. Only `CloserFrame.build` makes a frame, so a returned leaf is scoped to the very
bounds it is checked against. -/
structure CloserFrame (I : Frozen) (u : Nat) {s : Scope} (ctx : Ctx I u s) (goal : Tm I u s)
    (site : BinderId) where
  private mk ::
  scope : Scope
  inner : Ctx I u scope
  /-- What the leaf proves in Γ″: the goal, or False for the inspection fallback. -/
  claim : Tm I u scope
  /-- Σ″ in the ambient order. -/
  globals : Array (Global I)
  private target : Tm I u scope
  private embed : Renaming scope s
  private members : Lean.NameSet
  private facts : Std.HashSet BinderId
  private results : Array (Global I)
  private latest : Option BinderId

/-- Data supplied by the shaped signature and the fixed reader. Syntactic
support includes domains, values and projection owners. It is distinct from
the uses that credit reads (`Language.occurrencesIn`). The source site fixes
the prepared spine or data filler at the stated context and goal. A returned
leaf belongs to the frame that bounds it. -/
structure RuleData (I : Frozen) (u : Nat) where
  private mk ::
  spine : {w : Scope} → Tm I u w → Work (Tm I u w × Array (Tm I u w))
  support : {w : Scope} → Tm I u w → Work (Occurrences I w)
  declarations : Work (Array (Global I))
  dependencies : Global I → Work (Array (Global I))
  constructorOf : Global I → Work (Option (Global I))
  eliminator : Global I → Work (Option Eliminator)
  visibility : {w : Scope} → Ctx I u w → Head I u w → Work (Array Visibility)
  application : {w : Scope} → Ctx I u w → Tm I u w → BinderId → Work (Application I u w)
  filler : {w : Scope} → Ctx I u w → Tm I u w → BinderId → Work (Tm I u w)
  visible : {w : Scope} → Ctx I u w → Ident → Work Bool
  localHint : {w : Scope} → Ctx I u w → LocalRef w → Work (Hint × Bool)
  theory : Lean.Name → Work (Array (Global I))
  returned : {w : Scope} → {ctx : Ctx I u w} → {goal : Tm I u w} → {site : BinderId} →
    (frame : CloserFrame I u ctx goal site) → Work (Tm I u frame.scope)

structure Profile (I : Frozen) (u : Nat) where
  reader : Reader I u
  language : Language I u
  data : RuleData I u

abbrev Written (profile : Profile I u) (ctx : Ctx I u s) {m : Mode}
    (tree : profile.reader.Tree s m) (expected : Option (Tm I u s)) :=
  Sealed (ReadOperands.written (ctx := ctx) tree expected)

/-- Headers come from the signature. Types are taken at their actual universe
instance by the same typing judgment as a local application head. -/
def Head.term (ctx : Ctx I u s) (profile : Profile I u) : Head I u s → Work (Tm I u s)
  | .fact ref => do
    let .assumption .proposition _ ← ctx.lookup ref.pos | refuse "application head is not a local fact"
    Tm.build (.var ref.pos)
  | .result g levels => do
    unless ← profile.language.isResult g do refuse "application head is not a result"
    if (← profile.data.eliminator g).isSome then refuse "an eliminator cannot be an application head"
    Tm.build (.const g levels)

structure AppFrame (p : Profile I u) (_ctx : Ctx I u s) where
  prepared : Application I u s
  head : Tm I u s
  type : Tm I u s

def prepareApplication (p : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s) (site : BinderId)
    (writtenCount : Nat) : Work (AppFrame p ctx) := do
  let app ← p.data.application ctx goal site
  let head ← app.head.term ctx p
  let visibility ← p.data.visibility ctx app.head
  unless visibility.size == app.slots.size do refuse "application spine has the wrong length"
  let mut count := 0
  for h : i in [:app.slots.size] do
    Work.spend
    let some v := visibility[i]? | refuse "missing application visibility"
    match app.slots[i], v with
    | .written .., .explicit => count := count + 1
    | .implicitArg _, .implicit | .implicitArg _, .strictImplicit | .implicitArg _, .instImplicit => pure ()
    | _, _ => refuse "application argument has the wrong visibility"
  unless count == writtenCount do refuse "wrong number of written arguments"
  return ⟨app, head, ← p.reader.typeOf ctx head⟩

def applyTerms (head : Tm I u s) (args : Array (Tm I u s)) : Work (Tm I u s) :=
  args.foldlM (fun f a => Tm.build (.app f a)) head

def applyRule (name : Lean.Name) (levels : Array (Level u)) (args : Array (Tm I u s)) : Work (Tm I u s) := do
  applyTerms (← Tm.global name levels) args

def openAtBinder {old : BinderId} (x : BinderId) (body : Tm I u (old :: s)) : Work (Tm I u (x :: s)) :=
  body.subst replace
where
  replace : Substitution I u (old :: s) (x :: s) := fun {_} pos => match pos with
    | .here => Tm.build (.var .here)
    | .there i => Tm.build (.var (.there i))

/-- Every position carries its original index, in oldest-first telescope order. -/
def positions (s : Scope) : Work (Array (LocalRef s)) := do
  let mut refs := #[]
  let count ← s.foldlM (fun n _ => do Work.spend; return n + 1) 0
  for i in [:count] do
    let ⟨id, pos⟩ ← At.lookup s (count - 1 - i)
    refs := refs.push ⟨id, pos⟩
  return refs

/-- A retained subsequence of a scope with its embedding. -/
structure Selected (s : Scope) where
  scope : Scope
  embed : Renaming scope s

/-- Keep the marked entries. The marks list the scope innermost first, as the scope itself does. -/
def selectScope : (s : Scope) → List (Option Nat) → Work (Selected s)
  | [], [] => do Work.spend; return ⟨[], fun i => nomatch i⟩
  | b :: tail, keep :: mask => do
    Work.spend
    let ⟨scope, embed⟩ ← selectScope tail mask
    if keep.isSome then
      return ⟨b :: scope, fun i => match i with
        | .here => do Work.spend; return .here
        | .there j => do Work.spend; return .there (← embed j)⟩
    else return ⟨scope, fun i => do Work.spend; return .there (← embed i)⟩
  | _, _ => Work.engineFault "restriction differs from the prepared scope"

private partial def reachable (p : Profile I u) (queue : List (Global I)) (seen : Lean.NameSet) :
    Work Lean.NameSet := do
  match queue with
  | [] => return seen
  | g :: rest =>
    Work.spend
    if seen.contains g.header.name then return ← reachable p rest seen
    let deps ← p.data.dependencies g
    Work.spend deps.size
    reachable p (deps.foldl (fun todo d => d :: todo) rest) (seen.insert g.header.name)

private def localHeader (entry : Dependency) : Closer.Restriction.Local :=
  ⟨entry.role == .fact, entry.type.locals ++ (entry.value.map (·.locals)).getD #[]⟩

/-- Build the bounds once, from the rule's checked goal and the citations of its brackets. Γ″ is the
least dependency-closed subsequence that keeps the data, the definitions, K and the locals of the
goal (`Restriction.positions`, shared with the helper's side), closed over retained types and
values. Σ″ is the part of the ambient signature reached from the base, the closer's theory, R and
the constants of the goal and of Γ″. A cited result outside the ambient signature has no place in
Σ″, so it is refused here, at its source. -/
def CloserFrame.build (p : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s) (site : BinderId)
    (theory : Lean.Name) (cited : Citations p.language ctx) (latest : Option BinderId) :
    Work (CloserFrame I u ctx goal site) := do
  let (facts, results) ← cited.required
  let signature ← p.data.declarations
  Work.spend (signature.size + results.size)
  let ambient := signature.foldl (fun names g => names.insert g.header.name) ({} : Lean.NameSet)
  for g in results do
    unless ambient.contains g.header.name do
      refuse s!"bracketed result {g.header.name} is outside the signature"
  let entries ← ctx.dependencies
  let goalRefs ← goal.references
  let headers := entries.map localHeader
  let goalLocals := goalRefs.locals.map (entries.size - 1 - ·)
  Work.spend (Closer.Restriction.localWork headers goalLocals facts)
  let mask ← match Closer.Restriction.positions headers goalLocals facts with
    | .ok mask => pure mask
    | .error why => Work.engineFault why
  let ⟨scope, embed⟩ ← selectScope s mask.toList.reverse
  let (inner, target) ← ctx.restrict scope goal
  let mut names := goalRefs.globals
  for h : i in [:entries.size] do
    Work.spend
    if (mask[i]?.join).isSome then
      names := names ++ entries[i].type.globals ++ (entries[i].value.map (·.globals)).getD #[]
  let mut seeds := (← p.data.theory theory) ++ results
  Work.spend names.size
  for name in names do
    seeds := seeds.push (← I.resolve name)
  for g in signature do
    Work.spend
    if ← p.language.isBase g then seeds := seeds.push g
  let reached ← reachable p seeds.toList {}
  let mut globals := #[]
  let mut members : Lean.NameSet := {}
  for g in signature do
    Work.spend
    if reached.contains g.header.name then
      globals := globals.push g
      members := members.insert g.header.name
  let refs ← positions s
  let mut kept : Std.HashSet BinderId := {}
  for i in facts do
    Work.spend
    let some ref := refs[i]? | Work.engineFault "a cited fact lies outside the telescope"
    kept := kept.insert ref.id
  let claim : Tm I u scope ← if latest.isSome then Tm.global `False #[] else pure target
  return ⟨scope, inner, claim, globals, target, embed, members, kept, results, latest⟩

/-- Accept a returned leaf at its frame. The J-Closer value is typed at the goal in Γ″ and every
constant in it lies in Σ″. In the inspection fallback the leaf proves False and the latest fact
occurs on that witness before the elimination is formed. The result is the value in Γ with the uses
that credit reads: in a contradiction they are read on the witness, since the enclosing False.elim
mentions the target independently. -/
def CloserFrame.accept (p : Profile I u) {ctx : Ctx I u s} {goal : Tm I u s} {site : BinderId}
    (frame : CloserFrame I u ctx goal site) (leaf : Tm I u frame.scope) :
    Work (Tm I u s × Occurrences I s) := do
  let value ← match frame.latest with
    | none => pure leaf
    | some h => do
      p.reader.checkType frame.inner leaf frame.claim
      unless ← p.language.usesEither p.reader frame.inner leaf h h do
        refuse "the latest fact is absent from the contradiction witness"
      applyRule `False.elim #[.zero] #[frame.target, leaf]
  p.reader.checkType frame.inner value frame.target
  for name in (← value.references).globals do
    Work.spend
    unless frame.members.contains name do refuse s!"closer used out-of-scope constant {name}"
  let ambient ← value.thin frame.embed
  let credited ← match frame.latest with
    | none => pure ambient
    | some _ => leaf.thin frame.embed
  return (ambient, ← p.language.occurrencesIn p.reader ctx credited)

/-- K ⊆ FV: every cited fact is among the credited uses. -/
def CloserFrame.usesFacts {ctx : Ctx I u s} {goal : Tm I u s} {site : BinderId}
    (frame : CloserFrame I u ctx goal site) (uses : Occurrences I s) : Work Unit := do
  let mut used : Std.HashSet BinderId := {}
  for ref in uses.locals do
    Work.spend
    used := used.insert ref.id
  Work.spend frame.facts.size
  for id in frame.facts do
    unless used.contains id do refuse "a bracketed fact is absent from the proof"

/-- R ⊆ Consts: every cited result is among the credited uses. -/
def CloserFrame.usesResults {ctx : Ctx I u s} {goal : Tm I u s} {site : BinderId}
    (frame : CloserFrame I u ctx goal site) (uses : Occurrences I s) : Work Unit := do
  let mut used : Lean.NameSet := {}
  for g in uses.globals do
    Work.spend
    used := used.insert g.header.name
  for g in frame.results do
    Work.spend
    unless used.contains g.header.name do
      refuse s!"bracketed result {g.header.name} is absent from the proof"

/-- A registered single-constructor type exposed at a goal, with the classes of its declared
fields and of the constructed type. Only `tupleAt` makes one, after checking the declared
constructor once, so J-Tuple and Split read the same checked view. -/
structure TupleView (I : Frozen) (u : Nat) (s : Scope) where
  private mk ::
  exposed : Tm I u s
  parameters : Array (Tm I u s)
  constructor : Tm I u s
  fields : Nat
  remaining : Goal I u s
  fieldClasses : Array (Class u)
  resultClass : Class u

/-- Open the constructor's declared product binders at their own identities in one empty context,
parameters and then fields, before any parameter is substituted. A let layer or a repeated
identity is refused in either section, and the telescope ends in the owner at its parameters. -/
private def declaredTelescope (p : Profile I u) {outer : Scope} (owner : Tm I u outer) {t : Scope} (ctx : Ctx I u t)
    (type : Tm I u t) (parameters fields : Nat) (opened : Array BinderId) (classes : Array (Class u)) :
    Work (Array (Class u) × Class u) := do
  match parameters, fields with
  | 0, 0 =>
    let (head, arguments) ← type.spine
    unless (← head.sameKernel owner) && arguments.length == opened.size do
      refuse "constructor does not return its owner at its parameters"
    for (argument, id) in arguments.zip opened.toList do
      Work.spend
      let .var (b := actual) _ ← argument.view | refuse "constructor does not return its owner at its parameters"
      unless actual == id do refuse "constructor does not return its owner at its parameters"
    return (classes, ← p.reader.domainClass ctx type)
  | n+1, k =>
    let .bind .pi _ _ domain _ ← type.view | refuse "missing structure parameter"
    ctx.openBinder (p.reader.formation ctx) type (← p.reader.domainClass ctx domain) fun b inner tail =>
      declaredTelescope p owner inner tail n k (opened.push b) classes
  | 0, k+1 =>
    let .bind .pi _ _ domain _ ← type.view | refuse "missing structure field"
    let cls ← p.reader.domainClass ctx domain
    ctx.openBinder (p.reader.formation ctx) type cls fun _ inner tail =>
      declaredTelescope p owner inner tail 0 k opened (classes.push cls)

/-- Check the registered constructor once, then open it at the same levels and parameters as the
goal. The type and its constructor name each other with one field count, so they belong to one
declaration, and the constructor lies in the base, also when it has no field. The remaining
product telescope is the sole source of field types. -/
def tupleAt (p : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) : Work (TupleView I u s) := do
  let (exposed, head, parameters) ← goal.spine (p.reader.reduction ctx)
  let .const g levels ← head.view | refuse "expected a registered single-constructor type"
  discard <| p.reader.typeOf ctx head
  let some count := g.header.fields | refuse "unregistered structure"
  let some k ← p.data.constructorOf g | refuse "no registered constructor"
  let some info := k.header.constructor | refuse "not a constructor"
  unless info.owner == g.header.name && parameters.size == info.parameters do refuse "wrong constructor owner or parameter count"
  unless info.fields == count do refuse "wrong constructor field count"
  unless ← p.language.isBase k do refuse "constructor outside the base signature"
  let empty ← Ctx.empty (I := I) (u := u)
  let declared ← Tm.global (s := []) k.header.name levels.toArray
  let declaredType ← p.reader.typeOf empty declared
  let (fieldClasses, resultClass) ← declaredTelescope p head empty declaredType
    info.parameters count #[] #[]
  let mut ctor : Tm I u s ← Tm.global k.header.name levels.toArray
  let weakened ← declaredType.thin (fun {_} (i : At _ []) => nomatch i)
  let fields ← Goal.constructorFields weakened parameters.toList (p.reader.checkType ctx)
  for a in parameters do
    ctor ← Tm.build (.app ctor a.claim)
  return ⟨exposed, parameters.map (·.claim), ctor, count, fields, fieldClasses, resultClass⟩

end ArtaEngine.Rules
