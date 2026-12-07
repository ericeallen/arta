module
public import ArtaReader.RangeObligations
public import Lean.Util.FoldConsts

public section
namespace ArtaReader.Range
open Lean

private structure ScopedGuard where
  kind : GuardKind
  position : Position
  left : Expr

structure Slot where
  private mk ::
  owner : Name
  nextOrdinal : Nat
  inventory : Inventory
  visits : Array LocatedOccurrence := #[]
  private guards : Array ScopedGuard := #[]

/-- Both interpreters run the same formula elaborator. The oracle uses closed local
evidence. A registered reading carries mandatory declarations to the caller. -/
structure ReadingState where
  registration : Option Slot := none
  written : WrittenNodes := .empty

def ReadingState.oracle : ReadingState := {}

abbrev ReadingM := StateT ReadingState FormulaRead

/-- Grammar alternatives can recover a refusal. A missing engine dependency
passes through every alternative to the caller. -/
instance : MonadExceptOf String ReadingM where
  throw e := throwThe Canonical.Error (.refused e)
  tryCatch act recover := tryCatchThe Canonical.Error act fun
    | .refused e => recover e
    | .noVerdict e => throwThe Canonical.Error (.noVerdict e)

def currentContext (c : Context Γ) : ReadingM (Context Γ) := do
  let some s := (← get).registration | return c
  return c.withSignatures s.inventory.signatures

private def setSlot (slot : Slot) : ReadingM Unit :=
  modify fun state => {state with registration := some slot}

def insertWritten (path : Position) (row : TypedNode) : ReadingM Unit := do
  let state ← get
  let nodes ← state.written.insert path row
  set {state with written := nodes}

def recordWritten (path : Position) (c : Context Γ) (term : Term Γ) : ReadingM (Term Γ) := do
  let c ← currentContext c
  insertWritten path (← TypedNode.ofTerm c term)
  return term

/-- Read the abstracted ellipsis body once. Its two endpoint patterns can then
refer to the same typed nodes. Range declarations still belong to the slot. -/
def swapWritten (nodes : WrittenNodes) : ReadingM WrittenNodes := do
  let previous := (← get).written
  modify fun s => {s with written := nodes}
  return previous

/-- A dependency can be typed before its enclosing selection. Provisional names
stay fresh against the inert inventory until the slot receives its source ordinals. -/
private def Slot.freshSite (s : Slot) : Read Site :=
  go s.inventory.signatures.size s.nextOrdinal
where
  go (fuel n : Nat) : Read Site := do
    let site : Site := ⟨s.owner, n+1, Nat.zero_lt_succ _⟩
    if !s.inventory.signatures.contains site.domainName && !s.inventory.signatures.contains site.indexName then
      return site
    match fuel with
    | 0 => throw "exhausted fresh range names"
    | more+1 => go more (n+1)

private def atPosition (pos : Position) (clause : Nat) (localReading : Unit → Read (Term Γ))
    (register : Inventory → Site → Read (Term Γ × Option Occurrence × Inventory)) : ReadingM (Term Γ) := do
  let some s := (← get).registration | return ← localReading ()
  let site ← s.freshSite
  let (term, occurrence, next) ← register s.inventory site
  if let some occ := occurrence then
    setSlot ({s with nextOrdinal := site.ordinal, inventory := next, visits := s.visits.push ⟨pos, occ, clause⟩})
  return term

def readIndex (pos : Position) (c : Context Γ) (d x : Term Γ) : ReadingM (Term Γ) :=
  atPosition pos 0 (fun () => index c d x) fun reg site => do
    let (result, next) ← reg.select site c d x
    match result with
    | .carried value => return (value, none, next)
    | .dependent use => return (use.term, some (.coordinate (c.withSignatures reg.signatures) use), next)

def readFormation (pos : Position) (c : Context Γ) (formation : Formation Γ) : ReadingM (Term Γ) :=
  atPosition pos 0 (fun () => formation.localDomain c) fun reg site => do
    let (formed, next) ← reg.registerFormation site c formation
    return (formed.domain, formed.origin?.map (.origin (c.withSignatures reg.signatures)), next)

def readRange (pos : Position) (c : Context Γ) (lower upper : Endpoint Γ) : ReadingM (Term Γ) := do
  let c ← currentContext c
  readFormation pos c (← formation c lower upper)

def recordLeading (pos : Position) (c : Context Γ) (g : LeadingGuard Γ) (index : Name)
    (body : Term ({name := index} :: Γ)) (written : Term (implicationBinder :: Γ)) : ReadingM Unit := do
  let _ ← atPosition pos 0 (fun () => throw "a displayed leading term needs its guarded equality") fun reg site => do
    let (use, next) ← reg.registerLeading site c g index body written
    return (use.theoremCall, some (.leading (c.withSignatures reg.signatures) use), next)

def underGuard (kind : GuardKind) (pos : Position) (left : Term Γ) (program : ReadingM α) : ReadingM α := do
  let some old := (← get).registration | return ← program
  setSlot ({old with guards := old.guards.push ⟨kind,pos,left.toWireExpr⟩})
  let result ← program
  let some next := (← get).registration | throw "lost registered reading under a guard"
  setSlot ({next with guards := old.guards})
  return result

def recordOperation (pos : Position) (c : Context Γ) (selected : Term Γ) : ReadingM (Term Γ) := do
  let some s := (← get).registration | return selected
  let c := c.withSignatures s.inventory.signatures
  let predicates ← s.inventory.partialDomains.predicates c selected
  if predicates.isEmpty then return selected
  let guards ← s.guards.mapM fun g => do return (⟨g.kind, g.position, ← Term.fromWire Γ g.left⟩ : Guard Γ)
  for h : j in [:predicates.size] do
    let _ ← atPosition pos j (fun () => pure selected) fun reg site => do
      let (use, next) ← reg.registerPartial site c selected predicates[j] guards
      return (selected, some (.totalized (c.withSignatures reg.signatures) use), next)
  return selected

def readRegistered (reg : Inventory) (owner : Name) (offset : Nat) (program : ReadingM (Term Γ)) : FormulaRead (Reading Γ) := do
  if owner.isAnonymous then throw (.refused "a registered formula requires a declaration owner")
  let (term, state) ← program.run {registration := some ⟨owner, offset, reg, #[], #[]⟩}
  let some result := state.registration | throw (.refused "unexpected oracle state")
  reg.finishSlot result.inventory owner offset term result.visits state.written

inductive CoordinateOperand where | origin | length | value

/-- A path starts at the written slot, an original coordinate operand, or an
administrative argument of the generated index. Different uses of one fact
therefore remain distinguishable to a consumer of the lifted definition. -/
inductive UseOrigin where
  | written
  | operand (site : Site) (which : CoordinateOperand)
  | argument (site : Site) (ordinal : Nat)

structure ParameterUse (Γ : Binders) where
  parameter : Var Γ
  origin : UseOrigin
  path : Position

private structure ParameterWalk (Γ : Binders) where
  uses : Array (ParameterUse Γ) := #[]
  referenced : Std.HashSet Name := {}

/-- The wire identity of an outer variable is stable below every kernel binder.
An index is recognized at its entire recorded spine before visiting its arguments. -/
private def markParameters (indices : Std.HashMap Name Occurrence) (origin : UseOrigin)
    (path : Position) (term : Term Δ) (state : ParameterWalk Γ) : Read (ParameterWalk Γ) := do
  if !(origin matches .argument ..) then
    if let .const n _ := term.getAppFn then
      if let some (.coordinate _ use) := indices[n]? then
        unless use.matches term do throw s!"wrong arguments at recorded range occurrence {n}"
        return {state with referenced := state.referenced.insert n}
  match term with
  | .var i =>
    if h : i.rev.val < Γ.length then
      let parameter := Fin.rev ⟨i.rev.val,h⟩
      return {state with uses := state.uses.push ⟨parameter, origin, path⟩}
    return state
  | .const .. | .sort _ | .lit _ => return state
  | .app a b _ | .forallE _ a b _ | .lam _ a b _ =>
    markParameters indices origin (path.child 1) b (← markParameters indices origin (path.child 0) a state)
  | .letE _ t v b _ =>
    let state ← markParameters indices origin (path.child 0) t state
    let state ← markParameters indices origin (path.child 1) v state
    markParameters indices origin (path.child 2) b state
  | .proj _ _ e => markParameters indices origin (path.child 0) e state

private def Reading.markParameters (r : Reading Γ) : Read (Array (ParameterUse Γ)) := do
  let mut indices : Std.HashMap Name Occurrence := {}
  for loc in r.sites do
    if let .coordinate _ u := loc.occurrence then indices := indices.insert u.site.indexName loc.occurrence
  let mut state ← Range.markParameters indices .written .root r.term ({} : ParameterWalk Γ)
  -- The original operands of an enclosing coordinate can themselves select a list.
  -- Its children precede it in the declaration stream, so each is opened once.
  for entry in r.inventory.entries.reverse do
    let .domain (.membership _ i) := entry | continue
    unless state.referenced.contains i.name do continue
    let some (.coordinate _ u) := indices[i.name]? | throw "missing coordinate at a marked use"
    for (part, t) in [(CoordinateOperand.origin,u.operands.lo), (.length,u.operands.len), (.value,u.operands.value)] do
      state ← Range.markParameters indices (.operand u.site part) .root t state
    for h : j in [:u.arguments.size] do
      state ← Range.markParameters indices (.argument u.site j) .root u.arguments[j] state
  return state.uses

structure WrittenSlot (Γ : Binders) where
  private mk ::
  reading : Reading Γ
  lifted? : Option (SlotUse Γ)
  parameterUses : Array (ParameterUse Γ)
  inventory : Inventory

def WrittenSlot.target (s : WrittenSlot Γ) : Term Γ :=
  s.lifted?.map SlotUse.term |>.getD s.reading.term

def Reading.writtenSlot (r : Reading Γ) (slot : Site) (c : Context Γ) : Read (WrittenSlot Γ) := do
  let inTarget := r.term.toWireExpr.getUsedConstantsAsSet
  let internal ← r.occurrences.anyM fun
    | .coordinate ctx u => do
      if !inTarget.contains u.site.indexName then return false
      u.usesInteriorProof ctx Γ.length
    | .origin .. | .leading .. | .totalized .. => pure false
  if internal then
    let (u, inventory) ← r.inventory.liftSlot slot c r.term
    return ⟨r, some u, ← r.markParameters, inventory⟩
  return ⟨r, none, #[], r.inventory⟩

end ArtaReader.Range
