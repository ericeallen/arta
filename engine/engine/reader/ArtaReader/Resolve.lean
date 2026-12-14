module
public import ArtaReader.MatchRow

/-!
# Canonical Typeclass Resolution and Memoized World Lookup

Executes canonical typeclass search (`Resolution.lookup`) over admitted `Ordinary` instance rows
and `Selection` displacement rules, tying together key normalization (`Key.lean`), row matching
(`MatchRow.lean`), mode/descent admission (`RowAdmission.lean`), and election (`Canonical.lean`).

**Design choices:**
- **Fuel-bounded memoized search (`Resolution.lookupCached`).** Memoizes completed elections (both
  hits and absences) up to 2048 entries keyed by `(className, remainingFuel)` and checked for
  exact input/context match (`reuseElection`), while always rechecking caller `ExpectedOutput`s on
  hits so caller expectations never pollute the cache.
- **Guard solving under rigid coordinates (`solveGuard`).** Universally quantified guards
  (`Guard.all`) extend the context with a rigid coordinate binder (`underCoordinate`) and reject
  any guard output that mentions that coordinate upon exit (`leave`).
- **Two-stage post-guard verification (`instantiatePattern`).** Captured structures are compared
  against their solved guard via `Agreement`, and if any dictionary input or proof slot was skipped
  during pattern matching, the fully instantiated inputs are re-keyed and compared to `k`.
- **Derivation-path resolution (`Path.resolve`, `atPremise`).** Resolves `Selection` displacement
  paths (`terminal` + `preceding` owners) through actual premise keys even when another agreeing
  row won that premise's election.
-/
public section
namespace ArtaReader.Canonical
open Lean RowAdmission

/-- Qualified identity of an ordinary row: either a fixed host row or a book-declared row. -/
inductive Owner where
  | host (moduleName name : Name)
  | book (chapter name : Name)
  deriving BEq, Repr

def Owner.source (Γ : Binders) : Owner → Source Γ
  | .host m n => .host m n
  | .book m n => .book m n

structure Head (Γ : Binders) extends Application Γ where
  universes : List Level := []
  outputUniversePositions : List Nat := []

def Head.independent (h : Head Γ) : List Level :=
  h.universes.zipIdx.filterMap fun (l,i) => if h.outputUniversePositions.contains i then none else some l

def Head.outputLevels (h : Head Γ) : List Level :=
  h.universes.zipIdx.filterMap fun (l,i) => if h.outputUniversePositions.contains i then some l else none

def Head.outputs (h : Head Γ) := h.slots.filterMap fun
  | .output v => some v
  | .input _ | .semiOutput _ => none

def Head.type (h : Head Γ) : Term Γ :=
  (Term.const h.head h.universes).apps (h.slots.toArray.map fun
    | .output v | .input v | .semiOutput v => v)

inductive Guard : Binders → Type where
  | atom (head : Head Γ) : Guard Γ
  | all (b : Binder) (domain : Term Γ) (body : Guard (b :: Γ)) (info : BinderInfo := .default) : Guard Γ

structure DirectedGuard (Γ : Binders) where
  goal : Guard Γ
  witness : Var Γ

structure Pattern where
  binders : Binders
  formals : Context binders
  params : List Name
  head : Head binders
  guards : List (DirectedGuard binders)
  captures : List (Capture binders) := []

structure Ordinary extends Pattern where
  origin : Owner
  template : Term binders
  holes : List Name := []
  conjectural : Bool := false

/-- A public derivation names its terminal ordinary candidate. Earlier links
are stored nearest first, in the order they must be checked at use. -/
structure Path where
  terminal : Owner
  preceding : List Owner := []

structure Selection extends Pattern where
  owner : Name
  selected : Path
  firstRival : Path
  rivals : List Path := []

private def Guard.type : Guard Γ → Term Γ
  | .atom h => h.type
  | .all b d body bi => .forallE b d body.type bi

private def Guard.checkModes (s : ModeCheck Γ) (witness : Var Γ) (depth : Nat) (ctx : Context Θ) :
    Guard Θ → Read (ModeCheck Γ)
  | .atom h => s.premise depth h.toApplication (some witness) (some ctx)
  | .all b d body bi => do
    unless s.known depth d do throw s!"{s.source}: undetermined coordinate domain {ctx.operand d}"
    body.checkModes s witness (depth + 1) (ctx.underCoordinate b d bi)

private def levelNames (whole : Bool) : Level → List Name
  | .param n => [n]
  | .succ u => levelNames whole u
  | .max u v | .imax u v => if whole then [] else levelNames false u ++ levelNames false v
  | .mvar _ | .zero => []

/-- Universe parameters occurring in the type, or recoverable as whole coordinates. -/
def termLevels (whole : Bool) : Term Γ → List Name
  | .var _ | .lit _ => []
  | .const _ us => us.flatMap (levelNames whole)
  | .sort u => levelNames whole u
  | .app f a _ => termLevels whole f ++ termLevels whole a
  | .forallE _ t body _ | .lam _ t body _ => termLevels whole t ++ termLevels whole body
  | .letE _ t v body _ => termLevels whole t ++ termLevels whole v ++ termLevels whole body
  | .proj _ _ e => termLevels whole e

private def Guard.checkLevels (known : List Name) : Guard Γ → Read (List Name)
  | .atom h => do
    unless (h.independent.flatMap (levelNames false) ++ h.inputs.flatMap (termLevels false)).all known.contains do
      throw s!"undetermined premise universe at {h.head}"
    let mut next := known
    for u in h.outputLevels do
      if let .param n := u then next := n :: next
      unless (levelNames false u).all next.contains do throw s!"undetermined output universe at {h.head}"
    return next
  | .all _ d g _ => do
    unless (termLevels false d).all known.contains do throw "undetermined coordinate universe"
    g.checkLevels known

private def Pattern.check (p : Pattern) (classes : List Name) (source : Name)
    (template : Term p.binders) : Read Bool := do
  let mut mode ← ModeCheck.begin classes source p.head.toApplication (withLiteralMeasure := true)
  let witnessVars := p.guards.map (·.witness)
  unless witnessVars.eraseDups == witnessVars do throw s!"{source}: duplicate guard binder"
  for capture in p.captures do
    let _ ← Capture.atGuard p.formals capture.captured capture.guard
    unless witnessVars.contains capture.guard && mode.determined.contains capture.captured.val do
      throw s!"{source}: captured structure lacks a matched input or a guard"
  let mut levels := p.head.independent.flatMap (levelNames true) ++ p.head.inputs.flatMap (termLevels true)
  for i in List.finRange p.binders.length do
    if mode.determined.contains i.val then
      levels := levels ++ termLevels true (p.formals.lookup i).type
  for guard in p.guards do
    unless (p.formals.lookup guard.witness).type == guard.goal.type do
      throw s!"{source}: guard differs from its declared type"
    mode ← guard.goal.checkModes mode guard.witness 0 p.formals
    levels ← guard.goal.checkLevels levels
  mode.finish template
  unless p.params.eraseDups == p.params && p.params.all levels.contains &&
      (termLevels false p.head.type ++ termLevels false template).all p.params.contains do
    throw s!"{source}: undetermined or undeclared universe"
  return mode.needsLiteralMeasure

structure Admitted (α : Type) where
  private mk ::
  row : α
  /-- This row can participate only at a closed literal whose recursive
  premises pass the numerical descent check before lookup. -/
  needsLiteralMeasure : Bool

/-- Only an accepted typing probe at the actual declaration prefix can put
this template into the ordinary table. -/
def Ordinary.admitRow (row : Ordinary) (classes : List Name)
    (verifyType : ReflDecl → Check Unit) : Check (Admitted Ordinary) := do
  let n := match row.origin with | .host _ n | .book _ n => n
  let numeric ← (row.check classes n row.template).mapError Error.refused
  let substitute := fun (t : Term row.binders) => row.captures.foldl (fun v c => c.atAdmission v) t
  let probe ← (templateTyping row.formals row.params (substitute row.head.type) (substitute row.template)).mapError Error.refused
  verifyType probe
  return ⟨row,numeric⟩

/-- The selected and displaced paths are checked together by election at
registration. The guard telescope itself must pass its directed checks first. -/
def Selection.checkPattern (row : Selection) (classes : List Name) : Check (Admitted Selection) := do
  let numeric ← (row.check classes row.owner row.head.type).mapError Error.refused
  return ⟨row,numeric⟩

/-- The declaration check distinguishes newly proposed choices from choices
already checked in their own declaring telescope. A link can supply commitments
through the same interface. -/
structure Commitments (k : Key Γ) where
  frozen : List (Candidate k) := []
  retained : Option (Candidate k) := none

structure InputChecks (Γ : Binders) where
  key : List Level → List (Term Γ) → Check (Key Γ)
  sameInput : Term Γ → Term Γ → Check Bool

/-- Complete snapshot of the canonical resolution world: ordinary rows, inherited and fresh
selections, class rank order, kernel judgments, local candidate lookup, and prior commitments. -/
structure Resolution where
  ordinary : List (Admitted Ordinary)
  inherited : List (Admitted Selection) := []
  fresh : List (Admitted Selection) := []
  classes : List Name := []
  outputLevels : Name → List Nat := fun _ => []
  judgments : {Γ : Binders} → Context Γ → (k : Key Γ) → Judgments k
  locals : {Γ : Binders} → Context Γ → (k : Key Γ) → InputChecks Γ → Check (List (Candidate k))
  levelParams : List Name := []
  verifyAgreement : Agreement → Check Unit
  commitments : {Γ : Binders} → Context Γ → (k : Key Γ) → Check (Commitments k) :=
    fun _ _ => pure {}

private def formed (v : Read α) := v.mapError Error.refused

structure Answer (k : Key Γ) where
  result : Result k
  outputs : List (Term Γ)

private structure SavedElection (Γ : Binders) where
  context : Context Γ
  key : Key Γ
  result : Option (Result key)

private abbrev SavedAtScope := (Γ : Binders) × SavedElection Γ

private def reuseElection (entry : SavedAtScope) (ctx : Context Γ) (k : Key Γ) :
    Option (Option (Result k)) := do
  if h : entry.1 = Γ then
    let saved : SavedElection Γ := h ▸ entry.2
    guard (saved.context.sameTelescope ctx)
    Result.atSameInputs? saved.key k saved.result
  else none

/-- A memo belongs to one immutable world and root context. A bucket narrows
the search; telescope, original inputs and remaining depth decide reuse. -/
private structure Memo where
  entries : Std.HashMap (Name × Nat) (List SavedAtScope) := {}
  size : Nat := 0

private def Memo.save (m : Memo) (depth : Nat) (ctx : Context Γ) (k : Key Γ)
    (result : Option (Result k)) : Memo :=
  if m.size >= 2048 then m else
    let bucket := (k.className,depth)
    {entries := m.entries.insert bucket (⟨Γ,⟨ctx,k,result⟩⟩ :: (m.entries[bucket]?).getD []), size := m.size+1}

private abbrev Search := StateT Memo Check
private abbrev Lookup := {Γ : Binders} → Context Γ → (k : Key Γ) →
  List (ExpectedOutput Γ) → Search (Option (Answer k))

/-- Form every index in this snapshot. Encountering an instance argument is
a nested lookup in this same snapshot, with its actual expected outputs. -/
private def Resolution.keyWorld (w : Resolution) (lookup : Lookup) (memo : Memo) : KeyWorld Γ where
  classes := w.classes
  outputLevels := w.outputLevels
  derive := fun c key outputs => do
    let (some entry,_) ← (lookup c key (outputs.map .check)).run memo
      | throw (.refused s!"missing world entry for {key.className} on {key.inputLocations}")
    let v := entry.result.representative.value
    return ⟨← formed (c.typeOf v), v⟩

private def Resolution.keyFrom (w : Resolution) (lookup : Lookup) (ctx : Context Γ) (cls : Name)
    (us : List Level) (inputs : List (Term Γ)) : Search (Key Γ) := do
  let plan ← Key.prepareChecked ctx (w.keyWorld lookup (← get)) w.levelParams cls us inputs
  plan.checkWith w.verifyAgreement

private def under (s : Substitution Δ Γ) (b : Binder) : Substitution (b :: Δ) (b :: Γ) :=
  {parameters := s.parameters, levels := s.levels, naturalLimit := s.naturalLimit, checkProofSlots := s.checkProofSlots,
   arguments := Var.split (some (.var 0)) fun i => (s.arguments i).map (·.weaken b)}

/-- An output escaping through the fresh coordinate would not be uniform. -/
private def leave (inner : Substitution (b :: Δ) (b :: Γ)) : Check (Substitution Δ Γ) := do
  let mut s : Substitution Δ Γ := {parameters := inner.parameters, levels := inner.levels,
                                   naturalLimit := inner.naturalLimit, checkProofSlots := inner.checkProofSlots}
  for i in List.finRange Δ.length do
    if let some t := inner.arguments i.succ then
      let some out := t.dropNewest | throw (.refused s!"guard output depends on the coordinate {b.name}")
      let some next := s.capture i out | throw (.refused "inconsistent guard output")
      s := next
  return s

private def expected (s : Substitution Δ Γ) (p : Term Δ) : Check (ExpectedOutput Γ) := do
  if let .var i := p then
    if (s.arguments i).isNone then return .bind
  return .check (← formed (s.apply p))

private structure PremiseUse (Γ : Binders) where
  value : Term Γ
  derivation : Derivation Γ
  holes : List Name
  conjectural : Bool

private def solveGuard (w : Resolution) (lookup : Lookup) (requiresIndex : Option Name) (ctx : Context Γ)
    (s : Substitution Δ Γ) : Guard Δ → Search (Option (Substitution Δ Γ × PremiseUse Γ))
  | .atom h => do
    let inputs ← formed (h.inputs.mapM s.apply)
    if let some bound := s.naturalLimit then
      let mut hasIndex := false
      for input in inputs do
        if (← formed (ctx.typeOf input)).isConstOf `Nat then
          hasIndex := true
          let some n := closedNaturalIndex? input
            | throw (.refused s!"{h.head}: premise index {ctx.operand input} is not a closed literal below {bound}")
          unless n < bound do throw (.refused s!"{h.head}: premise index {n} does not decrease from {bound}")
      if requiresIndex == some h.head && !hasIndex then
        throw (.refused s!"{h.head}: recursive premise has no decreasing natural index")
    let k ← w.keyFrom lookup ctx h.head (← formed (h.independent.mapM s.level)) inputs
    let some answer ← lookup ctx k (← h.outputs.mapM (m := Check) (expected s)) | return none
    let c := answer.result.representative
    unless c.outputLevels.length == h.outputLevels.length do throw (.refused "wrong number of guard output universes")
    let mut s ← formed <| (h.outputLevels.zip c.outputLevels).foldlM (fun acc (p,v) => acc.returnLevel p v) s
    for (term, out) in h.outputs.zip answer.outputs do
      if let .var i := term then
        let some next := s.capture i out | throw (.refused "inconsistent forwarded output")
        s := next
    return some (s, ⟨c.value, c.derivation, c.holes, c.conjectural⟩)
  | .all b d body bi => do
    let dom ← formed (s.apply d)
    let some (full, use) ← solveGuard w lookup requiresIndex (ctx.underCoordinate b dom bi) (under s b) body
      | return none
    return some (← leave full, ⟨.lam b dom use.value bi, .under b dom use.derivation bi, use.holes, use.conjectural⟩)

private def instantiatePattern (w : Resolution) (lookup : Lookup) (ctx : Context Γ)
    (k : Key Γ) (p : Pattern) (needsLiteralMeasure : Bool) :
    Search (Option (Substitution p.binders Γ × List (PremiseUse Γ))) := do
  if p.head.head != k.className then return none
  let conventions : KeyWorld Γ := {classes := w.classes}
  let masks := (conventions.dictionaryInputs? ctx k.className).getD (List.replicate k.inputs.length false)
  let args := p.head.inputs.zip k.inputs
  unless masks.length == k.inputs.length && p.head.inputs.length == k.inputs.length do
    throw (.refused s!"wrong class input count for {k.className}")
  -- A bare formal can capture the elected dictionary. A constructed dictionary
  -- is compared at its world entry after the guards have supplied its arguments.
  let structural := (args.zip masks).filterMap fun ((formal,actual),dictionary) =>
    if dictionary && !(formal matches .var _) then none else some (formal,actual)
  let same := (w.keyWorld lookup (← get)).sameInput ctx w.levelParams w.verifyAgreement
  let some matched ← matchCheckedRowInputs p.params (structural.map Prod.fst) (structural.map Prod.snd)
      p.head.independent k.independentLevels (some (p.formals, ctx)) k.inputs (sameInput := same)
    | return none
  if needsLiteralMeasure && matched.naturalLimit.isNone then return none
  let requiresIndex := if needsLiteralMeasure then some k.className else none
  let mut s := matched
  let mut origins := []
  for guard in p.guards do
    let some (next, use) ← solveGuard w lookup requiresIndex ctx s guard.goal | return none
    for pair in p.captures do
      if pair.guard == guard.witness then
        let some raw := next.arguments pair.captured | throw (.refused "missing captured structure")
        (← formed (pair.agreement ctx w.levelParams raw use.value)).checkWith w.verifyAgreement
    let some bound := next.capture guard.witness use.value
      | throw (.refused s!"guard conflicts with an input to {k.className}")
    s := bound
    origins := use :: origins
  if structural.length != args.length || s.checkProofSlots then
    let materialized ← formed (p.head.inputs.mapM s.apply)
    let checked ← w.keyFrom lookup ctx k.className k.independentLevels materialized
    if checked != k then return none
  return some (s, origins.reverse)

private def instancesAt (w : Resolution) (lookup : Lookup) (ctx : Context Γ)
    (k : Key Γ) : Search (List (Candidate k)) := do
  let memo ← get
  let mut raw ← w.locals ctx k {
    key := fun us inputs => Prod.fst <$> (w.keyFrom lookup ctx k.className us inputs).run memo
    sameInput := (w.keyWorld lookup memo).sameInput ctx w.levelParams w.verifyAgreement }
  for ⟨row,numeric⟩ in w.ordinary do
    if let some (s, premises) ← instantiatePattern w lookup ctx k row.toPattern numeric then
      raw := {source := row.origin.source Γ, value := ← formed (s.apply row.template), premises := premises.map (·.derivation),
              holes := (row.holes ++ premises.flatMap (·.holes)).eraseDups,
              conjectural := row.conjectural || premises.any (·.conjectural),
              outputs := ← formed (row.head.outputs.mapM s.apply),
              outputLevels := ← formed (row.head.outputLevels.mapM s.level)} :: raw
  return raw

/-- Locate a named predecessor among the raw candidates of the *actual*
premise, even when a different agreeing row supplied that premise. -/
private def atPremise (w : Resolution) (lookup : Lookup) (owner : Owner)
    (validate : {Δ : Binders} → Context Δ → (k : Key Δ) → Candidate k → Search Unit)
    {Γ : Binders} (ctx : Context Γ) : Derivation Γ → Search Bool
  | .under b d body bi => atPremise w lookup owner validate (ctx.underCoordinate b d bi) body
  | .atKey key _ elected outs _ => do
    let some entry ← lookup ctx key (outs.map .check)
      | throw (.refused s!"lost recorded premise {key.className}")
    match entry.result.raw.filter (·.source == owner.source Γ) with
    | [] => return false
    | [previous] =>
      unless ← agree (w.judgments ctx key) previous.value elected do
        throw (.refused s!"{repr owner} disagrees with the elected premise at {key.className}")
      validate ctx key previous
      return true
    | _ => throw (.refused s!"ambiguous predecessor {repr owner} at {key.className}")

private def checkLinks (w : Resolution) (lookup : Lookup) :
    List Owner → {Γ : Binders} → Context Γ → (k : Key Γ) → Candidate k → Search Unit
  | [], _, _, _, _ => pure ()
  | previous :: rest, _, ctx, k, current => do
    let slots ← current.premises.filterM (atPremise w lookup previous (checkLinks w lookup rest) ctx)
    unless slots.length == 1 do
      throw (.refused s!"{repr previous} identifies {slots.length} premises of {repr current.source} at {k.className}")

private def Path.resolve (path : Path) (w : Resolution) (lookup : Lookup) (ctx : Context Γ)
    (k : Key Γ) (raw : List (Candidate k)) : Search (Candidate k) := do
  let source := path.terminal.source Γ
  let [candidate] := raw.filter (·.source == source)
    | throw (.refused s!"missing or ambiguous terminal {repr source} at {k.className}")
  checkLinks w lookup path.preceding ctx k candidate
  return candidate

private def selectionsAt (w : Resolution) (lookup : Lookup) (ctx : Context Γ) (k : Key Γ)
    (raw : List (Candidate k)) (rows : List (Admitted Selection)) : Search (List (Choice k)) := do
  let mut choices := []
  for ⟨row,numeric⟩ in rows do
    if (← instantiatePattern w lookup ctx k row.toPattern numeric).isSome then
      let resolve := fun p => Candidate.source <$> Path.resolve p w lookup ctx k raw
      choices := ⟨row.owner, ← resolve row.selected, ← resolve row.firstRival, ← row.rivals.mapM resolve⟩ :: choices
  return choices

private def Resolution.lookupCached (w : Resolution) (fuel : Nat) (ctx : Context Γ) (k : Key Γ)
    (expects : List (ExpectedOutput Γ)) : Search (Option (Answer k)) := do
  let fuel+1 := fuel | throw (.noVerdict s!"instance lookup exhausted at {k.className} on {k.inputLocations}")
  let j := w.judgments ctx k
  let bucket := ((← get).entries[(k.className,fuel)]?).getD []
  if let some old := bucket.findSome? (fun e => reuseElection e ctx k) then
    return ← old.mapM fun result => do return ⟨result, ← returnOutputs j result expects⟩
  let sub : Lookup := fun c key wants => w.lookupCached fuel c key wants
  let raw ← instancesAt w sub ctx k
  let inherited ← selectionsAt w sub ctx k raw w.inherited
  let fresh ← selectionsAt w sub ctx k raw w.fresh
  let previous ← w.commitments ctx k
  if raw.isEmpty && inherited.isEmpty && fresh.isEmpty &&
      previous.frozen.isEmpty && previous.retained.isNone then
    modify (·.save fuel ctx k none)
    return none
  let result ← elect j raw inherited fresh previous.frozen previous.retained
  let outputs ← returnOutputs j result expects
  for pair in ← formed (result.agreements ctx w.levelParams) do pair.checkWith w.verifyAgreement
  modify (·.save fuel ctx k (some result))
  return some ⟨result,outputs⟩

/-- Enumerate and check all candidates in this cut. No caller expectation,
failure or unfinished computation is stored as the answer to a key. -/
def Resolution.lookup (w : Resolution) (fuel : Nat) (ctx : Context Γ) (k : Key Γ)
    (expects : List (ExpectedOutput Γ)) : Check (Option (Answer k)) :=
  Prod.fst <$> (w.lookupCached fuel ctx k expects).run {}

def Resolution.key (w : Resolution) (ctx : Context Γ) (cls : Name) (us : List Level)
    (inputs : List (Term Γ)) (fuel := 256) : Check (Key Γ) :=
  Prod.fst <$> (w.keyFrom (fun c k outs => w.lookupCached fuel c k outs) ctx cls us inputs).run {}

/-- Binding a public derivation checks its links against the same snapshot
as an occurrence. It neither inserts a candidate nor changes the election. -/
def Resolution.bindPath (w : Resolution) (fuel : Nat) (ctx : Context Γ) (k : Key Γ)
    (outputs : List (ExpectedOutput Γ)) (path : Path) : Check (Candidate k) := do
  let sub : Lookup := fun c key wants => w.lookupCached fuel c key wants
  let (some entry,memo) ← (sub ctx k outputs).run {} | throw (.refused s!"no candidate at {k.className}")
  return (← (path.resolve w sub ctx k entry.result.raw).run memo).1

end ArtaReader.Canonical
