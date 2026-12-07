module
public import ArtaReader.Ranges
import ArtaEngine.GeneratedName
public import Lean.Declaration
public import Lean.Util.CollectLevelParams

public section
namespace ArtaReader.Range
open Lean

/-- The sentence inventory supplies the owner and its one-based preorder site number. -/
structure Site where
  owner : Name
  ordinal : Nat
  positive : 0 < ordinal

private def Site.generatedName (s : Site) (kind : ArtaEngine.RangeKind) :=
  (ArtaEngine.GeneratedName.range s.owner kind s.ordinal).spelling

def Site.domainName (s : Site) := s.generatedName .domain
def Site.indexName (s : Site) := s.generatedName .index

/-- A generated theorem is mandatory in the solution. An index additionally owns its
transparent definition. Both records use exactly the same abstracted telescope. -/
inductive Registration where
  | formation (domain : AxiomVal)
  | leading (guardedEquality : AxiomVal)
  | partialDomain (required : AxiomVal)
  | membership (domain : AxiomVal) (index : DefinitionVal)

def Registration.mandatory : Registration → AxiomVal
  | .formation d | .leading d | .partialDomain d | .membership d _ => d

/-- A producer can fill this exact theorem signature. The solution checker still
checks the supplied body at its type and in its authorized context. -/
def Registration.withWitness (r : Registration) (body : ClosedExpr) : TheoremVal :=
  {toConstantVal := r.mandatory.toConstantVal, value := body.raw}

/-- Only the rule's registration functions extend this inventory. Its names include the
original inert signature and every previously registered theorem and definition. -/
inductive Generated where
  | domain (record : Registration)
  | writtenSlot (definition : DefinitionVal)

/-- The caller supplies its pinned operation rows when it opens the inventory.
Every slot and sentence binder in that inventory uses the same predicates. -/
structure PartialDomains where
  predicates : {Γ : Binders} → Context Γ → Term Γ → Read (Array (Term Γ))

structure Inventory where
  private mk ::
  signatures : Signatures
  entries : Array Generated
  partialDomains : PartialDomains

def Inventory.start (sigs : Signatures) (rows : PartialDomains) : Inventory := ⟨sigs, #[], rows⟩

def Inventory.declarations (reg : Inventory) : Array Registration :=
  reg.entries.filterMap fun
    | .domain r => some r
    | .writtenSlot _ => none

/-- The challenge writer consumes this one dependency-ordered stream. -/
def Inventory.challenge (reg : Inventory) : Array Lean.Declaration :=
  reg.entries.flatMap fun
    | .domain (.formation d) | .domain (.leading d) | .domain (.partialDomain d) => #[.axiomDecl d]
    | .domain (.membership d i) => #[.axiomDecl d, .defnDecl i]
    | .writtenSlot d => #[.defnDecl d]

private def reserve (sigs : Signatures) (d : ConstantVal) : Read Signatures := do
  if sigs.contains d.name then throw s!"reserved range name already declared: {d.name}"
  return sigs.insert d.name {levels := d.levelParams, type := ← ClosedExpr.ofExpr d.type}

private def Inventory.insert (reg : Inventory) (r : Registration) : Read Inventory := do
  let sigs ← reserve reg.signatures r.mandatory.toConstantVal
  let sigs ← match r with
    | .formation _ | .leading _ | .partialDomain _ => pure sigs
    | .membership _ i => reserve sigs i.toConstantVal
  return {reg with signatures := sigs, entries := reg.entries.push (.domain r)}

/-- The full spine includes administrative arguments. Written occurrences come from
the original three operands, so the consumer need not infer them from the proof. -/
structure IndexUse (Γ : Binders) where
  private mk ::
  site : Site
  obligation : Obligation Γ
  arguments : Array (Term Γ)
  levels : List Level

def IndexUse.operands (use : IndexUse Γ) := use.obligation.bounds

def IndexUse.term (use : IndexUse Γ) : Term Γ :=
  (Term.const use.site.indexName use.levels).apps use.arguments

def IndexUse.domainProof (use : IndexUse Γ) : Term Γ :=
  (Term.const use.site.domainName use.levels).apps use.arguments

/-- The caller supplies the proof for both fields. Its two projections leave the written value intact.
The exported definition uses the very same constructor with the domain call. -/
def IndexUse.constructor (use : IndexUse Γ) (c : Context Γ) (domainProof : Term Γ) : Read (Term Γ) :=
  c.call (rangeIndexName.str "mk") [] #[use.operands.lo, use.operands.len, use.operands.value,
    .proj `And 0 domainProof, .proj `And 1 domainProof]

/-- Scope and binder metadata inside arguments also belong to a recorded use. -/
def IndexUse.matches (use : IndexUse Γ) (candidate : Term Δ) : Bool :=
  use.term.toWireExpr.equal candidate.toWireExpr

private def wireId (i : Var Γ) : FVarId := ⟨.num .anonymous i.rev.val⟩

-- A binding's key is used only during closure. Retained equations close as lets.
-- Each remaining binding has a corresponding argument in the application.
private structure Parameter (Γ : Binders) where
  name : Name
  key : Expr
  type : Expr
  value : Option (Expr × Bool)
  info : BinderInfo
  actual : Term Γ

private def Parameter.localDecl (ctx : RangePrefix Γ) (i : Var Γ) : Parameter Γ :=
  let d := ctx.binding i
  let value := d.equation?.map fun (v,b) => (v.toWireExpr, b)
  ⟨(Γ.get i).name, .fvar (wireId i), d.type.toWireExpr, value, d.info, .var i⟩

private def freeLocals (Γ : Binders) (es : Array Expr) : List (Var Γ) :=
  (List.finRange Γ.length).filter fun i => es.any (·.containsFVar (wireId i))

-- A quantifier can bind a proof, and an arrow can bind data. Their actual types
-- decide which entries are facts, independently of permission to cite them.
private def proofLocals (c : Context Γ) : Read (List (Var Γ)) :=
  (List.finRange Γ.length).filterM fun i => c.isProposition (c.lookup i).type

def IndexUse.usesInteriorProof (u : IndexUse Γ) (c : Context Γ) (outerSize : Nat) : Read Bool := do
  let required := c.recordedPrefix.prerequisites (freeLocals Γ (u.arguments.map Term.toWireExpr))
  return (← proofLocals c).any fun i => outerSize ≤ i.rev.val && required.contains i

private def connected (ctx : RangePrefix Γ) (facts : List (Var Γ)) (es : Array Expr) : List (Var Γ) := Id.run do
  let components := (facts.filter fun i => (Γ.get i).visible).map fun i => ctx.prerequisites [i]
  let initial := ctx.prerequisites (freeLocals Γ es)
  -- Each productive pass adds a distinct entry from the finite prefix.
  let rec close (remaining : Nat) (kept : List (Var Γ)) : List (Var Γ) :=
    match remaining with
    | 0 => kept
    | n+1 =>
      let next := components.foldl (init := kept) fun seen component =>
        if component.any seen.contains then (seen ++ component).eraseDups else seen
      if next.length == kept.length then kept else close n next
  return close Γ.length initial

private structure Capture (Γ : Binders) where
  parameters : Array (Parameter Γ) := #[]
  operands : Std.HashMap (Written Nat) Nat := {}

private def Parameter.operand (ordinal : Nat) (type actual : Term Γ) : Parameter Γ :=
  let name := Name.str .anonymous s!"_operand_{ordinal + 1}"
  ⟨name, .fvar ⟨name⟩, type.toWireExpr, none, .default, actual⟩

private def Capture.wire (cap : Capture Γ) (e : Term Γ) : Expr :=
  if cap.parameters.isEmpty then e.toWireExpr else
    e.eraseWith Γ.length (some fun source => do return (← cap.parameters[← cap.operands[source]?]?).key)

/-- Parameters share only the scoped reader operand and its checked type. The
actual expression retains its own occurrence-specific domain arguments. -/
private def Capture.intern (cap : Capture Γ) (source : Written Nat) (type : Term Γ) (actual : Term Γ) :
    Read (Expr × Capture Γ) := do
  if let some i := cap.operands[source]? then
    let some p := cap.parameters[i]? | throw "missing captured operand"
    unless p.type.equal type.toWireExpr do throw "a shared written operand has incompatible parameter types"
    return (p.key,cap)
  let p := Parameter.operand cap.parameters.size type actual
  return (p.key, ⟨cap.parameters.push p, cap.operands.insert source cap.parameters.size⟩)

/-- Keep range arithmetic visible when a numeric operand below it needs abstraction. -/
private def arithmeticArity (e : Term Γ) : Nat :=
  if [`Int.ofNat, `Int.toNat, rangeIndexName.str "origin", `Nat.succ].any (fun n => e.isAppOfArity n 1) then 1
  else if [`Nat.add, `Nat.mul, `Nat.sub, `Int.add, `Int.mul, `Int.sub, rangeIndexName.str "length"].any
      (fun n => e.isAppOfArity n 2) then 2
  else if [`HAdd.hAdd, `HMul.hMul, `HSub.hSub].any (fun n => e.isAppOfArity n 6) then 2
  else 0

private def captureOperand (c : Context Γ) (ctx : RangePrefix Γ) (facts : List (Var Γ)) (e : Term Γ)
    (cap : Capture Γ) : Read (Capture Γ) := do
  let raw := e.toWireExpr
  let locals := ctx.prerequisites (freeLocals Γ #[raw])
  if !locals.any facts.contains then return cap
  match e, arithmeticArity e with
  | .app (.app _ a _) b _, 2 => captureOperand c ctx facts b (← captureOperand c ctx facts a cap)
  | .app _ a _, 1 => captureOperand c ctx facts a cap
  | _, _ =>
    let t ← c.typeOf e
    unless t.isConstOf `Nat || t.isConstOf `Int do throw "a proof-dependent range operand must be numeric"
    let some source := e.written? | throw "a proof-dependent range operand needs its scoped source"
    return (← cap.intern source.scopedKey t e).2

private structure SiteScope (Γ : Binders) where
  parameters : List (Parameter Γ)
  capture : Capture Γ := {}

private def SiteScope.spine (s : SiteScope Γ) : Array (Term Γ) :=
  (s.parameters.filterMap fun p => if p.value.isNone then some p.actual else none).toArray

private def SiteScope.close (s : SiteScope Γ) (body : Expr) (isType : Bool) : Read ClosedExpr :=
  ClosedExpr.ofExpr <| s.parameters.foldr (init := body) fun p inner =>
    let bound := inner.abstract #[p.key]
    match p.value with
    | some (v, nondep) => .letE p.name p.type v bound nondep
    | none => if isType then .forallE p.name p.type bound p.info else .lam p.name p.type bound p.info

private def fallbackScope (c : Context Γ) (facts : List (Var Γ)) (operands : Array Expr) : SiteScope Γ :=
  let ctx := c.recordedPrefix
  let kept := connected ctx facts operands
  let ordered := (List.finRange Γ.length).reverse.filter kept.contains
  ⟨ordered.map (Parameter.localDecl ctx), {}⟩

structure SlotUse (Γ : Binders) where
  private mk ::
  name : Name
  levels : List Level
  arguments : Array (Term Γ)
  original : Term Γ

def SlotUse.term (u : SlotUse Γ) : Term Γ := (Term.const u.name u.levels).apps u.arguments

/-- Abstract the free outer entries only. An inner proof stays in the transparent
body, where its index uses can be recovered from the reading's occurrence inventory. -/
def Inventory.liftSlot (reg : Inventory) (slot : Site) (c : Context Γ) (term : Term Γ) :
    Read (SlotUse Γ × Inventory) := do
  if slot.owner.isAnonymous then throw "a written slot requires a declaration owner"
  let type ← (c.withSignatures reg.signatures).typeOf term
  let ctx := c.recordedPrefix
  let needed := ctx.prerequisites (freeLocals Γ #[type.toWireExpr, term.toWireExpr])
  let ordered := (List.finRange Γ.length).reverse.filter needed.contains
  let scope : SiteScope Γ := ⟨ordered.map (Parameter.localDecl ctx), {}⟩
  let result ← scope.close type.toWireExpr true
  let body ← scope.close term.toWireExpr false
  let levels := ((collectLevelParams {} result.raw).collect body.raw).params.toList
  let name := slot.generatedName .rangeRead
  let defn : DefinitionVal := {
    name, levelParams := levels, type := result.raw, value := body.raw, hints := .abbrev, safety := .safe
  }
  let sigs ← reserve reg.signatures defn.toConstantVal
  return (⟨name, levels.map .param, scope.spine, term⟩,
    {reg with signatures := sigs, entries := reg.entries.push (.writtenSlot defn)})

private def scopeFor (c : Context Γ) (o : Obligation Γ) : Read (SiteScope Γ) := do
  let factLocals ← proofLocals c
  let operands := #[o.bounds.lo, o.bounds.len, o.bounds.value]
  let fact? ← match o.rule with
    | .connectedPrefix => return fallbackScope c factLocals (operands.map Term.toWireExpr)
    | .closed | .first _ | .zeroLast => pure none
    | .exactPremise h | .oneFirst h | .oneLast h | .atOffset _ h => pure (some h)
  let ctx := c.boundPrefix
  let cap ← operands.foldlM (init := {}) fun s e => captureOperand c ctx factLocals e s
  let mut roots := operands.map cap.wire
  let mut facts := []
  if let some h := fact? then
    let .var i := h | throw "expected an exact prefix premise"
    let p := Parameter.localDecl ctx i
    let type := cap.wire (ctx.binding i).type
    roots := roots.push type
    facts := [{p with type}]
  let deps := ctx.prerequisites (freeLocals Γ roots)
  let data := (List.finRange Γ.length).reverse.filter deps.contains
  if data.any factLocals.contains then throw "a data telescope captured a proof"
  return ⟨data.map (Parameter.localDecl ctx) ++ cap.parameters.toList ++ facts, cap⟩

private def domainRecord (site : Site) (goal : ClosedExpr) : Read AxiomVal := do
  if site.owner.isAnonymous then throw "a range site requires a declaration owner"
  return {
    name := site.domainName
    levelParams := (collectLevelParams {} goal.raw).params.toList
    type := goal.raw
    isUnsafe := false
  }

/-- Register the mandatory domain theorem before constructing the transparent index
definition that uses it. The caller supplies the occurrence number, never a goal or proof. -/
private def Inventory.registerIndex (reg : Inventory) (site : Site) (c : Context Γ) (o : Obligation Γ) :
    Read (IndexUse Γ × Inventory) := do
  let scope ← scopeFor c o
  let b := o.bounds
  let d ← domainRecord site (← scope.close (scope.capture.wire (← b.goal c)) true)
  let use : IndexUse Γ := ⟨site, o, scope.spine, d.levelParams.map .param⟩
  let range ← c.call rangeIndexName [] #[b.lo, b.len]
  let type ← scope.close (scope.capture.wire range) true
  let make ← use.constructor c use.domainProof
  let value ← scope.close (scope.capture.wire make) false
  let index : DefinitionVal := {
    name := site.indexName
    type := type.raw
    levelParams := d.levelParams
    value := value.raw
    hints := .abbrev
    safety := .safe
  }
  return (use, ← reg.insert (.membership d index))

inductive RegisteredSelection (Γ : Binders) where
  | carried (value : Term Γ)
  | dependent (use : IndexUse Γ)

def RegisteredSelection.term : RegisteredSelection Γ → Term Γ
  | .carried value => value
  | .dependent use => use.term

/-- The source rule has a single registration entry. Both the obligation and its
spine are shaped in this occurrence's context with the inventory's signatures. -/
def Inventory.select (reg : Inventory) (site : Site) (c : Context Γ) (domain arg : Term Γ) :
    Read (RegisteredSelection Γ × Inventory) := do
  let c := c.withSignatures reg.signatures
  match ← selection c domain arg with
  | .carried value => return (.carried value, reg)
  | .dependent o =>
    let (use, next) ← reg.registerIndex site c o
    return (.dependent use, next)

structure OriginUse (Γ : Binders) where
  private mk ::
  site : Site
  signedOrigin : Term Γ
  arguments : Array (Term Γ)
  levels : List Level

structure RegisteredFormation (Γ : Binders) where
  domain : Term Γ
  origin? : Option (OriginUse Γ)

/-- Register the signed lower bound independently of term construction. -/
def Inventory.registerFormation (reg : Inventory) (site : Site) (c : Context Γ) (formed : Formation Γ) :
    Read (RegisteredFormation Γ × Inventory) := do
  let c := c.withSignatures reg.signatures
  let some (a, goal) := formed.originObligation? | return (⟨formed.domain, none⟩, reg)
  let scope := fallbackScope c (← proofLocals c) #[a.toWireExpr]
  let d ← domainRecord site (← scope.close goal.toWireExpr true)
  let use : OriginUse Γ := ⟨site, a, scope.spine, d.levelParams.map .param⟩
  return (⟨formed.domain, some use⟩, ← reg.insert (.formation d))

def Inventory.formRange (reg : Inventory) (site : Site) (c : Context Γ) (lower upper : Endpoint Γ) :
    Canonical.Check (RegisteredFormation Γ × Inventory) := do
  reg.registerFormation site c (← formation (c.withSignatures reg.signatures) lower upper)

/-- The written value is read in this guard. Its offset is fixed by its position. -/
structure LeadingGuard (Γ : Binders) where
  private mk ::
  domain : Term Γ
  offset : Nat
  condition : Term Γ
  coordinate : Term (implicationBinder :: Γ)
  sourceCoordinates : List (OffsetKey Γ)

def LeadingGuard.make (c : Context Γ) (d : Term Γ) (j : Nat) (sources : List (OffsetKey Γ)) : Read (LeadingGuard Γ) := do
  unless d.isAppOfArity rangeIndexName 2 do throw "a leading equality needs a range"
  let #[lo,len] := d.getAppArgs | throw "invalid leading range"
  let position ← c.natNumeral j
  let guardType ← c.call `LT.lt [.zero] #[← c.constant `Nat, ← c.constant `instLTNat, position, len]
  let inner := c.underArrow guardType
  let coordinate ← inner.call (rangeIndexName.str "atOffset") []
    #[lo.weaken _, len.weaken _, position.weaken _, .var 0]
  return ⟨d, j, guardType, coordinate, sources⟩

structure LeadingUse (Γ : Binders) (index : Binder) where
  private mk ::
  site : Site
  guard : LeadingGuard Γ
  written : Term (implicationBinder :: Γ)
  body : Term (index :: Γ)
  levels : List Level
  arguments : Array (Term Γ)

def LeadingUse.theoremCall (u : LeadingUse Γ b) : Term Γ :=
  (Term.const u.site.domainName u.levels).apps u.arguments

private def dependsOnFact (c : Context Γ) (facts : List (Var Γ)) (e : Expr) : Bool :=
  (c.boundPrefix.prerequisites (freeLocals Γ #[e])).any facts.contains

/-- Both operands are compared under the displayed guard. A parameter for a
varying operand remains a function on the whole range. Its entry here is that
function applied at this particular offset. -/
private structure ComparedValue where
  carrier : Expr
  value : Expr

private structure LeadingCapture (Γ : Binders) where
  parameters : Array (Parameter Γ) := #[]
  -- Identities in the displayed text, shared across the two sides.
  values : Std.HashMap (Written Nat) ComparedValue := {}
  -- A varying template operand with no displayed coordinate stays in its own scope.
  templateOnly : Std.HashMap (Written Nat) ComparedValue := {}

private def atPoint (point : Term (implicationBinder :: Γ)) : Var (b :: Γ) → Term (implicationBinder :: Γ) :=
  Fin.cases point (fun i => .var i.succ)

private def LeadingCapture.find? (cap : LeadingCapture Γ) (source : Written Nat)
    (keys : List (Written Nat)) : Option ComparedValue :=
  if keys.isEmpty then cap.templateOnly[source]? else keys.findSome? (fun key => cap.values[key]?)

private def LeadingCapture.render (cap : LeadingCapture Γ) (e : Term (b :: Γ)) (point : Term (implicationBinder :: Γ))
    (sharedKeys : Written Nat → List (Written Nat)) : Expr :=
  e.eraseWith (Γ.length + 1) (some fun source =>
    (cap.find? source (sharedKeys source)).map (·.value) <|>
      if source == .ref Γ.length then some point.toWireExpr else none)

private def captureLeading (c : Context Γ) (facts : List (Var Γ)) (b : Binder) (dom : Term Γ)
    (inner : Context (b :: Γ)) (point : Term (implicationBinder :: Γ))
    (sharedKeys : Written Nat → List (Written Nat)) (e : Term (b :: Γ))
    (cap : LeadingCapture Γ) : Read (Option (LeadingCapture Γ)) := do
  if !dependsOnFact c facts e.toWireExpr then return some cap
  -- Preserve an ordinary data function around a dependent selection. The
  -- smallest written operand that carries an unabstractable proof is the parameter.
  if let .app f a _ := e then
    if let some left ← captureLeading c facts b dom inner point sharedKeys f cap then
      if let some both ← captureLeading c facts b dom inner point sharedKeys a left then return some both
  if let some source := e.written? then
    let type ← inner.typeOf e
    if !(← inner.isProposition type) && !dependsOnFact c facts type.toWireExpr then
      let fixed := e.dropNewest
      let actual := fixed.getD (.lam b dom e .default)
      let t ← c.typeOf actual
      if !dependsOnFact c facts t.toWireExpr then
        let source := source.scopedKey
        let keys := sharedKeys source
        let carrier := (type.subst (atPoint point)).toWireExpr
        if let some known := cap.find? source keys then
          unless known.carrier.equal carrier do throw "incompatible types at a displayed operand"
          return some cap
        let p := Parameter.operand cap.parameters.size t actual
        let value := if fixed.isSome then p.key else .app p.key point.toWireExpr
        let entry : ComparedValue := ⟨carrier, value⟩
        let next := {cap with parameters := cap.parameters.push p}
        if keys.isEmpty then return some {next with templateOnly := cap.templateOnly.insert source entry}
        return some {next with values := keys.foldl (fun vs k => vs.insert k entry) cap.values}
  return none

private def LeadingGuard.templateKeys (g : LeadingGuard Γ) (source : Written Nat) : List (Written Nat) := Id.run do
  -- A fixed operand keeps its authored key even if the displayed term has no coordinate.
  if (source.substM (fun i => if i == Γ.length then none else some (.ref i))).isSome then return [source]
  return g.sourceCoordinates.map fun key => source.substM (m := Id) fun i =>
    if i == Γ.length then key.written.scopedKey else .ref i

/-- Close the written equality over data. The only comparison premise is the
offset guard. The solution consumer receives the unspecialized template too. -/
def Inventory.registerLeading (reg : Inventory) (site : Site) (c : Context Γ) (g : LeadingGuard Γ)
    (index : Name) (body : Term ({name := index} :: Γ)) (written : Term (implicationBinder :: Γ)) :
    Read (LeadingUse Γ {name := index} × Inventory) := do
  let c := c.withSignatures reg.signatures
  let inner ← c.bind index g.domain
  let some carrier := (← inner.typeOf body).dropNewest | throw "element carrier depends on its coordinate"
  let guarded := c.underArrow g.condition
  let written ← guarded.cast written (carrier.weaken _)
  let facts ← proofLocals c
  let some template ← captureLeading c facts _ g.domain inner g.coordinate g.templateKeys body {}
    | throw "ellipsis body is not data"
  let some cap ← captureLeading c facts _ g.condition guarded (.var 0) (fun s => [s]) written template
    | throw "leading value is not data"
  let rhs := cap.render body g.coordinate g.templateKeys
  let lhs := cap.render written (.var 0) (fun s => [s])
  let guardKey := Expr.fvar (wireId (Γ := implicationBinder :: Γ) 0)
  let equality := mkApp3 (mkConst `Eq [← c.sortOf carrier]) carrier.toWireExpr lhs rhs
  let goal := Expr.forallE implicationBinder.name g.condition.toWireExpr (equality.abstract #[guardKey]) .default
  let ctx := c.comparisonPrefix facts
  let needed := ctx.prerequisites (freeLocals Γ ((cap.parameters.map (·.type)).push goal))
  let ordered := (List.finRange Γ.length).reverse.filter needed.contains
  if ordered.any facts.contains then throw "a leading equality requires a data telescope"
  let scope : SiteScope Γ := ⟨ordered.map (Parameter.localDecl ctx) ++ cap.parameters.toList, {}⟩
  let d ← domainRecord site (← scope.close goal true)
  return (⟨site,g,written,body,d.levelParams.map .param,scope.spine⟩, ← reg.insert (.leading d))

/-- Child indices in the expanded written slot. Prefix order numbers a selection
before its argument, even when its domain type refers to the argument's site.
The indices are kept nearest child first, so a child shares its parent's cells and
its hash extends the parent's: a site costs the reader one cell, whatever its depth.
A copied root-first path made the reader's memory quadratic in a formula's depth. -/
structure Position where
  private mk ::
  nearestFirst : List Nat
  hashCode : UInt64

instance : BEq Position := ⟨fun a b => a.hashCode == b.hashCode && a.nearestFirst == b.nearestFirst⟩
instance : Hashable Position := ⟨Position.hashCode⟩

def Position.root : Position := ⟨[], 7⟩

instance : Inhabited Position := ⟨.root⟩

/-- Left-to-right child ordinals, with the enclosing site preceding its children. -/
def Position.child (parent : Position) (field : Nat) : Position :=
  ⟨field :: parent.nearestFirst, mixHash parent.hashCode (hash field)⟩

/-- The child indices from the root. -/
def Position.toList (p : Position) : List Nat := p.nearestFirst.reverse

/-- The site at these child indices from the root. -/
def Position.ofList (indices : List Nat) : Position := indices.foldl .child .root

instance : ToString Position := ⟨fun p => toString p.toList⟩
instance : Ord Position := ⟨fun a b => compare a.toList b.toList⟩

inductive GuardKind where | conjunction | disjunction
  deriving DecidableEq

/-- Only an independent domain theorem may use the left operand of an ordinary
connective. The selected operation retains its original kernel arguments. -/
structure Guard (Γ : Binders) where
  kind : GuardKind
  position : Position
  left : Term Γ

def Guard.assumption (g : Guard Γ) (c : Context Γ) : Read (Term Γ) :=
  match g.kind with
  | .conjunction => pure g.left
  | .disjunction => c.call `Not [] #[g.left]

structure PartialUse (Γ : Binders) where
  private mk ::
  site : Site
  selected : Term Γ
  predicate : Term Γ
  guards : Array (Guard Γ)

def Inventory.registerPartial (reg : Inventory) (site : Site) (c : Context Γ) (selected predicate : Term Γ)
    (guards : Array (Guard Γ)) : Read (PartialUse Γ × Inventory) := do
  let c := c.withSignatures reg.signatures
  unless ← c.isProposition predicate do throw "a domain predicate must be a proposition"
  let guarded ← guards.foldrM (init := predicate) fun g body => do
    unless ← c.isProposition g.left do throw "a domain guard must be a proposition"
    let premise ← g.assumption c
    return .forallE implicationBinder premise (body.weaken _) .default
  let scope : SiteScope Γ := ⟨(List.finRange Γ.length).reverse.map (Parameter.localDecl c.recordedPrefix), {}⟩
  let d ← domainRecord site (← scope.close guarded.toWireExpr true)
  return (⟨site,selected,predicate,guards⟩, ← reg.insert (.partialDomain d))

/-- The prefix at the written site includes its binders and local definitions. -/
inductive Occurrence where
  | coordinate (context : Context Γ) (use : IndexUse Γ)
  | origin (context : Context Γ) (use : OriginUse Γ)
  | leading (context : Context Γ) (use : LeadingUse Γ b)
  | totalized (context : Context Γ) (use : PartialUse Γ)

def Occurrence.site : Occurrence → Site
  | .coordinate _ u => u.site
  | .origin _ u => u.site
  | .leading _ u => u.site
  | .totalized _ u => u.site

structure LocatedOccurrence where
  position : Position
  occurrence : Occurrence
  clause : Nat

private def LocatedOccurrence.key (loc : LocatedOccurrence) := (loc.position, loc.clause)

private def LocatedOccurrence.precedes (a b : LocatedOccurrence) : Bool :=
  if a.position == b.position then a.clause < b.clause else compare a.position b.position == .lt

/-- Endpoint arithmetic belongs to the range reader. A closed value can be
negative even when the frozen interface has no integer type. -/
inductive NodeValue (Γ : Binders) where
  | term (value type : Term Γ)
  | closedEndpoint (value : Int)
  | openEndpoint (expression : Endpoint Γ)

/-- The value of a written subtree in the context in which it was read. -/
structure TypedNode where
  private mk ::
  scope : Binders
  context : Context scope
  value : NodeValue scope

def TypedNode.ofTerm (c : Context Γ) (term : Term Γ) : Read TypedNode := do
  return ⟨Γ, c, .term term (← c.typeOf term)⟩

def TypedNode.ofEndpoint (c : Context Γ) (e : Endpoint.Reading Γ) : TypedNode :=
  ⟨Γ, c, match e.closed with | some n => .closedEndpoint n | none => .openEndpoint e.tree⟩

structure WrittenNodes where
  private mk ::
  private rows : Std.HashMap Position TypedNode

def WrittenNodes.empty : WrittenNodes := ⟨{}⟩
def WrittenNodes.size (nodes : WrittenNodes) := nodes.rows.size
def WrittenNodes.find? (nodes : WrittenNodes) (path : Position) := nodes.rows[path]?

def WrittenNodes.insert (nodes : WrittenNodes) (path : Position) (row : TypedNode) : Read WrittenNodes := do
  if nodes.rows.contains path then throw s!"a written subtree was elaborated twice at {path}"
  return ⟨nodes.rows.insert path row⟩

private def WrittenNodes.rename (nodes : WrittenNodes) (f : Name → Name) (sigs : Signatures) : WrittenNodes :=
  ⟨nodes.rows.fold (init := {}) fun rows path n =>
    let value := match n.value with
      | .term t ty => NodeValue.term (t.mapConstants f) (ty.mapConstants f)
      | .closedEndpoint z => .closedEndpoint z
      | .openEndpoint e => .openEndpoint e
    rows.insert path ⟨n.scope, n.context.mapConstants f sigs, value⟩⟩

structure TypedFormula (Γ : Binders) where
  term : Term Γ
  written : WrittenNodes

structure Reading (Γ : Binders) extends TypedFormula Γ where
  inventory : Inventory
  sites : Array LocatedOccurrence

def Reading.occurrences (r : Reading Γ) := r.sites.map (·.occurrence)

private abbrev Names := Std.HashMap Name Name

private def renamedExpr (names : Names) (e : Expr) : Expr :=
  e.replace fun node => do
    let .const n us := node | none
    return .const (← names[n]?) us

private def Registration.rename (r : Registration) (names : Names) : Registration := Id.run do
  let constant := fun (d : ConstantVal) =>
    {d with name := names[d.name]?.getD d.name, type := renamedExpr names d.type}
  let d := {r.mandatory with toConstantVal := constant r.mandatory.toConstantVal}
  return match r with
    | .leading _ => .leading d
    | .formation _ => .formation d
    | .partialDomain _ => .partialDomain d
    | .membership _ i => .membership d
        {i with toConstantVal := constant i.toConstantVal, value := renamedExpr names i.value}

private def Occurrence.number (site : Site) (f : Name → Name) (sigs : Signatures) : Occurrence → Occurrence
  | .coordinate c u =>
    .coordinate (c.mapConstants f sigs) {u with
      site
      arguments := u.arguments.map (·.mapConstants f)
      obligation := u.obligation.mapConstants f}
  | .origin c u =>
    .origin (c.mapConstants f sigs) {u with
      site
      signedOrigin := u.signedOrigin.mapConstants f
      arguments := u.arguments.map (·.mapConstants f)}
  | .leading c u =>
    let g := u.guard
    .leading (c.mapConstants f sigs) {u with
      site
      arguments := u.arguments.map (·.mapConstants f)
      guard := {g with
        domain := g.domain.mapConstants f
        condition := g.condition.mapConstants f
        coordinate := g.coordinate.mapConstants f}
      written := u.written.mapConstants f
      body := u.body.mapConstants f}

  | .totalized c u =>
    .totalized (c.mapConstants f sigs) {u with
      site
      selected := u.selected.mapConstants f
      predicate := u.predicate.mapConstants f
      guards := u.guards.map fun g => {g with left := g.left.mapConstants f}}

/-- One elaboration fixes the operands, telescopes and definitions in dependency
order. Assign dense source ordinals by renaming only this slot's fresh constants.
No name or proof from the caller's inventory participates in the substitution. -/
def Inventory.finishSlot (initial staged : Inventory) (owner : Name) (offset : Nat)
    (term : Term Γ) (visits : Array LocatedOccurrence) (written : WrittenNodes) : Read (Reading Γ) := do
  let source := visits.qsort LocatedOccurrence.precedes
  let mut ranks : Std.HashMap (Position × Nat) Site := {}
  let mut names : Names := {}
  for h : i in [:source.size] do
    let loc := source[i]
    if ranks.contains loc.key then throw "a written range position was elaborated twice"
    let old := loc.occurrence.site
    let site : Site := ⟨owner, offset+i+1, Nat.zero_lt_succ _⟩
    ranks := ranks.insert loc.key site
    if old.domainName != site.domainName then
      names := names.insert old.domainName site.domainName
      if loc.occurrence matches .coordinate .. then names := names.insert old.indexName site.indexName
  if names.isEmpty then return {term, written, inventory := staged, sites := source}
  let records := staged.entries.extract initial.entries.size staged.entries.size
  unless records.size == visits.size do throw "range registrations differ from the written occurrences"
  let rename := fun n => names[n]?.getD n
  let mut reg := initial
  let mut numbered := #[]
  for loc in visits, entry in records do
    let .domain record := entry | throw "unexpected lifted slot among domain sites"
    unless record.mandatory.name == loc.occurrence.site.domainName do throw "misplaced range registration"
    let some site := ranks[loc.key]? | throw "missing written range ordinal"
    numbered := numbered.push {loc with occurrence := loc.occurrence.number site rename reg.signatures}
    reg ← reg.insert (record.rename names)
  return {term := term.mapConstants rename, written := written.rename rename reg.signatures,
          inventory := reg, sites := numbered.qsort LocatedOccurrence.precedes}

end ArtaReader.Range
