module
public import ArtaReader.Key

/-!
# Canonical Instance Election

Implements coherent typeclass dictionary election (`elect`) at a single `Key Γ`. When multiple
ordinary instance derivations exist for the same key, `elect` checks pairwise definitional
agreement across all non-displaced candidates, verifies every `Choice` displacement rule (refusing
gratuitous displacements on freshly declared choices), enforces compatibility with frozen/retained
commitments from earlier chapters, and deterministically selects one representative.

**Design choices:**
- **Pairwise two-way agreement (`agree`).** Because bounded kernel conversion is not guaranteed
  to be transitive or symmetric under resource limits, `elect` checks every required pair directly
  in both directions (`j.directed a b && j.directed b a`).
- **Deterministic tie-breaking (`earlier`).** Among surviving agreeing candidates (when no
  `retained` commitment pins one), non-conjectural candidates beat conjectural ones, sorted
  deduplicated hole lists are compared lexicographically with `Name.lt`, and finally `Source.lt`
  orders `host < book < localBinder`.
- **Two-class `FormulaRead` monad.** Combines `SearchWork` fuel with `Canonical.Error` so parsing
  and elaboration share one fuel allowance while preserving the distinction between author refusals
  and engine `noVerdict` outcomes.
-/
public section
namespace ArtaReader.Canonical
open Lean

variable {Γ : Binders} {k : Key Γ}

/-- Provenance of a candidate dictionary: a fixed host row, a book-declared row, or a local
instance binder in scope `Γ`. -/
inductive Source (Γ : Binders) where
  | host (owner row : Name)
  | book (owner row : Name)
  | localBinder (index : Var Γ)
  deriving BEq, Repr

private def Source.lt : Source Γ → Source Γ → Bool
  | .host a n, .host b m | .book a n, .book b m => if a == b then Name.lt n m else Name.lt a b
  | .host .., .book .. | .host .., .localBinder _ | .book .., .localBinder _ => true
  | .localBinder i, .localBinder j => i.val < j.val
  | _, _ => false

mutual
  /-- Every solved premise records the actual key, term and derivation in the
  telescope in which lookup took place. A coordinate cannot escape its binder. -/
  inductive Derivation : Binders → Type where
    | atKey {Δ : Binders} (key : Key Δ) (source : Source Δ) (value : Term Δ)
        (outputs : List (Term Δ)) (premises : Premises Δ) : Derivation Δ
    | under {Δ : Binders} (b : Binder) (domain : Term Δ) (body : Derivation (b :: Δ))
        (info : BinderInfo) : Derivation Δ
  inductive Premises : Binders → Type where
    | nil {Δ : Binders} : Premises Δ
    | cons {Δ : Binders} (head : Derivation Δ) (tail : Premises Δ) : Premises Δ
end

/-- An ordinary path instantiated with the representatives of its directed premises. -/
structure Candidate (k : Key Γ) where
  source : Source Γ
  value : Term Γ
  outputs : List (Term Γ) := []
  outputLevels : List Level := []
  premises : List (Derivation Γ) := []
  holes : List Name := []
  conjectural : Bool := false

def Candidate.derivation (c : Candidate k) : Derivation Γ :=
  .atKey k c.source c.value c.outputs (c.premises.foldr .cons .nil)

mutual
  /-- Select data from the elected derivation. A dictionary that depends
  on a coordinate belongs in that coordinate's scope. -/
  def Derivation.bookDictionaries {Δ : Binders} (ctx : Context Δ) : Derivation Δ → Read (List (Term Δ))
    | .atKey _ source v _ ps => do
      let sub ← ps.bookDictionaries ctx
      if source matches .book .. then
        let u ← ctx.sortOf (← ctx.typeOf v)
        if u.isNeverZero then return (v :: sub).eraseDups
      return sub
    | .under b d body bi => do
      let ds ← body.bookDictionaries (ctx.underBinder b d bi)
      return ds.filterMap Term.dropNewest
  def Premises.bookDictionaries {Δ : Binders} (ctx : Context Δ) : Premises Δ → Read (List (Term Δ))
    | .nil => pure []
    | .cons head tail => do
      return ((← head.bookDictionaries ctx) ++ (← tail.bookDictionaries ctx)).eraseDups
end

/-- Names have already been resolved to scoped ordinary rows or a particular local. -/
structure Choice (k : Key Γ) where
  owner : Name
  selected : Source Γ
  firstRival : Source Γ
  otherRivals : List (Source Γ) := []

def Choice.rivals (c : Choice k) : List (Source Γ) := c.firstRival :: c.otherRivals

/-- Sealed result of `elect` at key `k`: the chosen `representative`, all `raw` candidates, all
applied `choices`, and the sources `displaced` by those choices. -/
structure Result (k : Key Γ) where
  private mk ::
  representative : Candidate k
  raw : List (Candidate k)
  choices : List (Choice k)
  displaced : List (Source Γ)

/-- Transport an election, including a completed absence, only to a call with
the exact input spellings. Caller expectations are checked after this step. -/
def Result.atSameInputs? (old next : Key Γ) (r : Option (Result old)) : Option (Option (Result next)) := do
  guard (old.sameCallInputs next)
  let candidate (c : Candidate old) : Candidate next :=
    ⟨c.source,c.value,c.outputs,c.outputLevels,c.premises,c.holes,c.conjectural⟩
  let choice (c : Choice old) : Choice next := ⟨c.owner,c.selected,c.firstRival,c.otherRivals⟩
  return r.map fun v => ⟨candidate v.representative,v.raw.map candidate,v.choices.map choice,v.displaced⟩

/-- A caller's expectation never restricts the set searched. -/
inductive ExpectedOutput (Γ : Binders) where
  | bind
  | check (value : Term Γ)

/-- Operations in the fixed kernel view at this key. Conversion errors, including fuel
exhaustion, propagate. The directed operation checks nested binder domains at their cuts. -/
structure Judgments (k : Key Γ) where
  typeCandidate : Candidate k → Check Unit
  directed : Term Γ → Term Γ → Check Bool
  sameSpelling : Term Γ → Term Γ → Bool

/-- Checks mutual definitional agreement between `a` and `b` using both directions of
`j.directed`. -/
def agree (j : Judgments k) (a b : Term Γ) : Check Bool := do
  let fwd ← j.directed a b
  let rev ← j.directed b a
  return fwd && rev

private def refuse (k : Key Γ) (why : String) : Check α :=
  throw (.refused s!"{k.className} on {k.inputLocations}: {why}")

private def requirePath (k : Key Γ) (raw : List (Candidate k)) (source : Source Γ) :
    Check (Candidate k) := do
  match raw.filter (·.source == source) with
  | [c] => return c
  | [] => refuse k s!"no ordinary derivation from {repr source}"
  | _ => refuse k s!"ambiguous derivation from {repr source}"

private def pairs (xs : List α) (check : α → α → Check Unit) : Check Unit := do
  match xs with
  | [] => return
  | x :: tail => tail.forM (check x); pairs tail check

private def compareOutputs (j : Judgments k) (a b : Candidate k) : Check Unit := do
  let mismatch := s!"incompatible outputs from {repr a.source} and {repr b.source}"
  unless a.outputLevels.length == b.outputLevels.length &&
      (a.outputLevels.zip b.outputLevels).all (fun (x, y) => x.isEquiv y) &&
      a.outputs.length == b.outputs.length do refuse k mismatch
  for (x,y) in a.outputs.zip b.outputs do
    unless ← agree j x y do refuse k mismatch

private def compareKept (j : Judgments k) (a b : Candidate k) : Check Unit := do
  unless ← agree j a.value b.value do
    refuse k s!"conflicting dictionaries from {repr a.source} and {repr b.source}"

private def earlier (a b : Candidate k) : Bool :=
  if a.conjectural != b.conjectural then !a.conjectural
  else
    let ah := a.holes.eraseDups.mergeSort Name.lt
    let bh := b.holes.eraseDups.mergeSort Name.lt
    if ah != bh then List.lex ah bh Name.lt else a.source.lt b.source

/-- Check R1.4 on the complete raw set. A new declaration must justify every rival in its
own telescope. A previously justified rival can agree after specialization and then survives.
All required comparisons are direct, since kernel conversion need not be transitive. -/
def elect (j : Judgments k) (raw : List (Candidate k)) (inherited fresh : List (Choice k))
    (freezes : List (Candidate k)) (retained : Option (Candidate k) := none) : Check (Result k) := do
  let choices := inherited ++ fresh
  let freezes := retained.toList ++ freezes
  if raw.isEmpty then refuse k "no ordinary candidate"
  let sources := raw.map (·.source)
  if sources.eraseDups.length != sources.length then refuse k "ambiguous ordinary row identity"
  for c in raw ++ freezes do j.typeCandidate c
  pairs (raw ++ freezes) (compareOutputs j)
  let mut chosen := []
  let mut named := []
  for choice in choices do
    let c ← requirePath k raw choice.selected
    if choice.rivals.contains c.source || choice.rivals.eraseDups.length != choice.rivals.length then
      refuse k s!"self or duplicate displacement in {choice.owner}"
    for source in choice.rivals do
      let _ ← requirePath k raw source
      named := source :: named
    chosen := c :: chosen
  for f in freezes do
    let c ← requirePath k raw f.source
    compareKept j f c
  let required := raw.filter (fun c => !named.contains c.source) ++ chosen ++ freezes
  pairs required (compareKept j)
  let mut kept := []
  let mut displaced := []
  for c in raw do
    if named.contains c.source && (← required.anyM fun r => do return !(← agree j c.value r.value)) then
      displaced := c.source :: displaced
    else kept := c :: kept
  for choice in fresh do
    for rival in choice.rivals do
      unless displaced.contains rival do
        refuse k s!"gratuitous displacement of {repr rival} by {choice.owner}"
  pairs (kept ++ chosen ++ freezes) (compareKept j)
  let eligible := if chosen.isEmpty then kept else chosen
  let elected :: rest := eligible | refuse k "no surviving election"
  let representative := retained.getD (rest.foldl (fun best c => if earlier c best then c else best) elected)
  return ⟨representative, raw, choices, displaced.reverse⟩

/-- Reflexivity obligations for emitting the elected spelling. Each surviving
different spelling must agree directly with it, even after specialization. -/
def Result.agreements (result : Result k) (ctx : Context Γ) (params : List Name) :
    Read (Array Agreement) := do
  let value := result.representative.value
  let others := result.raw.filter fun c => !result.displaced.contains c.source && c.value != value
  if others.isEmpty then return #[]
  let elected : Representative Γ := ⟨← ctx.typeOf value, value⟩
  let mut obligations := #[]
  for c in others do
    let raw : Representative Γ := ⟨← ctx.typeOf c.value, c.value⟩
    let pair ← Agreement.between ctx params raw elected
    unless obligations.contains pair do obligations := obligations.push pair
  return obligations

/-- Recheck outputs against the caller even on a cache hit. Checking a known output permits
conversion. Binding an unknown requires every original producer to give it the same spelling. -/
def returnOutputs (j : Judgments k) (result : Result k) (expected : List (ExpectedOutput Γ)) :
    Check (List (Term Γ)) := do
  let c := result.representative
  unless expected.length == c.outputs.length do refuse k "wrong number of expected outputs"
  let mut values := []
  for (want, i) in expected.zipIdx do
    let some first := c.outputs[i]? | refuse k "representative is missing an output"
    for other in result.raw do
      let some v := other.outputs[i]? | refuse k "producer is missing an output"
      match want with
      | .bind => unless j.sameSpelling first v do
          refuse k s!"different output spellings from {repr c.source} and {repr other.source}"
      | .check t => unless ← agree j t v do refuse k s!"wrong output from {repr other.source}"
    values := (match want with | .bind => first | .check t => t) :: values
  return values.reverse

end ArtaReader.Canonical

namespace ArtaReader

/-- A source reader can compose decoding, parsing and elaboration under one work
allowance. A formation rule may also return no verdict for its own reason. -/
abbrev FormulaRead := ExceptT Canonical.Error SearchWork

instance : MonadLift Read FormulaRead where
  monadLift r := ExceptT.mk (pure (r.mapError .refused))

instance : MonadLift Search FormulaRead where
  monadLift := ExceptT.adapt .refused

def FormulaRead.result (r : FormulaRead α) (fuel : Nat := Search.defaultFuel)
    (exhausted : String := Search.exhaustedReason) : Canonical.Check α :=
  (r.run.run' fuel).getD (.error (.noVerdict exhausted))

instance : MonadLift Canonical.Check FormulaRead where
  monadLift r := ExceptT.mk (pure r)

end ArtaReader
