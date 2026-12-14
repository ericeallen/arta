module
public import ArtaReader.Term

/-!
# Structural Typeclass Keys and Agreement Obligations

Normalizes typeclass lookup keys so that two queries differing only in proof arguments, closed
natural-number sums, or dictionary spellings hash to the same `Key Γ`, while emitting explicit
kernel reflexivity obligations (`Agreement`) for every dictionary replacement performed.

**Design choices:**
- **Dedicated sentinel scope (`IndexScope`).** Appends two synthetic trailing binders (`proofSlot`
  and `worldEntry`) outside the real context `Γ` so normalized index terms cannot collide with any
  author-written variable. Proof arguments collapse to `proofSlot <domain>` (proof irrelevance),
  and dictionary arguments collapse to `worldEntry <class key> <elected representative>`.
- **Deferred kernel certification (`KeyPlan`).** `Key.prepareChecked` returns a sealed `KeyPlan`
  pairing the proposed `Key` with all required forward/reverse `Eq`/`HEq` `Agreement` declarations;
  callers obtain the `Key` only by passing every `Agreement` through `checkWith` (or confirming
  `agreements` is empty via `unchanged`).

**Map:**
- `Error`, `Check`, `IndexScope`, `Key`: two-class error monad (`refused` vs `noVerdict`) and
  normalized lookup keys.
- `ReflDecl`, `Agreement`, `Representative`, `KeyWorld`, `KeyPlan`: reflexivity proof obligations
  and world lookup hooks.
- `closedNaturalIndex?`, `naturalOffset?`, `keyTerm`, `KeyWorld.sameInput`, `Key.prepareChecked`:
  key normalization and agreement collection.
-/
public section
namespace ArtaReader.Canonical
open Lean

/-- Outcome error of canonical resolution: an author-level `refused` error or an engine/resource
`noVerdict` failure. -/
inductive Error where
  | refused (why : String)
  | noVerdict (why : String)
  deriving Repr, BEq

abbrev Check := Except Error

instance : MonadLift Read Check where
  monadLift a := a.mapError Error.refused

/-- The two final coordinates belong only to structural indices. Source terms
are weakened into this scope, so neither a proof wildcard nor a world entry
can collide with a term supplied by a book. Ordinary binders extend the front. -/
abbrev IndexScope (Γ : Binders) : Binders := Γ ++ [{name := `proofSlot}, {name := `worldEntry}]

private def inIndex (t : Term Γ) : Term (IndexScope Γ) :=
  t.rename fun i => ⟨i.val, by simp [IndexScope]; omega⟩

private def proofIndex (type : Term (IndexScope Γ)) : Term (IndexScope Γ) :=
  .app (.var ⟨Γ.length, by simp [IndexScope]⟩) type

private def entryIndex (type value : Term (IndexScope Γ)) : Term (IndexScope Γ) :=
  .app (.app (.var ⟨Γ.length+1, by simp [IndexScope]⟩) type) value

/-- Output slots do not participate in the search index. -/
structure Key (Γ : Binders) where
  private mk ::
  className : Name
  independentLevels : List Level
  inputs : List (Term Γ)
  /-- The input expressions, with each dictionary slot occupied by the key
  of its world entry. Together these two projections identify both the entry
  and its elected term, including entries below dependent binders. -/
  private entryKeys : List (Term (IndexScope Γ))
  private originalInputs : List (Term Γ)
  private operandSpan : Option OperandSpan

def Key.inputLocations (k : Key Γ) := PathLocator.inputs k.inputs k.operandSpan

def Key.sameIndex (a b : Key Γ) : Bool :=
  a.className == b.className && a.independentLevels == b.independentLevels &&
    a.entryKeys == b.entryKeys

instance : BEq (Key Γ) := ⟨Key.sameIndex⟩

def Key.indexInputs (k : Key Γ) : List (Term (IndexScope Γ)) := k.entryKeys

/-- Reuse requires the actual inputs and all binder hints as well as structural
key equality. A fresh spelling still gets its own provenance and witnesses. -/
def Key.sameCallInputs (a b : Key Γ) : Bool :=
  a.className == b.className && a.independentLevels == b.independentLevels &&
    a.inputs.isEqv b.inputs Term.identical && a.entryKeys.isEqv b.entryKeys Term.identical &&
    a.originalInputs.isEqv b.originalInputs Term.identical

/-- The two expressions are closed over the same prefix, including its lets. -/
structure ReflDecl where
  levelParams : List Name
  type : Term []
  value : Term []
  deriving BEq

/-- A two-way (`forward` and `reverse`) reflexivity obligation certifying that a `raw` dictionary
or proof agrees definitionally with its `elected` representative. -/
structure Agreement where
  raw : PathLocator
  elected : PathLocator
  forward : ReflDecl
  reverse : ReflDecl
  deriving BEq

/-- The reference returned by a world lookup. Its type includes the output slots. -/
structure Representative (Γ : Binders) where
  type : Term Γ
  value : Term Γ

/-- The linker and the within-chapter resolver agree on this interface. Lookup
gets a class key, never the path that prompted the lookup. The cut extends
along the actual binders when a key contains a function type or a subtype. -/
structure KeyWorld (Γ : Binders) where
  entries : List (Key Γ × Representative Γ) := []
  /-- Classes whose dictionary parameters may have ordinary implicit visibility
  in a declaration, as for the monoid parameter of StarAddMonoid. -/
  classes : List Name := []
  outputLevels : Name → List Nat := fun _ => []
  derive : {Δ : Binders} → Context Δ → Key Δ → List (Term Δ) → Check (Representative Δ) :=
    fun _ k _ => throw (.refused s!"missing world entry for {k.className} on {k.inputLocations}")

/-- Entries for outer variables preserve their meaning inside the new binder. -/
private def KeyWorld.under (w : KeyWorld Γ) (b : Binder) : KeyWorld (b :: Γ) where
  derive := w.derive
  classes := w.classes
  outputLevels := w.outputLevels
  entries := w.entries.map fun (k, r) =>
    (⟨k.className, k.independentLevels, k.inputs.map (·.weaken b), k.entryKeys.map (·.weaken b),
      k.originalInputs.map (·.weaken b), k.operandSpan⟩,
     ⟨r.type.weaken b, r.value.weaken b⟩)

private def KeyWorld.find (w : KeyWorld Γ) (ctx : Context Γ) (k : Key Γ) (outputs : List (Term Γ)) :
    Check (Representative Γ) := do
  match w.entries.filter (·.1 == k) with
  | [] => w.derive ctx k outputs
  | [(_, r)] => return r
  | _ => throw (.refused s!"ambiguous world entry for {k.className} on {k.inputLocations}")

private def reflexivity (ctx : Context Γ) (params : List Name) (u : Level)
    (a b : Representative Γ) : ReflDecl := Id.run do
  let sameType := a.type == b.type
  let equality := if sameType then (Term.const `Eq [u]).apps #[a.type, a.value, b.value]
    else (Term.const `HEq [u]).apps #[a.type, a.value, b.type, b.value]
  let proof := (Term.const (if sameType then `Eq.refl else `HEq.refl) [u]).apps #[a.type, a.value]
  return ⟨params, ctx.closeType equality, ctx.close proof⟩

/-- Use the same typed, two-way obligation for a captured structure and its
guard as for a dictionary occurrence and its representative. -/
def Agreement.between (ctx : Context Γ) (params : List Name) (a b : Representative Γ) :
    Read Agreement := do
  let (raw, elected) := PathLocator.pair ctx.sigs a.value b.value
  let u ← ctx.sortOf a.type
  unless u.isEquiv (← ctx.sortOf b.type) do
    throw s!"incompatible universes at {raw} and {elected}"
  return ⟨raw, elected, reflexivity ctx params u a b, reflexivity ctx params u b a⟩

/-- Keep each changed occurrence, including its original path, until its exact
forward and reverse declarations have checked. A missing witness cannot make a
new key available to the caller. -/
structure KeyPlan (Γ : Binders) where
  private mk ::
  private proposed : Key Γ
  agreements : Array Agreement

def KeyPlan.rawInputs (plan : KeyPlan Γ) := plan.proposed.originalInputs

/-- The pure reader can use an index immediately only when no spelling changed.
Replaying a changed index belongs to the verified-checker boundary. -/
def KeyPlan.unchanged (plan : KeyPlan Γ) : Read (Key Γ) := do
  if let some pair := plan.agreements[0]? then
    throw s!"missing checked agreement between {pair.raw} and {pair.elected}"
  return plan.proposed

def Agreement.checkWith (a : Agreement) (verify : Agreement → Check Unit) : Check Unit :=
  (verify a).mapError fun
    | .refused why => .refused s!"{why} between {a.raw} and {a.elected}"
    | .noVerdict why => .noVerdict why

private def afterAgreements (value : α) (agreements : Array Agreement) (verify : Agreement → Check Unit) : Check α := do
  for a in agreements do a.checkWith verify
  return value

def KeyPlan.checkWith (plan : KeyPlan Γ) (verify : Agreement → Check Unit) : Check (Key Γ) :=
  afterAgreements plan.proposed plan.agreements verify

private abbrev Form := StateT (Array Agreement) Check

private structure Indexed (Γ : Binders) where
  value : Term Γ
  entries : Term (IndexScope Γ)

/-- The slot contains a proof precisely when its instantiated domain has sort
zero. The sort of Prop itself is one. -/
def proofDomain (ctx : Context Γ) (domain : Term Γ) : Bool :=
  (ctx.isProposition domain).toOption == some true

/-- The instance slots of a declaration, including implicit parameters at a
declared class type. Keys and the comparison of emitted terms use this rule. -/
def KeyWorld.dictionarySlot (w : KeyWorld Γ) (bi : BinderInfo) (domain : Term Δ) : Bool :=
  bi == .instImplicit || (bi != .default && match domain.getAppFn with
    | .const n _ => w.classes.contains n || w.entries.any (·.1.className == n)
    | _ => false)

private def inputSlots (w : KeyWorld Γ) : Term Δ → List Bool
  | .forallE _ d t bi =>
    if d.isAppOf `outParam then inputSlots w t else w.dictionarySlot bi d :: inputSlots w t
  | _ => []

/-- The dictionary inputs of the class itself, after omitting its outputs. -/
def KeyWorld.dictionaryInputs? (w : KeyWorld Γ) (ctx : Context Γ) (cls : Name) : Option (List Bool) :=
  (ctx.sigs[cls]?).map fun s => inputSlots w s.type

private structure ArgumentSlot (Γ : Binders) where
  domain : Term Γ
  dictionary : Bool

/-- Missing output parameters stay unbound. When a later domain depends on
one, its actual argument supplies the type until lookup checks all outputs.
Every domain determined by the inputs comes from the class declaration. -/
private def KeyWorld.arguments (w : KeyWorld Γ) (ctx : Context Γ) (cls : Name)
    (us : List Level) (inputs : List (Term Γ)) : Read (List (Term Γ × Option (ArgumentSlot Γ))) := do
  let some sig := ctx.sigs[cls]? | return inputs.map fun t => (t,(ctx.typeOf t).toOption.map (⟨·,false⟩))
  let independent := sig.levels.zipIdx.filterMap fun (n,i) => if (w.outputLevels cls).contains i then none else some n
  let levels := independent.zip us
  let ops : Term.SubstOps Option := {level := fun u => do
    guard (sig.levels.all fun n => !(Level.param n).occurs u || (levels.lookup n).isSome)
    return u.substParams fun n => levels.lookup n}
  let rec consume {Δ : Binders} (t : Term Δ) (values : Var Δ → Option (Term Γ))
      (remaining : List (Term Γ)) : Read (List (Term Γ × Option (ArgumentSlot Γ))) := do
    match t with
    | .forallE _ d body bi =>
      if d.isAppOf `outParam then return ← consume body (Var.split none values) remaining
      let a :: rest := remaining | throw s!"missing input to {cls}"
      let domain ← ((unwrapType d).substM ops values).elim (ctx.typeOf a) pure
      let slot := ⟨domain,w.dictionarySlot bi domain⟩
      return (a,some slot) :: (← consume body (Var.split (some a) values) rest)
    | _ =>
      unless remaining.isEmpty do throw s!"excess input to {cls}"
      return []
  consume sig.type Fin.elim0 inputs

private def makeKey (ctx : Context Γ) (w : KeyWorld Γ) (visit : Term Γ → Option (ArgumentSlot Γ) → Form (Indexed Γ))
    (cls : Name) (us : List Level)
    (inputs : List (Term Γ)) : Form (Key Γ) := do
  let indexed ← (← w.arguments ctx cls us inputs).mapM fun (t,slot) => visit t slot
  return ⟨cls, us, indexed.map (·.value), indexed.map (·.entries), inputs, ctx.operandSpan⟩

/-- Split a saturated class application in its declared telescope. An outParam
is returned by lookup. A semiOutParam remains an input. -/
private def classInputs (ctx : Context Γ) (w : KeyWorld Γ) (domain : Term Γ) :
    Read (Name × List Level × List (Term Γ) × List (Term Γ)) := do
  let .const cls us := domain.getAppFn | throw s!"expected an instance class at {ctx.operand domain}"
  let mut ty ← ctx.typeOf domain.getAppFn
  let mut inputs := []
  let mut outputs := []
  for a in domain.getAppArgs do
    let .forallE _ d body _ := ty | throw s!"excess class argument to {cls}"
    if d.isAppOf `outParam then outputs := a :: outputs else inputs := a :: inputs
    ty := body.instantiate a
  unless ty.isSort do throw s!"unsaturated class {ctx.operand domain}"
  let independent := us.zipIdx.filterMap fun (u,i) => if (w.outputLevels cls).contains i then none else some u
  return (cls, independent, inputs.reverse, outputs.reverse)

/-- Recognize exactly the pinned natural-number addition, either as a primitive or
in its written form. A book can supply a different addition on the same carrier. -/
def isNaturalAddition (f : Term Γ) : Bool :=
  f == .const `Nat.add [] ||
    f == (Term.const `HAdd.hAdd [.zero,.zero,.zero]).apps
      #[.const `Nat [], .const `Nat [], .const `Nat [],
        (Term.const `instHAdd [.zero]).apps #[.const `Nat [], .const `instAddNat []]]

/-- The value of a closed natural index built from literals and addition.
An overloaded literal counts only with the kernel's standard Nat dictionary. -/
def closedNaturalIndex? : Term Γ → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app f a _) b _ => do
    if isNaturalAddition f then return (← closedNaturalIndex? a) + (← closedNaturalIndex? b)
    guard (f == .app (.const `OfNat.ofNat [.zero]) (.const `Nat []))
    let .lit (.natVal n) := a | none
    guard (b == .app (.const `instOfNatNat []) a)
    return n
  | _ => none

/-- An ordinary row can recover just the left formal of a natural sum with
a closed offset. The complete specialized expression is still checked. -/
def naturalOffset? : Term Γ → Option (Var Γ × Nat)
  | .app (.app f (.var i) _) offset _ => do
    guard (isNaturalAddition f)
    return (i, ← closedNaturalIndex? offset)
  | _ => none

/-- Every application uses the actual binder mode in the declaration. Both the
path and its premises are visited, including below binders. The fuel bounds
visits through the types of instance slots and through the written expressions. -/
private def keyTerm (params : List Name) (fuel : Nat) (w : KeyWorld Γ) (ctx : Context Γ)
    (t : Term Γ) (normalizeIndices := true) (slot : Option (ArgumentSlot Γ) := none) : Form (Indexed Γ) := do
  let fuel + 1 := fuel | throw (.noVerdict "structural key fuel exhausted")
  let proof ← slot.bindM fun s => do
    unless proofDomain ctx s.domain do return none
    -- Variables and constants are typed by their checked context entry. For
    -- compound proofs (or a different declared type), check the whole proof at
    -- the slot. Its body supplies no coordinates to the index.
    unless (t matches .var _ | .const ..) && (← ctx.typeOf t) == s.domain do
      let raw : Representative Γ := ⟨s.domain,t⟩
      let typed ← Agreement.between ctx params raw raw
      modify fun pairs => if pairs.contains typed then pairs else pairs.push typed
    return some (proofIndex (Γ := Γ) (← keyTerm params fuel w ctx s.domain).entries)
  -- A maximal Nat-valued input is treated as a whole. In particular,
  -- n + (1+1) and products keep the spelling of all of their operands.
  let natural := normalizeIndices && (t matches .app ..) && (ctx.typeOf t).toOption.any (·.isConstOf `Nat)
  let descend := normalizeIndices && !natural
  let visit := fun x => keyTerm params fuel w ctx x descend
  let indexed ← (do
    if let some index := proof then return ⟨t,index⟩
    match t with
    | .var _ | .const .. | .lit _ | .sort _ => return ⟨t, inIndex t⟩
    | .proj n i x =>
      let x' ← visit x
      return ⟨.proj n i x'.value, .proj n i x'.entries⟩
    | .forallE b d body bi | .lam b d body bi =>
      let d' ← visit d
      let body' ← keyTerm params fuel (w.under b) (ctx.underBinder b d bi) body descend
      if t matches .forallE .. then
        return ⟨.forallE b d'.value body'.value bi, .forallE b d'.entries body'.entries bi⟩
      return ⟨.lam b d'.value body'.value bi, .lam b d'.entries body'.entries bi⟩
    | .letE b d val body nd =>
      let d' ← visit d
      let val' ← visit val
      let body' ← keyTerm params fuel (w.under b) (ctx.underBinder b d .default (some (val, nd))) body descend
      return ⟨.letE b d'.value val'.value body'.value nd, .letE b d'.entries val'.entries body'.entries nd⟩
    | .app f a written =>
      let f' ← visit f
      let .forallE _ domain _ bi := unwrapType (← ctx.typeOf f) | throw (.refused s!"expected a function: {ctx.operand f}")
      let a' ← keyTerm params fuel w ctx a descend (some ⟨domain,w.dictionarySlot bi domain⟩)
      return ⟨.app f'.value a'.value written, .app f'.entries a'.entries⟩)
  if let some arg := slot.filter (·.dictionary) then
    let (cls, us, inputs, outputs) ← classInputs ctx w arg.domain
    let key ← makeKey ctx w (fun x slot => keyTerm params fuel w ctx x true slot) cls us inputs
    let r ← w.find ctx key outputs
    if t != r.value then
      let raw : Representative Γ := ⟨← ctx.typeOf t, t⟩
      let pair ← Agreement.between ctx params raw r
      modify fun pairs => if pairs.contains pair then pairs else pairs.push pair
    let elected ← if let some index := proof then pure index
      else if t == r.value then pure indexed.entries
      else (·.entries) <$> keyTerm params fuel w ctx r.value
    let identity := (Term.const key.className key.independentLevels).apps key.entryKeys.toArray
    return ⟨r.value, entryIndex (Γ := Γ) identity elected⟩
  -- Visit the original expression first so its instance arguments still
  -- require their world entries and any necessary agreement witnesses.
  if natural then
    if let some n := closedNaturalIndex? t <|> closedNaturalIndex? indexed.value then
      return ⟨.lit (.natVal n), .lit (.natVal n)⟩
  return indexed

/-- Two occurrences of a row parameter must have the same index. Each
spelling is checked in the query's world before its index is compared. -/
def KeyWorld.sameInput (w : KeyWorld Γ) (ctx : Context Γ) (params : List Name)
    (verify : Agreement → Check Unit) (a b : Term Γ) : Check Bool := do
  let index := fun t => do
    let domain ← (ctx.typeOf t).mapError Error.refused
    let (arg,agreements) ← (keyTerm params 256 w ctx t true (some ⟨domain,false⟩)).run #[]
    afterAgreements arg.entries agreements verify
  return (← index a) == (← index b)

/-- Construct a search index from the class's independent levels and inputs.
Emission and provenance retain the original inputs. -/
def Key.prepareChecked (ctx : Context Γ) (w : KeyWorld Γ) (params : List Name) (cls : Name)
    (levels : List Level) (inputs : List (Term Γ)) (fuel := 256) : Check (KeyPlan Γ) := do
  let (key, agreements) ← (makeKey ctx w (fun t slot => keyTerm params fuel w ctx t true slot) cls levels inputs).run #[]
  return ⟨key, agreements⟩

def Key.prepare (ctx : Context Γ) (w : KeyWorld Γ) (params : List Name) (cls : Name)
    (levels : List Level) (inputs : List (Term Γ)) (fuel := 256) : Read (KeyPlan Γ) :=
  (Key.prepareChecked ctx w params cls levels inputs fuel).mapError fun
    | .refused why | .noVerdict why => why

def Key.forClass (ctx : Context Γ) (w : KeyWorld Γ) (params : List Name) (type : Term Γ) :
    Read (KeyPlan Γ) := do
  let (cls, levels, inputs, _) ← classInputs ctx w type
  Key.prepare ctx w params cls levels inputs

end ArtaReader.Canonical
