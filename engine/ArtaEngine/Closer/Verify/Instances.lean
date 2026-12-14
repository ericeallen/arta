module
public import ArtaEngine.Closer.Wire.Rows
public import ArtaEngine.Core.Credit

public section
/-! # Specializing and let-binding reached auxiliary instances

Instantiate each reached `(ordinal, suffix)` auxiliary call at its concrete universe levels
(`instances`) and wrap the distinct specializations in nested dependent `letE` bindings
(`letBindings`, `LetBindings.close`). Let-binding instead of inlining avoids exponential blowup
when auxiliaries call earlier auxiliaries repeatedly, while yielding a pure `Tm V u []` free of
`.auxiliary` globals for worker-view checking and credit evaluation. -/
namespace ArtaEngine.Closer.Verify
open Core
open Lean (Name)

/-- One reached auxiliary call paired with its universe-instantiated `type` and `value` terms. -/
structure Instance (I : Frozen) (u : Nat) extends AuxiliaryCall u where
  type : Tm I u []
  value : Tm I u []

/-- Linear search in `keys` for an already-bound `Instance` matching `call`. -/
private def findCall {I : Frozen} {u : Nat} (keys : Array (Instance I u)) (call : AuxiliaryCall u) :
    Work (Option Nat) := do
  for h : i in [:keys.size] do
    Work.spend
    if ← keys[i].toAuxiliaryCall.same call then return some i
  return none

/-- Materialize the checked call order at the interface where the proof is read. -/
def instances {I : Frozen} {u : Nat} {ps : Array Name} (owner : Vector (Level u) ps.size)
    (aux : Array (Wire.DecodedAux I ps)) (calls : Array (AuxiliaryCall u)) : Work (Array (Instance I u)) :=
  calls.mapM fun call => do
    let some a := aux[call.ordinal]? | Work.engineFault "missing reached auxiliary"
    let levels ← a.levelsAt owner call.suffix
    return ⟨call, ← a.type.instantiateLevels levels, ← a.value.instantiateLevels levels⟩

/-- Telescopic accumulator of `letE` bindings (with `nondep := false`) for `LetBindings`. -/
private inductive LetScope (V : Frozen) (u : Nat) : Scope → Type where
  | empty : LetScope V u []
  | push {s : Scope} (prior : LetScope V u s) (id : BinderId) (hint : Name)
      (type value : Tm V u s) : LetScope V u (id :: s)

private def LetScope.close {V : Frozen} {u : Nat} : {s : Scope} → LetScope V u s → Tm V u s → Work (Tm V u [])
  | _, .empty, e => pure e
  | _, .push prior id name t v, e => do
    prior.close (← Tm.build (.letE id {name} false t v e))

/-- A typed prefix of lets over which the leaf or a later auxiliary can be read. -/
structure LetBindings (J V : Frozen) (u : Nat) where
  private mk ::
  private scope : Scope
  private spine : LetScope V u scope
  private keys : Array (Instance J u)

private def LetBindings.rebase {J V : Frozen} {u : Nat} (b : LetBindings J V u) : Rebase J V u b.scope :=
  let native := Rebase.inclusion J V
  { native with const := fun g levels => do
      let .auxiliary j := g.header.kind | return ← native.const g levels
      let some i ← findCall b.keys ⟨j,levels.toArray⟩ | Work.engineFault "missing earlier auxiliary binding"
      let ⟨_, pos⟩ ← At.lookup b.scope (b.keys.size - 1 - i)
      Tm.build (.var pos) }

/-- Build a `LetBindings` prefix in `V` from the postorder array `keys`, giving each specialization
a deterministic `BinderId` derived from `slot` and its position `i`. -/
def letBindings {J : Frozen} (V : Frozen) {u : Nat} (slot : BinderId) (keys : Array (Instance J u)) :
    Work (LetBindings J V u) :=
  Work.forArray keys (⟨[],.empty,#[]⟩ : LetBindings J V u) fun key b => do
    let t ← key.type.rebase b.rebase (fun {_} (pos : At _ []) => nomatch pos)
    let v ← key.value.rebase b.rebase (fun {_} (pos : At _ []) => nomatch pos)
    let i := b.keys.size
    let id := BinderId.made slot.owner `closerAuxiliaryLet [slot.ordinal, i]
    let hint := ((GeneratedName.auxiliary .standalone key.ordinal).spelling).num i
    return .yield ⟨id :: b.scope, .push b.spine id hint t v, b.keys.push key⟩

/-- Both terms of a checked auxiliary, or a closed slot term, under exactly the reached instances. -/
def LetBindings.close {J V : Frozen} {u : Nat} (b : LetBindings J V u) (e : Tm J u []) : Work (Tm V u []) := do
  b.spine.close (← e.rebase b.rebase (fun {_} (pos : At _ []) => nomatch pos))

end ArtaEngine.Closer.Verify
