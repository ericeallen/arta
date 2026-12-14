module
public import ArtaEngine.Closer.Prepare
public import ArtaEngine.Closer.Verify.Instances

public section
/-! # Witness assembly, auxiliary checking, and credit bounds

Verify auxiliary theorems polymorphically (`checkPolymorphic`), check both credit bounds
(`creditBounds`), and package `CandidateBody` plus `Evidence` for `Dispatch.Slot.check` via
`directCredit` (zero-auxiliary bracket replies) and `assemble` (`evident` calls and replies with
auxiliaries). For bracket calls, `creditBounds` queries `Core.Credit.missingCredit` once for
`facts ++ uncited` so `missing` and `outside` share one reduction pass and β/ζ-erased or type-only
occurrences count for neither bound. -/
namespace ArtaEngine.Closer.Verify
open Core
open Lean (Name)

/-- What the Arta rules read on a kernel-checked leaf. `missing` holds the required occurrences
that are absent. `outside` holds the facts a bracket call's leaf uses though its brackets leave
them out of Γ″, by position. The rules hold of the leaf when both are empty. -/
structure Evidence (u : Nat) where
  missing : Array (Nat ⊕ Name)
  outside : Array Nat
  bindings : Array (AuxiliaryCall u)

/-- Read the leaf's uses once, for both bounds of a call. Below, every required fact and result
must be used. Above, a bracket call may use no fact that its brackets leave out of Γ″. This is the
printed closer rule's Γ″ on the production path, where the closer is sent the whole context: its
first home is the rule checker's frame, and this one goes when production moves onto it. One use
function answers both, so a reference that β or ζ removes, or that stands only in a type, is a use
for neither bound. -/
private def creditBounds {V : Frozen} {u : Nat} {s : Scope} (uncited : Array Nat)
    (claim : Tm V u []) (leaf : Tm V u s) (mode : CreditMode) (results : Array (Global V))
    (aux : Array (CreditAux V u)) (reduction : Reduction V u []) :
    Work (Array (Nat ⊕ Name) × Array Nat) := do
  let .brackets facts := mode | return (← claim.missingCredit leaf mode results aux reduction, #[])
  if uncited.isEmpty then return (← claim.missingCredit leaf mode results aux reduction, #[])
  -- The uncited facts are asked for beside the required ones. Those reported absent are unused.
  let absent ← claim.missingCredit leaf (.brackets (facts ++ uncited)) results aux reduction
  Work.spend ((absent.size + 1) * (uncited.size + 1))
  let unused := absent.filterMap fun
    | .inl i => if uncited.contains i then some i else none
    | .inr _ => none
  let missing := absent.filter fun
    | .inl i => !uncited.contains i
    | .inr _ => true
  return (missing, uncited.filter (!unused.contains ·))

/-- Check each auxiliary theorem polymorphically in `v.checkAuxiliary`, let-binding its reached
earlier auxiliary calls in `v.V` when `a.calls` is non-empty. -/
private def checkPolymorphic {I : Frozen} (v : View I) (site : RecordSite) {slot : BinderId} {ps : Array Name} {s : Scope}
    (w : Wire.DecodedWitness slot ps s) (aux : Array (Wire.DecodedAux w.presented ps)) : Work Unit := do
  for h : i in [:aux.size] do
    Work.spend
    let a := aux[i]
    if a.calls.isEmpty then
      let (type, value) ← a.block.compile ps i (Rebase.inclusion w.interface v.V)
      v.checkAuxiliary (site.auxiliary i) type.term value
    else
      Work.spend ps.size
      let owner : Vector (Level (ps ++ a.block.levels).size) ps.size := .ofFn fun j => .param (j.castLE (by simp))
      let keys ← instances owner aux (← Wire.reachedCalls owner aux a.calls)
      let lets ← letBindings v.V slot keys
      v.checkAuxiliary (site.auxiliary i) (← lets.close a.type) (← WitnessTerm.ofTerm (← lets.close a.value))

/-- Run `creditBounds` on `leaf`, then close `leaf` under `claim`'s telescope (wrapping `.evident`
refutations in `False.elim goal leaf`). -/
private def closeCredited {I V : Frozen} {u : Nat} {s : Scope} (ctx : Ctx I u s) (uncited : Array Nat)
    (claim : Tm V u []) (leaf : Tm V u s) (mode : CreditMode) (results : Array (Global V))
    (aux : Array (CreditAux V u)) (reduction : Reduction V u []) :
    Work (Tm V u [] × Array (Nat ⊕ Name) × Array Nat) := do
  let bounds ← creditBounds uncited claim leaf mode results aux reduction
  let closed ← ctx.abstractClaim claim fun goal => do
    match mode with
    | .brackets _ => return leaf
    | .evident .. =>
      let elim ← Tm.global ``False.elim #[.zero]
      Tm.build (.app (← Tm.build (.app elim goal)) leaf)
  return (closed, bounds)

/-- Credit is read from the very leaf the worker kernel checked. Its telescope
contains the presented binder identities and lets. -/
def directCredit {I : Frozen} {v : View I} {ps : Array Name} {s : Scope} (p : PreparedRows I ps s v)
    (mode : CreditMode) (results : Array (Global I)) (proof : Tm v.V ps.size []) : Work (Evidence ps.size) := do
  let required ← results.foldlM (init := #[]) fun names g => do return names ++ (← v.credit g p.mentioned)
  let (missing, outside) ← visit (← p.uncited) required s.length proof
  return ⟨missing, outside, #[]⟩
where
  visit (uncited : Array Nat) (required : Array (Global v.V)) {w : Scope} (remaining : Nat)
      (part : Tm v.V ps.size w) : Work (Array (Nat ⊕ Name) × Array Nat) := do
    match remaining with
    | 0 => creditBounds uncited p.projected part mode required #[] (v.reduction v.V)
    | n+1 =>
      match ← part.view with
      | .bind .lam _ _ _ b | .letE _ _ _ _ _ b => visit uncited required n b
      | _ => Work.engineFault "the checked witness lost its context"

/-- Rebase a restricted leaf into the full view before credit evaluation. Its admissible
syntax was fixed by decoding. The kernel receives the reader's complete telescope. -/
def assemble {I : Frozen} {v : View I} {ps : Array Name} {slot : BinderId} {s small : Scope}
    (p : PreparedRows I ps s v) (site : RecordSite) (ctx : Ctx I ps.size s) (embed : Renaming small s) (mode : CreditMode)
    (results : Array (Global I)) (w : Wire.DecodedWitness slot ps small) :
    Work (CandidateBody v.V ps.size × Evidence ps.size) := do
  Work.spend w.auxiliaries.size
  let required ← results.foldlM (init := #[]) fun names g => do return names ++ (← v.credit g p.mentioned)
  let uncited ← p.uncited
  -- With no auxiliary calls, both the checking and credit signatures are the view itself.
  if w.auxiliaries.isEmpty then
    let leaf ← (← w.leaf).rebase (Rebase.inclusion w.interface v.V) embed
    let (closed, missing, outside) ← closeCredited ctx uncited p.projected leaf mode required #[] (v.reduction v.V)
    return (.assembled closed, ⟨missing, outside, #[]⟩)
  let J := w.presented
  let leaf ← (← w.leaf).rebase (Rebase.inclusion w.interface J) embed
  let aux ← Work.forRange w.auxiliaries.size #[] fun i out => do
    let a := w.auxiliaries[i]
    let (t,v) ← a.block.compile ps i (Rebase.inclusion w.interface J)
    return .yield (out.push (⟨a.block, t.term, v.term, a.calls⟩ : Wire.DecodedAux J ps))
  checkPolymorphic v site w aux
  let owner : Vector (Level ps.size) ps.size := .ofFn .param
  let keys ← instances owner aux w.instances
  let claim ← p.projected.rebase (.inclusion v.V J) (fun i => pure i)
  let required ← required.mapM fun g => J.resolve g.header.name
  Work.spend keys.size
  let credit := keys.map fun k => (⟨k.ordinal,k.suffix,k.value⟩ : CreditAux J ps.size)
  let (closed, missing, outside) ← closeCredited ctx uncited claim leaf mode required credit (v.reduction J)
  let bindings ← Work.forRange keys.size #[] fun i out => do
    let key := keys[i]
    let some a := w.auxiliaries[key.ordinal]? | Work.engineFault "missing reached auxiliary"
    let levels ← a.levelsAt owner key.suffix
    let id := BinderId.made slot.owner `closerAuxiliaryLet [slot.ordinal, i]
    let hint := ((GeneratedName.auxiliary .standalone key.ordinal).spelling).num i
    return .yield (out.push ⟨key.toAuxiliaryCall, ps ++ a.block.levels, levels, id, hint, a.block.type, a.block.value⟩)
  return (.lets w.interface bindings closed, ⟨missing, outside, keys.map (·.toAuxiliaryCall)⟩)

end ArtaEngine.Closer.Verify
