module
public import ArtaEngine.Core.Adapter

/-! # Closer view abstraction and witness compilation

Define the `View I` boundary between the closer pipeline and `HelperProjection`, together with
`CandidateBody` (`.assembled`, `.lets`, or `.leaf`) and `CandidateBody.compile` for compiling
closer witnesses uniformly into either the worker view or the real chapter. `View I` exposes no raw
`V → I` translation: callers recover a real-signature term only through `checkProof`, which verifies
the witness in both `V` and `I`. -/
public section
namespace ArtaEngine.Closer
open ArtaEngine.Core

/-- A decoded wire witness arena paired with a bounds-checked root term index. -/
structure WitnessBlock where
  private mk ::
  arena : Arena .witness
  root : Fin arena.termCount

/-- Validate `index < arena.termCount` and package a `WitnessBlock`. -/
def WitnessBlock.atIndex (arena : Arena .witness) (index : Nat) : Work WitnessBlock := do
  if h : index < arena.termCount then return ⟨arena, ⟨index, h⟩⟩
  else refuse s!"root index {index} outside term block of size {arena.termCount}"

namespace Verify

/-- A wire call supplies the suffix. The source slot fixes the owner's parameters. -/
structure AuxiliaryCall (u : Nat) where
  ordinal : Nat
  suffix : Array (Level u)

/-- Check whether two auxiliary calls name the same ordinal and identical universe suffixes. -/
def AuxiliaryCall.same {u : Nat} (a b : AuxiliaryCall u) : Work Bool := do
  if a.ordinal != b.ordinal || a.suffix.size != b.suffix.size then return false
  for h : i in [:a.suffix.size] do
    let some other := b.suffix[i]? | return false
    unless ← a.suffix[i].same other do return false
  return true

end Verify

/-- A reached auxiliary at a particular universe vector. Its type and value
are the original row roots. Every signature compiles these same bindings. -/
structure WitnessBinding (u : Nat) where
  call : Verify.AuxiliaryCall u
  parameters : Array Lean.Name
  levels : Vector (Level u) parameters.size
  id : BinderId
  name : Lean.Name
  type : WitnessBlock
  value : WitnessBlock

/-- Telescopic list of compiled auxiliary `let`-bindings closed around the witness body. -/
private inductive WitnessLets (I : Frozen) (u : Nat) : Scope → Type where
  | nil : WitnessLets I u []
  | cons {s : Scope} (prior : WitnessLets I u s) (id : BinderId) (name : Lean.Name)
      (type value : WitnessTerm I u s) : WitnessLets I u (id :: s)

/-- Wrap `term` inside every pending `let`-binding in `WitnessLets`, outermost last. -/
private def WitnessLets.close {I : Frozen} {u : Nat} : {s : Scope} →
    WitnessLets I u s → WitnessTerm I u s → Work (WitnessTerm I u [])
  | _, .nil, term => pure term
  | _, .cons prior id name t v, term => do prior.close (← WitnessTerm.closeLet id name t v term)

/-- Prefix of already-compiled auxiliary specializations paired with the calls they satisfy. -/
private structure BindingPrefix (I : Frozen) (u : Nat) where
  scope : Scope
  lets : WitnessLets I u scope
  calls : Array (Verify.AuxiliaryCall u)

/-- Rebase that redirects each `.auxiliary j` constant at a matching universe suffix to the local
`let`-bound variable introduced in `p`, forwarding all other constants through `base`. -/
private def BindingPrefix.names {I J : Frozen} {u : Nat} (p : BindingPrefix J u)
    (base : Rebase I J u []) : Rebase I J u p.scope where
  owner := base.owner
  const g levels := do
    if let .auxiliary j := g.header.kind then
      for h : i in [:p.calls.size] do
        Work.spend
        if ← p.calls[i].same ⟨j, levels.toArray⟩ then
          let ⟨_, pos⟩ ← At.lookup p.scope (p.calls.size - 1 - i)
          return ← Tm.build (.var pos)
      Work.engineFault "missing earlier auxiliary binding"
    else
      let c ← base.const g levels
      c.thin (fun {_} (i : At _ []) => nomatch i)

/-- Specialize every `WitnessBinding` in order into nested `let`-bindings and rebase `body` so its
auxiliary references point to those `let` variables. -/
private def compileBindings {I J : Frozen} {u : Nat} (allowed : Frozen)
    (bindings : Array (WitnessBinding u)) (body : Tm I u [])
    (names : ∀ {W : Frozen}, Rebase W J u []) : Work (WitnessTerm J u []) := do
  let p ← Work.forArray bindings (⟨[],.nil,#[]⟩ : BindingPrefix J u) fun b p => do
    let owner := (GeneratedName.auxiliary .standalone b.call.ordinal).spelling
    let read (root : WitnessBlock) := WitnessTerm.specialize (I := allowed) root.arena b.parameters owner root.root
      p.scope b.levels (p.names names)
    let type ← read b.type
    let value ← read b.value
    return .yield ⟨b.id :: p.scope, .cons p.lets b.id b.name type value, p.calls.push b.call⟩
  let leaf ← body.rebase (p.names names) (fun {_} (i : At _ []) => nomatch i)
  p.lets.close (← WitnessTerm.ofTerm leaf)

/-- An assembled term with its auxiliary lets, or the original leaf of a fixed
bracket call. Both signatures interpret the same proof and the same wire root. -/
inductive CandidateBody (V : Frozen) (u : Nat) where
  | assembled (value : Tm V u [])
  | lets {I : Frozen} (allowed : Frozen) (bindings : Array (WitnessBinding u)) (body : Tm I u [])
  | leaf (ps : Vector Lean.Name u) (owner : Lean.Name) (locals : Nat) (allowed : Frozen)
      (arena : Arena .witness) (root : Fin arena.termCount)

/-- Compile a leaf in its actual telescope. Assembled terms already contain that telescope. -/
def CandidateBody.compile {V J : Frozen} {u : Nat} (proof : CandidateBody V u) (header : Tm J u [])
    (names : ∀ {W : Frozen}, Rebase W J u []) (assembled : Tm V u [] → Work (WitnessTerm J u [])) :
    Work (WitnessTerm J u []) := do
  match proof with
  | .assembled t => assembled t
  | .lets allowed bindings body => compileBindings allowed bindings body names
  | .leaf ps owner locals allowed a root =>
    WitnessTerm.underClaim header locals fun {scope} _ => do
      let mapping : Rebase allowed J ps.toArray.size [] := ps.size_toArray.symm ▸ names (W := allowed)
      let value ← WitnessTerm.decode a ps.toArray owner .closer scope root mapping
      return ps.size_toArray ▸ value

/-- The helper's signature for one slot, and the maps between it and the real interface `I`. -/
structure View (I : Frozen) where
  /-- The helper's signature for this slot. -/
  V : Frozen
  /-- What the worker installs, in order, with their dependencies. -/
  entries : Codec.ViewEntries V
  /-- Rename, then form. -/
  present : ∀ {u : Nat}, Tm I u [] → Work (Tm V u [])
  forwardClaim : ∀ {u : Nat}, Tm V u [] → Work (ForwardClaim V u) := fun t => pure (.unchanged t)
  forwardOperand : ∀ {u : Nat}, Nat → Tm V u [] → Tm V u [] → Work (Tm V u []) := fun _ _ value => pure value
  /-- The candidate checked at the claim in the view, then restored and checked in the real
  signature. The view offers no other way back to `I`, so no caller holds a restored candidate
  that has not been checked. -/
  checkProof : ∀ {u : Nat}, Lean.Name → Tm I u [] → ForwardClaim V u → CandidateBody V u → Work (WitnessTerm I u [] × Tm V u [])
  /-- Check the full polymorphic auxiliary before using its specializations. -/
  checkAuxiliary : ∀ {u : Nat}, Lean.Name → Tm V u [] → WitnessTerm V u [] → Work Unit
  /-- Evaluate credit over the selected view with the wire ordinal names in scope. -/
  reduction : (J : Frozen) → ∀ {u : Nat}, Reduction J u []
  multiple : Global I → Bool
  /-- Resolve a required real result at its actually mentioned worker specializations. -/
  credit : Global I → Lean.NameSet → Work (Array (Global V))

/-- Check the reply against the claim and return the candidate as a term of the real interface.
This definition also gives the module the compiled IR the traversal audit requires. -/
def View.candidate {I : Frozen} {u : Nat} (v : View I) (claim : Tm I u []) (reply : Tm v.V u []) :
    Work (Tm I u []) :=
  do return (← v.checkProof RecordSite.standalone.root claim (← v.forwardClaim (← v.present claim)) (.assembled reply)).1.term

end ArtaEngine.Closer
