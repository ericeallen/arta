module
public import ArtaReader.Resolve
public import ArtaEngine.Closer.Dispatch
import all ArtaEngine.Core.Adapter

/-! # Bridging frozen row lookup to closer slot preparation

Resolve the carrier dictionaries required by a closer slot through `ArtaReader.Resolve`, check that
the reader's `Context Γ` agrees structurally with the closer's frozen telescope (by closing `Sort 0`
in both and comparing them with `sameInterface` after charging `Adapter.exprWeight`), and pass
the elected dictionaries into `ArtaEngine.Closer.Dispatch.prepare`. -/
public section
namespace ArtaKeys
open ArtaReader ArtaReader.Canonical ArtaEngine.Closer ArtaEngine.Core ArtaEngine.HelperProjection
open Lean (Name)

/-- Whether two kernel expressions present one interface: binder information and a let's
nondependence count, binder names do not, since the exporter may share alpha-equivalent subterms under
different dummy names. The closer's frozen telescope is an `Expr`, so Slot compares it with the reader's
erasure here, on `Expr`s, after `Adapter.exprWeight` has charged the telescope's size. -/
private def sameInterface : Lean.Expr → Lean.Expr → Bool
  | .forallE _ a b i, .forallE _ c d j | .lam _ a b i, .lam _ c d j =>
    i == j && sameInterface a c && sameInterface b d
  | .letE _ t v b n, .letE _ u w c m =>
    n == m && sameInterface t u && sameInterface v w && sameInterface b c
  | .app f a, .app g b => sameInterface f g && sameInterface a b
  | .proj n i a, .proj m j b => n == m && i == j && sameInterface a b
  | a, b => a.equal b

/-- Resolve every required head in `uses` via `world.lookup` and deduplicate the resulting book
carrier dictionaries in election order. -/
private def electedDictionaries (world : Resolution) (fuel : Nat) (ctx : Context Γ)
    (uses : List (Head Γ)) : Check (Array (Term Γ)) := do
  let mut dictionaries := #[]
  for h in uses do
    let k ← world.key ctx h.head h.independent h.inputs fuel
    let some answer ← world.lookup fuel ctx k (h.outputs.map .check)
      | throw (.refused s!"frozen closer instance {k.className} on {k.inputLocations} is unavailable")
    let elected := answer.result.representative.derivation
    for d in ← (elected.bookDictionaries ctx).mapError Error.refused do
      unless dictionaries.contains d do dictionaries := dictionaries.push d
  return dictionaries

/-- `e.erase 0` on the slot's allowance; running out of it is exhaustion. -/
private def erasedOn (fuel : Nat) (e : Term Γ) : Work Lean.Expr :=
  match (e.erase 0).evaluate fuel with
  | .ok x => pure x
  | .error _ => Work.exhausted

/-- Verify that `ctx` agrees with `call.ctx`, resolve the slot's elected carrier dictionaries, read
them into `chapter.real.interface`, and prepare the `Dispatch.Slot`. -/
def prepareSlot {I : Frozen} (chapter : Projection I) (ps : Array Name) {s : ArtaEngine.Core.Scope}
    (call : ScopedRequest chapter.real.interface ps.size s) (world : Resolution)
    (fuel : Nat) (ctx : Context Γ) (uses : List (Head Γ)) : Work (Dispatch.Slot chapter ps s) := do
  Work.spend (s.length + Γ.length)
  unless s.length == Γ.length do refuse "closer and row lookup have different telescopes"
  let read := Adapter.scopedTermIn chapter.real.interface ps.toVector
  let closed ← call.ctx.close .value (← Tm.build (.sort .zero))
  let telescope ← Adapter.nativeTerm ps.toVector closed
  -- The checked telescope bounds the structural comparison, including universe levels.
  discard <| Adapter.exprWeight telescope
  let rowContext ← erasedOn fuel (ctx.close (.sort .zero))
  unless sameInterface telescope rowContext do
    refuse "the row context differs from the closer's frozen telescope"
  match electedDictionaries world fuel ctx uses with
  | .error (.refused why) => refuse why
  | .error (.noVerdict why) => Work.engineFault why
  | .ok elected =>
    let dictionaries ← elected.mapIdxM fun i d => do read (.num `dictionary i) s (← erasedOn fuel d)
    Dispatch.prepare chapter ps {call with dictionaries}

end ArtaKeys
