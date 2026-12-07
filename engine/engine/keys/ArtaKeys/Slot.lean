module
public import ArtaReader.Resolve
public import ArtaEngine.Closer.Dispatch
import all ArtaEngine.Core.Adapter

/-! Present exactly the dictionaries elected by the frozen row lookup in the written slot. -/
public section
namespace ArtaKeys
open ArtaReader ArtaReader.Canonical ArtaEngine.Closer ArtaEngine.Core ArtaEngine.HelperProjection
open Lean (Name)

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
  unless ArtaReader.sameInterface telescope ((ctx.close (.sort .zero)).erase 0) do
    refuse "the row context differs from the closer's frozen telescope"
  match electedDictionaries world fuel ctx uses with
  | .error (.refused why) => refuse why
  | .error (.noVerdict why) => Work.engineFault why
  | .ok elected =>
    let dictionaries ← elected.mapIdxM fun i d => read (.num `dictionary i) s (d.erase 0)
    Dispatch.prepare chapter ps {call with dictionaries}

end ArtaKeys
