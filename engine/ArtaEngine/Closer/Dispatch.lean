module
public import ArtaEngine.HelperProjection
public import ArtaEngine.Closer.Verify.Assembly
public import ArtaEngine.Closer.Verify.Records
public import ArtaEngine.Closer.RequestPipe

public section
/-! # End-to-end closer slot dispatch and readback

Orchestrate one closer slot from `prepare` through reply verification, credit checking, and chapter
theorem installation (`Slot.check`, `Slot.judge`, `Slot.readback`). Zero-auxiliary bracket replies
take a direct path (`Verify.installResult` + `Verify.directCredit`), whereas `evident` calls and
replies with auxiliaries run `Verify.assemble`, install checked auxiliaries via `p.withRecords`,
and install a `.contradiction` or `.direct` theorem; `Slot.readback` maps `Transport.noVerdict` to
`Work.unavailable (.process ...)` so launcher failures never look like mathematical refusals. -/
namespace ArtaEngine.Closer.Dispatch
open Core
open HelperProjection (Projection)
open Lean (Name)

/-- One selected view owns both the payload and the check of its reply. -/
structure Slot {I : Frozen} (p : Projection I) (ps : Array Name) (s : Scope) where
  private mk ::
  private ctx : Ctx p.real.interface ps.size s
  private goal : Tm p.real.interface ps.size s
  private view : View p.real.interface
  private prepared : PreparedRows p.real.interface ps s view

private def prepareView {I : Frozen} (p : Projection I) (ps : Array Name) {s : Scope}
    (q : ScopedRequest p.real.interface ps.size s) (v : View p.real.interface) : Work (Slot p ps s) := do
  return ⟨q.ctx, q.goal, v, ← v.prepareRows ps q⟩

/-- Slice `p` for `q` via `p.viewFor` and seal the wire request into a `Slot`. -/
def prepare {I : Frozen} (p : Projection I) (ps : Array Name) {s : Scope}
    (q : ScopedRequest p.real.interface ps.size s) : Work (Slot p ps s) := do
  prepareView p ps q (← p.viewFor q)

/-- Sealed `ARTA-Q2` wire payload ready for `launchRows`. -/
def Slot.encoded {I : Frozen} {p : Projection I} {ps : Array Name} {s : Scope}
    (q : Slot p ps s) : Codec.Encoded := q.prepared.encoded

/-- Eligible fact catalog `Φ` for `q` (empty for bracket calls). -/
def Slot.catalog {I : Frozen} {p : Projection I} {ps : Array Name} {s : Scope} (q : Slot p ps s) :=
  q.prepared.catalog

/-- True when `q` is an `evident` inspection slot. -/
def Slot.isEvident {I : Frozen} {p : Projection I} {ps : Array Name} {s : Scope} (q : Slot p ps s) :=
  q.prepared.isEvident

/-- The checked chapter now contains the named records of this slot. Their
roots belong to its reader-allocated site. -/
structure CheckedLeaf (u : Nat) where
  private mk ::
  records : Kernel
  mode : CreditMode
  evidence : Verify.Evidence u

/-- Decode, verify, credit-check, and install a closer reply (`ReplyInput`) into the chapter. -/
def Slot.check {I : Frozen} {p : Projection I} {ps : Array Name} {s : Scope}
    (q : Slot p ps s) (site : RecordSite) (slot : BinderId) (input : ReplyInput q.catalog) (treeLimit : Nat) :
    Work (Tm p.real.interface ps.size [] × CheckedLeaf ps.size) :=
  q.prepared.withReply site slot input treeLimit fun scope embed mode results w => do
    if mode matches .brackets _ then
      if w.auxiliaries.isEmpty then
        return (w.direct, fun real projected => do
          let records ← Verify.installResult p.real site ps (.direct q.prepared.claim real)
          return ⟨records.val, mode, ← Verify.directCredit q.prepared mode results projected⟩)
    let (term, evidence) ← Verify.assemble q.prepared site q.ctx embed mode results w
    return (term, fun _ _ => do
      let (ctx, goal) ← q.ctx.restrict scope q.goal
      let target ← match mode with | .evident .. => Tm.global ``False #[] | .brackets _ => pure goal
      let claim ← ctx.close .type target
      let records ← p.withRecords site input.source w claim fun kernel inc named => do
        let proof ← match mode with
          | .evident .. => pure (.contradiction (← inc.context ctx) (← inc.term goal) named)
          | .brackets _ => pure (.direct (← inc.term claim) named)
        return (← Verify.installResult kernel site ps proof).val
      return ⟨records, mode, evidence⟩)

/-- Judge one complete reply against its slot. Credit failure stays visible beside
the kernel-checked artifact. The driver classifies the public result. -/
def Slot.judge {I : Frozen} {p : Projection I} {ps : Array Name} {s : Scope}
    (q : Slot p ps s) (site : RecordSite) (id : BinderId) (source : CandidateSource)
    (reply : ByteArray) (treeLimit : Nat) :=
  q.check site id (.bytes source reply) treeLimit

/-- Judge a `Transport` result: forward `.complete` to `Slot.judge` and map `.noVerdict` to
`Work.unavailable (.process ...)`. -/
def Slot.readback {I : Frozen} {p : Projection I} {ps : Array Name} {s : Scope}
    (q : Slot p ps s) (site : RecordSite) (id : BinderId) (source : CandidateSource)
    (transport : Transport) (treeLimit : Nat) : Work (Tm p.real.interface ps.size [] × CheckedLeaf ps.size) :=
  match transport with
  | .complete bytes => q.judge site id source bytes treeLimit
  | .noVerdict causes => Work.unavailable (.process s!"transport: {", ".intercalate causes}")

end ArtaEngine.Closer.Dispatch
