module
public import ArtaEngine.Rules.Frames
public import ArtaEngine.Closer.Call

/-!
# Closer Call Preparation and Verification

Bridges `jCloser` (`Derivation.lean`) with `CloserFrame` (`Signature.lean`). `prepareCall` checks
the bracket premises and builds the `(Γ″, Σ″)` bounds; `checkReturned` validates the closer's leaf
against that frame; `usesFacts` and `usesResults` verify that every cited fact and result is
credited. -/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core
variable {I : Frozen} {u : Nat} {s : Scope} {p : Profile I u} {ctx : Ctx I u s}

/-- Closers introduced automatically by elaboration rather than named directly by the user. -/
inductive DerivedCloser where | trans | absurd

/-- Input to a closer call: a user-named closer with raw bracket trees, an elaboration-derived
closer (`trans` or `absurd`), or the `evident` contradiction fallback over supplied facts. -/
inductive CallInput (p : Profile I u) (ctx : Ctx I u s) where
  | written (name : Lean.Name) (brackets : Array (p.reader.Tree s .raw))
  | derived (tag : DerivedCloser) (brackets : Array (p.reader.Tree s .raw))
  | evident (latest : Supplied ctx) (catalog : Array (Supplied ctx)) (selected : Closer.Choices catalog)

/-- Sealed reading of one bracket premise attached to a `CallFrame`. -/
inductive BracketReading (p : Profile I u) (ctx : Ctx I u s) where
  | written (bracket : Closer.Bracket p ctx)
  | supplied (fact : Supplied ctx)
      (read : Sealed (ReadOperands.suppliedInfer (reader := p.reader) (m := .raw) fact))

/-- A prepared call: the readings of its brackets and the one frame that bounds its answer. -/
structure CallFrame (p : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s) (site : BinderId) where
  private mk ::
  brackets : Array (BracketReading p ctx)
  bounds : CloserFrame I u ctx goal site

/-- Elaborates the brackets in `input`, collects their `Citations`, and resolves the closer's
theory name and (for `.evident`) the mandatory latest fact. -/
private def readBrackets (p : Profile I u) (ctx : Ctx I u s) (input : CallInput p ctx) :
    Work (Lean.Name × Array (BracketReading p ctx) × Citations p.language ctx × Option (LocalRef s)) := do
  let written (name : Lean.Name) (trees : Array (p.reader.Tree s .raw)) := do
    let mut reads := #[]
    let mut cited : Citations p.language ctx := .empty
    for tree in trees do
      let bracket ← Closer.Bracket.written (p := p) (← readWritten p.reader ctx tree none)
      cited ← cited.union bracket.citations
      reads := reads.push (.written bracket)
    return (name, reads, cited, none)
  match input with
  | .written name trees =>
    -- Prevent users from invoking elaboration-internal closers directly by name.
    if [`evident, `absurd, `trans].contains name then refuse "this closer is reserved for elaboration"
    written name trees
  | .derived tag trees =>
    written (match tag with | .trans => `trans | .absurd => `absurd) trees
  | .evident latest catalog selected =>
    let reads ← readEvident p.reader latest (catalog := catalog) selected
    let mut brackets := #[]
    let mut cited : Citations p.language ctx := .empty
    for ⟨fact, read⟩ in reads do
      let .var pos ← read.term.view | refuse "expected a supplied fact"
      cited ← cited.addFact pos
      brackets := brackets.push (.supplied fact read)
    let .var (b := id) pos ← latest.term.view | refuse "expected the latest fact"
    return (`evident, brackets, cited, some ⟨id, pos⟩)

/-- The brackets are read, and K, R, Γ″ and Σ″ fixed, before any proof is requested. The frame
belongs to this goal and source position. -/
def prepareCall (p : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s) (site : BinderId)
    (input : CallInput p ctx) : Work (CallFrame p ctx goal site) := do
  let (name, brackets, cited, latest) ← readBrackets p ctx input
  return ⟨brackets, ← CloserFrame.build p ctx goal site name cited (latest.map (·.id))⟩

/-- A `CallFrame` paired with the closer's accepted proof term (`value`) in the ambient scope and
its credited `uses`. -/
structure CheckedCall (p : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s) (site : BinderId)
    extends CallFrame p ctx goal site where
  value : Tm I u s
  uses : Occurrences I s

/-- The leaf is requested for this frame and checked against the same frame. -/
def CallFrame.checkReturned {goal : Tm I u s} {site : BinderId} (frame : CallFrame p ctx goal site) :
    Work (CheckedCall p ctx goal site) := do
  let (value, uses) ← frame.bounds.accept p (← p.data.returned frame.bounds)
  return ⟨frame, value, uses⟩

/-- Verifies that every local fact cited in the brackets occurs in `call.uses`. -/
def CheckedCall.usesFacts {goal : Tm I u s} {site : BinderId} (call : CheckedCall p ctx goal site) :
    Work Unit := call.bounds.usesFacts call.uses

/-- Verifies that every non-base global result cited in the brackets occurs in `call.uses`. -/
def CheckedCall.usesResults {goal : Tm I u s} {site : BinderId} (call : CheckedCall p ctx goal site) :
    Work Unit := call.bounds.usesResults call.uses

end ArtaEngine.Rules
