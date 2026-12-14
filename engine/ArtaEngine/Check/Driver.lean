module
public import ArtaEngine.Check.Arguments
public import ArtaEngine.Check.Kernel
public import ArtaEngine.Check.FinalRecord

public section
/-! The public check of one statement. Each stage yields its value or ends the check with the
record of the evidence gathered so far. The driver names the stages; each producer decides the
class of its own failures. -/
namespace ArtaEngine.Check
open System Lean Modules StatementPage
open ArtaEngine.Core (Result)

/-- The statement owner's half of a check. The designated interface is owned by the source
shaper: the command cannot construct `frozen` or fill a missing record from a proposed proof. -/
structure Backend (frozen : Type) where
  shape : Snapshot → IO (Except AdmissionError ChapterShape)
  select : (shape : ChapterShape) → Option Name → Result (DeclarationRecord shape.scopes.size)
  designate : (shape : ChapterShape) → DeclarationRecord shape.scopes.size → IO (Result frozen)
  exports : frozen → IO (Result ExportFiles)
  display : frozen → Result (List Block)
  readback : frozen → (bytes : Editions) → Result (CheckedEditions bytes)
  /-- A written proof's export for the kernel to replay, and the Arta rules' audit of its text. -/
  proofText : frozen → Snapshot → IO (Result (ByteArray × Audit))
  /-- These reporting fields come from M-1's finalized link result. -/
  assumptions : frozen → Assumptions
  /-- The inputs the statement owner read besides the statement, each with what it read. -/
  supportingInputs : frozen → Array Observed

/-- The shaper's two classes as a stage's result: the only place the two types meet. A reading
the shaper cannot finish is a limit of reading the statement's source. -/
def admission {α : Type} : Except AdmissionError α → Result α
  | .ok value => .ok value
  | .error (.refused why) => .refused ⟨why⟩
  | .error (.unavailable why) => .unavailable (.source why)

private def ProofInput.describe : ProofInput → FilePath × FileKind
  | .exported path => (path, .exported)
  | .written path => (path, .written)

def Evidence.fromRequest (request : Request) (installation : Option Installation := none) : Evidence :=
  let (path, kind) := request.proofInput.describe
  { statement := some ⟨request.statement, .statement, none⟩, proofInput := some ⟨path, kind, none⟩, installation }

/-- Run one stage. Its failure ends the check with the evidence gathered so far, and an `IO`
error raised in it is no verdict in that stage: this is the driver's one handler. No stage here
observes where in an input its failure is, so none reports an occurrence. -/
private def during {α : Type} (data : IO.Ref Evidence) (stage : Stage) (op : IO (Result α)) :
    ExceptT FinalRecord IO α := ExceptT.mk do
  let result ← try op catch e => pure (.unavailable (.source (toString e)))
  return FinalRecord.stopped stage (← data.get) none result

/-- The Arta rules' verdict on a written proof's text. A failure refuses the text at "proof text",
where the rules said it is. -/
private def audited (data : IO.Ref Evidence) (audit : Audit) (digest : Digest) :
    ExceptT FinalRecord IO (Passed digest) := ExceptT.mk do
  return FinalRecord.stopped .proofText (← data.get) audit.occurrence (audit.toResult digest)

/-- Freeze the designated challenge before reading the proof. On an early exit
retain exactly the evidence obtained at that point. -/
def check {frozen : Type} (backend : Backend frozen) (kernelBin : FilePath)
    (request : Request) (installation : Installation) : IO FinalRecord := do
  let data ← IO.mkRef (Evidence.fromRequest request (some installation))
  let work : ExceptT FinalRecord IO FinalRecord := do
    let statement ← during data .statementInput (snapshotStatement request.statement)
    data.modify fun r => { r with statement := some ⟨statement.path, .statement, some statement.hash⟩ }
    let shape ← during data .shape (admission <$> backend.shape statement)
    let target ← during data .target (pure (backend.select shape request.theoremName))
    let selected : Selection := ⟨target.name, shape.bookKind⟩
    data.modify fun r => { r with selection := some selected }
    let fixed ← during data .challenge (backend.designate shape target)
    let linked := backend.assumptions fixed
    data.modify fun r => { r with assumptions := some linked, supportingInputs := backend.supportingInputs fixed }
    let files ← during data .installation (backend.exports fixed)
    let challenge := Digest.ofBytes files.challenge
    data.modify fun r => { r with challenge := some challenge }
    let blocks ← during data .display (pure (backend.display fixed))
    let (proofPath, kind) := request.proofInput.describe
    let proof ← during data .proofInput (.ok <$> snapshotFile proofPath)
    data.modify fun r => { r with proofInput := some ⟨proof.path, kind, some proof.hash⟩ }
    -- Keep the replayed bytes and the kernel's answer even when a later audit refuses the text.
    let replay (solution : ByteArray) : ExceptT FinalRecord IO SolutionExport := do
      let (run, retained) ← during data .kernel do
        let run ← IO.currentDir
        return .ok (run, ← retain run solution)
      data.modify fun r => { r with solutionExport := some retained }
      during data .kernel do
        let answer ← checkExport kernelBin files run retained
        data.modify fun r => { r with kernel := some (Result.verdict answer) }
        return answer
      data.modify fun r => { r with achievedTier := some .replay }
      return retained
    let (retained, proofRead) : SolutionExport × ProofRead ← match request.proofInput with
      | .exported _ => do
        let retained ← replay proof.bytes
        pure (retained, ProofRead.exported proof.path proof.hash)
      | .written _ => do
        let (assembled, audit) ← during data .proofText (backend.proofText fixed proof)
        data.modify fun r => { r with audit := some audit }
        let retained ← replay assembled
        let passed ← audited data audit proof.hash
        pure (retained, .written proof.path proof.hash passed)
    let pages ← during data .page do
      publish (← IO.currentDir) (render blocks) (backend.readback fixed)
    -- The record reports the kernel's answer as the kernel stage recorded it.
    let observed ← data.get
    return FinalRecord.completed {
        statement := ⟨statement.path, .statement, statement.hash⟩, proof := proofRead,
        supportingInputs := observed.supportingInputs, challenge, solutionExport := retained,
        kernel := observed.kernel.getD .noVerdict, requested := observed.requestedTier,
        selected, linked, pages, installation }
      .replay request.requireUnconditional
  match ← work.run with
  | .ok record => return record
  | .error record => return record

end ArtaEngine.Check
