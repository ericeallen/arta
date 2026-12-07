module
public import ArtaReader.Input

public section
namespace ArtaReader
open Lean System

/-- Only a successful external replay creates a prefix with definition targets.
An observational read of an oracle export cannot introduce a private template. -/
structure ReaderInput where
  private mk ::
  sigs : Signatures
  private definitions : Std.HashSet Name

def ReaderInput.definition (i : ReaderInput) (name : Name) : Read Signature := do
  unless i.definitions.contains name do throw s!"missing required kernel definition target {name}"
  let some sig := i.sigs[name]? | throw s!"missing checked definition {name}"
  return sig

inductive KernelReply where
  | checked (input : ReaderInput) | refused (reason : String) | noVerdict (reason : String)

/-- The headings and reference export are supplied by the shaper. Freeze each
once. The term decoder and the external kernel then see the same reference.
Only the kernel consumes the supplied solution and optional proof inventory. -/
def ReaderInput.check (headings challenge solution : FilePath) (inventory host : Option FilePath) : IO KernelReply := do
  IO.FS.withTempDir fun dir => do
    let copy := fun (file : FilePath) name => do
      unless (← file.metadata).type == .file do throw (IO.userError s!"expected regular file: {file}")
      let frozen := dir / name
      let bytes ← IO.FS.readBinFile file
      IO.FS.writeBinFile frozen bytes
      return (frozen, bytes)
    let (targets, headingsBytes) ← copy headings "headings.json"
    let (reference, referenceBytes) ← copy challenge "challenge.ndjson"
    let some text := String.fromUTF8? headingsBytes | throw (IO.userError "headings are not valid UTF-8")
    let rows ← IO.ofExcept <| Json.parse text >>= Json.getArr?
    let mut names := {}
    for row in rows do
      if let .ok j := field row "definition" then
        let name ← IO.ofExcept (nameFrom j)
        names := names.insert name
    let kernel ← IO.FS.realPath ((← IO.appDir) / "arta-kernel")
    let hostArgs := host.toList.flatMap fun h => ["--host", h.toString]
    let args := ["--export"] ++ hostArgs ++ [targets.toString, reference.toString, solution.toString] ++ inventory.toList.map FilePath.toString
    let reply ← IO.Process.output {cmd := kernel.toString, args := args.toArray}
    match reply.exitCode, reply.stdout with
    | 0, "accepted\n" => return .checked ⟨← IO.ofExcept (readSignatures referenceBytes), names⟩
    | 1, "refused\n" => return .refused reply.stderr
    | _, _ => return .noVerdict reply.stderr

end ArtaReader
