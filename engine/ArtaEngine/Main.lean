module
public import ArtaEngine.Check.Book
public import Lean.Data.Json.Parser

public section
/-! The public `arta` executable: one check, one record on standard output, and the record's
verdict as the process status. -/
namespace ArtaEngine
open Lean System Modules Check StatementPage
open ArtaEngine.Core (Result)

/-- The installed tools, each against the digest its installer recorded, and the reader against
its own build stamp. Any difference is the installation's fault: no verdict. -/
private def profile (bin : FilePath) : IO Installation := do
  let stamp ← IO.ofExcept <| Json.parse (← IO.FS.readFile (bin / "reader-build.json"))
  let reader ← snapshotFile (← IO.appPath)
  unless reader.hash.hex == (← IO.ofExcept (stamp.getObjValAs? String "sha256")) do
    throw (IO.userError "installed reader SHA-256 differs")
  let kernel := bin / ".." / "arta-kernel"
  let installed ← IO.ofExcept <| Json.parse (← IO.FS.readFile (kernel / "installed.json"))
  let cross := (← IO.FS.readFile (kernel / "cross-check")).trimAscii.toString
  unless cross == "con-ron" || cross == "con-leche" do throw (IO.userError s!"unknown cross-check {cross.quote}")
  let checkers ← IO.ofExcept <| Json.parse (← IO.FS.readFile (kernel / "verified" / "checkers.json"))
  let verified ← IO.ofExcept <| checkers.getObjVal? "checkers" >>= (·.getObjVal? cross)
  let mut tools : Array Json := #[]
  for name in ["arta-kernel", "con-agua", cross, "foundation.ndjson", "arta-exec"] do
    let pinned ← IO.ofExcept (installed.getObjValAs? String name)
    let observed ← snapshotFile (kernel / "bin" / name)
    unless pinned == observed.hash.hex do throw (IO.userError s!"installed {name} SHA-256 differs")
    tools := tools.push (Json.mkObj [("name", .str name), ("pinnedSha256", .str pinned),
      ("observedSha256", .str observed.hash.hex)])
  unless (← IO.ofExcept (verified.getObjValAs? String "sha256")) == (← IO.ofExcept (installed.getObjValAs? String cross)) do
    throw (IO.userError "installed and verified cross-check pins differ")
  return [("name", "registered Axler standalone pages"), ("reader", stamp),
    ("readerObservedSha256", .str reader.hash.hex), ("tools", .arr tools), ("crossCheck", .str cross),
    ("crossCheckRevision", ← IO.ofExcept (verified.getObjVal? "revision")), ("lean", .str Lean.githash),
    ("bookManifestSha256", .str Book.manifestPin),
    ("emulation", toJson (System.Platform.isLinux && System.Platform.target.startsWith "aarch64"))]

/-- The one failure that has no stage of its own: the driver itself stopped. -/
private def driverFailure (why : String) : FinalRecord :=
  match FinalRecord.stopped (α := Empty) .driver {} none (.unavailable (.process why)) with
  | .error record => record
  | .ok impossible => nomatch impossible

def run (args : List String) : IO FinalRecord := do
  match FinalRecord.stopped .arguments {} none (Check.arguments args) with
  | .error record => return record
  | .ok request =>
    let installation ← try
      let bin ← IO.appDir
      let installed ← profile bin
      pure (Result.ok (bin, installed, ← Book.load bin request.theoremName))
    catch e => pure (.unavailable (.source (toString e)))
    match FinalRecord.stopped .installation (Evidence.fromRequest request) none installation with
    | .error record => return record
    | .ok (bin, installed, backend) =>
      Check.check backend (bin / ".." / "arta-kernel" / "bin" / "arta-kernel") request installed

end ArtaEngine

/-- Only `emit` turns the verdict into the status. If printing fails there is no record, and the
status says no verdict. -/
def main (args : List String) : IO UInt32 := do
  let record ← try ArtaEngine.run args catch e => pure (ArtaEngine.driverFailure (toString e))
  try record.emit catch _ => return ArtaEngine.Check.Verdict.noVerdict.exit
