module
public import ArtaEngine.StatementPage

public section
namespace ArtaEngine.StatementPage
open Modules System
open ArtaEngine.Core (Result)

structure Published where
  private mk ::
  html : FilePath
  htmlHash : Digest
  plain : FilePath
  plainHash : Digest

/-- Both files live in a fresh sibling directory. Only the final rename exposes a checked edition at
the returned path; another invocation always owns another directory. The editions are the engine's
own output, so a refusal of them is no verdict, by `Result.ofEngine`. A failed write is an `IO`
error, as in any stage. -/
def publish (parent : FilePath) (editions : Editions)
    (check : (bytes : Editions) → Result (CheckedEditions bytes)) : IO (Result Published) := do
  -- The system-created private directory supplies a collision-resistant run name.
  IO.FS.withTempDir fun token => do
    let some name := token.fileName | throw (IO.userError "missing publication directory name")
    let finalDir := parent / ("arta-page-" ++ name)
    let stage := parent / (".arta-page-" ++ name)
    IO.FS.createDir stage
    try
      IO.setAccessRights stage ⟨⟨true, true, true⟩, {}, {}⟩
      let html := stage / "statement.html"
      let plain := stage / "statement.txt"
      IO.FS.writeBinFile html editions.html
      IO.FS.writeBinFile plain editions.plain
      let finished := { html := ← IO.FS.readBinFile html, plain := ← IO.FS.readBinFile plain : Editions }
      match (check finished).ofEngine with
      | .ok _ =>
        let htmlHash := Digest.ofBytes finished.html
        let plainHash := Digest.ofBytes finished.plain
        IO.FS.rename stage finalDir
        return .ok ⟨finalDir / "statement.html", htmlHash, finalDir / "statement.txt", plainHash⟩
      | .refused why =>
        IO.FS.removeDirAll stage
        return .refused why
      | .unavailable why =>
        IO.FS.removeDirAll stage
        return .unavailable why
    catch e =>
      IO.FS.removeDirAll stage
      throw e

end ArtaEngine.StatementPage
