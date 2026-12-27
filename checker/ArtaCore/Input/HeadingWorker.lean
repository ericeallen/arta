import ArtaCore.Input.NativeHeading
import ArtaReader.Cache

/-! One native frontend per compiled chapter. The pipe carries the original
source, verified import data, and narrowly typed questions about a theorem. -/
namespace ArtaCore.Input
open Lean ModuleReplay
open scoped HeadingWire

abbrev HeadingReadings := Replay → CommandSnapshot → NameSet → HeadingRequest → HeadingReaderM Json

private def reply (output : IO.FS.Stream) (value : HeadingReply) : IO Unit := do
  output.putStrLn (toJson value).compress
  output.flush

/-- A module with no ArtaReader statement grammar still has native declaration,
option, and identifier readings. A used raw section variable has no Throughout. -/
def readNative (replay : Replay) (frame : CommandSnapshot) (_ : NameSet) (r : HeadingRequest) :
    HeadingReaderM Json := do
  match r.query with
  | .declaration => return .null
  | .name q => ModuleReplay.readName replay frame q
  | .standing =>
    if let some v := (← replay.standingBinders r.target)[0]? then
      throwThe IO.Error <| .userError s!"section variable {v.name} has no read Throughout sentence"
    return .arr #[]
  | _ => throwThe IO.Error <| .userError "the theorem's declaring module has no Arta heading grammar"

private def serveModule (input output : IO.FS.Stream)
    (prepare : ModuleReadingInput → IO HeadingReadings) : HeadingReaderM Unit := do
  let request : ModuleReadingInput ← IO.ofExcept (Json.parse (← input.getLine) >>= fromJson?)
  let original := Lean.Parser.mkInputContext request.source request.fileName
  -- As in every check, the replay neither reads the project's cache nor writes it.
  Arta.cacheDisabled.set true
  let replay ← ModuleReplay.reproduce original request.setup request.olean
  let readers ← replay.withToolchainModules request.setup (NameSet.ofList request.readers.toList)
  let origins ← replay.verifiedExports request.setup.name request.registrations
  discard <| replay.checkCommandReaders readers request.importedNotations origins
  let read ← prepare request
  reply output (.read (toJson origins))
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let verdict ← HeadingReply.capture do
      let request : HeadingRequest ← IO.ofExcept (Json.parse line >>= fromJson?)
      let frame ← replay.declaringFrame request.target readers
      read replay frame readers request
    reply output verdict

/-- Run only after the parent has authenticated the import artifacts and the
registrations their loader evaluates. Setup failure refuses the entire module. -/
def serveHeadings (prepare : ModuleReadingInput → IO HeadingReadings := fun _ => pure readNative) : IO Unit := do
  let output ← IO.getStdout
  let result ← HeadingReply.capture do
    serveModule (← IO.getStdin) output prepare
    return Json.null
  unless result matches .read _ do reply output result

end ArtaCore.Input
