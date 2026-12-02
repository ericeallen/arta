import ArtaCore.Input.NativeHeading

/-! One native frontend per compiled chapter. The pipe carries the original
source, verified import data, and narrowly typed questions about a theorem. -/
namespace ArtaCore.Input
open Lean ModuleReplay
open scoped HeadingWire

abbrev HeadingReadings := Replay → CommandSnapshot → NameSet → HeadingRequest → IO Json

private def reply (output : IO.FS.Stream) (value : Except String Json) : IO Unit := do
  output.putStrLn <| (match value with
    | .ok data => Json.mkObj [("value", data)]
    | .error why => Json.mkObj [("error", .str why)]).compress
  output.flush

/-- A module with no ArtaReader statement grammar still has native declaration,
option, and identifier readings. A used raw section variable has no Throughout. -/
def readNative (replay : Replay) (frame : CommandSnapshot) (_ : NameSet) (r : HeadingRequest) : IO Json := do
  match r.query with
  | .declaration => return .null
  | .name q => ModuleReplay.readName replay frame q
  | .standing =>
    if let some v := (← replay.standingBinders r.target)[0]? then
      throw <| IO.userError s!"section variable {v.name} has no read Throughout sentence"
    return .arr #[]
  | _ => throw <| IO.userError "the theorem's declaring module has no Arta heading grammar"

private def serveModule (input output : IO.FS.Stream)
    (prepare : ModuleReadingInput → IO HeadingReadings) : IO Unit := do
  let request : ModuleReadingInput ← IO.ofExcept (Json.parse (← input.getLine) >>= fromJson?)
  let original := Lean.Parser.mkInputContext request.source request.fileName
  let replay ← ModuleReplay.reproduce original request.setup request.olean
  let readers ← replay.withToolchainModules request.setup (NameSet.ofList request.readers.toList)
  let origins ← replay.verifiedExports request.setup.name request.registrations
  discard <| replay.checkCommandReaders readers request.importedNotations origins
  let read ← prepare request
  reply output (.ok (toJson origins))
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let verdict ← (do
      let request : HeadingRequest ← IO.ofExcept (Json.parse line >>= fromJson?)
      let frame ← replay.declaringFrame request.target readers
      read replay frame readers request).toBaseIO
    reply output (verdict.mapError toString)

/-- Run only after the parent has authenticated the import artifacts and the
registrations their loader evaluates. Setup failure refuses the entire module. -/
def serveHeadings (prepare : ModuleReadingInput → IO HeadingReadings := fun _ => pure readNative) : IO Unit := do
  let output ← IO.getStdout
  try serveModule (← IO.getStdin) output prepare
  catch e => reply output (.error (toString e))

end ArtaCore.Input
