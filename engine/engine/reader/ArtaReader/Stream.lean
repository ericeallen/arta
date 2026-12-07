module
public import ArtaReader.Elaborate
public import ArtaReader.BookInput
public import ArtaReader.InstancePaths
public import Lean.Data.Json.Printer
import ArtaEngine.Core.Arena
import ArtaEngine.Core.Source
import ArtaEngine.InputLimits

public section

open Lean ArtaReader
open ArtaEngine.Core (Source Work readJson)

private def diagnostic (e : Canonical.Error) : List (String × Json) :=
  match e with
  | .refused why => [("status","refused"), ("reason",why)]
  | .noVerdict why => [("status","no verdict"), ("reason",why)]

private def readLine (sigs : Signatures) (definition : Name → Read Signature) (j : Json) (size : Nat) : Search Json := do
  let ⟨req, rows⟩ ← match ← decodeBookRequest definition sigs j size with
    | .ok request => pure request
    | .error why => return Json.mkObj [("status","refused"), ("reason",why.message)]
  let ctx := req.context
  let reading := readDecodedFormula ctx rows req.text
  let ⟨_, tree⟩ ← match ← liftM (m := SearchWork) reading.run with
    | .ok r => pure r
    | .error e => return Json.mkObj (diagnostic e)
  let printed := tree.formula.parenthesized
  match ← elaborate ctx tree req.expected with
  | .error e => return Json.mkObj (("parenthesized", printed) :: diagnostic e)
  | .ok term =>
    let ((root, closed, paths), graph) ← (do
      let root ← term.wire
      let paths ← (← instancePaths ctx term).mapM InstancePath.encode
      return (root, ← (ctx.close term).wire, paths)).run {}
    return Json.mkObj [("status","read"), ("nodes",.arr graph.nodes), ("expression",root), ("closed",closed),
      ("paths",.arr paths), ("rows",.arr (tree.formula.rowUses.toArray.map (Json.arr ∘ nameParts))), ("parenthesized",printed)]

private def noVerdict (why : String) : Json := Json.mkObj (diagnostic (.noVerdict why))

private def answer (sigs : Signatures) (definition : Name → Read Signature) (bytes : ByteArray) : IO Json := do
  let receive ← Source.receive bytes
  let parsed ← Source.drive Search.defaultFuel do
    let source ← receive
    Work.spend source.bytes.size
    let some line := String.fromUTF8? source.bytes | Work.engineFault "invalid UTF-8 in reader request"
    Work.ofEngine (readJson line.toSlice "")
  match parsed with
  | .ok (j, left) =>
    match Search.evaluate (readLine sigs definition j bytes.size) left with
    | .ok response => return response
    | .error (.grammar why) => return noVerdict why
    | .error .exhausted => return noVerdict Search.exhaustedReason
  | .refused why => return noVerdict why.message
  | .unavailable .exhausted => return noVerdict Search.exhaustedReason
  | .unavailable (.source why) | .unavailable (.process why) | .unavailable (.engine why) =>
    return noVerdict why

def ArtaReader.serve (sigs : Signatures) (definition : Name → Read Signature) : IO Unit := do
  IO.eprintln s!"Loaded {sigs.size} signatures from the inert export."
  let input ← IO.getStdin
  let output ← IO.getStdout
  let reply (result : Json) := do
    output.putStrLn result.compress
    output.flush
  -- After the first excess byte, answer immediately and discard through the next LF.
  let mut pending : Option ByteArray := some .empty
  repeat
    let block ← input.read 1
    if block.isEmpty then
      if let some bytes := pending then
        unless bytes.isEmpty do reply (← answer sigs definition bytes)
      break
    let byte := block[0]!
    if byte == 10 then
      if let some bytes := pending then reply (← answer sigs definition (bytes.push byte))
      pending := some .empty
    else if let some bytes := pending then
      if bytes.size < ArtaEngine.InputLimits.lineBytes then
        pending := some (bytes.push byte)
      else
        reply (noVerdict Search.exhaustedReason)
        pending := none
