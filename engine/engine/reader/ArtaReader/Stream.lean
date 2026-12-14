module
public import ArtaReader.Elaborate
public import ArtaReader.BookInput
public import ArtaReader.InstancePaths
public import Lean.Data.Json.Printer
import ArtaEngine.Core.Arena
import ArtaEngine.Core.Source
import ArtaEngine.InputLimits

/-!
# Newline-Delimited JSON Reader Service Loop

Implements `ArtaReader.serve`, the streaming stdin/stdout request loop shared by `arta-reader` and
`arta-checked-rows`. It reads one byte at a time up to `ArtaEngine.InputLimits.lineBytes` (65,536
bytes), replying immediately with a budget-exhausted `no verdict` record and discarding bytes to
the next LF on overflow; `answer` shares one `Search.defaultFuel` allowance across JSON parsing
(`Source.drive`) and elaboration (`readLine`), returning the elaborated term, diamond witnesses,
used book-row owners, and canonical rendering in one `WireGraph`. -/

public section

open Lean ArtaReader
open ArtaEngine.Core (Source Work readJson)

/-- Read one frozen JSON value with the kernel's nesting and numeral limits. Its byte charge
and the parse itself consume exactly this allowance. -/
def ArtaReader.readJsonText (text : String) : IO (ArtaEngine.Core.Result (Json × Nat)) :=
  Source.drive (2 + text.utf8ByteSize) (Work.ofEngine (readJson text.toSlice ""))

private def diagnostic (e : Canonical.Error) : List (String × Json) :=
  match e with
  | .refused why => [("status","refused"), ("reason",why)]
  | .noVerdict why => [("status","no verdict"), ("reason",why)]

/-- Runs the full pipeline on one decoded JSON request: phase-1/2 book request decoding, formula
parsing, oracle elaboration, and hash-consed `WireGraph` + `InstancePath` response assembly. -/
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

/-- One request's answer, and the allowance it spent: `Search.defaultFuel` less what remained after
reading it, all of it when the request ran out or the drive phase refused it. -/
private def answer (sigs : Signatures) (definition : Name → Read Signature) (bytes : ByteArray) : IO (Json × Nat) := do
  let receive ← Source.receive bytes
  let parsed ← Source.drive Search.defaultFuel do
    let source ← receive
    Work.spend source.bytes.size
    let some line := String.fromUTF8? source.bytes | Work.engineFault "invalid UTF-8 in reader request"
    Work.ofEngine (readJson line.toSlice "")
  let whole := Search.defaultFuel
  match parsed with
  | .ok (j, left) =>
    match (readLine sigs definition j bytes.size).run.run left with
    | some (.ok response, rest) => return (response, whole - rest)
    | some (.error why, rest) => return (noVerdict why, whole - rest)
    | none => return (noVerdict Search.exhaustedReason, whole)
  | .refused why => return (noVerdict why.message, whole)
  | .unavailable .exhausted => return (noVerdict Search.exhaustedReason, whole)
  | .unavailable (.source why) | .unavailable (.process why) | .unavailable (.engine why) =>
    return (noVerdict why, whole)

/-- `serve`, which also hands each request's answer and spend to `spent` after printing the answer.
The reader prints only answers; a validation entry point measures the allowance its requests need
through `spent`. -/
def ArtaReader.serveSpending (sigs : Signatures) (definition : Name → Read Signature)
    (spent : Json → Nat → IO Unit) : IO Unit := do
  IO.eprintln s!"Loaded {sigs.size} signatures from the inert export."
  let input ← IO.getStdin
  let output ← IO.getStdout
  let reply (result : Json × Nat) := do
    output.putStrLn result.1.compress
    output.flush
    spent result.1 result.2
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
        reply (noVerdict Search.exhaustedReason, Search.defaultFuel)
        pending := none

/-- Serves newline-delimited JSON formula requests from standard input to standard output using the
loaded `sigs` and template-definition callback `definition`. -/
def ArtaReader.serve (sigs : Signatures) (definition : Name → Read Signature) : IO Unit :=
  serveSpending sigs definition fun _ _ => pure ()
