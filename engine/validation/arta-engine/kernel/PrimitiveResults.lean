import Verdict
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

open Arta.Kernel Lean

/-- Decode each altered primitive's response with the installed driver's decoder and print its verdict as one
JSON line `{label, checker, verdict, reason}`, with a null reason for an acceptance. primitives.py compares
the lines with the pinned responses. -/
def main : IO UInt32 := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (label, role, out) ← IO.ofExcept do
      let row ← Json.parse line
      let msg (k : String) := row.getObjVal? k >>= Json.getStr?
      let label ← msg "label"
      let role ← msg "checker"
      let code ← (← row.getObjVal? "exit").getNat?
      let output : IO.Process.Output := { exitCode := code.toUInt32, stdout := ← msg "stdout", stderr := ← msg "stderr" }
      return (label, role, output)
    let checker ← match role with
      | "agua" => pure Checker.agua | "ron" => pure Checker.ron | "leche" => pure Checker.leche
      | _ => throw (IO.userError role)
    let (verdict, reason) : String × Json := match checkerVerdict checker out with
      | .accepted => ("accepted", Json.null)
      | .refused why => ("refused", Json.str why)
      | .noVerdict why => ("no verdict", Json.str why)
    IO.println (Json.compress (Json.mkObj
      [("label", Json.str label), ("checker", Json.str role), ("verdict", Json.str verdict), ("reason", reason)]))
  return 0
