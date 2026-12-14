module
public import ArtaReader.Stream

/-!
# Standalone Formula Reader Entry Point

CLI driver for the read-only `arta-reader` executable: loads one inert signature export and runs
`ArtaReader.serve`, refusing any book row that asks for a kernel-checked definition template. -/

public section
open Lean ArtaReader

private def readSignatureFile (path : System.FilePath) : IO Signatures := do
  IO.ofExcept (readSignatures (← IO.FS.readBinFile path))

/-- Expects one inert-export path argument and runs the streaming reader loop on stdio. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "usage: arta-reader INERT-EXPORT.ndjson < contexts.jsonl")
  serve (← readSignatureFile path) fun name => throw s!"kernel check required for definition {name}"
