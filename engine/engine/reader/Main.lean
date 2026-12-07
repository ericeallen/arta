module
public import ArtaReader.Stream

public section
open Lean ArtaReader

private def readSignatureFile (path : System.FilePath) : IO Signatures := do
  IO.ofExcept (readSignatures (← IO.FS.readBinFile path))

def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "usage: arta-reader INERT-EXPORT.ndjson < contexts.jsonl")
  serve (← readSignatureFile path) fun name => throw s!"kernel check required for definition {name}"
