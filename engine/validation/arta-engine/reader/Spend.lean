import ArtaReader.Stream

/-! # The fixed reader, with each request's spend recorded

`arta-reader`'s loop (`ArtaReader.serveSpending`, the one `serve` runs), which also appends each
request's spend, `Search.defaultFuel` less what remained, to the file named second: one line per
request, with the export's file name, the spend, the answer's status and its reason as a JSON string
(empty when it has none), separated by tabs. It prints exactly the reader's answers, so `spend.py`
runs it in place of the reader under the answer snapshots, which check every answer, and then reads
the spends. -/

open Lean ArtaReader

def main (args : List String) : IO Unit := do
  let [path, log] := args | throw (.userError "usage: Spend INERT-EXPORT SPEND-LOG < requests.jsonl")
  let sigs ← IO.ofExcept (readSignatures (← IO.FS.readBinFile path))
  let exportName := (System.FilePath.mk path).fileName.getD path
  IO.FS.withFile log .append fun h =>
    serveSpending sigs (fun name => throw s!"kernel check required for definition {name}") fun answer spend => do
      let status := (answer.getObjValAs? String "status").toOption.getD "?"
      let reason := (answer.getObjValAs? String "reason").toOption.getD ""
      h.putStrLn s!"{exportName}\t{spend}\t{status}\t{(Json.str reason).compress}"
      h.flush
