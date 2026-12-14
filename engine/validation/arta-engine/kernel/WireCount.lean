import ArtaEngine.Kernel.Comparator
import ArtaEngine.Core.Source

open ArtaEngine.Core ArtaEngine.Kernel.Comparator

/-- Count physical declaration records in a validation fixture. An inductive unit counts once. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one export file")
  let text ← IO.FS.readFile path
  match ← Source.drive (8 * (1 + text.utf8ByteSize)) (readExport text) with
  | .ok (arena, _) => IO.println arena.declarationCount
  | .refused why => throw (IO.userError why.message)
  | .unavailable why => throw (IO.userError (reprStr why))
