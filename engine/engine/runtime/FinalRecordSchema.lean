import ArtaEngine.Check.FinalRecord

open ArtaEngine.Check

/-- The launcher can lose its own executable before Lean starts. It can still
emit this ordinary record, generated with the same encoder as the driver. -/
private def startupHeader : String :=
  let r := FinalRecord.startupFailure
  let bytes := r.line.toUTF8.data.toList
  "static const unsigned char arta_startup_record[] = {" ++
    String.intercalate "," (bytes.map toString) ++ "};\n" ++
    "enum { arta_startup_exit = " ++ toString r.verdict.exit ++ " };\n"

/-- Both paths use the same bytes, including the terminating newline. -/
def main (args : List String) : IO Unit := do
  let bytes := (FinalRecord.schema.pretty 100 ++ "\n").toUTF8
  match args with
  | ["--write", path] => IO.FS.writeBinFile path bytes
  | ["--startup-header", path] => IO.FS.writeFile path startupHeader
  | ["--check", path] =>
    unless (← IO.FS.readBinFile path) == bytes do
      throw (IO.userError s!"final record schema is stale: {path}")
    IO.println s!"Final record schema matches the Lean declaration: {path}"
  | _ => throw (IO.userError "expected --write FILE, --check FILE or --startup-header FILE")
