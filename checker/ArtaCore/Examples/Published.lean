import ArtaCore.Examples.PublishedRun

/-! Check one released proof, read as data by its fixed example driver, and write its render document. -/
namespace ArtaCore.Examples
open Lean Elab Command

private structure PublishedEntry where
  key : String
  deriving FromJson

private def checkPublishedFile : Term.TermElabM Unit := do
  let entry ← IO.FS.readFile "published.json"
  let published : PublishedEntry ← IO.ofExcept (Json.parse entry >>= fromJson?)
  try
    publishExample published.key
  finally
    ArtaCore.Input.Parser.closeModuleReaders

end ArtaCore.Examples

#core_pilot_context
run_cmd Lean.Elab.Command.liftTermElabM ArtaCore.Examples.checkPublishedFile
