import ArtaCore.Examples.ExtensionRun

/-! The release launcher selects a reviewed theorem entry before it starts this driver.
The manuscript is read as data in the ordinary checker for that theorem. -/
namespace ArtaCore.Examples
open Lean Elab Command

private structure TheoremEntry where
  key : String
  target : String
  declaringModule : String
  deriving FromJson

private def checkManuscriptFile : Term.TermElabM Unit := do
  let entry ← IO.FS.readFile "theorem.json"
  let theoremEntry : TheoremEntry ← IO.ofExcept (Json.parse entry >>= fromJson?)
  try
    checkReleasedManuscript theoremEntry.key theoremEntry.target.toName
      theoremEntry.declaringModule.toName
  finally
    ArtaCore.Input.Parser.closeModuleReaders

end ArtaCore.Examples

#core_pilot_context
run_cmd Lean.Elab.Command.liftTermElabM ArtaCore.Examples.checkManuscriptFile
