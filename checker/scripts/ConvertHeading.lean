import ArtaCli.ConvertPeriods
import ArtaCore.Input.DeclarationContext

/-!
# The worker of `arta-lean convert-periods --theorem`

Takes the periods of Arta v0.4.1 out of the heading of one manuscript of an indexed theorem. Its
driver, `scripts/period_conversion.py`, starts it with a file that has the request and one for the
reply (`ArtaCli.ConvertPeriods.serve`), after checking the installed corpus as for any manuscript:

    lean --run scripts/ConvertHeading.lean REQUEST REPLY

The heading is read with the grammar of the theorem's own chapter, at the place of its declaration, by
the process that reads every manuscript's heading (`ArtaCore.Input.Parser.theoremClosure`).
-/

open Lean Meta ArtaCli.ConvertPeriods

/-- Converts the heading of `text`, a manuscript for the theorem `target` of the module `declaring`. -/
private unsafe def convertHeading (target declaring : Name) (text : String) : IO Reply := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := declaring }, { module := `ArtaCore.Input.DeclarationContext }] {}
  let context : Core.Context := { fileName := "<manuscript>", fileMap := .ofString text }
  let converted : MetaM ArtaCore.Input.HeadingConversion := do
    try (← ArtaCore.Input.Parser.theoremClosure target).convertPeriods text
    finally ArtaCore.Input.Parser.closeModuleReaders
  let (conversion, _) ← converted.run'.toIO context { env }
  return match conversion with
    | .converted text deletions faults proof => .heading text deletions faults proof
    | .stopped fault => .stopped fault #[]

unsafe def main (arguments : List String) : IO UInt32 := do
  let [request, reply] := arguments | throw <| IO.userError "usage: ConvertHeading.lean REQUEST REPLY"
  serve (answer := fun
    | .heading target declaring text => convertHeading target.toName declaring.toName text
    | _ => throw <| IO.userError "a book is converted by `arta-lean convert-periods --worker`") request reply
  return 0
