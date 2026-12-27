import ArtaCore.Input.HeadingWorker
import ArtaCore.Input.NativeStatement
import ArtaCore.Input.NativeParts

/-! The native Arta statement reader. The optional Throughout reader uses the
same protocol and installs only when the declaring chapter imports it. -/
namespace ArtaCore.Input
open Lean Meta Elab Term ModuleReplay
open scoped HeadingWire

abbrev ReadStanding := Replay → Name → Interface → HeadingLayouts → HeadingReaderM (Array StandingBinder)
abbrev StandingPhrases := Environment → Name → Option (List String)

private def noStanding (replay : Replay) (target : Name) (_ : Interface) (_ : HeadingLayouts) :
    HeadingReaderM (Array StandingBinder) := do
  let used ← replay.standingBinders target
  if let some v := used[0]? then throwThe IO.Error <| .userError s!"section variable {v.name} has no read Throughout sentence"
  return used

private def partPlan (replay : Replay) (frame : CommandSnapshot) (request : HeadingRequest)
    (source : String) (descriptors : Array String) (count : Nat) (interface : Interface)
    (layouts : HeadingLayouts) (readers : NameSet) (standing : Array StandingBinder)
    (rules : Array PartRule) : HeadingReaderM Parser.PartPlan := do
  let names ← replay.readStatement request.target (.command source) count interface layouts readers standing
  let some compiled := frame.after.env.find? request.target | throwThe IO.Error <| .userError s!"missing theorem {request.target}"
  atCommand replay frame do
    let i := Parser.withProseReading (Parser.headingInterfaceAt interface (← getEnv))
    let statement := (← parseHeadingPrefix source).1[5]
    forallBoundedTelescope compiled.type count fun xs _ => do
      let ctx := nameHeadingBinders (← getLCtx) (xs.extract standing.size xs.size) names.parameters
      Parser.inHeadingContext ctx do
        let screen : Parser.PartScreen := {
          interface := i
          read := fun text proposition _ =>
            (readStated i i.signature ctx text (if proposition then some (.sort .zero) else none) (formulaRoot := some proposition)).run'
              {generalizeOpenLevels := true} }
        -- The book's proof parser supplies the written descriptors. Statement
        -- syntax, rule matching and reference resolution all belong here.
        Parser.readPartPlan source (← Parser.screenHeading i statement) descriptors screen rules


def prepareStatements (input : ModuleReadingInput) (standing : ReadStanding := noStanding)
    (phrase : StandingPhrases := fun _ _ => none) : IO HeadingReadings := do
  let layouts : HeadingLayouts ← IO.ofExcept (fromJson? input.layouts)
  return fun replay frame readers request => do
    match request.query with
    | .declaration | .name .. => readNative replay frame readers request
    | .firstLine =>
      let some heading := Arta.Theorems.Heading.ofSyntax? frame.command
        | throwThe IO.Error <| .userError s!"{request.target} was reviewed under no heading"
      return toJson heading.firstLine
    | .standing =>
      let used ← replay.standingBinders request.target
      let names : Array StandingName := used.mapIdx fun index v =>
        ⟨v.uid, v.name, index, phrase frame.before.env v.uid⟩
      return toJson names
    | .parsePrefix source => atCommand replay frame do
      let (heading, pos) ← parseHeadingPrefix source
      Parser.checkWrittenTree source heading[5]
      layouts.check heading[5]
      return toJson (headingSyntaxJson source heading, pos.byteIdx)
    | .convertPeriods source => atCommand replay frame do
      return toJson (← convertHeading source layouts)
    | .verify source complete count data =>
      let i := data.inEnvironment frame.before.env
      let used ← standing replay request.target i layouts
      let text := if complete then HeadingText.command source else HeadingText.statement source
      return toJson (← replay.readStatement request.target text count i layouts readers used)
    | .parts source descriptors count data =>
      let i := data.inEnvironment frame.before.env
      let used ← standing replay request.target i layouts
      return toJson (← partPlan replay frame request source descriptors count i layouts readers used input.partRules)

end ArtaCore.Input
