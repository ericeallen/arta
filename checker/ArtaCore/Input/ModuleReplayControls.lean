import ArtaCore.Input.SectionOrigins

/-! Exercise the observed command index on a real fixture built by Lake. -/
open Lean ArtaCore.Input.ModuleReplay

-- Only parse these commands. The exclusion is checked before their elaboration.
run_cmd do
  for (source, excluded) in [
      ("#eval 0", true), ("run_cmd pure ()", true), ("run_elab pure ()", true),
      ("run_meta pure ()", true), ("#exit", true), ("initialize n : Nat ← pure 0", true),
      ("syntax \"arithmeticTerm\" : term", true), ("macro_rules | _ => Macro.throwUnsupported", true),
      ("example : True := by run_tac pure ()", true),
      ("theorem ok : True := True.intro", false), ("notation \"myNumber\" => Nat", false),
      ("#check `(command| #eval 0)", false)] do
    let .ok syntaxTree := Parser.runParserCategory (← getEnv) `command source
      | throwError "fixture could not parse {source}"
    let input := Parser.mkInputContext source "<command control>"
    let refused ← try checkCommandSource input syntaxTree; pure false catch _ => pure true
    unless refused == excluded do throwError "unexpected verdict for {source}"
  logInfo "All twelve source commands received their expected verdict before elaboration."

private def resolvesNat (state : Elab.Command.State) (input : Parser.InputContext)
    (text : String) : IO Bool := do
  let .ok term := Parser.runParserCategory state.env `term text | return false
  let context : Elab.Command.Context := {
    fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none}
  let ref ← IO.mkRef {state with messages := {}}
  let query := Elab.Command.liftTermElabM <|
    Elab.Term.withoutErrToSorry (Elab.Term.elabTerm term (some (mkConst ``Nat)))
  return (← EIO.toIO' (query context ref)).isOk && !(← ref.get).messages.hasErrors

def main (args : List String) : IO Unit := do
  let [source, setupFile, olean, first, last] := args
    | throw <| IO.userError "expected source, setup, olean and two declaration names"
  let input := Parser.mkInputContext (← IO.FS.readFile source) source
  let replay ← reproduce input (← ModuleSetup.load setupFile) olean
  let indexOf (target : Name) : IO Nat := do
    let some index := replay.addedAt.find? target | throw <| IO.userError s!"no declaring command for {target}"
    let some cmd := replay.commands[index]? | throw <| IO.userError s!"no snapshot for {target}"
    unless !cmd.before.env.contains target && cmd.after.env.contains target && cmd.info.isSome do
      throw <| IO.userError s!"{target} was not added at the observed command"
    IO.println s!"{target} added by command {index}"
    return index
  let lastIndex ← indexOf last.toName
  let firstIndex ← indexOf first.toName
  unless firstIndex < lastIndex && (replay.addedAt.find? ``Nat).isNone do
    throw <| IO.userError "the index confused source order or an imported constant"
  for target in #[first.toName, last.toName] do
    unless (← replay.standingBinders target).isEmpty do
      throw <| IO.userError s!"the fixture theorem {target} has no section variables"
  for (target, text, visible, universes) in [
      (`HeadingInput.afterward, "prefixNumber", false, false),
      (`HeadingInput.afterward, "number", false, false),
      (`HeadingInput.localOption, "prefixNumber", true, true),
      (`HeadingInput.openedName, "number", true, false),
      (`HeadingInput.scopedHeading, "prefixNumber", true, false)] do
    let declaration ← replay.theoremCommand target
    let state ← replay.declarationState declaration
    unless (← resolvesNat state input text) == visible && state.scopes.head!.opts.getBool `pp.universes == universes do
      throw <| IO.userError s!"{target}: expected {text} to resolve = {visible}, pp.universes = {universes}"
    IO.println s!"{target}: {text} resolves = {visible}, pp.universes = {universes}"
