import ArtaCore.Input.StandingWorker
import ArtaCore.Input.Run
import ArtaCore.Input.FrozenReadings

/-! A standing variable must pass the same written-formula checks as a heading
parameter. These controls read the original command syntax in its own scope. -/
#core_pilot_context

namespace ArtaCore.Input.StandingReadingControls
open Lean Meta Elab Term Command

/-- The command that `text` writes, with the words and the notations that are in scope here. -/
private def parseStanding (text : String) : TermElabM Syntax := do
  let env ← getEnv
  let input := Lean.Parser.mkInputContext text "<standing control>"
  let parser := Lean.Parser.andthenFn Lean.Parser.whitespace (Lean.Parser.categoryParser `command 0).fn
  let context : Lean.Parser.ParserModuleContext := {
    env
    currNamespace := ← getCurrNamespace
    openDecls := ← getOpenDecls
    options := ← getOptions }
  let parsed := parser.run input context (Lean.Parser.getTokenTable env) (Lean.Parser.mkParserState input.inputString)
  unless parsed.allErrors.isEmpty && input.atEnd parsed.pos do throwError "{parsed.toErrorMsg input}"
  return parsed.stxStack.back

private def readStanding (i : Interface) (text : String) : TermElabM (Array Arta.Preamble.Parameter × Expr) := do
  Parser.readStandingDeclaration i frozenReadings.layouts (← getLCtx) (← parseStanding text)

run_cmd liftTermElabM do
  let i ← interfaceFromRoots (← getEnv) (NameSet.ofList [``True, ``False, ``And, ``Not]) #[] #[]
  withLocalDeclD `p (.sort .zero) fun p => do
    let (params, telescope) ← readStanding i "Throughout, suppose p, and call this hp"
    unless params.size == 1 && params[0]!.name.getId == `hp && telescope.bindingDomain! == p do
      throwError "the standing hypothesis does not have its written name and domain"
    for (source, reason) in #[
        ("Throughout, suppose False, and call this hF", "may not be False"),
        ("Throughout, suppose True, and call this hT", "may not be True"),
        ("Throughout, suppose p ∧ True", "may not be True"),
        ("Throughout, suppose p, and call this p", "p already has a meaning here"),
        ("Throughout, let x : Prop", "this Throughout binding (standing binders)"),
        ("Throughout, suppose p, and p", "several Throughout suppositions (standing binders)")] do
      let failure ← try
        discard <| readStanding i source
        pure none
      catch e => pure (some (← e.toMessageData.toString))
      unless failure.any (·.contains reason) do throwError "{source}: expected {reason}, got {failure}"
  logInfo "The honest standing proposition matched its domain. Six changes were refused."


/-- Why `text` is refused where the signature has `names` alone, or none if it is read. -/
private def refusal? (names : List Name) (text : String) : TermElabM (Option String) := do
  let i ← interfaceFromRoots (← getEnv) (NameSet.ofList names) #[] #[]
  try discard <| readStanding i text; pure none catch e => pure (some (← e.toMessageData.toString))

-- "ℝ or ℂ" supposes nothing of `F`, so the statement has the type of `F` and not the class of the noun. The signature
-- must have the first and need not have the second.
run_cmd liftTermElabM do
  let text := "Throughout, let F be ℝ or ℂ"
  if let some reason ← refusal? [``True, ``Corpus.Axler.RealOrComplex] text then
    throwError "the noun was refused though the signature has its type: {reason}"
  let refused ← refusal? [``True] text
  unless refused.any (·.contains "constant outside signature: Corpus.Axler.RealOrComplex") do
    throwError "the noun was not refused for its type, which the signature lacks: {refused}"
  logInfo "The noun needs its type in the signature, and not its class."


run_cmd liftTermElabM do
  let grammar ← IO.ofExcept <| ReadingDeclarations.fromJson? frozenReadings.toJson
  unless grammar.phrases == frozenReadings.phrases && grammar.nouns == frozenReadings.nouns do
    throwError "the transported declarations changed a phrase or a noun"
  for name in #[Name.anonymous, .str (.num (.str .anonymous "a.b") 7) "a.«b»", ← mkFreshUserName `binder] do
    unless headingNameFromJson (headingNameJson name) == .ok name do
      throwError "the transported name changed a component of {name}"
  let sentence ← parseStanding "Throughout, let F be ℝ or ℂ"
  grammar.check sentence
  let failure ← try
    (ReadingDeclarations.ofImported #[] #[]).check sentence
    pure none
  catch e => pure (some (← e.toMessageData.toString))
  unless failure.any (·.contains "noun spelling or argument layout is not imported") do
    throwError "the scalar wording was accepted without its frozen declaration: {failure}"
  logInfo "The frozen declarations survived transport. Removing them refused the standing noun."

end ArtaCore.Input.StandingReadingControls
