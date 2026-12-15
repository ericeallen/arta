import ArtaCore.Input.NativeHeading
import ArtaCore.Input.HeadingFormulas
import ArtaCore.Input.HeadingLayouts

/-! Read a theorem heading with the grammar installed in its own chapter. -/
namespace ArtaCore.Input.ModuleReplay
open Lean Elab Term Meta

/-- The category and token table visible at the declaration. A complete book
command starts with the result prefix and keeps the proof for the caller. -/
private def parseInDeclaration (source : String) (grammar : Lean.Parser.Parser) (complete : Bool) :
    TermElabM (Syntax × String.Pos.Raw) := do
  let input := Parser.mkInputContext source "<Arta heading>"
  let env ← getEnv
  let context : Parser.ParserModuleContext := {
    env
    options := ← getOptions
    currNamespace := ← getCurrNamespace
    openDecls := ← getOpenDecls }
  let parser := Parser.andthenFn Parser.whitespace grammar.fn
  let parsed := parser.run input context (Parser.getTokenTable env) (Parser.mkParserState input.inputString)
  unless parsed.allErrors.isEmpty do throwError "heading parse: {parsed.toErrorMsg input}"
  unless !complete || input.atEnd parsed.pos do
    throwError "heading parse: {(parsed.mkError "end of input").toErrorMsg input}"
  return (parsed.stxStack.back, parsed.pos)

/-- The statement and theorem prefix are parsed together, with the real
source columns. The native parse position starts the proof, including a
multipart proof whose first words are `Proof of`. -/
def parseHeadingPrefix (source : String) : TermElabM (Syntax × String.Pos.Raw) :=
  parseInDeclaration source (Parser.node ``Arta.Theorems.resultHeading <| Arta.Theorems.withLineIndent
    (Arta.Theorems.resultPrefix >> Parser.categoryParser `arta_heading_body 0)) false

inductive HeadingText where
  | statement (source : String)
  | command (source : String)

/-- Verify a heading against the type in its reproduced module, and return
its parameter and conclusion binder names. The split point
comes from the theorem sequent: its conclusion can itself be universal. -/
def Replay.readStatement (replay : Replay) (target : Name) (text : HeadingText) (binderCount : Nat)
    (interface : Interface) (declarations : HeadingLayouts) (readers : NameSet)
    (standing : Array StandingBinder) : HeadingReaderM HeadingBinders := do
  let declaration ← replay.theoremCommand target
  let some frame := replay.commands[declaration.index]? | throwThe IO.Error <| .userError s!"missing command for {target}"
  let before ← replay.declarationState declaration
  HeadingOwners.check readers before.env declaration.command
  let some compiled := frame.after.env.find? target | throwThe IO.Error <| .userError s!"missing compiled theorem {target}"
  atCommand replay {frame with before, command := declaration.command} do
    let i := Parser.withProseReading (Parser.headingInterfaceAt interface (← getEnv))
    let statement ← match text with
      | .statement source => pure (← parseInDeclaration source (Parser.categoryParser `arta_heading_body 0) true).1
      | .command source => pure (← parseHeadingPrefix source).1[5]
    Parser.checkWrittenTree (match text with | .statement s | .command s => s) statement
    declarations.check statement
    forallBoundedTelescope compiled.type binderCount fun variables goal => do
      unless variables.size == binderCount && standing.size ≤ variables.size do
        throwError "the theorem's standing variables do not fit its sequent"
      let ids := (variables.extract 0 standing.size).foldl (init := {}) fun ids x => ids.insert x.fvarId!
      Parser.checkHeadingTelescope i statement (← getLCtx) goal ids

end ArtaCore.Input.ModuleReplay
