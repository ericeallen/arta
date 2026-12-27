import ArtaCore.Input.NativeHeading
import ArtaCore.Input.HeadingFormulas
import ArtaCore.Input.HeadingLayouts

/-! Read a theorem heading with the grammar installed in its own chapter. -/
namespace ArtaCore.Input.ModuleReplay
open Lean Elab Term Meta

/-- What the messages about a heading call its text. -/
private def headingFile : String := "<Arta heading>"

/-- The scope of the declaration, which has the categories and tokens visible there. -/
private def declarationScope : TermElabM Parser.ParserModuleContext := do
  return {
    env := ← getEnv
    options := ← getOptions
    currNamespace := ← getCurrNamespace
    openDecls := ← getOpenDecls }

/-- The category and token table visible at the declaration. A complete book
command starts with the result prefix and keeps the proof for the caller. -/
private def parseInDeclaration (source : String) (grammar : Lean.Parser.Parser) (complete : Bool) :
    TermElabM (Syntax × String.Pos.Raw) := do
  let input := Parser.mkInputContext source headingFile
  let context ← declarationScope
  let parser := Parser.andthenFn Parser.whitespace grammar.fn
  let parsed := parser.run input context (Parser.getTokenTable context.env) (Parser.mkParserState input.inputString)
  unless parsed.allErrors.isEmpty do throwError "heading parse: {parsed.toErrorMsg input}"
  unless !complete || input.atEnd parsed.pos do
    throwError "heading parse: {(parsed.mkError "end of input").toErrorMsg input}"
  return (parsed.stxStack.back, parsed.pos)

/-- The theorem prefix and its statement. -/
private def headingPrefix : Lean.Parser.Parser :=
  Parser.node ``Arta.Theorems.resultHeading <| Arta.Theorems.withLineIndent
    (Arta.Theorems.resultPrefix >> Arta.Theorems.headingBody)

/-- The statement and theorem prefix are parsed together, with the real
source columns. The native parse position starts the proof, including a
multipart proof whose first words are `Proof of`. -/
def parseHeadingPrefix (source : String) : TermElabM (Syntax × String.Pos.Raw) :=
  parseInDeclaration source headingPrefix false

open Arta.PeriodConversion in
/-- Take the periods of Arta v0.4.1 out of the heading of the manuscript `source`, and check what is left
as any heading. A heading ends where the next sentence does not read, and the periods after that place
would stay. So only a proof or nothing may follow. -/
def convertHeading (source : String) (declarations : HeadingLayouts) : TermElabM HeadingConversion := do
  let scope ← declarationScope
  let read := readingOf headingPrefix.fn (inSentences scope) headingFile 0
  match Draft.clean { text := source } read 0 (grammarIsKnown := true) with
  | .error fault => return .stopped fault
  | .ok draft =>
    let (heading, proof) ← parseHeadingPrefix draft.text
    let input := Parser.mkInputContext draft.text headingFile
    let opener := (Parser.nonReservedSymbolFn "Proof").run input scope (Parser.getTokenTable scope.env)
      { cache := Parser.initCacheForInput draft.text, pos := proof }
    unless input.atEnd proof || !opener.hasError do
      return .stopped {
        byte := draft.given proof.byteIdx
        message := "the heading ends here, and `Proof` or the end of the file has to follow it" }
    let mut faults := #[]
    for check in [Parser.checkWrittenTree draft.text heading[5], declarations.check heading[5]] do
      try withRef heading[5] check
      catch error =>
        let byte := (error.getRef.getPos?.getD 0).byteIdx
        faults := faults.push { byte := draft.given byte, message := ← error.toMessageData.toString }
    return .converted draft.text draft.deletions faults proof.byteIdx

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
      | .statement source => pure (← parseInDeclaration source Arta.Theorems.headingBody true).1
      | .command source => pure (← parseHeadingPrefix source).1[5]
    Parser.checkWrittenTree (match text with | .statement s | .command s => s) statement
    declarations.check statement
    -- A clause that the reviewed theorem does not have says what nothing has checked.
    let cited := (Arta.Preamble.citedConventions? statement[1]).elim #[] (·.2)
    let reviewed := Arta.Junk.citedConventions frame.after.env target
    unless cited == reviewed do
      throwErrorAt statement[1] "the statement cites {listed cited}, and the reviewed theorem \
        cites {listed reviewed}"
    forallBoundedTelescope compiled.type binderCount fun variables goal => do
      unless variables.size == binderCount && standing.size ≤ variables.size do
        throwError "the theorem's standing variables do not fit its sequent"
      let ids := (variables.extract 0 standing.size).foldl (init := {}) fun ids x => ids.insert x.fvarId!
      Parser.checkHeadingTelescope i statement (← getLCtx) goal ids
where
  listed (conventions : Array String) : String :=
    if conventions.isEmpty then "no convention" else " and ".intercalate conventions.toList

end ArtaCore.Input.ModuleReplay
