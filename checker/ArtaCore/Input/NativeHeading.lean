import ArtaCore.Input.CommandProvenance
import ArtaCore.Input.SectionOrigins
import ArtaCore.Input.HeadingProtocol

/-! Queries available in a native theorem's declaring module, even if that
module imports Lean alone and has no Arta statement grammar. -/
namespace ArtaCore.Input.ModuleReplay
open Lean Elab
open scoped HeadingWire

def Replay.declaringFrame (replay : Replay) (target : Name) (readers : NameSet) :
    HeadingReaderM CommandSnapshot := do
  let declaration ← replay.theoremCommand target
  let some frame := replay.commands[declaration.index]? | throwThe IO.Error <| .userError s!"missing declaration of {target}"
  let before ← replay.declarationState declaration
  HeadingOwners.check readers before.env declaration.command
  return {frame with before, command := declaration.command}

/-- For imports supplied by the toolchain, inspect the files that the native
loader actually mapped. All other trusted names are supplied by the separate
release membership check. -/
def Replay.withToolchainModules (replay : Replay) (setup : ModuleSetup) (verified : NameSet) : IO NameSet := do
  let some first := replay.commands[0]? | throw <| IO.userError "a replay has no command states"
  let header := first.before.env.header
  let files := header.regions.filterMap fun r =>
    if r.filePath.extension == some "olean" then some r.filePath else none
  unless files.size == header.moduleNames.size do throw <| IO.userError "cannot identify the loaded module files"
  let root ← IO.FS.realPath (← getLibDir (← findSysroot))
  let mut readers := verified
  for name in header.moduleNames, file in files do
    if !setup.importArts.contains name && (← IO.FS.realPath file) == modToFilePath root name "olean" then
      readers := readers.insert name
  return readers

def readName (replay : Replay) (frame : CommandSnapshot) (query : NameReading) : HeadingReaderM Json := do
  let scope := frame.before.scopes.head!
  match query with
  | .declaration name => return toJson (frame.before.env.contains name)
  | .boolOption name => return toJson (scope.opts.getBool name)
  | .sectionVariableCount => return toJson scope.varDecls.size
  | .termKinds source =>
    let stx ← parse source
    let mut kinds := #[]
    for node in stx.topDown do kinds := kinds.push (headingNameJson node.getKind)
    return .arr kinds
  | .nameOfType spelling ty =>
    -- A name can also be a single-token notation in this scope. Its spelling
    -- consists entirely of identifier components; the query takes no term.
    let text ← identifierText spelling
    try
      let stx ← parse text
      atCommand replay frame do
        let _ ← Term.elabTermEnsuringType stx (mkConst ty)
        Term.synthesizeSyntheticMVarsNoPostponing
        return toJson true
    catch _ : IO.Error => return toJson false
  | .nameApplication spelling =>
    let stx ← parse (← identifierText spelling)
    atCommand replay frame do
      let value ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      let some head := value.getAppFn.constName? | throwError "the identifier does not denote a constant"
      let some arguments := value.getAppArgs.mapM Expr.constName?
        | throwError "the identifier's application has an argument that is not a named constant"
      return toJson (head, arguments)
where
  identifierText (spelling : Name) : IO String := do
    unless !spelling.isAnonymous && spelling.components.all (fun part => match part with
      | .str _ word => match word.toList with
        | c :: cs => isIdFirst c && cs.all isIdRest
        | [] => false
      | _ => false) do throw <| IO.userError "expected an identifier in the declaring scope"
    return spelling.toString
  parse (source : String) : IO Syntax := do
    let scope := frame.before.scopes.head!
    let env := frame.before.env
    let input := Parser.mkInputContext source "<heading name>"
    let context : Parser.ParserModuleContext := {
      env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let p := Parser.andthenFn Parser.whitespace (Parser.categoryParser `term 0).fn
    let parsed := p.run input context (Parser.getTokenTable env) (Parser.mkParserState input.inputString)
    unless parsed.allErrors.isEmpty && input.atEnd parsed.pos do throw <| IO.userError (parsed.toErrorMsg input)
    return parsed.stxStack.back

end ArtaCore.Input.ModuleReplay
