import Lean.Parser.Module
import Lean.Elab.Import
import Lean.Util.Path
import ArtaSealRegistry

/-! Build-time token audit. Parse with the pinned toolchain's grammar without elaborating
any command in the inspected files. The auditor is not linked into the trusted runtime. -/

open Lean

private def forbidden (word : String) : Bool :=
  ["implemented_by", "extern", "unsafe", "withPtrEq", "sorry", "admit", "initialize",
   "builtin_initialize", "csimp", "macro", "macro_rules", "elab", "elab_rules", "syntax",
   "declare_syntax_cat", "include_str", "run_cmd", "enableInitializersExecution", "#eval",
   "axiom", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "init",
   "builtin_init"].contains word ||
  ["importModules", "readModuleData", "loadModuleData", "evalConst", "loadDynlib",
   "loadPlugin"].any (fun stem => word.startsWith stem)

private def forbiddenPart : Name → Option String
  | .anonymous => none
  | .num p _ => forbiddenPart p
  | .str p s => if forbidden s then some s else forbiddenPart p

private partial def firstForbidden : Syntax → Option String
  | .missing => none
  | .atom _ s => if forbidden s then some s else none
  | .ident _ _ n _ => forbiddenPart n
  | .node _ kind children =>
    if [strLitKind, interpolatedStrLitKind, charLitKind, ``Parser.Command.moduleDoc,
        ``Parser.Command.docComment].contains kind then none
    else if kind == ``Parser.Term.namedArgument && children[1]?.any (·.getId == `init) then
      -- In (init := e) the label names a fold argument. Its value is still code.
      firstForbidden children[3]!
    else children.findSome? firstForbidden

private def checkSource (env : Environment) (forbiddenImports : List Name) (client : Name)
    (source : System.FilePath) : IO Unit := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile source) source.toString
  let (header, start, messages) ← Parser.parseHeader ctx
  let failSeal := fun (reason : String) => throw (IO.userError s!"{source.withExtension ""}: {reason}")
  if let some word := firstForbidden header then
    throw (IO.userError s!"{source.withExtension ""}: forbidden source token {word}")
  let moduleHeader := Elab.HeaderSyntax.toModuleHeader header
  for imp in moduleHeader.imports do
    if forbiddenImports.any (·.isPrefixOf imp.module) then
      throw (IO.userError s!"{source}: forbidden import {imp.module}")
    -- Only a registered friend needs an explicit private import. Legacy modules also receive
    -- private access through ordinary imports, which must respect every registered seal.
    if (imp.importAll && !ArtaSealRegistry.friend client imp.module) ||
        (!moduleHeader.isModule && ArtaSealRegistry.forbidsPrivateImport client imp.module) then
      failSeal s!"private import of {imp.module}"
  let mut state := start
  let mut messages := messages
  repeat
    -- The pinned pure grammar does not elaborate open-private commands. Recognize the
    -- two tokens before parsing the command, including any intervening Lean comments.
    if !ArtaSealRegistry.core.isPrefixOf client then
      let peek := Parser.andthenFn (Parser.symbolFn "open") (Parser.symbolFn "private")
      let tokens := peek.run ctx {env, options := {}} (Parser.getTokenTable env)
        {Parser.mkParserState ctx.inputString with pos := state.pos}
      if tokens.errorMsg.isNone then failSeal "open private outside the sealed core"
    let (cmd, next, msgs) := Parser.parseCommand ctx {env, options := {}} state messages
    state := next
    messages := msgs
    if let some word := firstForbidden cmd then
      throw (IO.userError s!"{source.withExtension ""}: forbidden source token {word}")
    if Parser.isTerminalCommand cmd then break
  if messages.hasUnreported then
    for msg in messages.toList do IO.eprintln (← msg.toString)
    throw (IO.userError s!"failed to parse {source}")

def main (sources : List String) : IO Unit := do
  let (options, sources) := sources.span (·.startsWith "--forbid-import=")
  let forbiddenImports := options.map fun opt => (opt.dropPrefix "--forbid-import=").toString.toName
  initSearchPath (← findSysroot)
  -- Load only the installed Lean grammar. Never process the input module's imports.
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  -- The modular worker supplies forbidden imports and file paths. Its files are all
  -- outside Core. The trusted runtime supplies Lake's module name with each path.
  if !options.isEmpty then
    for file in sources do checkSource env forbiddenImports .anonymous file
    return
  let rec check : List String → IO Unit
    | [] => pure ()
    | name :: file :: rest => do
      checkSource env [] name.toName file
      check rest
    | [_] => throw (IO.userError "expected module and source path")
  check sources
