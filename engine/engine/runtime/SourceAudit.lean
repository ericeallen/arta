import Lean.Parser.Module
import Lean.Elab.Import
import Lean.Util.Path
import ArtaSealRegistry

/-! # Build-time declarative source audit

Parse trusted source files with Lean's pure installed grammar (without elaborating commands or
loading imports) before compilation and caching in `engine/runtime/objects.py`. `checkSource`
rejects the metaprogramming, FFI, initialization, dynamic-loading, and axiom tokens/stems listed in
`forbidden` and all `#` commands and `run_` atoms, enforces optional `--forbid-import=<Prefix>` flags,
and checks `ArtaSealRegistry`
(`import all` restricted to friends, legacy non-`module` seal checks, and no `open private` outside
`ArtaEngine.Core`). -/

open Lean

/-- True for any reserved escape-hatch, metaprogramming, FFI, or dynamic-loading token/stem. -/
private def forbidden (word : String) : Bool :=
  ["implemented_by", "extern", "unsafe", "withPtrEq", "sorry", "admit", "initialize",
   "builtin_initialize", "csimp", "macro", "macro_rules", "elab", "elab_rules", "syntax",
   "declare_syntax_cat", "include_str", "enableInitializersExecution",
   "axiom", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "init",
   "builtin_init"].contains word ||
  ["importModules", "readModuleData", "loadModuleData", "evalConst", "loadDynlib",
   "loadPlugin"].any (fun stem => word.startsWith stem)

private def forbiddenPart : Name → Option String
  | .anonymous => none
  | .num p _ => forbiddenPart p
  | .str p s => if forbidden s then some s else forbiddenPart p

/-- Recursively scan parsed `Syntax` for any `forbidden` atom or identifier component, skipping
string/char literals and doc comments, and checking only the value inside `(init := e)`. -/
private partial def firstForbidden (commands : Parser.SyntaxNodeKindSet) (parent : SyntaxNodeKind) :
    Syntax → Option String
  | .missing => none
  | .atom _ s =>
    -- run_tac is a tactic. Only # needs a command parent to distinguish it from #[…] and #v[…].
    if forbidden s || s.startsWith "run_" || (s.startsWith "#" && commands.contains parent) then
      some s
    else none
  | .ident _ _ n _ => forbiddenPart n
  | .node _ kind children =>
    if [strLitKind, interpolatedStrLitKind, charLitKind, ``Parser.Command.moduleDoc,
        ``Parser.Command.docComment].contains kind then none
    else if kind == ``Parser.Term.namedArgument && children[1]?.any (·.getId == `init) then
      -- In (init := e) the label names a fold argument. Its value is still code.
      firstForbidden commands kind children[3]!
    else children.findSome? (firstForbidden commands kind)

/-- Parse and audit one source file's header, imports, seal rules, and every top-level command. -/
private def checkSource (env : Environment) (forbiddenImports : List Name) (client : Name)
    (source : System.FilePath) : IO Unit := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile source) source.toString
  let (header, start, messages) ← Parser.parseHeader ctx
  let failSeal := fun (reason : String) => throw (IO.userError s!"{source.withExtension ""}: {reason}")
  let some commands := Parser.getParserCategory? env `command
    | throw (IO.userError "missing Lean command grammar")
  let scan := firstForbidden commands.kinds .anonymous
  if let some word := scan header then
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
    if let some word := scan cmd then
      throw (IO.userError s!"{source.withExtension ""}: forbidden source token {word}")
    if Parser.isTerminalCommand cmd then break
  if messages.hasUnreported then
    for msg in messages.toList do IO.eprintln (← msg.toString)
    throw (IO.userError s!"failed to parse {source}")

/-- CLI entry point: accept either `--forbid-import=P … FILE …` or alternating `MODULE FILE …`. -/
def main (sources : List String) : IO Unit := do
  let (options, sources) := sources.span (·.startsWith "--forbid-import=")
  if sources.isEmpty then throw (IO.userError "expected at least one source file")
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
