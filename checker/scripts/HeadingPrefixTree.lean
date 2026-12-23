import ArtaCli
import ArtaCore.Input.DeclarationContext

/-!
# Pre-switch parse tree helper for period migration (Tool a)

Two read-only modes (both normalize leading UTF-8 BOM and CRLF to LF before parsing while
preserving module context, matching `period_rewriter.normalize_bytes`):

1. Indexed manuscript mode:
   `lake env lean --run scripts/HeadingPrefixTree.lean MANUSCRIPT TARGET DECLARING_MODULE`
   replays `TARGET`'s declaration context via `ArtaCore.Input.Parser.theoremClosure` and parses
   the manuscript's normalized heading prefix with `ArtaCore.Input.ModuleReplay.parseHeadingPrefix`
   (including multipart `Proof of …`), emitting the heading syntax tree followed by
   `{"proofStartByte": N, "commandCount": 1}`.

2. Normalized Lean book mode (when a Lean book has BOM/CRLF or runs against an explicit `LEAN_PATH`):
   `lake env lean --run scripts/HeadingPrefixTree.lean --book FILE [--no-lake-setup]`
   elaborates `FILE`'s normalized source via `ArtaCli.elaborateWith` (preserving `FILE`'s path
   and module identity, with `Arta.cacheDisabled` set so no cache files are written), emitting
   one command tree per line followed by `{"declared": [], "commandCount": N}`.

Note: `rangeJson`/`treeJson` intentionally mirror `scripts/render/ParseTrees.lean:35-46`
unchanged; share the encoder if either schema changes before this pre-switch helper is retired.
-/

open Lean Meta Elab

private def rangeJson (stx : Syntax) : Json :=
  match stx.getPos?, stx.getTailPos? with
  | some start, some stop => Json.arr #[toJson start.byteIdx, toJson stop.byteIdx]
  | _, _ => Json.null

private partial def treeJson (stx : Syntax) : Json :=
  match stx with
  | .missing => Json.null
  | .atom _ text => Json.mkObj [("t", toJson text), ("r", rangeJson stx)]
  | .ident _ _ name _ => Json.mkObj [("i", toJson name.toString), ("r", rangeJson stx)]
  | .node _ kind args =>
    Json.mkObj [("k", toJson kind.toString), ("r", rangeJson stx), ("a", Json.arr (args.map treeJson))]

/-- Strip at most one leading UTF-8 BOM (U+FEFF) and normalize CRLF to LF (matching `normalize_bytes`). -/
private def normalizeSource (raw : String) : String :=
  let noBom := if raw.startsWith "\uFEFF" then (raw.drop 1).toString else raw
  noBom.replace "\r\n" "\n"

/-- The module that the path of `file` below the current directory spells, or `_stdin` outside it. An
imported module can have that name, so `check` asks Lake instead. It is good enough here, where there
is no Lake to ask, because this script only writes parse trees and gives no verdict. -/
private def moduleOfPath (file : System.FilePath) : IO Name := do
  let root := (← IO.FS.realPath (← IO.currentDir)).toString
  let path := ((← IO.FS.realPath file).withExtension "").toString
  match path.dropPrefix? (root ++ System.FilePath.pathSeparator.toString) with
  | some relative => return (System.FilePath.mk relative.toString).components.foldl .str .anonymous
  | none => return `_stdin

/-- Fallback package and library options matching `checker/lakefile.lean` when `lake setup-file`
cannot parse a BOM-prefixed file or when running without a local `.lake` build. -/
private def fallbackBookSetup (file : System.FilePath) : IO ArtaCli.FileSetup := do
  let modName ← moduleOfPath file
  let mut opts : Options := {}
  opts := opts.set `pp.unicode.fun true
  opts := opts.set `autoImplicit false
  opts := opts.set `relaxedAutoImplicit false
  opts := opts.set `weak.linter.mathlibStandardSet false
  if modName.getRoot == `Corpus then
    opts := opts.set `arta.justification.structural ("error" : String)
    opts := opts.set `arta.formula.proofs true
  if modName.getRoot == `ArtaCore then
    opts := opts.set `maxHeartbeats (1000000 : Nat)
  return { module := modName, options := ArtaCli.interpretedOptions opts }

private def bookSetupFor (file : System.FilePath) (noLakeSetup : Bool) : IO ArtaCli.FileSetup := do
  if noLakeSetup then
    return ← fallbackBookSetup file
  let setup ← IO.Process.output { cmd := "lake", args := #["setup-file", file.toString] }
  if setup.exitCode == 0 then
    if let .ok json := Json.parse setup.stdout then
      if let .ok (ms : ModuleSetup) := fromJson? json then
        return {
          module := if ms.name == `_unknown then `_stdin else ms.name
          options := ArtaCli.interpretedOptions ms.options.toOptions }
  fallbackBookSetup file

private unsafe def runBook (file : System.FilePath) (noLakeSetup : Bool) : IO UInt32 := do
  let raw ← IO.FS.readFile file
  let source := normalizeSource raw
  let setup ← bookSetupFor file noLakeSetup
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Arta.cacheDisabled.set true
  let (state, messages, _) ← ArtaCli.elaborateWith file setup
    (ArtaCli.processCommands false) (input? := some source)
  if messages.hasErrors then
    for message in messages.toList do
      IO.eprintln (← message.toString)
    IO.eprintln s!"HeadingPrefixTree --book: {file}: its commands did not elaborate"
    return 1
  let out ← IO.getStdout
  for command in state.commands do
    out.putStrLn (treeJson command).compress
  out.putStrLn (Json.mkObj [("declared", Json.arr #[]), ("commandCount", toJson state.commands.size)]).compress
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--book", file] =>
    return ← runBook (System.FilePath.mk file) false
  | ["--book", file, "--no-lake-setup"] =>
    return ← runBook (System.FilePath.mk file) true
  | [file, target, mod] =>
    let filePath := System.FilePath.mk file
    let targetName := target.toName
    let moduleName := mod.toName
    let raw ← IO.FS.readFile filePath
    let source := normalizeSource raw
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := moduleName }, { module := `ArtaCore.Input.DeclarationContext }] {}
    let coreCtx : Core.Context := { fileName := filePath.toString, fileMap := FileMap.ofString source }
    let coreState : Core.State := { env }
    let ((heading, proofStart), _) ←
      (Meta.MetaM.run' do
        let closure ← ArtaCore.Input.Parser.theoremClosure targetName
        closure.parsePrefix source).toIO coreCtx coreState
    let out ← IO.getStdout
    out.putStrLn (treeJson heading).compress
    out.putStrLn (Json.mkObj [("proofStartByte", toJson proofStart.byteIdx), ("commandCount", toJson (1 : Nat))]).compress
    return 0
  | _ =>
    throw <| IO.userError
      "usage: HeadingPrefixTree MANUSCRIPT TARGET DECLARING_MODULE | HeadingPrefixTree --book FILE [--no-lake-setup]"
