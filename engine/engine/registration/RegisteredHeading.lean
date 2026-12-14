import ArtaEngine.Core.Interface
import ArtaEngine.Modules.Interface
import ArtaReader.Export
import ArtaReader.Input
import Lean.Replay
import LeanExport.Basic
import LeanExport.Parse

/-! Registration tool for standalone Arta pages and pinned corpus reference exports. -/
open Lean ArtaEngine.Core ArtaEngine.Modules

private structure Config where
  chapter : String
  name : String
  visible : Array String
  rows : Option String := none
  deriving FromJson

private def checked {α : Type} (fuel : Nat) (act : Work α) : IO α :=
  match act.run fuel with
  | .ok (v, _) => return v
  | .refused why => throw (IO.userError why.message)
  | .unavailable why => throw (IO.userError (reprStr why))

private def readArena (path : System.FilePath) : IO (Arena .declarations) := do
  let text ← IO.FS.readFile path
  let fuel := max 1000000000 (16 * (1 + text.utf8ByteSize))
  checked fuel (Arena.read .declarations 0 text)

private def readShape {α : Type} : Except AdmissionError α → IO α
  | .ok x => pure x
  | .error (.refused e) | .error (.unavailable e) => throw (IO.userError e)

private def parse (path : System.FilePath) :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

private def nativeTheorem (file : System.FilePath) (wanted : Name) : IO TheoremVal := do
  let original ← parse file
  let some (.thmInfo t) := original.constMap[wanted]?
    | throw (IO.userError s!"missing native theorem {wanted}")
  return t

/-- Replay the same pre-theorem host for an open challenge, a native proof, or a reference
statement definition. -/
private def exportDeclaration (addition : Declaration)
    (priorPath foundationPath : System.FilePath) : IO Unit := do
  let [wanted] := addition.getTopLevelNames | throw (IO.userError "expected a single declaration")
  let pins ← readArena foundationPath
  let host ← readArena priorPath
  let fuel := max 1000000000 (16 * (1 + pins.declarations.size + host.declarations.size))
  for n in pins.declarations do
    if (← checked fuel (host.findRecord? n)).isSome then
      unless ← checked fuel (pins.sameRecord host n .exact) do
        throw (IO.userError s!"changed foundation at {n}")
  let prior ← parse priorPath
  if prior.constMap.contains wanted then
    throw (IO.userError s!"registered host already contains {wanted}")
  let foundation ← parse foundationPath
  let mut decls := prior.constMap.erase `sorryAx
  for (n, d) in foundation.constMap do
    decls := decls.insert n d
  for n in [`Quot.mk, `Quot.lift, `Quot.ind] do decls := decls.erase n
  let env ← (← mkEmptyEnvironment).toKernelEnv.replay decls
  let env ← match env.addDeclCore 0 0 addition (cancelTk? := none) with
    | .ok e => pure e
    | .error e => throw (IO.userError (← e.toMessageData {} |>.toString))
  let roots := foundation.constOrder.toList ++ (prior.constOrder.toList.erase `sorryAx) ++ [wanted]
  LeanExport.dumpEnv (.ofKernelEnv env) (some roots)

def main (args : List String) : IO Unit := do
  match args with
  | ["native-solution", targetName, prior, foundation, proof] =>
    let t ← nativeTheorem proof targetName.toName
    exportDeclaration (.thmDecl t) prior foundation
    return
  | ["reference", refName, targetName, prior, foundation, compiled] =>
    let t ← nativeTheorem compiled targetName.toName
    let ref := refName.toName
    let defn : Declaration := .defnDecl {
      name := ref
      levelParams := t.levelParams
      type := .sort .zero
      value := t.type
      hints := .abbrev
      safety := .safe
      all := [ref]
    }
    exportDeclaration defn prior foundation
    return
  | ["decl-hash", exportPath, declName] =>
    let arena ← readArena exportPath
    let fuel := max 1000000000 (16 * (1 + arena.termCount + arena.declarations.size))
    let digest ← checked fuel (arena.declHash declName.toName)
    IO.println digest.hex
    return
  | _ => pure ()
  let mode :: configPath :: manuscript :: sigPath :: rest := args
    | throw (IO.userError "expected mode, config, manuscript, and host signatures")
  let cfg : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile configPath) >>= fromJson?)
  let target := (`Corpus.Axler).str cfg.name
  let sigs ← IO.ofExcept (ArtaReader.readSignatures (← IO.FS.readBinFile sigPath))
  if sigs.contains target then
    throw (IO.userError "host signatures include the selected theorem")
  let bookRows ← match cfg.rows with
    | none => pure ShapingRows.empty
    | some path => IO.ofExcept (ShapingRows.read (← IO.FS.readFile path))
  let base : ShapingBase := {
    chapter := ⟨`Axler, cfg.chapter.toName⟩, namespaceRoot := `Corpus.Axler, publishedSource := `Axler2024,
    host := sigs, visible := Std.HashSet.ofList (cfg.visible.toList.map String.toName),
    bookRows,
    nouns := #[.ofType "ℝ or ℂ" ArtaReader.scalarChoice,
               .carrierOver "an inner product space" ArtaReader.innerClass,
               .carrierOver "a vector space" ArtaReader.vectorClass] }
  let select : IO (ChapterShape × ConstantVal) := do
    let shape ← readShape (shapeDisplayed base (← IO.FS.readBinFile manuscript))
    let selected ← IO.ofExcept (shape.select (some target))
    pure (shape, selected.record.header)
  match mode, rest with
  | "register", [dir, prior, foundation] =>
    let (shape, record) ← select
    let dir : System.FilePath := dir
    let headings := Json.arr #[Json.mkObj [("theorem", .arr (ArtaReader.nameParts record.name))],
                               Json.mkObj [("reserve", .arr (ArtaReader.nameParts shape.namespaceRoot))]]
    IO.FS.writeFile (dir / "headings.json") (headings.compress ++ "\n")
    IO.FS.writeBinFile (dir / "interface.bin") (← readShape (Encoding.interface shape))
    exportDeclaration (.axiomDecl { toConstantVal := record, isUnsafe := false }) prior foundation
  | "challenge", [prior, foundation] =>
    let (_, record) ← select
    exportDeclaration (.axiomDecl { toConstantVal := record, isUnsafe := false }) prior foundation
  | "check-interface", [registered] =>
    let (shape, _) ← select
    unless (← readShape (Encoding.interface shape)) == (← IO.FS.readBinFile registered) do
      throw (IO.userError "registered interface differs")
  | "solution", [prior, foundation, full] =>
    let (_, record) ← select
    let t ← nativeTheorem full record.name
    let value := t.value.instantiateLevelParams t.levelParams (record.levelParams.map Level.param)
    exportDeclaration (.thmDecl { toConstantVal := record, value, all := [record.name] }) prior foundation
  | _, _ => throw (IO.userError "invalid registered-heading arguments")
