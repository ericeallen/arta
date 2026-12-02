import Lean

/-! Compare a frontend replay with the module the compiler wrote. Extension
entries are heterogeneous, but Lean's olean serializer handles all their types. -/
namespace ArtaCore.Input.ModuleExports
open Lean

private def mismatch {α : Type} (mod : Name) (difference : String) : IO α :=
  throw <| IO.userError s!"heading closure: the replay does not reproduce the compiled module {mod}: {difference}"

private def equalUpToHygienicBinderRenaming : Option Expr → Option Expr → Bool
  | some a, some b => a.equal b || ((canonical a).run' {}).equal ((canonical b).run' {})
  | none, none => true
  | _, _ => false
where
  /- Number distinct generated binder names by first occurrence. Two values get
  the same numbering exactly when their renaming is one-to-one in both
  directions. Canonical names also have macro scopes, so they can never coincide
  with a user-written name. Bound occurrences keep their de Bruijn indices. -/
  binder (n : Name) : StateM (Std.HashMap Name Nat) Name := do
    unless n.hasMacroScopes do return n
    let numbers ← get
    if let some i := numbers[n]? then return addMacroScope `Arta `binder i
    let i := numbers.size
    set (numbers.insert n i)
    return addMacroScope `Arta `binder i
  canonical : Expr → StateM (Std.HashMap Name Nat) Expr
    | .lam n t e bi => return .lam (← binder n) (← canonical t) (← canonical e) bi
    | .forallE n t e bi => return .forallE (← binder n) (← canonical t) (← canonical e) bi
    | .letE n t v e nd => return .letE (← binder n) (← canonical t) (← canonical v) (← canonical e) nd
    | .app f a => return .app (← canonical f) (← canonical a)
    | .proj n i e => return .proj n i (← canonical e)
    | .mdata m e => return .mdata m (← canonical e)
    | e => pure e

/-- Check the serialized fields of each declaration separately from its value. -/
private def withoutValue : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo {v with value := .bvar 0}
  | .thmInfo v => .thmInfo {v with value := .bvar 0}
  | .opaqueInfo v => .opaqueInfo {v with value := .bvar 0}
  | other => other

/-- The compiler's serializer uses the module name to choose its base address.
Give both entries the same name and canonical sharing when comparing their bytes. -/
private def dataBytes (mod : Name) (data : ModuleData) : IO ByteArray :=
  IO.FS.withTempFile fun _ path => do
    saveModuleData path mod (ShareCommon.shareCommon data)
    IO.FS.readBinFile path

private def entryBytes (mod ext : Name) (entries : Array EnvExtensionEntry) : IO ByteArray :=
  dataBytes mod {(default : ModuleData) with entries := #[(ext, entries)]}

def compareData (mod : Name) (compiled replayed : ModuleData) : IO Unit := do
  unless compiled.isModule == replayed.isModule && compiled.imports == replayed.imports do
    mismatch mod "module header"
  let actual := replayed.constants.foldl (fun cs c => cs.insert c.name c) (mkNameMap ConstantInfo)
  for original in compiled.constants do
    let some next := actual.find? original.name | mismatch mod s!"missing constant {original.name}"
    unless original.levelParams == next.levelParams && original.type.equal next.type do
      mismatch mod s!"type of {original.name}"
    unless equalUpToHygienicBinderRenaming (original.value? true) (next.value? true) do
      mismatch mod s!"value of {original.name}"
    unless (← dataBytes mod {(default : ModuleData) with constants := #[withoutValue original]}) ==
        (← dataBytes mod {(default : ModuleData) with constants := #[withoutValue next]}) do
      mismatch mod s!"declaration of {original.name}"
  if compiled.constants.size != replayed.constants.size then
    let names := compiled.constNames.foldl (·.insert ·) ({} : NameSet)
    let extra := replayed.constNames.find? (!names.contains ·)
    mismatch mod s!"additional constant {extra.getD .anonymous}"
  unless compiled.constNames == replayed.constNames do mismatch mod "declaration names"
  unless compiled.extraConstNames == replayed.extraConstNames do mismatch mod "generated constant names"
  let extensions := replayed.entries.foldl (fun es (name, entries) => es.insert name entries)
    (mkNameMap (Array EnvExtensionEntry))
  for (name, entries) in compiled.entries do
    let some next := extensions.find? name | mismatch mod s!"missing extension {name}"
    unless entries.size == next.size do mismatch mod s!"number of entries for extension {name}"
    unless (← entryBytes mod name entries) == (← entryBytes mod name next) do
      for ((left, right), index) in (entries.zip next).zipIdx do
        unless (← entryBytes mod name #[left]) == (← entryBytes mod name #[right]) do
          mismatch mod s!"extension {name}, entry {index}"
      mismatch mod s!"extension {name}"
  if compiled.entries.size != replayed.entries.size then
    let names := compiled.entries.foldl (fun ns p => ns.insert p.1) ({} : NameSet)
    let extra := replayed.entries.find? fun (name, _) => !names.contains name
    mismatch mod s!"additional extension {extra.map Prod.fst |>.getD .anonymous}"

/-- Comparing the complete files normally proves equality in one pass. On a
difference, inspect all olean parts together so cross-part references remain valid. -/
def verify (env : Environment) (original : System.FilePath) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let output := dir / "replay.olean"
    writeModule env output (writeIR := false)
    let levels : Array OLeanLevel := if env.header.isModule then #[.exported, .server, .private] else #[.exported]
    let originals := levels.map (·.adjustFileName original)
    let copies := levels.map (·.adjustFileName output)
    if ← (originals.zip copies).allM fun (a, b) => do
        return (← IO.FS.readBinFile a) == (← IO.FS.readBinFile b) then return
    let compiled ← readModuleDataParts originals
    let replayed ← readModuleDataParts copies
    for (a, b) in compiled.zip replayed do compareData env.mainModule a.1 b.1

end ArtaCore.Input.ModuleExports
