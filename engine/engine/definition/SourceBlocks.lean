import DefinitionPrint

/-! # Transitive source-block extraction for Definition pages

Walk the dependency closure of a page's `roots` inside selected `owners` namespaces and quote the
exact source commands (rather than delaborated expressions) into `DefinitionPrint.Block` entries.

**Complete coverage verification (`covered`).** After quoting every top-level declaration and
instance reached from `roots`, `declarationBlocks` checks that every reached constant (including
local `where` helpers, deriving instances, constructors, projections, matchers, and auxiliary
recursors) either appears inside a printed source command or maps back to an already-printed owner;
an uncovered dependency fails documentation generation immediately.

**Parts.** `codeLines` formats TeX code blocks with breakable spaces; `SourceExcerpt`, `excerpt?`,
`covered`, and `declarationBlocks` compute and verify the dependency-closed source excerpts.
-/
namespace DefinitionPrint
open Lean Meta

/-- Keep the spaces between words breakable, including in long signatures. -/
def codeLines (s : String) (lead : String := "") : String :=
  "\\begin{flushleft}\n" ++ "\n".intercalate ((s.splitOn "\n").zipIdx.map fun (line, i) =>
    let trimmed := line.trimAsciiStart.toString
    if trimmed.isEmpty then "\\smallskip" else
      "\\noindent " ++ (if i == 0 then lead else "") ++ (if line.length == trimmed.length then "" else
        "\\hspace*{" ++ toString (line.length - trimmed.length) ++ "ex}") ++
      " ".intercalate ((trimmed.splitOn " ").map fun word =>
        if word.isEmpty then "\\hspace*{.53em}" else code word) ++ "\\par") ++ "\n\\end{flushleft}"

private def idPart (s : String) : String := String.join <| s.toList.map fun c =>
  if c.isAlphanum && c.toNat < 128 then String.singleton c
  else "-" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "-"

private def blockId (page : String) (name : Name) : String :=
  page ++ "/declaration/" ++ "/".intercalate
    (((privateToUserName name).toString.splitOn ".").map idPart)

private def referenced (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ match info with
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray
    | .axiomInfo _ | .thmInfo _ | .quotInfo _ => #[]

/-- Extracted source text and range metadata for one top-level declaration or instance. -/
structure SourceExcerpt where
  name : Name
  mod : Name
  line : Nat
  startPos : Position
  endPos : Position
  body : String

private def excerpt? (file : FileMap) (mod : Name) (info : ConstantInfo) : MetaM (Option SourceExcerpt) := do
  let n := info.name
  let env ← getEnv
  if info.isCtor || env.isProjectionFn n || isAuxRecursor env n || isMatcherCore env n then return none
  let some ranges ← findDeclarationRangesCore? n | return none
  let token := sourceSlice file ranges.selectionRange
  let user := (privateToUserName n).toString
  let start := ranges.selectionRange.pos
  -- Lean selects the name of a written declaration, or the keyword of an
  -- anonymous instance. A local where helper starts at its name and belongs
  -- to the enclosing equation. A deriving handler selects the class token.
  let named := (user == token || user.endsWith ("." ++ token)) && ranges.range.pos.lt start
  let instanceHeader := token == "instance" && isInstanceCore env n
  unless named || instanceHeader do return none
  let (beginPos, endPos) ← quotedRange file ranges info.isTheorem
  let body ← if info.isTheorem then
      pure <| token ++ " : " ++ (← ppExpr info.type).pretty 78
    else pure <| String.Pos.Raw.extract file.source (file.ofPosition beginPos) (file.ofPosition endPos)
  return some ⟨n, mod, start.line, beginPos, endPos, body⟩

/-- Account for a reached name independently of the header recognizer. A
written helper or deriving clause must lie inside a printed command from the
same module. Compiler-generated members can instead lead back to their owner. -/
private partial def covered (output : Array SourceExcerpt) (mod n : Name) : MetaM Bool := do
  if output.any (fun d => d.mod == mod && d.name == n) then return true
  let env ← getEnv
  let some info := env.find? n | return false
  if let some p := env.getProjectionFnInfo? n then return ← covered output mod p.ctorName
  if let .ctorInfo c := info then return ← covered output mod c.induct
  if let .recInfo r := info then return ← r.all.allM (covered output mod)
  if let some i := isCtorIdxCore? env n then return ← covered output mod i.name
  if let some rs ← findDeclarationRangesCore? n then
    return output.any fun d => d.mod == mod && !rs.range.pos.lt d.startPos && !d.endPos.lt rs.range.endPos
  let .str parent suffix := n | return false
  let owner := if env.contains parent then parent else privateToUserName parent
  unless env.contains owner do return false
  unless isMatcherCore env n || isAuxRecursor env n || isSparseCasesOn env n ||
      (Name.mkSimple suffix).isInternalDetail || isAuxRecursor env owner || isInstanceCore env owner do
    return false
  return (← findModuleOf? owner) == some mod && (← covered output mod owner)

/-- Follow both types and implementations within the selected owners. All the
fields of a structure and the alternatives of an inductive belong to its one
introducing declaration. The bodies of theorems do not define decisions. -/
def declarationBlocks (page : String) (owners roots : List Name) : MetaM (List Block) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut files : NameMap FileMap := {}
  let mut output : Array SourceExcerpt := #[]
  let mut reached : Array (Name × Name × List Name) := #[]
  let mut pending := roots.map (fun n => (n, []))
  while let (n, parents) :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some mod ← findModuleOf? n | continue
    unless owners.any (·.isPrefixOf mod) do continue
    reached := reached.push (mod, n, parents)
    let info ← getConstInfo n
    let mut dependencies := referenced info
    if let some p := env.getProjectionFnInfo? n then dependencies := dependencies.push p.ctorName
    pending := dependencies.toList.map (fun dep => (dep, n :: parents)) ++ pending
    let file ← match files.find? mod with
      | some f => pure f
      | none => do
        let path := mod.toString.replace "." "/" ++ ".lean"
        pure <| FileMap.ofString (← IO.FS.readFile path)
    files := files.insert mod file
    if let some d ← excerpt? file mod info then output := output.push d
  for (mod, n, parents) in reached do
    unless ← covered output mod n do
      let path := " → ".intercalate ((n :: parents).reverse.map toString)
      throwError "{page}: no printed source for {n} in {mod} (reached by {path})"
  for n in roots do
    unless output.any (·.name == n) do throwError "{page}: no source declaration for root {n}"
  let sorted := output.toList.mergeSort fun a b =>
    if a.mod == b.mod then a.line ≤ b.line else Name.lt a.mod b.mod
  let sorted := roots.filterMap (fun n => sorted.find? (·.name == n)) ++
    sorted.filter (fun d => !roots.contains d.name)
  return sorted.map fun d =>
    ⟨blockId page d.name, (privateToUserName d.name).getString!, [d.name], codeLines d.body⟩

end DefinitionPrint
