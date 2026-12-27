import Lean
import ArtaReader.Prerequisites
import ArtaReader.Cases

/-!
# Transcriptions

A book can restate a library's results and prove them again in ArtaReader, as an external book does
with another book. Each of its results names the library theorem it transcribes:

    @[transcribes LambdaS.EnvTy.lookup] theorem EnvTy.lookup … := by …

Lean refuses the result unless both of these hold:
- **Same statement.** Its statement is the library theorem's, up to definitional equality, so a
  transcription cannot prove a weaker result than the one it names. A book's statement may be
  universe-polymorphic where the library's is not: `Let α be a set.` binds `α : Type u_1`, and the
  library may state `{α : Type}`. It states the library's result when some instance of its
  universe parameters does, the library's left as they are, so the book's result is at least as
  general (`instantiationOf`). `arta-lean check` prints that instance unless it only renames the
  library's universes (`specializes`).
- **Earlier results only.** Its proof cites only library results that come before the
  transcribed one: earlier in its module, or in a module that module imports. This covers the
  book's results the proof uses, and theirs in turn. A proof may assume the results before it,
  but not itself or anything after it, so the book is never circular. A lemma that holds by
  definition leaves no trace in the proof term when `simp` applies it, so the validator also
  refuses a transcription whose text names a later result (`Arta.Validate.laterNamed`).

A library's `mutual` block of theorems, proved together by one recursion, is one result of the
book with parts: it names the block's theorems, each once, in the order its parts
state them, which may be the source's, not the order Lean records for the block,

    @[transcribes LambdaS.Typed.closed LambdaS.TypedAll.closed] theorem closed : (…) ∧ (…) := by …

and states their conjunction, its parts `(a)`, `(b)`, … the theorems' statements in order, up to
definitional equality as a single transcription's is, under the parameters they share:
`∀ xs, p₁ ∧ p₂` has the parts `∀ xs, p₁` and `∀ xs, p₂`. Its proof may cite only the library's
results before the block, and it transcribes each theorem of the block, once.

The theorems Lean derives are not results and are not counted: from a definition, its
equations, a constructor's injectivity, and the size of a value; from a piece of syntax, a
structure's propositional fields, which it assumes, and what `@[ext]` and `deriving` add
(`isResult`).

`transcriptions_complete L` fails unless each result of the library modules under `L` is
transcribed, once. `#transcriptions L` reports the results still to be transcribed, module by
module.
-/

namespace Arta.Transcription

open Lean Meta Elab Command

/-- `name` in full, without a private prefix: messages name the library's results and the
book's alike, so a short name could name either. -/
def nameOf (name : Name) : MessageData := m!"`{MessageData.ofName (privateToUserName name)}`"

/-- A book's result whose statement states the library's at an instance of its universe
parameters, other than a renaming of the library's: each parameter with its level there. -/
structure Instantiation where
  decl : Name
  /-- The first library result it transcribes, which names the library's statement. -/
  result : Name
  levels : List (Name × Level)
  deriving Inhabited

/-- The book's results, in this module, that state a library result at an instance of their
universe parameters (`Instantiation`). -/
initialize instantiations : SimplePersistentEnvExtension Instantiation (Array Instantiation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- Whether `levels`, an instance of a book's universe parameters, does more than rename the
universe parameters `library` of the library's statement: it sends two to one level, or one to a
level that is not a parameter, or leaves one of the library's out. -/
def specializes (library : List Name) (levels : List Level) : Bool :=
  let targets := levels.filterMap fun
    | .param name => some name
    | _ => none
  targets.length != levels.length || targets.eraseDups.length != targets.length ||
    !library.all targets.contains

/-- The library results the book's result `decl` transcribes: one, or a block's theorems. -/
def transcribedAll (decl : Name) : CoreM (Array Name) := do
  return (extension.getState (← getEnv)).foldl (init := #[]) fun found result decls =>
    if decls.contains decl then found.push result else found

/-- Whether `name`, a theorem of an imported module, is one of the library's results: a theorem
its source states and proves. Lean derives some theorems itself:
- from a definition, its equations and a constructor's injectivity, with no declaration range,
  or an internal name such as `eval.eq_1`;
- from a piece of syntax, as a structure's or a class's propositional field (`Num.matVec_length`,
  a law the class assumes), the `ext_iff` that `@[ext]` adds, or an instance a `deriving` clause
  makes. These are placed at that syntax, so their range begins at the name it selects.
A private result's name is internal only by its prefix. -/
def isResult (name : Name) : CoreM Bool := do
  let env ← getEnv
  let some (.thmInfo _) := env.find? name | return false
  if (env.getModuleIdxFor? name).isNone || env.isProjectionFn name then return false
  -- What Lean derives from a reserved name, as `f.eq_def` or `f.fun_cases_unfolding`, which ArtaReader
  -- realizes where `f` is defined.
  if isReservedName env name then return false
  let some ranges ← findDeclarationRanges? name | return false
  return ranges.range.pos != ranges.selectionRange.pos

/-- The index of the module that declares `name`, which must be imported. -/
private def moduleIndex (name : Name) : CoreM Nat := do
  let some index := (← getEnv).getModuleIdxFor? name
    | throwError "{nameOf name} is not declared in an imported module"
  return index.toNat

/-- The modules that the module `index` imports, directly or not, by index. -/
partial def importsOf (index : Nat) : CoreM (Std.HashSet Nat) := do
  let env ← getEnv
  let byName : Std.HashMap Name Nat := env.header.moduleNames.foldl (init := {}) fun map name =>
    map.insert name map.size
  let rec visit (pending : List Nat) (found : Std.HashSet Nat) : Std.HashSet Nat :=
    match pending with
    | [] => found
    | module :: rest =>
      let imported := env.header.moduleData[module]!.imports.filterMap (byName.get? ·.module)
      let fresh := imported.filter (!found.contains ·)
      visit (fresh.toList ++ rest) (fresh.foldl (·.insert ·) found)
  return visit [index] {}

/-- Where in its source a library result is declared. -/
private def declaredAt (name : Name) : CoreM Position := do
  let some ranges ← findDeclarationRanges? name
    | throwError "{nameOf name} has no position in its source"
  return ranges.range.pos

/-- Where the library proves `result`: its module, what that module imports, and where in
the module it is declared. A module's declarations are compared by their positions in its
source, the order in which the library proves them. -/
structure Place where
  result : Name
  module : Nat
  /-- The modules `result`'s module imports. -/
  imports : Std.HashSet Nat
  declared : Position

/-- The place of the library result `result`. -/
def placeOf (result : Name) : CoreM Place := do
  let module ← moduleIndex result
  return { result, module, imports := ← importsOf module, declared := ← declaredAt result }

/-- Whether the library proves its result `name` before the result at `place`. -/
def Place.precedes (place : Place) (name : Name) : CoreM Bool := do
  let module ← moduleIndex name
  if module == place.module then
    let declared ← declaredAt name
    return declared.line < place.declared.line ||
      (declared.line == place.declared.line && declared.column < place.declared.column)
  return place.imports.contains module

/-- The library result the book's result `decl` transcribes, if it is a transcription: for a
block's, the block's first theorem, which the block's place is. -/
def transcribed? (decl : Name) : CoreM (Option Name) := do
  let placed ← (← transcribedAll decl).mapM fun result => return (result, ← declaredAt result)
  let before (a b : Name × Position) : Bool :=
    a.2.line < b.2.line || (a.2.line == b.2.line && a.2.column < b.2.column)
  return (placed.foldl (init := (none : Option (Name × Position))) fun first entry =>
    match first with
    | some earliest => if before entry earliest then some entry else first
    | none => some entry).map (·.1)

/-- The library's results that `proof` uses, directly or through any declaration it reaches (audit
I5): every constant is followed, of any kind, a definition or an instance of the library as well
as a book's result, this file's or another book's, stopping only at the library's results, which
are what the order check reads, and at what neither a book nor the library declares (Lean,
Mathlib, ArtaReader and its chunks), which cannot use the library. -/
partial def libraryResultsUsed (library : Name) (proof : Expr) : MetaM NameSet := do
  let env ← getEnv
  let scope ← Prerequisites.scope
  let rec visit (pending : List Name) (seen found : NameSet) : MetaM NameSet := do
    match pending with
    | [] => return found
    | name :: rest =>
      if seen.contains name then return ← visit rest seen found
      let seen := seen.insert name
      let some info := env.find? name | return ← visit rest seen found
      let module := scope.moduleOf name
      let inFile := (env.getModuleIdxFor? name).isNone
      let modKind? := Prerequisites.verifiedLibraryKindOf env module
      let isExternalChunk := modKind? == some .externalChunk
      let inLibrary := !inFile && !isExternalChunk && library.isPrefixOf module
      if inLibrary && (← isResult name) then return ← visit rest seen (found.insert name)
      let inBook := modKind? == some .book
      if inFile || inLibrary || inBook then
        let inner := (info.value? (allowOpaque := true)).map (·.getUsedConstants.toList) |>.getD []
        let fields := match info with
          | .inductInfo i => i.ctors
          | _ => []
        return ← visit (inner ++ info.type.getUsedConstants.toList ++ fields ++ rest) seen found
      visit rest seen found
  visit proof.getUsedConstants.toList {} {}

/-- The library theorem `name` names, private or not: a private theorem's name cannot be
resolved outside its module, so it is found by its name without the private prefix. -/
def resolveResult (name : Syntax) : CoreM Name := do
  try realizeGlobalConstNoOverloadWithInfo name
  catch error =>
    let wanted := name.getId
    let env ← getEnv
    let found := env.constants.map₁.fold (init := #[]) fun found candidate _ =>
      if privateToUserName? candidate == some wanted then found.push candidate else found
    match found with
    | #[result] => return result
    | _ => throw error

/-- The root of the library `result` belongs to: the first component of its module's name. -/
def libraryOf (result : Name) : CoreM Name := do
  let env ← getEnv
  return match env.getModuleIdxFor? result with
    | some index => env.header.moduleNames[index.toNat]!.getRoot
    | none => env.mainModule.getRoot

/-- The theorems of the library's `mutual` block that `result` belongs to, in its order: `result`
alone if it was proved by itself. -/
def blockOf (result : Name) : CoreM (List Name) := do
  let some (.thmInfo info) := (← getEnv).find? result | return [result]
  return info.all

/-- Whether `type`, the book's statement, states the library's statements `stated`: one, or a
block's, its parts. -/
def statesAll (type : Expr) (stated : List Expr) : MetaM Bool := do
  if let [stated] := stated then return ← isDefEq type stated
  let some parts ← Cases.partsOf type stated.length | return false
  parts.zip stated |>.allM fun (part, wanted) => isDefEq part wanted

/-- The instance of the universe parameters of `book`, a book's theorem, at which its statement
is the library's statements `stated`, whose own universe parameters are left as they are: the
book's result is then at least as general as the library's. The levels are found by unification,
a parameter the statement does not constrain sent to `0`, and then checked with no metavariable
left. None if there is no such instance. -/
def instantiationOf (book : TheoremVal) (stated : List Expr) : MetaM (Option (List Level)) := do
  let found? ← withoutModifyingState do
    let levels ← book.levelParams.mapM fun _ => mkFreshLevelMVar
    unless ← statesAll (book.type.instantiateLevelParams book.levelParams levels) stated do
      return none
    let levels ← levels.mapM instantiateLevelMVars
    return some (levels.map fun level => level.replace fun
      | .mvar _ => some .zero
      | _ => none)
  let some levels := found? | return none
  let closed := book.type.instantiateLevelParams book.levelParams levels
  if ← withoutModifyingState (statesAll closed stated) then return some levels
  return none

/-- Whether the book's statement would state the library's `stated` if the library's universe
parameters could be instantiated too: the book's result is then less general, and refused. -/
def lessGeneral (book : TheoremVal) (stated : List Expr) : MetaM Bool := do
  let stated ← stated.mapM fun type => do
    let params := (collectLevelParams {} type).params.toList
    let levels ← params.mapM fun _ => mkFreshLevelMVar
    return type.instantiateLevelParams params levels
  let levels ← book.levelParams.mapM fun _ => mkFreshLevelMVar
  withoutModifyingState <|
    statesAll (book.type.instantiateLevelParams book.levelParams levels) stated

/-- Refuse `book`, the book's theorem `decl`, whose statement is not the statements `stated` of
the library results `results` at any instance of its universe parameters: say where it differs,
and whether it would be the library's if the library's universes were instantiated too. -/
def refuseStatement {α : Type} (decl : Name) (book : TheoremVal) (results : Array Name)
    (stated : List Expr) : MetaM α := do
  let names (all : List Name) := MessageData.joinSep (all.map nameOf) ", "
  let general := if ← lessGeneral book stated then m!"\nIt fixes a universe the library's leaves \
      free: a transcription states the library's result or a more general one." else m!""
  if let ([stated], some first) := (stated, results[0]?) then
    throwError "{nameOf decl} does not state {nameOf first}: its statement{indentExpr book.type}\nis not the library's{indentExpr stated}{general}"
  let some parts ← Cases.partsOf book.type stated.length
    | throwError "{nameOf decl} does not state the block {names results.toList}: its \
        statement{indentExpr book.type}\nis not a conjunction of {stated.length} parts, one \
        for each theorem, under the parameters they share"
  -- The parts compared with the book's universes free, the same instance for each.
  let levels ← book.levelParams.mapM fun _ => mkFreshLevelMVar
  let some free ← Cases.partsOf (book.type.instantiateLevelParams book.levelParams levels)
      stated.length
    | throwError "{nameOf decl} does not state the block {names results.toList}"
  for ((part, freePart), wanted, result, label) in (parts.zip free).zip (stated.zip
      (results.toList.zip (List.range stated.length))) do
    unless ← isDefEq freePart wanted do
      throwError "{nameOf decl} does not state the block {names results.toList}: its part \
        ({Char.ofNat ('a'.toNat + label)}){indentExpr part}\nis not {nameOf result}{indentExpr wanted}{general}"
  throwError "{nameOf decl} does not state the block {names results.toList}"

/-- Check that the book's result `decl` transcribes the library results `results`, as the
module docstring states: one result, or the theorems of a `mutual` block, each once, in any order,
the parts in the order listed. Returns `true` when the tag succeeds, and `false` when an
overlapping external chunk is detected (logging the overlap error while retaining the attempted
tagged root so `ArtaCli.check` preserves the structured `overlapping-chunk` diagnostic). -/
def checkTranscription (decl : Name) (results : Array Name) : MetaM Bool := do
  -- A private result of the book is the book's under its name without the prefix.
  unless Prerequisites.inBookNamespace (← getEnv) (privateToUserName decl) do
    throwError "a transcription is a book's result: declare {nameOf decl} in the \
      book's namespace"
  let some first := results[0]? | throwError "a transcription names the result it transcribes"
  for result in results do
    unless ← isResult result do
      throwError "{nameOf result} is not one of a library's results: a theorem that an \
        imported module's source states and proves, not one Lean derives, as a structure's \
        field or what an attribute adds"
  let names (all : List Name) := MessageData.joinSep (all.map nameOf) ", "
  if results.size > 1 then
    let block ← blockOf first
    let once := results.toList.eraseDups.length == results.size
    unless once && results.size == block.length && block.all results.contains do
      throwError "{names results.toList} are not the theorems of one library `mutual` block, each \
        once, which a result with parts transcribes: {nameOf first} is proved with {names block}"
  let some (.thmInfo info) := (← getEnv).find? decl
    | throwError "a transcription is a theorem"
  -- The library's statements as they are: its universe parameters are never instantiated.
  let stated ← results.toList.mapM fun result => return (← getConstInfo result).type
  let some levels ← instantiationOf info stated | refuseStatement decl info results stated
  if specializes (← getConstInfo first).levelParams levels then
    modifyEnv (instantiations.addEntry ·
      { decl, result := first, levels := info.levelParams.zip levels })
  let env ← getEnv
  let tagPairs := results.map (·, decl)
  let resolved := Prerequisites.tagOverlapRoots env tagPairs none
  unless resolved.unresolved.isEmpty do
    let unresolvedNames := MessageData.joinSep
      (resolved.unresolved.toList.map fun (t, _) => nameOf t) ", "
    throwError "cannot resolve transcribed target {unresolvedNames} in the loaded modules: \
      rebuild the book"
  let (verifiedLibs, _) := Prerequisites.verifiedImportedLibraries env
  let overlaps := Prerequisites.overlappingExternalChunks verifiedLibs env.mainModule resolved.roots
  if !overlaps.isEmpty then
    modifyEnv (failedOverlapTagPairs.modifyState · (· ++ tagPairs))
    for ov in overlaps do
      let root := Prerequisites.moduleText ov.libraryRoot
      logError m!"this book transcribes {nameOf first} (library root `{root}`), which overlaps \
        external chunk `{Prerequisites.moduleText ov.chunk}`: move the chunk outside `{root}.*`"
    return false
  let libRoot ← libraryOf first
  let place ← placeOf first
  let used ← libraryResultsUsed libRoot info.value
  let later ← used.toArray.filterM fun name => return !(← place.precedes name)
  unless later.isEmpty do
    let laterNames := MessageData.joinSep ((later.qsort Name.lt).toList.map fun name =>
      if results.contains name then m!"{nameOf name} itself" else m!"{nameOf name}") ", "
    let before := if results.size == 1 then nameOf first else m!"its block, {names results.toList}"
    throwError "the proof of {nameOf decl} uses {laterNames}, which the library does not \
      prove before {before}: a transcription may assume only the results before the one it \
      transcribes"
  return true

/-- `@[transcribes R]`: this result of the book transcribes the library's result `R`.
`@[transcribes R₁ R₂ …]`: it transcribes the theorems of a library `mutual` block, each once, as
one result with parts, in the order listed. -/
syntax (name := transcribes) "transcribes" (ppSpace ident)+ : attr

initialize registerBuiltinAttribute {
  name := `transcribes
  descr := "the library result that this result of the book transcribes"
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "a transcription belongs to the library's record: declare it without `scoped` \
        or `local`"
    let `(attr| transcribes $names*) := stx
      | throwError "expected `transcribes` and the theorems it transcribes"
    let results ← names.mapM resolveResult
    let ok ← (checkTranscription decl results).run'
    if ok then
      for result in results do
        modifyEnv (extension.addEntry · (result, decl))
      modifyEnv (Prerequisites.transcriptionDecls.addEntry · decl)
}

/-- The results of the library modules under `library`, in the library's order: module by
module in the order they are imported, each module's results in the order of its source. -/
def resultsOf (library : Name) : CoreM (Array (Name × Array Name)) := do
  let env ← getEnv
  let mut found := #[]
  for index in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[index]!
    unless library.isPrefixOf module do continue
    if Prerequisites.verifiedImportedLibraryAt env index == some .externalChunk then continue
    let results ← env.header.moduleData[index]!.constNames.filterM isResult
    let placed ← results.mapM fun result => return (result, ← declaredAt result)
    let ordered := placed.qsort fun (_, a) (_, b) =>
      a.line < b.line || (a.line == b.line && a.column < b.column)
    found := found.push (module, ordered.map (·.1))
  return found

/-- Each result of the library `library` with the book's results that transcribe it. -/
def coverage (library : Name) : CoreM (Array (Name × Array (Name × List Name))) := do
  let transcribed := extension.getState (← getEnv)
  return (← resultsOf library).map fun (module, results) =>
    (module, results.map fun result => (result, transcribed.getD result []))

/-- `transcriptions_complete L`: each result of the library modules under `L` is transcribed,
once. A directive, so a keyword. -/
syntax (name := transcriptionsComplete) "transcriptions_complete" ppSpace ident : command

@[command_elab transcriptionsComplete] def elabTranscriptionsComplete : CommandElab
  | stx => liftTermElabM do
    let library : Ident := ⟨stx[1]⟩
    let modules ← coverage library.getId
    if modules.isEmpty then
      throwErrorAt library "no imported module is named `{library.getId}` or below it"
    let all := modules.flatMap (·.2)
    let missing := all.filter (·.2.isEmpty)
    let twice := all.filter (·.2.length > 1)
    unless missing.isEmpty && twice.isEmpty do
      let list (entries : Array (Name × List Name)) := MessageData.joinSep
        (entries.toList.map fun (result, _) => m!"{nameOf result}") ", "
      let parts := (if missing.isEmpty then [] else
          [m!"{missing.size} of {all.size} results are not transcribed: {list missing}"]) ++
        (if twice.isEmpty then [] else [m!"transcribed more than once: {list twice}"])
      throwErrorAt library (MessageData.joinSep parts "\n")

/-- `#transcriptions L`: how many of each module's results are transcribed, and those that
are not. -/
syntax (name := transcriptionsReport) "#transcriptions" ppSpace ident : command

@[command_elab transcriptionsReport] def elabTranscriptionsReport : CommandElab
  | `(#transcriptions $library) => liftTermElabM do
    let modules ← coverage library.getId
    let lines := modules.toList.map fun (module, results) =>
      let missing := results.filter (·.2.isEmpty) |>.map (·.1)
      let rest := if missing.isEmpty then m!"" else
        m!": {MessageData.joinSep (missing.toList.map fun n => m!"{nameOf n}") ", "}"
      m!"{module}: {results.size - missing.size} of {results.size}{rest}"
    let all := modules.flatMap (·.2)
    let done := all.filter (!·.2.isEmpty) |>.size
    logInfoAt library m!"{done} of {all.size} results transcribed\n{MessageData.joinSep lines "\n"}"
  | _ => throwUnsupportedSyntax

end Arta.Transcription
