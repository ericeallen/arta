import Lean
import ArtaReader.Cited
import ArtaReader.Modes

/-!
# Books and chunks

A book defines its own notions; ArtaReader is decoupled from Mathlib (the specification, §11). A book
declares itself, in its namespace, which then holds its results:

    namespace Axler
    arta_book

and a module of the Almanac declares itself a chunk, `arta_chunk`. Each is recorded
(`libraries`, a persistent extension), so that what a book may use can be decided by what its
module imports.

**Who may extend the check.** Only the Almanac's chunks and ArtaReader's own modules
register what a book's check accepts: closers, theories and their procedures, plumbing, rule sets
(§4.4). A chunk is a module under `ArtaReader.Almanac` that says `arta_chunk`; ArtaReader's own modules are
those the module `ArtaReader` imports, so that a module merely named `Arta.…` extends nothing
(trust-fixes channel 4).

**Transcription** (audit D3). `arta_book transcribing L` names a library `L` the book proves
again; `L` may be neither Mathlib, ArtaReader, nor a library that contains the book, and its results are admitted
only in the proofs of the book's `@[transcribes]` results (`ArtaReader.Transcription`).
-/

namespace Arta.Prerequisites

open Lean Meta Elab Command

/-- A module's name as messages and reports write it. Lean's own `toString` prints two modules alike
when a component holds a dot and another is inaccessible, and drops the marks of a root such as
`«#Chapter»`. This text keeps every mark, so `String.toName` reads it back unless a component
holds a closing guillemet. -/
def moduleText (module : Name) : String := module.toStringWithSep "." true

/-- What a recorded module is: a ArtaReader book, a shipped chunk of the Almanac, or an
external project-owned chunk (`arta_chunk external`). -/
inductive LibraryKind where
  | book
  | chunk
  | externalChunk
  deriving Inhabited, BEq, Repr

/-- What a file writes to say that it is one. -/
def LibraryKind.command : LibraryKind → String
  | .book => "arta_book"
  | .chunk => "arta_chunk"
  | .externalChunk => "arta_chunk external"

/-- Whether `kind` is any kind of chunk (shipped Almanac or external project chunk). -/
def LibraryKind.isChunk : LibraryKind → Bool
  | .chunk | .externalChunk => true
  | .book => false

/-- The modules recorded as ArtaReader books or Almanac chunks, imported and this one. -/
initialize libraries : SimplePersistentEnvExtension (Name × LibraryKind) (NameMap LibraryKind) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (module, kind) => map.insert module kind
    addImportedFn := fun modules => modules.foldl (init := {}) fun map entries =>
      entries.foldl (fun map (module, kind) => map.insert module kind) map
  }

/-- The libraries each recorded book transcribes, by the book's module (`arta_book
transcribing L`), so that a check of an imported module knows them too. -/
initialize transcribedLibraries : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (module, library) =>
      map.insert module ((map.getD module #[]).push library)
    addImportedFn := fun modules => modules.foldl (init := {}) fun map entries =>
      entries.foldl (fun map (module, library) =>
        map.insert module ((map.getD module #[]).push library)) map
  }

/-- What each module declared above its first `arta_book`: its setup. A theorem there is no
result of the book (D2(a)), so no proof may cite it, in that module or in one that imports it
(`ArtaReader.Prerequisites`, `Reason.setup`): a Lean helper cannot sit above the line. -/
initialize setupDeclarations : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun modules =>
      modules.foldl (fun set names => names.foldl NameSet.insert set) {}
  }

/-- One declaration about the book whose namespace this is. -/
inductive Entry where
  /-- The namespace `book` holds the book's own results. -/
  | book (book : Name)
  /-- The book transcribes the library whose modules are named `library` or below it. -/
  | transcribes (library : Name)
  deriving Inhabited

/-- The books in scope. -/
structure State where
  books : Array Name := #[]
  transcribed : Array Name := #[]
  deriving Inhabited

/-- `state` with `entry` declared. -/
def State.declare (state : State) : Entry → State
  | .book book =>
    if state.books.contains book then state else { state with books := state.books.push book }
  | .transcribes library =>
    if state.transcribed.contains library then state
    else { state with transcribed := state.transcribed.push library }

initialize extension : SimpleScopedEnvExtension Entry State ←
  registerSimpleScopedEnvExtension { addEntry := State.declare, initial := {} }

/-- What `env`'s own module is recorded as, read strictly from the current module's own
local `libraries` entries (never from an imported module claiming the same name). -/
def libraryKindOf (env : Environment) : Option LibraryKind :=
  (libraries.getEntries env).findSome? fun (m, kind) =>
    if m == env.mainModule then some kind else none

/-- Declare the module a ArtaReader book or chunk, whose results the current namespace holds. -/
def declareLibrary (kind : LibraryKind) (transcribed : Array Name := #[]) : CommandElabM Unit := do
  let book ← getCurrNamespace
  if book.isAnonymous then
    throwError "declare an ArtaReader book in its namespace, which holds its results: \
      `namespace Book` and then `arta_book`"
  let module := (← getEnv).mainModule
  -- Kind-lock: a module cannot mix `arta_book`, `arta_chunk`, and `arta_chunk external`.
  let env ← getEnv
  if let some existing := libraryKindOf env then
    if existing != kind then
      throwError "this file says both `{existing.command}` and `{kind.command}`. Keep only one of them"
  -- What the module declared above its first `arta_book` is its setup (`setupDeclarations`). A
  -- second book of the module keeps the first's results.
  if kind == .book && (libraryKindOf env).isNone then
    for (name, _) in env.constants.map₂.toList do
      modifyEnv (setupDeclarations.addEntry · name)
  modifyEnv (libraries.addEntry · (module, kind))
  for library in transcribed do
    modifyEnv (transcribedLibraries.addEntry · (module, library))
  for entry in (Entry.book book :: transcribed.toList.map .transcribes) do
    extension.add entry .scoped

/-- `arta_book`: this module is a ArtaReader book, and the current namespace holds its results.
Inside it a proof may use only what the book's imports provide (`ArtaReader.Prerequisites`); a
module that imports this one may use its results. `arta_book source Axler2024` declares the
source key of the work the book transcribes, so that a citation `(cited: Axler2024, …)` in the book
cites the book itself, a forward reference that the book must discharge (`arta-lean dev citations`).
`arta_book transcribing L` names a library `L` that the book proves again: its results are
admitted in the proofs of the book's `@[transcribes]` results, and nowhere else
(`ArtaReader.Transcription`). A library's name on a later line is indented, so that the command
that follows, as `Theorem`, a word and no keyword, is never read as one. -/
syntax (name := artaBook) withPosition("arta_book" (ppSpace &"source" ppSpace colGt ident)?
  (ppSpace &"transcribing" (ppSpace colGt ident)+)?) : command

/-- `arta_chunk`: this module is a shipped chunk of the Almanac, a ArtaReader book whose results
every book that imports it may use. Its adaptor proofs may cite Mathlib; importing books must
cite the chunk's results instead. Only a module strictly under `ArtaReader.Almanac` is a shipped
chunk (§4.4). -/
syntax (name := artaChunk) "arta_chunk" : command

/-- `arta_chunk external`: this module is an external project-owned chunk outside
`reservedExternalRoots`. Books importing it must be checked with explicit consent (`v0.4.3`). -/
syntax (name := artaChunkExternal) "arta_chunk " &"external" : command

/-- Why `library` cannot be transcribed by a book in the module `module`, if it cannot: Mathlib
and ArtaReader are not libraries a book proves again, and neither is a library that contains the
book itself, as `Corpus` contains `Corpus.Semantics.Corr`, whose results would include the
book's own and its fellow books' (audit I4). -/
def transcriptionRefusal (module library : Name) : Option String :=
  if library.getRoot == `Mathlib then
    some s!"a book does not transcribe Mathlib: `transcribing {library}` would admit Mathlib's \
      results in the book's proofs. Cite the Almanac's chunks, or state what the proof \
      needs as a cited result"
  else if library.getRoot == `ArtaReader then
    some s!"a book does not transcribe ArtaReader: `{library}` holds ArtaReader's own rules and \
      the Almanac, which a book imports"
  else if library.isPrefixOf module then
    some s!"a book does not transcribe a library that contains it: `{module}` is under \
      `{library}`. A book imports its fellow books' results; it transcribes another library"
  else none


/-- Module roots reserved for Arta, Lean, Mathlib, their dependencies, citations, and
unnamed files: an external chunk (`arta_chunk external`) may never declare itself under
any of these roots. -/
def reservedExternalRoots : List Name :=
  [`ArtaReader, `ArtaCore, `ArtaCli, `ArtaMain, `ArtaHeadingFixtures,
   `Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq,
   `ProofWidgets, `Plausible, `ImportGraph, `Lake, `Cited, `_stdin]

/-- Whether `module` may declare itself a shipped chunk of the Almanac: strictly under
`ArtaReader.Almanac`. -/
def mayBeShippedChunk (module : Name) : Bool :=
  module != `ArtaReader.Almanac && (`ArtaReader.Almanac).isPrefixOf module

/-- Whether `module` may declare itself an external chunk: non-anonymous and outside
`reservedExternalRoots`. -/
def mayBeExternalChunk (module : Name) : Bool :=
  !module.isAnonymous && !reservedExternalRoots.contains module.getRoot

/-- Provenance classification of an imported `ArtaReader`, Almanac, or chunk module. -/
inductive ChunkOrigin where
  | shipped (olean : System.FilePath)
  | artaCore (olean : System.FilePath)
  | external (olean : System.FilePath)
  | forgedAlmanac (olean? : Option System.FilePath)
  | forgedArtaCore (olean? : Option System.FilePath)
  | forbiddenExternalRoot (module : Name)
  | forgedModuleIdentity (claimed : Name) (olean? : Option System.FilePath)
  | conflictingLibraryKind (first second : LibraryKind) (olean? : Option System.FilePath)
  deriving Inhabited, BEq, Repr

/-- One provenance violation found by `verifyChunkProvenance`. -/
structure ProvenanceError where
  module : Name
  origin : ChunkOrigin
  message : String
  deriving Inhabited, BEq, Repr

/-- Prefix policy granting consent to external chunks (`--trust-chunks`). -/
structure TrustPolicy where
  trustedPrefixes : Array Name := #[]
  deriving Inhabited, BEq, Repr

/-- Whether `policy` trusts external chunk module `module`. -/
def TrustPolicy.trusts (policy : TrustPolicy) (module : Name) : Bool :=
  policy.trustedPrefixes.any (·.isPrefixOf module)

/-- Overlap between a transcribed library `L` (including tagged order's library root
`Transcription.libraryOf`, i.e., `L.getRoot`) and an imported external chunk module `chunk`. -/
structure OverlappingChunk where
  chunk : Name
  transcribed : Name
  libraryRoot : Name
  deriving Inhabited, BEq, Repr

/-- Why a book is refused for `overlap`. -/
def OverlappingChunk.message (overlap : OverlappingChunk) : String :=
  let root := moduleText overlap.libraryRoot
  s!"this book transcribes `{moduleText overlap.transcribed}` (library root `{root}`), \
    which overlaps external chunk `{moduleText overlap.chunk}`: move the chunk outside `{root}.*`"

/-- Whether chunk module `chunk` overlaps transcribed library `library` (counting its root
`library.getRoot`, which `Transcription.libraryOf` uses for order checks). -/
def chunkOverlapsLibrary (library chunk : Name) : Bool :=
  !library.isAnonymous && !chunk.isAnonymous && library.getRoot == chunk.getRoot

/-- Every recorded external chunk in `libraries` (other than `self`) whose module root overlaps
any library in `transcribed`, sorted deterministically by `(chunk, transcribed)`. Applies to
`.externalChunk` only, so it changes nothing for a book that imports no external chunk. -/
def overlappingExternalChunks (libraries : NameMap LibraryKind) (self : Name)
    (transcribed : Array Name) : Array OverlappingChunk := Id.run do
  let mut found : Array OverlappingChunk := #[]
  for (m, kind) in libraries do
    unless m != self && kind == .externalChunk do continue
    for lib in transcribed do
      if chunkOverlapsLibrary lib m then
        let entry : OverlappingChunk :=
          { chunk := m, transcribed := lib, libraryRoot := lib.getRoot }
        unless found.contains entry do
          found := found.push entry
  return found.qsort fun a b =>
    a.chunk.toString < b.chunk.toString ||
      (a.chunk == b.chunk && a.transcribed.toString < b.transcribed.toString)

/-- Each name that more than one module of an environment declares, with each module that declares
it, by index in load order, and its declaration there. Lean lets several modules declare a theorem,
or an axiom, of one statement, and keeps one declaration for the name
(`Lean/Environment.lean:2633–2650,2699–2709`). -/
abbrev DuplicateDeclarations := Std.HashMap Name (Array (Nat × ConstantInfo))

/-- The `DuplicateDeclarations` of `env`, in one pass over every loaded module's declarations: a
declaration in a module other than the one `getModuleIdxFor?` names repeats a name that an earlier
module declares. -/
def duplicateDeclarations (env : Environment) : DuplicateDeclarations := Id.run do
  let mut repeats : DuplicateDeclarations := {}
  for (data, index) in env.header.moduleData.zipIdx do
    for name in data.constNames, info in data.constants do
      if (env.getModuleIdxFor? name).any (·.toNat != index) then
        repeats := repeats.insert name ((repeats.getD name #[]).push (index, info))
  return repeats.fold (init := {}) fun found name later =>
    let first? : Option (Nat × ConstantInfo) := do
      let first ← env.getModuleIdxFor? name
      let data ← env.header.moduleData[first.toNat]?
      let position ← data.constNames.findIdx? (· == name)
      return (first.toNat, ← data.constants[position]?)
    found.insert name (first?.toArray ++ later)

/-- The modules a check of a built book alone loads: what `arta-lean dev scope` loads
for that book by itself, its imports, the book and the modules it assumes (`BookLoad.of`). The
environment may hold other modules besides, another root's; nothing of theirs reaches the book. -/
structure BookLoad where
  /-- The modules, by index, in the order the book's own check loads them. -/
  order : Array Nat
  /-- Each module's place in `order`. -/
  rank : Std.HashMap Nat Nat
  /-- The environment's `duplicateDeclarations`, among which `order` chooses. -/
  duplicates : DuplicateDeclarations

/-- Whether the module `index` is one of the book's. -/
def BookLoad.contains (load : BookLoad) (index : Nat) : Bool :=
  load.rank.contains index

/-- The declarations of `name` in the book's modules, each with its module, in the book's order. -/
def BookLoad.declarationsOf (load : BookLoad) (env : Environment) (name : Name) :
    Array (Nat × ConstantInfo) :=
  match load.duplicates.get? name with
  | some declared =>
    (declared.filter (load.contains ·.1)).qsort fun a b =>
      load.rank.getD a.1 0 < load.rank.getD b.1 0
  | none =>
    match env.getModuleIdxFor? name, env.find? name with
    | some index, some info => if load.contains index.toNat then #[(index.toNat, info)] else #[]
    | _, _ => #[]

/-- The module that declares `name` first in the book's order: the one a check of the book alone
finds, since Lean records the first module in load order that declares a name
(`getModuleIdxFor?`, `Lean/Environment.lean:2709`). -/
def BookLoad.owner? (load : BookLoad) (env : Environment) (name : Name) : Option Nat :=
  (load.declarationsOf env name)[0]?.map (·.1)

/-- The declaration of `name` that a check of the book alone finds (`Environment.find?`): of two
declarations of a name, Lean keeps the later in load order, except that an axiom never replaces a
theorem of its statement (`Lean/Environment.lean:2633–2650,2699–2709`). -/
def BookLoad.find? (load : BookLoad) (env : Environment) (name : Name) : Option ConstantInfo :=
  (load.declarationsOf env name).foldl (init := none) fun kept (_, info) =>
    match kept, info with
    | some (.thmInfo _), .axiomInfo _ => kept
    | _, _ => some info

/-- The module that declares `name` first in the order a check of the book loads its modules. With
`none`, a fresh check's: its environment is the book's own load, in its own order, so
`getModuleIdxFor?` answers. With a book's load, that load's (`BookLoad.owner?`). -/
def ownerIn (env : Environment) (load? : Option BookLoad) (name : Name) : Option Nat :=
  match load? with
  | none => (env.getModuleIdxFor? name).map (·.toNat)
  | some load => load.owner? env name

/-- Result of resolving a book's `@[transcribes]` `(target, decl)` pairs against the loaded
modules in `env`: deduplicated library roots of resolved targets, plus any
`(target, decl)` pair whose target cannot be resolved in the book's loaded modules. -/
structure TagOverlapRoots where
  roots : Array Name := #[]
  unresolved : Array (Name × Name) := #[]
  deriving Inhabited, BEq, Repr

/-- Compute the overlap library roots of a book's `@[transcribes]` `(target, decl)` pairs from
the modules the book loads, in its order: a target belongs to the first module in that
order that declares it (`ownerIn`), whatever else `env` holds and in whatever order. Shared by
fresh tag checking (`Arta.Transcription.checkTranscription`, `load? = none`) and scope/reimport
checking (`Arta.Prerequisites.scopeIn`). A target that no module of the book declares is returned
in `unresolved` so callers refuse it and require rebuilding the book. -/
def tagOverlapRoots (env : Environment) (pairs : Array (Name × Name))
    (load? : Option BookLoad) : TagOverlapRoots := Id.run do
  let mut roots : Array Name := #[]
  let mut unresolved : Array (Name × Name) := #[]
  for (target, decl) in pairs do
    let resolved? : Option Name := do
      let idx ← ownerIn env load? target
      let modName ← env.header.moduleNames[idx]?
      return modName.getRoot
    match resolved? with
    | some root =>
      unless roots.contains root do
        roots := roots.push root
    | none =>
      unless unresolved.contains (target, decl) do
        unresolved := unresolved.push (target, decl)
  return { roots, unresolved }

/-- Whether `path` lies strictly inside `dir`, compared component by component so a sibling
prefix such as `AlmanacEvil/` never matches `Almanac/`. Both paths should be canonicalized
with `IO.FS.realPath`. -/
def isStrictSubpath (dir path : System.FilePath) : Bool :=
  let d := dir.components
  let p := path.components
  d.length < p.length && p.take d.length == d

private def resolveOLean? (m : Name) : IO (Option System.FilePath) := do
  try
    let p ← findOLean m
    if ← p.pathExists then
      return some (← IO.FS.realPath p)
    return none
  catch _ =>
    return none

/-- Verify the `libraries` entries recorded by imported module `idx`, returning its verified
`LibraryKind` (when valid and unambiguous) together with any identity-mismatch or
conflicting-kind provenance errors. Shared by `verifiedImportedLibraryAt` (scope) and
`verifiedImportedLibraries` (provenance) so ownership is checked once per module. -/
def verifyImportedLibraryAt (env : Environment) (idx : Nat) :
    Option LibraryKind × Array ProvenanceError := Id.run do
  let some m := env.header.moduleNames[idx]? | return (none, #[])
  let mut modKind? : Option LibraryKind := none
  let mut errors : Array ProvenanceError := #[]
  for (claimed, kind) in libraries.getModuleEntries env (show ModuleIdx from idx) do
    if claimed != m then
      errors := errors.push {
        module := m
        origin := .forgedModuleIdentity claimed none
        message := s!"module `{moduleText m}` contains a library registration claiming to be \
          `{moduleText claimed}` (renamed or symlinked `.olean`)"
      }
    else
      match modKind? with
      | none => modKind? := some kind
      | some prev =>
        if prev != kind then
          errors := errors.push {
            module := m
            origin := .conflictingLibraryKind prev kind none
            message := s!"module `{moduleText m}` says both `{prev.command}` and `{kind.command}`"
          }
  return (if errors.isEmpty then modKind? else none, errors)

/-- The verified `LibraryKind` of imported module `idx`, read solely from its own `libraries`
entries (verifying that every entry names `env.header.moduleNames[idx]!` with no conflicting
kinds). Returns `none` when undeclared or forged. -/
def verifiedImportedLibraryAt (env : Environment) (idx : Nat) : Option LibraryKind :=
  (verifyImportedLibraryAt env idx).1

/-- The verified `LibraryKind` of `module` in `env` in O(1) lookup, never trusting the merged
`libraries` map across mismatched module identities. -/
def verifiedLibraryKindOf (env : Environment) (module : Name) : Option LibraryKind :=
  if module == env.mainModule then
    libraryKindOf env
  else
    match env.getModuleIdx? module with
    | some idx => verifiedImportedLibraryAt env idx.toNat
    | none => none

/-- Whether the constant `name` is a library's: an imported module has it that is no book. -/
def isLibraryConstant (env : Environment) (name : Name) : Bool :=
  (env.getModuleIdxFor? name).any fun index =>
    verifiedImportedLibraryAt env index.toNat != some .book

/-- Per-module verified `LibraryKind` map over all imported modules in `env`, together with any
identity-mismatch or conflicting-kind provenance errors found in `libraries` or
`transcribedLibraries`. -/
def verifiedImportedLibraries (env : Environment) :
    NameMap LibraryKind × Array ProvenanceError := Id.run do
  let mut verified : NameMap LibraryKind := {}
  let mut errors : Array ProvenanceError := #[]
  for (m, idx) in env.header.moduleNames.zipIdx do
    let (modKind?, modErrors) := verifyImportedLibraryAt env idx
    errors := errors ++ modErrors
    if let some kind := modKind? then
      verified := verified.insert m kind
    for (claimed, lib) in transcribedLibraries.getModuleEntries env (show ModuleIdx from idx) do
      if claimed != m then
        errors := errors.push {
          module := m
          origin := .forgedModuleIdentity claimed none
          message := s!"module `{moduleText m}` contains a `transcribing {moduleText lib}` \
            registration claiming to be `{moduleText claimed}` (renamed or symlinked `.olean`)"
        }
  return (verified, errors)

/-- Additional per-module provenance checks registered by downstream extensions
(`ScopeRegistry`, `Plumbing`, `Opaque`, `JunkValues`), keyed by check name so
`verifyChunkProvenance` stays the single point of control across `elabArtaBook`, `check`,
`dev scope`, and `dev certify`. -/
initialize extraProvenanceChecks :
    IO.Ref (NameMap (Environment → NameMap LibraryKind → Array ProvenanceError)) ←
  IO.mkRef {}

/-- Register a per-module provenance check to run inside `verifyChunkProvenance`. -/
def registerProvenanceCheck (name : Name)
    (check : Environment → NameMap LibraryKind → Array ProvenanceError) : IO Unit :=
  extraProvenanceChecks.modify (·.insert name check)

/-- Verify that every imported module's individual library/registration entries match its header
name without conflicting kinds, that every imported `ArtaReader` / Almanac module resolves to the
installation's `checkerLib?`, and that every imported `.externalChunk` lies outside
`reservedExternalRoots`. When `checkerLib?` is `none` (build-time diagnostic in `elabArtaBook`),
derives `baseLib` from `findOLean `ArtaReader`'s parent directory if `ArtaReader` is imported.
Authoritative CLI commands always pass `some (← ArtaCli.authoritativeCheckerLib)`. -/
def verifyChunkProvenance (env : Environment)
    (checkerLib? : Option System.FilePath := none) : IO (Array ProvenanceError) := do
  let (verified, idErrors) := verifiedImportedLibraries env
  let baseLib? : Option System.FilePath ← match checkerLib? with
    | some lib => pure (some (← IO.FS.realPath lib))
    | none =>
      if env.header.moduleNames.contains `ArtaReader then
        match ← resolveOLean? `ArtaReader with
        | some p => pure p.parent
        | none => pure none
      else pure none
  let mut errors : Array ProvenanceError := idErrors
  for m in env.header.moduleNames do
    let modKind? := verified.get? m
    if let some baseLib := baseLib? then
      let artaDir := baseLib / "ArtaReader"
      let almanacDir := artaDir / "Almanac"
      if m == `ArtaReader then
        let p? ← resolveOLean? m
        let expected := baseLib / "ArtaReader.olean"
        unless p?.any (·.components == expected.components) do
          errors := errors.push {
            module := m
            origin := .forgedArtaCore p?
            message := s!"`ArtaReader` resolved to `{p?.map toString |>.getD "<missing>"}` \
              instead of the installation's `{expected}`"
          }
      else if m == `ArtaReader.Almanac then
        let p? ← resolveOLean? m
        let expected := artaDir / "Almanac.olean"
        unless p?.any (·.components == expected.components) do
          errors := errors.push {
            module := m
            origin := .forgedAlmanac p?
            message := s!"`ArtaReader.Almanac` resolved to `{p?.map toString |>.getD "<missing>"}` \
              instead of the installation's `{expected}`"
          }
      else if (`ArtaReader.Almanac).isPrefixOf m || modKind? == some .chunk then
        let p? ← resolveOLean? m
        unless mayBeShippedChunk m && p?.any (isStrictSubpath almanacDir ·) do
          errors := errors.push {
            module := m
            origin := .forgedAlmanac p?
            message := s!"shipped Almanac chunk `{moduleText m}` resolved to \
              `{p?.map toString |>.getD "<missing>"}`, outside the installation's `{almanacDir}`"
          }
      else if (`ArtaReader).isPrefixOf m then
        let p? ← resolveOLean? m
        unless p?.any (fun p => isStrictSubpath artaDir p && !isStrictSubpath almanacDir p) do
          errors := errors.push {
            module := m
            origin := .forgedArtaCore p?
            message := s!"ArtaReader core module `{moduleText m}` resolved to \
              `{p?.map toString |>.getD "<missing>"}`, outside the installation's `{artaDir}`"
          }
    if modKind? == some .externalChunk && !mayBeExternalChunk m then
      errors := errors.push {
        module := m
        origin := .forbiddenExternalRoot m
        message := s!"external chunk `{moduleText m}` uses reserved root `{moduleText m.getRoot}`"
      }
  for (_, check) in (← extraProvenanceChecks.get).toList do
    errors := errors ++ check env verified
  return errors

@[command_elab artaChunk] def elabArtaChunk : CommandElab := fun _ => do
  let module := (← getEnv).mainModule
  unless mayBeShippedChunk module do
    throwError "only a module of the Almanac, under `ArtaReader.Almanac`, is a shipped chunk: \
      `{module}` is not. For a project-owned chunk outside the Almanac, use `arta_chunk external`; \
      for a book, use `arta_book`"
  declareLibrary .chunk

@[command_elab artaChunkExternal] def elabArtaChunkExternal : CommandElab := fun _ => do
  let module := (← getEnv).mainModule
  -- `_stdin` is Lean's name for a file that it reads as no module: the author wrote no reserved root.
  if module == `_stdin then
    throwError "an external chunk (`arta_chunk external`) is a module of your own project, and this \
      file was read as no module: declare a library that contains the file in the project's Lake \
      configuration"
  unless mayBeExternalChunk module do
    throwError "an external chunk (`arta_chunk external`) cannot live under reserved root \
      `{module.getRoot}` (`{module}`): place project-owned chunks under your own library root"
  declareLibrary .externalChunk

/-- The index of each module of `env`. -/
def moduleIndices (env : Environment) : Std.HashMap Name Nat :=
  env.header.moduleNames.foldl (init := {}) fun map name => map.insert name map.size

/-- The modules that importing the modules `roots` of `env` loads, by index, in the order Lean loads
them: depth first, each module after the modules it imports, in the order of its imports, and each
once (`importModulesCore`, `Lean/Environment.lean:2541–2597`). The roots are among them, each after
its own imports. -/
partial def importClosure (env : Environment) (byName : Std.HashMap Name Nat) (roots : Array Nat) :
    Array Nat :=
  let rec visit (state : Std.HashSet Nat × Array Nat) (module : Nat) :
      Std.HashSet Nat × Array Nat :=
    if state.1.contains module then state
    else
      let imported := (env.header.moduleData[module]?.map (·.imports) |>.getD #[]).filterMap
        (byName.get? ·.module)
      let (seen, order) := imported.foldl visit (state.1.insert module, state.2)
      (seen, order.push module)
  (roots.foldl visit ({}, #[])).2

/-- The load of the module `index` of `env` checked by itself with the modules `assumed`: what
`arta-lean dev scope --assume A index` loads, `importModules #[index, A…]`
(`ArtaCli.judgeAlone`), in its order. The book's imports come first, then the book, then each
assumed module after those of its imports not loaded yet. -/
def BookLoad.of (env : Environment) (byName : Std.HashMap Name Nat) (index : Nat)
    (assumed : Array Nat) (duplicates : DuplicateDeclarations) : BookLoad :=
  let order := importClosure env byName (#[index] ++ assumed)
  { order, duplicates
    rank := order.zipIdx.foldl (init := {}) fun rank (module, place) => rank.insert module place }

/-- ArtaReader's own modules in `env`: those the module `ArtaReader` imports, directly or not, other
than the Almanac's, which are chunks. A module merely named `Arta.…` that `ArtaReader`
does not import is not one (trust-fixes channel 4). -/
def artaModules (env : Environment) : NameSet :=
  let byName := moduleIndices env
  match byName.get? `ArtaReader with
  | none => {}
  | some root =>
    let own : NameSet := ({} : NameSet).insert `ArtaReader
    (importClosure env byName #[root]).foldl (init := own) fun found i =>
      let module := env.header.moduleNames[i]!
      if module.getRoot == `ArtaReader && !(`ArtaReader.Almanac).isPrefixOf module then
        found.insert module
      else found

/-- Why the module `env` elaborates, a book that transcribes `transcribed`, may not import each of
its direct imports that it may not: a book imports only books and chunks, ArtaReader, Lean's core
(`Init`, `Std`, `Lean`), a library it transcribes, and modules that declare nothing and import
only such modules, as an aggregator of books does.
ArtaReader is the modules its root imports, and its quotation of ArtaReader text (`⟪ … ⟫`,
`ArtaReader.Certify.Quote`), which a book about ArtaReader's own semantics writes. Mathlib and every other
library reach a book through the chunks that adapt them, which say what they provide. -/
def importRefusals (env : Environment) (transcribed : Array Name) : Array (Name × String) :=
  let arta := artaModules env
  let byName := moduleIndices env
  -- A module that declares nothing is allowed only as an aggregator of allowed modules: `Mathlib`
  -- declares nothing, but what it imports is Mathlib.
  let rec allowed (fuel : Nat) (module : Name) : Bool :=
    (verifiedLibraryKindOf env module).isSome || arta.contains module || module == `ArtaReader.Certify.Quote ||
      [`Init, `Std, `Lean].contains module.getRoot || transcribed.any (·.isPrefixOf module) ||
      match fuel, byName.get? module >>= (env.header.moduleData[·]?) with
      | fuel + 1, some data =>
        data.constNames.isEmpty && data.imports.all (allowed fuel ·.module)
      | _, _ => false
  env.header.imports.filterMap fun imp =>
    if allowed 32 imp.module then none
    else some (imp.module, "which is neither an ArtaReader book nor a chunk, ArtaReader, Lean's core \
      nor a library this book transcribes: Mathlib and other libraries reach a book through the \
      Almanac's chunks, which say what they provide. Import the chunk that adapts what \
      it uses, or make `" ++ toString imp.module ++ "` a book")

@[command_elab artaBook] def elabArtaBook : CommandElab
  | `(arta_book $[source $key]? $[transcribing $libraries*]?) => do
    let libraries := libraries.getD #[]
    let imported := (← getEnv).header.moduleNames
    let module := (← getEnv).mainModule
    for library in libraries do
      if let some why := transcriptionRefusal module library.getId then
        throwErrorAt library why
      unless imported.any (library.getId.isPrefixOf ·) do
        throwErrorAt library "no imported module is named `{library.getId}` or below it"
    let transcribed := libraries.map (·.getId)
    declareLibrary .book transcribed
    if let some key := key then
      Cited.record (.source module key.getId)
    let env ← getEnv
    for err in ← verifyChunkProvenance env none do
      logError m!"{err.message}"
    let (verifiedLibs, _) := verifiedImportedLibraries env
    for ov in overlappingExternalChunks verifiedLibs module transcribed do
      logError ov.message
    for (imported, why) in importRefusals env transcribed do
      logError m!"this book imports `{imported}`, {why}"
  | _ => throwUnsupportedSyntax

/-- Whether a registration made in the module `module` extends what a book trusts: which tactics
close a justification, which theories and plumbing a chunk provides, which classes are plumbing.
Only the Almanac's chunks and ArtaReader's own modules extend it, never a book, and never the file under check unless it
is a chunk, so that a book cannot widen its own check. `arta` is `artaModules env`, which a
caller computes once. -/
def isTrustedSourceIn (env : Environment) (arta : NameSet) (module : Name) : Bool :=
  verifiedLibraryKindOf env module == some .chunk ||
    (arta.contains module && module != env.mainModule)

/-- `isTrustedSourceIn` with ArtaReader's own modules computed here. -/
def isTrustedSource (env : Environment) (module : Name) : Bool :=
  isTrustedSourceIn env (artaModules env) module

/-- Refuse a registration of `what` in a book (I1): only ArtaReader and the Almanac's
chunks widen what a book's check accepts. -/
def refuseInBook (what : String) : CoreM Unit := do
  if libraryKindOf (← getEnv) == some .book then
    throwError "a book may not register {what}: only ArtaReader and the Almanac's chunks \
      decide which tactics close a justification and what instances are structure or plumbing, \
      so that a book cannot widen its own check. Cite the result the tactic would apply, \
      `:= foo x`"

/-- Whether `env`'s own module is a book, so that what its imports provide governs every proof
in it, from its `arta_book` on at elaboration and throughout at `arta-lean check`. A chunk's
proofs may cite Mathlib, and are not judged. -/
def inBookIn (env : Environment) : Bool :=
  libraryKindOf env == some .book

/-- Whether this module is a book (`inBookIn`). -/
def inBook : CoreM Bool :=
  return inBookIn (← getEnv)

/-- Whether `name` is in the namespace of a book in scope: the namespace `arta_book` declared. -/
def inBookNamespace (env : Environment) (name : Name) : Bool :=
  (extension.getState env).books.any (·.isPrefixOf name)

end Arta.Prerequisites

namespace Arta.Transcription

open Lean

/-- The book's results that transcribe each library result. -/
abbrev Transcriptions := NameMap (List Name)

private def record (map : Transcriptions) (entry : Name × Name) : Transcriptions :=
  map.insert entry.1 (entry.2 :: map.getD entry.1 [])

/-- Persistent record of `(target, decl)` pairs added by `@[transcribes]`, keyed by the
persistent extension name `Arta.Transcription.extension` so books compiled before this module
split remain directly readable on reimport. -/
initialize extension : SimplePersistentEnvExtension (Name × Name) Transcriptions ←
  registerSimplePersistentEnvExtension {
    addEntryFn := record
    addImportedFn := fun modules =>
      modules.foldl (init := {}) fun map entries => entries.foldl record map
  }

/-- Non-persistent (in-memory only) record of `(target, decl)` pairs whose `@[transcribes]` check
failed with an overlapping external chunk in the module being elaborated. Never written to
`.olean` files; allows `scopeIn env none` / `ArtaCli.check` to run the same `tagOverlapRoots`
lookup and emit structured `overlapping-chunk` diagnostics without polluting `extension`. -/
initialize failedOverlapTagPairs : EnvExtension (Array (Name × Name)) ←
  registerEnvExtension (pure #[])

end Arta.Transcription
