import Lean
import ArtaReader.Cited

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

/-- What a recorded module is: a ArtaReader book, or a chunk of the Almanac, itself a book. -/
inductive LibraryKind where
  | book
  | chunk
  deriving Inhabited, BEq, Repr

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

/-- Declare the module a ArtaReader book or chunk, whose results the current namespace holds. -/
def declareLibrary (kind : LibraryKind) (transcribed : Array Name := #[]) : CommandElabM Unit := do
  let book ← getCurrNamespace
  if book.isAnonymous then
    throwError "declare a ArtaReader book in its namespace, which holds its results: \
      `namespace Book` and then `arta_book`"
  let module := (← getEnv).mainModule
  -- What the module declared above its first `arta_book` is its setup (`setupDeclarations`). A
  -- second book of the module keeps the first's results.
  let env ← getEnv
  if kind == .book && (libraries.getState env).get? module == none then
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

/-- `arta_chunk`: this module is a chunk of the Almanac, a ArtaReader book whose results
every book that imports it may use. Its adaptor proofs may cite Mathlib; importing books must
cite the chunk's results instead. Only a module under `ArtaReader.Almanac` is a chunk (§4.4). -/
syntax (name := artaChunk) "arta_chunk" : command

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


/-- Whether `module` may declare itself a chunk: it is in the Almanac, under
`ArtaReader.Almanac`. -/
def mayBeChunk (module : Name) : Bool :=
  (`ArtaReader.Almanac).isPrefixOf module

@[command_elab artaChunk] def elabArtaChunk : CommandElab := fun _ => do
  let module := (← getEnv).mainModule
  unless mayBeChunk module do
    throwError "only a module of the Almanac, under `ArtaReader.Almanac`, is a chunk: \
      `{module}` is not. A chunk's adaptor proofs may cite Mathlib and every book that imports \
      it trusts them, so a project declares its own results with `arta_book`"
  declareLibrary .chunk

/-- What `env`'s own module is recorded as, if it said `arta_book` or `arta_chunk`. -/
def libraryKindOf (env : Environment) : Option LibraryKind :=
  (libraries.getState env).get? env.mainModule

/-- The index of each module of `env`. -/
def moduleIndices (env : Environment) : Std.HashMap Name Nat :=
  env.header.moduleNames.foldl (init := {}) fun map name => map.insert name map.size

/-- The modules that the module `index` of `env` imports, directly or not, by index. -/
partial def importClosure (env : Environment) (byName : Std.HashMap Name Nat) (index : Nat) :
    Std.HashSet Nat :=
  let rec visit (pending : List Nat) (found : Std.HashSet Nat) : Std.HashSet Nat :=
    match pending with
    | [] => found
    | module :: rest =>
      let imported := (env.header.moduleData[module]?.map (·.imports) |>.getD #[]).filterMap
        (byName.get? ·.module)
      let fresh := imported.filter (!found.contains ·)
      visit (fresh.toList ++ rest) (fresh.foldl (·.insert ·) found)
  visit [index] {}

/-- ArtaReader's own modules in `env`: those the module `ArtaReader` imports, directly or not, other
than the Almanac's, which are chunks. A module merely named `Arta.…` that `ArtaReader`
does not import is not one (trust-fixes channel 4). -/
def artaModules (env : Environment) : NameSet :=
  let byName := moduleIndices env
  match byName.get? `ArtaReader with
  | none => {}
  | some root =>
    (importClosure env byName root).fold (init := ({} : NameSet).insert `ArtaReader) fun found i =>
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
  let recorded := libraries.getState env
  let arta := artaModules env
  let byName := moduleIndices env
  -- A module that declares nothing is allowed only as an aggregator of allowed modules: `Mathlib`
  -- declares nothing, but what it imports is Mathlib.
  let rec allowed (fuel : Nat) (module : Name) : Bool :=
    recorded.contains module || arta.contains module || module == `ArtaReader.Certify.Quote ||
      [`Init, `Std, `Lean].contains module.getRoot || transcribed.any (·.isPrefixOf module) ||
      match fuel, byName.get? module >>= (env.header.moduleData[·]?) with
      | fuel + 1, some data =>
        data.constNames.isEmpty && data.imports.all (allowed fuel ·.module)
      | _, _ => false
  env.header.imports.filterMap fun imp =>
    if allowed 32 imp.module then none
    else some (imp.module, "which is neither a ArtaReader book nor a chunk, ArtaReader, Lean's core \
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
    declareLibrary .book (libraries.map (·.getId))
    if let some key := key then
      Cited.record (.source module key.getId)
    for (imported, why) in importRefusals (← getEnv) (libraries.map (·.getId)) do
      logError m!"this book imports `{imported}`, {why}"
  | _ => throwUnsupportedSyntax

/-- Whether a registration made in the module `module` extends what a book trusts: which tactics
close a justification, which theories and plumbing a chunk provides, which classes are plumbing.
Only the Almanac's chunks and ArtaReader's own modules extend it, never a book, and never the file under check unless it
is a chunk, so that a book cannot widen its own check. `arta` is `artaModules env`, which a
caller computes once. -/
def isTrustedSourceIn (env : Environment) (arta : NameSet) (module : Name) : Bool :=
  (libraries.getState env).get? module == some .chunk ||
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
