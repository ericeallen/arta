import ArtaCli
import ArtaReader.PeriodConversion

/-!
# The worker of `arta-lean convert-periods`

The command takes out of a book the periods that Arta v0.4.1 ended its sentences with. Its driver,
`scripts/period_conversion.py`, knows no Lean: it takes the book's files as they are, orders them by
their imports, starts one worker for each step, checks what the worker returns, and writes the
result. A worker reads one request from a file and writes one reply to another (`Envelope`). What the
book's code prints is none of either.

* An `inventory` reads the headers of all files, and compiled modules, and runs none of the book's
  code. It refuses a book whose files cannot be compiled one by one beside the installed modules.
* A `module` is one file. It is converted command by command (`Draft.cleanCommand`), and each command is
  elaborated once, as it reads without its periods, since the next may use the grammar it declares.
  The compiled module is written for the files that import it.

**Faults that are no periods.** A command that reads may still fail, for a cause of its own that a
later version of Arta brought. Such a fault is listed, and the conversion goes on. It stops at a
command that does not read for another cause than a period (`Arta.PeriodConversion`).
-/

namespace ArtaCli.ConvertPeriods

open Lean Elab
open Arta.PeriodConversion

/-! ## Requests and replies -/

/-- The version of the requests and the replies. The driver sends its own, and a worker of another
version refuses it. -/
def protocolVersion : Nat := 1

/-- What a request and its reply are sent in. -/
structure Envelope (α : Type) where
  version : Nat
  /-- The driver's name for the step, which the reply repeats. -/
  job : String
  body : α
  deriving ToJson, FromJson

/-- One file of the book. -/
structure SourceFile where
  /-- The name of its module, from its place in the book. -/
  module : String
  /-- Where it was read. The messages of its commands name this path. -/
  path : String
  text : String
  deriving ToJson, FromJson

/-- A module of the book that a worker has compiled. -/
structure CompiledModule where
  module : String
  olean : String
  deriving ToJson, FromJson

inductive Request where
  | inventory (files : Array SourceFile)
  /-- `imports` are the book's modules that the file loads, also through others. The compiled module
  goes to `olean`, if a file of the book imports it. `grammarIsKnown` says that no command of
  `imports` failed. -/
  | module (file : SourceFile) (imports : Array CompiledModule) (olean : Option String)
      (grammarIsKnown : Bool)
  /-- The heading of an indexed manuscript for the theorem `target` of the module `declaring`
  (`scripts/ConvertHeading.lean`). -/
  | heading (target declaring text : String)
  deriving ToJson, FromJson

inductive Reply where
  /-- For each file, in order, the book's modules that its header imports. -/
  | inventory (imports : Array (Array String))
  /-- The book cannot be converted, for a fault of the file of `module`. -/
  | refused (module : String) (fault : Fault)
  | converted (text : String) (deletions : Array Deletion) (faults : Array Fault)
  /-- `proof` is the byte of `text` where the heading ends and the proof begins. -/
  | heading (text : String) (deletions : Array Deletion) (faults : Array Fault) (proof : Nat)
  /-- The conversion stopped at `fault`. Before it were `faults`. -/
  | stopped (fault : Fault) (faults : Array Fault)
  deriving ToJson, FromJson

/-- Answers the request in the file `request`, and writes the reply to the file `reply`. -/
def serve (answer : Request → IO Reply) (request reply : System.FilePath) : IO Unit := do
  let asked : Envelope Request ← IO.ofExcept <| Json.parse (← IO.FS.readFile request) >>= fromJson?
  unless asked.version == protocolVersion do
    throw <| IO.userError s!"the request has version {asked.version}, and this worker reads version \
      {protocolVersion}: the checker is not built from these sources"
  let answered : Envelope Reply :=
    { version := protocolVersion, job := asked.job, body := ← answer asked.body }
  IO.FS.writeFile reply (toJson answered).compress

/-! ## The inventory -/

/-- Why a book cannot be converted: a fault of the file of `module`. -/
structure Refusal where
  module : String
  fault : Fault

/-- The roots of modules that no book may have: those of the checker and of what it is built with. A
chunk of the Almanac is written in the checker's own place. -/
def reservedRoots : List Name := `ArtaSemantics :: Arta.Prerequisites.reservedExternalRoots

/-- The module that `file` is, by its place in the book, or why it can be none. -/
def moduleOf (file : SourceFile) : Except String Name := do
  let parts := file.module.splitOn "."
  for part in parts do
    unless part.toList.head?.any isIdFirst && part.all isIdRest do
      throw s!"`{part}` cannot be part of a module's name: a name has letters, digits and `_`, and \
        begins with a letter. Rename the file or the directory"
  let module : Name := parts.foldl .str .anonymous
  if reservedRoots.contains module.getRoot && !Arta.Prerequisites.mayBeShippedChunk module then
    throw s!"a book has no module `{module}`: the checker keeps the names under `{module.getRoot}` \
      for itself. Rename the file or its directory"
  return module

/-- What the walk through compiled modules has seen. -/
structure Seen where
  modules : NameSet := {}
  /-- Where each root stands that a module had. -/
  roots : NameMap System.FilePath := {}

/-- Where the compiled modules under `root` are, in the one directory of the search path that has
them, or why that is not clear. -/
def placeOfRoot (root : Name) : ExceptT String (StateT Seen IO) System.FilePath := do
  if let some place := (← get).roots.find? root then return place
  let holds (place : System.FilePath) : IO Bool :=
    let directory := modToFilePath place root ""
    directory.isDir <||> (modToFilePath place root "olean").pathExists
  match ← (← searchPathRef.get).filterM (holds ·) with
  | [place] =>
    modify fun seen => { seen with roots := seen.roots.insert root place }
    return place
  | [] => throw s!"there is no module under `{root}`, in the book or among the installed ones"
  | places => throw s!"modules under `{root}` are in more than one place: {places}"

/-- Checks that `module`, which is none of the book's, `own`, is compiled and loads none of them:
beside the book's module of that name it would load another one. -/
partial def checkInstalled (own : NameSet) (module : Name) : ExceptT String (StateT Seen IO) Unit := do
  if (← get).modules.contains module then return
  modify fun seen => { seen with modules := seen.modules.insert module }
  let olean := modToFilePath (← placeOfRoot module.getRoot) module "olean"
  unless ← olean.pathExists do
    throw s!"the module `{module}` is not compiled: there is no file `{olean}`"
  let compiled ← match ← (readModuleData olean).toBaseIO with
    | .ok (compiled, _) => pure compiled
    | .error why => throw s!"the module `{module}` cannot be read: {why}"
  for imported in compiled.imports do
    if own.contains imported.module then
      throw s!"the installed module `{module}` was compiled with another `{imported.module}` than \
        this book's. Convert `{module}` together with the book, or rename the book's file"
    checkInstalled own imported.module

/-- The book's modules that each file imports, or why the book cannot be converted. Checks every
file's name and header, and all that the headers load. `checker` is the project of the installed modules:
if they are not built from its present sources, that says nothing of the book, and the conversion fails. -/
def inventory (checker : Project) (files : Array SourceFile) : ExceptT Refusal IO (Array (Array Name)) := do
  let at_ (file : SourceFile) (byte : Nat) (message : String) : Refusal :=
    { module := file.module, fault := { byte, message } }
  let own ← files.mapM fun file => (moduleOf file).mapError (at_ file 0)
  let ownNames := own.foldl (init := ({} : NameSet)) (·.insert ·)
  let mut headers := #[]
  for file in files, module in own do
    let (input, header, _, messages) ← (parseFileHeader file.path file.text : IO _)
    let messages := if messages.hasErrors then messages
      else Elab.checkModuleNamePortability module input 0 messages
    if let some error := messages.toList.find? (·.severity == .error) then
      throw <| at_ file (input.fileMap.ofPosition error.pos).byteIdx (← error.data.toString)
    if HeaderSyntax.isModule header then
      throw <| at_ file 0 "a file that begins with `module` cannot be converted: its compiled form \
        is in several files, which only Lake writes. Take the word out, convert, and put it back"
    headers := headers.push header
  let imports := headers.map fun header =>
    ((headerToImports header).map (·.module)).toList.eraseDups.toArray.partition ownNames.contains
  let installed := (imports.flatMap (·.2)).toList.eraseDups.toArray
  if let some (.outOfDate why) ← checker.importFault? checker.directory .anonymous installed (← installation) then
    (throw (IO.userError why) : IO Unit)
  let mut seen : Seen := {}
  for file in files, header in headers, (_, installed) in imports do
    for module in installed do
      let (result, seen') ← ((checkInstalled ownNames module).run.run seen : IO _)
      seen := seen'
      if let .error why := result then
        let written? := header.raw.find? fun part => part.isIdent && part.getId == module
        throw <| at_ file ((written?.bind (·.getPos?)).getD 0).byteIdx why
  return imports.map (·.1)

/-! ## One file -/

/-- What the conversion of a file has come to. -/
structure Progress where
  /-- The file's text without the periods taken out so far. -/
  draft : Draft
  /-- The faults so far of commands that read. -/
  faults : Array Fault := #[]

/-- The errors among `messages`, which are about the draft, each once: `everyMessage` has the copies
too that Lean's tasks keep. -/
def Progress.errorsIn (progress : Progress) (input : Parser.InputContext) (messages : MessageLog) :
    IO (Array Fault) := do
  let errors := (everyMessage messages).toList.filter (·.severity == .error)
  let faults ← errors.mapM fun error => do
    let byte := (input.fileMap.ofPosition error.pos).byteIdx
    return { byte := progress.draft.given byte, message := ← error.data.toString : Fault }
  return faults.eraseDups.toArray

/-- Converts and elaborates what is left of the input, the text of `progress.draft`, and returns the
fault at which that stops, if it does. `grammarIsKnown` says that no command failed in the modules
that the file imports. -/
partial def convertCommands (grammarIsKnown : Bool) (progress : Progress) :
    Frontend.FrontendM (Progress × Option Fault) := do
  let input ← Frontend.getInputContext
  let start ← Frontend.getParserState
  let (command, parsed) ← parseNextCommand
  if parsed.hasErrors || mayBeInSentences command then
    let state ← Frontend.getCommandState
    let scope := state.scopes.head!
    let inScope : Parser.ParserModuleContext :=
      { env := state.env, options := scope.opts, currNamespace := scope.currNamespace
        openDecls := scope.openDecls }
    match progress.draft.cleanCommand inScope input.fileName start.pos
        (grammarIsKnown && progress.faults.isEmpty) with
    | .error fault => return (progress, some fault)
    | .ok draft =>
      -- Each round takes out a period, so that the rounds end.
      if draft.deletions.size > progress.draft.deletions.size then
        Frontend.setParserState start
        return ← withReader ({ · with inputCtx := Parser.mkInputContext draft.text input.fileName }) <|
          convertCommands grammarIsKnown { progress with draft }
    if parsed.hasErrors then
      throw <| IO.userError "the parser refuses a command that the conversion reads"
  let (isLast, messages) ← elaborateCommand command parsed
  if isLast && !input.atEnd (← Frontend.getParserState).pos then
    -- `messages` has an error for it too, which advises something else.
    let byte := progress.draft.given (command.getPos?.getD start.pos).byteIdx
    let message := "Lean reads nothing after this command, so no period after it can be found. \
      Delete the command, or the text after it."
    return (progress, some { byte, message })
  let faults := progress.faults ++ (← progress.errorsIn input messages)
  let progress := { progress with faults }
  if isLast then return (progress, none)
  convertCommands grammarIsKnown progress

/-- Converts `file` as the module that it is, with the options `options` and the compiled modules
`imports` of the book, and writes the compiled module to `olean?`. -/
def convertModule (options : Options) (file : SourceFile) (imports : Array CompiledModule)
    (olean? : Option String) (grammarIsKnown : Bool) : IO Reply := do
  let nameOf (module : String) : Name := (module.splitOn ".").foldl .str .anonymous
  let importArts := imports.foldl (init := ({} : NameMap ImportArtifacts)) fun found compiled =>
    found.insert (nameOf compiled.module) (.ofArrays #[#[compiled.olean]])
  -- The inventory has asked about the installed modules, and the book's own are given.
  let setup : FileSetup :=
    { module := nameOf file.module, options, importArts, importFault? := fun _ => pure none }
  let whole : Progress := { draft := { text := file.text } }
  let read ← elaborateWith file.path setup (fun _ => convertCommands grammarIsKnown whole)
    (input? := some file.text)
  -- The header's errors: `convertCommands` keeps its own.
  let ofHeader ← whole.errorsIn (Parser.mkInputContext file.text file.path) read.messages
  let (progress, stop?) := read.found
  let faults := ofHeader ++ progress.faults
  if !read.importsLoaded then
    let some fault := ofHeader[0]? | throw <| IO.userError "the header failed without an error"
    return .stopped fault #[]
  if let some fault := stop? then return .stopped fault faults
  if let some olean := olean? then writeModule read.state.commandState.env olean
  return .converted progress.draft.text progress.draft.deletions faults

/-! ## The worker -/

/-- Answers a request about a book. Its files are elaborated with the options of the project `checker`, the
checker's own, whose modules Lean finds. -/
def answer (checker : Project) : Request → IO Reply
  | .inventory files => do
    match ← (inventory checker files).run with
    | .ok imports => return .inventory (imports.map (·.map toString))
    | .error refusal => return .refused refusal.module refusal.fault
  | .module file imports olean? grammarIsKnown => do
    -- What a conversion computes stays its own: it neither reads nor writes the project's cache.
    Arta.cacheDisabled.set true
    convertModule (packageOptions checker.workspace.root) file imports olean? grammarIsKnown
  | .heading .. => throw <| IO.userError "a manuscript's heading is read by scripts/ConvertHeading.lean"

end ArtaCli.ConvertPeriods
