import Lake.Build.Module
import Lake.Build.Run
import Lake.Config.InstallPath
-- It registers the commands of a `lakefile.lean`, for a configuration that Lake has not compiled yet.
import Lake.DSL
import Lake.Load.Workspace

/-!
# The project of a file

A check reads what a file imports as Lake last built it. That says something of the file only if it is what
the file's project gives it now. This module reads a project's configuration as it is on the disk
(`Project.load`), and answers whether the modules that a file imports are built from their present sources
(`Project.importFault?`). It builds nothing and fetches nothing.

Lake gives the answer itself (`Lake.Workspace.checkNoBuild`), so a module is out of date exactly if
`lake build` would build it again: when its text, its options, the toolchain or a compiled file that it was
built with has changed, and not when a checkout has given its source a new time.

Lake is asked about the *editable* packages, the project's own and those that it requires by path. The
others hold most of what a book loads, some thousands of modules of Mathlib, and to ask about each would take
longer than the check. Nobody edits those: the manifest names a revision for each, and `Project.load` compares
it with the package's checkout. Where an editable module imports one of them, Lake compares the compiled file
that is on the disk with the one that the module was built with, as it does for every import (`asRecorded`).
Only before the check calls a module out of date whose own source is as it was is Lake asked about everything.
-/

open Lean
open System (FilePath)

namespace ArtaCli

/-- The directory of the running installation of the checker, `checker/`, which holds its `.lake/build/bin`. -/
def installation : IO FilePath := do
  IO.FS.realPath ((← IO.appDir) / ".." / ".." / "..")

/-- The real path of `path`, if there is a file or directory. -/
def realPath? (path : FilePath) : IO (Option FilePath) :=
  return (← (IO.FS.realPath path).toBaseIO).toOption

/-- The nearest directory with a Lake configuration, at or above `directory`. -/
partial def projectAbove? (directory : FilePath) : IO (Option FilePath) := do
  if ← (directory / "lakefile.toml").pathExists <||> (directory / "lakefile.lean").pathExists then
    return some directory
  match directory.parent with
  | some parent => if parent == directory then return none else projectAbove? parent
  | none => return none

/-- `path`, which is absolute, without `..`: as the system does, it takes the directory that a `..` leaves by
its real path. -/
private def withoutParents (path : FilePath) : IO FilePath :=
  path.components.foldlM (init := "/") fun above part => do
    if part == ".." then
      let above ← IO.FS.realPath above
      return above.parent.getD above
    return if part.isEmpty || part == "." then above else above / part

/-- The directory of the project that holds the file at `path`, which is absolute, if one does. Lake builds a
file that a symbolic link brings into a project, so the project is sought above the path as it is given, then
above the file's place, and then above the file that a link there leads to. -/
def projectOf? (path : FilePath) : IO (Option FilePath) := do
  let above? (file : FilePath) : IO (Option FilePath) := do
    let some directory := file.parent | return none
    projectAbove? directory
  let place := (← IO.FS.realPath (path.parent.getD ".")) / "file"
  for way in [← withoutParents path, place, ← IO.FS.realPath path] do
    if let some project ← above? way then return some (← IO.FS.realPath project)
  return none

/-- `directories`, where Lean is to look for modules, with a project's own library directory `own` in front.
Lean takes a module from the first directory that holds the module's root, and Lake lists a project's own directory
last, so a book under `Corpus` would be sought in the checker's `Corpus`. A directory that holds `ArtaReader`
stays where Lake lists it: first, it would shadow the installation's. -/
def ownFirst (own : FilePath) (directories : SearchPath) : IO SearchPath := do
  let holdsReader ← (own / "ArtaReader").pathExists <||> (own / "ArtaReader.olean").pathExists
  return if holdsReader then directories else own :: directories.filter (· != own)

/-- Whether `parts` are the names that the disk has for an entry of `directory`, for an entry of that
one, and so on. A disk that ignores letter case or Unicode form also opens other spellings. In a directory that
may be searched but not listed, a name that opens is taken as it is written. -/
def spelledOnDisk (directory : FilePath) : List String → IO Bool
  | [] => return true
  | part :: parts => do
    unless ← (directory / part).pathExists do return false
    if let some entries := (← directory.readDir.toBaseIO).toOption then
      unless entries.any (·.fileName == part) do return false
    spelledOnDisk (directory / part) parts

/-- How the disk spells the file that it opens for a module. -/
inductive Spelling where
  /-- It opens none. -/
  | absent
  /-- As the module's name does. -/
  | asWritten
  /-- Otherwise: as the module `stored?` has it, where that can be read off the disk. -/
  | otherwise (stored? : Option Name)

/-- How the disk spells the file of `module`, with the extension `extension`, below `directory`. -/
private def spellingBelow (extension : String) (module : Name) (directory : FilePath) : IO Spelling := do
  let .str parent last := module | return .absent
  let file := modToFilePath directory module extension
  unless ← file.pathExists do return .absent
  let directories := parent.components.map (·.toString (escape := false))
  if ← spelledOnDisk directory (directories ++ [s!"{last}.{extension}"]) then return .asWritten
  -- Read off the real path, which a disk that ignores case may still spell as it was asked for.
  return .otherwise <| (← (moduleNameOfFileName file directory).toBaseIO).toOption.filter (· != module)

/-- How the disk spells the source of `module`, which lies below one of `directories`. Where files open below
several, one that has the module's name is its source. -/
def sourceSpelling (directories : SearchPath) (module : Name) : IO Spelling :=
  directories.foldlM (init := .absent) fun found directory => do
    if found matches .asWritten then return found
    match ← spellingBelow "lean" module directory with
    | .absent => return found
    | spelling => return spelling

/-- How the disk spells the compiled file that Lean opens for `module`. -/
def compiledSpelling (module : Name) : IO Spelling := do
  let some directory ← (← searchPathRef.get).findRootWithExt "olean" module | return .absent
  spellingBelow "olean" module directory

/-- An import that spells its module otherwise than the disk spells the module's source. A disk that tells the two
spellings apart, as Linux's does, opens no file for it. -/
structure MisspelledImport where
  /-- The module that has the import, if it is not the file that is checked. -/
  importer? : Option Name
  module : Name
  stored? : Option Name

def MisspelledImport.message (misspelled : MisspelledImport) : String :=
  let subject := match misspelled.importer? with
    | some importer => s!"`{importer}` imports"
    | none => "the file imports"
  s!"{subject} `{misspelled.module}`, whose source has " ++ match misspelled.stored? with
    | some stored => s!"the name `{stored}` on the disk: write `import {stored}`"
    | none => "another name on the disk"

/-- The first of `imports`, each with the module that has it, whose source below `sources module` the disk spells
otherwise. -/
def misspelledImport? (sources : Name → SearchPath) (imports : Array (Option Name × Name)) :
    IO (Option MisspelledImport) := do
  let mut asked : NameSet := {}
  for (importer?, module) in imports do
    if asked.contains module then continue
    asked := asked.insert module
    if let .otherwise stored? ← sourceSpelling (sources module) module then
      return some { importer?, module, stored? }
  return none

/-- A Lake project, as its configuration and its manifest are on the disk. -/
structure Project where
  workspace : Lake.Workspace
  /-- The keys of the packages whose sources are the author's to edit: the project's own, and those that it
  requires by path. -/
  editable : NameSet
  /-- Why the other packages are not the ones that the manifest names, if they are not. The workspace then
  has the project's own package alone. -/
  unfetched? : Option String

def Project.directory (project : Project) : FilePath := project.workspace.dir

private def Project.edits (project : Project) (module : Lake.Module) : Bool :=
  project.editable.contains module.pkg.keyName

/-- The package of the checker that the project requires, or is. -/
private def Project.reader? (project : Project) : Option Lake.Package :=
  (project.workspace.findModule? `ArtaReader).map (·.pkg)

/-- What `load` gives. What Lake says of a failure is the error's text, and its warnings go to standard error. -/
private def reported {α : Type} (directory : FilePath) (load : Lake.LoggerIO α) : IO α := do
  let (value?, log) ← load.captureLog
  let some value := value?
    | throw <| IO.userError s!"the Lake project in `{directory}` does not load: {log.toString.trimAscii}"
  for entry in log.entries do
    if entry.level ≥ .warning then IO.eprintln entry.toString
  return value

/-- The installed Lean and its Lake. Elan takes the toolchain of the current directory. -/
private def lakeEnvironment : IO Lake.Env := do
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "no Lean installation found"
  match ← (Lake.Env.compute (lake?.getD (.ofLean lean)) lean elan?).toBaseIO with
  | .ok environment => return environment
  | .error why => throw <| IO.userError why

/-- Whether the checkout of a package, in `directory`, is at another revision than `revision`, or is missing.
Lake leaves a checkout at the commit itself, so that Git need be asked only when it is elsewhere. A package that
is no checkout has no revision to compare. -/
private def isElsewhere (directory : FilePath) (revision : String) : IO Bool := do
  unless ← directory.isDir do return true
  let repository := Lake.GitRepo.mk directory
  unless ← repository.gitExists do return false
  let head ← (IO.FS.readFile (directory / ".git" / "HEAD")).toBaseIO
  if head.toOption.any (·.trimAscii == revision.toSlice) then return false
  return (← repository.getHeadRevision?).any (· != revision)

/-- The project whose own package `own` has, with the packages that its manifest names. Each is taken as it is
in its directory, where `lake` would fetch one that is missing and move one to the manifest's revision. -/
private def withPackages (own : Lake.Workspace) : IO Project := do
  let directory := own.dir
  let alone (unfetched? : Option String) : Project :=
    { workspace := own, editable := .insert {} own.root.keyName, unfetched? }
  let fetch := s!"Run `lake build` in `{directory}`, which fetches them, and check again"
  let some manifest ← Lake.Manifest.load? own.manifestFile
    | return alone <| if own.root.depConfigs.isEmpty then none else
        some s!"the packages that the project in `{directory}` requires have not been fetched. {fetch}"
  let overrides ← Lake.Manifest.tryLoadEntries own.packageOverridesFile
  let entries := manifest.packages.filter (fun entry => !overrides.any (·.name == entry.name)) ++ overrides
  let packages := manifest.packagesDir?.getD own.relPkgsDir
  let elsewhere ← entries.filterM fun entry => match entry.src with
    | .path .. => pure false
    | .git (rev := revision) .. => isElsewhere (directory / packages / entry.dirName) revision
  unless elsewhere.isEmpty do
    let names := ", ".intercalate (elsewhere.toList.map (s!"`{·.name}`"))
    return alone <| some s!"the project in `{directory}` does not have these packages at the revision that its \
      `lake-manifest.json` names: {names}. {fetch}"
  let inPlace := entries.map fun entry => match entry.src with
    | .path .. => entry
    | .git (subDir? := subDirectory?) .. =>
      let checkout := packages / entry.dirName
      { entry with src := .path (subDirectory?.elim checkout (checkout / ·)) }
  let workspace ← reported directory (own.materializeDeps manifest (overrides := inPlace))
  let byPath := entries.filterMap fun entry => match entry.src with
    | .path .. => some entry.name
    | .git .. => none
  let editable := workspace.packages.filter fun package => package.isRoot || byPath.contains package.baseName
  return { workspace, editable := .ofArray (editable.map (·.keyName)), unfetched? := none }

/-- The project in `directory`. To read a configuration replaces Lean's search path, which is to be set after,
as `Project.enter` does. -/
def Project.load (directory : FilePath) : IO Project := do
  let configuration : Lake.LoadConfig := { lakeEnv := ← lakeEnvironment, wsDir := directory }
  withPackages (← reported directory (Lake.loadWorkspaceRoot configuration))

/-- Makes the project's modules those that Lean finds, and its directory the current one. -/
def Project.enter (project : Project) : IO Unit := do
  let workspace := project.workspace
  searchPathRef.set
    (← ownFirst workspace.root.leanLibDir (workspace.leanPath ++ [workspace.lakeEnv.lean.leanLibDir]))
  IO.Process.setCurrentDir project.directory

/-- An editable module, by its present source and its last build. -/
private structure Source where
  module : Lake.Module
  /-- The modules of the workspace that it imports. A source that is gone, or whose header does not parse, names
  none, and Lake refuses it. -/
  imports : Array Lake.Module
  /-- Whether it is a file of the module system, whose imports are private unless they say otherwise. -/
  isModule : Bool
  /-- What Lake recorded of its last build, if there was one. -/
  build? : Option Lake.BuildMetadata

private def Source.read (workspace : Lake.Workspace) (module : Lake.Module) : IO Source := do
  let header? ← try
      some <$> parseImports' (← IO.FS.readFile module.leanFile) module.leanFile.toString
    catch _ => pure none
  let build? := match (← (Lake.readTraceFile module.traceFile).run?).1 with
    | some (.ok build) => some build
    | _ => none
  return {
    module, build?
    imports := (header?.map (·.imports)).getD #[] |>.filterMap (workspace.findModule? ·.module)
    isModule := header?.any (·.isModule) }

/-- What Lake recorded as the inputs of the last build, below `captions`, one within the other. -/
private def Source.recorded (source : Source) (captions : List String) : Array (String × Json) :=
  captions.foldl (init := (source.build?.map (·.inputs)).getD #[]) fun inputs caption =>
    ((inputs.find? (·.1 == caption)).bind fun (_, inner) => (fromJson? inner).toOption).getD #[]

private def hash? (recorded : Json) : Option Lake.Hash := (fromJson? recorded).toOption

/-- The editable modules that loading `modules` loads by their present sources, each after what it imports. -/
private partial def Project.sourcesFrom (project : Project) (modules : Array Lake.Module) : IO (Array Source) :=
  return (← (modules.forM visit).run (#[], {})).2.1
where
  visit (module : Lake.Module) : StateT (Array Source × NameSet) IO Unit := do
    if (← get).2.contains module.name || !project.edits module then return
    modify fun (found, seen) => (found, seen.insert module.name)
    let source ← Source.read project.workspace module
    source.imports.forM visit
    modify fun (found, seen) => (found.push source, seen)

/-- What `fetch` gives for each of `modules` if Lake may build nothing: nothing for one that Lake would build
again, or that rests on one. What Lake would print of it is dropped. -/
private def withoutBuilding {α : Type} (workspace : Lake.Workspace) (modules : Array Lake.Module)
    (fetch : Lake.Module → Lake.FetchM (Lake.Job α)) : IO (Array (Option α)) := do
  if modules.isEmpty then return #[]
  let started ← IO.mkRef (#[] : Array (Lake.Job α))
  discard <| IO.FS.withIsolatedStreams <| workspace.checkNoBuild do
    let jobs ← modules.mapM fetch
    started.set jobs
    return Lake.Job.mixArray jobs
  let answers ← (← started.get).mapM (·.wait?)
  -- Lake can also fail before it has asked about each module.
  return if answers.size == modules.size then answers else modules.map fun _ => none

/-- The trace of the compiled file `file`, by the hash that Lake keeps beside it where there is one. -/
private def compiledTrace (file : FilePath) : IO Lake.BuildTrace := do
  let hash ← match ← Lake.Hash.load? (file.addExtension "hash") with
    | some hash => pure hash
    | none => return (← (Lake.computeBinFileHash file).toBaseIO).toOption.getD .nil
  return .ofHash hash file.toString

/-- How a record names the hash of all that lies behind an import `module`. -/
private def behindCaption (module : Lake.Module) : String := s!"{module.name} transitive imports (legacy)"

/-- The facets that Lake asks of an imported module, where one that is not editable is what its compiled files on
the disk are, and what lies behind it is what the importers among `sources` recorded.

A record says what the module itself uses of an import, which for a file of the module system is not all that its
importers use. What such a file imports is therefore asked of Lake, and so is a module of which two records
differ: one of the two is out of date, and Lake knows which. -/
private def Project.importFacets (project : Project) (sources : Array Source) :
    IO (Lake.ModuleFacetConfig Lake.Module.inputFacet × Lake.ModuleFacetConfig Lake.Module.metaExportInfoFacet) := do
  let behind : Std.HashMap String (List Lake.Hash) := sources.foldl (init := {}) fun known source =>
    (source.recorded ["deps", "imports"]).foldl (init := known) fun known (caption, recorded) =>
      match hash? recorded with
      | some hash => known.alter caption fun hashes => some ((hashes.getD []).insert hash)
      | none => known
  let recorded (module : Lake.Module) : List Lake.Hash := behind.getD (behindCaption module) []
  let unsettled := sources.flatMap fun source => source.imports.filter fun module =>
    !project.edits module && source.build?.isSome && (source.isModule || (recorded module).length > 1)
  let unsettled := unsettled.toList.eraseDups.toArray
  let answers ← withoutBuilding project.workspace unsettled (·.metaExportInfo.fetch)
  let answered : NameMap Lake.ModuleMetaExportInfo := (unsettled.zip answers).foldl (init := {})
    fun known (module, answer?) => answer?.elim known (known.insert module.name)
  let input : Lake.ModuleFacetConfig Lake.Module.inputFacet :=
    Lake.mkFacetJobConfig (buildable := false) fun module => do
      if project.edits module then return ← Lake.Module.inputFacetConfig.run module
      return .pure {
        path := module.leanFile, trace := .nil, header := { imports := #[], isModule := true }, imports := #[] }
  let exported : Lake.ModuleFacetConfig Lake.Module.metaExportInfoFacet :=
    Lake.mkFacetJobConfig (buildable := false) fun module => do
      if project.edits module then return ← Lake.Module.metaExportInfoFacetConfig.run module
      if let some answer := answered.find? module.name then return .pure answer
      let files := #[
        module.oleanFile, module.oleanServerFile, module.oleanPrivateFile, module.irSigFile, module.irFile]
      let compiled ← (← files.filterM (·.pathExists)).mapM fun file => compiledTrace file
      return .pure {
        srcTrace := .nil, arts := ⟨#[]⟩, allArts := ⟨#[]⟩
        artsTrace := .nil, transTrace := .nil, metaArtsTrace := .nil, metaTransTrace := .nil, allTransTrace := .nil
        irSigArtsTrace := .nil, irSigTransTrace := .nil
        allArtsTrace := compiled.foldl Lake.BuildTrace.mix (.nil s!"{module.name}:importAllArts")
        legacyTransTrace := .ofHash ((recorded module).head?.getD .nil) (behindCaption module) }
  return (input, exported)

/-- The native libraries that each of `sources` was loaded with when it was built, as its record names their
files. A library that is loaded whole stands here as a module of the library's name. -/
private def Project.nativeLibraries (project : Project) (sources : Array Source) : NameMap (Array Lake.Module) :=
  let whole := project.workspace.packages.flatMap (·.leanLibs) |>.map fun library =>
    (library.sharedLibFileName.toString, ({ lib := library, name := library.name } : Lake.Module))
  let single := sources.filterMap fun { module, .. } => module.dynlibFile.fileName.map (·, module)
  let byFileName : Std.HashMap String Lake.Module := .ofList (whole ++ single).toList
  sources.foldl (init := {}) fun known source =>
    known.insert source.module.name <| (source.recorded ["libs", "import dynlibs"]).filterMap fun (file, _) =>
      (FilePath.mk file).fileName.bind byFileName.get?

/-- The project's workspace, in which Lake compares each of `sources` with its record and looks no further than
its imports. Which native libraries a module is loaded with follows from its imports, so that where that has
changed the module is out of date already: here it is what the record says, with each file as it is now. -/
private def Project.asRecorded (project : Project) (sources : Array Source) : IO Lake.Workspace := do
  let (input, exported) ← project.importFacets sources
  let native := project.nativeLibraries sources
  let recorded (module : Lake.Module) : Lake.FetchM (Lake.Job (Array Lake.Module)) :=
    return .pure ((native.find? module.name).getD #[])
  let transitive : Lake.ModuleFacetConfig Lake.Module.transImportsFacet :=
    Lake.mkFacetJobConfig (buildable := false) recorded
  let precompiled : Lake.ModuleFacetConfig Lake.Module.precompileImportsFacet :=
    Lake.mkFacetJobConfig (buildable := false) recorded
  let shared : Lake.LibraryFacetConfig Lake.LeanLib.sharedFacet :=
    Lake.mkFacetJobConfig (buildable := false) fun library => do
      if project.editable.contains library.pkg.keyName then return ← Lake.LeanLib.sharedFacetConfig.run library
      Lake.Job.sync do
        Lake.setTrace (← compiledTrace library.sharedLibFile)
        return { path := library.sharedLibFile, name := library.libName }
  return project.workspace |>.addModuleFacetConfig input |>.addModuleFacetConfig exported
    |>.addModuleFacetConfig transitive |>.addModuleFacetConfig precompiled |>.addLibraryFacetConfig shared

/-- What has happened to a module since it was built. -/
private inductive Happened where
  | changed | unbuilt
  | sourceless (source : FilePath)
  /-- Its own text is as it was. -/
  | behind
  deriving BEq

private def Source.happened (source : Source) : IO Happened := do
  let { module, build?, .. } := source
  unless ← module.leanFile.pathExists do return .sourceless module.leanFile
  unless build?.isSome && (← module.oleanFile.pathExists) do return .unbuilt
  let built? := (source.recorded []).findSome? fun (caption, recorded) =>
    if caption.endsWith ".lean" then hash? recorded else none
  return if built? == some (.ofText (← IO.FS.readFile module.leanFile)) then .behind else .changed

/-- Those of `sources` that `lake build` would build again, each with what has happened to it. -/
private def Project.outdated (project : Project) (sources : Array Source) : IO (Array (Source × Happened)) := do
  let among (workspace : Lake.Workspace) (sources : Array Source) : IO (Array (Source × Happened)) := do
    let answers ← withoutBuilding workspace (sources.map (·.module)) (·.irArts.fetch)
    (sources.zip answers).filterMapM fun (source, answer?) => do
      if answer?.isSome then return none else return some (source, ← source.happened)
  -- An importer of a precompiled library is loaded with the whole of it.
  let libraries := sources.foldl (init := #[]) fun found { module := { lib, .. }, .. } =>
    if lib.shouldPrecompile && !found.any (·.libName == lib.libName) then found.push lib else found
  let within ← project.sourcesFrom (← libraries.flatMapM (·.getModuleArray))
  let found ← among (← project.asRecorded (sources ++ within)) sources
  -- Where no source was edited, only our reading of Lake's records says that something is out of date. A fault in
  -- it would refuse the file for good, whatever its author builds. So Lake is asked again, about everything.
  if found.all (·.2 == .behind) then among project.workspace (found.map (·.1)) else return found

/-- What happened, as a sentence without its period. -/
private def Happened.sentence (modules : List Name) : Happened → String :=
  let names := modules.map (s!"`{·}`")
  let subject := match names.reverse with
    | last :: first :: rest => s!"{", ".intercalate (first :: rest).reverse} and {last}"
    | _ => ", ".intercalate names
  let (has, was, it, rests) := if modules.length == 1 then ("has", "was", "it", "rests")
    else ("have", "were", "they", "rest")
  fun
    | .changed => s!"{subject} {has} changed since {it} {was} built"
    | .unbuilt => s!"{subject} {has} not been built"
    | .sourceless source => s!"{subject} {has} no source: there is no file `{source}`"
    | .behind => s!"{subject} {was} built before something that {it} {rests} on changed"

/-- `text` as one word of a shell command. -/
private def shellWord (text : String) : String :=
  if text.all fun (c : Char) => c.isAlphanum || c.toNat > 127 || "._-/+".contains c then text
  else s!"'{text.replace "'" "'\\''"}'"

/-- Why a file cannot be read against what its project gives it now. -/
inductive ImportFault where
  /-- What it imports is something else, or the project cannot say what it is. `why` says what happened, and then
  what to do. -/
  | outOfDate (why : String)
  /-- The present source of `importer`, which the file imports, directly or not, imports the file itself. -/
  | cycle (importer : Name)
  /-- An import of the file, or of a module that it loads, is spelled otherwise than its source is on the disk. -/
  | misspelled (found : MisspelledImport)

/-- Why the running checker, whose `installation` is `checker`, says nothing of a file at `path` in the project that
imports `imports`, however the project is built, if it does not. -/
private def Project.unfit? (project : Project) (path : FilePath) (imports : Array Name) (checker : FilePath) :
    IO (Option String) := do
  if project.unfetched?.isSome then return project.unfetched?
  let here := s!"the project in `{project.directory}`"
  match project.reader? with
  | none => if imports.any (`ArtaReader).isPrefixOf then
      return some s!"{here} does not require `arta`, so it cannot build a file that imports `ArtaReader`. Add \
        `arta` to its lakefile, run `lake build` there, and check again"
  | some reader => if (← realPath? reader.dir) != some checker then
      let tool := shellWord (reader.dir / "arta-lean").toString
      return some s!"{here} requires another installation of the checker than this one. Run \
        `{tool} check {shellWord path.toString}`"
  let some toolchain ← Lake.ToolchainVer.ofDir? project.directory | return none
  if Lean.toolchain.isEmpty || toolchain == .ofString Lean.toolchain then return none
  return some s!"{here} has the toolchain `{toolchain}`, and this checker was built with `{Lean.toolchain}`. Copy \
    `{checker / "lean-toolchain"}` there, run `lake build` in it, and check again"

/-- What has happened to those of `sources`, or of the modules that they and the file import, that Lake would build
again, and one command that builds them all, if there are any. `direct` is what the file imports itself. The modules
that were edited are named, and not those that are out of date only because they rest on one. -/
private def Project.outOfDate? (project : Project) (direct : Array Lake.Module) (sources : Array Source) :
    IO (Option String) := do
  let outdated ← project.outdated sources
  let absent ← (direct ++ sources.flatMap (·.imports)).filterM fun module =>
    return !project.edits module && !(← module.oleanFile.pathExists)
  if outdated.isEmpty && absent.isEmpty then return none
  let isStale (module : Lake.Module) : Bool := outdated.any (·.1.module == module) || absent.contains module
  let edited := outdated.filter (·.2 != .behind) |>.map fun (source, happened) => (source.module.name, happened)
  let edited := edited ++ absent.map (·.name, Happened.unbuilt)
  -- Where nothing was edited, an import was built again without what rests on it: the first of those is named.
  let named := if !edited.isEmpty then edited else
    outdated.filter (!·.1.imports.any isStale) |>.map fun (source, happened) => (source.module.name, happened)
  let sentences := (named.toList.map (·.2)).eraseDups.map fun kind =>
    kind.sentence ((named.filter (·.2 == kind)).toList.map (·.1)).eraseDups
  -- The command is part of the checker, and is to be built with the reader that it reads files by.
  let staleReader := outdated.any fun (source, _) => project.reader?.any (·.keyName == source.module.pkg.keyName)
  let targets := (if staleReader then ["arta-lean"] else []) ++
    (direct.filter isStale).toList.map (shellWord s!"{·.name}")
  return some s!"{". ".intercalate sentences}. Run `lake build {" ".intercalate targets.eraseDups}` in \
    `{project.directory}`, and check again"

/-- The first of `modules` that Lean would read from another file than the one that Lake builds, if there is one, as
the message of that fault. Lean takes every module below one root from one directory, where Lake asks each package. -/
private def Project.misread? (project : Project) (modules : Array Lake.Module) : IO (Option String) :=
  modules.findSomeM? fun module => do
    let found? := (← (findOLean module.name).toBaseIO).toOption
    if (← found?.bindM realPath?) == (← realPath? module.oleanFile) then return none
    return some s!"the project in `{project.directory}` builds `{module.name}` as `{module.oleanFile}`, and Lean \
      would read `{found?.getD "nothing"}`: two of the project's packages have modules below \
      `{module.name.getRoot}`. Rename those of one package"

/-- Why the file at `path`, the module `file` of the project, cannot be read against its imports `imports` as the
project gives them now, if it cannot. `checker` is the running `installation`. This is the one rule about what a
command that reads a file may read of its imports.

A module that no package has, or that has neither a source nor a compiled file, is a mistake in the file's own
`import`, which Lean reports. -/
def Project.importFault? (project : Project) (path : FilePath) (file : Name) (imports : Array Name)
    (checker : FilePath) : IO (Option ImportFault) := do
  if let some why ← project.unfit? path imports checker then return some (.outOfDate why)
  let direct ← (imports.filterMap project.workspace.findModule?).filterM fun module =>
    module.leanFile.pathExists <||> module.oleanFile.pathExists
  let sources ← project.sourcesFrom direct
  if direct.any (·.name == file) then return some (.cycle file)
  if let some source := sources.find? (·.imports.any (·.name == file)) then return some (.cycle source.module.name)
  let imports := direct.map (none, ·) ++
    sources.flatMap fun source => source.imports.map (some source.module.name, ·)
  let directoryOf : NameMap FilePath := imports.foldl (init := {}) fun known (_, module) =>
    known.insert module.name module.lib.srcDir
  if let some found ← misspelledImport? (fun name => (directoryOf.find? name).toList)
      (imports.map fun (importer?, module) => (importer?, module.name)) then
    return some (.misspelled found)
  if let some why ← project.outOfDate? direct sources then return some (.outOfDate why)
  return (← project.misread? (sources.map (·.module) ++ direct)).map .outOfDate

end ArtaCli
