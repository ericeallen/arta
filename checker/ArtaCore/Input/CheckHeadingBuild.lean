import Lake
import Lake.Load.Workspace
import Lake.Load.Resolve
import Lake.Build.Run

/-! Run Lake's read-only dependency check in its own process: loading a package
configuration installs its own environment and module search path. -/
open Lean Lake

private def gitCheck (directory : System.FilePath) (args : Array String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := "git", cwd := some directory, args
    env := #[("GIT_DIR", none), ("GIT_WORK_TREE", none)]}
  unless out.exitCode == 0 do
    throw <| IO.userError s!"reader files differ from their checked revision in {directory}: {out.stderr.trimAscii}"

private def checkTracked (dir : System.FilePath) (paths : Array String) : IO Unit := do
  for start in [0:paths.size:256] do
    let selected := paths.extract start (start + 256)
    gitCheck dir (#["ls-files", "--error-unmatch", "--"] ++ selected)
    gitCheck dir (#["diff", "--no-ext-diff", "--quiet", "HEAD", "--"] ++ selected)

private abbrev ConfigurationFiles := Array (System.FilePath × System.FilePath)

/-- The only executable package configurations the checker can load are the
files in the release's tracked checkout and its revision-pinned packages. -/
private def releaseConfigurations (directory : System.FilePath) : IO ConfigurationFiles := do
  checkTracked directory #["lakefile.lean", "lake-manifest.json", "lean-toolchain", "correspondence/lakefile.lean"]
  let manifest ← Manifest.load (directory / "lake-manifest.json")
  let packages := directory / manifest.packagesDir?.getD ".lake/packages"
  let mut files := #[(directory, ← IO.FS.realPath (directory / "lakefile.lean"))]
  for entry in manifest.packages do
    let (repo, dir) ← match entry.src with
      | .git _ revision _ subDir => do
        let repo ← IO.FS.realPath (packages / entry.dirName)
        unless (← (GitRepo.mk repo).getHeadRevision?) == some revision do
          throw <| IO.userError s!"release dependency {entry.name} differs from its pinned revision"
        pure (repo, subDir.elim repo (repo / ·))
      | .path _ true =>
        throw <| IO.userError s!"copied dependency outside the release checkout: {entry.name}"
      | .path rel false => do
        let dir ← IO.FS.realPath (directory / rel)
        unless entry.name == `artaSemantics && dir == (← IO.FS.realPath (directory / "correspondence")) do
          throw <| IO.userError s!"path dependency outside the release reader: {entry.name}"
        pure (directory, dir)
    let file ← IO.FS.realPath (← realConfigFile (dir / entry.configFile))
    checkTracked repo #[(relPathFrom repo file).toString]
    files := files.push (← IO.FS.realPath dir, file)
  return files

private def checkedConfig (approved : ConfigurationFiles) (name : String) (cfg : LoadConfig) :
    LogIO LoadConfig := do
  let ⟨resolved, _⟩ ← resolveConfigFile name cfg
  if resolved.configLang? == some .lean then
    unless approved.contains (← IO.FS.realPath resolved.pkgDir, ← IO.FS.realPath resolved.configFile) do
      error s!"the checker reads book build configuration only in the declarative TOML form: {resolved.configFile}"
  return resolved

/-- Read the installed packages. The normal Lake loader may fetch, check out or
replace a dependency before it even starts a `--no-build` check. -/
private def installedWorkspace (config : LoadConfig) (approved : ConfigurationFiles) (release := false) :
    LoggerIO Workspace := do
  let ws ← loadWorkspaceRoot (← checkedConfig (if release then approved else #[]) "[root]" config)
  if ws.root.depConfigs.isEmpty then return ws
  let manifest ← Manifest.load ws.manifestFile
  let packagesDir := manifest.packagesDir?.getD ws.relPkgsDir
  let overrides ← if release then pure #[] else Manifest.tryLoadEntries ws.packageOverridesFile
  let entries := (manifest.packages ++ overrides).foldl (init := mkNameMap PackageEntry)
    fun entries entry => entries.insert entry.name entry
  let localEntries ← entries.toList.mapM fun (_, entry) => do
    let dir ← match entry.src with
      -- The source path is not the installed package when Lake copies a dependency.
      | .path _ true => error s!"cannot check a copied path dependency: {entry.name}"
      | .path dir false => pure dir
      | .git _ rev _ subDir => do
        let dir := packagesDir / entry.dirName
        unless (← (GitRepo.mk (ws.dir / dir)).getHeadRevision?) == some rev do
          error s!"{entry.name}: installed dependency differs from the manifest"
        pure (subDir.elim dir (dir / ·))
    let cfg ← checkedConfig approved entry.name.toString {
      lakeEnv := config.lakeEnv, wsDir := ws.dir, relPkgDir := dir, relConfigFile := entry.configFile }
    return {entry with src := .path dir, configFile := cfg.relConfigFile}
  ws.materializeDeps manifest (overrides := localEntries.toArray)

private def loadCheckedWorkspace (config : LoadConfig) (approved : ConfigurationFiles)
    (release := false) : IO Workspace := do
  let (result, log) ← (installedWorkspace config approved release).captureLog
  let some ws := result
    | throw <| IO.userError (log.entries.back?.map (·.message) |>.getD "cannot load the workspace")
  return ws

/-- The roles and content hashes of the files Lake chose for each import in
the build whose dependency trace is checked below. An import may have public,
server and private olean parts, plus IR. Legacy modules have one olean. -/
private abbrev ImportHashes := NameMap (Array (Array Hash))

private structure CompiledInputs where
  depHash : Hash
  setup : ModuleSetup
  imports : ImportHashes
  ownArtifacts : Array (Array Artifact)
  libraries : Array (System.FilePath × Hash)

private def compiledImports (ws : Workspace) (mod : Lake.Module) :
    FetchM (Job CompiledInputs) := do
  discard <| (← (mod.facet `olean).fetch).await
  let own ← (← mod.irArts.fetch).await
  let ownArtifacts := #[#[some own.olean, own.oleanServer?, own.oleanPrivate?].filterMap id,
    #[own.irSig?, own.ir?].filterMap id].filter (!·.isEmpty)
  let depHash ← (← mod.depHash.fetch).await
  let setup ← (← mod.setup.fetch).await
  let mut hashes := {}
  for (name, selected) in setup.importArts.toList do
    let some dep := ws.findModule? name | error s!"import {name} is outside the declaring workspace"
    let outputs ← (← dep.irArts.fetch).await
    let files := #[some outputs.olean, outputs.oleanServer?, outputs.oleanPrivate?,
      outputs.irSig?, outputs.ir?].filterMap id
    let groups ← selected.toArrays.mapM fun group => group.mapM fun path => do
      let some file := files.find? (·.path == path) | error s!"unrecorded artifact for import {name}"
      return file.hash
    hashes := hashes.insert name groups
  let selected := setup.dynlibs ++ setup.plugins.map (·.path)
  let mut libraries := #[]
  for pkg in ws.packages do
    for lib in pkg.leanLibs do
      if selected.contains lib.sharedLibFile then
        let job ← lib.shared.fetch
        let artifact ← job.await
        unless artifact.path == lib.sharedLibFile do
          error s!"shared library differs from its configured artifact: {lib.name}"
        libraries := libraries.push (artifact.path, job.getTrace.hash)
  return Job.pure {depHash, setup, imports := hashes, ownArtifacts, libraries}

/-- Lake adds its own runtime on macOS. Its canonical path belongs to the
pinned toolchain. Package libraries carry independent Lake artifact hashes. -/
private def verifyLibraries (setup : ModuleSetup) (expected : Array (System.FilePath × Hash))
    (lean : LeanInstall) : IO Unit := do
  let runtime := (LakeInstall.ofLean lean).sharedLib
  let canonical := (LakeInstall.ofLean {lean with sysroot := ← IO.FS.realPath lean.sysroot}).sharedLib
  for path in setup.dynlibs ++ setup.plugins.map (·.path) do
    if path == runtime then
      unless (← IO.FS.realPath path) == canonical do
        throw <| IO.userError s!"toolchain runtime is outside its canonical sysroot: {path}"
    else
      let some (_, hash) := expected.find? (fun (p, _) => p == path)
        | throw <| IO.userError s!"native library has no verified Lake artifact: {path}"
      unless (← computeBinFileHash path) == hash do
        throw <| IO.userError s!"native library differs from the compiled input: {path}"

/-- Check the exact setup the frontend will use. In particular, the hashes
come from Lake's transitive import jobs, independently of the paths in that setup. -/
private def verifySetup (actual canonical : ModuleSetup) (hashes : ImportHashes) : IO Unit := do
  for (name, _) in actual.importArts.toList do
    unless hashes.contains name do throw <| IO.userError s!"unrecorded import {name}"
  for (name, expected) in hashes.toList do
    let some files := actual.importArts.find? name | throw <| IO.userError s!"missing import {name}"
    unless files.toArrays.map Array.size == expected.map Array.size do
      throw <| IO.userError s!"artifact roles differ for import {name}"
    for group in files.toArrays, groupHashes in expected do
      for file in group, expectedHash in groupHashes do
        unless (← file.pathExists) && (← computeBinFileHash file) == expectedHash do
          throw <| IO.userError s!"artifact for import {name} differs from the compiled input: {file}"
  unless toJson {actual with importArts := {}} == toJson {canonical with importArts := {}} do
    throw <| IO.userError "module setup differs from the compilation"

/-- Package names come from the release's revision pins. The two local reader
libraries belong to the same checkout as the checker. Other modules in the
root package, including its books, are outside the reader. -/
private def readerLibrary (release : Workspace) (pins : NameSet) (lib : LeanLib) : Bool :=
  if lib.pkg.baseName == release.root.baseName then lib.name == `ArtaReader
  else lib.pkg.baseName == `artaSemantics || pins.contains lib.pkg.baseName

/-- Lake chooses the library and the artifact roles in the release checkout.
Compare the actual bytes supplied to the reader against the release jobs.
This process never loads the book's Lake configuration. -/
private def readerModules (release : Workspace) (setup : ModuleSetup) (pins : NameSet)
    (lean : LeanInstall) : FetchM (Job (Array Name)) := do
  let mut trusted := #[]
  let mut sources : NameMap (Array String) := {}
  for (name, selections) in setup.importArts.toList do
    let some mod := release.findModule? name | continue
    unless readerLibrary release pins mod.lib do continue
    let outputs ← (← mod.irArts.fetch).await
    let files := #[some outputs.olean, outputs.oleanServer?, outputs.oleanPrivate?,
      outputs.irSig?, outputs.ir?].filterMap id
    for group in selections.toArrays do
      for path in group do
        let some file := files.find? (·.path.fileName == path.fileName)
          | error s!"unrecognized reader artifact for {name}: {path}"
        unless (← computeBinFileHash path) == file.hash do
          error s!"reader artifact for {name} differs from the release's compiled input: {path}"
    sources := sources.insert mod.pkg.keyName ((sources.find? mod.pkg.keyName).getD #[] |>.push mod.relLeanFile.toString)
    trusted := trusted.push name
  for pkg in release.packages do
    if let some paths := sources.find? pkg.keyName then
      checkTracked pkg.dir (paths.push pkg.relConfigFile.toString)
  let mut libraries := #[]
  let selected := setup.dynlibs ++ setup.plugins.map (·.path)
  for pkg in release.packages do
    for lib in pkg.leanLibs do
      if readerLibrary release pins lib then
        let paths := selected.filter (·.fileName == lib.sharedLibFile.fileName)
        unless paths.isEmpty do
          let job ← lib.shared.fetch
          discard <| job.await
          libraries := libraries ++ paths.map (·, job.getTrace.hash)
  verifyLibraries setup libraries lean
  return Job.pure trusted

/-- Check every olean part and its IR before any initializer from the book
can run in the heading reader. These are the same two attributes the native
loader uses to identify initialization code. -/
private def checkImportedInitializers (setup : ModuleSetup) (readers : NameSet) : IO Unit := do
  for (name, selections) in setup.importArts.toList do
    if readers.contains name then continue
    for group in selections.toArrays do
      for (data, _) in ← readModuleDataParts group do
        for (extension, entries) in data.entries do
          if !entries.isEmpty && (extension == regularInitAttr.ext.name || extension == builtinInitAttr.ext.name) then
            throw <| IO.userError s!"heading closure: initializer in {name} is outside the release's reader"

def main (args : List String) : IO Unit := do
  let (elan, some lean, some lake) ← findInstall? | throw <| IO.userError "missing Lake installation"
  let lakeEnv ← IO.ofExcept (← (Lake.Env.compute lake lean elan).toBaseIO)
  let (recorded, compiler, actual) : Hash × String × ModuleSetup ← IO.ofExcept <|
    (Json.parse (← (← IO.getStdin).readToEnd)) >>= fromJson?
  unless compiler == Lean.githash && compiler == lean.githash do
    throw <| IO.userError "the running compiler differs from the recorded toolchain"
  let some releaseDir := args.getLast? | throw <| IO.userError "expected the release checkout"
  let releaseDir ← IO.FS.realPath releaseDir
  let approved ← releaseConfigurations releaseDir
  if args.length == 2 && (args.head? == some "--reader" || args.head? == some "--reader-input") then
    let release ← loadCheckedWorkspace {lakeEnv, wsDir := releaseDir} approved (release := true)
    let manifest ← Manifest.load release.manifestFile
    let mut pins := {}
    for entry in manifest.packages do
      let some pkg := release.packages.find? (·.baseName == entry.name)
        | throw <| IO.userError s!"release package is absent: {entry.name}"
      match entry.src with
      | .git _ rev .. =>
        unless (← (GitRepo.mk pkg.dir).getHeadRevision?) == some rev do
          throw <| IO.userError s!"the release's {entry.name} differs from the pinned revision {rev}"
        pins := pins.insert entry.name
      | .path .. =>
        if entry.name == `artaSemantics then
          unless (← IO.FS.realPath pkg.dir) == (← IO.FS.realPath (releaseDir / "correspondence")) do
            throw <| IO.userError "correspondence package is outside the release checkout"
    let modules ← release.runBuild (readerModules release actual pins lean) {noBuild := true}
    checkImportedInitializers actual (NameSet.ofList modules.toList)
    if args.head? == some "--reader-input" then
      -- Lake includes a library directory for each package, even when no
      -- module from that package was built. Only existing roots can supply an import.
      let roots ← (release.leanPath.map (releaseDir / ·)).filterM (·.isDir)
      let paths ← roots.mapM IO.FS.realPath
      IO.println (toJson (modules, paths)).compress
    else IO.println (toJson modules).compress
    return
  let [name, artifact, _] := args | throw <| IO.userError "expected a module, its olean and the release checkout"
  let dir ← IO.currentDir
  let ws ← loadCheckedWorkspace {lakeEnv, wsDir := dir} approved (release := (← IO.FS.realPath dir) == releaseDir)
  let some mod := ws.root.findModule? name.toName | throw <| IO.userError "module outside declaring package"
  unless (← IO.FS.realPath mod.oleanFile) == (← IO.FS.realPath artifact) do
    throw <| IO.userError "Lake's module differs from the imported olean"
  unless mod.weakLeanArgs.isEmpty do
    throw <| IO.userError s!"untraced weakLeanArgs: {mod.weakLeanArgs}"
  let compiled ← try ws.runBuild (compiledImports ws mod) {noBuild := true}
    catch e => throw <| IO.userError s!"module or transitive import is out of date: {e}"
  unless recorded == compiled.depHash do throw <| IO.userError "module or transitive import is out of date"
  verifySetup actual compiled.setup compiled.imports
  verifyLibraries actual compiled.libraries lean
  let groups ← compiled.ownArtifacts.mapM fun group => group.mapM fun artifact => do
    unless (← computeBinFileHash artifact.path) == artifact.hash do
      throw <| IO.userError s!"the module artifact differs from the build output: {artifact.path}"
    IO.FS.realPath artifact.path
  IO.println (toJson groups).compress
