import ArtaCore.Input.Release
import ArtaCore.Input.ImportedRegistrations
import ArtaCore.Input.FrozenReadings
import ArtaCore.Input.FrozenParts
import Lake.Build.Common
import Lake.Build.Run
import Lake.Config.InstallPath

/-! A heading handle addresses the native frontend of its declaring module.
The frontend verifies the complete compiled input before answering any query. -/
namespace ArtaCore.Input.Parser
open Lean Elab

private def checkBuild (dir : System.FilePath) (args : Array String) (buildHash : Lake.Hash)
    (setup : ModuleSetup) : IO String := do
  let lean : Lake.LeanInstall := {sysroot := ← findSysroot}
  let lake := Lake.LakeInstall.ofLean lean
  let out ← IO.FS.withTempFile fun handle checker => do
    handle.putStr (include_str "CheckHeadingBuild.lean")
    handle.flush
    IO.Process.output {
      cmd := lean.lean.toString
      args := #[s!"--load-dynlib={lake.sharedLib}", "--run", checker.toString] ++ args.push releaseCheckout
      cwd := some dir
      env := #[("GIT_DIR", none), ("GIT_WORK_TREE", none), ("LEAN_PATH", none), ("LEAN_SRC_PATH", none)] }
      (some (toJson (buildHash, Lean.githash, setup)).compress)
  if out.exitCode == Lake.noBuildCode then
    throw <| IO.userError "module or transitive import is out of date"
  unless out.exitCode == 0 do
    throw <| IO.userError (out.stderr ++ out.stdout).trimAscii.toString
  return out.stdout

/-- Only the release process, which never loads a book's configuration,
can identify trusted reader modules. Core modules come directly from the
canonical installation whose compiler revision was checked in the trace. -/
private def verifiedReader (buildHash : Lake.Hash) (setup : ModuleSetup) : IO (NameSet × SearchPath) := do
  let result ← checkBuild releaseCheckout #["--reader-input"] buildHash setup
  let (names, paths) : Array Name × SearchPath ← IO.ofExcept (Json.parse result >>= fromJson?)
  return (NameSet.ofList names.toList, paths)

private structure CompiledInput where
  fileName : String
  source : String
  setup : ModuleSetup
  olean : System.FilePath
  hash : Lake.Hash
  groups : Array (Array System.FilePath)

/-- Read the exact source once and compare those same bytes and the imported olean with
Lake's successful compilation trace. The saved setup supplies the compiler options and
import artifacts. A loose source or an olean with no build trace cannot supply this evidence. -/
private def compiledInput (mod : Name) : IO CompiledInput := do
  let failInput (reason : String) := IO.userError
    s!"heading closure: {mod}'s source cannot be shown to be the compiled input: {reason}"
  let (olean, bytes, setup) ← corpusInput mod
  let relative := System.mkFilePath (mod.components.map toString)
  let traceFile := olean.withExtension "trace"
  unless ← traceFile.pathExists do throw <| failInput "missing Lake build trace"
  let .ok trace := Lake.BuildMetadata.parse (← IO.FS.readFile traceFile)
    | throw <| failInput "unreadable Lake build trace"
  let compiler := s!"Lean {Lean.versionStringCore}, commit {Lean.githash}"
  unless !Lean.githash.isEmpty && (trace.inputs.filter (fun (key, _) => key.startsWith "Lean ")) ==
      #[(compiler, toJson (Lake.pureHash Lean.githash))] do
    throw <| failInput s!"the running compiler differs from the recorded toolchain: {compiler}"
  let #[(source, expected)] := trace.inputs.filter (fun (key, _) => key.endsWith ".lean")
    | throw <| failInput "no unique source in the Lake build trace"
  let sourcePath : System.FilePath := source
  unless sourcePath == (System.FilePath.mk releaseCheckout) / relative.addExtension "lean" do
    throw <| IO.userError s!"outside this release's checked corpus: {source}"
  unless toJson (Lake.Hash.ofText bytes) == expected do throw <| failInput "source changed since compilation"
  let outputs := trace.outputs?.getD .null
  let compiled := (Lake.Hash.ofByteArray (← IO.FS.readBinFile olean)).hex ++ ".olean"
  let savedOLean := (outputs.getObjVal? "o" >>= (·.getArr?)).toOption.bind (·[0]?)
  unless savedOLean == some (toJson compiled) do
    throw <| failInput "the olean differs from the build output"
  unless setup.name == mod do throw <| failInput s!"setup names {setup.name}"
  let optionInputs := setup.options.values.foldl (init := #[]) fun result name value =>
    let flag := (LeanOption.mk name value).asCliArg
    result.push (flag, toJson (Lake.pureHash flag))
  let saved := trace.inputs.toList.lookup "options"
  let expectedOpts := if optionInputs.isEmpty then toJson Lake.Hash.nil else toJson optionInputs
  unless saved == some expectedOpts do throw <| failInput "compiler options differ from the trace"
  unless trace.inputs.any (fun (caption, _) => caption == "Module.leanArgs: #[]") do
    throw <| failInput "additional Lean arguments are unavailable in the module setup"
  -- Lake records strong arguments in the trace, but weak arguments only in
  -- its compiler invocation. A subsequent configuration edit can remove them.
  let invocation := trace.log.entries.find? fun entry => entry.message.contains s!" {source} -o "
  unless invocation.any (fun entry => entry.message.contains s!"/bin/lean {source} -o ") do
    throw <| failInput "untraced compiler input (weakLeanArgs) or missing compiler invocation"
  let groups ← try
    let olean ← IO.FS.realPath olean
    IO.ofExcept <| Json.parse (← checkBuild releaseCheckout #[mod.toString, olean.toString] trace.depHash setup) >>= fromJson?
  catch e => throw <| failInput (toString e)
  return {fileName := source, source := bytes, setup, olean, hash := trace.depHash, groups}

open scoped HeadingWire

private abbrev ReaderProcess := IO.Process.Child {stdin := .piped, stdout := .piped}

private def receive (worker : ReaderProcess) : HeadingReaderM Json := do
  let line ← worker.stdout.getLine
  if line.isEmpty then throwThe IO.Error <| .userError s!"the declaring module's heading reader exited with code {← worker.wait}"
  let response : HeadingReply ← IO.ofExcept (Json.parse line >>= fromJson?)
  response.result

private def send (worker : ReaderProcess) (message : Json) : HeadingReaderM Json := do
  worker.stdin.putStrLn message.compress
  worker.stdin.flush
  receive worker

private structure ReadModule where
  hash : Lake.Hash
  olean : System.FilePath
  registrations : Array BookRegistration
  origins : Array ModuleReplay.NotationOrigin
  process : Std.Mutex ReaderProcess

private def startModule (data : ModuleReadingInput) (paths : SearchPath) (hash : Lake.Hash) :
    HeadingReaderM ReadModule := do
  let (reader, preparation) := if data.readers.contains `ArtaReader.Standing then
      ("StandingWorker", " ArtaCore.Input.prepareStanding")
    else if data.readers.contains `ArtaReader.Theorems then
      ("StatementWorker", " (fun i => ArtaCore.Input.prepareStatements i)")
    else ("HeadingWorker", "")
  let lib := (← findSysroot) / "bin" / "lean"
  let shared := data.setup.dynlibs.map (fun path => s!"--load-dynlib={path}")
  let plugins := data.setup.plugins.map fun p => "--plugin=" ++ p.path.toString ++ (p.initFn?.map ("=" ++ ·)).getD ""
  IO.FS.withTempFile fun handle script => do
    handle.putStr s!"import ArtaCore.Input.{reader}\ndef main : IO Unit := ArtaCore.Input.serveHeadings{preparation}\n"
    handle.flush
    let child ← IO.Process.spawn {
      cmd := lib.toString, args := shared ++ plugins ++ #["--run", script.toString], cwd := some releaseCheckout,
      stdin := .piped, stdout := .piped,
      env := #[("LEAN_PATH", some paths.toString), ("LEAN_SRC_PATH", none), ("GIT_DIR", none), ("GIT_WORK_TREE", none)] }
    let (initialized, ()) ← tryFinally' (do
      let origins ← IO.ofExcept (fromJson? (← send child (toJson data)))
      let process ← Std.Mutex.new child
      pure {hash, olean := data.olean, registrations := data.registrations, origins, process : ReadModule})
      fun result => do
      if result.isNone then
        try child.kill catch _ : IO.Error => pure ()
        discard <| child.wait
    return initialized

private initialize moduleReaders : EnvExtension (Option (Std.Mutex (NameMap ReadModule))) ←
  registerEnvExtension (some <$> Std.Mutex.new {})

/-- A prerequisite that exports an executable registration is authenticated in
its own frontend first. An import cycle cannot supply its own provenance. -/
private partial def readModule (mod : Name) (seen : NameSet)
    (expected : Option System.FilePath := none) : StateT (NameMap ReadModule) HeadingReaderM ReadModule := do
  if seen.contains mod then throwThe IO.Error <| .userError s!"cycle in the compiled inputs of {mod}"
  let input ← compiledInput mod
  let {setup, olean, hash, ..} := input
  if let some file := expected then
    unless (← IO.FS.realPath olean) == (← IO.FS.realPath file) do
      throwThe IO.Error <| .userError s!"the origin of a registration from {mod} has a different compiled input"
  if let some stored := (← get).find? mod then
    unless stored.hash == hash && stored.olean == olean do
      throwThe IO.Error <| .userError s!"the module {mod} was rebuilt after loading its headings"
    return stored
  let (readers, paths) ← verifiedReader hash setup
  let mut imported := #[]
  for (name, artifacts) in setup.importArts.toList do
    if readers.contains name then continue
    let entries ← unsafe compiledRegistrations name artifacts.toArrays
    if !entries.isEmpty then
      let some file := artifacts.olean? | throwThe IO.Error <| .userError s!"missing defining artifact of {name}"
      let defining ← try readModule name (seen.insert mod) (some file)
        catch e : IO.Error =>
          throwThe IO.Error <| .userError s!"cannot verify the declarative origin of registrations {entries.map (·.handler)} from {name}: {e}"
      for e in entries do
        unless defining.registrations.contains e do
          throwThe IO.Error <| .userError s!"registration {e.handler} from {name} differs from its verified defining module"
      imported := imported ++ defining.origins
  let own ← unsafe compiledRegistrations mod input.groups
  let data : ModuleReadingInput := {
    setup, olean
    fileName := input.fileName
    source := input.source
    readers := readers.toList.toArray
    importedNotations := imported
    registrations := own
    layouts := toJson frozenReadings.layouts
    partRules := importedPartRules }
  let reader ← startModule data paths hash
  modify (·.insert mod reader)
  return reader

structure HeadingClosure where
  private mk ::
  target : Name
  private process : Std.Mutex ReaderProcess

private def HeadingClosure.request (c : HeadingClosure) (q : HeadingQuery) : MetaM Json :=
  HeadingReaderM.runMeta <| c.process.atomically do
    send (← get) (toJson ({target := c.target, query := q} : HeadingRequest))

def HeadingClosure.declares (c : HeadingClosure) (n : Name) : MetaM Bool := do
  IO.ofExcept (fromJson? (← c.request (.name (.declaration n))))

def HeadingClosure.nameOfType (c : HeadingClosure) (spelling expected : Name) : MetaM Bool := do
  IO.ofExcept (fromJson? (← c.request (.name (.nameOfType spelling expected))))

/-- Read the constant and the inserted constant arguments of a single identifier. -/
def HeadingClosure.nameApplication (c : HeadingClosure) (spelling : Name) : MetaM (Name × Array Name) := do
  IO.ofExcept (fromJson? (← c.request (.name (.nameApplication spelling))))

def HeadingClosure.sectionVariableCount (c : HeadingClosure) : MetaM Nat := do
  IO.ofExcept (fromJson? (← c.request (.name .sectionVariableCount)))

def HeadingClosure.boolOption (c : HeadingClosure) (name : Name) : MetaM Bool := do
  IO.ofExcept (fromJson? (← c.request (.name (.boolOption name))))

def HeadingClosure.termKinds (c : HeadingClosure) (source : String) : MetaM (Array Name) := do
  IO.ofExcept (fromJson? (← c.request (.name (.termKinds source))))

def HeadingClosure.standing (c : HeadingClosure) : MetaM (Array StandingName) := do
  IO.ofExcept (fromJson? (← c.request .standing))

def HeadingClosure.parsePrefix (c : HeadingClosure) (source : String) : MetaM (Syntax × String.Pos.Raw) := do
  let (tree, pos) : Json × Nat ← IO.ofExcept (fromJson? (← c.request (.parsePrefix source)))
  return (← IO.ofExcept (headingSyntaxFromJson source tree), ⟨pos⟩)

def HeadingClosure.readStatement (c : HeadingClosure) (source : String) (count : Nat) (i : Interface) :
    MetaM HeadingBinders := do
  IO.ofExcept (fromJson? (← c.request (.verify source false count (.ofInterface i))))

def HeadingClosure.parts (c : HeadingClosure) (source : String) (descriptors : Array String)
    (count : Nat) (i : Interface) : MetaM PartPlan := do
  IO.ofExcept (fromJson? (← c.request (.parts source descriptors count (.ofInterface i))))

/-- Identify the actual declaring command in the verified native replay. A
library's stored declaration ranges play no part in the lookup. -/
def theoremClosure (target : Name) : MetaM HeadingClosure := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? target | throwError "outside this release's checked corpus: {target} has no declaring module"
  let mod := env.header.moduleNames[idx.toNat]!
  let some cache := moduleReaders.getState env | throwError "heading closure: module cache is unavailable"
  let reader ← HeadingReaderM.runMeta <| cache.atomically do
    let (reader, updated) ← (readModule mod {}).run (← get)
    set updated
    return reader
  let loaded ← getConstInfo target
  let compiled ← readModuleDataParts #[reader.olean]
  unless compiled.any (fun (part, _) => part.constants.any fun decl =>
      decl.name == target && decl.levelParams == loaded.levelParams && decl.type.equal loaded.type) do
    throwError "heading closure: the loaded declaration {target} differs from its verified compiled module"
  let closure : HeadingClosure := ⟨target, reader.process⟩
  discard <| closure.request .declaration
  return closure

end ArtaCore.Input.Parser
