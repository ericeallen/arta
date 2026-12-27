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
private abbrev ClosedReader := IO.Process.Child {stdin := .null, stdout := .piped}

private def readerShutdownGraceMs : Nat := 2000
private def readerKillWaitMs : Nat := 5000

private def detachStdin (child : ReaderProcess) : IO ClosedReader := do
  let (_, closed) ← child.takeStdin
  return closed

private structure OwnedReader where
  mod : Name
  process : Std.Mutex (Option ReaderProcess)

private structure ReadModule where
  hash : Lake.Hash
  olean : System.FilePath
  registrations : Array BookRegistration
  origins : Array ModuleReplay.NotationOrigin
  owned : OwnedReader

private structure ReaderRegistry where
  modules : NameMap ReadModule := {}
  children : Array OwnedReader := #[]

/-- Start one heading reader process and immediately record it with the module cache so
`closeModuleReaders` owns it on every exit path, including failed initialization or
temporary-script removal. -/
private def spawnReader (mod : Name) (cmd : String) (args : Array String)
    (cwd : Option System.FilePath) (env : Array (String × Option String)) :
    Std.AtomicT ReaderRegistry HeadingReaderM OwnedReader := do
  let child ← IO.Process.spawn { cmd, args, cwd, stdin := .piped, stdout := .piped, env }
  let process ← Std.Mutex.new (some child)
  let owned : OwnedReader := { mod, process }
  modify fun state => { state with children := state.children.push owned }
  return owned

/-- What `owned` answers to `message`. If it gives no answer it is closed, and the error says how it ended:
for a process that a signal ended, `wait` gives 128 and the signal's number. -/
private def send (owned : OwnedReader) (message : Json) : HeadingReaderM HeadingReply :=
  owned.process.atomically do
    let some reader ← get
      | throwThe IO.Error <| .userError s!"the heading reader of {owned.mod} has been closed"
    let line ← try
        reader.stdin.putStrLn message.compress
        reader.stdin.flush
        reader.stdout.getLine
      catch _ : IO.Error => pure ""  -- A reader that has ended does not take the message.
    unless line.isEmpty do return ← IO.ofExcept (Json.parse line >>= fromJson?)
    set (none : Option ReaderProcess)
    -- One that lives on without its streams must not be waited for.
    try reader.kill catch _ : IO.Error => pure ()
    let status ← reader.wait
    let how := if status > 128 then s!"was ended by signal {status - 128}" else s!"ended with exit status {status}"
    throwThe IO.Error <| .userError s!"the heading reader of {owned.mod} {how} before it answered"

private def startModule (mod : Name) (data : ModuleReadingInput) (paths : SearchPath) (hash : Lake.Hash) :
    Std.AtomicT ReaderRegistry HeadingReaderM ReadModule := do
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
    let owned ← spawnReader mod lib.toString (shared ++ plugins ++ #["--run", script.toString])
      (some releaseCheckout)
      #[("LEAN_PATH", some paths.toString), ("LEAN_SRC_PATH", none), ("GIT_DIR", none), ("GIT_WORK_TREE", none)]
    -- No text has been sent yet: what the reader refuses here is a fault of the module as it was built.
    let origins ← match ← send owned (toJson data) with
      | .refused reason => throwThe IO.Error <| .userError reason
      | reply => IO.ofExcept (fromJson? (← reply.result))
    return { hash, olean := data.olean, registrations := data.registrations, origins, owned }

private initialize moduleReaders : EnvExtension (Option (Std.Mutex ReaderRegistry)) ←
  registerEnvExtension (some <$> Std.Mutex.new {})

/-- A prerequisite that exports an executable registration is authenticated in
its own frontend first. An import cycle cannot supply its own provenance. -/
private partial def readModule (mod : Name) (seen : NameSet)
    (expected : Option System.FilePath := none) :
    Std.AtomicT ReaderRegistry HeadingReaderM ReadModule := do
  if seen.contains mod then throwThe IO.Error <| .userError s!"cycle in the compiled inputs of {mod}"
  let input ← compiledInput mod
  let {setup, olean, hash, ..} := input
  if let some file := expected then
    unless (← IO.FS.realPath olean) == (← IO.FS.realPath file) do
      throwThe IO.Error <| .userError s!"the origin of a registration from {mod} has a different compiled input"
  if let some stored := (← get).modules.find? mod then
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
  let reader ← startModule mod data paths hash
  modify fun state => { state with modules := state.modules.insert mod reader }
  return reader

structure HeadingClosure where
  private mk ::
  target : Name
  private reader : OwnedReader

/-- The reader's answer to `q`, as `read` takes it. An answer that `read` does not take is a fault. -/
private def HeadingClosure.request {α : Type} (c : HeadingClosure) (q : HeadingQuery)
    (read : Json → Except String α) : MetaM α :=
  HeadingReaderM.runMeta do
    let reply ← send c.reader (toJson ({target := c.target, query := q} : HeadingRequest))
    IO.ofExcept (read (← reply.result))

def HeadingClosure.declares (c : HeadingClosure) (n : Name) : MetaM Bool :=
  c.request (.name (.declaration n)) fromJson?

def HeadingClosure.nameOfType (c : HeadingClosure) (spelling expected : Name) : MetaM Bool :=
  c.request (.name (.nameOfType spelling expected)) fromJson?

/-- Read the constant and the inserted constant arguments of a single identifier. -/
def HeadingClosure.nameApplication (c : HeadingClosure) (spelling : Name) : MetaM (Name × Array Name) :=
  c.request (.name (.nameApplication spelling)) fromJson?

def HeadingClosure.sectionVariableCount (c : HeadingClosure) : MetaM Nat :=
  c.request (.name .sectionVariableCount) fromJson?

def HeadingClosure.boolOption (c : HeadingClosure) (name : Name) : MetaM Bool :=
  c.request (.name (.boolOption name)) fromJson?

def HeadingClosure.termKinds (c : HeadingClosure) (source : String) : MetaM (Array Name) :=
  c.request (.name (.termKinds source)) fromJson?

/-- The first line of the heading the theorem was reviewed under. -/
def HeadingClosure.firstLine (c : HeadingClosure) : MetaM String :=
  c.request .firstLine fromJson?

def HeadingClosure.standing (c : HeadingClosure) : MetaM (Array StandingName) :=
  c.request .standing fromJson?

def HeadingClosure.parsePrefix (c : HeadingClosure) (source : String) : MetaM (Syntax × String.Pos.Raw) :=
  c.request (.parsePrefix source) fun answer => do
    let (tree, pos) : Json × Nat ← fromJson? answer
    return (← headingSyntaxFromJson source tree, ⟨pos⟩)

def HeadingClosure.convertPeriods (c : HeadingClosure) (source : String) : MetaM HeadingConversion :=
  c.request (.convertPeriods source) fromJson?

def HeadingClosure.readStatement (c : HeadingClosure) (source : String) (count : Nat) (i : Interface) :
    MetaM HeadingBinders :=
  c.request (.verify source false count (.ofInterface i)) fromJson?

def HeadingClosure.parts (c : HeadingClosure) (source : String) (descriptors : Array String)
    (count : Nat) (i : Interface) : MetaM PartPlan :=
  c.request (.parts source descriptors count (.ofInterface i)) fromJson?

/-- Identify the actual declaring command in the verified native replay. A
library's stored declaration ranges play no part in the lookup. -/
def theoremClosure (target : Name) : MetaM HeadingClosure := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? target | throwError "outside this release's checked corpus: {target} has no declaring module"
  let mod := env.header.moduleNames[idx.toNat]!
  let loaded ← getConstInfo target
  let reader ← HeadingReaderM.runMeta do
    let some cache := moduleReaders.getState env
      | throwThe IO.Error <| .userError "heading closure: module cache is unavailable"
    let reader ← cache.atomically (readModule mod {})
    let compiled ← readModuleDataParts #[reader.olean]
    unless compiled.any (fun (part, _) => part.constants.any fun decl =>
        decl.name == target && decl.levelParams == loaded.levelParams && decl.type.equal loaded.type) do
      throwThe IO.Error <| .userError
        s!"heading closure: the loaded declaration {target} differs from its verified compiled module"
    return reader
  let closure : HeadingClosure := ⟨target, reader.owned⟩
  closure.request .declaration fun _ => return ()
  return closure

/-- Pending reader handle during bounded shutdown.
`pid` is queried lazily only on error after `takeStdin`, because Lean 4.36's `Child.pid`
retains a reference to the `Child` value (which would keep `stdin` open if called earlier). -/
private structure PendingReader where
  mod : Name
  pid : Unit → UInt32
  tryWait : IO (Option UInt32)
  kill : IO Unit
  checkExitCode : Bool

private def waitReadersUntil (pending : Array PendingReader) (deadline : Nat) :
    IO (Array PendingReader × Array String) := do
  let mut remaining := pending
  let mut errors : Array String := #[]
  while !remaining.isEmpty do
    let mut stillAlive : Array PendingReader := #[]
    for entry in remaining do
      try
        match ← entry.tryWait with
        | some code =>
          if entry.checkExitCode && code != 0 then
            errors := errors.push s!"heading reader {entry.mod} (pid {entry.pid ()}) exited with code {code}"
        | none =>
          stillAlive := stillAlive.push entry
      catch e : IO.Error =>
        errors := errors.push s!"waiting for heading reader {entry.mod} (pid {entry.pid ()}): {e}"
    remaining := stillAlive
    if remaining.isEmpty then break
    let now ← IO.monoMsNow
    if now >= deadline then break
    IO.sleep (UInt32.ofNat (min 20 (deadline - now)))
  return (remaining, errors)

private def closeReadersIO (readers : Array OwnedReader) : IO Unit := do
  let mut graceful : Array PendingReader := #[]
  let mut immediateKill : Array PendingReader := #[]
  let mut errors : Array String := #[]
  for owned in readers do
    let worker? ← owned.process.atomically do
      let current ← get
      set (none : Option ReaderProcess)
      return current
    if let some worker := worker? then
      try
        let closed ← detachStdin worker
        graceful := graceful.push {
          mod := owned.mod, pid := fun () => closed.pid,
          tryWait := closed.tryWait, kill := closed.kill, checkExitCode := true }
      catch e : IO.Error =>
        errors := errors.push s!"closing stdin for heading reader {owned.mod} (pid {worker.pid}): {e}"
        immediateKill := immediateKill.push {
          mod := owned.mod, pid := fun () => worker.pid,
          tryWait := worker.tryWait, kill := worker.kill, checkExitCode := false }
  let (afterGrace, graceErrors) ←
    if graceful.isEmpty then pure (#[], #[])
    else waitReadersUntil graceful ((← IO.monoMsNow) + readerShutdownGraceMs)
  errors := errors ++ graceErrors
  let toKill := afterGrace.map (fun e => { e with checkExitCode := false }) ++ immediateKill
  if !toKill.isEmpty then
    for entry in afterGrace do
      errors := errors.push s!"heading reader {entry.mod} (pid {entry.pid ()}) did not exit on EOF and was killed"
    for entry in toKill do
      try entry.kill
      catch _ : IO.Error => pure ()
    let (survivors, killErrors) ← waitReadersUntil toKill ((← IO.monoMsNow) + readerKillWaitMs)
    errors := errors ++ killErrors
    for entry in survivors do
      errors := errors.push s!"heading reader {entry.mod} (pid {entry.pid ()}) remained alive after kill"
  unless errors.isEmpty do
    throw <| IO.userError ("failed to close heading readers: " ++ String.intercalate "; " errors.toList)

/-- Shut down every recorded heading reader process and wait for them to exit within a bounded wait.
Close every stdin handle before waiting on any child so inherited pipe
descriptors cannot block an earlier reader's EOF. -/
def closeModuleReaders : CoreM Unit := do
  let some cache := moduleReaders.getState (← getEnv) | return
  let readers ← cache.atomically do
    let current ← get
    set ({} : ReaderRegistry)
    return current.children
  closeReadersIO readers

end ArtaCore.Input.Parser
