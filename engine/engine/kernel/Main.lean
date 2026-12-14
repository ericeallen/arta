import Verdict
import ArtaEngine.Check.Verdict
import ArtaEngine.Core.Source
import ArtaEngine.Kernel.Comparator
import Init.System.Platform
import Std.Async.Signal
import Std.Async.System

open System Arta.Kernel
open ArtaEngine.Core ArtaEngine.Kernel ArtaEngine.Kernel.Comparator

namespace Arta.Kernel

/-- Tools come from the installation beside this executable. All input names below are ours. -/
structure Runtime where
  bin : FilePath
  leanRoot : FilePath
  inputs : FilePath
  timeoutMs : Nat
  interrupted : BaseIO Bool
  groupDir : Option String

private def copyTo (interrupted : BaseIO Bool) (src : FilePath) (output : IO.FS.Handle) : IO Unit := do
  unless (← src.metadata).type == .file do throw (IO.userError s!"not a regular file: {src}")
  IO.FS.withFile src .read fun input => do
    repeat
      if ← interrupted then throw (IO.userError "interrupted while copying inputs")
      let bytes ← input.read (256 * 1024)
      if bytes.isEmpty then break
      output.write bytes

private def snapshot (interrupted : BaseIO Bool) (src dst : FilePath) : IO Unit :=
  IO.FS.withFile dst .write fun output => do
    copyTo interrupted src output
    output.flush

private def paths (rt : Runtime) : FilePath × FilePath × FilePath :=
  if Platform.isLinux then ("/engine", "/lean", "/inputs") else (rt.bin, rt.leanRoot, rt.inputs)

private def spawnArgs (rt : Runtime) (cmd : FilePath) (args : Array String) :
    IO.Process.SpawnArgs := Id.run do
  let (_, leanRoot, _) := paths rt
  let env := #[("PATH", (leanRoot / "bin").toString ++ ":/usr/bin:/bin"),
    ("LEAN_SYSROOT", leanRoot.toString),
    ("LEAN_NUM_THREADS", "2"), ("LEAN_ABORT_ON_PANIC", "1")]
  -- arta-exec registers its own identity before exec, so a driver crash cannot leave
  -- a running checker on the far side of an unpublished record.
  let launch (cmd : FilePath) (args : Array String) (vars : Array (String × String)) :=
    { cmd := (rt.bin / "arta-exec").toString
      args := (rt.groupDir.map (fun d => #["--record-group=" ++ d])).getD #[] ++
        vars.foldl (fun a (k, v) => a ++ #[k, v]) #[] ++ #["--", cmd.toString] ++ args
      inheritEnv := false : IO.Process.SpawnArgs }
  if Platform.isLinux then
    let mounts := #["--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
      "--ro-bind", "/usr", "/usr", "--ro-bind-try", "/bin", "/bin",
      "--ro-bind", "/etc/alternatives", "/etc/alternatives",
      "--ro-bind-try", "/lib", "/lib", "--ro-bind-try", "/lib64", "/lib64",
      "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--dir", "/tmp/home",
      "--ro-bind", rt.leanRoot.toString, "/lean", "--ro-bind", rt.bin.toString, "/engine",
      "--ro-bind", rt.inputs.toString, "/inputs", "--chdir", "/tmp", "--setenv", "HOME", "/tmp/home"]
    let vars := env.foldl (fun a (k, v) => a ++ #["--setenv", k, v]) #[]
    let args := mounts ++ vars ++ #["--", cmd.toString] ++ args
    if rt.groupDir.isSome then return launch "/usr/bin/bwrap" args #[]
    return { cmd := "/usr/bin/bwrap", args, inheritEnv := false }
  -- On Darwin, Lean 4.36 cannot give a child an environment of its own. The child starts from this
  -- process's, from which `unsetenv` cannot remove an entry without `=`, or from none, where Lean's
  -- own setenv in the child faults. So the checker runs through arta-exec (exec.c), started with
  -- no environment, which execs it with these pairs as its whole environment.
  let vars := env.push ("HOME", rt.inputs.toString)
  return { launch cmd args vars with cwd := some rt.inputs }

/-- Drain both pipes even after the diagnostic limit, so the child cannot block writing a verdict. -/
private def readOutput (handle : IO.FS.Handle) : IO String := do
  let limit := 256 * 1024
  let mut bytes := ByteArray.empty
  repeat
    let block ← handle.read 8192
    if block.isEmpty then break
    if bytes.size ≤ limit then bytes := bytes ++ block
  if bytes.size > limit then throw (IO.userError "checker output exceeded its limit")
  let some s := String.fromUTF8? bytes | throw (IO.userError "checker output is not UTF-8")
  return s

private def runChild (rt : Runtime) (label : String) (cmd : FilePath) (args : Array String) :
    IO IO.Process.Output := do
  IO.eprintln s!"Checking {label}"
  let started ← IO.monoMsNow
  -- Child.kill signals the whole checker group on timeout or interruption.
  let child ← IO.Process.spawn { spawnArgs rt cmd args with
    stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  let stdout ← IO.asTask (readOutput child.stdout) .dedicated
  let stderr ← IO.asTask (readOutput child.stderr) .dedicated
  let deadline := started + rt.timeoutMs
  repeat
    let interrupted ← rt.interrupted
    if interrupted || (← IO.monoMsNow) ≥ deadline then
      child.kill
      discard <| child.wait
      throw (IO.userError (label ++ (if interrupted then " interrupted" else " timed out")))
    if (← IO.hasFinished stdout) && (← IO.hasFinished stderr) then
      if let some exitCode ← child.tryWait then
        let out ← IO.ofExcept stdout.get
        let err ← IO.ofExcept stderr.get
        IO.eprintln s!"{label} completed in {(← IO.monoMsNow) - started} ms"
        return { exitCode, stdout := out, stderr := err }
    IO.sleep 20
  throw (IO.userError "checker wait ended unexpectedly")

private def runAgua (rt : Runtime) (file : FilePath) : IO IO.Process.Output := do
  let (bin, _, _) := paths rt
  let agua := bin / "con-agua"
  let emulated := Platform.isLinux && Platform.target.startsWith "aarch64"
  runChild rt "con-agua" (if emulated then "/usr/bin/qemu-x86_64" else agua)
    ((if emulated then #[agua.toString] else #[]) ++ #[file.toString])

private def checkKernels (rt : Runtime) (useLeche : Bool) (report : Report)
    (fileName : String := "solution.ndjson") : IO Verdict := do
  let (bin, _, inputs) := paths rt
  let proof := (inputs / fileName).toString
  let primary ← runAgua rt proof
  let first := checkerVerdict .agua primary
  if first matches .noVerdict _ then return first
  let cross : Checker := if useLeche then .leche else .ron
  let crossOut ← try
    runChild rt cross.label (bin / cross.label) #["--verified", "--jobs=1", proof]
  catch e => return crossCheck first (.noVerdict s!"{cross.label}: {e}")
  let reply := decodeReply cross crossOut
  let second := reply.verdict cross
  if second == .accepted then IO.eprint crossOut.stdout
  let kernels := crossCheck first second
  unless kernels == .accepted do return kernels
  let .accepted (some reported) := reply | return .noVerdict "missing verified count"

  unless reported == report.count do
    return .noVerdict s!"verified declaration count differs: checker {reported}, export {report.count}"
  match report.comparison with
  | .ok () => return .accepted
  | .error why => return .refused why

private def foundation :=
  ((include_str "foundation.txt").splitOn "\n").filterMap fun row =>
    if row.isEmpty then none else some row.toName

private abbrev Read := StateT Nat IO

/-- Each load and arena operation draws from the allowance for this set of snapshots. -/
private def withAllowance (files : List FilePath) (action : Read α) : IO α := do
  let mut size := 0
  for file in files do size := size + (← file.metadata).byteSize.toNat
  action.run' (8 * (1 + size))

private def limitMessage : Limit → String
  | .exhausted => "comparator work allowance exhausted"
  | .source s | .engine s | .process s => s

private def takeResult (result : Result (α × Nat)) : Read α := do
  match result with
  | .ok (value, left) => set left; return value
  | .unavailable why => throw (IO.userError (limitMessage why))
  | .refused why => throw (IO.userError why.message)

/-- Every input of this stage is a record, read exactly: the external checkers read the same
files, and a pin or a manifest's digest names a file's bytes. -/
private def load (path : FilePath) : Read Artifact := do
  takeResult (← Artifact.load path (← get))

private def trusted (action : Work α) : Read α := do
  takeResult (← Source.drive (← get) (Work.ofEngine action))

private def text (src : Artifact) : Work String := do
  Work.spend src.bytes.size
  let some value := String.fromUTF8? src.bytes | refuse "input is not UTF-8"
  return value

private def decode (src : Artifact) : Work Export := do readExport (← text src)

private def readArena (path : FilePath) : Read Export := do trusted (decode (← load path))

private def differs (label : String) : IO.Error := IO.userError s!"{label} SHA-256 differs from the pin"

/-- The installation's foundation, under the pin record this build compiled in. `Foundation.read`
admits no other bytes. The digest is compared here first only to keep this stage's own wording
of that failure. -/
private def readFoundation (path : FilePath) : Read Foundation := do
  let pin ← IO.ofExcept (Pin.ofRecord (include_str "foundation.sha256"))
  let src ← load path
  unless src.matches pin do throw (differs "installed foundation")
  trusted (Foundation.read src pin)

/-- The installation's reference registry, under the compiled-in pin. -/
private def readPinnedRegistry (path : FilePath) : Read ReferenceRegistry := do
  let pin ← IO.ofExcept (Pin.ofRecord (include_str "registry.sha256"))
  let src ← load path
  unless src.matches pin do throw (differs "installed registry")
  trusted do readRegistry (← readJson (← text src).toSlice "")

/-- The host export that the manifest names by its digest. The manifest is an input, so its
digest identifies a file and is not a `Pin`: it warrants nothing about what the file says. -/
private def readHost (path : FilePath) (digest : String) : Read Export := do
  let src ← load path
  unless src.digest.hex == digest do throw (differs "host")
  trusted (decode src)

private def judge (rt : Runtime) (useLeche : Bool) (mode : Submission) (manifest challenge proof : FilePath)
    (host inventory : Option FilePath) : IO Verdict := do
  IO.eprintln "Checking input records"
  let pin := rt.bin / "foundation.ndjson"
  let result ← withAllowance ([pin, manifest, challenge, proof] ++ host.toList ++ inventory.toList) do
    let src ← load manifest
    let heads ← trusted do readHeadings (← readJson (← text src).toSlice "")
    let before ← readArena challenge
    let pins ← readFoundation pin
    let inv ← inventory.mapM readArena
    let admitted ← match heads.hostDigest, host with
      | some sha, some file => some <$> readHost file sha
      | none, none => pure none
      | none, some _ => throw (IO.userError "supplied host requires a reader SHA-256")
      | some _, none => throw (IO.userError "reader SHA-256 requires a host export")
    let reference ← trusted (prepare heads foundation pins before inv admitted)
    let submitted ← load proof
    Source.drive (← get) do Comparator.run reference (← decode submitted) mode
  match result with
  | .unavailable why => return .noVerdict (limitMessage why)
  | .refused why => return .refused s!"malformed solution or inadmissible record: {why.message}"
  | .ok (report, _) => checkKernels rt useLeche report

private inductive Inputs where
  | solution (mode : Submission) (host : Option String) (headings challenge proof : String) (inventory : Option String)
  | negative (formed tail inventory : String)
  | agreement (headings challenge agreement refExport : String)

private def Inputs.parse (args : List String) : Except String Inputs := do
  if let "--negative-probe" :: rest := args then
    let [formed, tail, inventory] := rest | throw "expected the verified prefix, appended cells and comparison inventory"
    return .negative formed tail inventory
  if let "--agreement" :: rest := args then
    let [h, c, a, r] := rest | throw "usage: arta-kernel [--timeout-ms N] --agreement HEADINGS.json CHALLENGE.ndjson AGREEMENT.ndjson REFERENCE.ndjson"
    return .agreement h c a r
  let (mode, args) := match args with
    | "--helper" :: rest => (Submission.helper, rest)
    | "--export" :: rest => (Submission.proofExport, rest)
    | rest => (Submission.proofExport, rest)
  let (host, args) := match args with
    | "--host" :: path :: rest => (some path, rest)
    | rest => (none, rest)
  let usage := "usage: arta-kernel [--timeout-ms N] [--export|--helper] [--host HOST.ndjson] HEADINGS.json CHALLENGE.ndjson SOLUTION.ndjson [INVENTORY.ndjson]"
  match args with
  | [h, c, s] => return .solution mode host h c s none
  | [h, c, s, inventory] => return .solution mode host h c s (some inventory)
  | _ => throw usage

private def runInput (rt : Runtime) : Inputs → IO Verdict
  | .solution mode host heads challenge proof inventory => do
    let useLeche ← match ← IO.FS.readFile (rt.bin / ".." / "cross-check") with
      | "con-ron\n" => pure false
      | "con-leche\n" => pure true
      | _ => throw (IO.userError "unknown installed cross-check")
    let save (src dst : String) : IO FilePath := do
      let path := rt.inputs / dst
      snapshot rt.interrupted src path
      return path
    let heads ← save heads "headings.json"
    let challenge ← save challenge "challenge.ndjson"
    let host ← host.mapM (save · "host.ndjson")
    let inventory ← inventory.mapM (save · "inventory.ndjson")
    let proof ← save proof "solution.ndjson"
    judge rt useLeche mode heads challenge proof host inventory
  | .negative formed tail inventory => do
    let (_, _, inputs) := paths rt
    let before := "formed.ndjson"
    let after := "extended.ndjson"
    let reference := "probe-inventory.ndjson"
    snapshot rt.interrupted formed (rt.inputs / before)
    snapshot rt.interrupted inventory (rt.inputs / reference)
    IO.FS.withFile (rt.inputs / after) .write fun output => do
      copyTo rt.interrupted (rt.inputs / before) output
      copyTo rt.interrupted tail output
      output.flush
    IO.eprintln "Checking probe records"
    let pin := rt.bin / "foundation.ndjson"
    let prefixFile := rt.inputs / before
    let extended := rt.inputs / after
    let inventoryFile := rt.inputs / reference
    withAllowance [pin, prefixFile, extended, inventoryFile] do
      let prefixArena ← readArena prefixFile
      let pins ← readFoundation pin
      trusted (checkFoundation foundation pins prefixArena)
      trusted (checkProbeRecords pins prefixArena (← readArena extended) (← readArena inventoryFile))
    let formed ← runAgua rt (inputs / before)
    unless checkerVerdict .agua formed == .accepted do return .noVerdict s!"probe prefix did not check: {formed.stdout}{formed.stderr}"
    return negativeProbeVerdict (← runAgua rt (inputs / after))
  | .agreement heads challenge agreement refExport => do
    let useLeche ← match ← IO.FS.readFile (rt.bin / ".." / "cross-check") with
      | "con-ron\n" => pure false
      | "con-leche\n" => pure true
      | _ => throw (IO.userError "unknown installed cross-check")
    let save (src dst : String) : IO FilePath := do
      let path := rt.inputs / dst
      snapshot rt.interrupted src path
      return path
    let headsFile ← save heads "headings.json"
    let challengeFile ← save challenge "challenge.ndjson"
    let agreementFile ← save agreement "agreement.ndjson"
    let refFile ← save refExport "reference.ndjson"
    IO.eprintln "Checking agreement records"
    let pin := rt.bin / "foundation.ndjson"
    let regFile := rt.bin / "registry.json"
    let result ← withAllowance [pin, regFile, headsFile, challengeFile, refFile, agreementFile] do
      let pins ← readFoundation pin
      let registry ← readPinnedRegistry regFile
      let headsSrc ← load headsFile
      let heads ← trusted do readHeadings (← readJson (← text headsSrc).toSlice "")
      let challengeSrc ← load challengeFile
      let refSrc ← load refFile
      let agreementSrc ← load agreementFile
      Source.drive (← get) do
        let challengeArena ← decode challengeSrc
        let refArena ← decode refSrc
        let agreementArena ← decode agreementSrc
        checkAgreement foundation pins heads registry challengeArena refArena agreementArena refSrc.digest.hex
    match result with
    | .unavailable why => return .noVerdict (limitMessage why)
    | .refused why => return .refused s!"agreement check refused: {why.message}"
    | .ok (report, _) => checkKernels rt useLeche report "agreement.ndjson"

private def invoke (args : List String) : IO (String × Verdict) := do
  -- A panic while comparing submitted bytes must terminate before a verdict can be printed.
  Std.Async.System.setEnvVar "LEAN_ABORT_ON_PANIC" "1"
  unless Platform.isLinux || Platform.isOSX do throw (IO.userError "unsupported platform")
  let (timeoutMs, args) ← match args with
    | "--timeout-ms" :: n :: rest => do
      let some ms := n.toNat? | throw (IO.userError "invalid timeout")
      if ms == 0 then throw (IO.userError "zero timeout")
      pure (ms, rest)
    | rest => pure (300000, rest)
  let job ← IO.ofExcept (Inputs.parse args)
  let success := match job with
    | .solution .. => ArtaEngine.Check.Verdict.accepted.word
    | .negative .. => "verified negative probe"
    | .agreement .. => "agreement verified"
  let bin ← IO.appDir
  let leanRoot ← IO.FS.realPath (bin / ".." / "toolchain")
  let int ← Std.Async.Signal.Waiter.mk .sigint false
  let term ← Std.Async.Signal.Waiter.mk .sigterm false
  try
    let onInt ← int.wait
    let onTerm ← term.wait
    let interrupted : BaseIO Bool := do
      return (← IO.hasFinished onInt.run) || (← IO.hasFinished onTerm.run)
    let result ← IO.FS.withTempDir fun dir => do
      -- The directory is under an inherited TMPDIR, which may be relative, and the checkers run
      -- in it: every path they are given, their working directory and their HOME are absolute.
      let inputs ← IO.FS.realPath dir
      runInput ⟨bin,leanRoot,inputs,timeoutMs,interrupted, ← IO.getEnv "ARTA_CHECKER_GROUP_DIR"⟩ job
    return (success, if ← interrupted then .noVerdict "interrupted" else result)
  finally
    int.stop
    term.stop

/-- A kernel answer's public verdict, and the reason a refusal or no verdict carries. -/
private def Verdict.classify : Verdict → ArtaEngine.Check.Verdict × Option String
  | .accepted => (.accepted, none)
  | .refused why => (.refused, some why)
  | .noVerdict why => (.noVerdict, some why)

def run (args : List String) : IO UInt32 := do
  let (success, result) ← try invoke args catch e => pure ("", .noVerdict (toString e))
  let (verdict, why) := result.classify
  try
    if let some why := why then IO.eprintln why
    let stdout ← IO.getStdout
    -- An accepted negative probe prints its own line, which is not a verdict word.
    stdout.putStrLn (if verdict == .accepted then success else verdict.word)
    stdout.flush
    return verdict.exit
  catch _ => return ArtaEngine.Check.Verdict.noVerdict.exit

end Arta.Kernel

def main := Arta.Kernel.run
