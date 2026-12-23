module
public import ArtaEngine.Check.Verdict
public import ArtaEngine.Core.Types
public import ArtaEngine.Modules.Digest
public import Std.Async.Signal

public section
/-! The kernel stage: the installed `arta-kernel` checks an export as a child process, and its
answer counts only as `Verdict.ofReport` reads it. -/
namespace ArtaEngine.Check
open System Modules
open ArtaEngine.Core (Result)

/-- These are the bytes emitted by the statement owner, before the proof opens. -/
structure ExportFiles where
  headings : ByteArray
  challenge : ByteArray
  host : Option ByteArray := none

/-- A child's answer: its word with that word's own exit is a verdict, and anything else is no
verdict. The kernel's diagnostic is the reason. -/
def kernelCompletion (exitCode : UInt32) (stdout detail : String) : Result Unit :=
  match Verdict.ofReport exitCode stdout with
  | some .accepted => .ok ()
  | some .refused => .refused ⟨detail⟩
  | some .noVerdict => .unavailable (.process detail)
  | none => .unavailable (.process s!"incomplete kernel response (exit {exitCode})")

/-- The driver receives the digest and the bytes together from this single read. -/
structure Snapshot where
  private mk ::
  path : FilePath
  bytes : ByteArray
  hash : Digest

private def snapshot (file : FilePath) (bytes : ByteArray) : Snapshot :=
  ⟨file, bytes, Digest.ofBytes bytes⟩

private def requireRegularFile (file : FilePath) (kind : IO.FS.FileType) : IO Unit := do
  unless kind == .file do throw (IO.userError s!"expected a regular file: {file}")

def snapshotFile (file : FilePath) : IO Snapshot := do
  requireRegularFile file (← file.metadata).type
  return snapshot file (← IO.FS.readBinFile file)

/-- Only EOF within the limit gives the reader a statement. A file can grow after the
metadata check, and a short nonempty read need not be the last. -/
def snapshotStatement (file : FilePath) : IO (Result Snapshot) := do
  let limit := 65536
  -- Opening a FIFO could wait for a writer indefinitely.
  requireRegularFile file (← file.metadata).type
  let handle ← IO.FS.Handle.mk file .read
  let mut bytes := ByteArray.empty
  repeat
    let remaining := limit - bytes.size
    let chunk ← handle.read (remaining + 1).toUSize
    if chunk.isEmpty then return .ok (snapshot file bytes)
    if chunk.size > remaining then return .refused ⟨s!"statement file exceeds {limit} bytes"⟩
    bytes := bytes ++ chunk

private def drain (handle : IO.FS.Handle) (report : Bool) : IO String := do
  let limit := if report then 16384 else 32
  let mut bytes := ByteArray.empty
  let mut total := 0
  repeat
    -- The supervisor bounds its diagnostics and writes progress by line. A
    -- buffered block read on a pipe can wait until EOF even after a whole line.
    let block ← if report then (·.toUTF8) <$> handle.getLine else handle.read 8192
    if block.isEmpty then break
    total := total + block.size
    if report then
      let err ← IO.getStderr
      err.write block
      err.flush
    bytes := bytes ++ block
    if bytes.size > limit then bytes := bytes.extract (bytes.size - limit) bytes.size
  if !report && total > limit then throw (IO.userError "oversized kernel completion")
  return (String.fromUTF8? bytes).getD "unreadable kernel diagnostic"

/-- The kernel prints its progress line by line, then its reason: the reason is the last line.
The whole diagnostic has already gone to standard error. -/
private def reason (log : String) : String :=
  ((log.trimAscii.toString.splitOn "\n").getLast?.getD "").trimAscii.toString

/-- How long the kernel has to exit after TERM, and again after KILL. -/
private def stopGraceMs : Nat := 5000

/-- Allow the kernel's last output to drain after reaping it. A descendant can retain a pipe,
and forwarding progress can block if the command's own standard error stops being read. -/
private def outputGraceMs : Nat := 5000

/-- Whether the child exited, and was reaped, within `ms` milliseconds. -/
private def exitedWithin {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if (← child.tryWait).isSome then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 20
  return false

/-- Send a signal to the child's process group, which it leads (`setsid`); whether it was sent.
The group's number cannot have been reused, since the child is not yet reaped. -/
private def signalGroup {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (signal : String) :
    IO Bool := do
  try
    let sent ← IO.Process.output { cmd := "/bin/kill", args := #[s!"-{signal}", "--", s!"-{child.pid}"] }
    return sent.exitCode == 0
  catch _ => return false

/-- Stop the kernel: TERM first, so that it stops the checkers it runs in process groups of their
own, then KILL if it has not exited within the grace period. Each wait is bounded, so a kernel
that ignores TERM cannot hold the command, and one that outlives KILL too is left unreaped.
`Child.kill` sends KILL in Lean 4.36, although its docstring says TERM, so it is only the
fallback for a KILL that `/bin/kill` could not send. -/
private def stopKernel {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  discard <| signalGroup child "TERM"
  unless ← exitedWithin child stopGraceMs do
    unless ← signalGroup child "KILL" do
      try child.kill catch _ => pure ()
    discard <| exitedWithin child stopGraceMs

private def supervise (args : IO.Process.SpawnArgs) : IO (Result Unit) := do
  let interrupt ← Std.Async.Signal.Waiter.mk .sigint false
  let terminate ← Std.Async.Signal.Waiter.mk .sigterm false
  try
    let onInt ← interrupt.wait
    let onTerm ← terminate.wait
    let stopped : BaseIO Bool := do
      return (← IO.hasFinished onInt.run) || (← IO.hasFinished onTerm.run)
    let child ← IO.Process.spawn { args with stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
    -- Set once the child has exited or been stopped, so that the finalizer stops it at most once.
    let settled ← IO.mkRef false
    try
      let stdout ← IO.asTask (drain child.stdout false) .dedicated
      let stderr ← IO.asTask (drain child.stderr true) .dedicated
      repeat
        if ← stopped then
          settled.set true
          stopKernel child
          return .unavailable (.process "kernel check interrupted")
        if let some code ← child.tryWait then
          settled.set true
          let deadline := (← IO.monoMsNow) + outputGraceMs
          repeat
            if ← stopped then return .unavailable (.process "kernel check interrupted")
            if (← IO.hasFinished stdout) && (← IO.hasFinished stderr) then break
            if (← IO.monoMsNow) ≥ deadline then
              return .unavailable (.process "kernel output stayed open after the kernel exited")
            IO.sleep 20
          let line ← IO.ofExcept stdout.get
          let log ← IO.ofExcept stderr.get
          if ← stopped then return .unavailable (.process "kernel check interrupted")
          return kernelCompletion code line (reason log)
        IO.sleep 20
      return .unavailable (.process "kernel completion missing")
    finally
      unless ← settled.get do
        stopKernel child
  finally
    interrupt.stop
    terminate.stop

/-- The exact solution bytes the kernel replays, kept after the check so that a reader of the
record can inspect what was replayed itself: their path, relative to the run's
directory, and their digest. Only `retain` makes one, from the bytes it wrote. -/
structure SolutionExport where
  private mk ::
  file : FilePath
  digest : Digest

/-- Keep the solution as `arta-solution-NAME/solution.ndjson` in the run's directory, in a fresh
directory of this invocation's own, as `publish` keeps the pages. Only the final rename exposes
it, so a retained solution is never partly written; a crash before the rename leaves only the
hidden staging directory, which no record names. -/
def retain (run : FilePath) (solution : ByteArray) : IO SolutionExport := do
  -- The system-created private directory supplies a collision-resistant run name.
  IO.FS.withTempDir fun token => do
    let some name := token.fileName | throw (IO.userError "missing solution directory name")
    let dir := "arta-solution-" ++ name
    let stage := run / ("." ++ dir)
    IO.FS.createDir stage
    try
      IO.setAccessRights stage ⟨⟨true, true, true⟩, {}, {}⟩
      IO.FS.writeBinFile (stage / "solution.ndjson") solution
      IO.FS.rename stage (run / dir)
    catch e =>
      IO.FS.removeDirAll stage
      throw e
    return ⟨dir / "solution.ndjson", Digest.ofBytes solution⟩

/-- The lower supervisor sets the resource limits, checks both independent kernels,
and waits for their normal completion. The kernels read the retained solution itself, so the
bytes they replay are the bytes its record binds. The export route has no closer capability. -/
def checkExport (binary : FilePath) (files : ExportFiles) (run : FilePath) (solution : SolutionExport) :
    IO (Result Unit) := do
  IO.FS.withTempDir fun stage => do
    let work ← IO.FS.realPath stage
    let headings := work / "headings.json"
    let challenge := work / "challenge.ndjson"
    let solutionFile := run / solution.file
    IO.FS.writeBinFile headings files.headings
    IO.FS.writeBinFile challenge files.challenge
    let hostArgs ← match files.host with
      | none => pure #[]
      | some bytes => do
        let host := work / "host.ndjson"
        IO.FS.writeBinFile host bytes
        pure #["--host", host.toString]
    -- The installation pins arta-exec beside the kernel. Its explicit separator keeps
    -- a path containing '=' out of the environment, and exec preserves the supervised pid.
    supervise {
      cmd := (binary.withFileName "arta-exec").toString, inheritEnv := false, cwd := some work,
      args := #["PATH", "/usr/bin:/bin", "LEAN_ABORT_ON_PANIC", "1", "LEAN_NUM_THREADS", "2",
        "TMPDIR", work.toString, "--", binary.toString, "--export"] ++ hostArgs ++
        #[headings.toString, challenge.toString, solutionFile.toString] }

end ArtaEngine.Check
