module

import ArtaEngine.Closer.Frame

public section
/-! # Launcher subprocess transport and limits

Run one isolated closer launcher subprocess (`Dispatch.launchWithin`) under hard wall-clock and
pipe-byte limits, classify its stderr report and exit status (`Transport.ofCall`), and kill the
child's process group (bounded by `stopGraceMs`) on timeout or output overrun.

**Dedicated I/O threads and bounded pipe drains.** Each pipe (`stdin`, `stdout`, `stderr`) gets a
dedicated `asTask (prio := .dedicated)` thread so busy thread-pool callers never deadlock on a full
pipe. `drain` reads at most `limit + 1` bytes so a single excess byte aborts immediately while
keeping the first `limit` bytes of report diagnostics.

**Process-group kill on stop.** The child is spawned with `setsid := true` and not reaped until
pipes finish or a limit trips, ensuring its PID remains a valid process-group ID for `/bin/kill -s
KILL -- -<pid>` (working around `Child.takeStdin` dropping `setsid` in Lean 4.36). The launcher runs
under `relay`, so the dispatcher's pipes are held only by processes of that group: the kill ends
every reader and the writer, whatever the launcher's descendants do, and a stopped call leaves no
thread behind.

**Parts.** `Transport`, `Deadline`, `Launch.Limits`, `Stop`, `Ending`, `ReportOutcome`, and
`Transport.ofCall` define the pure verdict protocol; `drain`, `waitForCall`, `exchange`, and
`Dispatch.launchWithin` implement the bounded subprocess I/O.
-/
namespace ArtaEngine.Closer

/-! ## Limits, report parsing, and verdict classification -/

/-- What the launcher established about one call. -/
inductive Transport where
  /-- Exact reply frame, EOF, `Exited(0)`, consistent completion records, clean teardown. -/
  | complete (reply : ByteArray)
  | noVerdict (causes : List String)

/-- A positive number of milliseconds, so that no call's deadline is zero or absent. -/
structure Deadline where
  ms : UInt32
  positive : 0 < ms

/-- The kinds of launcher call, each with its limits in `Launch.limits`. -/
inductive Launch where
  /-- A closer request in rows, through `launchRows`. -/
  | rows

/-- What one call may cost: how long it may take, and how many bytes the launcher may write on each
of its pipes. -/
structure Launch.Limits where
  deadline : Deadline
  /-- The longest reply, on the launcher's stdout. -/
  reply : Nat
  /-- The longest report, on the launcher's stderr. -/
  report : Nat

/-- Measured time and output limits for each kind of call.

The deadline is at least four times the real maximum, the slower launcher's own bound: the macOS
launcher's default deadline of 600 s covers its Docker checks, the request and its guest, which
may take 120 s of grace more; a stop then costs two removal calls of at most 60 s each, and the
report 10 s, 850 s in all (a completed run instead has 10 s for its reply and 10 s for its report).
arta-launch stops by its default deadline of 120 s and 20 s of grace. A caller that gives its
launcher a longer `--deadline-ms` needs a kind of its own.

The reply bound is the payload bound that both launchers enforce and `Frame.replyLimit` states.
It has no margin, since the dispatcher refuses any longer reply as an oversized frame.

The report bound is four times the longest report, the macOS launcher's. Its guest's report holds
at most arta-launch's 65,536 bytes of diagnostics and 4 KiB of its own lines, and comes back with
each byte at worst a line of its own prefixed `guest `, 487,424 bytes, beside under 2 KiB of the
macOS launcher's own lines. -/
def Launch.limits : Launch → Launch.Limits
  | .rows =>
    { deadline := ⟨4080000, by decide⟩, reply := Frame.replyLimit, report := 2 * 1024 * 1024 }

/-- Why the dispatcher stopped a launcher before its call finished. -/
inductive Stop where
  /-- The deadline was reached before the dispatcher observed completion. -/
  | deadline
  /-- The launcher wrote more than `limit` bytes of reply. -/
  | reply (limit : Nat)
  /-- The launcher wrote more than `limit` bytes of report. -/
  | report (limit : Nat)

/-- The cause that a stop gives the call. -/
def Stop.cause : Stop → String
  | .deadline => "launcher deadline exceeded"
  | .reply limit => s!"launcher reply over {limit} bytes"
  | .report limit => s!"launcher report over {limit} bytes"

/-- How the dispatcher's I/O with the launcher ended. -/
inductive Ending where
  /-- Within the limits: the launcher's exit code and reply, or the first failure of that I/O. -/
  | finished (io : Except IO.Error (UInt32 × ByteArray))
  /-- At a limit, where the dispatcher killed the launcher's process group. -/
  | stopped (why : Stop)

/-- The values of a report's lines whose first word is `key`: each such line's text after its first
space. A report is lines of `key value`, and every reader of one reads it by this rule; the macOS
launcher reads its guest's report by its copy, `report_values`. -/
def reportValues (lines : List String) (key : String) : List String :=
  lines.filterMap fun l =>
    if l == key then some "" else if l.startsWith (key ++ " ") then some (l.drop (key.length + 1)).toString
    else none

/-- The outcome that a launcher's report states in its one `outcome` line. -/
inductive ReportOutcome where
  | complete
  | noVerdict

/-- A report's outcome, or why the report breaks the protocol: it holds no `outcome` line, more than
one, or one whose value is neither `complete` nor `no-verdict`. Each launcher writes exactly one,
last; a stray one can only have come from bytes the launcher copied, so the judgment does not rest
on which comes first or on the exit status. The macOS launcher's copy is `report_outcome`. -/
def ReportOutcome.parse (lines : List String) : Except String ReportOutcome :=
  match reportValues lines "outcome" with
  | ["complete"] => .ok .complete
  | ["no-verdict"] => .ok .noVerdict
  | [] => .error "launcher report has no outcome"
  | [value] => .error s!"launcher report has outcome {value.quote}"
  | values => .error s!"launcher report has {values.length} outcomes"

/-- Judge one launcher call by `arta-launch`'s report and the rest of the dispatcher's I/O with the
launcher. The call is complete only when every step succeeded within the limits, the launcher
exited 0 and the report holds one outcome, `outcome complete`, and no cause. Anything else is no
verdict, with the report's causes when it lists any, and at a stop with the stop's cause after them.
A launcher that refuses before it reads the request (arta-launch at its image check, the macOS
launcher at its isolation profile) breaks the pipe the dispatcher may still be filling, so the
report, not the size of the request, gives the causes. -/
def Transport.ofCall (report : String) (ending : Ending) : Transport :=
  let lines := report.splitOn "\n"
  let causes := reportValues lines "cause"
  match ending with
  | .stopped why => .noVerdict (causes ++ [why.cause])
  | .finished io =>
    if !causes.isEmpty then .noVerdict causes else
    match io, ReportOutcome.parse lines with
    | .error e, _ => .noVerdict [s!"launcher I/O failed: {e}"]
    | .ok _, .error protocol => .noVerdict [protocol]
    | .ok (0, reply), .ok .complete => .complete reply
    | .ok (0, _), .ok .noVerdict => .noVerdict ["launcher did not report completion"]
    | .ok _, .ok _ => .noVerdict ["no reply file"]

/-! ## Bounded subprocess I/O and process-group teardown -/

/-- How long the dispatcher sleeps between looks at a call in flight: the resolution of its
deadline, and the longest a finished call waits to be noticed. -/
private def pollMs : UInt32 := 10

/-- The largest read the dispatcher requests from a pipe. -/
private def chunkBytes : Nat := 65536

/-- How long a stop may take. The dispatcher kills the launcher's group, then waits for the call's
threads to end and for the launcher's reap. It keeps the report bytes the relay delivered before
the stop. The grace is about four times the longest stop measured on a loaded machine, including
launchers forking as they are killed (validation/arta-engine/closer-launcher/stop-path). -/
private def stopGraceMs : Nat := 500

/-- One of the launcher's pipes, read to its end within its limit. -/
private inductive Drained where
  | whole (bytes : Except IO.Error ByteArray)
  /-- The first `limit` bytes of a pipe that carried at least one more. -/
  | over (bytes : ByteArray)

/-- Read at most `limit + 1` bytes from `h`. Each read asks for at most one byte beyond the
remaining allowance, so the first excess byte ends the drain even if the writer stays open.
On overrun, keep the first `limit` bytes to preserve any causes in the report. -/
private def drain (h : IO.FS.Handle) (limit : Nat) : BaseIO Drained := do
  let read : IO Drained := do
    let mut bytes := ByteArray.empty
    repeat
      let room := limit - bytes.size
      let chunk ← h.read (min chunkBytes (room + 1)).toUSize
      if chunk.isEmpty then return .whole (.ok bytes)
      if chunk.size > room then return .over (bytes ++ chunk.extract 0 room)
      bytes := bytes ++ chunk
  return match ← read.toBaseIO with
    | .ok drained => drained
    | .error e => .whole (.error e)

/-- A task's result, once it has finished. -/
private def peek {α : Type} (t : Task α) : BaseIO (Option α) := do
  unless ← IO.hasFinished t do return none
  return some (← IO.wait t)

/-- Observe the pipes and the child's exit. Only `tryWait` can reap the child. On a stop the
dispatcher still owns its process group and can signal it. -/
private def waitForCall (stop : Nat) (limits : Launch.Limits) (report reply : Task Drained)
    (written : Task (Except IO.Error Unit)) (tryWait : IO (Option UInt32)) :
    BaseIO (Except Stop (ByteArray × Except IO.Error (UInt32 × ByteArray))) := do
  repeat
    let report? ← peek report
    let reply? ← peek reply
    if let some (.over _) := report? then return .error (.report limits.report)
    if let some (.over _) := reply? then return .error (.reply limits.reply)
    let written? ← peek written
    -- Once tryWait reaps the child, the stop path can no longer signal its group by this pid.
    if (← IO.monoMsNow) ≥ stop then break
    if let (some (.whole report), some (.whole reply), some written) := (report?, reply?, written?) then
      let exit? : Option (Except IO.Error UInt32) := match ← tryWait.toBaseIO with
        | .ok none => none
        | .ok (some code) => some (.ok code)
        | .error e => some (.error e)
      if let some exit := exit? then
        return .ok (report.toOption.getD .empty, report *> do written; return (← exit, ← reply))
    IO.sleep pollMs
  return .error .deadline

/-- Give the launcher fresh pipes. Only the three `cat` processes in its group hold the
dispatcher's ends, so a group kill closes those ends even if a descendant still holds the
launcher's stdio in another session. `exec` preserves the launcher's pid and exit status.

Bash's privileged mode skips startup files and imported functions. Disable POSIX mode on its
own line before Bash parses the process substitutions. Bash can update PWD, SHLVL and its POSIX
environment on startup. The launcher's arguments pass through unchanged. -/
private def relay : String :=
  "set +o posix\n" ++
  "exec < <(exec /bin/cat 2>/dev/null) > >(exec /bin/cat 2>/dev/null) " ++
  "2> >(exec /bin/cat >&2 2>/dev/null) || exit 125; exec -- \"$@\""

/-- One launcher call within its limits: the report's bytes and how the rest of its I/O ended,
each step's result kept as a value, so that a failed step neither hides the report nor leaves the
launcher unwaited. The launcher runs in a session and process group of its own, and is reaped only
once the request is written and both pipes have closed. Until then its pid, and its group's, name
no process of anyone else's, so at a limit the group can be killed whether or not the launcher
itself has exited. The call then ends once its threads have ended and the launcher is reaped, or
after `stopGraceMs`. It keeps the report bytes the relay delivered before the stop. The kill is
SIGKILL, so a launcher cannot tear down there. Each launcher stops itself cleanly well inside the
deadline; the kill is for one that has hung or overrun a pipe. -/
private def exchange (limits : Launch.Limits) (cmd : String) (args : Array String)
    (writeRequest : IO.FS.Handle → IO Unit) : IO (ByteArray × Ending) := do
  let stop := (← IO.monoMsNow) + limits.deadline.ms.toNat
  let child ← IO.Process.spawn
    { cmd := "/bin/bash", args := #["-p", "-c", relay, "arta-relay", cmd] ++ args, stdin := .piped,
      stdout := .piped, stderr := .piped, setsid := true }
  -- Each pipe has a thread of its own, not a task of the shared pool. A reader that waits for a
  -- free pool worker leaves the launcher blocked on a full pipe, so a call from a busy pool waits
  -- for the pool, and calls that occupy every worker never return (DET-L01b).
  let report ← BaseIO.asTask (prio := .dedicated) (drain child.stderr limits.report)
  let reply ← BaseIO.asTask (prio := .dedicated) (drain child.stdout limits.reply)
  -- The writer holds the only reference to the request pipe, which closes when the writer ends; the
  -- launcher reads the whole request before it starts the worker.
  let (stdin, child) ← child.takeStdin
  let written ← IO.asTask (prio := .dedicated) (writeRequest stdin *> stdin.flush)
  match ← waitForCall stop limits report reply written child.tryWait with
  | .ok (bytes, io) => return (bytes, .finished io)
  | .error why =>
    -- The group's id is the launcher's pid. `Child.kill` kills the group of a `setsid` child, but in
    -- Lean 4.36 the `Child` that `takeStdin` returns has lost `setsid`, and its `kill` reaches the
    -- launcher alone. So /bin/kill kills the group by its id, and `Child.kill` then kills the
    -- launcher in case /bin/kill could not run. A spawned child's pid is above 1, and the check keeps
    -- it so: as a group id, -1 would name every process of this user, and -0 the dispatcher's group.
    -- On macOS a process forked while the kill is delivered can miss it and live on in the group, so
    -- the kill repeats until /bin/kill finds no live process there and fails (EPERM while only the
    -- unreaped launcher is left). The launcher is reaped after that, so its pid stays the group's.
    let graceEnd := (← IO.monoMsNow) + stopGraceMs
    let pid := child.pid
    if pid > 1 then
      repeat
        let live := match ← (IO.Process.output
            { cmd := "/bin/kill", args := #["-s", "KILL", "--", s!"-{pid}"] }).toBaseIO with
          | .ok killed => killed.exitCode == 0
          | .error _ => false
        unless live do break
        if (← IO.monoMsNow) ≥ graceEnd then break
        IO.sleep pollMs
    discard child.kill.toBaseIO
    -- The kill has closed every end of the pipes but the dispatcher's (`relay`), so the threads end
    -- and the launcher can be reaped. Bound the wait for both. Only report bytes the relay
    -- delivered before the kill can be kept.
    let mut reaped := false
    repeat
      unless reaped do
        reaped := match ← child.tryWait.toBaseIO with
          | .ok (some _) | .error _ => true
          | .ok none => false
      let ended := (← IO.hasFinished report) && (← IO.hasFinished reply) && (← IO.hasFinished written)
      if (ended && reaped) || (← IO.monoMsNow) ≥ graceEnd then break
      IO.sleep pollMs
    let kept := match ← peek report with
      | some (.whole (.ok bytes)) | some (.over bytes) => bytes
      | some (.whole (.error _)) | none => .empty
    return (kept, .stopped why)

/-- Run the launcher once, within the limits. No failure of its I/O, the request write's included,
escapes as an exception: each reaches `Transport.ofCall` with whatever report the launcher wrote,
decoded so that no byte of it can fail. -/
def Dispatch.launchWithin (limits : Launch.Limits) (argv : Array String)
    (writeRequest : IO.FS.Handle → IO Unit) : BaseIO (Transport × String) := do
  let some cmd := argv[0]? | return (.noVerdict ["no launcher configured"], "")
  let (report, ending) := match ← (exchange limits cmd (argv.extract 1 argv.size) writeRequest).toBaseIO with
    | .ok call => call
    | .error e => (.empty, .finished (.error e))
  let text := String.fromUTF8Lossy report
  return (Transport.ofCall text ending, text)

end ArtaEngine.Closer
