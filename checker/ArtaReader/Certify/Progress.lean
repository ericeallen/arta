import Lean

register_option arta.certify.progress : Bool := {
  defValue := false
  descr := "Print certification stages, monotonic milliseconds and heartbeat accounting to stderr"
}

namespace Arta.Certify.Progress
open Lean Meta

/-- Optional immediate diagnostics; JSON verdicts remain on stdout. -/
def report (name : Name) (phase : String) : MetaM Unit := do
  if arta.certify.progress.get (← getOptions) then
    let context ← readThe Core.Context
    let used := ((← IO.getNumHeartbeats) - context.initHeartbeats) / 1000
    let owner := if name.isAnonymous then "certify" else s!"certify {name}"
    IO.eprintln s!"{owner}: {phase} at {← IO.monoMsNow} ms ({used}/{context.maxHeartbeats / 1000} heartbeats)"
    (← IO.getStderr).flush

end Arta.Certify.Progress
