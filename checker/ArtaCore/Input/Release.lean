import Lean

namespace ArtaCore.Input
open Lean

/-- The release location comes from the checked implementation that is running.
Book sources and the caller's working directory cannot select it. -/
def releaseCheckout : String := by
  run_tac
    let source ← IO.FS.realPath (← readThe Core.Context).fileName
    let some root := source.parent >>= (·.parent) >>= (·.parent)
      | throwError "cannot locate the release checkout"
    (← Elab.Tactic.getMainGoal).assign (toExpr root.toString)

private def corpusManifest := include_str "release-corpus.tsv"

/-- Only read release-owned metadata and sources before authorizing a Lake workspace or replay.
The checked manifest is embedded alongside this program, independent of the caller's checkout. -/
def corpusInput (mod : Name) : IO (System.FilePath × String × ModuleSetup) := do
  unless (corpusManifest.splitOn "\n").any (·.startsWith (mod.toString ++ "\t")) do
    throw <| IO.userError s!"outside this release's checked corpus: {mod}"
  let olean ← try findOLean mod catch e =>
    throw <| IO.userError s!"outside this release's checked corpus: {e}"
  let checked ← IO.Process.output {
    cmd := "python3", args := #["-I", "-c", include_str "check_corpus.py", releaseCheckout,
      (← findSysroot).toString, mod.toString, olean.toString, include_str "../../lake-manifest.json"], cwd := some releaseCheckout } (some corpusManifest)
  unless checked.exitCode == 0 do throw <| IO.userError checked.stderr.trimAscii.toString
  let (source, setup) : String × ModuleSetup ← IO.ofExcept (Json.parse checked.stdout >>= fromJson?)
  return (olean, source, setup)

/-- Check a declaring module before any client imports it or requests a heading. -/
def verifyCorpusModule (mod : Name) : IO Unit := discard <| corpusInput mod

/-- The revision whose sources produced the exported derivation. -/
def implementationCommit : IO String := do
  let git ← IO.Process.output {
    cmd := "git", cwd := some releaseCheckout, args := #["rev-parse", "HEAD"]
    env := #[("GIT_DIR", none), ("GIT_WORK_TREE", none)] }
  unless git.exitCode == 0 do throw (IO.userError s!"cannot identify implementation commit: {git.stderr}")
  return git.stdout.trimAscii.toString

end ArtaCore.Input
