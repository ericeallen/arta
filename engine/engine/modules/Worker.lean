import ArtaEngine.Modules.StructuredName
import ArtaModules.Inert
import ArtaModules.Provider
import ArtaModules.Probe
import Lean.Data.Json.Parser
import Verdict

/-! # Modular kernel worker CLI

Standalone zero-argument stdin/stdout driver for the ConLeche modular checker (pinned to Lean 4.35).
`decode` accepts four versioned JSON protocols (`"arta-module-jobs-1"`,
`"arta-module-replacement-1"`, `"arta-negative-1"`, `"arta-provider-1"`), dispatches to
`ArtaModules.{Inert,Probe,Provider}`, and maps outcomes to exit `0` (accepted), `1` (definite
refusal), or `2` (unavailable, resource limit, malformed input, or internal error). -/
open ArtaModules

/-- A declaration name, as a structured `ConLeche.Name`. -/
private def name : Lean.Json → Except String ConLeche.Name :=
  ArtaEngine.StructuredName.decode .anonymous .str .num

/-- Decode one chapter `Plan` from `[imports, contextRefs, wireText, exportNames]`. -/
private def plan (j : Lean.Json) : Except String Plan := do
  let #[edges, context, wire, exports] ← j.getArr? | throw "expected module edges, context, wire and exports"
  let imports ← (← edges.getArr?).toList.mapM Lean.Json.getNat?
  let records ← (← context.getArr?).mapM fun r => do
    let #[owner, slot] ← r.getArr? | throw "expected owner and presentation position"
    return (⟨← owner.getNat?, ← slot.getNat?⟩ : ImportRef)
  return ⟨imports, records, (← wire.getStr?).toUTF8, ← (← exports.getArr?).mapM name⟩

/-- The four job kinds accepted by the modular worker over stdin JSON. -/
private inductive Input where
  | development (plans : Array Plan)
  | provider (request : ProviderRequest)
  | negative (plans : Array Plan) (site : Nat) (inventory candidate : ByteArray)
  | replacement (before : Array Plan) (owner : Nat) (after : Array Plan)

/-- Parse a version-tagged JSON array from stdin into an `Input` job. -/
private def decode (s : String) : Except String Input := do
  match ← (← Lean.Json.parse s).getArr? with
  | #[.str "arta-module-jobs-1", chapters] =>
    return .development (← (← chapters.getArr?).mapM plan)
  | #[.str "arta-module-replacement-1", before, owner, after] =>
    return .replacement (← (← before.getArr?).mapM plan) (← owner.getNat?) (← (← after.getArr?).mapM plan)
  | #[.str "arta-negative-1", chapters, site, inventory, candidate] =>
    return .negative (← (← chapters.getArr?).mapM plan) (← site.getNat?)
      (← inventory.getStr?).toUTF8 (← candidate.getStr?).toUTF8
  | #[.str "arta-provider-1", c, nc, sol, ns, headers] =>
    return .provider ⟨(← c.getStr?).toUTF8, ← nc.getNat?, (← sol.getStr?).toUTF8, ← ns.getNat?,
      ← (← headers.getArr?).mapM name⟩
  | _ => throw "unknown modular job format"

/-- Execute one decoded modular job and format its one-line acceptance summary. -/
private def run : Input → Except ConLeche.CheckError String
  | .development plans => do
    return s!"verified local jobs {(← checkPlans plans).chapters.size}"
  | .replacement before owner after => do
    let old ← checkPlans before
    if h : owner < old.chapters.size then
      let current ← recheckOwner old ⟨owner,h⟩ after
      return s!"verified replacement own jobs {current.checkedPositions.toList}"
    else throw (.invalid "replacement has no such owner")
  | .negative plans site inventory candidate => do
    let expected ← ProbeInventory.read inventory
    let checked ← (checkPlans plans).mapError fun e => .internal s!"negative probe prefix unavailable: {e}"
    if h : site < checked.chapters.size then
      let _ ← checkNegative checked ⟨site,h⟩ expected candidate
      return s!"verified negative job {site} {expected.name}"
    else throw (.internal "negative probe has no such site")
  | .provider request => do
    let p ← checkProvider request
    return s!"verified provider {request.challengeCount} {request.solutionCount} {p.headers.size}"

/-- Read one JSON job from stdin, run it, and exit `0` (accepted), `1` (refused), or `2` (error). -/
def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do return 2
  try
    let bytes ← (← IO.getStdin).readToEnd
    let input ← IO.ofExcept (decode bytes)
    match run input with
    | .ok result =>
      let stdout ← IO.getStdout
      stdout.putStrLn result
      stdout.flush
      return 0
    | .error (.invalid e) => IO.eprintln e; return if Arta.Kernel.checkerResourceLimit e then 2 else 1
    | .error (.notImplemented e) => IO.eprintln e; return if Arta.Kernel.checkerDeclines .leche e then 1 else 2
    | .error (.internal e) => IO.eprintln e; return 2
  catch e =>
    IO.eprintln (toString e)
    return 2
