import ArtaCore.Input.DeclarationContext

/-! An external fixture cannot supply a public heading, regardless of its native interpretation. -/
namespace ArtaCore.Input
open Lean Elab Term

def requireExternalHeadingRefusal (target : Name) : TermElabM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? target | throwError "fixture lacks a declaring module: {target}"
  let mod := env.header.moduleNames[index.toNat]!
  let failure ← try discard <| Parser.theoremClosure target; pure none
    catch error => pure (some (← error.toMessageData.toString))
  unless failure.any (·.contains s!"outside this release's checked corpus: {mod}") do
    throwError "expected the corpus gate to refuse {target} in {mod}, got {failure}"
  logInfo m!"CORPUS_REFUSED/{target} ({mod})"

end ArtaCore.Input
