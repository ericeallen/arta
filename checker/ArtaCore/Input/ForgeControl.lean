import ArtaCore.Input.ParserRun

/-! The exit-status control checks a heading formula that
is a program calling `IO.Process.exit 0`. Were book text elaborated before its kind screen, the
program would end this process with status 0, and whatever reads the status would read a pass.
`check-forge.sh` runs this file as a process of its own and requires its refusal: status 1, the
screen's message, the plain text's acceptance, and no marker. -/
namespace ArtaCore.Input.ForgeControl
open Lean Meta Elab Term Command

/-- The runners' order up to the parser: the heading's telescope, the heading, the proof. -/
private def runAsRunner (interface : Interface) (text : String) (goal : Expr) (frozen : Telescope) :
    TermElabM Unit := do
  let statement ← Parser.parseStatement text
  let ctx ← try Parser.headingTelescope interface statement frozen catch _ => pure frozen
  withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
    Parser.verifyHeading interface statement ctx goal
    discard <| Parser.parseProof text (some (interface, goal))

elab "#forge_control" : command => liftTermElabM do
  let roots : Signature := [``True, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat, ``instOfNatNat,
    ``ArtaCore.Rule.note].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots (← getEnv) roots #[] #[]
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let (ctx, _) ← (addVariable {} `h zeroEq).run' {}
  let text (formula : String) :=
    s!"Theorem forge\n  Suppose {formula}.\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
  runAsRunner interface (text "0 = 0") zeroEq ctx
  logInfo "FORGE_CONTROL_ACCEPTED: the plain heading passes the runner's checks"
  -- As a runner reports a refused original: an error, so `lean` exits 1.
  runAsRunner interface (text "(by_elab do IO.FS.writeFile \".cache/forge-control-marker\" \"book text ran\"; IO.Process.exit 0)") zeroEq ctx
  logInfo "FORGE_CONTROL_FORGED: the program's heading passed"

#forge_control

end ArtaCore.Input.ForgeControl
