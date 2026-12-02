import ArtaCore.Input.CorpusFixtureControls
import ArtaCore.Input.HeadingScopeLaterDeclarative
import ArtaCore.Input.ParserRun

/-! The public heading gate and the signature-scoped formula reader. -/
namespace ArtaCore.Input.HeadingClosureControls
open Lean Meta Elab Term Command
open ArtaCore.Input.HeadingScope

/-- The heading check alone, with `scope`, logging a mismatch as an error. -/
private def checkHeading (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (scope : Parser.HeadingScope) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      Parser.verifyHeading interface (← Parser.parseStatement source) {} goal scope
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"CLOSURE_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"CLOSURE_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

private def heading (name statement : String) : String :=
  s!"Theorem {name}\n  Then {statement}.\nProof\n  Then 0 = 0, as desired\n    := rfl\n"

run_cmd liftTermElabM do
  for name in [``pkTheorem, ``altTheorem, ``baseTheorem, ``oneTheorem, ``dfltTheorem, ``sumTheorem] do
    requireExternalHeadingRefusal name

namespace Allowed
def operand : Nat := 1
abbrev Carrier := Nat
end Allowed

namespace Other
def operand : Nat := 2
abbrev Carrier := Int
end Other

open Allowed Other in
elab "#heading_overloads" : command => liftTermElabM do
  let env ← getEnv
  let roots := NameSet.ofList [``Eq, ``Nat, ``Allowed.operand, ``Allowed.Carrier]
  let base ← interfaceFromRoots env roots #[] #[]
  let i := {base with rawKinds := base.rawKinds.insert `«term_=_»}
  let chosen := Lean.mkConst ``Allowed.operand
  let goal ← mkEq chosen chosen
  checkHeading none "signature selects both occurrences of operand" i
    (heading "names" "operand = operand") goal {}
  checkHeading (some "outside") "qualified name outside the signature" i
    (heading "names" "Other.operand = Other.operand") goal {}
  let wider := {i with signature := i.signature.insert ``Other.operand}
  checkHeading (some "Ambiguous term") "two permitted interpretations stay ambiguous" wider
    (heading "names" "operand = operand") goal {}
  withLocalDeclD `x (Lean.mkConst ``Allowed.Carrier) fun x => do
    let statement ← Parser.parseStatement "Theorem binder\n  Let x : Carrier.\n  Then x = x.\n"
    Parser.verifyHeading i statement (← getLCtx) (← mkEq x x)
    logInfo "CLOSURE_ACCEPTED/signature selects the binder domain"
  withLocalDeclD `operand (Lean.mkConst ``Nat) fun x => do
    let statement ← Parser.parseStatement "Theorem shadow\n  Let operand : Nat.\n  Then operand = operand.\n"
    Parser.verifyHeading i statement (← getLCtx) (← mkEq x x)
    logInfo "CLOSURE_ACCEPTED/heading binder shadows both global interpretations"

open Allowed Other in
#heading_overloads

end ArtaCore.Input.HeadingClosureControls
