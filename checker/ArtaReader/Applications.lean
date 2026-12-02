import ArtaReader.ApplicationRegistry
import ArtaReader.Identifications

/-! Type-directed application conventions. These commands change formula elaboration in the
adopting section only. They introduce no theorem, coercion or logical inference rule. -/

namespace Arta.Application

open Lean Meta Elab Command

/-- Register a two-argument operation as a possible interpretation of `f(x)`. The first
argument is the expression in function position; the second is the parenthesized argument. -/
syntax (name := declareApplication) "arta_application " ident ppSpace str : command

@[command_elab declareApplication] def elabDeclareApplication : CommandElab := fun stx => do
  let operation ← liftCoreM <| realizeGlobalConstNoOverload stx[1]
  let some wording := stx[2].isStrLit? | throwUnsupportedSyntax
  let tokens ← ofExcept <| Pattern.tokens (← getEnv) wording
  if tokens.isEmpty || tokens.any (·.text == ".") then
    throwErrorAt stx[2] "an application's wording is nonempty and contains no period"
  let wording := " ".intercalate (tokens.toList.map (·.text))
  for convention in registry.getState (← getEnv) do
    if convention.operation == operation || convention.wording == wording then
      throwErrorAt stx[1] "an application with this operation or wording is already registered"
  liftTermElabM do
    forallTelescope (← getConstInfo operation).type fun args _ => do
      let explicit ← args.filterM fun arg => return (← arg.fvarId!.getDecl).binderInfo.isExplicit
      unless explicit.size == 2 do
        throwErrorAt stx[1] "an application convention needs exactly two explicit arguments"
      for arg in args do
        if ← isProp (← inferType arg) then
          throwErrorAt stx[1] "an application convention cannot take a proof argument; register \
            and check its domain separately"
  modifyEnv (registry.addEntry · { operation, wording })

/-- Adopt one registered application convention to the end of the current section. Ordinary
function application retains priority over every adopted interpretation. -/
syntax (name := adoptApplication) Standing.throughoutWord ", " &"we" &"apply"
  Identification.identificationWording "." : command

@[command_elab adoptApplication] def elabAdoptApplication : CommandElab := fun stx => do
  let wording := " ".intercalate (stx[4].getArgs.toList.map Layout.tokenText)
  let matching := (registry.getState (← getEnv)).filter (·.wording == wording)
  let #[convention] := matching
    | throwErrorAt stx[4] "expected exactly one application convention with wording `{wording}`"
  modifyEnv (active.addLocalEntry · convention.operation)

end Arta.Application
