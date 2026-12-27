import ArtaReader.Modes
import ArtaReader.SkippedKernel

/-!
# A module's phase, checked

A module declares its phase, `set_option arta.phase "…"` (`ArtaReader/Modes.lean`). Here the
declaration is checked where it is made, and the phase `definitions` where a theorem is
declared. These are command elaborators, tried before Lean's own, that otherwise decline. While
obligations are admitted, Lean's unused-variables warnings are silent; with
`arta.admitObligations`, which elaborates no justification, so are the linters of unreachable
and unused tactics. These are a module of their own because registering an
elaborator or a linter's function evaluates it, and one that reads an option cannot be evaluated
in the module that registers the option.
-/

namespace Arta

open Lean

open Elab Command in
/-- `set_option arta.phase "…"` must name a phase: another value is an error where it is set,
before any declaration reads it. Otherwise Lean's own `set_option` sets the option. -/
@[command_elab Lean.Parser.Command.set_option]
def checkPhaseOption : CommandElab := fun stx => do
  unless stx[1].getId.eraseMacroScopes == `arta.phase do throwUnsupportedSyntax
  if let some value := stx[3].isStrLit? then
    if (Phase.ofName? value).isNone then throwErrorAt stx[3] (unknownPhaseMessage value)
  throwUnsupportedSyntax

open Elab Command in
/-- Report each theorem among `declarations` where the module's phase is `definitions`, as an
error, or, collecting failures, a collected warning; whether there was one. -/
def reportTheoremsInDefinitions (declarations : Array Syntax) : CommandElabM Bool := do
  unless phaseOf? (← getOptions) == some .definitions do return false
  let theorems := declarations.filter (·[1].isOfKind ``Lean.Parser.Command.theorem)
  for declaration in theorems do
    reportFailure declaration[1][1] m!"this module's phase is `definitions`, which declares no \
      theorem: state the theorem in a module of its own, or declare this module's phase \
      (`set_option arta.phase`)"
  return !theorems.isEmpty

open Elab Command in
/-- In a module whose phase is `definitions`, a theorem is an error
(`reportTheoremsInDefinitions`). It is still elaborated, by Lean's own elaborator, so that the
rest of the module, which may cite it, is checked as before. Every other declaration is Lean's
own. Incremental, as Lean's elaborator is, so that an edit does not elaborate every declaration
again. -/
@[command_elab Lean.Parser.Command.declaration, incremental]
def refuseTheoremInDefinitions : CommandElab := fun stx => do
  quietTacticLintersWhileAdmitted
  unless ← reportTheoremsInDefinitions #[stx] do throwUnsupportedSyntax
  elabUnlessSkipped elabDeclaration stx

open Elab Command in
/-- A `mutual` block's theorems, as `refuseTheoremInDefinitions` refuses a theorem's. -/
@[command_elab Lean.Parser.Command.mutual, incremental]
def refuseMutualTheoremInDefinitions : CommandElab := fun stx => do
  quietTacticLintersWhileAdmitted
  unless ← reportTheoremsInDefinitions stx[1].getArgs do throwUnsupportedSyntax
  elabUnlessSkipped elabMutual stx

/-- While obligations are admitted, in phase `statements` or with `arta.admitObligations`
(`admitsObligations`), no admitted obligation uses a hypothesis, so Lean's unused-variables
linter would flag nearly every hypothesis. It is silent in this phase
and speaks once the module is `native`. The tactic linters are silent only
with `arta.admitObligations`, where no justification is elaborated.
Lean lints only a declaration's own
variables where its proof is tactics, and those its statements mention are used, so the variables
silenced are its hypotheses. -/
@[unused_variables_ignore_fn]
def ignoreUnusedWhileAdmitted : Linter.IgnoreFunction := fun _ _ options =>
  admitsObligations options.toOptions

end Arta
