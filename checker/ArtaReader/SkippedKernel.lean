import Lean

/-!
# No declaration without the kernel

While Lean's option `debug.skipKernelTC` is on, Lean adds declarations that its kernel never sees,
so a false theorem can enter a module, and through it every module that imports it. `arta-lean
check` asks the kernel itself (`ArtaReader/Certify/KernelCheck.lean`), but about one file: it takes
the file's imports as they were built. So a module that imports ArtaReader makes no declaration
while the option is on, whoever set it: the text, a macro or the lakefile.

The option is read where a declaration is made: under every heading (`Theorems.elabHeading`), at
Lean's own declarations, since a book may hold a plain `def` or `instance`, and where the reader
adds one without a heading, for an identification or its adoption (`Identification.addTheorem`) and
for `@[fills_proofs]` (`ProofArguments.declareWrapper`).

A proof can also turn the option on for a part of itself, which then adds lemmas unchecked, as
`decide +kernel` does. Lean's own `set_option … in`, in a term or a tactic block, is refused where
it stands. Other ways, such as inside `grind =>` or by Mathlib's `sudo set_option`, are left to
`arta-lean check`.
-/

namespace Arta

open Lean Elab

/-- What to do about `debug.skipKernelTC`, for the author who meets it. -/
def skippedKernelMessage : MessageData :=
  m!"`debug.skipKernelTC` is on, so Lean would add this without asking its kernel whether it is \
    right. Remove the option where it is set: in this file, in a macro that it uses, or in the \
    lakefile. If the kernel ran out of time, split the step into smaller ones"

/-- Refuse to go on while `debug.skipKernelTC` is on. -/
def refuseSkippedKernel {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m] : m Unit := do
  if debug.skipKernelTC.get (← getOptions) then throwError skippedKernelMessage

/-- `elaborator`, Lean's own of a declaration or of a `mutual` block, refused while the option is on. Every
elaborator of this reader that hands one to Lean does it so: Lean asks the one that was imported last
first, and none of the others once that one has elaborated it. -/
def elabUnlessSkipped (elaborator : Command.CommandElab) : Command.CommandElab := fun stx => do
  refuseSkippedKernel
  elaborator stx

/-- A declaration, or a `mutual` block, is not elaborated while the option is on; otherwise it is
Lean's own. Incremental, as Lean's elaborators are, so that an edit does not elaborate every
declaration again. -/
@[command_elab Lean.Parser.Command.declaration, command_elab Lean.Parser.Command.mutual,
  incremental]
def refuseUncheckedDeclaration : Command.CommandElab := fun _ => do
  refuseSkippedKernel
  throwUnsupportedSyntax

/-- Refuse `stx`, a `set_option … in` inside a term or a tactic block, if it turns the option on. -/
private def refuseSkippingInside {m : Type → Type} [Monad m] [MonadError m] (stx : Syntax) :
    m Unit := do
  if stx[1].getId.eraseMacroScopes == debug.skipKernelTC.name && stx[3].getAtomVal == "true" then
    throwErrorAt stx skippedKernelMessage

/-- `set_option debug.skipKernelTC true in` inside a term is refused; any other is Lean's own. -/
@[term_elab Lean.Parser.Term.set_option]
def refuseSkippingTerm : Term.TermElab := fun stx _ => do
  refuseSkippingInside stx
  throwUnsupportedSyntax

/-- `set_option debug.skipKernelTC true in` inside a tactic block is refused, finally
(`no_fallback`); any other is Lean's own. -/
@[tactic Lean.Parser.Tactic.set_option, incremental, no_fallback]
def refuseSkippingTactic : Tactic.Tactic := fun stx => do
  refuseSkippingInside stx
  throwUnsupportedSyntax

end Arta
