module

public import Lean.Environment
public meta import Lean.Linter.Basic
public meta import Mathlib.Lean.Elab.InfoTree
public meta import Mathlib.Tactic.Linter.DeclType
import all Mathlib.Tactic.Linter.DeclType

/-! Retain Mathlib's instance linters when an Arta heading carries a deferred citation. -/

namespace Arta.CitationLinter

open Lean Elab Command Linter Mathlib.Linter

private meta def ordinaryCitationBinders (isCitation : Name → Bool) : Expr → Expr
  | .forallE name domain body binder =>
    let binder := if binder.isInstImplicit && domain.getAppFn.constName?.any isCitation
      then .default else binder
    .forallE name domain (ordinaryCitationBinders isCitation body) binder
  | type => type

private meta def lintHeading (isCitation : Environment → Name → Bool)
    (original : CommandElab) (stx : Syntax) : CommandElabM Unit := do
  unless getLinterValue linter.concreteInstances (← getLinterOptions) do
    return ← original stx
  let env ← getEnv
  let isCitation := isCitation env
  let bodies := (← getInfoTrees).toArray.toList.flatMap (·.getDeclBodyInfos)
  let declarations := bodies.filterMap fun (ref, ctx, _) => do
    let name ← ctx.parentDecl?
    let (value, _) ← env.findConstValWithKind? name
    some (ref, value)
  unless declarations.any (fun (_, value) =>
      (getConcreteInstanceAssumptions value.type).any (·.getAppFn.constName?.any isCitation)) do
    return ← original stx
  -- The citation stays instance-implicit in the environment. Only the linter's view changes.
  withScope (fun scope => { scope with opts := linter.concreteInstances.set scope.opts false })
    (original stx)
  for (ref, value) in declarations do
    runConcreteLinter { value with type := ordinaryCitationBinders isCitation value.type } ref

-- Lean runs command linters on the outer command of `open … in` and `set_option … in`.
private meta partial def isScopedHeading (isHeading : Syntax → Bool) (stx : Syntax) : Bool :=
  if stx.isOfKind ``Lean.Parser.Command.in then isScopedHeading isHeading stx[2] else isHeading stx

/-- Wrap Mathlib's bundled callback, forwarding all non-heading commands unchanged. -/
public meta def install (isHeading : Syntax → Bool) (isCitation : Environment → Name → Bool) : IO Unit :=
  lintersRef.modify (·.map fun linter =>
    if linter.name != declTypeLinter.name then linter
    else { linter with run := fun stx => do
      unless isScopedHeading isHeading stx do return ← linter.run stx
      withSetOptionIn (lintHeading isCitation linter.run) stx })

end Arta.CitationLinter
