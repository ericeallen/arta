import ArtaReader.Spelling
import ArtaReader.Assertions

/-! The strict reading of `By definition`: an ambient hypothesis is not a definition. -/

namespace Arta.ProseDefinition

open Lean Meta

/-- A definition reading recorded at the native assertion check, with the environment and
metavariables in which the accepted proposition was read. -/
structure Accepted where
  ctx : Elab.ContextInfo
  ref : Syntax
  reading : DefinitionClaim

/-- Every native `By definition` assertion, rather than just the first link's written term. -/
def accepted (trees : PersistentArray Elab.InfoTree) : Array Accepted :=
  trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found =>
      match info with
      | .ofCustomInfo custom =>
        match custom.value.get? DefinitionClaim with
        | some reading => found.push { ctx, ref := custom.stx, reading }
        | none => found
      | _ => found

/-- Definition-only readings, without the ambient hypotheses. Hypotheses introduced by a
quantified/conditional claim itself remain available inside that claim. In particular `p → p`
is definitional, whereas restating an ambient `p` is not. -/
partial def independent (ambient : Array FVarId) (claim : Expr) (cited : Array Expr := #[]) : MetaM Bool :=
  withNewMCtxDepth do
    -- As in isDefinitional, a claim-local premise may state the whole claim before its
    -- logical structure is inspected: `(x = y) → (x = y)` is not reflexive equality,
    -- and `(p ∧ q) → (p ∧ q)` need not have separate premises for its conjuncts.
    for decl in ← getLCtx do
      if decl.isImplementationDetail || ambient.contains decl.fvarId then continue
      if ← isProp decl.type <&&> isDefEq decl.type claim then return true
    for fact in cited do
      let fact ← match fact with
        | .const name _ => mkConstWithFreshMVarLevels name
        | _ => pure fact
      let matchesFact ← withNewMCtxDepth do
        let (args, binders, body) ← forallMetaTelescopeReducing (← inferType fact)
        unless ← isDefEq body claim do return false
        for arg in args, binder in binders do
          if (← instantiateMVars arg).hasExprMVar && binder.isInstImplicit then
            let supplied ← synthInstance (← instantiateMVars (← inferType arg))
            unless ← isDefEq arg supplied do return false
        return ← args.allM fun arg => return !(← instantiateMVars arg).hasExprMVar
      if matchesFact then return true
    if ← isDefEq claim (mkConst ``True) then return true
    let claim ← whnfR claim
    if let some (_, a, b) := claim.eq? then return ← isDefEq a b
    if let some (a, b) := claim.iff? then return ← isDefEq a b
    if let some (a, b) := claim.and? then
      return ← independent ambient a cited <&&> independent ambient b cited
    if claim.isForall then
      return ← forallTelescopeReducing claim fun _ body => independent ambient body cited
    return false

/-- The native claim must hold without uncited ambient hypotheses. The incoming identities
were recorded before the sentence introduced its own conditional or range hypotheses. -/
def underHypothesis (term : Accepted) (cited : Array Expr := #[]) : IO Bool :=
  term.ctx.runMetaM term.reading.lctx <|
    withLCtx term.reading.lctx term.reading.localInstances do
      let claim ← instantiateMVars term.reading.claim
      unless ← isProp claim do return false
      unless ← isDefinitional claim do return false
      return !(← independent term.reading.ambient claim cited)

end Arta.ProseDefinition
