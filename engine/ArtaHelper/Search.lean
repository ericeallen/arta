import ArtaHelper.View
import Lean.Elab.Tactic.Simp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Worker-side bracketed closer tactics

Produce Lean proof terms inside an isolated closer worker for the nine bracketed closer forms
(`rw`, `simp only`, `ring`, `linarith`, `nlinarith`, `omega`, `norm_num`, `trans`, `absurd`).
`withCarrierInstances` binds elected data dictionaries as temporary local instances during tactic
search, substitutes them back out with `replaceFVars`, rejects metavariables and `sorry`, and
kernel-checks the result in `author`. Syntax-elaborated handlers pass brackets through
`exprToSyntax` and run via `evaluate` under `withoutErrToSorry`, while `.simpOnly` calls `simpGoal`
directly by `FVarId` and `.trans`/`.absurd` build proof applications directly. -/
namespace ArtaHelper
open Lean Meta Elab Term

/-- The nine non-evident closer tags handled by `produce`. -/
inductive BracketedCloser where
  | rw | simpOnly | ring | linarith | nlinarith | omega | normNumOnly | trans | absurd
  deriving Repr

/-- Only the data dictionaries already admitted in the prepared context belong
here. A private proof used inside one stays an operand of that expression. -/
private def withCarrierInstances (author : LocalContext) (dictionaries : Array Expr)
    (goal : Expr) (action : TermElabM Expr) : TermElabM Expr := withLCtx author #[] do
  withNewLocalInstances author.getFVars 0 do
    let env ← getEnv
    let mut locals := author
    let mut instances ← getLocalInstances
    let mut temporaries := #[]
    for value in dictionaries do
      -- Type every dictionary in the original context, before adding any temporary.
      let .ok type := Kernel.check env author value | throwError "ill-typed carrier dictionary"
      let .const className _ := type.getAppFn | throwError "expected a carrier class application"
      if ← isProp type then throwError "a carrier dictionary must be data"
      let id ← mkFreshFVarId
      let x := mkFVar id
      locals := locals.mkLetDecl id `carrierInstance type value
      instances := instances.push { className, fvar := x }
      temporaries := temporaries.push x
    let proof ← withLCtx locals instances <| do instantiateMVars (← action)
    let body := proof.replaceFVars temporaries dictionaries
    if body.hasMVar || body.hasSorry then throwError "incomplete closer proof"
    -- This also detects a temporary or a private free variable that escaped.
    let .ok actual := Kernel.check (← getEnv) author body | throwError "ill-typed closer proof in author context"
    unless Kernel.isDefEq (← getEnv) author actual goal matches .ok true do
      throwError "closer returned a proof of a different goal"
    return body

/-- Elaborate tactic syntax `stx` against `goal` with error-to-`sorry` recovery disabled. -/
private def evaluate (stx : Term) (goal : Expr) : TermElabM Expr :=
  withoutErrToSorry <| elabTermAndSynthesize stx (some goal)

/-- Try closing `goal` by rewriting with all `terms`, rewriting with `terms.pop` then `exact`ing
the last term, or rewriting the last term forward with `terms.pop` and `exact`ing it. -/
private def rewriteClose (terms : Array Term) (goal : Expr) : TermElabM Expr := do
  let some proof := terms.back? | throwError "rw needs at least one bracket"
  let rules := terms.map fun t => Unhygienic.run `(Lean.Parser.Tactic.rwRule| $t:term)
  let initial := rules.pop
  evaluate (← `(by first
    | (rw [$rules,*]; done)
    | (rw [$initial,*]; exact $proof)
    | (have finish := $proof
       rw [$initial,*] at finish
       exact finish))) goal

/-- Select a let by binder identity even when another let has the same display
name. Other brackets are the exact terms the reader supplied. -/
private def simplifyOnly (brackets : Array Expr) (goal : Expr) : TermElabM Expr := do
  let mut lemmas ← Elab.Tactic.simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
  let base ← Simp.mkContext {} #[] (← getSimpCongrTheorems)
  let mut lets : FVarIdSet := {}
  for (e, i) in brackets.zipIdx do
    if let .fvar id := e then
      if (← id.getDecl).isLet then
        lemmas := lemmas.addLetDeclToUnfold id
        lets := lets.insert id
        continue
    lemmas ← lemmas.add (.other ((`bracket).num i)) #[] e (config := base.indexConfig)
  let ctx := (base.setSimpTheorems #[lemmas]).setZetaDeltaSet lets {}
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let (remaining, _) ← simpGoal m.mvarId! ctx
  unless remaining.isNone do throwError "simp only left an open goal"
  instantiateMVars m

/-- Run in the installed view. Bracket terms enter the syntax-based handlers
through assigned holes. Neither source text nor display names are parsed. -/
def produce (tag : BracketedCloser) (author : LocalContext) (dictionaries brackets : Array Expr)
    (goal : Expr) : TermElabM Expr := withCarrierInstances author dictionaries goal do
  match tag with
  | .rw => rewriteClose (← brackets.mapM exprToSyntax) goal
  | .simpOnly => simplifyOnly brackets goal
  | .ring =>
    unless brackets.isEmpty do throwError "ring takes no brackets"
    evaluate (← `(by solve | ring)) goal
  | .linarith | .nlinarith =>
    let terms ← brackets.mapM exprToSyntax
    if tag matches .linarith then evaluate (← `(by solve | linarith only [$terms,*])) goal
    else evaluate (← `(by solve | nlinarith only [$terms,*])) goal
  | .omega =>
    -- Explicit operands may be projections or applications rather than hypotheses.
    let terms ← brackets.mapM exprToSyntax
    let facts ← terms.mapM fun t => `(tactic| have := $t)
    evaluate (← `(by $facts:tactic*; solve | omega)) goal
  | .normNumOnly =>
    let terms ← brackets.mapM exprToSyntax
    let lemmas ← terms.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    evaluate (← `(by solve | norm_num only [$lemmas,*])) goal
  | .trans =>
    let some first := brackets[0]? | throwError "trans needs at least two brackets"
    unless brackets.size ≥ 2 do throwError "trans needs at least two brackets"
    brackets[1:].toArray.foldlM (fun a b => mkAppM ``Trans.trans #[a, b]) first
  | .absurd =>
    let #[h, hn] := brackets | throwError "absurd needs two brackets"
    mkAppOptM ``absurd #[none, some goal, some h, some hn]

end ArtaHelper
