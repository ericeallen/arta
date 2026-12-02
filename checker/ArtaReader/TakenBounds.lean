import ArtaReader.ProofLocal

/-!
# The bounds `Take` took

`Take t` for "there is C > 0 such that P" takes the bound `t > 0` as the sentence's obligation
and leaves `P` at `t`. A text written when `Take` supplied only the witness
goes on to state the bound itself, with what remains, `t > 0 ∧ P t`, or as a part of its own,
`(a) t > 0`, `(b) …`. Each `Take` records the bounds it took, so that a claim or a part label
that does not fit the goal can say why: the bound is already the `Take`'s obligation.
-/

namespace Arta

open Lean Meta

/-- A bound a `Take` took as its sentence's obligation. -/
structure TakenBound where
  /-- The sentence as a reader names it, `Take 2 * C`. -/
  sentence : String
  /-- The bound at the witness, `0 < 2 * C`. -/
  bound : Expr
  /-- The goal that continued after the `Take`, what remains at the witness. -/
  rest : MVarId
  deriving Inhabited

/-- The bounds the proof being elaborated has taken, latest last. -/
initialize takenBounds : ProofLocal (Array TakenBound) ← ProofLocal.register #[]

/-- Whether `goal` belongs to the proof being elaborated: another declaration's are gone. -/
private def isLiveGoal (goal : MVarId) : MetaM Bool :=
  return ((← getMCtx).findDecl? goal).isSome

/-- Record that the `Take` written `sentence` took the bounds `bounds`, goals of the sentence,
the goal `rest` continuing; the records of other proofs are dropped. -/
def recordTakenBounds (sentence : String) (bounds : Array MVarId) (rest : MVarId) :
    MetaM Unit := do
  let live ← (← takenBounds.get).filterM (isLiveGoal ·.rest)
  let taken ← bounds.mapM fun b => return { sentence, rest, bound := ← instantiateMVars (← b.getType) }
  takenBounds.set (live ++ taken)

/-- Whether `a` and `b` are one statement up to reducible unfolding, assigning nothing. -/
private def sameStatement (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducible <| isDefEq a b

/-- The latest bound a `Take` took whose goal continued as `target`, and that `holds` says of
it, if there is one. -/
private def takenBoundFor? (target : Expr) (holds : TakenBound → MetaM Bool) :
    MetaM (Option TakenBound) := do
  for taken in (← takenBounds.get).reverse do
    unless ← isLiveGoal taken.rest do continue
    let rest ← instantiateMVars (← taken.rest.getType)
    if ← sameStatement rest target <&&> holds taken then return some taken
  return none

/-- The bound a `Take` took that `claim` states again, with `target`, what remains of the goal
after it: `claim` is `b ∧ target` or `target ∧ b`, `b` the bound of a `Take` whose goal continued
as `target`. -/
def restatedTakenBound? (claim target : Expr) : MetaM (Option TakenBound) := do
  let some (a, b) := (← whnfR (← instantiateMVars claim)).and? | return none
  takenBoundFor? target fun taken =>
    (sameStatement a taken.bound <&&> sameStatement b target) <||>
      (sameStatement b taken.bound <&&> sameStatement a target)

/-- The bound a `Take` took whose goal continued as `target`, of which a hypothesis states
the bound: a text that proved the bound as a part of its own, labelling the parts after it from
the next letter. -/
def takenBoundAsPart? (target : Expr) : MetaM (Option TakenBound) := do
  let hypotheses := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  takenBoundFor? target fun taken =>
    hypotheses.anyM fun h => sameStatement h.type taken.bound

/-- `e` as the text would write it, on one line, for a message that quotes it inline. -/
def inlineFormula (e : Expr) : MetaM String :=
  return (← ppExpr (← instantiateMVars e)).pretty 10000

/-- Why a text that states the bound `taken` again does not fit the goal: `Take 3` already
took its bound `2 ≤ 3` as the sentence's obligation. `advice` says what to write instead. -/
def takenBoundMessage (taken : TakenBound) (advice : String) : MetaM MessageData :=
  return m!"`{taken.sentence}` already took its bound `{← inlineFormula taken.bound}` as the \
    sentence's obligation; {advice}"

end Arta
