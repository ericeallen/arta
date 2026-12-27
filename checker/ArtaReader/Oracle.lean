import Aesop
import ArtaReader.GeneralRules
import ArtaReader.Background
import ArtaReader.Prerequisites
import ArtaReader.CostLog
import ArtaReader.Cache
import ArtaReader.Budget

/-!
# The oracle

The oracle discharges the obligation of an unjustified sentence in a draft, and decides
whether a step is evident (`inspection`). It is untrusted: the kernel checks whatever it produces, so its strength decides
which drafts can be completed automatically, never which artifacts are sound.

Portfolios are kept as tactic source text and parsed where they are used, so that
`ArtaReader` does not depend on Mathlib. A tactic whose syntax is unavailable in the
current file is skipped.
-/

register_option arta.decideHeartbeats : Nat := {
  -- Enough to read off a small literal matrix entry by entry; a fact that needs more is not
  -- evident by evaluation. Heartbeats count Lean's work, so the bound is deterministic.
  defValue := 20000
  descr := "heartbeat budget, in thousands, for deciding a closed fact by evaluation in `inspection`"
}

register_option arta.evidentHeartbeats : Nat := {
  --  about 1.7 s an attempt on the machine that measured it, and every step the
  -- corpus treats as evident closes within it.
  defValue := 60000
  descr := "heartbeat budget, in thousands, for each attempt of an inspection that decides \
    whether a step is evident (a reason, a contradiction, a step `Clearly` presents as easy): \
    the step is evident if some attempt closes it within the budget; 0: the attempts share \
    what the declaration has left"
}

register_option arta.draftSearchHeartbeats : Nat := {
  -- A tenth of Lean's default for a declaration, so that a proof with many open sentences
  -- reports on every one of them.
  defValue := 20000
  descr := "heartbeat budget, in thousands, for the whole search of a draft over the citations \
    and the stock oracle; 0: whatever the declaration has left"
}

register_option arta.inspection.attemptHeartbeats : Nat := {
  defValue := 0
  descr := "internal: the budget, in thousands, of each attempt of an inspection that decides \
    evidence, set by the check (`withEvidenceBudget`); 0: the attempts share what is left"
}

/--
`inspection`: close the current goal as a reader checks a step by looking, or fail. It
tries `grind` with the routine lemmas and the declared background, the results the text
treats as known (`@[evident]`); inside a book, then `simp_all` with the routine `simp`
lemmas followed by that `grind` or `aesop`; then terminal `aesop`; then `simp_all` with the
encoding's lemmas (`@[evident_simp]`) and the book's equations as well; then the claim
alone read through those lemmas, the facts brought to it after; and last, the book's general
rules (`ArtaReader.General`, `ArtaReader/GeneralRules.lean`) applied by `aesop`, with their own
normal forms and nothing else. Each attempt has a share of the heartbeats left. A routine step
is justified `by inspection`.

Inside a book (`ArtaReader.Prerequisites`), the routine lemmas are those Lean and the
library mark for `simp` and `grind` among what the book permits, and `aesop` runs without
the library's simp set. An attempt whose proof uses a theorem the book does not permit
fails, and if every attempt fails, the error names what the first such proof used.
Outside a book, `grind` uses all its default lemmas and `aesop` the library's.

The contract is all-or-nothing. By default `aesop` reports partial progress as
success and leaves the goal open, which would make a sentence's failure
invisible to combinators and to anything driving the proof, so it runs terminal.
-/
syntax (name := inspectionTactic) &"inspection" : tactic

/--
`inspection of h₁ … hₙ`: `inspection` looking only at the facts `h₁ … hₙ`, the other facts of
the argument set aside, as a reader checks "Hence p" against the fact just stated. A fact
the reader is not attending to can lead the automation astray: in 1.40, "V₁ + ⋯ + Vₘ is
closed under addition" sends `aesop` and `grind` after sums of sums, and the containment
that follows from the fact just stated is not found.
-/
syntax (name := inspectionOfTactic) &"inspection" &"of" (ppSpace colGt term:max)+ : tactic

namespace Arta.Inspection

open Lean Meta Elab Tactic

/-- `set_option trace.arta.inspection true` reports how each of inspection's attempts
ends. -/
initialize registerTraceClass `arta.inspection

/-- How one attempt at closing the main goal ended. -/
inductive Attempt where
  | closed
  /-- It closed the goal with a proof that uses what the book's imports do not provide. -/
  | unpermitted (refusals : Array Prerequisites.Refusal)
  | failed (error : Exception)

/-- Run `tactic` to close the main goal. The state is kept only if it closes the goal with
a proof the books in scope permit. A runtime failure, such as running out of heartbeats,
is a failure. -/
def attempt (tactic : TacticM Unit) : TacticM Attempt := do
  let saved ← saveState
  let goal ← getMainGoal
  let outcome ← tryCatchRuntimeEx
    (do
      tactic
      let refusals ← Prerequisites.refusalsIn (← instantiateMVars (mkMVar goal))
      pure (if refusals.isEmpty then Attempt.closed else .unpermitted refusals))
    fun error => pure (.failed error)
  unless outcome matches .closed do saved.restore
  return outcome

/-- Where the attempt that closed the main goal is recorded, when the cache is on: under the goal
as printed, with its hypotheses, and what the file imports. -/
def winnerPath? (attempts : Nat) : TacticM (Option System.FilePath) := do
  let shown := toString (← Meta.ppGoal (← getMainGoal))
  cachePath s!"winner of {attempts}" shown

/-- Close the main goal by the first of `attempts` that closes it as the books in scope
permit. If none does, report a resource limit, the first unpermitted proof, or the last failure,
in that order. A justification, which has no heartbeat budget, tries first the attempt that closed
the same goal before (`winnerPath?`); under a budget the order is never changed, since the
shares depend on it, and the winner is not stored either, since another order could have closed
the goal with another attempt. -/
def firstAttempt (attempts : List (TacticM Unit)) : TacticM Unit := do
  let mut unpermitted : Option (Array Prerequisites.Refusal) := none
  let mut lastError : Option Exception := none
  let mut exhausted : Option Exception := none
  let attempts := attempts.toArray
  let goalHash ← if ← costLogOn then
      pure (toString (← Meta.ppGoal (← getMainGoal))).hash else pure 0
  let budget := (← readThe Core.Context).maxHeartbeats / 1000
  let unbounded := (← readThe Core.Context).maxHeartbeats == 0
  -- An evidence check gives each attempt a budget of its own, so that whether a step is evident
  -- does not depend on the order of the attempts, nor on what those that fail spend.
  let perAttempt := arta.inspection.attemptHeartbeats.get (← getOptions) * 1000
  let winner? ← try winnerPath? attempts.size catch _ => pure none
  let known? ← match winner?, unbounded || perAttempt != 0 with
    | some path, true => pure ((← cachedResult? path).bind (·.trimAscii.toString.toNat?))
    | _, _ => pure none
  let order := match known? with
    | some j => if j < attempts.size then j :: (List.range attempts.size).filter (· != j)
      else List.range attempts.size
    | none => List.range attempts.size
  for (i, position) in order.zipIdx do
    let tactic := attempts[i]!
    -- Under a heartbeat budget, each attempt has an equal share of what is left of it, so
    -- that one that runs out, as `grind` can among many facts, leaves the later ones theirs.
    let core ← readThe Core.Context
    let left ← if core.maxHeartbeats == 0 then pure 0 else do
      let used := (← IO.getNumHeartbeats) - core.initHeartbeats
      pure (core.maxHeartbeats - min used core.maxHeartbeats)
    let share := if perAttempt != 0 then (if core.maxHeartbeats == 0 then perAttempt else min perAttempt left)
      else if core.maxHeartbeats == 0 then 0 else left / (attempts.size - position)
    let bounded : TacticM Unit := if share == 0 && core.maxHeartbeats == 0 then tactic else
      withTheReader Core.Context ({ · with maxHeartbeats := max share 1 }) <|
        withCurrHeartbeats tactic
    let start ← IO.getNumHeartbeats
    let started ← IO.monoMsNow
    let outcome ← attempt bounded
    let spent := ((← IO.getNumHeartbeats) - start) / 1000
    if ← costLogOn then
      logCost [("kind", "attempt"), ("index", toJson (i + 1)),
        ("outcome", toJson (match outcome with
          | .closed => "closed" | .unpermitted _ => "unpermitted"
          | .failed error => if error.isMaxHeartbeat then "timedOut" else "failed")),
        ("goal", toJson goalHash.toNat), ("budget", toJson budget),
        ("heartbeats", toJson spent), ("share", toJson (share / 1000)),
        ("ms", toJson ((← IO.monoMsNow) - started))]
    match outcome with
    | .closed =>
      trace[arta.inspection] "attempt {i + 1} ({spent} heartbeats of {share / 1000}): closes"
      if let some path := winner? then
        if (unbounded || perAttempt != 0) && known? != some i then storeResult path (toString i)
      return
    | .unpermitted refusals =>
      trace[arta.inspection] "attempt {i + 1} ({spent} heartbeats of {share / 1000}): closes, \
        using {refusals.map (·.constant)}, which the book's imports do not provide"
      unpermitted := unpermitted <|> some refusals
    | .failed error =>
      trace[arta.inspection] "attempt {i + 1} ({spent} heartbeats of {share / 1000}): fails: \
        {error.toMessageData}"
      if (ResourceLimit.ofException? error).isSome then exhausted := exhausted <|> some error
      lastError := some error
  if let some error := exhausted then throw error
  if let some refusals := unpermitted then
    throwError (← Prerequisites.unpermittedMessage "inspection proves this only with a proof that"
      refusals)
  match lastError with
  | some error => throw error
  | none => throwError "inspection had nothing to try"

/-- `simp_all` with `lemmas`, then `finish` on what remains. -/
def simpAllThen (lemmas : Array SimpTheorems) (finish : TacticM Unit) : TacticM Unit := do
  let goal ← getMainGoal
  let context ← Simp.mkContext {} lemmas (← getSimpCongrTheorems)
  let (remaining, _) ← simpAll goal context #[← Simp.getSimprocs]
  if remaining == some goal then throwError "simp_all made no progress"
  if let some left := remaining then
    trace[arta.inspection] "simp_all leaves{indentD (MessageData.ofGoal left)}"
  replaceMainGoal remaining.toList
  if remaining.isSome then finish

/-- `simp` on the claim alone with `lemmas`, then `finish` on what remains: the claim read
through the encoding before the facts are brought to it. `simp_all` also rewrites with the
facts, and a fact can turn the claim into a form the encoding's lemmas no longer fit: in
2.43, "span(v₁, …, vₘ, u₁, …, uⱼ) = V₁" turns "vᵢ is in the span of v₁, …, uⱼ" into "vᵢ ∈ V₁". -/
def simpClaimThen (lemmas : Array SimpTheorems) (finish : TacticM Unit) : TacticM Unit := do
  let goal ← getMainGoal
  let context ← Simp.mkContext {} lemmas (← getSimpCongrTheorems)
  let (remaining, _) ← simpGoal goal context #[← Simp.getSimprocs] (fvarIdsToSimp := #[])
    (simplifyTarget := true)
  match remaining with
  | none => replaceMainGoal []
  | some (_, left) =>
    if left == goal then throwError "simp made no progress on the claim"
    trace[arta.inspection] "simp leaves{indentD (MessageData.ofGoal left)}"
    replaceMainGoal [left]
    finish

/--
The book's equations between values among the declared background (`@[evident =]`), as
`simp` lemmas. `grind` uses an equation only where its left side occurs as a term, never
under a binder, and a reader rewrites inside a sum as anywhere else: 1.30's 0v = 0 in
"0 = ∑ₖ 0vₖ". Equations between propositions, a definition of a predicate unfolded
(`isBasis_def`), are left out: unfolded in every hypothesis, they bury the facts a step
uses, as Axler's definition of subspace did.
-/
def evidentEquations (background : Grind.ExtensionState) : MetaM SimpTheorems := do
  let mut lemmas : SimpTheorems := {}
  for origin in background.ematch.getOrigins do
    let .decl name .. := origin | continue
    let some kind := (background.ematch.find origin).head?.map (·.kind) | continue
    let inv ← match kind with
      | .eqLhs _ => pure false
      | .eqRhs _ => pure true
      | _ => continue
    let betweenValues ← forallTelescopeReducing (← getConstInfo name).type fun _ conclusion => do
      let some (α, _, _) := conclusion.eq? | return false
      return !α.isProp
    if betweenValues then
      lemmas ← lemmas.addConst name (inv := inv)
  return lemmas

/-- `attempts`, or else, for a closed fact, one that mentions no hypothesis or variable, its
evaluation by `decide`, as a reader reads off the entries of a literal matrix: last, so that
every step the attempts close is closed as before, and under a heartbeat budget of its own
(`arta.decideHeartbeats`), which, as heartbeats count Lean's work, is deterministic. If both
fail, keep the first resource limit, or report the attempts' failure. -/
def orByEvaluation (attempts : TacticM Unit) : TacticM Unit := do
  let saved ← saveState
  tryCatchRuntimeEx attempts fun error => do
    let target ← instantiateMVars (← getMainTarget)
    unless !target.hasFVar && !target.hasMVar do throw error
    let failed ← saveState
    saved.restore
    let budget := (← checkOption arta.decideHeartbeats (← getOptions) (← getRef)) * 1000
    tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := budget }) <|
        withCurrHeartbeats (evalTactic (← `(tactic| decide))))
      fun evaluationError => do
        failed.restore
        Unanswered.rethrow error
        Unanswered.rethrow evaluationError
        throw error

/-- Inspection's attempts, each with its name, in the order `inspection` tries them, for the
`inspection` tactic `stx`: outside a book, `grind` and `aesop`; inside one, `grind`, `simpAll`
(`simp_all` with the routine lemmas, then `grind` or `aesop`), `aesop`, `simpAllWithEquations`
and `simpClaimWithEquations` (the same, and the claim alone, with the encoding's lemmas and the
book's equations as well), and `generalRules`; inside a book they run at the recursion depth
`withAttemptDepth` gives. A closed fact's evaluation by `decide` (`orByEvaluation`) comes after
them all and is not among them. Named so that a certificate can say which attempt closed an
evident step, and its discharge re-run that one first. -/
def namedAttempts (stx : Syntax) : TacticM (List (String × TacticM Unit)) := do
  let some background ← Grind.getExtension? `evident
    | throwError "the background attribute `evident` is not registered"
  let lemmas ← Prerequisites.grindLemmas (background.getState (← getEnv))
  -- Without a matcher's congruence equations: `grind` adds them to the environment where it
  -- first meets the matcher, and an auxiliary of theirs is not shared between modules, so a book
  -- whose library also added them could not be imported with it.
  -- What is evident does not need them: `grind` still splits matches and reduces them on
  -- constructors.
  let grind : TacticM Unit :=
    evalGrindCore stx { matchEqs := false } none none none (extensions? := some #[lemmas])
  unless ← Prerequisites.inBook do
    return [("grind", grind),
      ("aesop", evalTactic (← `(tactic| aesop (config := { terminal := true }))))]
  let aesop := evalTactic
    (← `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })))
  -- The book's general rules (`ArtaReader.General`), with their normal forms and nothing else.
  -- Its normal forms leave the facts as they are: `simp_all` would rewrite with "span w = U"
  -- the span the rules need, as 2.32's "the list u₁, …, uₘ, w₁, …, wₙ spans V" needs it.
  -- The names a proof defines (`Let B' = …`) are read as what they name first: the rules see
  -- the list built, not its name.
  let general : TacticM Unit := do
    try evalTactic (← `(tactic| dsimp (config := { zetaDelta := true }) only [] at *)) catch _ => pure ()
    evalTactic (← `(tactic| aesop (rule_sets := [Arta.General])
      (config := { terminal := true, useDefaultSimpSet := false, useSimpAll := false, maxRuleApplications := 1000 })))
  -- What `simp_all` leaves can need a witness, which `aesop` finds by unification and
  -- `grind` only by matching.
  let grindOrAesop : TacticM Unit := do
    let saved ← saveState
    tryCatchRuntimeEx grind fun error => do
      saved.restore
      tryCatchRuntimeEx aesop fun fallbackError => do
        Unanswered.rethrow error
        throw fallbackError
  let routine ← Prerequisites.simpLemmas
  -- The book's equations in a further attempt, not in the first: rewriting with them can
  -- reshape a fact that the first attempt's `grind` uses as it stands.
  let encoding ← match ← getSimpExtension? `evident_simp with
    | some extension => extension.getTheorems
    | none => pure {}
  -- The encoding's lemmas first, since simp tries the sets in order: a basis read as Axler
  -- defines it, its vectors in U, before the routine definition, which drops them.
  let withEquations := #[encoding, routine, ← evidentEquations (background.getState (← getEnv))]
  return [("grind", grind), ("simpAll", simpAllThen #[routine] grindOrAesop), ("aesop", aesop),
    ("simpAllWithEquations", simpAllThen withEquations grindOrAesop),
    ("simpClaimWithEquations", simpClaimThen withEquations grindOrAesop),
    ("generalRules", general)]

/-- `x` at the recursion depth inspection's attempts have inside a book: among many facts,
`simp_all` recurses deeper than Lean's default allows, as in 2.43 after "so all the c's equal
0"; the depth is a resource, as the heartbeats are. -/
def withAttemptDepth {α : Type} (x : TacticM α) : TacticM α := do
  let depth := max (maxRecDepth.get (← getOptions)) deepRecursion
  withSetOption maxRecDepth depth x

@[tactic inspectionTactic] def evalInspection : Tactic := fun stx => do
  let attempts := (← namedAttempts stx).map (·.2)
  unless ← Prerequisites.inBook do return ← orByEvaluation <| firstAttempt attempts
  orByEvaluation <| withAttemptDepth <| firstAttempt attempts

/-- The main goal with only the facts `keep` among its hypotheses: every other proposition
in its context is cleared, where nothing else depends on it. -/
def focusOn (keep : Array FVarId) : TacticM Unit := do
  let goal ← getMainGoal
  let mut focused := goal
  for decl in (← goal.getDecl).lctx.decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail || keep.contains decl.fvarId then continue
    unless ← isProp decl.type do continue
    focused ← try focused.clear decl.fvarId catch _ => pure focused
  replaceMainGoal [focused]

@[tactic inspectionOfTactic] def evalInspectionOf : Tactic := fun stx => do
  -- Each fact as a hypothesis: a name, or a proof the sentence gives, as `‹0 = v + -v›`.
  let mut keep := #[]
  for fact in stx[2].getArgs do
    let proof ← instantiateMVars (← elabTerm fact none)
    if let .fvar id := proof.consumeMData then
      keep := keep.push id
    else
      let (id, goal) ← (← (← getMainGoal).assert `fact (← inferType proof) proof).intro1P
      replaceMainGoal [goal]
      keep := keep.push id
  focusOn keep
  evalInspection (mkNode ``inspectionTactic #[stx[0]])

/--
`instantiate_at_variables`: each fact about every value of a type, `∀ y : α, P y`, is added at
each variable of that type in context, as a reader takes 2.28's "every v ∈ V can be written
uniquely in the form …" at the v in hand. `grind` instantiates a fact only where a pattern of
it occurs, and a fact whose variable occurs only under another binder, as there, offers
none. At most `limit` facts are added.
-/
elab "instantiate_at_variables" : tactic => withMainContext do
  let limit := 24
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut goal ← getMainGoal
  let mut added := 0
  for h in decls do
    let type ← instantiateMVars h.type
    let .forallE _ dom _ _ := (← whnfR type) | continue
    unless ← isProp type do continue
    if ← isProp dom then continue
    for x in decls do
      if added ≥ limit then break
      if x.fvarId == h.fvarId || (← isProp x.type) then continue
      unless ← withNewMCtxDepth (isDefEq x.type dom) do continue
      let specialized := mkApp h.toExpr x.toExpr
      let (_, next) ← (← goal.assert `inst (← inferType specialized) specialized).intro1P
      goal := next
      added := added + 1
  replaceMainGoal [goal]

/--
`changes t`: `t`, failing if it leaves the goals as they were. A closer that takes a step and
then inspects adds nothing to inspection when the step does nothing: it inspects the goal
inspection alone has just failed on, at the cost of a second inspection.
-/
elab "changes " t:tactic : tactic => do
  let before ← getGoals
  evalTactic t
  if (← getGoals) == before then throwError "the step changes nothing"

end Arta.Inspection

namespace Arta

open Lean Meta Elab Tactic

/-- What kind of closer a draft tries, as its justification records it. -/
inductive Tier where
  /-- The stock oracle, `inspection`, recorded as `by inspection`. -/
  | inspection
  /-- A finishing tactic, or a reader's move followed by inspection. -/
  | tactic
  /-- A result applied: one the sentence cites. -/
  | result
  deriving DecidableEq, Repr

/--
The heartbeat budget, in thousands, of a closer of the kind `tactic` is: a little above the
most a closer of that kind needed to close a step in Chapters 1 to 7B, so that a closer that cannot close the step stops long before the draft's
budget. Inspection closed with at most 415 million heartbeats, a step taken before it with 160
million, `aesop` with 59 million, a rewrite or `grind` with a cited result with 127 million, and
`exact`, `apply`, or arithmetic with a cited result with almost none; failing, each could spend
the whole budget. `none`: the draft's budget alone.
-/
def kindBudget (tactic : String) : Option Nat :=
  let arithmetic := ["linarith", "positivity", "norm_num", "ring", "omega", "gcongr", "field_simp",
    "simp", "nlinarith"]
  if tactic == "inspection" then some 500000
  else if tactic.startsWith "inspection of " || tactic.startsWith "aesop" then some 100000
  else if arithmetic.contains tactic then some 50000
  else if tactic.startsWith "exact " || tactic.startsWith "apply " ||
      (tactic.startsWith "(have := " &&
        (tactic.endsWith "; omega)" || tactic.endsWith "; linarith)")) then some 20000
  else if tactic.startsWith "(rw [" || tactic.startsWith "grind [" ||
      tactic.startsWith "simp_all [" then some 200000
  -- A step, then inspection: a cited result applied or added, a set equality as two
  -- inclusions, a substitution, an unfolding.
  else if tactic.endsWith "inspection)" then some 250000
  else none

/-- A tactic in an oracle portfolio. -/
structure Closer where
  tier : Tier
  /-- The tactic as the oracle runs it. -/
  tactic : String
  /-- The tactic as a justification records it. -/
  recorded : String := tactic
  /-- A per-kind heartbeat cap in thousands, independent of execution grouping. -/
  budget? : Option Nat := kindBudget tactic
  /-- Whether the closer applies a result the sentence cites, so that a proof it finds must
  use that result to count. -/
  cites : Bool := false

/--
The portfolio a draft tries after its own candidates and its citations: the stock oracle,
`inspection` (`grind` with the declared background, then terminal `aesop`), then the finishing
tactics and a reader's moves.
-/
def portfolio : List Closer := [
  { tier := .inspection, tactic := "inspection" },
  { tier := .tactic, tactic := "linarith" },
  { tier := .tactic, tactic := "positivity" },
  { tier := .tactic, tactic := "norm_num" },
  { tier := .tactic, tactic := "ring" },
  { tier := .tactic, tactic := "omega" },
  { tier := .tactic, tactic := "gcongr" },
  { tier := .tactic, tactic := "field_simp" },
  { tier := .tactic, tactic := "simp" },
  { tier := .tactic, tactic := "nlinarith" },
  -- Unpacking memberships and regrouping finite sums, as a reader does at a glance: a sum
  -- of sums is a sum of termwise sums, a multiple of a sum a sum of multiples, and inside a
  -- sum the distributive properties and the associativity of scalar multiplication, which
  -- define a vector space ((a + c)v = av + cv, (ba)v = b(av)). The lemmas are the
  -- library's, so the closer parses only where the library is imported.
  { tier := .tactic, tactic := "aesop (add norm simp Set.subset_def) (add safe tactic (by simp only \
      [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, \
      Finset.smul_sum, add_smul, smul_add, mul_smul]))" },
  -- Two inclusions make an equality of sets, as "Thus removing the kth term does not change
  -- the span" (2.19) combines the inclusion shown with the evident one; and a set containing
  -- every vector is the whole space, as 2.28's "This implies that v₁, …, vₙ spans V".
  { tier := .tactic, tactic := "(apply Set.Subset.antisymm <;> inspection)" },
  { tier := .tactic, tactic := "(apply Set.eq_univ_of_forall; inspection)" },
  -- A fact about every value, taken at the values in hand.
  { tier := .tactic, tactic := "(changes (intros; instantiate_at_variables); inspection)" },
  -- A variable an equation fixes, read as its value: "k = 0, so … no elements are adjoined"
  -- (2.38) reads the list of k vectors adjoined as the empty list.
  { tier := .tactic, tactic := "(changes subst_vars; inspection)" },
  { tier := .tactic, tactic := "(apply Set.eq_univ_of_forall; intro; instantiate_at_variables; inspection)" }]

/-- The stock oracle. -/
def stockOracle : List Closer := portfolio.filter (·.tier == .inspection)

/--
Tactics that justify an obligation from the results a sentence cites (`using X, Y`),
given as source text: apply a cited result and close what remains by inspection, add it
as a fact and close by arithmetic or inspection, rewrite with it, or hand it to `grind`
or `simp`. They are tried before the stock oracle, since the author named them.
-/
def citationClosers (cited : List String) : List Closer :=
  if cited.isEmpty then [] else
  let all := ", ".intercalate cited
  -- A result whose arguments are all implicit, as an equivalence between two phrasings of a
  -- definition, is rewritten with backwards: the claim is its right side, the argument has
  -- its left.
  let each := cited.flatMap fun c => [
    s!"exact {c}", s!"apply {c}", s!"(apply {c}; inspection)", s!"(apply {c} <;> inspection)",
    s!"(have := {c}; omega)",
    s!"(have := {c}; linarith)", s!"(have := {c}; inspection)",
    s!"(rw [← {c}]; try inspection)",
    -- The result in its contrapositive, as 2.25's "Thus after each step we have constructed a
    -- linearly independent list, by the linear dependence lemma (2.19)": the claim false, the
    -- result applied to that, with as many arguments before it as it takes.
    s!"(by_contra h; have := {c} h; inspection)", s!"(by_contra h; have := {c} _ h; inspection)",
    s!"(by_contra h; have := {c} _ _ h; inspection)"]
  -- Last, the claim unpacked, then a cited result applied where it fits, as "(because
  -- subspaces must contain all finite sums of their elements)" after "x is in V₁ + ⋯ + Vₘ,
  -- so x = v₁ + ⋯ + vₘ": tried after the simpler closers, whose justifications read better.
  let unpacking := cited.map fun c => s!"aesop (add norm simp Set.subset_def) (add safe apply {c})"
  (each ++ [s!"(rw [{all}]; try inspection)", s!"grind [{all}]", s!"simp_all [{all}]"] ++
      unpacking).map
    fun tactic => { tier := .result, tactic, cites := true }

/-- Parse tactic source text in the current environment. -/
def parseTactic (source : String) : TacticM (Option Syntax) := do
  match Parser.runParserCategory (← getEnv) `tactic source with
  | .ok stx => return some stx
  | .error _ => return none

/-- How a closer ended: it closed the goal, failed on its own, or was stopped by a limit, which is no
answer: more of what ran out might turn it into a closure. -/
inductive CloserOutcome where
  | closed | failed
  | stopped (limit : ResourceLimit)
  deriving BEq

/-- Whether running a tactic, which left `goal` assigned and found the message log at `before`
messages, proved it: a proof that error recovery completed with `sorry`, as a nested `by` that
fails is, or that logged an error, proves nothing; inside a book, neither does one that uses
what the book does not permit. -/
def provedSoundly (goal : MVarId) (before : Nat) (tactic : Syntax := .missing) :
    TacticM Bool := do
  let proof ← instantiateMVars (mkMVar goal)
  if proof.hasSorry then return false
  if (← Core.getMessageLog).toList.drop before |>.any (·.severity == .error) then return false
  -- What a closer built is judged like any proof: no procedure is exempt.
  let _ := tactic
  return (← Prerequisites.refusalsIn proof).isEmpty

/-- Run `tactic` on `goal` without error recovery, and report whether it closes the goal outright, with a
proof that is sound and, inside a book, permitted (`provedSoundly`). The state is kept only if it does. -/
def closesWith (goal : MVarId) (tactic : Syntax) : TacticM CloserOutcome := do
  let saved ← saveState
  let before := (← Core.getMessageLog).toList.length
  -- Without info trees: an attempt is not part of the file, and linters that read them,
  -- such as the one for unused `simp` arguments, would report on it.
  let attempt : TacticM CloserOutcome := withEnableInfoTree false do
    let remaining ← Term.withoutErrToSorry <| Tactic.run goal <| withoutRecover <| evalTactic tactic
    unless remaining.isEmpty do return .failed
    return if ← provedSoundly goal before then .closed else .failed
  let outcome ← tryCatchRuntimeEx attempt fun error =>
    pure ((ResourceLimit.ofException? error).elim .failed .stopped)
  unless outcome == .closed do saved.restore
  return outcome

/-- Whether `tactic` closes `goal` (`closesWith`); a limit that stops it is a failure like any other. -/
def closes (goal : MVarId) (tactic : Syntax) : TacticM Bool :=
  return (← closesWith goal tactic) == .closed

/-- `x`, an inspection that decides whether a step is evident, as a reason, a contradiction, or
a step `Clearly` presents as easy: each of its attempts within a budget of its own,
`arta.evidentHeartbeats`, so that the step is evident if some attempt closes it within that
budget, whatever the order of the attempts and whatever those that fail spend. Heartbeats count
Lean's work, so the verdict is deterministic. -/
def withEvidenceBudget {α : Type} {m : Type → Type} [Monad m] [MonadOptions m] [MonadRef m]
    [MonadLiftT BaseIO m] [MonadWithOptions m] (x : m α) : m α := do
  let budget ← checkOption arta.evidentHeartbeats (← getOptions) (← getRef)
  withOptions (arta.inspection.attemptHeartbeats.set · budget) x

/-- The error of an inspection that `limit` stopped before it could tell whether a step is evident: no
defect of the step was seen, so the error keeps the limit (`ResourceLimit.ofMessage?`). -/
def undecidedStep (limit : ResourceLimit) : MessageData :=
  let option := if limit == .recursionDepth then "maxRecDepth" else "arta.evidentHeartbeats"
  limit.tagMessage m!"inspection reached a limit before it could tell whether this step is evident. \
    State the step as a claim with a justification of its own, or raise the limit with \
    `set_option {option}`"

/-- Whether the stock oracle closes `goal`, which is then assigned, each of its attempts within the budget
of what is evident (`withEvidenceBudget`). Where none closes it and a limit stopped one, that is no
answer, and the limit is thrown on (`undecidedStep`). -/
def isEvident (goal : MVarId) : TacticM Bool := do
  let mut stopped : Option ResourceLimit := none
  for closer in stockOracle do
    let some tactic ← parseTactic closer.tactic | continue
    match ← withEvidenceBudget (closesWith goal tactic) with
    | .closed => return true
    | .failed => pure ()
    | .stopped limit => stopped := stopped.or (some limit)
  if let some limit := stopped then throwError (undecidedStep limit)
  return false

/-- `x`, a draft's search for a justification, within a budget of its own,
`arta.draftSearchHeartbeats`, and never more than the declaration has left. A draft that
fails is no verdict on the text, so its budget is small, and a proof with many open sentences
reports on each of them: inspection shares whatever budget it is given among its attempts, so
a search that fails would otherwise spend all the declaration has left. -/
def withDraftBudget {α : Type} {m : Type → Type} [Monad m] [MonadOptions m]
    [MonadLiftT BaseIO m] [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m]
    [MonadReaderOf Core.Context m] (x : m α) : m α := do
  let budget := arta.draftSearchHeartbeats.get (← getOptions) * 1000
  if budget == 0 then return ← x
  withinBudget budget x

/-- A draft's search, `x`, within its budget (`withDraftBudget`): one that runs out has found
nothing. -/
def draftSearch {α : Type} {m : Type → Type} [Monad m] [MonadOptions m]
    [MonadLiftT BaseIO m] [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m]
    [MonadReaderOf Core.Context m] [MonadRuntimeException m] (x : m (Option α)) : m (Option α) :=
  tryCatchRuntimeEx (withDraftBudget x) fun _ => pure none

/--
The first of `closers` that closes `goal`, which is then left assigned. Closers
whose tactic does not parse here are skipped.
-/
def firstCloser (goal : MVarId) (closers : List Closer) : TacticM (Option Closer) := do
  for closer in closers do
    let some tactic ← parseTactic closer.tactic | continue
    if ← closes goal tactic then return some closer
  return none

end Arta
