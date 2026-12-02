import Lean
import ArtaReader.Rules
import ArtaReader.ProofLocal

/-!
# Equivalent conditions

A result that "the following are equivalent" is stated `Arta.Equivalent [p, q, r]`, its
conditions labeled `(a)`, `(b)`, `(c)` in order, and proved as Axler proves it: "First
suppose (a) holds … proving that (a) implies (b). Now suppose (b) holds …". Each
supposition opens an implication from its condition, whose conclusion the text names only
when it closes it, so the open implication's goal is a metavariable no claim can assign.
The equivalence closes once the implications and equivalences in scope connect every
condition: its proof is a chain of "if and only if"s, each built from paths of them.

The labels themselves, and what a label names, are `ArtaReader/Labels.lean`'s: a label the
statement declares names its item, any other letter its condition by position.

A chain of implications, `Arta.Implications [p, q, r]`, is proved by the same sentences,
and closes once each condition reaches the next. It is the form a proof's implications take
when they are proved for every value and then applied to another, as Axler applies the
implications of 7.53 to S*: a fact `∀ x, Implications l` (or `Equivalent l`) gives the
implications of its instance among the conditions of the goal.
-/

namespace Arta.Conditions

open Lean Meta Elab Tactic

/-- The elements of a list literal `[x, y, z]`. -/
partial def listElements? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← instantiateMVars e
  let rec go (e : Expr) (found : Array Expr) : Option (Array Expr) :=
    match e.consumeMData with
    | .app (.app (.app (.const ``List.cons _) _) x) rest => go rest (found.push x)
    | .app (.const ``List.nil _) _ => some found
    | _ => none
  return go e #[]

/-- Whether `e` states that the conditions of a list are equivalent or form a chain of
implications. -/
def isConditionsClaim (e : Expr) : Bool :=
  e.isAppOfArity ``Arta.Equivalent 1 || e.isAppOfArity ``Arta.Implications 1

/-- The conditions of a goal `Equivalent l` or `Implications l`: the list, and its
elements. -/
def conditionsOf? (target : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let target ← instantiateMVars target
  unless isConditionsClaim target.consumeMData do return none
  let list := target.consumeMData.appArg!
  return (← listElements? list).map (list, ·)

/-- The conditions in scope: of the main goal, or of the goal an open implication returns to. -/
def conditionsInScope : TacticM (Option (Expr × Array Expr)) := do
  for goal in ← getGoals do
    if let some conditions ← conditionsOf? (← goal.getType) then return some conditions
  return none

/-- The letter labeling condition `index`. -/
def letter (index : Nat) : Char := Char.ofNat ('a'.toNat + index)

/-- The tag of the goal the proof returns to once the implication from condition `index`
is concluded: the equivalence, with the implication as the fact `this`. -/
def resumeTag (index : Nat) : Name := .mkSimple s!"{resumePrefix}{letter index}"
where resumePrefix := "after_implication_from_"

/-- The condition whose implication a goal waits for, by its tag. -/
def resumesFrom? (tag : Name) : Option Nat :=
  match tag.eraseMacroScopes with
  | .str .anonymous s =>
    if s.startsWith resumeTag.resumePrefix && s.length == resumeTag.resumePrefix.length + 1 then
      some (s.back.toNat - 'a'.toNat)
    else none
  | _ => none

/-- The implication open around the main goal: its condition, and the goal the proof returns
to when it is concluded. The goals of an implication come before that goal. It is sought
among the goals after the main one, then among `outside`, the goals open beside the blocks
being elaborated, innermost first, where it is when a case's block is in the implication. -/
def openImplication? (outside : List MVarId := []) : TacticM (Option (Nat × MVarId)) := do
  for goal in (← getUnsolvedGoals).drop 1 ++ outside do
    if let some from_ := resumesFrom? (← goal.getTag) then return some (from_, goal)
  return none

/-- The index of `p` among `conditions`, without assigning anything. -/
def indexOf? (conditions : Array Expr) (p : Expr) : MetaM (Option Nat) := do
  if p.hasMVar then return none
  for i in [:conditions.size] do
    if ← withNewMCtxDepth (isDefEq conditions[i]! p) then return some i
  return none

/-- The implications from a fact `fact : Equivalent l` that some of the conditions are
equivalent, as "(b), (c), and (d) are equivalent" proves them: an edge between each two
elements of `l` among `conditions`, by `Equivalent.iff`. -/
def equivalenceEdges (conditions : Array Expr) (fact list : Expr) :
    MetaM (Array (Nat × Nat × Expr)) := do
  let some props ← listElements? list | return #[]
  let indices ← props.mapM (indexOf? conditions)
  let length ← mkAppM ``List.length #[list]
  let bound (k : Nat) := mkDecideProof
    (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit k) length)
  let mut edges := #[]
  for a in [:props.size] do
    for b in [:props.size] do
      let (some i, some j) := (indices[a]!, indices[b]!) | continue
      unless a != b do continue
      let iff := mkAppN (mkConst ``Arta.Equivalent.iff)
        #[list, fact, mkNatLit a, mkNatLit b, ← bound a, ← bound b]
      -- The edge states its conditions, not the list's elements `l[a]`, `l[b]`.
      let edge ← withLocalDeclD `h conditions[i]! fun h => do
        mkLambdaFVars #[h] (← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, h]) conditions[j]!)
      edges := edges.push (i, j, edge)
  return edges

/-- The implications from a fact `fact : Implications l` that its conditions form a chain:
an edge from each element of `l` among `conditions` to each later one, by
`Implications.imp`. -/
def chainEdges (conditions : Array Expr) (fact list : Expr) :
    MetaM (Array (Nat × Nat × Expr)) := do
  let some props ← listElements? list | return #[]
  let indices ← props.mapM (indexOf? conditions)
  let length ← mkAppM ``List.length #[list]
  let natProp (rel : Name) (a b : Expr) := mkApp4 (mkConst rel [0]) (mkConst ``Nat)
    (mkConst (if rel == ``LT.lt then ``instLTNat else ``instLENat)) a b
  let mut edges := #[]
  for a in [:props.size] do
    for b in [a + 1:props.size] do
      let (some i, some j) := (indices[a]!, indices[b]!) | continue
      let imp := mkAppN (mkConst ``Arta.Implications.imp)
        #[list, fact, mkNatLit a, mkNatLit b,
          ← mkDecideProof (natProp ``LE.le (mkNatLit a) (mkNatLit b)),
          ← mkDecideProof (natProp ``LT.lt (mkNatLit b) length)]
      -- The edge states its conditions, not the list's elements `l[a]`, `l[b]`.
      let edge ← withLocalDeclD `h conditions[i]! fun h => do
        mkLambdaFVars #[h] (← mkExpectedTypeHint (mkApp imp h) conditions[j]!)
      edges := edges.push (i, j, edge)
  return edges

/-- The instances of a fact `fact : ∀ xs, C l` that conditions are equivalent or form a chain,
whose list has an element among `conditions`: each instance, found by matching an element of
`l` with a condition, with its claim `C l` there. A chain proved for every operator gives the
implications of its instance at S. -/
def instancesAmong (conditions : Array Expr) (fact type : Expr) :
    MetaM (Array (Expr × Expr)) := do
  unless type.isForall && isConditionsClaim type.getForallBody.consumeMData do return #[]
  let (xs, _, claim) ← forallMetaTelescope type
  let some props ← listElements? claim.consumeMData.appArg! | return #[]
  let mut found := #[]
  for prop in props do
    for condition in conditions do
      let saved ← saveState
      if ← isDefEq prop condition then
        -- An instance only if the match determines every variable and hypothesis.
        let (instance_, claim) := (← instantiateMVars (mkAppN fact xs), ← instantiateMVars claim)
        unless instance_.hasMVar || claim.hasMVar ||
            (← found.anyM fun (_, c) => isDefEq c claim) do
          found := found.push (instance_, claim)
      saved.restore
  return found

/-- The implications among `conditions` that the facts in scope give: a proof of
`conditions[i] → conditions[j]` for each edge `(i, j)`. -/
def implications (conditions : Array Expr) : MetaM (Array (Nat × Nat × Expr)) := do
  let mut edges := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if type.hasMVar then continue
    for (fact, claim) in ← instancesAmong conditions decl.toExpr type do
      edges := edges ++ (← if claim.isAppOfArity ``Arta.Equivalent 1
        then equivalenceEdges conditions fact claim.appArg!
        else chainEdges conditions fact claim.appArg!)
    match type.consumeMData with
    | .forallE _ p q _ =>
      unless q.hasLooseBVars do
        if let (some i, some j) := (← indexOf? conditions p, ← indexOf? conditions q) then
          edges := edges.push (i, j, decl.toExpr)
    | type =>
      if type.isAppOfArity ``Iff 2 then
        if let (some i, some j) := (← indexOf? conditions type.appFn!.appArg!,
            ← indexOf? conditions type.appArg!) then
          edges := edges.push (i, j, ← mkAppM ``Iff.mp #[decl.toExpr])
          edges := edges.push (j, i, ← mkAppM ``Iff.mpr #[decl.toExpr])
      else if type.isAppOfArity ``Arta.Equivalent 1 then
        edges := edges ++ (← equivalenceEdges conditions decl.toExpr type.appArg!)
      else if type.isAppOfArity ``Arta.Implications 1 then
        edges := edges ++ (← chainEdges conditions decl.toExpr type.appArg!)
  return edges

/-- A proof of `conditions[i] → conditions[j]` along a path of `edges`, if there is one. -/
def pathProof? (conditions : Array Expr) (edges : Array (Nat × Nat × Expr)) (i j : Nat) :
    MetaM (Option Expr) := do
  -- Breadth first, each condition reached once, with the proof that reaches it.
  let mut reached : Std.HashMap Nat (Expr → MetaM Expr) := {}
  reached := reached.insert i pure
  let mut frontier := #[i]
  while !frontier.isEmpty && !reached.contains j do
    let mut next := #[]
    for k in frontier do
      let some toK := reached[k]? | continue
      for (from_, to, proof) in edges do
        if from_ == k && !reached.contains to then
          reached := reached.insert to fun h => return mkApp proof (← toK h)
          next := next.push to
    frontier := next
  let some toJ := reached[j]? | return none
  withLocalDeclD `h conditions[i]! fun h => do
    mkLambdaFVars #[h] (← toJ h)

/-- The goals, `Equivalent l` or `Implications l`, that `closeEquivalence?` has closed, latest
last: what `We have shown that (a) ⇒ (b) ⇒ …` speaks of, read in the context the implications
were shown in. -/
initialize closedEquivalences : ProofLocal (Array MVarId) ← ProofLocal.register #[]

/-- Close `goal`, `Equivalent l`, if the implications in its context connect every
condition (`Rule.equivalent`), or `Implications l`, if they connect each condition to the
next (`Rule.implications`); report whether it did. -/
def closeEquivalence? (goal : MVarId) : MetaM Bool := goal.withContext do
  if ← goal.isAssigned then return false
  let some (list, conditions) ← conditionsOf? (← goal.getType) | return false
  let equivalence := (← instantiateMVars (← goal.getType)).consumeMData.isAppOfArity
    ``Arta.Equivalent 1
  let edges ← implications conditions
  -- A chain of "if and only if"s, or of implications, from the last pair back.
  let mut chain := mkConst ``True.intro
  for k' in [:conditions.size - 1] do
    let k := conditions.size - 2 - k'
    let some forward ← pathProof? conditions edges k (k + 1) | return false
    let link ← if equivalence then
        let some backward ← pathProof? conditions edges (k + 1) k | return false
        mkAppM ``Iff.intro #[forward, backward]
      else pure forward
    chain ← mkAppM ``And.intro #[link, chain]
  let rule := if equivalence then ``Rule.equivalent else ``Rule.implications
  let proof := mkAppN (mkConst rule) #[list, chain]
  -- The chain's type is the definition of `Equivalent` unfolded.
  unless ← isDefEq (← inferType chain) (← goal.getType) do return false
  goal.assign proof
  closedEquivalences.modify (·.push goal)
  return true

end Arta.Conditions
