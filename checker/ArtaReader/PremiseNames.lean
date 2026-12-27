import Lean
import ArtaReader.Budget

/-! Library-declared names for the premises of introduction rules. -/
namespace Arta.PremiseNames
open Lean Meta

/-- A newly named premise is an ordinary goal aim. Established unique-witness and direction
aims retain their existing readings; the sentence grammar contains no mathematical descriptors. -/
inductive Kind where
  | uniqueness
  | otherDirection
  | goal
  deriving BEq, Inhabited

/-- A phrase identifies one propositional premise of a checked introduction rule. -/
structure Declaration where
  rule : Name
  words : List String
  premise : Nat
  kind : Kind
  deriving Inhabited

initialize extension : SimpleScopedEnvExtension Declaration (Array Declaration) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

/-- The explicit proposition-valued arguments of a rule, in binder order. -/
def proofArguments (arguments : Array Expr) (binders : Array BinderInfo) : MetaM (Array Nat) := do
  (Array.range arguments.size).filterM fun i => do
    return binders[i]!.isExplicit && (← isProp (← inferType arguments[i]!))

/-- Name a proposition-valued premise (zero based, defaulting to the last one). New rules
use a goal aim; aliases inherit the same rule premise's reading. An explicit `as` declares that reading. -/
syntax (name := premiseNameAttribute) "premise_name" str (num)? (&"as" ident)? : attr

initialize registerBuiltinAttribute {
  name := `premiseNameAttribute
  descr := "a library-declared name for an introduction rule's premise"
  add := fun rule stx scope => do
    let some phrase := stx[1].isStrLit? | throwError "a premise name is written as a string"
    let words := phrase.splitOn " "
    unless !words.isEmpty && words.all (fun w => !w.isEmpty && w.all (fun c => c.isAlphanum || c == '_')) do
      throwError "a premise name is nonempty words separated by single spaces"
    let count ← (do
      let head ← mkConstWithFreshMVarLevels rule
      let (arguments, binders, result) ← forallMetaTelescopeReducing (← inferType head)
      unless ← isProp result do throwError "an introduction rule concludes a proposition"
      return (← proofArguments arguments binders).size : MetaM Nat).run'
    unless count > 0 do throwError "an introduction rule has no propositional premises"
    let premise := stx[2].getOptional?.bind Syntax.isNatLit? |>.getD (count - 1)
    unless premise < count do throwError "premise {premise} is outside this rule's {count} propositional premises"
    let kind ← if stx[3].getNumArgs == 0 then
      pure ((extension.getState (← getEnv)).find? (fun entry => entry.rule == rule && entry.premise == premise) |>.map (·.kind) |>.getD Kind.goal)
    else
      match stx[3][1].getId with
      | `uniqueness => pure .uniqueness
      | `other_direction => pure .otherDirection
      | `goal => pure .goal
      | _ => throwError "the certified premise reading is `uniqueness`, `other_direction`, or `goal`"
    unless (extension.getState (← getEnv)).all (fun existing => existing.words != words || existing.kind == kind) do
      throwError "the phrase already names a premise with a different certified reading"
    extension.add { rule, words, premise, kind } scope
}

/-- All declarations of the phrase currently in scope. -/
def declarations (env : Environment) (words : List String) : Array Declaration :=
  (extension.getState env).filter (·.words == words)

/-- A phrase's canonical certified reading, provided its declarations agree. -/
def kindOf? (env : Environment) (words : List String) : Option Kind := do
  let entries := declarations env words
  let first ← entries[0]?
  if entries.all (·.kind == first.kind) then some first.kind else none

/-- Whether the current subgoal has the declared premise's type. This checks an already
opened introduction premise without inspecting any mathematical goal shape. -/
def matchesGoal (entry : Declaration) (target : Expr) : MetaM Bool := withoutModifyingState do
  let head ← mkConstWithFreshMVarLevels entry.rule
  let (arguments, binders, _) ← forallMetaTelescopeReducing (← inferType head)
  let indices ← proofArguments arguments binders
  let some index := indices[entry.premise]? | return false
  isDefEq (← inferType arguments[index]!) target

/-- The arguments of a declared introduction rule whose conclusion is the goal, as the goal and the
instances in scope determine them, and which of them are its premises. -/
private def argumentsAt? (entry : Declaration) (target : Expr) :
    MetaM (Option (Array Expr × Array Nat)) := do
  let head ← mkConstWithFreshMVarLevels entry.rule
  let (arguments, binders, conclusion) ← forallMetaTelescopeReducing (← inferType head)
  unless ← isDefEq conclusion target do return none
  for i in [:arguments.size] do
    if binders[i]! == .instImplicit && !(← arguments[i]!.mvarId!.isAssigned) then
      try arguments[i]!.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType arguments[i]!)))
      catch error => Unanswered.rethrow error
  return some (arguments, ← proofArguments arguments binders)

/-- The named premise of a declared introduction rule whose conclusion is the goal, if the goal determines
it: no part of it is left to a local fact. -/
def premiseOf? (entry : Declaration) (target : Expr) : MetaM (Option Expr) := withoutModifyingState do
  let some (arguments, indices) ← argumentsAt? entry target | return none
  let some selected := indices[entry.premise]? | return none
  let premise ← instantiateMVars (← inferType arguments[selected]!)
  return if premise.hasExprMVar then none else some premise

/-- Find the named missing premise of a declared introduction rule whose conclusion is the
goal and whose other premises follow from local facts. Candidates supported by a newer local fact
take precedence. The returned type contains no metavariables. -/
def remainingPremise? (entries : Array Declaration) (target : Expr) : MetaM (Option Expr) := do
  let mut best : Option (Expr × Nat) := none
  for entry in entries do
    let candidate ← withoutModifyingState do
      let some (arguments, indices) ← argumentsAt? entry target | return none
      let some selected := indices[entry.premise]? | return none
      let others := indices.filter (· != selected)
      if others.isEmpty then return none
      let facts := (← getLCtx).decls.toArray.reverse.filterMap id
      let mut newestSupport := facts.size
      for index in others do
        let mut found := false
        for (fact, rank) in facts.zipIdx do
          if fact.isImplementationDetail then continue
          let premiseType ← instantiateMVars (← inferType arguments[index]!)
          -- A displayed relation is known as stated. A function that unfolds to it is not a
          -- second displayed direction; its pointwise proof may be exactly what this aim starts.
          unless premiseType.consumeMData.getAppFn.constName? ==
              fact.type.consumeMData.getAppFn.constName? do continue
          let saved ← saveState
          if ← isDefEq premiseType fact.type then
            arguments[index]!.mvarId!.assign fact.toExpr
            found := true
            newestSupport := min newestSupport rank
            break
          saved.restore
        unless found do return none
      let premise ← instantiateMVars (← inferType arguments[selected]!)
      if premise.hasExprMVar then return none
      return some (premise, newestSupport)
    if let some current := candidate then
      match best with
      | none => best := some current
      | some previous => if current.2 < previous.2 then best := some current
  return best.map (·.1)

end Arta.PremiseNames
