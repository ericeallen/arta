import Lean

/-!
# Heartbeat budgets

Two kinds of check run on a heartbeat budget, and they treat running out in opposite ways.

A check that *refuses* when it runs out (a comparison of two statements that would not finish
counts as "not the same") takes the smaller of its own fixed budget and what the declaration has
left (`withinBudget`): a file that lowers `maxHeartbeats` is honoured, and a fixed budget never
raises it.

A check that *accepts* when it runs out (the degenerate-witness check, which finds nothing if it
cannot finish) runs on a floor the checked file cannot lower (`withBudgetFloors`): each budget it
depends on is at least its default, whatever the file sets. A file may raise such a budget, which
only lets the check find more.
-/

namespace Arta

open Lean

/-- A required check that stops at a resource limit has no verdict. -/
inductive ResourceLimit where
  | heartbeats | recursionDepth | timeout
  deriving BEq, ToJson, FromJson

def ResourceLimit.code : ResourceLimit → String
  | .heartbeats => "heartbeat-limit"
  | .recursionDepth => "recursion-depth-limit"
  | .timeout => "timeout"

private def ResourceLimit.tag : ResourceLimit → Name
  | .heartbeats => `runtime.maxHeartbeats
  | .recursionDepth => `runtime.maxRecDepth
  | .timeout => `arta.timeout

def ResourceLimit.tagMessage (limit : ResourceLimit) (message : MessageData) : MessageData :=
  .tagged limit.tag message

def ResourceLimit.ofMessage? (message : MessageData) : Option ResourceLimit :=
  if message.hasTag (fun tag => tag == ResourceLimit.tag .heartbeats || tag == `nested.runtime.maxHeartbeats) then
    some .heartbeats
  else if message.hasTag (fun tag => tag == ResourceLimit.tag .recursionDepth || tag == `nested.runtime.maxRecDepth) then
    some .recursionDepth
  else if message.hasTag (· == ResourceLimit.tag .timeout) then some .timeout
  else none

def ResourceLimit.ofException? (error : Exception) : Option ResourceLimit :=
  ofMessage? error.toMessageData

/-- The limit that the kernel reached, if that is what `error` says. -/
def ResourceLimit.ofKernel? : Kernel.Exception → Option ResourceLimit
  | .deterministicTimeout => some .heartbeats
  | .deepRecursion => some .recursionDepth
  | _ => none

/-- Preserve a limit before converting an exception to a refusal or diagnostic string. -/
def ResourceLimit.rethrow {m : Type → Type} [Monad m] [MonadExceptOf Exception m]
    (error : Exception) : m Unit := do
  if (ofException? error).isSome then throw error

/-- Preserve kernel limits when crossing into Lean's elaborator diagnostics. -/
def throwKernelError {m : Type → Type} {α : Type} [Monad m] [MonadError m] [MonadOptions m]
    (error : Kernel.Exception) (operation : String := "") (options : Options := {}) : m α := do
  let detail := error.toMessageData options
  let message := if operation.isEmpty then detail else m!"{operation}: {detail}"
  if let some limit := ResourceLimit.ofKernel? error then throwError (limit.tagMessage message)
  match error with
  | .excessiveMemory => throwError (MessageData.tagged `arta.kernelResource message)
  | .interrupted => throwInterruptException
  | _ => throwError message

/-- `x` within `heartbeats` (raw heartbeats, not thousands), counted from its start, and never
more than the declaration has left: `min heartbeats left`, where `left` is what the ambient
`maxHeartbeats` leaves, or `heartbeats` itself where the ambient budget is unlimited (0). At least
one heartbeat, since Lean reads 0 as unlimited. For a check that refuses when it runs out. -/
def withinBudget {α : Type} {m : Type → Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m] [MonadReaderOf Core.Context m]
    (heartbeats : Nat) (x : m α) : m α := do
  let core ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - core.initHeartbeats
  let left := if core.maxHeartbeats == 0 then heartbeats
    else core.maxHeartbeats - min used core.maxHeartbeats
  withTheReader Core.Context ({ · with maxHeartbeats := max 1 (min heartbeats left) }) <|
    withCurrHeartbeats x

/-- A budget option that a check which accepts when it runs out reads, and whether its 0 means no
limit, a raise a file may make, or something smaller (a share of what is left). -/
structure BudgetFloor where
  option : Lean.Option Nat
  zeroIsUnlimited : Bool

/-- `options` with each of `floors` at least its default, or 0 where 0 means no limit. -/
def floorBudgets (floors : List BudgetFloor) (options : Options) : Options :=
  floors.foldl (init := options) fun options floor =>
    let value := floor.option.get options
    if value == 0 && floor.zeroIsUnlimited then options
    else floor.option.set options (max value floor.option.defValue)

/-- `x` with each of `floors` at least its default (`floorBudgets`), and Lean's recursion limit at
least its default: for a check that accepts when it runs out, so that the file it checks cannot
switch it off by lowering a budget. -/
def withBudgetFloors {α : Type} {m : Type → Type} [Monad m] [MonadWithOptions m]
    [MonadWithReaderOf Core.Context m] (floors : List BudgetFloor) (x : m α) : m α :=
  withOptions (floorBudgets floors) <|
    withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth defaultMaxRecDepth }) x

end Arta

/-! Structural quotation lookup shared between the indexed checker (`ArtaCore`) and the
book reader (`ArtaReader`), kept in this shared leaf module so both call `ArtaCore.quotedFact?`
without copying it and without changing the release import closure. -/
namespace ArtaCore
open Lean Meta

/-- Bound names alone are ignored; metadata, binder information and all nodes remain. -/
partial def sameTerm : Expr → Expr → Bool
  | .bvar a, .bvar b => a == b
  | .fvar a, .fvar b => a == b
  | .mvar a, .mvar b => a == b
  | .sort a, .sort b => a.isEquiv b
  | .const a ls, .const b ms => a == b && ls.length == ms.length && (ls.zip ms).all (fun (u, v) => u.isEquiv v)
  | .app f a, .app g b => sameTerm f g && sameTerm a b
  | .lam _ a b i, .lam _ c d j => i == j && sameTerm a c && sameTerm b d
  | .forallE _ a b i, .forallE _ c d j => i == j && sameTerm a c && sameTerm b d
  | .letE _ a v b n, .letE _ c w d m => n == m && sameTerm a c && sameTerm v w && sameTerm b d
  | .lit a, .lit b => a == b
  | .mdata a e, .mdata b f => a == b && sameTerm e f
  | .proj a i e, .proj b j f => a == b && i == j && sameTerm e f
  | _, _ => false

/-- A quotation compares the written expression up to bound names and binder visibility.
Only the comparison of universe levels differs between lookup and the record check. -/
private def compareQuotedFormula {m : Type → Type} [Monad m] (levels : Level → Level → m Bool) :
    Expr → Expr → m Bool
  | .sort u, .sort v => levels u v
  | .const a us, .const b vs => do
    unless a == b && us.length == vs.length do return false
    (us.zip vs).allM fun (u, v) => levels u v
  | .app f a, .app g b
  | .lam _ f a _, .lam _ g b _
  | .forallE _ f a _, .forallE _ g b _ => do
    return (← compareQuotedFormula levels f g) && (← compareQuotedFormula levels a b)
  | .letE _ a v b n, .letE _ c w d k => do
    return n == k && (← compareQuotedFormula levels a c) &&
      (← compareQuotedFormula levels v w) && (← compareQuotedFormula levels b d)
  | .mdata a e, .mdata b f => do return a == b && (← compareQuotedFormula levels e f)
  | .proj a i e, .proj b j f => do return a == b && i == j && (← compareQuotedFormula levels e f)
  | a, b => pure (sameTerm a b)

def sameQuotedFormula (formula fact : Expr) : Bool :=
  Id.run (compareQuotedFormula (fun u v => pure (u.isEquiv v)) formula fact)

/-- Resolve the quotation in the original telescope. Trial assignments of native-open levels
belong only to this comparison. Even a successful lookup leaves the reading's levels open. -/
def quotedFact? (ctx : LocalContext) (formula : Expr) : MetaM (Option LocalDecl) :=
  ctx.findDeclRevM? fun fact => do
    if fact.isLet || fact.type.hasMVar then return none
    let agrees ← if formula.hasLevelMVar then withoutModifyingState do
      unless ← compareQuotedFormula isLevelDefEq formula fact.type do return false
      unless ← processPostponed (mayPostpone := false) do return false
      return sameQuotedFormula (← instantiateMVars formula) fact.type
    else pure (sameQuotedFormula formula fact.type)
    return if agrees then some fact else none

end ArtaCore
