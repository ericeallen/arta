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

/-- Preserve a limit before converting an exception to a refusal or diagnostic string. -/
def ResourceLimit.rethrow {m : Type → Type} [Monad m] [MonadExceptOf Exception m]
    (error : Exception) : m Unit := do
  if (ofException? error).isSome then throw error

/-- Preserve kernel limits when crossing into Lean's elaborator diagnostics. -/
def throwKernelError {m : Type → Type} {α : Type} [Monad m] [MonadError m] [MonadOptions m]
    (error : Kernel.Exception) (operation : String := "") (options : Options := {}) : m α := do
  let detail := error.toMessageData options
  let message := if operation.isEmpty then detail else m!"{operation}: {detail}"
  match error with
  | .deterministicTimeout => throwError (ResourceLimit.heartbeats.tagMessage message)
  | .deepRecursion => throwError (ResourceLimit.recursionDepth.tagMessage message)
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
