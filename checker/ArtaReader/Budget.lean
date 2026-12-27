import Lean

/-!
# Heartbeat budgets

Two kinds of question run on a heartbeat budget of their own, by what an end without an answer means.

A question on whose answer a refusal rests has three answers (`Answer`): yes, no, and none, since a check
refuses only when it has observed a defect in an input (the Definition, 8.1), and a comparison that would
not finish has observed nothing. There the file gets no verdict, and the error names the limit. Such a
question takes the smaller of its own budget, an option that a text may raise, and what the declaration
has left (`askWithin`), so that one that would not finish leaves time for the next.

A check that *accepts* when it runs out (the degenerate-witness check, which finds nothing if it
cannot finish) runs on a floor the checked file cannot lower (`withBudgetFloors`): each budget it
depends on is at least its default, whatever the file sets. A file may raise such a budget, which
only lets the check find more. A witness that was never tried, because a search of Lean's own stopped,
is another matter: unless another witness shows the fault, the check has no answer. A check that has
no verdict when it runs out (`ResourceLimit`) runs on the same floor: whether a sign has a meaning
already is asked with it (`Meaning.searchBudgets`).
-/

namespace Arta

open Lean

/-- A required check that stops at a resource limit has no verdict. -/
inductive ResourceLimit where
  | heartbeats | recursionDepth | timeout | memory
  /-- A bound of the search for a proof's certificate (`Certify.Search.Bounds`). -/
  | certificateSearch
  deriving BEq, ToJson, FromJson

def ResourceLimit.code : ResourceLimit → String
  | .heartbeats => "heartbeat-limit"
  | .recursionDepth => "recursion-depth-limit"
  | .timeout => "timeout"
  | .memory => "memory-limit"
  | .certificateSearch => "certificate-search-limit"

private def ResourceLimit.tag : ResourceLimit → Name
  | .heartbeats => `runtime.maxHeartbeats
  | .recursionDepth => `runtime.maxRecDepth
  | .timeout => `arta.timeout
  | .memory => `arta.memory
  | .certificateSearch => `arta.certificateSearch

def ResourceLimit.tagMessage (limit : ResourceLimit) (message : MessageData) : MessageData :=
  .tagged limit.tag message

def ResourceLimit.ofMessage? (message : MessageData) : Option ResourceLimit :=
  if message.hasTag (fun tag => tag == ResourceLimit.tag .heartbeats || tag == `nested.runtime.maxHeartbeats) then
    some .heartbeats
  else if message.hasTag (fun tag => tag == ResourceLimit.tag .recursionDepth || tag == `nested.runtime.maxRecDepth) then
    some .recursionDepth
  else [.timeout, .memory, .certificateSearch].find? fun limit => message.hasTag (· == limit.tag)

def ResourceLimit.ofException? (error : Exception) : Option ResourceLimit :=
  ofMessage? error.toMessageData

/-- The limit that the kernel reached, if that is what `error` says. An interrupt is none: it is thrown on
(`throwKernelError`). Each exception has its case, so that one which Lean adds is not taken for a
refusal unread. -/
def ResourceLimit.ofKernel? : Kernel.Exception → Option ResourceLimit
  | .deterministicTimeout => some .heartbeats
  | .deepRecursion => some .recursionDepth
  | .excessiveMemory => some .memory
  | .unknownConstant .. | .alreadyDeclared .. | .declTypeMismatch .. | .declHasMVars ..
  | .declHasFVars .. | .funExpected .. | .typeExpected .. | .letTypeMismatch ..
  | .exprTypeMismatch .. | .appTypeMismatch .. | .invalidProj .. | .thmTypeIsNotProp .. | .other ..
  | .interrupted => none

/-- Why a check has no answer: it stopped at a limit, or at an error of its own, or it does not know a step of the
proof (`Accounted`). None is a defect of the text that it read, so the text has no verdict. -/
inductive Unanswered where
  | limit (limit : ResourceLimit)
  | unknownStep
  | fault
  deriving BEq, Inhabited

/-- One word: the limit's own, `unknownStep` or `fault`. -/
instance : ToJson Unanswered := ⟨fun
  | .limit limit => toJson limit
  | .unknownStep => "unknownStep"
  | .fault => "fault"⟩

instance : FromJson Unanswered := ⟨fun json =>
  if json == "fault" then return .fault
  else if json == "unknownStep" then return .unknownStep
  else .limit <$> fromJson? json⟩

/-- `message` with a mark that says why there is no answer (`Unanswered.ofMessage?`). -/
def Unanswered.tagMessage (message : MessageData) : Unanswered → MessageData
  | .limit reached => reached.tagMessage message
  | .unknownStep => .tagged `arta.unknownStep message
  | .fault => .tagged `arta.fault message

def Unanswered.ofMessage? (message : MessageData) : Option Unanswered :=
  if message.hasTag (· == `arta.fault) then some .fault
  else if message.hasTag (· == `arta.unknownStep) then some .unknownStep
  else (ResourceLimit.ofMessage? message).map .limit

/-- Why the check that `error` stopped has no answer. An error that does not say why is a fault. -/
def Unanswered.ofException (error : Exception) : Unanswered :=
  (ofMessage? error.toMessageData).getD .fault

/-- Throw `error` again if it says why there is no answer, before it becomes a refusal or a string. -/
def Unanswered.rethrow {m : Type → Type} [Monad m] [MonadExceptOf Exception m]
    (error : Exception) : m Unit := do
  if (ofMessage? error.toMessageData).isSome then throw error

/-- `read`, but an error that says why there is no answer is thrown even where Lean only logs it, as it logs the error of
a search that it had postponed: who takes the state back takes the message with it. -/
def Unanswered.thrown {α : Type} (read : Elab.TermElabM α) : Elab.TermElabM α := do
  let before ← Core.getMessageLog
  let throwLogged : Elab.TermElabM Unit := do
    let logged := (← Core.getMessageLog).toList.drop before.toList.length
    if let some message := logged.find? fun message => (ofMessage? message.data).isSome then
      Core.setMessageLog before
      throwError message.data
  let found ← try Elab.Term.withoutErrToSorry read catch error => throwLogged; throw error
  throwLogged
  return found

/-- What the trial reading `read` finds, or `none` where it fails for a reason of its own. What says why there is no
answer is thrown again, even where Lean only logged it (`thrown`). -/
def Unanswered.trial? {α : Type} (read : Elab.TermElabM α) : Elab.TermElabM (Option α) := do
  try some <$> thrown read catch error => rethrow error; return none

/-! ## Three answers -/

/-- The answer to a question on which a refusal can rest. `stopped` is no answer: Lean reached a limit first.
It keeps the error, which names the limit. -/
inductive Answer where
  | yes
  | no
  | stopped (error : Exception)
  deriving Inhabited

def Answer.ofBool (holds : Bool) : Answer := if holds then .yes else .no

def Answer.isYes : Answer → Bool
  | .yes => true
  | _ => false

/-- The answer, for a check that ends where there is none. -/
def Answer.get {m : Type → Type} [Monad m] [MonadExceptOf Exception m] : Answer → m Bool
  | .yes => return true
  | .no => return false
  | .stopped error => throw error

/-- `get`, for a check that ends at `ref` where there is no answer, and says there what it cannot tell: `question`,
as "whether the proof uses this claim". -/
def Answer.at {m : Type → Type} [Monad m] [MonadExceptOf Exception m] (answer : Answer) (ref : Syntax)
    (question : MessageData) : m Bool :=
  match answer with
  | .stopped error => throw <| .error ref m!"the check cannot tell {question}: {error.toMessageData}"
  | answer => answer.get

/-- Whether `ask` says yes to one of `candidates`. The first yes decides, and without one, a candidate that `ask`
gives no answer leaves the question open. -/
def anyYes {α : Type} {m : Type → Type} [Monad m] (candidates : Array α) (ask : α → m Answer) : m Answer := do
  let mut found := Answer.no
  for candidate in candidates do
    match ← ask candidate with
    | .yes => return .yes
    | .no => pure ()
    | .stopped error => if found matches .no then found := .stopped error
  return found

/-- Whether `ask` says yes to all of `candidates`. The first no decides, as the first yes does in `anyYes`. -/
def allYes {α : Type} {m : Type → Type} [Monad m] (candidates : Array α) (ask : α → m Answer) : m Answer := do
  let mut found := Answer.yes
  for candidate in candidates do
    match ← ask candidate with
    | .yes => pure ()
    | .no => return .no
    | .stopped error => if found matches .yes then found := .stopped error
  return found

/-- Preserve kernel limits when crossing into Lean's elaborator diagnostics. -/
def throwKernelError {m : Type → Type} {α : Type} [Monad m] [MonadError m] [MonadOptions m]
    (error : Kernel.Exception) (operation : String := "") (options : Options := {}) : m α := do
  let detail := error.toMessageData options
  let message := if operation.isEmpty then detail else m!"{operation}: {detail}"
  if let some limit := ResourceLimit.ofKernel? error then throwError (limit.tagMessage message)
  if let .interrupted := error then throwInterruptException
  throwError message

/-- `x` within `heartbeats` (raw heartbeats, not thousands), counted from its start, and never
more than the declaration has left: `min heartbeats left`, where `left` is what the ambient
`maxHeartbeats` leaves, or `heartbeats` itself where the ambient budget is unlimited (0). At least
one heartbeat, since Lean reads 0 as unlimited. For a step that no refusal rests on where it runs out;
one that a refusal rests on is `askWithin`. -/
def withinBudget {α : Type} {m : Type → Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m] [MonadReaderOf Core.Context m]
    (heartbeats : Nat) (x : m α) : m α := do
  let core ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - core.initHeartbeats
  let left := if core.maxHeartbeats == 0 then heartbeats
    else core.maxHeartbeats - min used core.maxHeartbeats
  withTheReader Core.Context ({ · with maxHeartbeats := max 1 (min heartbeats left) }) <|
    withCurrHeartbeats x

/-- What `ask` answers within `budget`, an option that counts thousands of heartbeats, 0 for none of its own, and
never more than the declaration has left. An error is no answer. Where `budget` itself ran out, the error names
it, since Lean knows only `maxHeartbeats`, which a text would raise in vain. -/
def askWithin {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadControlT CoreM m]
    [MonadWithReaderOf Core.Context m] [MonadReaderOf Core.Context m] [MonadOptions m] [MonadRuntimeException m]
    (budget : Lean.Option Nat) (ask : m Answer) : m Answer := do
  let thousands := budget.get (← getOptions)
  let start ← IO.getNumHeartbeats
  let answer ← tryCatchRuntimeEx (if thousands == 0 then ask else withinBudget (thousands * 1000) ask)
    fun error => return .stopped error
  let spent := (← IO.getNumHeartbeats) - start
  match answer with
  | .stopped error =>
    unless error.isMaxHeartbeat && thousands != 0 && thousands * 1000 < spent do return answer
    return .stopped <| .error error.getRef <| ResourceLimit.heartbeats.tagMessage
      m!"(deterministic) timeout, maximum number of heartbeats ({thousands}) has been reached\n\n\
        Note: Use `set_option {budget.name} <num>` to set the limit."
  | answer => return answer

/-- A budget option that a check which accepts when it runs out reads, and whether its 0 means no
limit, a raise a file may make, or something smaller (a share of what is left). `least` is what the
check needs: the option's default, or more where Lean stops at the option without a word. -/
structure BudgetFloor where
  option : Lean.Option Nat
  zeroIsUnlimited : Bool
  least : Nat := option.defValue

/-- Whether `value` is at least what the check needs, or no limit. -/
def BudgetFloor.admits (floor : BudgetFloor) (value : Nat) : Bool :=
  floor.least ≤ value || (value == 0 && floor.zeroIsUnlimited)

/-- `options` with each of `floors` at least what it needs, or 0 where 0 means no limit. -/
def floorBudgets (floors : List BudgetFloor) (options : Options) : Options :=
  floors.foldl (init := options) fun options floor =>
    if floor.admits (floor.option.get options) then options else floor.option.set options floor.least

/-- Lean passes over an instance of `synthInstance.maxSize` parts or more and does not say so, which would read as “no”.
No search comes to as many as here. An instance has one part more than the instances that it uses have together, so one
step of a search at most doubles the greatest number, and this one takes 2 ^ 24 steps. A doubling costs about 1,250
heartbeats. So Lean's limit of 20 million for a search ends it a thousand times sooner, and Lean reports that. Only a
text that sets `synthInstance.maxHeartbeats` to 0 has no such limit. -/
def anyInstanceSize : BudgetFloor :=
  { option := Meta.synthInstance.maxSize, zeroIsUnlimited := false, least := 2 ^ 2 ^ 24 }

register_option arta.comparisonHeartbeats : Nat := {
  defValue := 20000
  descr := "heartbeat budget, in thousands, for each comparison of two formulas that a refusal can rest on; \
    one that runs out has no answer, and the check no verdict; 0: whatever the declaration has left"
}

/-- How deep Lean may recurse where one question takes more than its default of 512 and the heartbeats bound it:
among many facts, or in a formula nested a hundred deep. -/
def deepRecursion : Nat := 8192

/-- What `compare`, a comparison of two formulas, says within the budget of one (`arta.comparisonHeartbeats`). It may
recurse as deep as `deepRecursion`: two sums of boxes in boxes can differ in the innermost alone. -/
def comparing (compare : MetaM Bool) : MetaM Answer :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth deepRecursion }) <|
    askWithin arta.comparisonHeartbeats (.ofBool <$> compare)

/-- Whether `a` and `b` are the same by definition, up to values for the unknowns in them: reducibly, or else
unfolding further (`comparing`). -/
def sameByDefinition (a b : Expr) : MetaM Answer :=
  comparing (Meta.withReducible (Meta.isDefEq a b) <||> Meta.isDefEq a b)

/-- `x` with each of `floors` at least what it needs (`floorBudgets`), and Lean's recursion limit at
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
