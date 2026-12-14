module
public import ArtaReader.RangeObligations

/-!
# Range Sites of the Formula Elaborator

The formula elaborator (`Elaborate.lean`) reads range sites through the `RangeSites` class, one
method per operation, and each mode of reading is an instance of it. This module holds the
oracle's instance, `ReadingM`, which checks every site locally through `Ranges.lean`, and the
written map that every mode keeps. Registered mode, which records mandatory obligations in an
inventory instead, is another instance, outside the trusted build.

**Design choices:**
- **Single elaborator, one class of range sites (`RangeSites`).** The walk names no mode: it
  calls `readIndex`, `readFormation`, `recordLeading`, `underGuard` and `recordOperation` on
  whatever instance it runs at, so no helper of the walk can run an oracle operation inside a
  registered reading, and the trusted build holds no registered branch.
-/

public section
namespace ArtaReader.Range
open Lean

/-- The written map, which every interpretation of the formula elaborator keeps. -/
structure ReadingState where
  written : WrittenNodes := .empty

def ReadingState.oracle : ReadingState := {}

abbrev ReadingM := StateT ReadingState FormulaRead

/-- Grammar alternatives recover ordinary refusals. Missing dependencies and the
reserved diagnostic pass through. Exhaustion in either mode bypasses this handler
entirely, so the allowance cannot choose which reading wins. -/
instance : MonadExceptOf String ReadingM where
  throw e := throwThe Canonical.Error (.refused e)
  tryCatch act recover := tryCatchThe Canonical.Error act fun
    | .refused e => if Search.isExhaustion e then throwThe Canonical.Error (.refused e) else recover e
    | .noVerdict e => throwThe Canonical.Error (.noVerdict e)

def ReadingM.insertWritten (path : Position) (row : TypedNode) : ReadingM Unit := do
  let state ← get
  let nodes ← state.written.insert path row
  set {state with written := nodes}

/-- Read the abstracted ellipsis body once. Its two endpoint patterns can then
refer to the same typed nodes. Range declarations still belong to the slot. -/
def ReadingM.swapWritten (nodes : WrittenNodes) : ReadingM WrittenNodes := do
  let previous := (← get).written
  modify fun s => {s with written := nodes}
  return previous

/-- The range operations the formula elaborator performs at written sites, one method per
operation. The oracle (`ReadingM`, below) checks each site locally. Registered mode, outside the
trusted build, records its obligations instead. -/
class RangeSites (m : Type → Type) where
  /-- The context in which a written site is read. -/
  currentContext : {Γ : Binders} → Context Γ → m (Context Γ)
  insertWritten : Position → TypedNode → m Unit
  swapWritten : WrittenNodes → m WrittenNodes
  readIndex : {Γ : Binders} → Position → Context Γ → Term Γ → Term Γ → m (Term Γ)
  readFormation : {Γ : Binders} → Position → Context Γ → Formation Γ → m (Term Γ)
  recordLeading : {Γ : Binders} → Position → Context Γ → LeadingGuard Γ → (index : Name) →
    Term ({name := index} :: Γ) → Term (implicationBinder :: Γ) → m Unit
  /-- Keep the written guard active while its body reads operands and resolves rows. -/
  underGuard : {Γ : Binders} → {α : Type} → GuardKind → Position → Term Γ → m α → m α
  recordOperation : {Γ : Binders} → Position → Context Γ → Term Γ → m (Term Γ)

export RangeSites (currentContext insertWritten swapWritten readIndex readFormation recordLeading
  underGuard recordOperation)

/-- The oracle uses closed local evidence. A displayed leading term needs a registered reading. -/
instance : RangeSites ReadingM where
  currentContext c := pure c
  insertWritten := ReadingM.insertWritten
  swapWritten := ReadingM.swapWritten
  readIndex _ c d x := liftM (index c d x)
  readFormation _ c formation := liftM (formation.localDomain c)
  recordLeading _ _ _ _ _ _ := liftM (throw "a displayed leading term needs its guarded equality" : Read Unit)
  underGuard _ _ _ program := program
  recordOperation _ _ selected := pure selected

def recordWritten {m : Type → Type} [Monad m] [MonadLiftT Read m] [RangeSites m]
    (path : Position) (c : Context Γ) (term : Term Γ) : m (Term Γ) := do
  let c ← currentContext c
  insertWritten path (← TypedNode.ofTerm c term)
  return term

def readRange {m : Type → Type} [Monad m] [MonadLiftT FormulaRead m] [RangeSites m]
    (pos : Position) (c : Context Γ) (lower upper : Endpoint Γ) : m (Term Γ) := do
  let c ← currentContext c
  readFormation pos c (← formation c lower upper)

end ArtaReader.Range
