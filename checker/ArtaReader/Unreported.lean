import ArtaReader.Scopes

/-!
# No goal admitted without an error

ArtaReader never leaves `sorry` in a proof without an error that says why. Lean's own error recovery
relies on the same rule: it does not report an error whose message mentions a synthetic `sorry`,
the mark of a part that failed and was admitted, since the error that admitted that part was
reported already. And when a tactic block throws, Lean admits every goal still open and reports
the exception. So an exception Lean does not report leaves the proof admitted with no error at
all. An elaborator that undoes a failed attempt's messages and then rethrows its exception breaks
the rule, since a `catch` in `TacticM` restores the message log: the first error is undone, and
the second is never reported. Writing Axler's 7.61 met exactly that.
A justification's argument had the wrong type,
and the "type mismatch" that followed named the `sorry` the argument had become. The proof was
accepted with its goals admitted, and nothing was said.

So every sentence is guarded (`guardAdmissions`) while the declaration has reported no failure,
and none shows in what the sentence was given (`failedBefore`):

- a sentence that throws an error Lean would not report, because it names a synthetic `sorry`, has
  the error reported as text, which Lean does report;
- a sentence that aborts has that reported, since an elaborator aborts only after reporting an
  error;
- a sentence that leaves a synthetic `sorry` in the proof of a goal it acted on is an error.

Where failures are collected or drafts are logged, a warning counts as a reported failure, since
those modes report failures as warnings (`reportFailure`, `Discharge.draft`). The admissions
ArtaReader makes on purpose, the obligations admitted in the `statements` phase or by
`arta.admitObligations`, are not synthetic, and `arta-lean check` reports them as unjustified.
-/

namespace Arta

open Lean Elab Tactic

/-- The option, never set by a text, that `guardAdmissions` sets for the sentence it guards, so
that the sentence's own elaborators run inside the guard rather than the guard again. Its value is
one more than twice the sentence's position, or two more for a scope (`scopedSentence`), which
begins where its opener does. -/
def guardingSentenceAt : Name := `arta.guardingSentenceAt

/-- The value of `guardingSentenceAt` while `stx` is guarded, if `stx` has a position. -/
def guardMarker? (stx : Syntax) : Option Nat :=
  stx.getPos?.map fun here => 2 * here.byteIdx + if stx.isOfKind ``scopedSentence then 2 else 1

/-- Whether `stx` is being guarded now. An elaborator installed after the guard is tried before it,
and checks this before acting, so that it runs inside the guard.
-/
def guarding (stx : Syntax) : CoreM Bool := do
  return (guardMarker? stx).any ((← getOptions).get guardingSentenceAt 0 == ·)

/-- Whether the declaration has reported a failure so far: an error, or, where failures are
collected or drafts logged, a warning. -/
def failureReported : CoreM Bool := do
  let log ← Core.getMessageLog
  if log.hasErrors then return true
  let options ← getOptions
  unless collecting (← getEnv) options || !(arta.draftLog.get options).isEmpty do return false
  let warns (m : Message) : Bool := m.severity == .warning
  return log.reported.any warns || log.unreported.any warns

/-- Whether a failure before the sentence shows in what it was given: a synthetic `sorry` in the
type of one of `goals` or of a hypothesis, as where the statement did not elaborate, its error
reported apart from the proof. An error or a `sorry` that follows from it is that failure's. -/
def failedBefore (goals : List MVarId) : MetaM Bool :=
  goals.anyM fun g => do
    let decl ← g.getDecl
    if (← instantiateMVars decl.type).hasSyntheticSorry then return true
    decl.lctx.anyM fun d => return (← instantiateMVars d.type).hasSyntheticSorry

/-- The error a sentence threw, `message`, which Lean would not report because it names a
synthetic `sorry`, restated as text, which it does. -/
def unreportedFailure (message : MessageData) : CoreM MessageData := do
  return m!"{← message.toString}\nThis error mentions a `sorry` that an earlier failure left, \
    and that failure's own error was lost, so Lean would have reported neither and admitted the \
    goal."

/-- What a sentence that admitted part of its goal without an error is told. -/
def silentAdmission : MessageData :=
  m!"this sentence leaves `sorry` in the proof without reporting an error: part of its goal was \
    admitted and nothing says why. ArtaReader never admits a goal silently, so this is a defect in \
    ArtaReader."

/-- Each sentence, run by its own elaborators, and then guarded while the declaration has reported
no failure (`failureReported`) and none shows in what the sentence was given (`failedBefore`).
If it throws an error that names a synthetic `sorry`, the error is reported as text. If it
aborts, that is reported. If it leaves a synthetic `sorry` in a goal it was given, that is an
error, thrown where error recovery is off. Final (`no_fallback`), so that a sentence is never
elaborated twice. -/
@[no_fallback] def guardAdmissions : Tactic := fun stx => do
  let some marker := guardMarker? stx | throwUnsupportedSyntax
  if ← guarding stx then throwUnsupportedSyntax
  let goals ← getUnsolvedGoals
  -- Caught without restoring the state, so that what the sentence reported stays.
  let thrown? ← tryCatchRuntimeEx
    (do withOptions (·.set guardingSentenceAt marker) (evalTactic stx); pure none)
    (fun e => pure (some e))
  if let some e := thrown? then
    unless (← failureReported) || (← failedBefore goals) do
      match e with
      | .error ref message =>
        if message.hasSyntheticSorry then logErrorAt ref (← unreportedFailure message)
      | .internal id _ =>
        if isAbortExceptionId id then
          logErrorAt stx m!"this sentence stopped without reporting an error, which would have \
            left its goal admitted silently. ArtaReader never admits a goal silently, so this is a \
            defect in ArtaReader."
    throw e
  if (← failureReported) || (← failedBefore goals) then return
  let admitted ← goals.anyM fun g => return (← instantiateMVars (mkMVar g)).hasSyntheticSorry
  if admitted then
    unless (← read).recover do throwErrorAt stx silentAdmission
    logErrorAt stx silentAdmission

-- Guard every sentence form declared so far and every scope, tried before all their other
-- elaborators. Run once, here, rather than declared as a command, which would reserve its name
-- as a keyword.
run_cmd do
  let kinds := (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·)
  for kind in kinds ++ [``scopedSentence] do
    Command.elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.guardAdmissions))

end Arta
