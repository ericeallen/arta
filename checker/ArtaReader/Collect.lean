import ArtaReader.Completion
import ArtaReader.ReservedNames

/-!
# Collecting failures past a thrown error

Collecting failures (`arta.collectFailures`, `lake build -K collectFailures`), a failed check
of a text is a warning marked `[collected]`, so that one build reports every failure. A failure
that ends the module's build would hide the failures of every module importing it: in one
transcription, five such failures left 535 of 773 modules undiagnosed. So, collecting, no
failure of a sentence ends the build:

- A sentence whose elaborator throws is reported as a collected warning naming the error, and
  its goal is admitted (`collectSentence`). The sentences after it in its block are skipped
  (`checkGoalOpen`), since what they would act on was never built.
- An error a sentence logs, as Lean's term elaborator logs an unknown identifier and goes on, is
  a collected warning too.
- A sentence that does not parse is read, with the rest of its block, as an `unreadSentence`
  (`ArtaReader/Sentence.lean`), whose goal is admitted here.

Every sentence form declared before this module is wrapped so. Outside
collect mode, or where error recovery is off, as under `first`, nothing changes.
-/

namespace Arta

open Lean Elab Tactic Command

/-- The option, never set by a text, that `collectSentence` sets to one more than the byte
position of the sentence it is elaborating, so that it lets that sentence's own elaborators run
rather than wrapping the sentence again. -/
def collectingSentenceAt : Name := `arta.collectingSentenceAt

/-- Turn every error logged since the log held `before` unreported messages into a warning
marked `[collected]`, so that it does not fail the module's build. -/
def collectLoggedErrors (before : Nat) : CoreM Unit :=
  modify fun s =>
    let messages := s.messages.unreported.toArray
    let collected := messages.mapIdx fun i message =>
      if i < before || message.severity != .error then message
      else { message with severity := .warning, data := collectedMessage message.data }
    { s with messages := { s.messages with
      unreported := collected.foldl (init := {}) fun log message => log.push message } }

/-- Admit the main goal, if there is one, for a sentence that failed while failures are
collected. Within a budget of its own, since the failure may have spent the declaration's
heartbeats. Whether a goal was admitted. -/
def admitMainGoal : TacticM Bool := do
  let goal :: others ← getUnsolvedGoals | return false
  withCurrHeartbeats (admitGoal goal)
  setGoals others
  return true

/-- A sentence while failures are collected, and error recovery is on: elaborated by its own
elaborators, every error it logs made a collected warning, and an error it throws, a heartbeat
budget it exhausts included, reported as a collected warning, after which its state is as before
it but for its messages, and its goal is admitted. Otherwise it declines, and the sentence's
own elaborators run. Final (`no_fallback`), so that a sentence is never elaborated twice. -/
@[no_fallback] def collectSentence : Tactic := fun stx => do
  unless collecting (← getEnv) (← getOptions) && (← read).recover do throwUnsupportedSyntax
  let some here := stx.getPos? | throwUnsupportedSyntax
  let marker := here.byteIdx + 1
  if (← getOptions).get collectingSentenceAt 0 == marker then throwUnsupportedSyntax
  let before := (← Core.getMessageLog).unreported.size
  let saved ← Tactic.saveState
  tryCatchRuntimeEx
    (withOptions (·.set collectingSentenceAt marker) (evalTactic stx))
    fun ex => do
      -- An abort follows an error already logged, which is collected below; any other
      -- internal exception is control flow, not a failure.
      let reported ← match ex with
        | .internal id _ => if isAbortExceptionId id then pure none else throw ex
        | .error ref message => pure (some (ref, message))
      let messages ← Core.getMessageLog
      saved.restore
      Core.setMessageLog messages
      let admitted ← admitMainGoal
      if admitted then recordAdmitted stx
      if let some (ref, message) := reported then
        let ref := if ref.getPos?.isSome then ref else stx
        let note := if admitted then
            m!"\nIts goal is admitted, and the sentences after it in its block are skipped."
          else m!""
        logWarningAt ref (collectedMessage (message ++ note))
  collectLoggedErrors before

/-- A sentence that does not parse, read with the rest of its block while failures are
collected (`unreadSentence`): its parse error reported as a collected warning where it is, and
its goal admitted. Read so only while failures are collected; elaborated otherwise, its error is
an error. -/
@[tactic unreadSentence] def elabUnreadSentence : Tactic := fun stx => do
  let error := stx[1]
  let message := m!"this sentence does not parse: {error.getAtomVal}"
  unless collecting (← getEnv) (← getOptions) do throwErrorAt error message
  let note := if ← admitMainGoal then
      m!"\nIt and the rest of its block are skipped, and its goal is admitted."
    else m!"\nIt and the rest of its block are skipped."
  logWarningAt error (collectedMessage (message ++ note))

-- Wrap every sentence form declared so far in `collectSentence`, tried before the form's own
-- elaborators and `checkGoalOpen`. Run once, here, rather than declared as a command, which
-- would reserve its name as a keyword.
run_cmd do
  for kind in (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·) do
    elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.collectSentence))

/-- The end of a Arta proof while failures are collected: never written, but placed after a
proof's sentences by `collectOpenGoalsAtEnd`. -/
syntax (name := collectOpenGoals) "arta_collect_open_goals" : tactic

/-- The goals a proof leaves open at its end, while failures are collected: a collected
warning, as Lean's `unsolved goals` would be an error, and the goals admitted, so that the
modules importing this one build. -/
@[tactic collectOpenGoals] def elabCollectOpenGoals : Tactic := fun stx => do
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  logWarningAt stx (collectedMessage m!"unsolved goals\n{goalsToMessageData goals}\nThey are \
    admitted.")
  for goal in goals do withCurrHeartbeats (admitGoal goal)
  setGoals []

/-- The declaration `stx` with `arta_collect_open_goals` after its proof's sentences, if its
value is a ArtaReader proof, `by` and a block one of whose tactics is a sentence
(`isSentenceSyntax`). -/
def withOpenGoalsCollected? (stx : Syntax) : CommandElabM (Option Syntax) := do
  let decl := stx[1]
  let some i := decl.getArgs.findIdx? (·.isOfKind ``Lean.Parser.Command.declValSimple)
    | return none
  let value := decl[i]
  let body := value[1]
  unless body.isOfKind ``Lean.Parser.Term.byTactic do return none
  let block : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨body[1]⟩
  let env ← getEnv
  -- Placed once: the declaration with it declines, and Lean's own elaborator runs.
  if (block.raw.find? (·.isOfKind ``collectOpenGoals)).isSome then return none
  unless (block.raw.find? (isSentenceSyntax env)).isSome do return none
  let collected ← withRef body `(by ($block:tacticSeq); arta_collect_open_goals)
  return some (stx.setArg 1 (decl.setArg i (value.setArg 1 collected)))

/-- While failures are collected, a ArtaReader proof's goals left open at its end are collected
too (`elabCollectOpenGoals`): its declaration is elaborated with `arta_collect_open_goals`
after its sentences. Outside collect mode, Lean's own `unsolved goals` is an error, as before.
A declaration already so elaborated, or not a ArtaReader proof, declines. -/
@[command_elab Lean.Parser.Command.declaration]
def collectOpenGoalsAtEnd : CommandElab := fun stx => do
  unless collecting (← getEnv) (← getOptions) do throwUnsupportedSyntax
  let some collected ← withOpenGoalsCollected? stx | throwUnsupportedSyntax
  elabCommand collected

end Arta
