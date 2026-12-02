import ArtaReader.Validate
import ArtaReader.Ambiguity
import ArtaReader.Clashes

/-!
# A sentence after the proof is complete

A claim that states the goal closes it, as does one stating an equation of it the other way
round, so a proof can be complete before its text ends. The next
sentence would meet Lean's bare `no goals to be solved`; instead it says which sentence
completed the proof, on which line, and what that sentence closed. Every sentence form declared before
this module is checked so (`registerGoalChecks`), and, before that, refuses a sentence inside
its justification (`ArtaReader/Opaque.lean`).

Collecting failures, a sentence that fails has its goal admitted (`ArtaReader/Collect.lean`), and
the sentences after it in its block are skipped, since what they act on was never built.
-/

namespace Arta

open Lean Elab Tactic Command

/-- What a later sentence that finds no goal open learns from the latest record before it. -/
inductive GoalRecord where
  /-- `sentence` ran with `goal` open, and so completed the proof if no sentence ran after it. -/
  | ranWith (sentence : Syntax) (goal : MessageData)
  /-- Collecting failures, a sentence of the block at `column` that failed ended here, and its
  goal was admitted (`Arta.collectSentence`): the sentences after it in that block are
  skipped. -/
  | admitted (column : Nat)

/-- The records of a proof's sentences by position, for the message when a later sentence
finds no goal open: the latest before it says what completed its proof. The proofs Lean
elaborates at once share this, each finding its own by position, since a proof's sentences all
come after an earlier proof's. It is not proof-local state, which Lean's fallback to a
sentence's own elaborator would undo. It is bounded, since only the latest entries are asked
for, and an entry lost makes only the message plainer. -/
initialize withGoal : IO.Ref (Array (String.Pos.Raw × GoalRecord)) ← IO.mkRef #[]

/-- Record `record` at `here`, dropping the older half of the records when they are many. -/
def recordGoal (here : String.Pos.Raw) (record : GoalRecord) : IO Unit :=
  withGoal.modify fun entries =>
    (if entries.size ≥ 512 then entries.extract 256 entries.size else entries).push (here, record)

/-- The column of the block of the sentence `stx`, where its first word is. -/
def sentenceColumn (stx : Syntax) : CoreM (Option Nat) := do
  return stx.getPos?.map ((← getFileMap).toPosition · |>.column)

/-- Record that collecting failures admitted the goal of `stx`, which failed, so that the
sentences after it in its block, finding no goal open, are skipped. Recorded where `stx` ends,
after every sentence inside it. -/
def recordAdmitted (stx : Syntax) : CoreM Unit := do
  if let (some stop, some column) := (stx.getTailPos?, ← sentenceColumn stx) then
    recordGoal stop (.admitted column)

/-- Before each sentence: one that finds no goal open is past the end of its proof, and says
which sentence completed it and where, its error final (`no_fallback`), not the elaborator's
after it; a case the analysis omitted says why it did. One after a failure collected in its
block is skipped. Otherwise the sentence's own elaborator runs. -/
@[no_fallback] def checkGoalOpen : Tactic := fun stx => do
  match ← getUnsolvedGoals with
  | goal :: _ =>
    if let some here := stx.getPos? then
      let shown ← goal.withContext do addMessageContext (indentExpr (← goal.getType))
      recordGoal here (.ranWith stx shown)
    throwUnsupportedSyntax
  | [] =>
    let latest ← match stx.getPos? with
      | some here => pure <| (← withGoal.get).foldl (init := none) fun latest entry =>
          if entry.1 < here && latest.all (·.1 < entry.1) then some entry else latest
      | none => pure none
    let latest : Option GoalRecord := latest.map (·.2)
    -- After a failure collected in this block, there is nothing for the sentence to act on.
    if let some (.admitted column) := latest then
      if (← sentenceColumn stx) == some column then return
    -- A case the analysis omitted, given after its last open case, is told why it was omitted.
    if stx.getKind == ``caseSentence then checkNotOmitted (casePattern stx)
    if stx.getKind == ``eachCaseSentence then
      match caseSelectionOf stx with
      | .named patterns => for pattern in patterns do checkNotOmitted pattern
      -- `In each remaining case` after the last case: none remains.
      | .each true => throwErrorAt stx[1] noCaseRemains
      | .each false => pure ()
    if let some (.ranWith previous shown) := latest then
      let words := ((previous.getSubstring?.map (·.toString)).getD "").splitOn "\n"
      let line := ((← getFileMap).toPosition (previous.getPos?.getD 0)).line
      throwErrorAt stx m!"the proof is complete before this sentence: `{words.head!.trimAscii}` \
        (line {line}) closed its last goal,{shown}\nas a claim does that states the goal, or an \
        equation of it the other way round"
    throwErrorAt stx "the proof is complete before this sentence"

/-- The forms that remark on a proof already complete, as `This completes the proof`, and
so run with no goal open. -/
def afterCompletion : List Name :=
  [``completesSentence, ``completesImplication, ``implicationsShown]

-- Check, before each sentence of every form declared so far but those that remark on a
-- complete proof (`afterCompletion`), that a goal is open (`checkGoalOpen`); and, before each
-- sentence of every form, first, that no sentence is inside its justification
-- (`refuseSentenceInJustification`, ArtaReader/Opaque.lean). Not a sentence, so not documented as
-- one in the vocabulary.
def registerGoalChecks : CommandElabM Unit := do
  for kind in (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·) do
    unless afterCompletion.contains kind do
      elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.checkGoalOpen))
    elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.refuseSentenceInJustification))

-- Internal, run here, not a command of the language: no word is reserved for it.
run_cmd registerGoalChecks

end Arta
