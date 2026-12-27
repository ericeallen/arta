import ArtaReader.Structure
import ArtaReader.ProofParts
import ArtaReader.Similarly
import ArtaReader.Operations
import ArtaReader.Formulas
import ArtaReader.ForEach
import ArtaReader.Properties
import ArtaReader.Transcription
import ArtaReader.Statements
import ArtaReader.Opaque
import ArtaReader.Theorems
import ArtaReader.StatementCheck
import ArtaReader.WordFormulas
import ArtaReader.WrittenGoal
import ArtaReader.Accounted

/-!
# Validating correspondence

Whether a ArtaReader proof's kernel term is what its text says it is. The validator walks a theorem's sentences and its proof term together.
Each goal consumes a prefix of the sentences, as a tactic proof does, so that `First
suppose` hands the sentences after its direction to the other one. At each sentence:

* the term must apply the sentence's rule (`Arta.Rule`);
* the variables the rule binds must carry the names the text gives them;
* each claim the text states, elaborated again in the context rebuilt from the term's
  binders, must be the claim the rule records, up to reducible unfolding;
* each assertion the sentence's word makes must hold of the justification the term
  records, by the definitions of `ArtaReader.Assertions`.

The implementation of the sentences is not consulted. A bug in it can make validation
fail, but not make the text say something the proof does not. The validator elaborates
claim text, as Lean elaborates a theorem's statement, and it runs the stock oracle for the
two assertions defined by it; otherwise it only reads the term.

Not yet validated: the reduction of `Without loss of generality`, beyond locating the
branch that continues under the supposition.
-/

namespace Arta.Validate

open Lean Meta Elab Term

/-- A place where the text and its proof term disagree. -/
structure Mismatch where
  ref : Syntax
  message : MessageData
  /-- A native source/foundation policy failure, outside positional correspondence. -/
  policy : Bool := false
  /-- A correspondence failure while reading an admitted goal. This only classifies the
  diagnostic; the validator still records and refuses the mismatch. -/
  admissionDerived : Bool := false
  /-- The want of a `Take`, for which the reader refuses the text too (`takeLinter`). -/
  wantsTake : Bool := false

/-- What a check of a proof found: the mismatches, and what stopped it before its end, if anything did. -/
structure Found where
  mismatches : Array Mismatch := #[]
  stop? : Option Exception := none

instance : Append Found where
  append a b := { mismatches := a.mismatches ++ b.mismatches, stop? := a.stop?.or b.stop? }

/-- What `check` finds, or what stops it. -/
def Found.of (check : TermElabM (Array Mismatch)) : TermElabM Found :=
  tryCatchRuntimeEx (return { mismatches := ← check }) fun stop => return { stop? := some stop }

/-- The mismatches. Each is a defect of the text, whatever the check would have said if it had not stopped. Where it found
none, it has no answer, and what stopped it is thrown. -/
def Found.decided (found : Found) : Command.CommandElabM (Array Mismatch) := do
  if found.mismatches.isEmpty then if let some stop := found.stop? then throw stop
  return found.mismatches

/-- An implication between conditions, open. -/
structure OpenImplication where
  /-- The condition supposed. -/
  supposed : Nat
  /-- The condition the proof concludes. -/
  concluded : Nat
  /-- The number of goals of the whole proof open outside the implication: the walk's, and
  those beside the blocks it is in (`Scope.goalsOutside`), so that the implication's end may be
  in a block, as in a case, and is counted there as the whole proof. -/
  outside : Nat
  /-- Whether the text has named the conclusion yet; until it does, no claim can close it. -/
  named : Bool := false

/-- A block the walk has completed: where it is, its sentences, the goal that they prove, and the context
they began in, whose variables a replay's `let`s name, with what the text says of these. A replay walks its
sentences again (`walkSimilarly`), so the letters of its goal are those of this one. -/
structure WalkedBlock where
  site : Blocks.Site
  sentences : List Syntax
  goal : Goal
  lctx : LocalContext
  said : FVarIdMap Said
  introduced : NameMap FVarId
  deriving Inhabited

/-- What the elaborator's tag on a goal says of it, which the sentence that begins the goal's text
reads (`beginPart`, `elabTo`): it is the rest of a result from part `label` on; that the witness
`Take` supplied for "there exists a unique" is the only one; or the second direction of an "if
and only if", after `First suppose`. A goal without a tag begins a result's parts at `(a)`. -/
inductive GoalTag where
  | part (label : Char)
  | uniqueness
  | otherDirection
  deriving BEq

/-- The part a goal's text begins with, by its tag: `(a)` unless an earlier label split the
result (`partOf`). -/
def GoalTag.expectedPart : Option GoalTag → Char
  | some (.part label) => label
  | _ => 'a'

/-! ## What the walk records for the certificate

When `arta-lean dev certify` asks, the walk records where it reads each
sentence, and what it elaborates there, in an `IO.Ref` of `Scope`. Nothing it decides reads the
record. -/

/-- Where the walk reads a sentence: its local context and instances, the goal it reads the
sentence against, and what the text in scope is about there: the conditions labels name
(`Scope.conditions?`), and the unique existence a definition's block proves
(`Scope.propertyDefinition?`). -/
structure Snapshot where
  proof? : Option Expr := none
  sentence : Syntax
  lctx : LocalContext
  localInstances : LocalInstances
  /-- The section variables, as the walk binds them to the theorem's parameters
  (`Term.Context.sectionFVars`), which local notation that refers to one names. -/
  sectionFVars : NameMap Expr := {}
  goal : Expr
  headingParts? : Option (Array ProofParts.Part) := none
  conditions? : Option (Array Expr) := none
  /-- The items of the statement's labelled list, as the theorem's parameters state them, which
  its labels name (`ArtaReader.Labels`). -/
  statement? : Option (Array Expr) := none
  defining? : Option (Name × Expr) := none
  /-- A replay is read after substitution, not at the original source position. -/
  replayed : Bool := false

/-- A formula the walk elaborated: the syntax, the context it elaborated it in, and what it got. -/
structure Elaboration where
  stx : Syntax
  lctx : LocalContext
  localInstances : LocalInstances
  sectionFVars : NameMap Expr := {}
  expected? : Option Expr
  /-- Whether this value must inhabit its expected type, as a substitution's replacement does.
  Most formula readings use the expected type only as an elaboration hint. -/
  ensureType : Bool := false
  expr : Expr
  /-- For an untyped choice's property, the proof's existential its whole claim was read against
  (`recordChoiceProperty`): elaborating the property alone may give other instance paths. -/
  choice? : Option Expr := none

/-- A `Case` or named group pattern as the walk resolved it, matching it to a branch of the
proof (`caseItemFor`): the sentence and selected pattern; the constructor of the branch, as the extraction names it; the names the case gives
the branch's binders; and, for a case of a disjunction, the disjunct it states, with the context
of the analysis it is read in. `matchedRule?` is the rule that `caseItemFor` found the pattern for; a case that is
found in another way has none. -/
structure ResolvedCase where
  sentence : Syntax
  pattern : Syntax
  constructor : Name
  matchedRule? : Option Name := none
  names : Array Name
  disjunct? : Option Expr := none
  branchIndex? : Option Nat := none
  lctx : LocalContext
  localInstances : LocalInstances := #[]
  sectionFVars : NameMap Expr := {}
  /-- The names the case's patterns give values that a premise names again, each with its value:
  `written` of `Case some x, written, where parse x = some stored, and written = stored`, whose
  branch has one value for both. The case's block calls it by the premise's name; its premises
  are read where the pattern's name is the value's too. -/
  aliases : Array (Name × FVarId) := #[]
  /-- A replay is read after substitution, not at the original source position. -/
  replayed : Bool := false

/-- An unfolding recorded by the independent source walk, by definition or by an equation
proof: its statement before and after, in the context where it was restated. -/
structure Unfolded where
  lctx : LocalContext
  before : Expr
  after : Expr
  /-- The independent walk actually replaced the local type without an equation proof.
  Proof-based restatements and goal proposals are candidates, not local type changes. -/
  replacesLocalType : Bool := false
  /-- This local type changed definitionally before entering the cases. Deferred changes
  recorded inside a case cannot be applied to the context outside it. -/
  beforeCases : Bool := false

/-- A replay that the walk has made of a block: the sentences that it reads again, the context that they
began in, and the context that it reads them in, with the variables that its `let`s put there. -/
structure Replayed where
  sentences : List Syntax
  first : LocalContext
  lets : Array FVarId
  lctx : LocalContext
  localInstances : LocalInstances
  sectionFVars : NameMap Expr := {}

/-- A claim that the text says is the goal, where the proof gives the goal's ∃s what their letters name
(`Rule.closesWith`): the context, the claim and the goal as the proof records them, its step from the one to the
other, and the goal as the text writes it. The kernel's term cannot show those letters, so the certificate reads
them here. -/
structure Completed where
  lctx : LocalContext
  claim : Expr
  goal : Expr
  glue : Expr
  written : Expr

/-- A claim that names the witness of its own ∃ by the letter, `taking x = t`: the context, `t` in the text, and
the claim, as the proof records it and as the text writes it. The certificate's rows look for `x` in the
first, so it asks whether the second binds `x` at the same ∃. -/
structure Witnessed where
  lctx : LocalContext
  value : Syntax
  recorded : Expr
  written : Expr

/-- The walk's record of one proof: the variables of the context it began in, which are no
variables of the certificate's context, its snapshots in the order it read the sentences, its
elaborations in the order it made them, the cases it resolved, the hypotheses it restated
as an unfolding left no trace of, the replays it made, the claims it completed to the goal, and those that
name a witness. -/
structure WalkRecord where
  links : Array (Syntax × LocalContext × Expr × Expr × Array CitationOrigin) := #[]
  reasons : Array (Syntax × Array CitationOrigin) := #[]
  operations : Array (Syntax × LocalDecl × Expr × Expr) := #[]
  outside : Std.HashSet FVarId := {}
  /-- Model numbers of recorded locals. Erased locals retain their numbers; each branch's
  new locals start after the retained prefix, rather than compressing the visible context. -/
  numbers : Std.HashMap FVarId Nat := {}
  snapshots : Array Snapshot := #[]
  elaborations : Array Elaboration := #[]
  cases : Array ResolvedCase := #[]
  unfoldings : Array Unfolded := #[]
  replays : Array Replayed := #[]
  completed : Array Completed := #[]
  witnessed : Array Witnessed := #[]
  deriving Inhabited

/-- What the text in scope is about: the conditions of a result that "the following are
equivalent", and the implication open among them. -/
structure Scope where
  /-- The list of conditions, and its elements. -/
  conditions? : Option (Expr × Array Goal) := none
  /-- The items of the statement's labelled list, its labels' (`ArtaReader.Labels`). -/
  statementItems? : Option (Array Goal) := none
  implication? : Option OpenImplication := none
  /-- A proposed definition and its captured unique-existence target, inside its block. -/
  propertyDefinition? : Option (Name × Expr) := none
  /-- Where the theorem's remarks are, whose facts need not be used. -/
  remarks : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  /-- The unfolding an `Unfolding … , we consider the cases of …` leaves to each case of the
  analysis it begins, which the analysis's walk reads once. -/
  caseUnfolding? : Option CaseUnfolding := none
  /-- The blocks the walk has completed, which a replay may name (`ArtaReader.Blocks`). -/
  blocks : IO.Ref (Array WalkedBlock)
  /-- The blocks open where the walk is, innermost last. -/
  opened : Array Blocks.Site := #[]
  /-- The strong induction whose step the walk is in: the expression it is on, as the proof
  records it, and its hypothesis `ih`, which a supposition's `inductionClause` speaks of. -/
  strongInduction? : Option (Expr × FVarId) := none
  /-- How many goals are open outside the blocks the walk is in, a case's, `In … , S`'s, or a
  claim's, whose walk counts only its own: a sentence saying the proof is complete speaks of
  the whole proof. -/
  goalsOutside : Nat := 0
  /-- The tag of the goal the walk is at, which only the first sentence of its text reads: every
  sentence that sentence walks is at a goal of its own (`GoalTag`). -/
  headingParts? : Option (Array ProofParts.Part) := none
  goalTag? : Option GoalTag := none
  /-- Where the walk records what the certificate needs, if asked (`WalkRecord`). -/
  record? : Option (IO.Ref WalkRecord) := none
  /-- Replayed text is checked again but has no new source location. -/
  replayed : Bool := false
  /-- The numbered prefix before a context-clearing operation, including locals now gone. -/
  numberedPrefix : Array FVarId := #[]
  /-- Whether the walk reads the text's words for what the text says of each variable, `said`, as the proof needs it
  (`needsText`). -/
  readsText : Bool := false
  /-- What the text says of each variable that it introduces, also of those that the proof has replaced. One that only
  the proof introduces is not there. -/
  said : FVarIdMap Said := {}
  /-- The variable that each name means by which a sentence introduces one: the statement, a `Let`, a `Choose`, a
  `Define` and their like. A name that a case gives, or that the proof binds again, is not here, and no goal's letter
  speaks of it (`isIntroduced`). -/
  introduced : NameMap FVarId := {}
  /-- The names that the text has here and the context lacks, as the proof has not bound again what has them: no case
  gives them to anything. -/
  missing : Array Name := #[]

/-- Validation, collecting mismatches. -/
abbrev ValidateM := ReaderT Scope (StateRefT (Array Mismatch) TermElabM)

/-- The context's certificate variables, retaining the pre-clearing prefix. This is only
emission data; validation's comparisons do not read it. -/
def numberedVariables : ValidateM (Array FVarId) := do
  let scope ← read
  let outside : Std.HashSet FVarId ← match scope.record? with
    | some record => do pure (← record.get).outside
    | none => pure {}
  let mut variables := scope.numberedPrefix
  for d in (← getLCtx) do
    if outside.contains d.fvarId || variables.contains d.fvarId then continue
    -- A definition equation is hidden from automation, but is a numbered fact of the text.
    unless ← isKnownDecl d do continue
    variables := variables.push d.fvarId
  return variables

/-- Preserve the existing numbers while the walk removes locals that the model keeps as
`gone`; sibling branches each extend the same prefix independently. -/
def withRetainedNumbering {α : Type} (k : ValidateM α) : ValidateM α := do
  if (← read).record?.isNone then return ← k
  let retained ← numberedVariables
  withReader ({ · with numberedPrefix := retained }) k

/-- Record the actual numbering for each local in this path. -/
def recordNumbering : ValidateM Unit := do
  let some record := (← read).record? | return
  let variables ← numberedVariables
  record.modify fun r =>
    let numbers := variables.zipIdx.foldl (fun numbers (x, i) => numbers.insert x i) r.numbers
    { r with numbers }

/-- Record each named hypothesis's actual unfolding, including an equation proved by `simp`.
Only definitional changes replace its local type here; proof-based restatements are entered
from the kernel proof by `underReduction`, as `unfoldInCase` recorded them. -/
def withUnfolded? {α : Type} (unfolding? : Option CaseUnfolding) (k : ValidateM α)
    (beforeCases := false) :
    ValidateM α := do
  let some unfolding := unfolding? | k
  let before ← getLCtx
  let mut lctx := before
  for name in unfolding.hypotheses do
    let some d := lctx.findFromUserName? name | continue
    let type ← instantiateMVars d.type
    let some (unfolded, proof?) ← unfolding.unfold type | continue
    if proof?.isNone then
      lctx := lctx.modifyLocalDecl d.fvarId (·.setType unfolded)
    if let some record := (← read).record? then
      record.modify fun r =>
        { r with unfoldings := r.unfoldings.push {
          lctx := before, before := type, after := unfolded,
          replacesLocalType := proof?.isNone, beforeCases := beforeCases && proof?.isNone } }
  withLCtx lctx (← getLocalInstances) k

/-- A proposed goal unfolding for one real branch. Its original goal and numbered scope
come from the kernel case, and the certifier independently reruns the named unfolding. -/
def recordCaseGoalUnfolding (unfolding : CaseUnfolding) (goal : Expr) : ValidateM Unit := do
  let some record := (← read).record? | return
  unless unfolding.inGoal do return
  let goal ← instantiateMVars goal
  let proposed : TermElabM (Option (Expr × Option Expr)) :=
    withoutModifyingState (unfolding.unfold goal)
  let some (unfolded, _) ← proposed | return
  recordNumbering
  let lctx ← getLCtx
  record.modify fun r => { r with unfoldings := r.unfoldings.push {
    lctx, before := goal, after := unfolded } }

/-- An omitted case has no sentence snapshot. Keep its actual unfolding witnesses and
branch-local numbering nevertheless, so independent checking can reconstruct its view. -/
def recordOmittedUnfolding (unfolding? : Option CaseUnfolding) : ValidateM Unit := do
  if (← read).record?.isNone || unfolding?.isNone then return
  recordNumbering
  withUnfolded? unfolding? (pure ())

/-- The case `g` as the elaborator leaves it to the text: the unfolding left to it made, and its matches
reduced, also those on the value that the case is of, which an inversion has not. -/
def reduceCase (unfolding? : Option CaseUnfolding) (g : MVarId) (inversion := false) : MetaM MVarId := do
  let g ← match unfolding? with
    | some unfolding => pure (← unfoldInCase unfolding g).1
    | none => pure g
  if inversion then reduceMatches g else reduceMatches (← reduceMatchesByCase (← reduceMatches g)).1

/-- Walk `k`, a block's text, with `beside` more goals open outside it. -/
def besideBlock {α : Type} (beside : Nat) (k : ValidateM α) : ValidateM α :=
  withReader (fun scope => { scope with goalsOutside := scope.goalsOutside + beside }) k

/-- The goals the whole proof has open, where the walk has `pending` after its own. -/
def openGoals (pending : Nat) : ValidateM Nat :=
  return pending + (← read).goalsOutside

/-- How many of a case analysis's `items`, in the text's order, come after `item`: each gives a
case still open while `item`'s block is elaborated. -/
def laterItems (items : List Syntax) (item : Syntax) : Nat :=
  match items.findIdx? (· == item) with
  | some i => items.length - 1 - i
  | none => 0

/-- Record a mismatch, and go on. The message keeps the local context it mentions. One that says why there is no
answer is none, and ends the check. -/
def report (ref : Syntax) (message : MessageData) : ValidateM Unit := do
  Unanswered.rethrow (.error ref message)
  let message ← addMessageContext message
  modify (·.push { ref, message })

/-- Report at `ref` that the text wants a `Take`. -/
def reportWantedTake (ref : Syntax) (message : MessageData) : ValidateM Unit := do
  report ref message
  modify fun found => found.modify (found.size - 1) ({ · with wantsTake := true })

/-- Keep all failures, marking those whose goal is an admission for the CLI's diagnostics.
An admission below a genuine rule does not mark that rule's independent checks. -/
def withAdmissionDiagnostics {α : Type} (term : Expr) (action : ValidateM α) : ValidateM α := do
  let first := (← get).size
  try action
  finally
    if term.consumeMData.isSorry then
      modify fun found => found.mapIdx fun i mismatch =>
        if i ≥ first && !mismatch.policy then { mismatch with admissionDerived := true }
        else mismatch

/-- The statements an unfolding before the cases (`unfolding`) makes of the hypotheses it names
that change, by name, as `simp only [names]` restates them (`unfoldBeforeCases`). -/
def restatementsOf (unfolding : CaseUnfolding) : MetaM (Array (Name × Expr)) := do
  let mut restated := #[]
  for d in ← getLCtx do
    let name := d.userName
    unless unfolding.hypotheses.contains name do continue
    let type ← instantiateMVars d.type
    let (unfolded, _) ← simp type unfolding.simpCtx
    if unfolded.expr != type then restated := restated.push (name, unfolded.expr)
  return restated

/-- That each binder the current context has beyond `outer`, on the way from an unfolding
before the cases to its `Rule.unfolded`, restates a hypothesis the unfolding names, under its
name, as `expected` says the unfolding makes it (`restatementsOf`, `bindRestatements`). Where a
later hypothesis has the name too, as when the text names neither, the binder has none
(`Cases.Way.again`), and restates any that the unfolding names. -/
def checkRestatements (s : Syntax) (outer : LocalContext) (expected : Array (Name × Expr)) :
    ValidateM Unit := do
  for d in ← getLCtx do
    if outer.contains d.fvarId then continue
    let unnamed := Cases.isUnnamed d.userName
    unless unnamed || (outer.findFromUserName? d.userName).isSome do
      report s m!"the proof binds {d.userName} before the cases, which restates no hypothesis \
        of that name"
      continue
    unless ← expected.anyM fun (name, type) => pure (unnamed || name == d.userName) <&&> isDefEq type d.type do
      let what := if unnamed then m!"a hypothesis" else m!"{d.userName}"
      report s m!"the proof restates {what} as{indentExpr d.type}\nwhich is not what the \
        unfolding makes of it"

/-- Preserve the existing source checks separately from mathematical correspondence. -/
def reportPolicy (ref : Syntax) (message : MessageData) : ValidateM Unit := do
  Unanswered.rethrow (.error ref message)
  let message ← addMessageContext message
  modify (·.push { ref, message, policy := true })

/-- The error with which validation of a proof stops, once the text and the term have
parted ways and nothing after can be matched. -/
def abortTag : String := "arta: correspondence validation stops here"

/-- Record a mismatch after which the rest of the proof cannot be matched, and stop. -/
def abort {α : Type} (ref : Syntax) (message : MessageData) : ValidateM α := do
  report ref message
  throwError abortTag

/-- `e` of the text's variables, where each that is not in the context `here`, since the proof has replaced it, is what
the text says it is. -/
def withoutReplaced (said : FVarIdMap Said) (here : LocalContext) (e : Expr) : CoreM Expr := do
  let value? (x : FVarId) : Option Expr := if here.contains x then none else (said.get? x).bind (·.value?)
  unless e.hasAnyFVar (value? · |>.isSome) do return e
  Core.transform e (pre := fun e => return ((e.fvarId?.bind value?).map (.visit ·)).getD .continue)

/-- Record the block at `site`, which begins here, as completed. -/
def recordBlock (site : Blocks.Site) (sentences : List Syntax) (goal : Goal) : ValidateM Unit := do
  let { blocks, said, introduced, .. } ← read
  let lctx ← getLCtx
  let written? ← goal.written?.mapM fun written => withoutReplaced said lctx written
  blocks.modify (·.push { site, sentences, goal := .of goal.recorded written?, lctx, said, introduced })

/-- Walk `k`, the text of the block at `site?`, which proves `goal`, with the block open, then record it
completed: its sentences, its goal, and the context they begin in, here. Text without positions is not
recorded. -/
def withWalkedBlock {α : Type} (site? : Option Blocks.Site) (sentences : List Syntax) (goal : Goal)
    (k : ValidateM α) : ValidateM α := do
  let some site := site? | k
  let result ← withReader (fun scope => { scope with opened := scope.opened.push site }) k
  recordBlock site sentences goal
  return result

/-- Label the walked block that `sentence` opens, as `(A) We claim that p` labels its block. -/
def labelWalked (sentence : Syntax) (label : Name) : ValidateM Unit := do
  let some start := sentence.getPos? | return
  let blocks ← (← read).blocks.get
  if let some i := (blocks.zipIdx.filter (·.1.site.sentence == start)).back?.map (·.2) then
    (← read).blocks.set (blocks.modify i fun b => { b with site.label? := some label })

/-- The arguments of `e` if it applies `rule` to exactly `arity` arguments. -/
def ruleArgs? (e : Expr) (rule : Name) (arity : Nat) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity rule arity then some e.getAppArgs else none

/-- Report a part of the proof `term`, which the sentence `s` opens, that the text leaves out (`Accounted.unaccounted?`). If
the sentence substitutes, it states `substitutions` equations from here on. Where the proof has a step that is not known,
there is no answer, and the check ends. -/
def checkAccounted (s : Syntax) (term : Expr) (substitutions : Nat := 1) : ValidateM Unit := do
  if let some what ← Accounted.unaccounted? term (some substitutions) then report s what

/-- `ruleArgs?` of the proof `term` that the sentence `s` opens with `rule`: every part of it is one that the text accounts
for, or is reported. -/
def openingArgs? (s : Syntax) (term : Expr) (rule : Name) (arity : Nat) (substitutions : Nat := 1) :
    ValidateM (Option (Array Expr)) := do
  let some args := ruleArgs? term rule arity | return none
  checkAccounted s term substitutions
  return some args

/-- Elaborate the text `stx` here, against `type?`. An error throws, rather than becoming a
`sorry` that would compare as some other text. -/
def elabHere (stx : Syntax) (type? : Option Expr) (ensureType := false) : TermElabM Expr := do
  -- A proposition as the elaborator reads one (`elabProposition`): a `Bool` is that it is
  -- `true`.
  let elaborate := if ensureType then elabTermEnsuringType stx type? else elabTerm stx type?
  let e ← instantiateMVars (← classically (withSynthesize (withoutErrToSorry elaborate)))
  if type?.any (·.isProp) then asProposition e else pure e

/-- What `read` makes of the text here, of which nothing is kept. Without this, Lean would keep what it records of
each term that it elaborates, but not the term's metavariables, and the check of a chapter reads those records
after the walk (`Setup.Known.after`). -/
def leavingNoTrace {α : Type} (read : TermElabM α) : TermElabM α :=
  withEnableInfoTree false <| withoutModifyingState read

/-- Record that the walk elaborated `stx` here to `e`, if a record is kept. -/
def recordElaboration (stx : Syntax) (expected? : Option Expr) (e : Expr)
    (choice? : Option Expr := none) (ensureType := false) : ValidateM Unit := do
  let some record := (← read).record? | return
  recordNumbering
  let elaboration := {
    stx, lctx := ← getLCtx, localInstances := ← getLocalInstances, expected?, ensureType, expr := e, choice?
    sectionFVars := (← readThe Term.Context).sectionFVars }
  record.modify fun r => { r with elaborations := r.elaborations.push elaboration }

/-- Retain the independently elaborated property of an untyped choice under its inferred
witness types, with `existential`, the proof's existential its whole `claim` was read against.
Its source formula is still re-read in the certificate's checked context. -/
def recordChoiceProperty (witnesses body : Syntax) (claim existential : Expr) :
    ValidateM Unit := do
  unless (← read).record?.isSome do return
  let groups := witnessGroups witnesses
  unless groups.all (·.domain matches .none) do return
  let names := Binders.namesOf groups
  let rec enterNames (i : Nat) (claim : Expr) : ValidateM Unit := do
    if h : i < names.size then
      let some (type, property) := (← whnfR claim).app2? ``Exists | return
      withLocalDeclD names[i].getId type fun x =>
        enterNames (i + 1) (property.beta #[x])
    else recordElaboration body (some (mkSort .zero)) claim (choice? := some existential)
  enterNames 0 claim

/-- Record that the walk reads the sentence `s` here, against `goal`, if a record is kept. -/
def recordSnapshot (s : Syntax) (goal : Expr) (proof? : Option Expr := none) : ValidateM Unit := do
  let some record := (← read).record? | return
  recordNumbering
  let scope ← read
  let snapshot := {
    sentence := s, lctx := ← getLCtx, localInstances := ← getLocalInstances, goal, proof?
    sectionFVars := (← readThe Term.Context).sectionFVars
    conditions? := scope.conditions?.map (·.2.map (·.recorded))
    statement? := scope.statementItems?.map (·.map (·.recorded))
    headingParts? := scope.headingParts?, defining? := scope.propertyDefinition?, replayed := scope.replayed }
  record.modify fun r => { r with snapshots := r.snapshots.push snapshot }

/-- Record that the walk replays `block` here, under the `let`s that `outside` does not have, if a record is
kept. -/
def recordReplay (block : WalkedBlock) (outside : LocalContext) : ValidateM Unit := do
  let some record := (← read).record? | return
  recordNumbering
  let lctx ← getLCtx
  let replay := {
    sentences := block.sentences, first := block.lctx, lctx, localInstances := ← getLocalInstances
    lets := lctx.foldl (init := #[]) fun xs d => if outside.contains d.fvarId then xs else xs.push d.fvarId
    sectionFVars := (← readThe Term.Context).sectionFVars }
  record.modify fun r => { r with replays := r.replays.push replay }

/-- The text `stx`, elaborated here, or `none` with a mismatch if it does not elaborate. A
proposition the text states, a formula, refers to no hypothesis or proof
(`ArtaReader.ProofArguments`); `formula := false` where the text names a fact instead, as the `h` of
"We consider the cases of h". -/
def stated (ref stx : Syntax) (type? : Option Expr := some (mkSort .zero)) (formula := true)
    (ensureType := false) :
    ValidateM (Option Expr) := do
  try
    let formula := formula && type?.any (·.isProp) && (← ProofArguments.enabled)
    let (e, refused?) ← if formula then
        (ProofArguments.withRefusal stx (elabHere stx type? ensureType) : TermElabM _)
      else pure ((← (elabHere stx type? ensureType : TermElabM Expr)), none)
    if let some (at_, why) := refused? then report at_ m!"{why}\n\n{ProofArguments.advice}"
    recordElaboration stx type? e (ensureType := ensureType)
    return some e
  catch e =>
    report ref m!"the text does not elaborate in the proof's context: {e.toMessageData}"
    pure none

/-- Whether `e` and `e'` are one thing: one variable, if either is a variable, and else equal by definition. A
definition is not the variable that is its value, nor is one proof of a proposition another: what is taken apart is gone
in the cases, and the other is not. -/
def isOneThing (e e' : Expr) : MetaM Bool :=
  let (e, e') := (e.consumeMData, e'.consumeMData)
  if e.isFVar || e'.isFVar then return e == e' else isDefEq e e'

/-- Compare what the text states with what the proof records: up to reducible unfolding, or
else up to definitional equality, as the elaborator accepts a stated type or supposition that
unfolds to the goal's, `Fin 0` for `Fin [].length`, so that the two checks agree. What an analysis or a substitution is
of, `ofVariable`, has to be the text's variable, if it is one (`isOneThing`). -/
def compare (ref : Syntax) (what : String) (text recorded : Expr) (ofVariable := false) : ValidateM Unit := do
  let same : MetaM Bool := if ofVariable then isOneThing text recorded else
    withReducible (isDefEq text recorded) <||> isDefEq text recorded
  unless ← same do
    report ref m!"the {what} the text states,{indentExpr text}\nis not the one the proof \
      records,{indentExpr recorded}"

/-- Compare the text `stx`, elaborated here, with what the proof records. -/
def compareText (ref stx : Syntax) (what : String) (recorded : Expr)
    (type? : Option Expr := some (mkSort .zero)) (formula := true) (ensureType := false) (ofVariable := false) :
    ValidateM Unit := do
  if let some text ← stated ref stx type? formula ensureType then compare ref what text recorded ofVariable

/-- What `read` reads of the text's syntax (`Arta.bindingOf`), or the mismatch where the text is
misread. -/
def readOrAbort {α : Type} (read : Except Misread α) : ValidateM α :=
  match read with
  | .ok a => pure a
  | .error (ref, words) => abort ref words

/-! ## The letters of a goal

The letter of the goal's ∃ says which object a claim is about, so it must be the text's (`Goal`). It comes
from the words that state the goal (`Goal.stated`). They are read where each variable is what the text says of
it, and only that (`inText`), so that nothing which the proof alone says brings a letter.
A proof that does not need them (`needsText`) is walked without. -/

/-- `e` of the text's variables, as it is here (`withoutReplaced`). -/
def replacedIn (e : Expr) : ValidateM Expr := do withoutReplaced (← read).said (← getLCtx) e

/-- Run `k` where each variable has the type and the value that the text gives it, and one that has none in the text
is of a type of which nothing is known (`Unsaid`). A variable that the proof has replaced, and of which the
text does not say what it is, is there too, under a name that no text can write. What Lean remembers of terms
outside is forgotten there, and the other way round: it looks a term's type up by the term alone. -/
def inText {α : Type} (k : TermElabM α) : ValidateM α := do
  let said := (← read).said
  let here ← getLCtx
  let unnamed ← Cases.unnamed
  let mut lctx := here
  for d in here do
    let said := (said.get? d.fvarId).getD {}
    let (type, value?) := (← replacedIn said.type, ← said.value?.mapM replacedIn)
    lctx := lctx.modifyLocalDecl d.fvarId fun _ => match value? with
      | some value => .ldecl d.index d.fvarId d.userName type value false d.kind
      | none => .cdecl d.index d.fvarId d.userName type d.binderInfo d.kind
  let declared := here.foldl (init := []) fun decls d => (lctx.find? d.fvarId).toList ++ decls
  for (x, said) in said.toList do
    unless here.contains x || said.value?.isSome do
      lctx := lctx.addDecl (.cdecl 0 x unnamed (← replacedIn said.type) .default .implDetail)
  savingCache do
    resetCache
    withLCtx lctx #[] <| withLocalInstances declared.reverse k

/-- Run `k` where the text introduces the variable `x`, and says `said?` of it, as far as that can be read. -/
def saying {α : Type} (x : Expr) (said? : Option Said) (k : ValidateM α) : ValidateM α :=
  withReader (fun scope => { scope with said := scope.said.insert x.fvarId! (said?.getD {}) }) k

/-- Run `k` where a sentence introduces the variable `x` by the name `name`. -/
def introducedAs {α : Type} (name : Name) (x : Expr) (k : ValidateM α) : ValidateM α :=
  withReader (fun scope => { scope with introduced := scope.introduced.insert name x.fvarId! }) k

/-- Run `k` on a variable of the type `type`, the text's, for which the proof has `recorded`: the text does not say
what it is. -/
def withRecorded {α : Type} (type recorded : Expr) (k : Expr → ValidateM α) : ValidateM α := do
  let x := mkFVar (← mkFreshFVarId)
  saying x (some { type? := type, recorded? := some recorded }) (k x)

/-- Whether `e` is made of the variable `x`, by what the text says that its variables are. -/
partial def madeOf (said : FVarIdMap Said) (x : FVarId) (e : Expr) : Bool :=
  e.hasAnyFVar fun y => y == x || ((said.get? y).bind (·.value?)).any (madeOf said x ·)

/-- What the text says of its variables where `x` is `value`. A variable that has a value keeps it, and none is made
of itself, so that following the values comes to an end. -/
def valued (said : FVarIdMap Said) (x value : Expr) : FVarIdMap Said :=
  match x.fvarId?.bind fun x => (said.get? x).map (x, ·) with
  | some (x, s) =>
    if s.value?.isSome || madeOf said x value then said else said.insert x { s with value? := some value }
  | none => said

/-- Run `k` past the binders on the `way`, in a case, say. Each variable of the text that the proof replaced on the
way is what the text says that it is there, `known`; or else the variable that is there for it; or else what the
proof has for it, which brings no letter. -/
def alongWay {α : Type} (way : Cases.Way) (k : ValidateM α) (known : Array (Expr × Expr) := #[]) :
    ValidateM α := do
  unless (← read).readsText do return ← k
  withReader (fun scope => { scope with said := along scope.said }) k
where
  along (said : FVarIdMap Said) : FVarIdMap Said := Id.run do
    let mut said := said.map fun _ s => { s with recorded? := s.recorded?.map way.here }
    for (x, value) in known do said := valued said x value
    for (x, now) in way.now do
      let some s := said.get? x.fvarId! | continue
      if now.isFVar then
        -- What the text says of `x` it says of the variable that is `x` here. One that is defined stays so.
        unless said.contains now.fvarId! do
          said := said.insert now.fvarId! { type? := s.type? }
          if s.value?.isSome then said := valued said now x
        said := valued said x now
      else if s.value?.isNone then said := said.insert x.fvarId! { s with recorded? := some now }
    return said

/-- Run `k` in a case on the `way`, of which the text says `here`: the types of the variables `binders` that the case
introduces, and the value of each of `targets`, what the analysis takes apart. -/
def inCase {α : Type} (way : Cases.Way) (binders targets : Array Expr) (here : Cases.SaidCase) (k : ValidateM α) :
    ValidateM α := do
  let typed (said : FVarIdMap Said) := binders.zipIdx.foldl (init := said) fun said (x, i) =>
    said.insert x.fvarId! { type? := here.types[i]?.join }
  withReader (fun scope => { scope with said := typed scope.said }) <|
    alongWay way k (known := (targets.zip here.values).filterMap fun (x, value?) => value?.map (x, ·))

/-- What `e`, of the text's variables, is of the variables here. Each that the text gives a value has that, and
each that only the proof gives one has the proof's, which brings no letter (`notWritten`). None if it has a variable
that is nothing here. -/
partial def settled? (e : Expr) : ValidateM (Option Expr) := do
  let said := (← read).said
  let here ← getLCtx
  let rec settle (e : Expr) : MetaM Expr :=
    Core.transform e (pre := fun e => do
      let some x := e.fvarId? | return .continue
      let (said?, here?) := (said.get? x, here.find? x)
      if let some value := said?.bind (·.value?) then return .visit value
      let recorded? := (said?.bind (·.recorded?)).orElse fun _ => here?.bind fun d => d.value?.map fun _ => e
      match recorded?, said?.bind (·.type?) with
      | some recorded, some type => return .done (← mkNotWritten (← settle type) recorded)
      | none, _ => if here?.isSome then return .done e else throwError "{e} is nothing here"
      | some _, none => throwError "the text does not say of which type {e} is")
  Unanswered.trial? (settle e)

/-- The goal as the text writes it, where each variable that the proof has replaced here is what the text says it
is. -/
def _root_.Arta.Goal.writtenHere? (goal : Goal) : ValidateM (Option Expr) := goal.written?.mapM replacedIn

/-- The goal that the proof records next, as `recorded`, and that `part` finds in what the text writes of
`goal`. One that is not found has no letters. -/
def _root_.Arta.Goal.next (goal : Goal) (recorded : Expr) (part : Expr → MetaM (Option Expr)) :
    ValidateM Goal := do
  let some written ← goal.writtenHere? | return .of recorded none
  return .of recorded (← inText (part written))

/-- The goals that the parts `recorded` of `goal` are, each with the letters of the same one of the parts
that `parts` finds in what the text writes. -/
def _root_.Arta.Goal.parts (goal : Goal) (recorded : Array Expr) (parts : Expr → MetaM (Option (Array Expr))) :
    ValidateM (Array Goal) := do
  let written? : Option (Array Expr) ← match ← goal.writtenHere? with
    | some written => inText (parts written)
    | none => pure none
  return recorded.mapIdx fun i part => .of part (written?.bind (·[i]?))

/-- The variable's letter, its type, and what is said of it, where the text writes the goal as `∀ x, p x` or
`p → q`. -/
def _root_.Arta.Goal.forall? (goal : Goal) : ValidateM (Option (Name × Expr × Expr)) := do
  let some written ← goal.writtenHere? | return none
  let written ← if written.consumeMData.isForall then pure written else inText (whnf written)
  let .forallE letter type body _ := written.consumeMData | return none
  return some (letter, type, body)

/-- Run `k` at what the goal, `∀ x, p x` or `p → q`, says of the variable `x`, which the proof records as
`recorded`. The text says there which type `x` has. -/
def _root_.Arta.Goal.introducing {α : Type} (goal : Goal) (x recorded : Expr) (k : Goal → ValidateM α) :
    ValidateM α := do
  match ← goal.forall? with
  | some (_, type, body) => saying x (some { type? := type }) <| k (.of recorded (some (body.instantiate1 x)))
  | none => saying x none <| k (.of recorded none)

/-- The goal where a case's text begins, as the proof records it, `recorded`, once `reduce` has reduced the
case's goal: `reduce` makes the same of the goal as the text writes it. -/
def _root_.Arta.Goal.reducedBy (goal : Goal) (recorded : Expr) (reduce : MVarId → MetaM (Option MVarId)) :
    ValidateM Goal := do
  let some written ← goal.writtenHere? | return .of recorded none
  let reduced? ← inText <| leavingNoTrace <| Unanswered.trial? do
    let some reduced ← reduce (← mkFreshExprMVar written).mvarId! | return none
    let reduced ← instantiateMVars (← reduced.getType)
    -- A variable that `reduce` binds is none of the text's.
    let here ← getLCtx
    return if reduced.hasMVar || reduced.hasAnyFVar (!here.contains ·) then none else some reduced
  return .of recorded reduced?.join

/-- The goal of the variables here, for what reads its letters where the proof is (`settled?`). It has none unless
what the text writes is the goal that the proof records. -/
def _root_.Arta.Goal.settled (goal : Goal) : ValidateM Goal := do
  let some written ← goal.written?.bindM settled? | return .of goal.recorded none
  let same? ← Unanswered.trial? (withTransparency .all (isDefEq written goal.recorded) : MetaM Bool)
  return .of goal.recorded (if same? == some true then some written else none)

/-- The goal, a proposition, for what reads its letters where the proof is, and needs one that it can read: with no
letter where what the text writes is not known to be the goal (`settled`). -/
def _root_.Arta.Goal.letters (goal : Goal) : ValidateM Expr := do
  (← goal.settled).written?.getDM (mkNotWritten (mkSort .zero) goal.recorded)

/-- One of the two sides of `a ∧ b` or `a ↔ b`. -/
def sideOf (connective : Name) (first : Bool) (e : Expr) : MetaM (Option Expr) := do
  let some (a, b) := (← whnf e).consumeMData.app2? connective | return none
  return some (if first then a else b)

/-- The property of which `e` says, as definitions unfold, that a unique value has it (`uniqueProperty?`). -/
def uniqueWritten? (e : Expr) : MetaM (Option Expr) := do
  uniqueProperty? ((← whnfUntil e `ExistsUnique).getD (← whnf e))

/-- What `elaborate` makes of the text's words at the goal `here`, where letters are read (`inText`). The desired
result, and the conditions and items by their labels, are there as the text writes them, with their letters where the
words are a claim (`ofClaim`). None where the words cannot be read so. -/
def readAgain (here : Goal) (elaborate : TermElabM Expr) (ofClaim := false) : ValidateM (Option Expr) := do
  let scope ← read
  unless scope.readsText do return none
  let here? (goal : Goal) : ValidateM (Option Expr) :=
    return (← goal.writtenHere?).map (if ofClaim then otherWords else noLetters)
  let written (goals : Array Goal) : ValidateM (Option (Array Expr)) := return (← goals.mapM here?).mapM id
  let labels : Labels.Scope := {
    conditions? := ← scope.conditions?.bindM fun (_, conditions) => written conditions
    statement? := ← scope.statementItems?.bindM written }
  let result := (← here? here).getD (mkConst ``Unsaid [.zero])
  inText <| Labels.withScope labels <| WordFormulas.withDesiredResult result do
    let some read ← leavingNoTrace (Unanswered.trial? elaborate) | return none
    -- An instance that is not found can leave a hole, and no error.
    return if read.hasMVar || read.hasSorry then none else some read

/-- What the words `stx` say at the goal `here`, as the text writes it, where letters are read (`readAgain`).
`type?`, the type that they are read against, is the text's. -/
def asWritten (stx : Syntax) (here : Goal) (type? : Option Expr) (ensureType := false) (ofClaim := false) :
    ValidateM (Option Expr) :=
  readAgain here (elabHere stx type? ensureType) ofClaim

/-- What the text says of a variable that it defines by the words `value` at the goal `here`, of the type that the
words `type?` state, if there are any. -/
def definitionSaid (type? : Option Syntax) (value : Syntax) (here : Goal) : ValidateM Said := do
  let stated? ← type?.bindM (asWritten · here none)
  if type?.isSome && stated?.isNone then return {}
  let some value ← asWritten value here stated? | return { type? := stated? }
  return { type? := some (← stated?.getDM (inText (inferType value))), value? := value }

/-- The words `stx`, elaborated here as a type, a set read as its subtype `↥S`. -/
def elabTypeHere (stx : Syntax) : TermElabM Expr := do
  instantiateMVars (← classically (withSynthesize (withoutErrToSorry (elabType stx))))

/-- What the text says of a variable whose type, or the proposition that it proves, the words `type` state at the
goal `here`. -/
def typeSaid (type : Syntax) (here : Goal) : ValidateM (Option Said) :=
  return (← readAgain here (elabTypeHere type)).map ({ type? := some · })

/-- Run `k` on the value that the words `stx` give at the goal `here`, of the type `type`, the text's, and that the
proof records as `recorded`. Where the words cannot be read, the value is the proof's, and brings no letter. -/
def withValue {α : Type} (stx : Syntax) (here : Goal) (type recorded : Expr) (k : Expr → ValidateM α) :
    ValidateM α := do
  if let some value ← asWritten stx here (some type) (ensureType := true) then return ← k value
  withRecorded type recorded k

/-- What rule `k` of the eliminator applied in `elimApp` says of its case, with its `binders`, where the analysis is of
the values `of` with their types, the text's. -/
def saidByRule (elimApp : Expr) (k : Nat) (binders : Array Expr) (of : Array (Option (Expr × Expr))) :
    ValidateM Cases.SaidCase := do
  unless (← read).readsText do return {}
  return (← inText <| leavingNoTrace <| Unanswered.trial? <| Cases.saidByRule elimApp k binders of).getD {}

/-- The value that the words `stx` give at the goal `here`, `value` in the proof, and its type, as the text has them. -/
def valueSaid? (stx : Syntax) (here : Goal) (value : Expr) : ValidateM (Option (Expr × Expr)) := do
  unless (← read).readsText do return none
  if let some x := value.consumeMData.fvarId? then
    let type? := ((← read).said.get? x).bind (·.type?)
    return ← type?.mapM fun type => return (.fvar x, ← replacedIn type)
  (← asWritten stx here none).mapM fun written => return (written, ← inText (inferType written))

/-- Run `k` at the end of the `way` to the analysis of `value`, which the words `stx` give at the goal `here`, on what
the text says that the analysis is of, a value and its type. The analysis of an expression is of a variable, `major`,
with the equation `equation?` between the two (`Cases.analyzes`). -/
def analyzing {α : Type} (way : Cases.Way) (stx : Syntax) (here : Goal) (value major : Expr)
    (equation? : Option Expr) (k : Option (Expr × Expr) → ValidateM α) : ValidateM α := alongWay way do
  let said? ← valueSaid? stx here value
  let (some equation, some (written, type), true) := (equation?, said?, major.isFVar) | k said?
  saying major (some { type? := type }) do
    saying equation (some { type? := ← inText (mkEq written major) }) (k (some (major, type)))

/-- The type of the function that chooses, for each `ys`, a value as `pointwise`, `∀ ys, ∃ x : τ, p ys x`, says that
there is one. -/
def chosenType (pointwise : Expr) : MetaM Expr :=
  forallTelescope pointwise fun ys claim => do
    let some { type, .. } ← existentialOf? claim | throwError "nothing is said to exist:{indentExpr claim}"
    mkForallFVars ys type

/-- Run `k` on what all the `claims?`, statements `∀ ys, p ys`, say of `values`, where they are known. Values that are
not made of the text's words (`ofText`) are the proof's. -/
partial def claimedOf {α : Type} (claims? : Option (List Expr)) (values : List Expr) (ofText : Bool)
    (k : Option Expr → ValidateM α) : ValidateM α := do
  let some claims := claims? | k none
  let value :: values := values | k (if claims.isEmpty then none else some (Cases.conjunctionOf claims))
  let claims ← claims.mapM fun claim => do return (← inText (whnf (← replacedIn claim))).consumeMData
  let some (.forallE _ type _ _) := claims.head? | k none
  let next (x : Expr) := claimedOf (claims.mapM fun
    | .forallE _ _ body _ => some (body.instantiate1 x)
    | _ => none) values ofText k
  if ofText then next value else withRecorded type value next

/-- The goal that the text states as `stx` at the goal `here`, and that the proof records as `recorded`,
compared as `compareText` compares them. -/
def statedGoal (ref stx : Syntax) (what : String) (recorded : Expr) (here : Goal)
    (type? : Option Expr := some (mkSort .zero)) : ValidateM Goal := do
  compareText ref stx what recorded type?
  return .stated recorded (← asWritten stx here type? (ofClaim := true))

/-- What the text takes for the variable of an ∃ or of a unique existence, and what the goal says of it, each
as the text writes it. -/
structure Taken where
  type : Expr
  property : Expr
  value : Expr

/-- Run `k` on the value that the words `stx` take at `goal`, and that the proof records as `recorded`, for the
variable of the property that `property?` finds in the goal. None where the letters of the goal are not known. -/
def _root_.Arta.Goal.taking {α : Type} (goal : Goal) (stx : Syntax) (recorded : Expr)
    (property? : Expr → MetaM (Option Expr)) (k : Option Taken → ValidateM α) : ValidateM α := do
  let some written ← goal.writtenHere? | k none
  let found? : Option (Expr × Expr) ← inText do
    let some property ← property? written | return none
    let .forallE _ type _ _ ← whnf (← inferType property) | return none
    return some (type, property)
  let some (type, property) := found? | k none
  withValue stx goal type recorded fun value => k (some { type, property, value })

/-- What is left of the goal at the value taken. -/
def Taken.rest (taken : Taken) : Expr := taken.property.beta #[taken.value]

/-- What is left of it where the property bounds its variable, and the bound is proved. -/
def Taken.restBounded? (taken : Taken) : Option Expr :=
  (existentialBound? taken.property).map (·.2.beta #[taken.value])

/-- That the value taken is the only one with the property. -/
def Taken.uniqueness (taken : Taken) : ValidateM Expr :=
  inText (propertyUniqueness taken.type taken.property taken.value)

/-- Compare the text `stx`, elaborated here as a type (`elabTypeHere`), with the type the proof records. -/
def compareTypeText (ref stx : Syntax) (recorded : Expr) : ValidateM Unit := do
  let text? ← try some <$> elabTypeHere stx
    catch e =>
      report ref m!"the text does not elaborate in the proof's context: {e.toMessageData}"
      pure none
  if let some text := text? then compare ref "type" text recorded

/-! ## What the proof uses

A fact the text introduces by its own choice, a claim, a case, a supposition for a
contradiction, the property of a choice, an induction's hypothesis, or a reduction without
loss of generality, must be used by the rest of the proof, itself or a hypothesis stating the
same: otherwise the text
states an argument the checked proof does not go through, as a translation that keeps a proof's
claims and proves its result another way does. What a
statement's own shape introduces, the variables and hypotheses of "for every x, if p, then …"
and the directions of an "if and only if", is not checked, since an unused one only shows the
statement assumes more than it needs; nor are definitions, which assert nothing about the
argument's path. -/

/-- `e` without the claims and bindings that nothing uses: a claim (`Rule.note`, `Rule.because`)
whose rest never mentions its fact, and a `have` or `let` whose body never mentions its
variable, innermost first, so that a fact used only by a claim nothing uses is unused too. -/
partial def withoutUnusedClaims (e : Expr) : Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    if let some done := (← get)[e]? then return done
    let result ← match e with
      | .app f a => do
        let e' := mkApp (← go f) (← go a)
        pure ((unusedCutRest? e').getD e')
      | .lam n type body bi => return .lam n type (← go body) bi
      | .letE n type value body nondep => do
        let body' ← go body
        if body'.hasLooseBVar 0 then return .letE n type (← go value) body' nondep
        return body'.lowerLooseBVars 1 1
      | .mdata d inner => return .mdata d (← go inner)
      | .proj s i inner => return .proj s i (← go inner)
      | e => pure e
    modify (·.insert e result)
    return result

/-- Whether the proof `rest` uses none of the variables `xs`, once the claims and bindings
nothing uses are set aside. -/
def unusedIn (rest : Expr) (xs : Array Expr) : MetaM Bool := do
  let pruned ← dependencyView (withoutUnusedClaims rest)
  return xs.all fun x => !pruned.containsFVar x.fvarId!

/-- A conjunction and its parts, retaining each exact projection from the original proof.
A reference to the parent does not establish use of a particular component. -/
partial def conjunctProofs (p proof : Expr) : List (Expr × Expr) :=
  match p.consumeMData.and? with
  | some (a, b) => (p, proof) ::
      (conjunctProofs a (mkApp3 (mkConst ``And.left) a b proof) ++
        conjunctProofs b (mkApp3 (mkConst ``And.right) a b proof))
  | none => [(p, proof)]

/-- Whether `rest` uses a hypothesis of the context stating `type`, or a conjunction with
`type` among its conjuncts: a fact restated, as "note that n = 2" restates `h : n = 2`, or as
"note 0 ∈ U" restates a part of the supposition `0 ∈ U ∧ …`, is used when what it restates
is. -/
def usesCopy (rest type : Expr) : MetaM Answer := do
  let used := (← getLCtx).decls.toArray.filterMap id |>.filter fun decl =>
    !decl.isImplementationDetail && rest.containsFVar decl.fvarId
  anyYes used fun decl => do
    let parts := (conjunctProofs (← instantiateMVars decl.type) decl.toExpr).toArray
    anyYes parts.zipIdx fun ((part, projected), index) => do
      if index != 0 && !(← usesLocalValue rest projected) then return .no
      sameByDefinition part type

/-- Continue into `fun x => body`, whose variable the text calls `name?`; none if it does not name
it. The kernel does not read the proof's name for it, so the walk only compares it with the text's, and
binds the variable under the text's, or else under one that no text can write (`Cases.unnamed`): no name
in the proof term gives a sentence another meaning. With `unused?`, the variable is a fact the text
introduces, and if the rest of the proof uses neither it nor a hypothesis stating the same, `unused?`
is reported. -/
def enter {α : Type} (ref : Syntax) (e : Expr) (name? : Option Name)
    (k : Expr → Expr → ValidateM α) (unused? : Option MessageData := none) : ValidateM α := do
  match e.consumeMData with
  | .lam n type body bi =>
    if let some name := name? then
      unless n.eraseMacroScopes == name.eraseMacroScopes do
        report ref m!"the text introduces `{name}`, but the proof binds `{n.eraseMacroScopes}`"
    if let some unused := unused? then
      let rest ← dependencyView (withoutUnusedClaims body)
      let inRemark := (← read).remarks.any fun (start, stop) =>
        (ref.getPos?.any (start ≤ ·)) && (ref.getTailPos?.any (· ≤ stop))
      unless inRemark || rest.hasLooseBVar 0 do
        unless ← (← usesCopy rest type).at ref m!"whether the rest of the proof uses this fact, or one that \
            states the same" do
          report ref unused
    withLocalDecl (← name?.getDM Cases.unnamed) bi type fun x => do
      let rest := k x (body.instantiate1 x)
      -- The text introduces what it names. A sentence that says more of it says that in `rest`.
      match name? with
      | some name => saying x none (introducedAs name x rest)
      | none => rest
  | e => abort ref m!"the proof binds no variable here:{indentExpr e}"

/-- Continue into `fun hx => body`, whose variable is the hypothesis that the elaborator generates for the
variable `x` (`enter`, `Hygiene.generatedIdent`). -/
def enterGenerated {α : Type} (ref : Syntax) (e : Expr) (x : Ident) (k : Expr → Expr → ValidateM α)
    (unused? : Option MessageData := none) : ValidateM α := do
  enter ref e (some (← Hygiene.generatedIdent x).getId) k unused?

/-- `lctx` where the text calls each of `xs` that is a variable by its name among `names`, one without a
name there keeping what it has (`Cases.naming`). -/
def namedAs (lctx : LocalContext) (xs : Array Expr) (names : Array Name) : LocalContext :=
  (xs.zip names).foldl (init := lctx) fun lctx (x, name) =>
    if x.isFVar && !name.isAnonymous then Cases.naming lctx x.fvarId! name else lctx

/-- Run `k` where the text calls the equation `equation?` of an expression with its value `name`, on the `way` on from
here. An analysis binds again, in each case, what it generalizes, under the name that it has here. -/
def namingEquation {α : Type} (way : Cases.Way) (equation? : Option Expr) (name : Name)
    (k : Cases.Way → ValidateM α) : ValidateM α := do
  let lctx := namedAs (← getLCtx) equation?.toArray #[name]
  withLCtx lctx (← getLocalInstances) (k { way with outer := lctx })

/-- `k` on the variables of the claim `∀ xs, conclusion`, which the text calls `names`, whatever the proof's
claim does, and on the conclusion. There are fewer if the claim has fewer. -/
def underClaim {α : Type} (claim : Expr) (names : Array Name) (k : Array Expr → Expr → ValidateM α) :
    ValidateM α :=
  forallBoundedTelescope claim (some names.size) fun binders conclusion => do
    withLCtx (namedAs (← getLCtx) binders names) (← getLocalInstances) <| k binders conclusion

/-- `k` on what the claim says within its binding `b?` (`Arta.bindingUnder`), and its proof there,
given the names: the proof's claim must bind the names that the text does, each at the type that the
text gives it, and suppose what the text says of them. Without a binding, `k` on the claim itself.
Returns the names that the binding binds. -/
def withinBinding (s : Syntax) (b? : Option Binding) (claim proof : Expr)
    (k : Array Expr → Expr → Expr → ValidateM Unit) : ValidateM (Array Name) := do
  let some b := b? | k #[] claim proof; return #[]
  let reading ← try
      let read : TermElabM BindingReading := Term.withoutErrToSorry b.read
      if ← ProofArguments.enabled then
        let (reading, refused?) ← (ProofArguments.withRefusal b.ref read : TermElabM _)
        if let some (at_, why) := refused? then report at_ m!"{why}\n\n{ProofArguments.advice}"
        pure reading
      else (read : TermElabM _)
    catch e =>
      report s m!"the text does not elaborate in the proof's context: {e.toMessageData}"
      return #[]
  let names := reading.names.map (·.1)
  underClaim claim (if reading.supposes then names.push `this else names) fun binders conclusion => do
    unless binders.size == names.size + if reading.supposes then 1 else 0 do
      report s m!"the text claims a statement for every {", ".intercalate (names.map toString).toList}, \
        but the proof records{indentExpr claim}"
      return
    let xs := binders.extract 0 names.size
    let mut said := reading.statement
    for x in xs do
      let .lam _ type body _ := said | break
      compare s "type of the variable" type (← inferType x)
      said := body.instantiate1 x
    if reading.supposes then
      let supposed ← inferType binders.back!
      match reading.formula? with
      | some formula => compareText s formula "hypothesis" supposed
      | none => compare s "hypothesis" said supposed
    k xs conclusion (mkAppN proof binders).headBeta
  return names

/-- The context after a substitution that eliminates `gone`, a variable and its equation: each
hypothesis that mentions them goes with them, restated by the proof on the way to its
`Rule.substituted`, except one the proof goes on using as it is, which `continuation`, the proof
from the marker on, mentions. That is a hypothesis Lean's `subst` kept, because as the elaborator
has it, its statement does not mention the variable: a case analysis reduces `(x', y').2 = y` to
`y' = y` definitionally, so the proof term still states it of the pair. Whatever a kept
hypothesis's statement mentions stays too, under a name no source can write, since for the
elaborator it is gone (`Hygiene.internalName`). -/
def substitutedContext (lctx : LocalContext) (gone : Array FVarId) (continuation : Expr) :
    MetaM LocalContext := do
  -- What goes, as `Certify.Extract.erasedWith` reads it: the variable, its equation, and each
  -- hypothesis that mentions one gone, unless the proof goes on using it as it is.
  let mut erased := gone
  for d in lctx do
    if erased.contains d.fvarId || continuation.containsFVar d.fvarId then continue
    let type ← instantiateMVars d.type
    if type.hasAnyFVar erased.contains || d.value?.any (·.hasAnyFVar erased.contains) then
      erased := erased.push d.fvarId
  -- What the hypotheses that stay mention among those, latest first, so that a dependency of a
  -- dependency is found.
  let mut needed : Array FVarId := #[]
  for d in lctx.decls.toArray.reverse do
    let some d := d | continue
    if erased.contains d.fvarId && !needed.contains d.fvarId then continue
    let type ← instantiateMVars d.type
    for y in erased do
      if !needed.contains y && (type.containsFVar y || d.value?.any (·.containsFVar y)) then
        needed := needed.push y
  let mut result := lctx
  for x in erased do
    if !needed.contains x then result := result.erase x
    else if let some d := lctx.find? x then
      result := result.setUserName x (← Hygiene.internalName d.userName.eraseMacroScopes)
  return result

/-- The sentences that suppose what the statement's own shape gives, which the rest of the
proof need not use. -/
def statementSuppositions : List Name :=
  [``Arta.supposeSentence, ``Arta.supposeCondition, ``Arta.firstSuppose,
    ``Arta.converselySuppose]

/-- What is reported of a claim the rest of the proof does not use. -/
def unusedClaim : MessageData := m!"this claim is not used by the rest of the proof"

/-! ## Claims -/

/-- One link of a claim as written. -/
structure TextLink where
  ref : Syntax
  relation? : Option String
  term : Syntax
  cited : Array Syntax
  ending : Option (Syntax × Ending)
  /-- The link's justification as written, `:= j`. -/
  justification? : Option Syntax := none
  /-- The witness the link names for its existential, `taking x = t`: the head's only. -/
  witness? : Option (Name × Syntax) := none
  /-- The reason stated after this link, `, since p`. -/
  since? : Option Syntax := none
  deriving Inhabited

/-- A claim's links as written: the head statement, then each step. -/
def textLinks (chain : Syntax) : CoreM (Array TextLink) := do
  let chain ← regroupChain chain
  let head := chain[0]
  let steps := chain[1].getArgs.map fun s =>
    if s.getKind == ``chainStep || s.getKind == ``iffStep then s else s[0]!
  return #[TextLink.mk head none head[0] (citedTerms head[3]) (endingOf head[2])
      (justificationTerm head[6]) (witnessOf head) ((optionalArg head[5]).map (·[2]))] ++
    steps.map fun s => TextLink.mk s (some (firstAtom s[0])) s[1] (citedTerms s[4]) (endingOf s[3])
    (justificationTerm s[6]) none ((optionalArg s[5]).map (·[2]))

/-- The statement of each link, elaborated as the text states it: a step continues from
the previous link's right side, as elaborated. -/
def textStatements (links : Array TextLink) : ValidateM (Option (Array Expr)) := do
  let mut statements := #[]
  let mut previous : Option Expr := none
  for link in links do
    if (Labels.conditionClaim? link.term).isSome then
      let { conditions?, implication?, .. } ← read
      let some (_, conditions) := conditions?
        | report link.ref m!"the text refers to labeled conditions, but the goal is not that \
            conditions are equivalent"
          return none
      let (e, _) ← Labels.labelStatement link.term (conditions.map (·.recorded)) (implication?.map (·.supposed))
      statements := statements.push e
      previous := none
      continue
    let stx ← match link.relation?, previous with
      | some rel, some p => relate rel (← Term.exprToSyntax p) ⟨link.term⟩
      | _, _ => pure ⟨link.term⟩
    let some e ← stated link.ref stx | return none
    statements := statements.push e
    previous := rightSide e
  return some statements

/-- The proof and statement of each link of a chain, from the `Rule.chain` applications
that combine them, the first link innermost. -/
partial def chainLeaves (proof statement : Expr) (count : Nat) : Option (Array (Expr × Expr)) :=
  if count ≤ 1 then some #[(proof, statement)] else
  match ruleArgs? proof ``Rule.chain 12 with
  | some a =>
    (chainLeaves a[10]! (mkApp2 a[3]! a[7]! a[8]!) (count - 1)).map
      (·.push (a[11]!, mkApp2 a[4]! a[8]! a[9]!))
  | none =>
    -- The universe levels of a membership rule, which are those of its `Membership`.
    let levels (_ : Unit) := proof.consumeMData.getAppFn.constLevels!
    if let some a := ruleArgs? proof ``Rule.chainMem 8 then
      let levels := levels ()
      let equation := mkApp3 (mkConst ``Eq [.succ levels[0]!]) a[0]! a[3]! a[4]!
      let membership := mkAppN (mkConst ``Membership.mem levels) #[a[0]!, a[1]!, a[2]!, a[5]!, a[4]!]
      (chainLeaves a[6]! equation (count - 1)).map (·.push (a[7]!, membership))
    else if let some a := ruleArgs? proof ``Rule.chainMemEq 8 then
      let levels := levels ()
      let membership := mkAppN (mkConst ``Membership.mem levels) #[a[0]!, a[1]!, a[2]!, a[4]!, a[3]!]
      let equation := mkApp3 (mkConst ``Eq [.succ levels[1]!]) a[1]! a[4]! a[5]!
      (chainLeaves a[6]! membership (count - 1)).map (·.push (a[7]!, equation))
    else if let some a := ruleArgs? proof ``Rule.chainMemWithin 10 then
      let levels := levels ()
      let membership := mkAppN (mkConst ``Membership.mem levels) #[a[0]!, a[1]!, a[2]!, a[4]!, a[3]!]
      (chainLeaves a[8]! membership (count - 1)).map (·.push (a[9]!, mkApp2 a[6]! a[4]! a[5]!))
    else none

/-- That `proof`, of a link's statement `statement`, supplies the witness the text names for its
existential, `taking x = t`, as the elaborator builds it (`dischargeTaking`): within the
statement's leading binders, under their own names, so that `t` may mention them, `Exists.intro`
for each existential up to the one that binds `x`, whose witness is `t`, elaborated at its type;
the witnesses of the existentials before it are the proof's, as unification left them, and bring no letter.
The statement is the text's, whose letters say which existential binds `x`. -/
def checkWitness (ref : Syntax) (name : Name) (value : Syntax) (proof statement : Expr) :
    ValidateM Unit :=
  forallTelescopeReducing statement fun xs body => do
    -- The proof within the binders: `fun xs => …`, as the elaborator introduced them.
    let mut proof ← instantiateMVars proof
    for x in xs do
      proof := match proof.consumeMData with
        | .lam _ _ inner _ => inner.instantiate1 x
        | e => mkApp e x
    let mut target ← whnfR body
    repeat
      let some (α, p) := target.app2? ``Exists
        | return ← report ref m!"the text names the witness for {name}, but the claim's \
            existentials bind no {name}"
      let .lam binder .. := p.consumeMData
        | return ← report ref m!"the text names the witness for {name}, but the proof's \
            existential binds no variable here:{indentExpr target}"
      let proof' := proof.consumeMData
      unless proof'.isAppOfArity ``Exists.intro 4 do
        return ← report ref m!"the text names the witness for {name}, but the proof supplies \
          none:{indentExpr proof}"
      let args := proof'.getAppArgs
      -- A name that no text can write, as a definition's own can be, is no letter.
      if Names.writable binder && binder == name.eraseMacroScopes then
        return ← compareText ref value s!"witness for {name}" args[2]! (type? := some α)
      proof := args[3]!
      target ← whnfR (p.beta #[← mkNotWritten α args[2]!])
    return

/-- A link's reason is known in its enclosing context, and its leaf uses that reason. -/
def checkLinkSince (ref p : Syntax) (proof : Expr) : ValidateM Unit := do
  let some reason ← stated ref p | return
  let fact? ← knownPart? reason
  let structure? ← if fact?.isSome then pure none else knownByStructure? reason
  unless fact?.isSome || structure?.isSome || (← inspects reason) do
    report p m!"Since presents{indentExpr reason}\nas known, but it is neither a fact of the argument, an instance, a field of what is known, nor evident by inspection"
    return
  let used : Bool ← match fact?, structure? with
    | some (fact, _), _ => usesFact proof #[fact]
    | none, some known => do
      let viewed ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
      let known ← instantiateMVars known
      pure (viewed.find? (· == known)).isSome
    | none, none => do
      let viewed ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
      let search : StateRefT Bool MetaM Unit := viewed.forEach' fun e => do
        if ← get then return false
        unless e.hasLooseBVars do
          let sameType ← try withNewMCtxDepth (isDefEq (← inferType e) reason)
            catch _ => pure false
          set sameType
        return !(← get)
      pure (← search.run false).2
  unless used do
    report p m!"Since gives{indentExpr reason}\nas the reason for this link, but its justification does not use it"

/-- The statement of a claim's first link as the text writes it at the goal `target`, where letters are read. -/
def linkWritten (link : TextLink) (target : Goal) : ValidateM (Option Expr) := do
  if (Labels.conditionClaim? link.term).isNone then
    return ← asWritten link.term target (some (mkSort .zero)) (ofClaim := true)
  let { conditions?, implication?, .. } ← read
  let some (_, conditions) := conditions? | return none
  let some conditions := (← conditions.mapM (·.writtenHere?)).mapM id | return none
  readAgain target do return (← Labels.labelStatement link.term conditions (implication?.map (·.supposed))).1

/-- Check a claim's links against its proof, at the goal `target`: each link's statement, and each
link's use of the results it cites, and the witness a link names. "Clearly" also asks that each link
close by inspection. -/
def checkLinks (links : Array TextLink) (proof claim : Expr) (target : Goal) (clearly : Bool) :
    ValidateM Unit := do
  let some statements ← textStatements links | return
  let some leaves := chainLeaves proof claim links.size
    | report links[0]!.ref m!"the text states a chain of {links.size} links, but the proof \
        does not combine that many"
  for i in [:links.size] do
    let (leaf, recorded) := leaves[i]!
    compare links[i]!.ref "claim" statements[i]! recorded.headBeta
    if let some reason := links[i]!.since? then
      checkLinkSince links[i]!.ref reason leaf
    if let some (name, value) := links[i]!.witness? then
      let written := plainWords (← (Goal.of statements[i]! (← linkWritten links[i]! target)).letters)
      if let some record := (← read).record? then
        let witnessed := { lctx := ← getLCtx, value, recorded, written }
        record.modify fun r => { r with witnessed := r.witnessed.push witnessed }
      checkWitness links[i]!.ref name value leaf written
    let origins ← resolveCitationOrigins links[i]!.cited fun item => Numbering.resolveCitations #[item]
    let cited := origins.map (·.resolved)
    if let some record := (← read).record? then
      let ctx ← getLCtx
      record.modify fun r => {r with links := r.links.push (links[i]!.ref, ctx, statements[i]!, leaf, origins)}
    if let some c ← unusedCitation? leaf cited (justificationsIn links[i]!.ref) then
      report links[i]!.ref (unusedCitationMessage c cited)
    -- Only for "Clearly": `(← …)` inside a condition would run the oracle on every link.
    if clearly then
      unless ← inspects statements[i]! do
        report links[i]!.ref m!"Clearly presents this step as easy, but it does not close by \
          inspection"

/-- Whether the first `count` binders of `text` and `recorded` have the same types. -/
partial def bindersAgree (count : Nat) (text recorded : Expr) : MetaM Bool := do
  if count == 0 then return true
  match text.consumeMData, recorded.consumeMData with
  | .forallE _ t b _, .forallE _ t' b' _ =>
    unless ← withReducible (isDefEq t t') <||> isDefEq t t' do return false
    withLocalDeclD `x t fun x => bindersAgree (count - 1) (b.instantiate1 x) (b'.instantiate1 x)
  | _, _ => return false

/-- The names of the variables of the `∀`s that `e` begins with. -/
partial def leadingForalls (e : Expr) : List Name :=
  match e.consumeMData with
  | .forallE name _ body _ => name :: leadingForalls body
  | _ => []

/-- Check the claim `chain` against its proof, at the goal `target` (`checkLinks`). A chain under `∀ xs`
 is checked within the claim's binders, which must be the text's,
its head their body. -/
partial def checkChain (chain : Syntax) (proof claim : Expr) (target : Goal) (clearly : Bool) :
    ValidateM Unit := do
  let some (head, inner) := forallChain? (← getEnv) chain
    | checkLinks (← textLinks chain) proof claim target clearly
  let some text ← stated head head | return
  let names := (leadingForalls text).toArray
  unless ← bindersAgree names.size text claim do
    return ← report head m!"the variables the text states,{indentExpr text}\nare not those of \
      the claim the proof records,{indentExpr claim}"
  underClaim claim names fun binders conclusion =>
    checkChain inner (mkAppN proof binders).headBeta conclusion target clearly

/-- How a proof term continues with a claim. -/
inductive Use where
  /-- The claim becomes the fact `this`: `Rule.note`. -/
  | note (claim proof rest : Expr)
  /-- The claim closes the goal: `Rule.closes`, or `Rule.closesSymm`, whose claim is the
  goal's equation stated the other way round; or a step completes it to the goal, `completion?`. -/
  | closes (claim goalForm proof : Expr) (completion? : Option (Expr × Expr))
  /-- The claim closes any goal by a contradiction: `Rule.contradiction`. -/
  | contradiction (claim proof absurd : Expr)

/-- The claim that the proof records, and its proof. -/
def Use.claimAndProof : Use → Expr × Expr
  | .note claim proof _ | .closes claim _ proof _ | .contradiction claim proof _ => (claim, proof)

/-- How `e` uses a claim, if it applies a claim rule. A step that completes the claim is given with the goal
that the proof records for it. -/
def useOf? (e : Expr) : MetaM (Option Use) := do
  if let some a := ruleArgs? e ``Rule.note 4 then return some (.note a[0]! a[2]! a[3]!)
  if let some a := ruleArgs? e ``Rule.closes 4 then
    -- The claim is the goal by definition, or the equation between them is one more step to it.
    let same := a[2]!.consumeMData
    let completion? := if same.isAppOfArity ``Eq.refl 2 then none else
      some (a[1]!, mkLambda `h .default a[0]!
        (mkApp4 (mkConst ``Eq.mp [.zero]) a[0]! a[1]! same (.bvar 0)))
    return some (.closes a[0]! a[0]! a[3]! completion?)
  -- A claim the reader completes with witnesses and known facts states the goal only once
  -- completed, as `as desired` says.
  if let some a := ruleArgs? e ``Rule.closesWith 4 then
    return some (.closes a[0]! a[0]! a[3]! (some (a[1]!, a[2]!)))
  if let some a := ruleArgs? e ``Rule.closesSymm 4 then
    return some (.closes (← mkEq a[2]! a[1]!) (← mkEq a[1]! a[2]!) a[3]! none)
  if let some a := ruleArgs? e ``Rule.contradiction 4 then
    return some (.contradiction a[0]! a[2]! a[3]!)
  return none

/-- The text after a goal is closed: a sentence saying the proof is complete must find no
goal open. -/
partial def afterClose (ss : List Syntax) (pending : Nat) : ValidateM (List Syntax) := do
  match ss with
  | s :: rest =>
    if s.getKind != ``Arta.completesSentence then return ss
    let remaining ← openGoals pending
    unless remaining == 0 do
      report s m!"this sentence says the proof is complete, but {remaining} goal(s) remain"
    afterClose rest pending
  | [] => return []

/-- Whether the claim, the loose bound variable 0, gives a part of what `proof` joins; none where `proof`
does more than join parts of the claim and of facts that the text knows. A part is the whole or a side of
it, and is not joined first: from `p ∧ q`, so joined, `p` would leave the proof of `q` unused. -/
partial def joinsClaim? (proof : Expr) : MetaM (Option Bool) := do
  if let some (_, _, left, right) := proof.consumeMData.app4? ``And.intro then
    let some left ← joinsClaim? left | return none
    let some right ← joinsClaim? right | return none
    return some (left || right)
  match wholeOf proof with
  | .bvar 0 => return some true
  | .fvar fact => return if ← isKnownDecl (← fact.getDecl) then some false else none
  | _ => return none
where
  /-- What `e` is a part of. -/
  wholeOf (e : Expr) : Expr :=
    match e.consumeMData.app3? ``And.left <|> e.consumeMData.app3? ``And.right with
    | some (_, _, whole) => wholeOf whole
    | none => e.consumeMData

/-- Whether the letter of a goal can speak of the variable `x`, which has its name here: a sentence introduces `x` by it,
and nothing gives `x` a value since, no case, no substitution and no replay. The names in a case are not looked at:
which variable the proof has for one is not for a letter to rely on, since a letter gives a witness that no `Take`
gives. -/
def isIntroduced (letter : Name) (x : FVarId) : ValidateM Bool := do
  let { said, introduced, .. } ← read
  let some { value?, recorded?, .. } := said.get? x | return false
  return introduced.find? letter == some x && recorded?.isNone && (value?.isNone || (← x.getDecl).value?.isSome)

/-- Check how the proof completes a claim to the goal `target` by `glue`, the proof of the goal from the claim
that the text says is the goal. The kernel has checked that it proves the goal; here it must do so as the
text does. The witness of each ∃ that the goal begins with, as definitions unfold, must be what the ∃'s
letter names here, since no `Take` gives it. The letter is the claim's own (`Goal.stated`). What is left must be the
claim's, with facts already known, by no other step: a claim of something else is not the goal, however
easily the goal follows from it. -/
def checkGlue (s : Syntax) (target : Goal) (glue : Expr) : ValidateM Unit := do
  let .lam _ _ body _ := glue.consumeMData
    | report s m!"the proof completes this claim to the goal by{indentExpr glue}"
  let mut (target, proof) := (← target.settled, body)
  repeat
    let some (_, _, witness, rest) := proof.consumeMData.app4? ``Exists.intro | break
    let some found ← existential? target
      | return ← report s m!"the proof gives a witness for a goal that is no existential:\
          {indentExpr target}"
    if (← namedWitness? found) != some witness.consumeMData then
      let advice := if found.letter?.isSome then m!"" else
        m!"; no claim writes this ∃ itself, so it has no letter: write `Take {witness}` before this sentence"
      reportWantedTake s m!"the text `Take`s no witness for the goal{indentExpr ((target.written?.map plainWords).getD target)}\
        \nand the proof takes{indentExpr witness}\nwhich is not what the goal's letter names here{advice}"
    else if let (some letter, .fvar x) := (found.letter?, witness.consumeMData) then
      unless ← isIntroduced letter x do
        reportWantedTake s m!"the goal's letter names {witness}, and no sentence introduces {witness} here: a case names it, or the \
          proof binds it again. Write `Take {witness}` before this sentence, or, in a replay, state the substitution, \
          `with … for {witness}`"
    -- What the goal says of a variable that the text defines, it says of the value that the text writes.
    (target, proof) := (← (found.at witness).settled, rest)
  unless (← joinsClaim? proof) == some true do
    report s m!"the text says that this claim is the goal, but the proof only derives the goal from \
      it:{indentExpr target}"

/-- Check how the proof completes `claim` to `goal`, the goal `target` as it is recorded there, by `glue`
(`checkGlue`), and record the goal as the text writes it for the certificate, which looks for the witnesses by
its letters. A goal that the proof does not complete as the text does is recorded without letters. -/
def checkCompletion (s : Syntax) (target : Goal) (claim goal glue : Expr) : ValidateM Unit := do
  let target := target.restated goal
  let reported := (← get).size
  checkGlue s target glue
  let some record := (← read).record? | return
  let written ← (if (← get).size == reported then target else .of goal none).letters
  let completed := { lctx := ← getLCtx, claim, goal, glue, written }
  record.modify fun r => { r with completed := r.completed.push completed }

/-- Check how a claim is used against how the text ends it. -/
def checkEnding (s : Syntax) (ending : Option (Syntax × Ending)) (use : Use) (target : Goal)
    (pending : Nat) (concluded : Bool := false) : ValidateM Unit := do
  if let .closes claim _ _ (some (goal, glue)) := use then checkCompletion s target claim goal glue
  match use, ending.map (·.2) with
  | .note claim .., none =>
    if ← statesGoal claim target false then
      report s m!"this claim states the goal, but the proof does not close the goal with it"
  | .note .., some _ =>
    report s m!"the text ends the proof with this claim, but the proof continues past it"
  | .closes _ goalForm _ _, none =>
    unless ← statesGoal goalForm target false do
      report s m!"the proof closes the goal with this claim, which states the goal only with \
        definitions unfolded; the text should say `, as desired`"
  | .closes .., some Ending.contradiction =>
    report s m!"the text ends this claim with a contradiction, but the proof closes the goal \
      with it directly"
  | .closes .., some Ending.completing =>
    let remaining ← openGoals pending
    unless remaining == 0 do
      report s m!"`completing the proof`, but {remaining} goal(s) remain"
  | .closes .., some Ending.desired => pure ()
  -- The implication concluded is checked where the proof records it, `Rule.implied`.
  | .closes .., some Ending.implies =>
    unless concluded do
      report s m!"the text concludes an implication between conditions, but the proof records \
        none here"
  | .contradiction .., some Ending.contradiction => pure ()
  | .contradiction .., _ =>
    report s m!"the proof closes the goal by a contradiction the text does not state"

/-- Whether `written`, the ending of a claim under `binding?`, ends what follows from the binding: `If p, then q, a
contradiction`. The claim, that `p` fails, then has no ending, so it closes the goal only where it states the goal. -/
def endsWithinBinding (binding? : Option Binding) (written : Option (Syntax × Ending)) : Bool :=
  binding?.isSome && written matches some (_, .contradiction)

/-- Check how a claim under `binding?`, which `consequences` follow, is used against `written`, its ending
(`checkEnding`), and whether it has `concluded` an implication between conditions (`enterImplied`). -/
def checkClaimsEnding (s : Syntax) (consequences : List Syntax) (binding? : Option Binding)
    (written : Option (Syntax × Ending)) (use : Use) (target : Goal) (pending : Nat) (concluded : Bool) :
    ValidateM Unit := do
  let ending := if endsWithinBinding binding? written then none else written
  -- A claim cannot close the implication open before its conclusion is named, so a claim
  -- stating it is not expected to; nor is a claim that consequences follow.
  unless ((← read).implication?.any (!·.named) || !consequences.isEmpty) && ending.isNone &&
      use matches .note .. do
    checkEnding s ending use target pending concluded

/-- Report at `s` the first of `cited` that `proof` does not use, as the elaborator does
(`unusedCitation?`): a sentence that cites several results says that its proof uses each, not
only one of them. -/
def reportUnusedCitation (s : Syntax) (proof : Expr) (cited : Array Syntax) : ValidateM Unit := do
  if let some c ← unusedCitation? proof cited (justificationsIn s) then
    report s (unusedCitationMessage c cited)

/-- Whether `justification` rests on no axiom but those that every proof may use, apart from a `sorry` in
the proof of a result that it cites. The statement of a cited result is taken as given here, as everywhere
in the text. The check of axioms refuses the file for such a `sorry` if `recorded`, the proof that Lean has
in this place, rests on one too, and only then does it pass here. A `sorry` that the justification writes
itself never does. -/
private def usesStandardAxioms (justification recorded : Expr) : MetaM Bool := do
  let env ← getEnv
  let others (name : Name) : MetaM (Array Name) :=
    return (← collectAxioms name).filter (!Cited.isAdmissibleAxiom env ·)
  justification.getUsedConstants.allM fun name => do
    let found ← others name
    if found.isEmpty then return true
    unless found == #[``sorryAx] && name != ``sorryAx do return false
    recorded.getUsedConstants.anyM fun name => return (← others name).contains ``sorryAx

/-- Written construction fills are checked directly, independently of the sentence tactic.
A valid fill and the recorded construction proof need not be syntactically identical:
Lean proofs are irrelevant, but both must prove the reconstructed obligation. -/
private def checkConstruction (s : Syntax) (expected recorded proof : Expr)
    (justification? : Option Syntax) (cited : Array Syntax)
    (transparency : TransparencyMode := .reducible) : ValidateM Unit := do
  unless ← withTransparency transparency (isDefEq expected recorded) do
    report s m!"the recorded construction obligation does not match the independently reconstructed obligation"
  if let some c ← unusedCitation? proof cited then
    report s (if cited.size == 1 then
        m!"the recorded construction proof does not use the result cited for this obligation"
      else m!"the recorded construction proof does not use {c}, one of the results cited for \
        this obligation")
  if let some justification := justification? then
    try
      let written ← Construction.completeTerm justification expected
      let unpermitted ← Prerequisites.refusalsIn written
      unless unpermitted.isEmpty do
        throwError (← Prerequisites.unpermittedMessage "it" unpermitted)
      if let some c ← unusedCitation? written cited then
        throwError (if cited.size == 1 then m!"it does not use its cited result"
          else m!"it does not use {c}, one of its cited results")
      unless ← usesStandardAxioms written proof do throwError "it uses nonstandard axioms"
    -- Why, which the elaboration of the fill or one of the checks above says.
    catch e =>
      reportPolicy s m!"the written construction justification failed its independent check: \
        {e.toMessageData}"


/-- The local instances of `instances` still in `lctx`: a context without the variables an
induction cleared has none of their instances either. -/
def instancesIn (lctx : LocalContext) (instances : LocalInstances) : LocalInstances :=
  instances.filter fun i => lctx.contains i.fvar.fvarId!

/-! ## The names in a case

In a case, a text can use a name anew: a pattern or a stated premise can give it to a value of the case, and a rule gives
the names that it declares where the text names nothing. So which of the names that the text has are free there must be
the text's to say, not the proof's: a variable that the proof alone removes would else leave its name to another, and
what the text says of the first would be read of the second. The text says it by what it takes apart. -/

/-- What an analysis takes apart, by the text's words where the analysis stands. In its cases the names of these variables
are free, and no other is (`whereApart`). -/
structure Apart where
  /-- Where the analysis stands. -/
  outer : LocalContext
  /-- The values that the text names, those that are variables, and the variables that are indices of their types. -/
  variables : Array FVarId
  /-- The names of the indices of the first value's type (`Cases.indexNamesOf`). -/
  indexNames : Array Name := #[]

/-- What an analysis of `values`, which the words `stxs` give at the goal `target`, takes apart. The variables that are
indices of a value's type are gone in the cases if all of its indices are variables, each once (`hideIndices`); an
induction at another index leaves them, and the case states what they are. Where the text does not say what the type is,
as of a fact that only a claim states (`Said`), no index is known to be a variable. -/
def takenApart (stxs : Array Syntax) (values : Array Expr) (target : Goal) : ValidateM Apart := do
  let mut apart : Apart := { outer := ← getLCtx, variables := values.filterMap (·.consumeMData.fvarId?) }
  for ((stx, value), i) in (stxs.zip values).zipIdx do
    if (← Cases.indicesOf (← inferType value)).isEmpty then continue
    let some (_, type) ← valueSaid? stx target value | continue
    let (indices, names) ← inText (return (← Cases.indicesOf type, ← Cases.indexNamesOf type))
    let variables := indices.filterMap (·.fvarId?)
    let areDistinct := variables.size == indices.size && variables.toList.eraseDups.length == variables.size
    apart := { apart with
      variables := if areDistinct then apart.variables ++ variables else apart.variables
      indexNames := if i == 0 then names else apart.indexNames }
  return apart

/-- Run `k` where no case gives one of the names `missing` to anything (`Scope.missing`). -/
def besideMissing {α : Type} (missing : Array Name) (k : ValidateM α) : ValidateM α :=
  withReader (fun scope => { scope with missing := scope.missing ++ missing }) k

/-- Run `k` in a case of an analysis that takes `apart` apart, where each name means what the text means by it
(`Cases.asNamed`). -/
def whereApart {α : Type} (apart : Apart) (k : ValidateM α) : ValidateM α := do
  let (here, missing) := Cases.asNamed apart.outer apart.variables (← getLCtx)
  besideMissing missing <| withLCtx here (← getLocalInstances) k

/-- Run `k` past what takes no value of the text apart, and stands in `outer`: a substitution, the step of a strong
induction. No name is free there. -/
def whereNothingApart {α : Type} (outer : LocalContext) (k : ValidateM α) : ValidateM α :=
  whereApart { outer, variables := #[] } k

/-- Which names the text has here: `In each case` gives none of them to a variable of the rule. -/
def namesHere : ValidateM (Name → Bool) := do
  let (here, { missing, .. }) := (← getLCtx, ← read)
  return fun name => (here.findFromUserName? name).isSome || missing.contains name

/-- What `find` finds here with the types that the text gives the variables, and true. Where these do not say enough for
it, as where only a claim states a fact, what it finds with those that the proof has for them, and false. -/
def byTheText {α : Type} (find : TermElabM α) : ValidateM α := do
  if (← read).readsText then
    if let some found ← inText (leavingNoTrace (Unanswered.trial? find)) then return found
  leavingNoTrace find

/-- The names that the premises stated in `clause` give values of the case (`Cases.premiseNames`). Two premises of a rule
can say the same, each of its own value, and the text means the last by it. Which one that is, a proof could hide in a
type that it writes. -/
def premiseNamesHere (clause : Syntax) (known own : Array Expr) (whole := false) :
    ValidateM (Array (FVarId × Name)) := do
  let { missing, .. } ← read
  byTheText <|
    Cases.premiseNames (statedPremises clause) known own (premiseLabels clause) (whole := whole) (taken := missing)

/-- Run `k` in a case that names its values by `patterns`: the names in these are the case's there, and no sentence's. -/
def besideNamesOf {α : Type} (patterns : Array Syntax) (k : ValidateM α) : ValidateM α :=
  let names := patterns.flatMap fun pattern => (Cases.patternIdents pattern).map (·.getId)
  withReader (fun scope => { scope with introduced := scope.introduced.filter fun name _ => !names.contains name }) k

/-- `inner`, an unfolding's context where its goal `goal` is marked `Rule.unfolded`, without the
hypotheses it restated by proofs: each binder `inner` has beyond `outer` is a restatement under
the old hypothesis's name (`bindRestatements`), and the latest of `outer` by that name is gone
unless something still depends on it, as `MVarId.tryClear` leaves it. -/
def restatedBefore (outer inner : LocalContext) (goal : Expr) : MetaM LocalContext := do
  let mut lctx := inner
  for d in inner do
    if outer.contains d.fvarId then continue
    let some old := outer.findFromUserName? d.userName | continue
    let mentions (e : Expr) := e.containsFVar old.fvarId
    let needed := (← instantiateMVars goal).containsFVar old.fvarId ||
      (← lctx.foldlM (init := false) fun found d' => do
        if found || d'.fvarId == old.fvarId then return found
        return mentions (← instantiateMVars d'.type) || d'.value?.any mentions)
    unless needed do lctx := lctx.erase old.fvarId
  return lctx

/-- That the image `image` a replay's text states for the replayed block's variable `name`, `with
g for f`, is the one the replay takes it to: the value of the last of the replay's `lets` that
binds `name`, or, where none does, the variable itself, which the substitution leaves as it is.
The image is read where the sentence is, `outside` the `let`s. -/
def checkStatedImage (block : WalkedBlock) (outside : LocalContext)
    (lets : Array (Name × Expr × Bool)) (name image : Syntax) : ValidateM Unit := do
  let some replaced := block.lctx.findFromUserName? name.getId
    | report name m!"{name.getId} names no variable of the block this sentence replays"
  withLCtx outside (instancesIn outside (← getLocalInstances)) do
    match lets.reverse.find? (·.1 == name.getId) with
    | some (_, value, _) =>
      compareText image image s!"image of {name.getId}" value (type? := some (← inferType value))
    | none =>
      -- No `let`: the replay keeps the variable, which the text must state as itself.
      unless outside.contains replaced.fvarId do
        return ← report image m!"the text takes {name.getId} to {image}, but the replay binds no \
          {name.getId}"
      if let some text ← stated image image (some replaced.type) then
        compare image s!"image of {name.getId}" text replaced.toExpr

/-- A supposition's `, and the desired result holds for …`, read where the supposition is made,
which the walk marks by a node of this kind after it: a strong induction is in progress, its
hypothesis in scope, and the clause speaks of it. -/
def checkInductionClause (clause : Syntax) : ValidateM Unit := do
  let noInduction := m!"the text says the result holds for smaller values, but no induction is in \
    progress"
  let some (inducted, ih) := (← read).strongInduction? | report clause noInduction
  let some decl := (← getLCtx).find? ih | report clause noInduction
  let some value ← inductionValue? (← instantiateMVars decl.type) | report clause noInduction
  try
    if let some failure ← inductionClauseFailure clause inducted value then report clause failure
  catch e => report clause m!"the text does not elaborate in the proof's context: \
    {e.toMessageData}"

-- The walk dispatches on every sentence form, and compiling one so large takes the compiler
-- past the default budget; a larger one, still finite, so that a runaway still fails.
/-- Whether a sentence is one of a case analysis's cases: a `Case`, `In … , S`, or an
induction's part heading, `Proof of the base case`. -/
def isCaseItem (s : Syntax) : Bool :=
  s.getKind == ``Arta.caseSentence || s.getKind == ``Arta.eachCaseSentence ||
    s.getKind == ``Arta.caseHeading

/-- The sentences `In … , S` gives each case it speaks of: `S`, or the block's. -/
def bodySentences (s : Syntax) : List Syntax :=
  let body := eachCaseBody s
  if body.getKind == ``Lean.Parser.Tactic.tacticSeq then Blocks.sentencesOf body else [body]

/-- The text of one case of a case analysis: the sentence that gives it, which of its patterns
names it (`0` for a `Case` or `In each case`), the names it gives the case's binders, its
sentences, and the pattern itself where it names binders, not a rule alone. -/
structure CaseItem where
  sentence : Syntax
  pattern : Nat
  names : Array Name
  sentences : List Syntax
  patterns : Array Syntax := #[]

/-- The text's case for `alt`: the first `Case`, or pattern of `In the cases …`, not yet
`claimed`, that names its rule; or else `In each case` or `In each remaining case`. A pattern
that is the rule's name alone, and `In each case`, give the case's binders `defaults`. -/
def caseItemFor (items : List Syntax) (claimed : Array (Syntax × Nat)) (alt : Cases.Alt)
    (defaults : Array Name) (induction := false)
    (partNames : Cases.Alt → Array (List String) := fun _ => #[]) :
    ValidateM (Option CaseItem) := do
  let { missing, .. } ← read
  for c in items do
    -- `Proof of the base case`: the case its principle's part name names, its binders named as
    -- `In each case` names them.
    if c.getKind == ``Arta.caseHeading then
      if !claimed.contains (c, 0) && (partNames alt).contains (caseHeadingWords c) then
        return some { sentence := c, pattern := 0, names := defaults, sentences := Blocks.sentencesOf c[3] }
      continue
    if c.getKind == ``Arta.caseSentence then
      if claimed.contains (c, 0) then continue
      -- An induction's case that states its constructor's hypothesis fields names them so, its
      -- rule named alone (`Cases.fieldPremiseNames`), as the elaborator names them.
      let clause := caseClause c
      let fields := induction && clause.getNumArgs != 0 && alt.premises.isEmpty && !alt.isInversion
      if let some names ← leavingNoTrace <| Cases.patternNames? (casePattern c) alt (alone := fields) then
        let item : CaseItem := { sentence := c, pattern := 0, names, sentences := Blocks.sentencesOf (caseBlock c),
                                 patterns := if (casePattern c).isIdent then #[] else #[casePattern c] }
        unless fields do return some item
        let names ← byTheText <|
          Cases.fieldPremiseNames (statedPremises clause) (premiseLabels clause) alt names (taken := missing)
        return some { item with names }
    else if let .named patterns := caseSelectionOf c then
      for (p, j) in patterns.zipIdx do
        if claimed.contains (c, j) then continue
        -- A rule's name alone names its fields as `In each case` does.
        if Cases.namesRuleAlone p alt then
          return some { sentence := c, pattern := j, names := defaults, sentences := bodySentences c }
        if let some names ← leavingNoTrace <| Cases.patternNames? p alt then
          return some { sentence := c, pattern := j, names, sentences := bodySentences c, patterns := #[p] }
  for c in items do
    if c.getKind == ``Arta.eachCaseSentence then
      if let .each _ := caseSelectionOf c then
        return some { sentence := c, pattern := 0, names := defaults, sentences := bodySentences c }
  return none

/-- Record that the walk resolved the case `sentence` as the case of `constructor`, naming its
binders `names` (a disjunction's, `disjunct?`), read in `lctx`, if a record is kept and the
sentence is a `Case` or a named group. -/
def recordCase (sentence : Syntax) (constructor : Name) (names : Array Name)
    (disjunct? : Option Expr) (lctx : LocalContext) (patternIndex : Nat := 0)
    (aliases : Array (Name × FVarId) := #[]) (branchIndex? : Option Nat := none)
    (matchedRule? : Option Name := none) : ValidateM Unit := do
  let some record := (← read).record? | return
  let pattern ← if sentence.getKind == ``Arta.caseSentence then
      pure (Arta.casePatternsNode sentence)
    -- A part heading's descriptor stands where a pattern does.
    else if sentence.getKind == ``Arta.caseHeading then pure sentence[2]
    else match caseSelectionOf sentence with
      | .named patterns => match patterns[patternIndex]? with
        | some p => pure p
        | none => return
      | .each _ => return
  let localInstances ← getLocalInstances
  let sectionFVars := (← readThe Term.Context).sectionFVars
  let resolved := { sentence, pattern, constructor, matchedRule?, names, disjunct?, branchIndex?, lctx, localInstances,
                    sectionFVars, aliases, replayed := (← read).replayed }
  record.modify fun r => { r with cases := r.cases.push resolved }

/-- All branch binders, including values named by a validated premise, in kernel order. -/
def caseBinderNames (lctx : LocalContext) (bound : Array Expr) : Array Name :=
  bound.map fun binder =>
    if binder.isFVar then (lctx.get! binder.fvarId!).userName else .anonymous

/-- The constructor whose case the rule `rule` of the eliminator `elim` is, as the extraction
names a branch (`Arta.Certify.constructorName`): the constructor of the rule's name of the
eliminator's inductive type, else the rule's name. -/
def ruleConstructor (elim : Expr) (rule : Name) : MetaM Name := do
  let some e := elim.getAppFn.constName? | return rule
  if let some (.inductInfo info) := (← getEnv).find? e.getPrefix then
    -- A rule an unnamed premise binds has a hygienic name, whose last part is no string.
    if let .str _ r := rule then
      if let some c := info.ctors.find? (fun | .str _ s => s == r | _ => false) then return c
  return rule

/-- Report each `Case`, or pattern of `In the cases …`, that names none of the analysis's
cases (`what`), an `In each case` after the text has given some, an `In each remaining case`
before it has given any, and an `In each remaining case` that takes no case, the text having
given them all, whose sentences nothing checks. An `In each case` or `In each
remaining case` that takes a case is `claimed` at pattern 0. -/
def checkCaseItems (items : List Syntax) (claimed : Array (Syntax × Nat)) (what : MessageData) :
    ValidateM Unit := do
  for (c, i) in items.zipIdx do
    -- A part heading, `Proof of the base case`, is one case, as `Case p` is.
    if c.getKind == ``Arta.caseSentence || c.getKind == ``Arta.caseHeading then
      unless claimed.contains (c, 0) do report c m!"this case names none of {what}"
    else match caseSelectionOf c with
      | .named patterns =>
        for (p, j) in patterns.zipIdx do
          unless claimed.contains (c, j) do report p m!"this case names none of {what}"
      | .each remaining =>
        if remaining && i == 0 then
          report c[1] m!"the text has given no case yet, so every case remains: say `In each case`"
        else if remaining && !claimed.contains (c, 0) then report c[1] noCaseRemains
        if !remaining && i != 0 then
          report c[1] m!"the text has given some of the cases already: say `In each remaining case`"

/-- The proofs of the `count` parts of a conjunction, as `Cases.conjunctionProof` builds them, by
`And.intro`; `none` if `proof` is not built so. -/
def conjunctionProofs (proof : Expr) : Nat → Option (List Expr)
  | 0 => some []
  | 1 => some [proof]
  | count + 1 =>
    let proof := proof.consumeMData
    if proof.isAppOfArity ``And.intro 4 then
      (conjunctionProofs proof.appArg! count).map (proof.appFn!.appArg! :: ·)
    else none

/-- `k`, in the context without the reason `r`: what follows the move a reason is given for,
which cannot cite it (`Arta.hideReason`). A `term` that still mentions it, because something
the elaborator could not leave depended on it, is walked with it. -/
def withoutReason {α : Type} (r : FVarId) (term : Expr) (k : ValidateM α) : ValidateM α := do
  if (← instantiateMVars term).containsFVar r then k else
  -- The reason keeps its number, as the model keeps it, `gone` (`Step.reasonedBy`).
  withRetainedNumbering do
    let lctx := (← getLCtx).erase r
    withLCtx lctx (instancesIn lctx (← getLocalInstances)) k

/-! ## The general sentence's moves

The validator reads a general sentence (`Arta.generalSentence`) as the elaborator does, but
from the syntax alone: its reasons by their kinds (`walkReasons`), then its move by the move's
walker. A library that adds a move, or reads a sentence form as a move after reasons, registers
its walker, `@[move_walker kind]` (`MoveWalker`); one that adds a reason registers how the
validator reads it, `@[reason_walker kind]` (`ReasonWalker`). -/

/-- A general sentence's reasons as the validator reads them: the words, what they cite as
written, and a reason presented as known. -/
structure WalkReasons where
  sentence : Syntax
  refs : Array Syntax := #[]
  words : Array (Word × Syntax) := #[]
  cited : Array Syntax := #[]
  /-- `Because p`: the proposition and the reason's syntax. -/
  known? : Option (Syntax × Syntax) := none
  /-- An operation's independently recomputed derived reason and hidden sources. -/
  proof? : Option (Expr × Expr × Name × Array FVarId × Syntax) := none
  deriving Inhabited

/-- Whether the sentence gives no reason. -/
def WalkReasons.isEmpty (r : WalkReasons) : Bool := r.refs.isEmpty

/-- The one word of the reasons, `.note` if none. -/
def WalkReasons.word (r : WalkReasons) : Word := (r.words[0]?.map (·.1)).getD .note

/-- How the validator reads a reason of a registered syntax kind (`ReasonRead`). -/
abbrev ReasonWalker := Syntax → ValidateM ReasonRead

/-- `@[reason_walker kind]`: how the validator reads a reason of the syntax kind `kind`. -/
initialize reasonWalkerAttribute : KeyedDeclsAttribute ReasonWalker ←
  unsafe KeyedDeclsAttribute.init {
    name := `reason_walker
    descr := "how ArtaReader's validator reads a reason of this syntax kind"
    valueTypeName := ``ReasonWalker
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

def walkOperationReason : ReasonWalker := fun ref => do
  let derived ← derive ref[0]
  return .proof derived.fact derived.proof `this derived.hidden ref

initialize reasonWalkerAttribute.addBuiltin ``Arta.operationReason ``walkOperationReason walkOperationReason

/-- How the validator walks a move of a registered syntax kind after a general sentence's
reasons: the move, the reasons, then as `walk` does, the sentences after it, the term, the goal,
and the goals pending; it returns the sentences left for those goals. -/
abbrev MoveWalker := Syntax → WalkReasons → List Syntax → Expr → Goal → Nat →
  ValidateM (List Syntax)

/-- `@[move_walker kind]`: how the validator walks a move of the syntax kind `kind` after a
general sentence's reasons (`MoveWalker`). -/
initialize moveWalkerAttribute : KeyedDeclsAttribute MoveWalker ←
  unsafe KeyedDeclsAttribute.init {
    name := `move_walker
    descr := "how ArtaReader's validator walks a move of this syntax kind after reasons"
    valueTypeName := ``MoveWalker
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

/-- A reason as the validator reads it from its syntax: a reason word by its phrase, what `By X`
or a subject cites, `Because p`; any other kind by its registered reader. -/
def walkReason (reason : Syntax) : ValidateM ReasonRead := do
  let kind := reason.getKind
  if let some (word, _) := sentenceWordOf? kind then
    if word != .note then return .word word reason
  if kind == ``Arta.byCited then return .cited (citedListItems reason[1]) reason
  if kind == ``Arta.becauseReason then return .known reason[1] reason
  if kind == ``Arta.subjectReason then return .cited (citedListItems reason[0]) reason
  match reasonWalkerAttribute.getValues (← getEnv) kind with
  | w :: _ => w reason
  | [] => abort reason m!"the validator does not read the reason {kind}"

/-- The reasons of the general sentence `s` (`walkReason`), the keywords of `By definition` and
`By assumption` words. -/
def walkReasons (s : Syntax) (reasons : Array Syntax) : ValidateM WalkReasons := do
  let mut gathered : WalkReasons := { sentence := s, refs := reasons }
  for reason in reasons do
    match ← walkReason reason with
    | .word w ref => gathered := { gathered with words := gathered.words.push (w, ref) }
    | .cited items ref =>
      for item in items do
        match citedWord? item with
        | some word => gathered := { gathered with words := gathered.words.push (word, ref) }
        | none => gathered := { gathered with cited := gathered.cited.push item }
    | .known p ref => gathered := { gathered with known? := some (p, ref) }
    | .proof fact proof name hidden ref =>
      if gathered.proof?.isSome || gathered.known?.isSome then
        abort reason m!"a sentence takes one reason with a proof"
      gathered := { gathered with proof? := some (fact, proof, name, hidden, ref) }
  return gathered

/-- What the reasons cite, resolved as `By X` resolves it (`resolvedReason?`); a number is
resolved where it is used. -/
def WalkReasons.resolved (r : WalkReasons) : ValidateM (Array Syntax) :=
  r.cited.mapM fun item => return (← resolvedReason? item).getD (citedReason item)

/-- What the reasons cite, pairing each written citation with its resolved syntax (`resolvedReason?`). -/
def WalkReasons.resolvedOrigins (r : WalkReasons) : ValidateM (Array CitationOrigin) :=
  r.cited.mapM fun item =>
    return { written := item, resolved := (← resolvedReason? item).getD (citedReason item) }

/-- Report each of `words` whose assertion fails of the obligation `claim`, proved by `proof`
(`wordFailure`; `Clearly`: the obligation closes by inspection), the facts the latest fact and
`recent`. -/
def reportWords (words : Array (Word × Syntax)) (fact? : Option LocalDecl)
    (recent : Array LocalDecl) (cites : Bool) (claim proof : Expr) : ValidateM Unit := do
  for (word, ref) in words do
    if word == .clearly then
      unless ← inspects claim do
        report ref m!"Clearly presents this step as easy, but it does not close by inspection"
    else if let some failure ← wordFailure word fact? recent proof claim cites then
      report ref failure

/-- Independently read whether a substitution's written type names its replacement value,
and whether that value really has the written carrier. Kernel binders alone need not retain
the definitional normalization the elaborator made in its local context. -/
def substitutionCarrierFromText? (written : Syntax) (replacement : Expr) :
    TermElabM (Option (Expr × Expr)) := do
  let saved ← saveState
  try
    let type ← withoutErrToSorry <| classically (elabTerm written none)
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let sort ← whnfR (← inferType type)
    unless sort.isSort && !type.hasMVar do return none
    let valueType ← whnfR (← inferType replacement)
    if valueType.isSort || valueType.hasMVar then return none
    let coercion ← mkAppM ``CoeDep #[sort, type, valueType]
    let .some inst ← trySynthInstance coercion | return none
    let represented ← mkAppOptM ``CoeDep.coe #[some sort, some type, some valueType, some inst]
    unless ← isDefEq represented replacement do return none
    let some carrier ← coerceToSort? replacement | return none
    unless ← isDefEq carrier type do return none
    return some (← instantiateMVars carrier, type)
  catch ex =>
    if ex.isInterrupt then throw ex
    return none
  finally saved.restore (restoreInfo := true)

/-- Read the continuation with the carrier normalization authorized by its substitution's
source, independently of the proof's surviving binder annotations. -/
def withSubstitutionCarrier {α : Type} (carrier? : Option (Expr × Expr)) (goal : Expr)
    (k : Expr → ValidateM α) : ValidateM α := do
  let some (carrier, type) := carrier? | k goal
  let normalize (e : Expr) := Meta.transform e (pre := fun part => do
    if part.hasMVar then return .continue
    if part == carrier then return .done type
    if part.getAppFn == carrier.getAppFn && part.getAppNumArgs == carrier.getAppNumArgs then
      if ← isDefEq part carrier then return .done type
    return .continue)
  let mut lctx ← getLCtx
  for decl in lctx do
    let before ← instantiateMVars decl.type
    let after ← normalize before
    if before != after then lctx := lctx.modifyLocalDecl decl.fvarId (·.setType after)
  withLCtx lctx (instancesIn lctx (← getLocalInstances)) do
    k (← normalize (← instantiateMVars goal))

/-! ## From an analysis to its cases

On the way from an analysis to its cases the proof binds variables that no sentence introduces. The walk names
each by what it stands for (`Cases.Way`), never by the proof's name for it. -/

/-- Continue on the `way` into the binder that `e` begins with, a `fun` or a `let`. -/
def pastBinder {α : Type} (way : Cases.Way) (e : Expr) (k : Cases.Way → Expr → ValidateM α)
    (kind : LocalDeclKind := .default) : ValidateM α := do
  match e.consumeMData with
  | .lam _ type body info => do
    let (name, past) ← way.function type
    withLocalDecl name info type (kind := kind) fun x => k (past x) (body.instantiate1 x)
  | .letE name type value body _ => do
    let (name, past) ← way.definition name value
    withLetDecl name type value (kind := kind) fun x => k (past x) (body.instantiate1 x)
  | e => throwError "the proof binds no variable here:{indentExpr e}"

/-- `visit` at the applications in the proof `e`, outermost first, each with the binders on the way to it
entered, so that it has no loose bound variables. It goes no further into one of which `visit` holds, nor into
one of a rule of the text's own, whose proof another sentence gives. `kind` marks administrative binders as
implementation details when they are glue rather than source context entries. -/
partial def descend (way : Cases.Way) (e : Expr) (visit : Cases.Way → Expr → ValidateM Bool)
    (kind : Expr → LocalDeclKind := fun _ => .default) : ValidateM Unit := do
  let isRule (name : Name) : Bool := (`Arta.Rule).isPrefixOf name
  match e.consumeMData with
  | e@(.lam ..) | e@(.letE ..) =>
    pastBinder way e (kind := kind e) fun way body => descend way body visit kind
  | e@(.app ..) =>
    if (← visit way e) || e.getAppFn.constName?.any isRule then return
    for (into, part) in way.parts e do
      if (part.find? (·.constName?.any isRule)).isSome then descend (← into) part visit kind
  | _ => return

/-- Run `k` on the first application in `e` of which `wanted` holds (`descend`). -/
def underApplication {α : Type} (way : Cases.Way) (wanted : Expr → Bool) (e : Expr)
    (k : Cases.Way → Expr → ValidateM α) (kind : Expr → LocalDeclKind := fun _ => .default) :
    ValidateM (Option α) := do
  let found ← IO.mkRef none
  descend way e (kind := kind) fun way e => do
    if (← found.get).isSome then return true
    unless wanted e do return false
    found.set (some (← k way e))
    return true
  found.get

/-- `visit` at each case in `e`, `Rule.case k`, wherever the proof puts it, with its number, its goal and its
proof (`descend`). An inversion's cases sit inside the unification that Lean's case analysis performs, under
`noConfusion` and `Eq.ndrec`. -/
def forEachCase (way : Cases.Way) (e : Expr) (visit : Cases.Way → Nat → Expr → Expr → ValidateM Unit) :
    ValidateM Unit :=
  descend way e fun way e => do
    let some a := ruleArgs? e ``Rule.case 3 | return false
    let some k := a[0]!.nat? | throwError "a case of the proof has no number:{indentExpr a[0]!}"
    visit way k a[1]! a[2]!
    return true

/-- The case an argument of an eliminator proves, if it is one: the number of binders before
its `Rule.case k`, and `k`. A binder may be a `let`: a definition the induction generalized
with the case's variables, as `Define` makes one, stands among them. -/
partial def caseIn? (e : Expr) (binders : Nat := 0) : Option (Nat × Nat) :=
  match e.consumeMData with
  | .lam _ _ body _ | .letE _ _ _ body _ => caseIn? body (binders + 1)
  | e => (ruleArgs? e ``Rule.case 3).bind fun a => a[0]!.nat?.map (binders, ·)

/-- Run `k` with the first `count` binders of `e` entered, its `fun`s and `let`s, as a case's
binders are (`caseIn?`). -/
def pastBinders {α : Type} (way : Cases.Way) (e : Expr) (count : Nat)
    (k : Cases.Way → Expr → ValidateM α) : ValidateM α :=
  match count with
  | 0 => k way e
  | count + 1 => pastBinder way e fun way body => pastBinders way body count k

/-- Whether the analysis of `major` on the `way` is of `value`, and what the value's equation is there, if the
proof takes a variable for the value first, `obtain ⟨x, h⟩ : ∃ x, value = x`, as it does for an expression, or for a
value that the text `names`. -/
def analyzes (way : Cases.Way) (major value : Expr) (names := false) : MetaM (Bool × Option Expr) := do
  if names || !value.consumeMData.isFVar then
    if let (some x, some equation) := (way.bound[0]?, way.bound[1]?) then
      if let some (_, obtained, y) := (← instantiateMVars (← inferType equation)).eq? then
        if y == x && major == way.here x then return (← isOneThing obtained value, some (way.here equation))
  return (← isOneThing major (way.here value), none)

/-- `k` on `proof` with each restatement marked in it (`Rule.restated`) bound again, in the order
they are found: each hypothesis a case restated, which Lean's instantiation of the term
beta-reduces to its marked proof wherever it is used, bound as a hypothesis of its new statement
under the old one's name, as the elaborator has it. -/
partial def withRestatements {α : Type} (way : Cases.Way) (proof : Expr) (k : Expr → ValidateM α) :
    ValidateM α := do
  let some marked := proof.find? fun x =>
      x.isAppOfArity ``Rule.restated 2 && !x.hasLooseBVars
    | alongWay way (k proof)
  let type := marked.appFn!.appArg!
  let (name?, past) ← way.again marked.appArg! type
  withLocalDeclD (← name?.getDM Cases.unnamed) type fun x =>
    withRestatements (past x) (proof.replace fun y => if y == marked then some x else none) k

/-- Run `k` on the proof and goal where a case's text begins if its statements were restated
by proofs (`reduceCase`): at `Rule.reduced`, reached through the
rewrites of the goal (`Eq.mpr`), each restated hypothesis bound again (`withRestatements`).
`none` if the case begins otherwise. The case's goal is `goal`, which `reduce` restated. -/
partial def underReduction {α : Type} (way : Cases.Way) (e : Expr) (goal : Goal)
    (reduce : MVarId → MetaM (Option MVarId)) (k : Expr → Goal → ValidateM α) : ValidateM (Option α) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Rule.reduced 2 then
    let reduced ← goal.reducedBy e.appFn!.appArg! reduce
    return some (← withRestatements way e.appArg! fun rest => k rest reduced)
  if e.isAppOfArity ``Eq.mpr 4 || e.isAppOfArity ``id 2 then
    return ← underReduction way e.appArg! goal reduce k
  return none

set_option maxHeartbeats 1000000 in
mutual

/-- Walk the sentences `ss` against `term`, a proof of `target`, with `pending` further
goals open after this one. Returns the sentences left for those goals. -/
partial def walk (ss : List Syntax) (term : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) := withAdmissionDiagnostics term do
  -- An equivalence, or a chain of implications, that the implications shown have proved
  -- closed as it was proved.
  if let some a := (ruleArgs? term ``Rule.equivalent 2).orElse
      fun _ => ruleArgs? term ``Rule.implications 2 then
    return ← walkEquivalent ss a[0]! target pending
  -- Labels name the conditions of a goal that they are equivalent or form a chain.
  if let some (list, conditions) ← Conditions.conditionsOf? target then
    if (← read).conditions?.map (·.1) != some list then
      let conditions ← target.parts conditions fun e => return (← Conditions.conditionsOf? e).map (·.2)
      return ← withReader ({ · with conditions? := some (list, conditions) })
        (walk ss term target pending)
  match ss with
  | [] => abort .missing m!"the text ends, but the proof continues:{indentExpr term}"
  | s :: rest =>
    -- A failure while validating a sentence, even a runtime one such as a recursion limit,
    -- is reported at that sentence; the tag of a mismatch already reported passes through.
    -- The goal's tag is the first sentence's to read, and no other's.
    let tag? := (← read).goalTag?
    -- A sentence read as several (`splitsItself`) is recorded piece by piece, each its own
    -- snapshot, so that a slot of a later piece is read where the earlier pieces have bound.
    unless s.isOfKind `Arta.proofPartAim || splitsItself s do recordSnapshot s target (some term)
    -- `the desired result` in the sentence's formulas is the goal here, as the elaborator sets it
    -- (`Arta.withSentenceGoal`).
    -- Labels name the conditions in scope, or the statement's items, as the elaborator's do.
    let labels : Labels.Scope :=
      { conditions? := (← read).conditions?.map (·.2.map (·.recorded))
        statement? := (← read).statementItems?.map (·.map (·.recorded)) }
    tryCatchRuntimeEx (withReader ({ · with goalTag? := none })
        (Labels.withScope labels <|
          WordFormulas.withDesiredResult target (walkSentence s rest term target pending tag?)))
      fun e => do
      if (Unanswered.ofMessage? e.toMessageData).isSome then
        let ref := e.getRef
        throw <| .error (if ref.getPos?.isSome then ref else s) e.toMessageData
      if (← e.toMessageData.toString) == abortTag then throw e
      abort s m!"validating this sentence failed: {e.toMessageData}"

/-- Walk from the sentence `s`, followed by `rest`, at a goal tagged `tag?`. -/
partial def walkSentence (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (tag? : Option GoalTag) : ValidateM (List Syntax) := do
    if s.isOfKind `Arta.proofPartAim then
      let first := s[1].getNumArgs != 0
      let parts ← if first then do
        let some obligation ← ProofParts.obligation? target s
          | abort s m!"this heading names no part of the obligation: no parts are declared"
        let blocks := s[1].getArgs
        let groups ← ProofParts.partition (blocks.map (·[0])) obligation.parts
        if blocks.size > 1 then
          let some a := ruleArgs? term ``Rule.asConjunction 4
            | abort s m!"a partitioned proof does not introduce its declared parts"
          let expected := Labels.conjunction (groups.map (ProofParts.groupType obligation.parts))
          compare s "parts" expected a[1]!
          compare s "introduction" (← ProofParts.groupedIntroduction obligation groups) a[2]!
          let conjunction ← target.next a[1]! fun written => do
            let some obligation ← ProofParts.obligation? written s | return none
            return some (Labels.conjunction (groups.map (ProofParts.groupType obligation.parts)))
          return ← withReader ({ · with headingParts? := some obligation.parts })
            (walkSentence (s.setArg 1 mkNullNode) rest a[3]! conjunction pending tag?)
        pure obligation.parts
      else
        let some parts := (← read).headingParts?
          | abort s m!"a proof heading occurs outside its partition"
        pure parts
      let indices ← ProofParts.select s[0] parts
      let stated := if first then target.recorded else ProofParts.groupType parts indices
      -- Record the resolved declaration context rather than trusting an emitted formula.
      withReader ({ · with headingParts? := some parts }) (recordSnapshot s[0] stated)
      if let some a := ruleArgs? term ``Rule.parts 4 then
        compare s "heading's parts" stated a[0]!
        let first ← target.next a[0]! (sideOf ``And true)
        let remaining ← withReader ({ · with headingParts? := some parts })
          (walk rest a[2]! first (pending + 1))
        return ← enter s a[3]! (some `this) fun _ body => do
          let later ← target.next a[1]! (sideOf ``And false)
          withReader ({ · with headingParts? := some parts }) (walk remaining body later pending)
      let some a := ruleArgs? term ``Rule.restate 4
        | abort s m!"a proof heading does not state the goal its block proves"
      compare s "heading's parts" stated a[0]!
      return ← withReader ({ · with headingParts? := some parts })
        (walk rest a[3]! (target.restated a[0]!) pending)
    -- A sentence `S` that a label or a number wraps begins the goal's text in its place.
    let tagged {α : Type} (k : ValidateM α) : ValidateM α :=
      withReader ({ · with goalTag? := tag? }) k
    -- `S, and call this h`: `S`, then its fact named, as `(h) S` names it.
    if let some (clause, stripped) := namedSentence? s then
      let name ← try namedHypothesis clause[4] catch e => abort clause e.toMessageData
      let closes := match ← useOf? term with
        | some (.closes ..) | some (.contradiction ..) => true
        | _ => false
      if closes then
        report clause m!"this names the fact the sentence leaves, but this sentence closes its goal"
        return ← tagged (walk (stripped :: rest) term target pending)
      let (bare, consequences) := splitChoiceConsequences stripped
      let following := consequences.toList.map fun c => (mkNode `Arta.choiceConsequence #[c] : Syntax)
      return ← tagged (walk (bare :: mkNode `Arta.displayName #[mkIdent name, bare] ::
        following ++ rest) term target pending)
    if productionKinds.contains s.getKind then
      return ← tagged (walk (s[0] :: rest) term target pending)
    let kind := s.getKind
    match kind with
    | `Arta.choiceConsequence =>
      let c := s[0]
      walkClaim c (consequenceChain c []) (consequenceWord c) #[] rest term target pending
    | ``Arta.generalSentence => walkGeneral s rest term target pending tag?
    | ``Arta.letSentence => walkLet s rest term target pending
    | ``Arta.defineSentence =>
      walkSentence (definitionMode s) rest term target pending tag?
    | ``Arta.defineTermSentence =>
      let stated := s[2]
      if beginsWith stated "=" then walkDefine s s[1] none stated[1] rest term target pending
      else match splitTrailingRelation stated[1] with
        | some (type, "=", value) => walkDefine s s[1] (some type) value rest term target pending
        | _ => abort s m!"`Define` names a term"
    | ``Arta.supposeSentence =>
      -- Several suppositions are as many sentences, each supposing one (`supposeOne`).
      if let some (pieces, _) := splitSentence? s then
        return ← walk (pieces.toList ++ rest) term target pending
      let p := supposedFormulaOf s
      let naming := supposedNamingOf s
      -- `, and the desired result holds for …`, checked where the supposition is made.
      let rest := match s[3].getOptional? with
        | some clause => mkNode `Arta.inductionClauseCheck #[clause] :: rest
        | none => rest
      if p.isIdent && p.getId == `not then
        if let some clause := naming.getOptional? then
          abort clause m!"`Suppose not` supposes the goal false, which names nothing"
        walkContrary s none rest term pending
      else if let some a ← (if naming.getOptional?.isNone then conditionOfText? s p term
          else pure none) then
        walkConditionAt s a none rest term target pending
      -- `Suppose` introduces only a hypothesis: `Suppose v ∈ S` for a new
      -- `v` is `Let v ∈ S`.
      else if p.getKind == `«term_∈_» && p[0].isIdent &&
          ((← getLCtx).findFromUserName? p[0].getId).isNone then
        abort s (freshSupposition p[0] p[2] (← getFileMap).source)
      else walkSuppose s p rest term target pending (name := ← suppositionName naming)
    | ``Arta.supposeContradiction => walkContrary s (some s[6]) rest term pending
    | ``Arta.converselySuppose =>
      if let some a ← conditionOfText? s s[3] term then
        return ← walkConditionAt s a none rest term target pending
      walkSuppose s s[3] rest term target pending
    | ``Arta.firstSuppose =>
      if let some a ← conditionOfText? s s[2] term then
        return ← walkConditionAt s a none rest term target pending
      let some a := ruleArgs? term ``Rule.iff 4
        | abort s m!"`First suppose` begins an \"if and only if\", but the proof applies no \
            `Rule.iff`:{indentExpr term}"
      compareText s s[2] "supposition" a[0]!
      let remaining ← enter s a[2]! (some `this) fun _ body => do
        walk rest body (← target.next a[1]! (sideOf ``Iff false)) (pending + 1)
      let other ← target.next (← mkArrow a[1]! a[0]!) fun written => do
        let some (first, second) := (← whnf written).iff? | return none
        return some (← mkArrow second first)
      withReader ({ · with goalTag? := some .otherDirection }) (walk remaining a[3]! other pending)
    | ``Arta.takeSentence => walkTake s rest term target pending
    | ``Arta.weShow => walkRestate s s[s.getNumArgs - 1]! rest term target pending
    | ``Arta.remainsSentence =>
      -- The goals of the part or direction being proved: `pending` counts the later ones,
      -- which it does not speak of. A conjunct already known leaves the other.
      if let some a := ruleArgs? term ``Rule.remainsRight 4 then
        walk rest a[3]! (← statedGoal s s[5] "goal" a[1]! target) pending
      else if let some a := ruleArgs? term ``Rule.remainsLeft 4 then
        walk rest a[3]! (← statedGoal s s[5] "goal" a[0]! target) pending
      else walkRestate s s[5] rest term target pending
    | ``Arta.completesSentence =>
      report s m!"this sentence says the proof is complete, but a goal remains"
      walk rest term target pending
    | ``Arta.weClaim =>
      let some a := ruleArgs? term ``Rule.note 4
        | abort s m!"`We claim` adds a claim, but the proof applies no `Rule.note`:\
            {indentExpr term}"
      let claim ← statedGoal s s[3] "claim" a[0]! target
      let sentences := Blocks.sentencesOf s[5]
      -- Beside the claim's block, the goal its claim continues, and the walk's others.
      let left ← withReader ({ · with propertyDefinition? := none }) <| besideBlock (pending + 1) <|
        withWalkedBlock (← Blocks.blockSite? .claim s s[5]) sentences claim <|
          walk sentences a[2]! claim 0
      if let s' :: _ := left then report s' m!"the claim's block continues past its proof"
      enter s a[3]! (some `this) (unused? := some unusedClaim) fun _ body => walk rest body target pending
    | ``Arta.sufficesSentence =>
      let some a := ruleArgs? term ``Rule.suffices 4
        | abort s m!"`It suffices to show` reduces the goal, but the proof applies no \
            `Rule.suffices`:{indentExpr term}"
      let claim ← statedGoal s s[5] "claim" a[0]! target
      reportUnusedCitation s a[2]! (← Numbering.resolveCitations (citedTerms s[6]))
      walk rest a[3]! claim pending
    | ``Arta.substitutionSentence =>
      walkSubstitution s (substitutionPairs s).toList rest term target pending
    | ``Arta.wordPartSentence =>
      walkPart s s[0] (s[1] :: rest) term target pending (GoalTag.expectedPart tag?)
    | ``Arta.partSentence =>
      if !isPartLabelIn (← getEnv) s[1] && s[3].getNumArgs != 0 then
        -- `(hlen) S`: the sentence, then its fact named, as a numbered display's.
        let closes := match ← useOf? term with
          | some (.closes ..) | some (.contradiction ..) => true
          | _ => false
        if closes then
          report s[1] m!"a label names the fact its sentence leaves, but this sentence closes \
            its goal"
          return ← tagged (walk (s[3][0] :: rest) term target pending)
        return ← tagged (walk (s[3][0] :: mkNode `Arta.displayName #[s[1], s[3][0]] :: rest)
          term target pending)
      -- The part's first sentence, if on the label's line, comes first.
      walkPart s s[1] ((if s[3].getNumArgs == 0 then [] else [s[3][0]]) ++ rest) term target
        pending (GoalTag.expectedPart tag?)
    | ``Arta.toSentence =>
      let rest := s[3] :: rest
      match aimOf (← getEnv) s[1] with
      | .goal p => walkAim s p rest term target pending
      | .condition label =>
        if let some named ← condition? s label then compare label "goal" named target
        -- The implication open, if this goal is its own, now has its conclusion named.
        withReader (fun scope => { scope with
            implication? := scope.implication?.map ({ · with named := true }) })
          (walk rest term target pending)
      | .part label => walkPart s label rest term target pending (GoalTag.expectedPart tag?)
      | .uniqueness =>
        -- The goal `Take` left for the uniqueness of its witness (`Rule.takeUnique`).
        unless tag? == some .uniqueness && (← namedPremiseMatches s[1] target) do
          report s[1] m!"the text proves uniqueness, but the goal is not that a witness is the \
            only one"
        walk rest term target pending
      | .otherDirection =>
        -- The second direction of an "if and only if"; or, for an equation, a block whose proof
        -- closes, then a fact.
        if tag? == some .otherDirection && (← namedPremiseMatches s[1] target) then walk rest term target pending
        else if (← PremiseNames.remainingPremise?
            (PremiseNames.declarations (← getEnv) (atomsOf s[1][0][1])) target).isSome then
          walkOtherDirection s rest term target pending
        else
          report s[1] m!"the text proves the other direction, but the goal is neither the second \
            direction of an \"if and only if\" nor an equation of which a fact states one \
            direction"
          walk rest term target pending
      | .premise _ => walkOtherDirection s rest term target pending
      | .undeclared words => abort s[1] m!"no introduction rule declares the premise name `{words}`"
      | _ => walk rest term target pending
    | ``Arta.remarkSentence =>
      -- An aside adds its fact and closes nothing, neither the goal nor an implication.
      if let some rule := term.consumeMData.getAppFn.constName? then
        if [``Rule.closes, ``Rule.closesWith, ``Rule.closesSymm, ``Rule.contradiction,
            ``Rule.implied].contains rule then
          report s m!"a remark is an aside, but the proof closes a goal with it"
      walk (s[2] :: rest) term target pending
    | ``Arta.inductionSentence =>
      walkStructural s s[4] s[7] rest term target pending
        (principle? := if s[6].getNumArgs != 0 then some s[6][1] else none)
        (further := furtherTargetsOf s)
    | ``Arta.sizeInductionSentence =>
      walkInduction s (← liftMacroM (sizeInducted s)) s[10] rest term target pending
    | ``Arta.casesSentence =>
      if (ruleArgs? term ``Rule.disjunctionCases 4).isSome then
        walkDisjunction s none rest term target pending
      else if (ruleArgs? term ``Rule.inversion 4).isSome then
        walkInversion s rest term target pending (inverted := s[5])
      else
        walkStructural (induction := false) s s[5] mkNullNode rest term target pending
          (principle? := if s[6].getNumArgs != 0 then some s[6][1] else none)
    | ``Arta.unfoldingCasesSentence =>
      let some a ← openingArgs? s term ``Rule.unfolding 2
        | abort s m!"the text unfolds definitions, but the proof applies no `Rule.unfolding`:\
            {indentExpr term}"
      -- The definitions the text names unfold where it says, found so again here: an
      -- unfolding by definitional equations leaves no trace in the proof.
      let pending? ← IO.mkRef (none : Option CaseUnfolding)
      let replay? ← IO.mkRef (none : Option CaseUnfolding)
      -- What the unfolding restates by proofs, found where the definitions' equations are made.
      let restatements? ← IO.mkRef (#[] : Array (Name × Expr))
      let unfolds : TermElabM Unit := withoutModifyingState do
        let g ← mkFreshExprMVar a[0]!
        discard <| Tactic.run g.mvarId! do
          let replay ← definitionalUnfolding (unfoldedNames s) (unfoldLocations? s)
          replay?.set (some replay)
          restatements?.set (← Tactic.withMainContext (restatementsOf replay))
          pending?.set (← unfoldDefinitions (unfoldedNames s) (unfoldLocations? s))
      try unfolds catch e => report s e.toMessageData
      -- An unfolding left to each case is made again there, where the case analysis checks
      -- what it omits; one made before the cases, definitionally, is made again here, so that
      -- the hypotheses read as the elaborator left them.
      let caseUnfolding? ← pending?.get
      let before ← if caseUnfolding?.isSome then pure none else replay?.get
      let unfolded (recorded : Expr) : ValidateM Goal := target.next recorded fun written => do
        let some unfolding := before | return some written
        return ((← unfolding.unfold written).map (·.1)).getD written
      let restatements ← restatements?.get
      let outer ← getLCtx
      let found ← withRetainedNumbering <|
          underApplication { outer } (·.isAppOfArity ``Rule.unfolded 2) a[1]! fun way e => do
        -- A hypothesis restated by a proof is bound on the way, under its name, and the one it
        -- restates is gone, as the elaborator cleared it (`bindRestatements`).
        checkRestatements s outer restatements
        let lctx ← restatedBefore outer (← getLCtx) e.appFn!.appArg!
        withLCtx lctx (instancesIn lctx (← getLocalInstances)) <|
          withReader ({ · with caseUnfolding? }) <| withUnfolded? before (beforeCases := true) <| alongWay way do
            walk (unfoldedCases s :: rest) e.appArg! (← unfolded e.appFn!.appArg!) pending
      let some remaining := found
        | abort s m!"the unfolding leaves no goal marked `Rule.unfolded`"
      return remaining
    | ``Arta.enumeratedCases =>
      -- The text says which kind of split a list is, not the proof: a list by `Classical.em p` has
      -- a pair's proof but for the `if`s its cases leave as they were.
      walkDisjunction s (some (listedCases s)) rest term target pending
        (ofProposition := ← splitsProposition s)
    | ``Arta.inversionSentence => walkInversion s rest term target pending
    | ``Arta.computationSentence => walkComputation s rest term target pending
    | ``Arta.simultaneousInduction => walkSimultaneous s rest term target pending
    | ``Arta.caseSentence =>
      abort s m!"the text begins a case, but no induction precedes it"
    | ``Arta.strongInductionSentence => walkInduction s s[5] s[6] rest term target pending
    | ``Arta.statedMotive => walkStatedMotive s rest term target pending
    | ``Arta.processSentence =>
      abort s m!"Axler's process is no longer a form of ArtaReader: the text states the induction's \
        motive, `We use induction on k, proving P for k = 1, …, m`"
    | ``Arta.numberedDisplay =>
      -- The sentence, then the fact it leaves named by the display's number. A sentence that
      -- closes its goal leaves no fact, and the number would name one of the next goal.
      let closes := match ← useOf? term with
        | some (.closes ..) | some (.contradiction ..) => true
        | _ => false
      if closes then
        report s[1] m!"a display number names the fact its sentence leaves, but this sentence \
          closes its goal"
        return ← tagged (walk (s[3] :: rest) term target pending)
      tagged (walk (s[3] :: mkNode `Arta.displayName #[s[1], s[3]] :: rest) term target pending)
    | `Arta.inductionClauseCheck =>
      checkInductionClause s[0]
      walk rest term target pending
    | `Arta.displayName =>
      let some a := ruleArgs? term ``Rule.note 4
        | abort s m!"the text numbers a display, but the proof does not name its fact"
      -- The fact the sentence leaves, the latest of the context, as the elaborator's `nameFact`
      -- names it.
      match (← getLCtx).lastDecl with
      | some fact =>
        if !(← isProp fact.type) then report s[0] m!"the labeled sentence leaves no fact"
        else unless a[2]!.consumeMData == fact.toExpr do
          report s[0] m!"a label names the fact its sentence leaves, but the proof names\
            {indentExpr a[2]!}"
      | none => report s[0] m!"the labeled sentence leaves no fact"
      let name := if s[0].isIdent then s[0].getId
        else .mkSimple ((s[0].isLit? scientificLitKind).getD "")
      -- A block the sentence opens is named so too, as `As in (A)` names it.
      labelWalked s[1] name
      -- A label names a fact, and asks no more of it than the fact's sentence does: a
      -- supposition or the property of a definition need not be used, labeled or not.
      let supposition := statementSuppositions.contains (s[1]?.map (·.getKind) |>.getD .anonymous)
      let definition := s[1]?.map (·.getKind) == some ``Arta.defineSentence
      enter s[1] a[3]! (some name)
          (unused? := if supposition || definition then none else some unusedClaim)
        fun _ body => walk rest body target pending
    | ``Arta.desiredFollows =>
      walkDesired s (desiredCitations s) (justificationTerm s[5]) rest term pending
    | ``Arta.eachCaseSentence =>
      abort s m!"the text speaks of the cases, but no case analysis precedes it"
    | ``Arta.stepSentence =>
      abort s m!"a step of a process is no longer a form of ArtaReader: the stated motive's cases are \
        `Case a` and `Case j + 1`"
    | ``Arta.supposeCondition => walkCondition s rest term target pending
    | ``Arta.completesImplication => walkCompletesImplication s rest term target pending
    | ``Arta.implicationsShown =>
      abort s m!"the text says the implications are shown, but the proof has not yet proved \
        the equivalence"
    | ``Arta.ifSentence | ``Arta.ifBinding =>
      walkClaim s s[4] .note #[] rest term target pending
        (some (.ofIf (← readOrAbort (ifBindingOf s))))
    | ``Arta.chooseSentence | ``Arta.existSentence => walkChoose s rest term target pending
    | ``Arta.wlogSentence => walkWlog s rest term target pending
    | ``Arta.operationSentence => walkOperation s rest term target pending
    | ``Arta.defineBySentence => walkDefineBy s rest term target pending
    | ``Arta.eachDefine | ``Arta.defineApplied => walkEachDefine s rest term target pending
    | ``Arta.eachChoose => walkEachChoose s rest term target pending
    | ``Arta.definePropertiesSentence => walkDefineProperties s rest term target pending
    | ``Arta.definePropertiesBlock => walkDefineProperties s rest term target pending
    | ``Arta.contradictsSentence =>
      -- What it cites, resolved as `By` resolves it, as the elaborator does.
      let cited ← (finalListItems s[2][0] s[2][1].getArgs).mapM fun item => do
        if item.getKind == ``definitionOf then return (← resolvedReason? item).getD item[3]
        return item
      walkContradicts s rest term pending (contradicted := cited)
    | ``Arta.isContradiction => walkContradicts s rest term pending (contradicted := #[])
    | ``Arta.similarlySentence => walkSimilarly s rest term target pending
    | _ => abort s m!"this is not an ArtaReader sentence, so its correspondence cannot be checked"

/-- The general sentence `s` (`Arta.generalSentence`): its reasons read from the syntax
(`walkReasons`), then its move: the claim, `If p, then q`, a choice and a reduction here, any
other by its registered walker (`@[move_walker]`). A move without one takes no reason, and is
walked as it would be alone, at the goal's tag. -/
partial def walkGeneral (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (tag? : Option GoalTag) : ValidateM (List Syntax) := do
  let parts := generalParts s
  let move := parts.move
  if move.getKind == choiceKind then abort s m!"this sentence reads two ways"
  let reasons ← walkReasons s parts.reasons
  if reasons.proof?.isSome && move.getKind != ``Arta.claimMove then
    abort s m!"a derived operation reason before this move is not read"
  match move.getKind with
  | ``Arta.claimMove => walkClaimMove s move reasons rest term target pending
  | ``Arta.ifSentence | ``Arta.ifBinding =>
    let opening ← readOrAbort (ifBindingOf move)
    match reasons.known? with
    | none =>
      walkClaim s move[4] reasons.word (← reasons.resolvedOrigins) rest term target pending
        (some (.ofIf opening))
    | some (p, known) =>
      unless reasons.words.isEmpty && reasons.cited.isEmpty do
        abort known m!"a claim after a reason presented as known takes no other reason"
      let word := becauseWord known
      walkReasoned s move[4] (fun reason reasonProof => do
          compareText s p "reason" reason
          checkKnownReason s word reason reasonProof)
        (fun reason => m!"{word} gives{indentExpr reason}\nas the reason for the claim, but the \
          justification does not use it")
        rest term target pending (opening? := opening)
  | ``Arta.existSentence | ``Arta.choiceMove =>
    walkExistMove s move reasons rest term target pending
  | ``Arta.defineBySentence | ``Arta.defineByMove =>
    match reasons.known? with
    | none => walkDefineBy move rest term target pending reasons
    | some (p, known) =>
      let word := becauseWord known
      walkBecause s term (fun reason reasonProof => do
          compareText s p "reason" reason
          checkKnownReason s word reason reasonProof)
        fun r reasonProof body => do
          if let some a := ruleArgs? body ``Rule.defineBy 6 then
            unless ← usesReason a[3]! r reasonProof do
              report s m!"the text gives{indentExpr r.type}\nas the reason, but the proof of what \
                building the value requires does not use it"
          withoutReason r.fvarId body do
            walkDefineBy move rest body target pending { reasons with known? := none }
  | ``Arta.wlogSentence =>
    if reasons.known?.isSome then
      abort s m!"a reason presented as known before `Without loss of generality` is not read"
    walkWlog move rest term target pending reasons
  | ``Arta.sufficesSentence => walkSufficesMove s move reasons rest term target pending
  | ``Arta.supposeSentence =>
    -- After a lead alone, the supposition is what it is alone: a lead asserts nothing (G5).
    if reasons.isEmpty then return ← walkSentence move rest term target pending none
    -- A case supposition: its obligation, the other case, meeting the reasons.
    unless marksCase move do
      abort s m!"a reason says what the proof of a step uses, but this sentence's move takes \
        none"
    let fact? ← lastFact
    let recent ← recentFacts
    let cited ← Numbering.resolveCitations (← reasons.resolved)
    -- The case at `term`, its obligation meeting the reasons, and `also`.
    let walkCase (term : Expr) (also : Expr → ValidateM Unit) : ValidateM (List Syntax) := do
      let some a := ruleArgs? term ``Rule.cases 4
        | abort s m!"the text supposes a case, but the proof applies no `Rule.cases`:\
            {indentExpr term}"
      for reason in cited do
        unless ← usesCitation a[2]! #[reason] (justificationsIn s) do
          report s m!"the justification does not use {reason}, which the sentence cites"
      reportWords reasons.words fact? recent (!cited.isEmpty) (← mkArrow (mkNot a[0]!) a[1]!) a[2]!
      also a[2]!
      walkSentence move rest term target pending none
    match reasons.known? with
    | none => walkCase term fun _ => pure ()
    | some (p, known) =>
      -- `Because r, now suppose p := j`: `Rule.because`, then the case, whose other case uses `r`.
      let word := becauseWord known
      walkBecause s term (fun reason reasonProof => do
          compareText s p "reason" reason
          checkKnownReason s word reason reasonProof)
        fun r reasonProof body => withoutReason r.fvarId body do
          walkCase body fun other => do
            unless ← usesReason other r reasonProof do
              report s m!"the text gives{indentExpr r.type}\nas the reason, but the justification \
                of the other case does not use it"
  | kind =>
    match moveWalkerAttribute.getValues (← getEnv) kind with
    | w :: _ => w move reasons rest term target pending
    | [] =>
      unless reasons.isEmpty do
        abort s m!"a reason says what the proof of a step uses, but this sentence's move takes \
          none"
      walkSentence move rest term target pending tag?

/-- The claim as a move after reasons: its word, what the reasons cite as the claim's hints
(`walkClaim`), or, after `Because p`, the claim from the reason (`walkReasoned`). -/
partial def walkClaimMove (s move : Syntax) (reasons : WalkReasons) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let chain := move[0]
  if let some (fact, proof, name, hidden, ref) := reasons.proof? then
    unless reasons.words.isEmpty && reasons.cited.isEmpty && reasons.known?.isNone do
      abort ref m!"a claim after an operation takes no other reason"
    return ← walkReasoned s chain (hidden := hidden) (fun reason reasonProof => do
        if ← withReducible (isDefEq fact reason) then
          unless ← isDefEq proof reasonProof do
            report s m!"the proof does not derive its reason by the operation the text states"
        else compare s "fact the operation gives" fact reason)
      (fun reason => m!"the operation gives{indentExpr reason}\nbut the justification of the claim does not use it")
      rest term target pending (reasonName := name)
  if let some (p, known) := reasons.known? then
    unless reasons.words.isEmpty && reasons.cited.isEmpty do
      abort known m!"a claim after a reason presented as known takes no other reason"
    let word := becauseWord known
    return ← walkReasoned s chain (fun reason reasonProof => do
        compareText s p "reason" reason
        checkKnownReason s word reason reasonProof)
      (fun reason => m!"{word} gives{indentExpr reason}\nas the reason for the claim, but the \
        justification does not use it")
      rest term target pending
  walkClaim s chain reasons.word (← reasons.resolvedOrigins) rest term target pending

/-- A choice as a move after reasons (`walkChooseWith`): what they cite used by the existence
proof, each word checked of it, after `Because p` the reason. -/
partial def walkExistMove (s move : Syntax) (reasons : WalkReasons) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let cited ← Numbering.resolveCitations (← reasons.resolved)
  let fact? ← lastFact
  let recent ← recentFacts
  match reasons.known? with
  | none =>
    walkChooseWith move move[1] move[4] (citedTerms move[6])
      ((move[8].getArgs.toList.map fun c => (mkNode `Arta.choiceConsequence #[c] : Syntax)) ++ rest) term target pending
      (reasons := cited) (words := reasons.words) (facts := (fact?, recent))
  | some (p, known) =>
    walkBecause s term (fun reason reasonProof => do
        compareText s p "reason" reason
        checkKnownReason s (becauseWord known) reason reasonProof)
      fun r reasonProof body =>
        walkChooseWith move move[1] move[4] (citedTerms move[6])
          ((move[8].getArgs.toList.map fun c => (mkNode `Arta.choiceConsequence #[c] : Syntax)) ++ rest) body target pending
          (reason? := some (r, reasonProof)) (reasons := cited) (words := reasons.words)
          (facts := (fact?, recent))

/-- A reduction as a move after reasons: `Rule.suffices`, the claim the text's, its obligation's
proof using what the reasons cite and the reason presented as known, each word checked of it. -/
partial def walkSufficesMove (s move : Syntax) (reasons : WalkReasons) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  if let some reason := singleByReason? reasons.refs then
    if [some "definition", some "extensionality"].contains (keywordOf reason) &&
        (citedTerms move[6]).isEmpty then
      let some a := ruleArgs? term ``Rule.suffices 4
        | abort s m!"the text reduces the goal, but the proof applies no `Rule.suffices`:{indentExpr term}"
      let claim ← statedGoal s move[5] "claim" a[0]! target
      let by_ ← backwardOf reason
      let found : TermElabM Unit := withoutModifyingState do
        discard <| backwardReduction s by_ a[0]! target
      try found
      catch e => report s m!"the claim is not what the step reduces the goal to: {e.toMessageData}"
      return ← walk rest a[3]! claim pending
  let cited ← Numbering.resolveCitations (← reasons.resolved)
  let fact? ← lastFact
  let recent ← recentFacts
  let reduce (term : Expr) (reason? : Option (LocalDecl × Expr)) : ValidateM (List Syntax) := do
    let some a := ruleArgs? term ``Rule.suffices 4
      | abort s m!"`It suffices to show` reduces the goal, but the proof applies no \
          `Rule.suffices`:{indentExpr term}"
    let claim ← statedGoal s move[5] "claim" a[0]! target
    reportUnusedCitation move a[2]! (← Numbering.resolveCitations (citedTerms move[6]))
    for reason in cited do
      unless ← usesCitation a[2]! #[reason] (justificationsIn s) do
        report s m!"the justification does not use {reason}, which the sentence cites"
    reportWords reasons.words fact? recent (!cited.isEmpty) (← mkArrow a[0]! target) a[2]!
    if let some (r, reasonProof) := reason? then
      unless ← usesReason a[2]! r reasonProof do
        report s m!"the text gives{indentExpr r.type}\nas the reason, but the justification of the \
          reduction does not use it"
      return ← withoutReason r.fvarId a[3]! (walk rest a[3]! claim pending)
    walk rest a[3]! claim pending
  match reasons.known? with
  | none => reduce term none
  | some (p, known) =>
    walkBecause s term (fun reason reasonProof => do
        compareText s p "reason" reason
        checkKnownReason s (becauseWord known) reason reasonProof)
      fun r reasonProof body => reduce body (some (r, reasonProof))

/-- That `falsity`, a proof of `False`, uses each of `contradicted`, what the text says a fact
contradicts. -/
partial def checkContradicted (s : Syntax) (falsity : Expr) (contradicted : Array Syntax) :
    ValidateM Unit := do
  for c in ← Numbering.resolveCitations contradicted do
    unless ← usesCitation falsity #[c] do
      report s m!"the contradiction does not involve {c}, which the text says the fact \
        contradicts"

/-- That `absurd`, the contradiction `φ → False` a claim `φ` ends in, uses the claim and each of
`contradicted`, what the text says it contradicts: `, a contradiction`, `, which contradicts X`. -/
partial def checkAbsurd (s : Syntax) (absurd : Expr) (contradicted : Array Syntax) :
    ValidateM Unit :=
  enter s absurd (some `this) fun this falsity => do
    -- A contradiction the text's check did not find was reported there, and admitted.
    unless falsity.hasSyntheticSorry do
      unless ← usesFact falsity #[← this.fvarId!.getDecl] do
        report s m!"`a contradiction`, but the contradiction does not involve the claim"
      checkContradicted s falsity contradicted

/-- `This contradicts X`: `Rule.contradiction` of the latest fact (`lastFact`), whose contradiction
uses it and each `X`. -/
partial def walkContradicts (s : Syntax) (rest : List Syntax) (term : Expr) (pending : Nat)
    (contradicted : Array Syntax := contradictedTerms s[2]) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.contradiction 4
    | abort s m!"the text says the latest fact contradicts another, but the proof applies no \
        `Rule.contradiction`:{indentExpr term}"
  let some fact ← lastFact
    | abort s m!"`This contradicts`, but no fact precedes it"
  unless a[2]!.consumeMData == fact.toExpr do
    report s m!"the text says the latest fact contradicts another, but the proof's \
      contradiction is of{indentExpr a[2]!}"
  enter s a[3]! (some `this) fun this falsity => do
    -- A contradiction the text's check did not find was reported there, and admitted.
    unless falsity.hasSyntheticSorry do
      unless ← usesFact falsity #[← this.fvarId!.getDecl] do
        report s m!"the contradiction does not involve the latest fact"
      checkContradicted s falsity contradicted
  afterClose rest pending

/-- `Similarly, q` (also `By symmetry`, `As in (A)`, `By the argument for 6.3`): a claim whose
proof replays the block the sentence names, found again here as the elaborator found it
(`Blocks.find?`). The claim must be what the replay concludes; the replay is checked by
`walkReplay`; and the claim is used as its ending says. -/
partial def walkSimilarly (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) := do
  let (reference, exchange) := replayReference s[0]
  let blocks ← (← read).blocks.get
  let some pos := s.getPos? | abort s m!"a replay is read from the source"
  let some i ← Blocks.find? (blocks.map (·.site)) (← read).opened reference pos
    | abort s m!"the text replays a block, but none that it names precedes it"
  let block := blocks[i]!
  let ending := endingOf s[3]
  let (term, target, concluded) ← enterImplied s s[2] ending term target pending
  let some use ← useOf? term
    | abort s m!"the text states a claim here, but the proof applies no claim rule:\
        {indentExpr term}"
  let (claim, proof) := use.claimAndProof
  compareText s s[2] "claim" claim
  unless ← isDefEq (← inferType proof) claim do
    report s m!"the replay concludes{indentExpr (← inferType proof)}\nwhich is not the claim\
      {indentExpr claim}"
  walkReplay s block exchange (← getLCtx) proof #[] #[]
  checkClaimsEnding s [] none ending use target pending concluded
  walkPastClaim s ending use [] rest target pending

/-- The proof of a replay of `block` for the sentence `s`, from `e` on, inside the `lets` it has
entered: each `let` names a variable of the block, and there is one at least, or the
substitution would change nothing; each image the text states is the value of its variable's
`let` (`checkStatedImage`); inside them `Rule.similarly` records the replayed proof,
against which the block's sentences are walked again, so that the replay corresponds when the
substituted text does. With `exchange`, the `let`s exchange variables, as the variables' names
denote them `outside`. `replaced` pairs the block's variables with those of the `let`s. The walk's record of
blocks is kept as it was. -/
partial def walkReplay (s : Syntax) (block : WalkedBlock) (exchange : Bool)
    (outside : LocalContext) (e : Expr) (lets : Array (Name × Expr × Bool)) (replaced : Array (Expr × Expr)) :
    ValidateM Unit := do
  match e.consumeMData with
  | .letE n type value body _ =>
    let replaced? := block.lctx.findFromUserName? n
    unless replaced?.isSome do
      report s m!"the replay binds `{n}`, which names no variable of the block it replays"
    let ofVariable := !(← isProp type)
    withLetDecl n type value (kind := .implDetail) fun x => do
      -- The certificate numbers what a replay binds, as it numbers what the text does.
      let numbered := (← numberedVariables).push x.fvarId!
      withReader ({ · with numberedPrefix := numbered }) <|
        walkReplay s block exchange outside (body.instantiate1 x) (lets.push (n, value, ofVariable))
          (replaced ++ replaced?.toArray.map (·.toExpr, x))
  | e =>
    let some a := ruleArgs? e ``Rule.similarly 2
      | report s m!"the text replays a block, but the proof applies no `Rule.similarly`:\
          {indentExpr e}"
    -- The substitution binds each variable it changes, so that one binding none changes nothing.
    if lets.isEmpty then
      report s m!"the replay changes nothing: every variable of the block it replays keeps its \
        value, so that the sentence repeats the block's conclusion"
    if exchange then
      if let some (n, value) := unexchanged? outside lets then
        report s m!"`By symmetry` exchanges variables, but the replay takes {n} to\
          {indentExpr value}\nwhich it does not take back to {n}"
    -- The substitution the text states is the one the `let`s make.
    for (name, image) in statedSubstitution s[1] do checkStatedImage block outside lets name image
    recordReplay block outside
    let saved ← (← read).blocks.get
    -- The text says of the block's variables what it said there, and of one that replaces another its type.
    let (xs, ys) := replaced.unzip
    let kept := block.said.foldl (init := (← read).said) fun said x said' =>
      if said.contains x then said else said.insert x said'
    let stated := (statedSubstitution s[1]).map (·.1.getId)
    let said ← replaced.foldlM (init := kept) fun said (x, y) => do
      let some { type?, .. } := block.said.get? x.fvarId! | return said
      let type? ← type?.mapM fun type => return (← withoutReplaced block.said block.lctx type).replaceFVars xs ys
      -- What the text does not say that it replaces, only the proof replaces.
      let recorded? ← if stated.contains (← y.fvarId!.getUserName) then pure none else y.fvarId!.getValue?
      return said.insert y.fvarId! { type?, recorded? }
    -- A sentence introduced each name before the block, and no case has taken the name since; or the substitution that
    -- the text states introduces it here.
    let { introduced := here, .. } ← read
    let before := block.introduced.filter fun name x => here.find? name == some x
    let introduced ← ys.foldlM (init := before) fun introduced y => do
      let name ← y.fvarId!.getUserName
      return if stated.contains name then introduced.insert name y.fvarId! else introduced.filter fun other _ => other != name
    let goal := Goal.of a[0]! (block.goal.written?.map (·.replaceFVars xs ys))
    let left ← try
        withReader (fun scope =>
            { scope with opened := scope.opened.push block.site, replayed := true, said, introduced }) <|
          walk block.sentences a[1]! goal 0
      finally (← read).blocks.set saved
    if let s' :: _ := left then report s' m!"the replayed block continues past its proof"

/-- A part of a result, the sentence `s` labeling it `label`, which must be the part `expected`,
as the elaborator's `beginPart` requires: `Rule.parts`, the part's sentences first, then the
rest, from the next part, at a goal so tagged; or the last part, which the proof does not split.
The part is a block, open while its sentences are walked, which completes where the next part's
label begins. -/
partial def walkPart (s label : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (expected : Char) : ValidateM (List Syntax) := do
  -- A label the statement declares names its item, by its letter; any other is a letter.
  let letter ← match Labels.letterIn (← getEnv) label with
    | .ok letter => pure letter
    | .error _ => abort label m!"a part is labeled by a letter, as `(a)`"
  unless letter == expected do
    report label m!"this is part ({expected}) of the result, but the text labels it ({letter})"
  -- A structure of propositions proved as the conjunction of its fields, from its first part.
  if let some a := ruleArgs? term ``Rule.asConjunction 4 then
    unless letter == 'a' do
      report label m!"the proof proves a structure as the conjunction of its fields from part \
        ({letter}), but only its first part, (a), begins it"
    let conjunction ← target.next a[1]! fun written =>
      return (← structureAsConjunction? written).map (·.1)
    return ← walkPart s label rest a[3]! conjunction pending expected
  let site? ← Blocks.partSite? s (.mkSimple (toString letter)) (rest.head? >>= (·.getPos?))
  let opened {α : Type} (k : ValidateM α) : ValidateM α :=
    match site? with
    | some site => withReader (fun scope => { scope with opened := scope.opened.push site }) k
    | none => k
  match ruleArgs? term ``Rule.parts 4 with
  | some a =>
    let first ← target.next a[0]! (sideOf ``And true)
    let remaining ← opened (walk rest a[2]! first (pending + 1))
    if let (some site, some next) := (site?, remaining.head? >>= (·.getPos?)) then
      let stop := (Blocks.lineOpening (← getFileMap) next).1
      recordBlock { site with stop } (rest.take (rest.length - remaining.length)) first
    -- The rest has the part, as `part_a`, which its text may cite, and begins with the part
    -- after this one, whatever the text labeled this one.
    let next := Char.ofNat (expected.toNat + 1)
    enter .missing a[3]! (some (partTag expected)) fun _ body => do
      let later ← target.next a[1]! (sideOf ``And false)
      withReader ({ · with goalTag? := some (.part next) }) (walk remaining body later pending)
  | none => opened (walk rest term target pending)

/-- Check a claim under `binding?`, whose text ends `written`, and its proof (`withinBinding`): `checkStated`, on what
the text states under the binding and the proof of that. Where a contradiction ends it (`endsWithinBinding`), the
contradiction must use it and each `X` it names. Returns the names that the binding binds. -/
partial def checkWithinBinding (s : Syntax) (binding? : Option Binding) (written : Option (Syntax × Ending))
    (claim proof : Expr) (checkStated : Array Expr → Expr → Expr → ValidateM Unit) : ValidateM (Array Name) :=
  withinBinding s binding? claim proof fun xs conclusion body => do
    unless endsWithinBinding binding? written do return ← checkStated xs conclusion body
    let some a := ruleArgs? body ``Rule.contradiction 4
      | report s m!"the text ends its conclusion in a contradiction, but the proof records none \
          under the hypothesis"
    -- A contradiction proves anything, but the text says here only that the hypothesis fails.
    unless conclusion.consumeMData.isConstOf ``False do
      report s m!"the text ends its conclusion in a contradiction, but the proof concludes from the \
        hypothesis{indentExpr conclusion}"
    checkStated xs a[0]! a[2]!
    checkAbsurd s a[3]! (written.map (endingContradicts ·.1) |>.getD #[])

/-- The text after a claim, which the proof uses as `use` and the text ends `written`: its `consequences`, which hold
under `enclosing?`, then `rest`. -/
partial def walkPastClaim (s : Syntax) (written : Option (Syntax × Ending)) (use : Use)
    (consequences rest : List Syntax) (target : Goal) (pending : Nat) (enclosing? : Option Enclosing := none) :
    ValidateM (List Syntax) := do
  match use with
  | .note _ _ restFn =>
    enter s restFn (some `this) (unused? := some unusedClaim) fun _ body => match consequences with
      | [] => walk rest body target pending
      | c :: more =>
        walkClaim c (consequenceChain c more) (consequenceWord c) #[] rest body target pending enclosing?
  | .closes .. => afterClose rest pending
  | .contradiction _ _ absurd =>
    checkAbsurd s absurd (written.map (endingContradicts ·.1) |>.getD #[])
    afterClose rest pending

/-- Enter the implication between conditions that a claim concludes (`Rule.implied`), where the proof records one:
the text has to name it in the claim's `ending`, or be it, as `stated`, the last formula of the claim. Every walker of
a claim calls this before it reads how the proof uses the claim. Returns the proof and the goal from there, and whether
an implication was entered. -/
partial def enterImplied (s stated : Syntax) (ending : Option (Syntax × Ending)) (term : Expr)
    (target : Goal) (pending : Nat) : ValidateM (Expr × Goal × Bool) := do
  let isIt := stated.getKind == ``Arta.labelImplies
  if let some a := ruleArgs? term ``Rule.implied 5 then
    let named? := match ending with
      | some (ref, .implies) => (implicationIn? ref).map fun i => (i[0], i[2])
      | _ => if isIt then some (stated[0], stated[2]) else none
    let some (aStx, bStx) := named?
      | abort s m!"the proof concludes an implication between conditions here, but the text \
          does not say so"
    checkImplied s aStx bStx a[1]! a[2]! pending
    return (a[4]!, target.restated a[3]!, true)
  -- "(a) implies (b)", within the implication open from (a), concludes it.
  if isIt then
    if let some { supposed, .. } := (← read).implication? then
      if let some (_, conditions) := (← read).conditions? then
        if (← Labels.labelIndex stated[0] conditions.size) == supposed then
          report s m!"the text concludes an implication between conditions, but the proof \
            records none here"
  return (term, target, false)

/-- A claim sentence: its links, its word's assertion, and how the proof uses the claim. The claim
holds under a binding (`bindingUnder`): its range, or that of `enclosing?`, the `If` before it or the
claim that it is a consequence of. -/
partial def walkClaim (s chain : Syntax) (word : Word) (hints : Array CitationOrigin)
    (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (enclosing? : Option Enclosing := none) : ValidateM (List Syntax) := do
  let binding? ← readOrAbort (bindingUnder enclosing? chain)
  let links ← textLinks chain
  let last := links.back!
  let ending := last.ending
  let (term, target, concluded) ← enterImplied s last.term ending term target pending
  let fact? ← lastFact
  let recent ← recentFacts
  let some use ← useOf? term
    | abort s m!"the text states a claim here, but the proof applies no claim rule:\
        {indentExpr term}"
  let checkBody (claim proof : Expr) : ValidateM Unit := do
    if (← read).propertyDefinition?.isSome && links.size == 1 then
      let link := links[0]!
      let cited ← Numbering.resolveCitations link.cited
      let some expected ← stated s link.term | return
      checkConstruction s expected (← inferType proof) proof link.justification? cited .default
    checkChain chain proof claim target (word == .clearly)
    let cites := links.any (!·.cited.isEmpty) || !hints.isEmpty
    if let some failure ← wordFailure word fact? recent proof claim cites then report s failure
    let resolvedOrigins ← hints.flatMapM fun origin => do
      return (← Numbering.resolveCitations #[origin.resolved]).map fun resolved =>
        { written := origin.written, resolved }
    let resolved := resolvedOrigins.map (·.resolved)
    if let some record := (← read).record? then
      record.modify fun r => {r with reasons := r.reasons.push (s, resolvedOrigins)}
    for hint in resolved do
      unless ← usesCitation proof #[hint] (justificationsIn s) do
        report s m!"the justification does not use {hint}, which the sentence cites"
  checkClaimsEnding s (consequencesOf chain) binding? ending use target pending concluded
  let isConsequence := enclosing? matches some (.ofClaim ..)
  let (claim, proof) := use.claimAndProof
  let names ← checkWithinBinding s binding? ending claim proof fun xs conclusion body => do
    if let (true, some binding) := (isConsequence, binding?) then
      if let .error (ref, words) ←
          namesWhatIsBound binding chain (endsWithinBinding binding? ending) xs conclusion then
        report ref words
    checkBody conclusion body
  walkPastClaim s ending use (consequencesOf chain) rest target pending
    (binding?.map (.ofClaim · (some names)))

/-- Condition `label` of the result in scope, or `none` with a mismatch. -/
partial def condition? (s label : Syntax) : ValidateM (Option Expr) := do
  let some (_, conditions) := (← read).conditions?
    | report s m!"the text refers to labeled conditions, but the goal is not that conditions \
        are equivalent"
      return none
  return some conditions[← Labels.labelIndex label conditions.size]!.recorded

/-- The text concludes that condition `aStx` implies `bStx` where the proof records the
implication from `from_` to `to` (`Rule.implied`): they must be the implication open, and
no goal of it may remain. -/
partial def checkImplied (s aStx bStx : Syntax) (from_ to : Expr) (pending : Nat) :
    ValidateM Unit := do
  let { conditions?, implication?, .. } ← read
  let (some (_, conditions), some { supposed := open_, concluded := conclusion, outside, .. }) :=
      (conditions?, implication?)
    | report s m!"the proof concludes an implication between conditions, but none is open"
  let a ← Labels.labelIndex aStx conditions.size
  let b ← Labels.labelIndex bStx conditions.size
  let letter := Conditions.letter
  unless from_.nat? == some a && to.nat? == some b do
    report s m!"the text concludes that ({letter a}) implies ({letter b}), but the proof \
      records{indentExpr from_}\nand{indentExpr to}"
  unless a == open_ && b == conclusion do
    report s m!"the text concludes that ({letter a}) implies ({letter b}), but the implication \
      open is from ({letter open_}) to ({letter conclusion})"
  -- The whole proof's goals, not the block's: in a case, the implication ends only in its last,
  -- every earlier case complete.
  let remaining ← openGoals pending
  if remaining > outside then
    report s m!"the text concludes that ({letter a}) implies ({letter b}), but \
      {remaining - outside} goal(s) of it remain"
  else if remaining < outside then
    report s m!"the text concludes that ({letter a}) implies ({letter b}), but the walk counts \
      {remaining} goal(s) open, fewer than the {outside} outside the implication"

/-- `Suppose (a) holds`: `Rule.note` of an implication from (a) to a condition, whose proof
the text continues with until it concludes the implication, then returns to the
equivalence. -/
partial def walkCondition (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some (_, conditions) := (← read).conditions?
    | abort s m!"the text supposes a labeled condition, but the goal is not that conditions \
        are equivalent"
  let from_ ← Labels.labelIndex s[2] conditions.size
  walkConditionAt s from_ (if s[4].getNumArgs != 0 then some s[4][1] else none) rest term target
    pending

/-- The condition of the conditions in scope that the formula `p` states, if the proof notes the
implication from one and `p` states one, as `First suppose n = 0` supposes condition (a) of
`the following are equivalent: (a) n = 0; …` (`Arta.conditionOfFormula?`): its index. -/
partial def conditionOfText? (s p : Syntax) (term : Expr) : ValidateM (Option Nat) := do
  let some (_, conditions) := (← read).conditions? | return none
  unless (ruleArgs? term ``Rule.note 4).isSome do return none
  let some supposed ← stated s p | return none
  for c in conditions, i in [0:conditions.size] do
    if ← withNewMCtxDepth (isDefEq supposed c) then return some i
  return none

/-- The supposition of condition `from_` (`walkCondition`), with its claim `, so p` if any. -/
partial def walkConditionAt (s : Syntax) (from_ : Nat) (so? : Option Syntax) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let some (_, conditions) := (← read).conditions?
    | abort s m!"the text supposes a condition, but the goal is not that conditions are \
        equivalent"
  let some a := ruleArgs? term ``Rule.note 4
    | abort s m!"the text supposes a condition, but the proof notes no implication:\
        {indentExpr term}"
  let .forallE _ supposed conclusion _ := (← instantiateMVars a[0]!).consumeMData
    | abort s m!"the text supposes a condition, but the proof notes no implication:\
        {indentExpr a[0]!}"
  compare s "supposition" conditions[from_]! supposed
  let some to ← Conditions.indexOf? (conditions.map (·.recorded)) conclusion
    | abort s m!"the implication the proof proves concludes no condition:{indentExpr conclusion}"
  let concluded := conditions[to]!.restated conclusion
  -- After the implication the proof returns to the equivalence, which it may then prove.
  let proves := match a[3]!.consumeMData with
    | .lam _ _ body _ =>
      (ruleArgs? body ``Rule.equivalent 2).isSome || (ruleArgs? body ``Rule.implications 2).isSome
    | _ => false
  let outside := if proves then pending else pending + 1
  -- Counted as the whole proof's, with the goals beside the blocks the walk is in.
  let implication : OpenImplication :=
    { supposed := from_, concluded := to, outside := ← openGoals outside }
  let remaining ← enter s a[2]! (some `this) fun _ body =>
    withReader ({ · with implication? := some implication }) do
      match so? with
      | some so => walkClaim s so .latest #[] rest body concluded outside
      | none => walk rest body concluded outside
  enter s a[3]! (some `this) fun _ body => walk remaining body target pending

/-- `This completes the proof that (a) implies (b)`: `Rule.implied`, closing the goal with
the last fact. -/
partial def walkCompletesImplication (s : Syntax) (rest : List Syntax) (term : Expr)
    (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.implied 5
    | abort s m!"the text concludes an implication, but the proof records none here:\
        {indentExpr term}"
  checkImplied s s[5][0] s[5][2] a[1]! a[2]! pending
  let fact? ← lastFact
  match ← useOf? a[4]!, fact? with
  | some (.closes claim _ proof completion?), some fact =>
    if let some (goal, glue) := completion? then
      checkCompletion s (target.restated a[3]!) claim goal glue
    unless proof.consumeMData == fact.toExpr do
      report s m!"the proof concludes the implication with something other than the last fact"
  | _, _ => report s m!"the proof does not close the goal with the last fact"
  afterClose rest pending

/-- The rest of the text once the implications shown have proved the equivalence of the
conditions `list` (`Rule.equivalent`): sentences that say so. `We have shown that (a) ⇒ (b)
⇒ …` states implications, each of which must be a fact. -/
partial def walkEquivalent (ss : List Syntax) (list : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) := do
  let some conditions ← Conditions.listElements? list | return ← afterClose ss pending
  match ss with
  | s :: rest =>
    if s.getKind != ``Arta.implicationsShown then return ← afterClose ss pending
    -- The closing sentence has no further proof node, but its implicit equivalence still
    -- needs the context in which its labels were read.
    withReader ({ · with conditions? := some (list, conditions.map (.of · none)) })
      (recordSnapshot s target)
    for (label, a, b) in ← Labels.unshown (shownLabels s) conditions do
      report label (Labels.unshownMessage a b)
    if s[6].getNumArgs != 0 then
      let ending := s[6][1]
      if firstAtom ending == "completing" then
        let remaining ← openGoals pending
        unless remaining == 0 do
          report s m!"`completing the proof`, but {remaining} goal(s) remain"
      else
        let (stated, _) ← Labels.labelStatement ending[3] conditions none
        compare ending "equivalence" stated target
    walkEquivalent rest list target pending
  | [] => return []

/-- `To prove that p, S`: the goal restated (`Rule.restate`), its first part split off
(`Rule.parts`), or `p` proved as a claim of its own by the sentences from `S` until its
proof closes (`Rule.note`). -/
partial def walkAim (s p : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) := do
  if let some a := ruleArgs? term ``Rule.parts 4 then
    let first ← statedGoal s p "first part" a[0]! target
    let remaining ← walk rest a[2]! first (pending + 1)
    return ← enter s a[3]! (some `this) fun _ body => do
      walk remaining body (← target.next a[1]! (sideOf ``And false)) pending
  if let some a := ruleArgs? term ``Rule.note 4 then
    let claim ← statedGoal s p "claim" a[0]! target
    let remaining ← walk rest a[2]! claim (pending + 1)
    return ← enter s a[3]! (some `this) (unused? := some unusedClaim) fun _ body => walk remaining body target pending
  walkRestate s p rest term target pending

/-- `To prove the inclusion in the other direction, S`, for a goal `a = b`: `Rule.note` of
the reverse of a fact stating one direction, proved by the sentences from `S` until its
proof closes; then the equation, with it as `this`. -/
partial def walkOtherDirection (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.note 4
    | abort s m!"the text proves the other direction, but the proof notes none:\
        {indentExpr term}"
  let entries := PremiseNames.declarations (← getEnv) (atomsOf s[1][0][1])
  let other? ← PremiseNames.remainingPremise? entries target
  match other? with
  | some other =>
    unless ← withReducible (isDefEq other a[0]!) do
      report s m!"the declared premise is{indentExpr other}\nbut the proof proves{indentExpr a[0]!}"
  | none => report s m!"no declared introduction rule identifies this premise of{indentExpr target}"
  -- The same premise of the goal as the text writes it. One that a fact determines is the proof's.
  let entry? ← entries.findM? fun entry => do
    let some premise ← PremiseNames.premiseOf? entry target | return false
    isDefEq premise a[0]!
  let premise ← target.next a[0]! fun written => entry?.bindM (PremiseNames.premiseOf? · written)
  let remaining ← walk rest a[2]! premise (pending + 1)
  enter s a[3]! (some `this) (unused? := some unusedClaim) fun _ body => walk remaining body target pending

/-- Variables and hypotheses the proof introduces with the names `names`, its target the
body of as many binders of `target`; then the rest of the text. -/
partial def walkIntros (s : Syntax) (names : List Name) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  match names with
  | [] => walk rest term (target.restated target.recorded.headBeta) pending
  | name :: more =>
    let .forallE _ _ codomain _ := (← whnfR target)
      | abort s m!"the text introduces {name}, but the goal is{indentExpr target}"
    enter s term (some name) fun x body =>
      target.introducing x (codomain.instantiate1 x) fun target => walkIntros s more rest body target pending

/-- `We use induction on k, proving P for k = a, …, b`: `Rule.statedMotive`, with the text's start,
last value and statement at each value; then its two cases, each a `Case` and its block, `Case a`
the start's, with `this : a ≤ b`, and `Case j + 1` the value after `j`'s, with `this : a ≤ j`,
`this : j + 1 ≤ b` and the induction hypothesis; then the rest of the proof, with the statement at
the last value. Each case's block ends where its proof does. -/
partial def walkStatedMotive (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a ← openingArgs? s term ``Rule.statedMotive 7
    | abort s m!"the text states an induction's motive, but the proof applies no \
        `Rule.statedMotive`:{indentExpr term}"
  try checkStatedMotive s catch e => report s e.toMessageData
  let (k, stated, start, last) := statedMotiveParts s
  compareText s start "first value" a[1]! (type? := some (mkConst ``Nat))
  compareText s last "last value" a[2]! (type? := some (mkConst ``Nat))
  let stateText ← `(fun ($k:ident : Nat) => $(⟨stated⟩))
  -- The statement at each value has the letters of the text's words for it.
  let state ← statedGoal s stateText "statement at each value" a[3]! target
    (type? := some (← mkArrow (mkConst ``Nat) (mkSort .zero)))
  let stateAt (recorded value : Expr) : Goal :=
    .of recorded (state.written?.map (.beta · #[value]))
  let (firstCase, nextCase, after) ← match rest with
    | c₁ :: c₂ :: after =>
      if c₁.getKind == ``Arta.caseSentence && c₂.getKind == ``Arta.caseSentence then
        pure (c₁, c₂, after)
      else abort s m!"the stated motive's cases follow it, `Case {start}` and `Case j + 1`, each \
        with its block"
    | _ => abort s m!"the stated motive's cases follow it, `Case {start}` and `Case j + 1`, each \
        with its block"
  -- A case's block, walked in the case's context, its binders entered and named as the text names
  -- them; the goals beside it are the later case's and the rest's.
  let walkBlock (c : Syntax) (beside : Nat) (proof : Expr) (goal : Goal) : ValidateM Unit := do
    let sentences := Blocks.sentencesOf (caseBlock c)
    let left ← besideBlock (pending + beside) <|
      withWalkedBlock (← Blocks.blockSite? .case c (caseBlock c)) sentences goal <|
        walk sentences proof goal 0
    if let s' :: _ := left then report s' m!"the case's block continues past its proof"
  let site ← Hygiene.siteOf s k
  -- `Case a`: the start, under `this : a ≤ b`.
  let firstGoal ← inferType a[4]!
  -- The cases' sentences, read here, where the certificate's slots of their patterns are filled.
  recordSnapshot firstCase firstGoal
  let .forallE _ _ firstBody _ := (← whnfR firstGoal)
    | abort firstCase m!"the stated motive's first case proves{indentExpr firstGoal}"
  enter firstCase a[4]! (some `this) fun x body => do
    let firstBody := firstBody.instantiate1 x
    let (firstAlt, _) ← statedMotiveAlts a[1]! a[1]! a[1]!
    if (← leavingNoTrace (Cases.patternNames? (casePattern firstCase) firstAlt)).isNone then
      report (casePattern firstCase) m!"the stated motive's first case is its start,\
        {indentExpr a[1]!}"
    -- The case as the certificate reads it: the stated motive's start (`MotiveCase.start`).
    recordCase firstCase `Arta.Rule.statedMotive.start #[] none (← getLCtx)
    withValue start target (mkConst ``Nat) a[1]! fun value => walkBlock firstCase 2 body (stateAt firstBody value)
  -- `Case j + 1`: the value after `j`, under `this : a ≤ j`, `this : j + 1 ≤ b` and the
  -- induction hypothesis, named as the pattern names them.
  let stepGoal ← inferType a[5]!
  recordSnapshot nextCase stepGoal
  let rec intros (e goal : Expr) (bound : Array Expr) (n : Nat) : ValidateM Unit := do
    if n == 0 then
      let j := bound[0]!
      let ih := bound[3]!
      let (_, nextAlt) ← statedMotiveAlts a[1]! j ih
      let some names ← leavingNoTrace (Cases.patternNames? (casePattern nextCase) nextAlt)
        | report (casePattern nextCase) m!"the stated motive's general case is the value after \
            some j, `Case j + 1`"
      let lctx := namedAs (← getLCtx) nextAlt.binders names
      -- The case as the certificate reads it: the value after `j` (`MotiveCase.next`).
      recordCase nextCase `Arta.Rule.statedMotive.next names none lctx
      let frame ← withLCtx lctx (← getLocalInstances) (Hygiene.caseFrameHere site #[ih.fvarId!])
      withLCtx lctx (← getLocalInstances) <| Hygiene.withCaseFrame (some frame) <|
        saying j (some { type? := mkConst ``Nat }) <| walkBlock nextCase 1 e (stateAt goal nextAlt.value)
      return
    let .forallE _ _ codomain _ := (← whnfR goal)
      | abort nextCase m!"the stated motive's general case proves{indentExpr goal}"
    -- The pattern names `j` and the hypothesis; the facts between them are each the latest one.
    enter nextCase e (if n == 3 || n == 2 then some `this else none) fun x body =>
      intros body (codomain.instantiate1 x) (bound.push x) (n - 1)
  intros a[5]! stepGoal #[] 4
  -- The rest, with the statement at the last value.
  enter s a[6]! (some `this) fun _ body => walk after body target pending

/-- That `reason`, proved by `reasonProof`, is known as `Because` (`word`) presents it: a
hypothesis or a part of one, an instance, a field of what is known, or evident by inspection.
The one check of a reason with a proof before any move, as `knownReasonProof`
finds it. -/
partial def checkKnownReason (s : Syntax) (word : String) (reason reasonProof : Expr) :
    ValidateM Unit := do
  -- A hypothesis, or a part of one.
  let known ← match projectedFact? reasonProof with
    | some _ => withReducible (isDefEq (← inferType reasonProof) reason)
    | none => pure false
  let known ← if known then pure true else pure (← knownByStructure? reason).isSome
  let evident ← if known then pure true else inspects reason
  unless evident do
    report s m!"{word} presents{indentExpr reason}\nas known, but it is neither a \
      hypothesis, an instance, a field of what is known, nor evident by inspection"

/-- A reason with a proof before a move: `Rule.because`, the reason checked by `checkReason`
(given it and its proof), then `k` on the move's term, in the context with the reason, given
its declaration and proof. `k` checks the move uses it, and walks what follows the move
`withoutReason`. -/
partial def walkBecause (s : Syntax) (term : Expr) (checkReason : Expr → Expr → ValidateM Unit)
    (k : LocalDecl → Expr → Expr → ValidateM (List Syntax)) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.because 4
    | abort s m!"the text gives a reason for its move, but the proof applies no \
        `Rule.because`:{indentExpr term}"
  checkReason a[0]! a[2]!
  enter s a[3]! (some reasonBinderName) fun r body => do k (← r.fvarId!.getDecl) a[2]! body

/-- An operation on facts, then a claim: `Rule.because`, its reason the fact the text's
operation derives, derived as the text says, and used. -/
partial def walkOperation (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let derived ← derive s[0] (claimBinders s[2])
  let fact := derived.fact
  let proof := derived.proof
  let hidden := derived.hidden
  walkReasoned s s[2] (hidden := hidden) (fun reason reasonProof => do
      if ← withReducible (isDefEq fact reason) then
        unless ← isDefEq proof reasonProof do
          report s m!"the proof derives{indentExpr reason}\nby{indentExpr reasonProof}\nnot \
            by the operation the text states"
      else compare s "fact the operation gives" fact reason)
    (fun reason => m!"the operation gives{indentExpr reason}\nbut the justification of the \
      claim does not use it")
    rest term target pending (reasonName := `this)

/-- A claim `chain` from a reason: `Rule.because`, the reason checked by `checkReason` (given
the reason and its proof), then the claim's rule, the justification using the reason (`unused`
says it does not), and the claim used as its ending says, the rest without the reason. The
justification does not see the facts `hidden`, as the elaborator's `sinceWith` hides them: it is
read without them, and must not use them. The reason is called `reasonName`, as `sinceWith` calls it. -/
partial def walkReasoned (s chain : Syntax) (checkReason : Expr → Expr → ValidateM Unit)
    (unused : Expr → MessageData) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (hidden : Array FVarId := #[]) (opening? : Option Binding := none)
    (reasonName : Name := reasonBinderName) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.because 4
    | abort s m!"the text gives a reason for a claim, but the proof applies no `Rule.because`:\
        {indentExpr term}"
  let (reason, reasonProof) := (a[0]!, a[2]!)
  checkReason reason reasonProof
  let links ← textLinks chain
  -- `Because r, if p, then q`: the claim under `p`, `opening?`.
  let binding? ← readOrAbort (bindingUnder (opening?.map .ofIf) chain)
  -- The hidden facts the elaborator could clear: those nothing else in the context, the goal,
  -- or the reason depends on (`tryClearMany`).
  let lctx ← getLCtx
  let clearable ← hidden.filterM fun h => do
    let dependent ← lctx.anyM fun d => do
      if d.fvarId == h then return false
      return (← instantiateMVars d.type).containsFVar h || d.value?.any (·.containsFVar h)
    return !dependent && !(← instantiateMVars target).containsFVar h &&
      !(← instantiateMVars reason).containsFVar h
  -- Hiding the operated-on facts does not renumber the remaining kernel binders. Retain
  -- their positions before entering the reason, including for earlier recorded snapshots.
  withRetainedNumbering <| enter s a[3]! (some reasonName) fun r body => do
    if let some record := (← read).record? then
      let decl ← r.fvarId!.getDecl
      record.modify fun w => {w with operations := w.operations.push (s, decl, reasonProof, body)}
    let last := links.back!
    let ending := last.ending
    let (body, target, concluded) ← enterImplied s last.term ending body target pending
    let some use ← useOf? body
      | abort s m!"the text states a claim from a reason, but the proof applies no claim rule \
          after it:{indentExpr body}"
    let (claim, proof) := use.claimAndProof
    for h in clearable do
      if (← dependencyView (withoutUnusedClaims proof)).containsFVar h then
        report s m!"the justification of the claim uses {(← h.getDecl).userName}, which the \
          operation operates on: the claim follows from the fact the operation derives, not \
          from what it operates on"
    let inner := clearable.foldl (fun l h => l.erase h) (← getLCtx)
    withLCtx inner (instancesIn inner (← getLocalInstances)) <| discard <|
      checkWithinBinding s binding? ending claim proof fun _ claim proof => do
        checkChain chain proof claim target false
        unless ← usesReason proof (← r.fvarId!.getDecl) reasonProof do report s (unused reason)
    withoutReason r.fvarId! body do
      checkClaimsEnding s (consequencesOf chain) binding? ending use target pending concluded
      walkPastClaim s ending use (consequencesOf chain) rest target pending

/-- `Let x, y …`: `Rule.let`, `Rule.letSuch` or `Rule.letSuchDep` once per variable
(`walkGroup`), or Lean's `let` for `Let x = t` and `Let x : τ = t`, which always define. A `Let` of several groups is as many sentences, one group each (`splitSentence?`). -/
partial def walkLet (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) := do
  if let some (pieces, _) := splitSentence? s then
    return ← walk (pieces.toList ++ rest) term target pending
  if let some (x, typed?, value) := letDefinition? s then
    match typed? with
    | none => return ← walkDefine s x none value rest term target pending
    | some (type, written) =>
      -- A hypothesis written as a definition, `Let h : a = b`, is refused as `Let h : p` is.
      if let some a := ruleArgs? term ``Rule.«let» 3 then
        if ← isProp a[0]! then
          abort s (letHypothesisMessage x written (← getFileMap).source)
      return ← walkDefine s x (some type) value rest term target pending
  let binders := s[1]
  let some g := (Binders.groupsOf binders)[0]? | abort s m!"the `Let` binds no name"
  if let some p := Binders.suchThat? binders then
    return ← walkLetBe s g p rest term target pending
  walkGroup s g term target fun term target => walk rest term target pending

/-- The names of one group of a `Let` (`Binders.Group`), as the elaborator introduces them
(`introduceGroup`): a name group's as it states them (`walkBinding`); a noun phrase's each as what
it is (`Preamble.nounReading`), at a type, or with `hx` for what the noun phrase says of it. -/
partial def walkGroup (s : Syntax) (g : Binders.Group) (term : Expr) (target : Goal)
    (k : Expr → Goal → ValidateM (List Syntax)) : ValidateM (List Syntax) := do
  if let some msg := Binders.nounNumberError? g then abort g.ref msg
  let names := g.names.toList.map (·.raw)
  match g.domain with
  | .noun constant _ holes =>
    match ← Preamble.nounReading constant holes g.ref with
    | .unconstrained type | .former type =>
      walkBinding s names (some (mkNode groupKind #[mkAtom ":", type])) term target k
    | .supposed property =>
      walkBinding s names none term target k (property? := some fun x => pure (property ⟨x⟩))
  | _ => walkBinding s names g.stated? term target k

/-- The variables `xs` a `Let` introduces as `stated?` states them, `: τ`, `: τ ∈ S`, `∈ S`, or
another binder predicate: `Rule.let` or `Rule.letSuch` once per variable, `Rule.letSuchDep` where
the rest of the goal depends on the hypothesis, then `k` with the term and goal after them. `Let x ∈ S` and `Let x : S` are synonyms: a member of the
set `S` with its hypothesis, or a term of the type `S`, as the proof introduces it. A binder of a
proposition, `Let h : p`, is refused: a hypothesis is introduced by `Suppose`. -/
partial def walkBinding (s : Syntax) (xs : List Syntax) (stated? : Option Syntax)
    (term : Expr) (target : Goal) (k : Expr → Goal → ValidateM (List Syntax))
    (property? : Option (Syntax → TermElabM Term) := none) :
    ValidateM (List Syntax) := do
  -- `Let x` states nothing of `x`; its type is the goal's. A noun phrase states its `property?`.
  let bare := stated?.isNone && property?.isNone
  let stated := stated?.getD .missing
  let typed := beginsWith stated ":"
  -- What the text says of each variable: its type, and a set or predicate.
  let mut type? : Option Syntax := if typed then some stated[1] else none
  let mut set? : Option Syntax := if typed then none else membershipIn? stated |>.map (·.raw)
  if typed then
    if let some (type, "∈", value) := splitTrailingRelation stated[1] then
      type? := some type
      set? := some value
  -- `Let x : S`, written as a type: an element of `S`, which a proof may introduce as a member
  -- of the set `S`.
  let element? : Option Syntax := if typed && set?.isNone then type? else none
  let predicate (x : Syntax) : TermElabM Term := do
    match property?, set? with
    | some property, _ => property x
    | none, some set => `(satisfies_binder_pred% $(⟨x⟩):ident ∈ $(⟨set⟩))
    | none, none => `(satisfies_binder_pred% $(⟨x⟩):ident $(⟨stated⟩))
  let rec each (xs : List Syntax) (term : Expr) (target : Goal) : ValidateM (List Syntax) := do
    match xs with
    | [] => k term target
    | x :: more =>
      if let some a := ruleArgs? term ``Rule.«let» 3 then
        if let some type := type? then
          if ← isProp a[0]! then abort s (letHypothesisMessage x type (← getFileMap).source)
          -- As a type, so that a set `S` written `Let x : S` is the subtype `↥S`.
          compareTypeText s type a[0]!
          -- `Let x : τ ∈ S` states a set beside the type, which `Rule.let` has no hypothesis
          -- for.
          if let some set := set? then
            report s m!"the text states that {x} ∈ {set}, but the proof introduces it with no \
              hypothesis"
        else if let some set := set? then
          compareTypeText s set a[0]!
        else unless bare do
          report s m!"the text states a predicate of {x}, but the proof introduces it with none"
        enter s a[2]! (some x.getId) fun v body => do
          -- `x` comes alone, and ends the argument so far.
          markAlone v.fvarId!
          target.introducing v (a[1]!.beta #[v]) (each more body)
      else if let some (a, dependent) := (ruleArgs? term ``Rule.letSuch 4).map (·, false) <|>
          (ruleArgs? term ``Rule.letSuchDep 4).map (·, true) then
        if element?.isNone then
          if let some type := type? then
            compareTypeText s type a[0]!
        let stated := (!typed && !bare) || set?.isSome || element?.isSome
        unless stated do
          report s m!"the text states no predicate of {x}, but the proof introduces one"
        enter s a[3]! (some x.getId) fun v body =>
          enterGenerated s body ⟨x⟩ fun h body' => do
            if let some set := element? then
              compareText s (← `(satisfies_binder_pred% $(⟨x⟩):ident ∈ $(⟨set⟩))) "hypothesis"
                (← inferType h)
            else if stated then
              compareText s (← predicate x) "hypothesis" (← inferType h)
            -- `Rule.letSuchDep`'s goal is the motive at the variable and its hypothesis.
            let recorded := a[2]!.beta (if dependent then #[v, h] else #[v])
            target.introducing v recorded (·.introducing h recorded (each more body'))
      else abort s m!"the text introduces {x}, but the proof applies neither `Rule.let`, \
        `Rule.letSuch`, nor `Rule.letSuchDep`:{indentExpr term}"
  each xs term target

/-- Reconstruct the full unique-existence promise and check both recorded and written fills. -/
partial def walkDefineProperties (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.defineProperties 5
    | abort s m!"the text defines an object by properties, but the proof applies no `Rule.defineProperties`"
  let (x, _, _, _) := propertyDefinitionParts (← getEnv) s
  let (type, spec) ← uniqueDefinitionSpecification s
  compare s "type" type a[0]!
  compare s "defining property" spec a[2]!
  let expected ← uniquePropertyClaim type spec
  let cited ← if s.getKind == ``Arta.definePropertiesBlock then pure #[]
    else Numbering.resolveCitations (citedTerms s[4])
  let recorded ← inferType a[3]!
  if s.getKind == ``Arta.definePropertiesBlock then
    unless ← withTransparency .default (isDefEq expected recorded) do
      report s m!"the recorded construction obligation does not match the independently reconstructed obligation"
    let written? ← readAgain target do
      let (type, spec) ← uniqueDefinitionSpecification s
      uniquePropertyClaim type spec
    let left ← withReader ({ · with propertyDefinition? := some (x.getId, expected) }) <|
      walk (Blocks.sentencesOf s[4]) a[3]! (.of expected written?) 0
    if let next :: _ := left then
      report next m!"the construction block continues past its existence-and-uniqueness proof"
  else
    checkConstruction s expected recorded a[3]! (justificationTerm s[5]) cited .default
  let unpermitted ← Prerequisites.refusalsIn a[3]!
  unless unpermitted.isEmpty do
    reportPolicy s (← Prerequisites.unpermittedMessage "the unique-existence justification"
      unpermitted)
  unless ← usesStandardAxioms a[3]! a[3]! do
    reportPolicy s m!"the unique-existence justification uses nonstandard axioms"
  let said? := (← readAgain target do return (← uniqueDefinitionSpecification s).1).map ({ type? := some · })
  enter s a[4]! (some x.getId) fun value body => saying value said? do
    enter s body (some (propertyUniqueIdent x).getId) fun unique body' => do
      compare s "uniqueness" (← propertyUniqueness type spec value) (← inferType unique)
      enterGenerated s body' x fun property body'' => do
        compare s "property hypothesis" (mkApp spec value).headBeta (← inferType property)
        walk rest body'' target pending

/-- `Define x : τ by x v = e`: `Rule.defineBy`, introducing `x` with the defining property
the text's formula states, and its equation `hx`. -/
partial def walkDefineBy (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) (reasons : WalkReasons := { sentence := s }) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.defineBy 6
    | abort s m!"the text defines a value by a formula, but the proof applies no \
        `Rule.defineBy`:{indentExpr term}"
  let x : Ident := ⟨s[1]⟩
  compareText s s[3] "type" a[0]! (type? := none)
  try compare s "definition" (← formulaSpec x s[3] s[5]) a[2]!
  catch e => report s m!"the text's formula does not elaborate: {e.toMessageData}"
  reportUnusedCitation s a[3]! (← Numbering.resolveCitations (citedTerms s[6]))
  -- The sentence's reasons, of the value whose construction holds what building it requires.
  let reasonCited ← Numbering.resolveCitations (← reasons.resolved)
  for reason in reasonCited do
    unless ← usesCitation a[3]! #[reason] (justificationsIn reasons.sentence) do
      report reasons.sentence m!"the justification does not use {reason}, which the sentence cites"
  reportWords reasons.words (← lastFact) (← recentFacts) (!reasonCited.isEmpty) (← inferType a[3]!)
    a[3]!
  let said? ← typeSaid s[3] target
  enter s a[5]! (some x.getId) fun v body => saying v said? do
    enterGenerated s body x fun _ body' => walk rest body' target pending

/-- `For each k, define w k = e`: `Rule.defineBy` of the function the text defines, its type, its
defining property and its value each the text's, read again from the source (`eachDefinition`). -/
partial def walkEachDefine (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.defineBy 6
    | abort s m!"the text defines a function for each value, but the proof applies no \
        `Rule.defineBy`:{indentExpr term}"
  let w : Ident := ⟨(appliedParts s).function⟩
  try
    let (value, type, spec) ← eachDefinition s
    compare s "type" type a[0]!
    compare s "definition" spec a[2]!
    compare s "function" value a[3]!
  catch e => report s m!"the text's definition does not elaborate: {e.toMessageData}"
  let said? := (← readAgain target do return (← eachDefinition s).2.1).map ({ type? := some · })
  enter s a[5]! (some w.getId) fun v body => saying v said? do
    enterGenerated s body w fun _ body' => walk rest body' target pending

/-- `For each k, choose x k such that P := j`: `Rule.choose` of the function, from `Rule.eachChoice`
applied to the proof of the statement for each value the text states (`eachPointwise`), which uses
what the sentence cites; then `x` and `hx`. -/
partial def walkEachChoose (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.choose 5
    | abort s m!"the text chooses a function for each value, but the proof applies no \
        `Rule.choose`:{indentExpr term}"
  let some step := ruleArgs? a[3]! ``Rule.eachChoice 4
    | abort s m!"the text chooses a function for each value, but the proof does not choose it from \
        a statement for each value (`Rule.eachChoice`):{indentExpr a[3]!}"
  let proof := step[3]!
  try compare s "statement for each value" (← eachPointwise s) (← inferType proof)
  catch e => report s m!"the text does not elaborate in the proof's context: {e.toMessageData}"
  reportUnusedCitation s proof (← Numbering.resolveCitations (citedTerms s[8]))
  let x : Ident := ⟨s[2]⟩
  let said? := (← readAgain target do chosenType (← eachPointwise s)).map ({ type? := some · })
  enter s a[4]! (some x.getId) fun v body => saying v said? do
    enterGenerated s body x
      (unused? := some m!"the property of the chosen function is not used by the rest of the proof")
      fun _ body' => walk rest body' target pending

/-- `Let x = t` or `Define x = t`: Lean's `let`, with the text's name, type, and value, then the
definition's equation `x_def : x = t` (`Rule.definedAs`). -/
partial def walkDefine (s x : Syntax) (type? : Option Syntax) (value : Syntax)
    (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  match term.consumeMData with
  | .letE n type v body _ =>
    unless n.eraseMacroScopes == x.getId do
      report s m!"the text names `{x.getId}`, but the proof names `{n.eraseMacroScopes}`"
    if let some typeStx := type? then compareText s typeStx "type" type (type? := none)
    -- Against the written type, as `let x : τ := v` elaborates the value; without one, as
    -- `let x := v` does, against nothing: the proof's type would choose another elaboration
    -- than the proof's, as `![a, b]`'s length `1` against `Fin 2` for the proof's `Nat.succ 0`.
    compareText s value "value" v (type? := type?.map fun _ => type)
    let said ← definitionSaid type? value target
    withLetDecl x.getId type v fun y => saying y (some said) <| introducedAs x.getId y do
      let body := body.instantiate1 y
      -- A definition of a proof names a fact, and records no equation.
      if ← isProp type then return ← walk rest body target pending
      let some a := ruleArgs? body ``Rule.definedAs 6
        | abort s m!"the text defines `{x.getId}`, but the proof records no equation for it \
            (`Rule.definedAs`):{indentExpr body}"
      unless ← isDefEq a[2]! v do
        report s m!"the equation the proof records for `{x.getId}` is not its definition"
      -- An implementation detail, as the elaborator binds it.
      match a[5]!.consumeMData with
      | .lam n type' body' bi =>
        let equation := (defIdent ⟨x⟩).getId
        unless n.eraseMacroScopes == equation do
          report s m!"the definition's equation is `{equation}`, but the proof names \
            it `{n.eraseMacroScopes}`"
        withLocalDecl equation bi type' (kind := .implDetail) fun h => do
          markDefinition h.fvarId!
          walk rest (body'.instantiate1 h) target pending
      | e => abort s m!"the proof binds no equation for `{x.getId}` here:{indentExpr e}"
  | e => abort s m!"the text names a term, but the proof has no `let`:{indentExpr e}"

/-- `Suppose p`: `Rule.suppose`, supposing the text's `p`, or `Rule.supposeDep` where the rest of
the goal depends on the hypothesis; the hypothesis is `name`, `this` unless the text calls it
otherwise (`, and call this h`). -/
partial def walkSuppose (s p : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) (name : Name := `this) : ValidateM (List Syntax) := do
  -- A case, the other settled by the justification: `Rule.cases`.
  if let some a := ruleArgs? term ``Rule.cases 4 then
    compareText s p "supposition" a[0]!
    -- A case says so.
    if s.getKind == ``Arta.supposeSentence && !marksCase s then
      report s m!"the proof supposes a case here, but the text does not say so: a case is \
        `Now suppose p`"
    let supposed? ← typeSaid p target
    if s.getKind == ``Arta.supposeSentence then
      reportUnusedCitation s a[2]! (← Numbering.resolveCitations (citedTerms s[4]))
    return ← enter s a[3]! (some name)
      (unused? := some m!"the proof of this case does not use its supposition")
      fun h body => saying h supposed? (walk rest body (target.restated a[1]!) pending)
  if let some a := ruleArgs? term ``Rule.supposeDep 3 then
    compareText s p "supposition" a[0]!
    return ← enter s a[2]! (some name) fun h body =>
      target.introducing h (a[1]!.beta #[h]) (walk rest body · pending)
  let some a := ruleArgs? term ``Rule.suppose 3
    | abort s m!"the text supposes, but the proof applies neither `Rule.suppose`, \
        `Rule.supposeDep`, nor `Rule.cases`:{indentExpr term}"
  compareText s p "supposition" a[0]!
  enter s a[2]! (some name) fun h body => target.introducing h a[1]! (walk rest body · pending)

/-- `Take t`, `Take a, b`: for each witness in turn, `Rule.take`, or, where the goal's
existential bounds its variable (`existentialBound?`, read from the goal the walk has),
`Rule.takeBounded`, its bound the goal's at the text's witness; for one witness of a goal that
there exists a unique value, `Rule.takeUnique`, or `Rule.takeUniqueBounded` where the goal's
property bounds its variable (`uniqueProperty?`). A bound the goal does not state, as a
conjunction the text writes split, and a bound the proof does not take, are mismatches; so is a
justification where no witness has a bound, since the bounds are what it justifies. -/
partial def walkTake (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) := do
  let witnesses := takenWitnesses s
  let justified := (justificationTerm s[3]).isSome
  let unbounded : ValidateM Unit := do
    if justified then
      report s m!"the text justifies the bounds of its witnesses, but no witness has a bound"
  if witnesses.size == 1 then
    -- A goal that a unique value has a property: the property's bound, read from the goal.
    let uniqueBound? : Option Expr := (← uniqueProperty? target).bind fun p =>
      (existentialBound? p).map (·.1)
    if let some a := ruleArgs? term ``Rule.takeUnique 5 then
      compareText s s[1] "witness" a[2]! (type? := some a[0]!) (ensureType := true)
      if uniqueBound?.isSome then
        abort s m!"the goal's property bounds its variable,{indentExpr target}\nand `Take` takes \
          the bound with the witness, as the sentence's obligation, but the proof applies \
          `Rule.takeUnique`, which leaves the bound to the existence that follows"
      unbounded
      return ← target.taking s[1] a[2]! uniqueWritten? fun taken? => do
        let remaining ← walk rest a[3]! (.of (a[1]!.beta #[a[2]!]) (taken?.map (·.rest))) (pending + 1)
        withReader ({ · with goalTag? := some .uniqueness })
          (walk remaining a[4]! (.of (← inferType a[4]!) (← taken?.mapM (·.uniqueness))) pending)
    if let some a := ruleArgs? term ``Rule.takeUniqueBounded 7 then
      compareText s s[1] "witness" a[3]! (type? := some a[0]!) (ensureType := true)
      let some bound := uniqueBound?
        | abort s m!"the proof takes{indentExpr (a[1]!.beta #[a[3]!])}\nas the bound of the \
            witness, but the goal's property does not bound its variable,{indentExpr target}\nand \
            `Take` splits no conjunction the text writes"
      compare s "bound" (bound.beta #[a[3]!]) (a[1]!.beta #[a[3]!])
      return ← target.taking s[1] a[3]! uniqueWritten? fun taken? => do
        let left := Goal.of (a[2]!.beta #[a[3]!]) (taken?.bind (·.restBounded?))
        let remaining ← walk rest a[5]! left (pending + 1)
        withReader ({ · with goalTag? := some .uniqueness })
          (walk remaining a[6]! (.of (← inferType a[6]!) (← taken?.mapM (·.uniqueness))) pending)
  let propertyOf? (written : Expr) : MetaM (Option Expr) := return (← existentialOf? written).map (·.property)
  let rec each (i : Nat) (term : Expr) (target : Goal) (bounded : Bool) : ValidateM (List Syntax) := do
    if h : i < witnesses.size then
      let bound? : Option Expr := match (← whnfR target).consumeMData with
        | .app (.app (.const ``Exists _) _) p => (existentialBound? p).map (·.1)
        | _ => none
      if let some bound := bound? then
        let some a := ruleArgs? term ``Rule.takeBounded 6
          | abort s m!"the goal's existential bounds its variable,{indentExpr target}\nand `Take` \
              takes the bound with the witness, as the sentence's obligation, but the proof \
              applies no `Rule.takeBounded`:{indentExpr term}"
        compareText s witnesses[i] "witness" a[3]! (type? := some a[0]!) (ensureType := true)
        compare s "bound" (bound.beta #[a[3]!]) (a[1]!.beta #[a[3]!])
        return ← target.taking witnesses[i] a[3]! propertyOf? fun taken? =>
          each (i + 1) a[5]! (.of (a[2]!.beta #[a[3]!]) (taken?.bind (·.restBounded?))) true
      if let some a := ruleArgs? term ``Rule.takeBounded 6 then
        abort s m!"the proof takes{indentExpr (a[1]!.beta #[a[3]!])}\nas the bound of a witness, \
          but the goal's existential does not bound its variable,{indentExpr target}\nand `Take` \
          splits no conjunction the text writes"
      let some a := ruleArgs? term ``Rule.take 4
        | abort s (if witnesses.size == 1 then
            m!"`Take` supplies a witness, but the proof applies no `Rule.take`:{indentExpr term}"
          else m!"`Take` supplies {witnesses.size} witnesses, but the proof applies `Rule.take` \
            for {i}")
      compareText s witnesses[i] "witness" a[2]! (type? := some a[0]!) (ensureType := true)
      target.taking witnesses[i] a[2]! propertyOf? fun taken? =>
        each (i + 1) a[3]! (.of (a[1]!.beta #[a[2]!]) (taken?.map (·.rest))) bounded
    else
      unless bounded do unbounded
      walk rest term target pending
  each 0 term target false

/-- `Suppose for a contradiction that p`, or `Suppose not`: `Rule.supposeContrary` or
`Rule.byContradiction`, the goal becoming `False`. -/
partial def walkContrary (s : Syntax) (p? : Option Syntax) (rest : List Syntax) (term : Expr)
    (pending : Nat) : ValidateM (List Syntax) := do
  let body ← match ruleArgs? term ``Rule.supposeContrary 2, ruleArgs? term ``Rule.byContradiction 2 with
    | some a, _ | none, some a => pure a[1]!
    | none, none => abort s m!"the text argues by contradiction, but the proof applies neither \
        `Rule.supposeContrary` nor `Rule.byContradiction`:{indentExpr term}"
  enter s body (some `this)
      (unused? := some m!"the contradiction is derived without this supposition")
      fun this body => do
    if let some p := p? then compareText s p "supposition" (← inferType this)
    walk rest body (.of (mkConst ``False) none) pending

/-- `We show p`, `It remains to show p`: `Rule.restate`, restating the goal as the text's
`p`. -/
partial def walkRestate (s p : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a := ruleArgs? term ``Rule.restate 4
    | abort s m!"the text restates the goal, but the proof applies no `Rule.restate`:\
        {indentExpr term}"
  walk rest a[3]! (← statedGoal s p "goal" a[0]! target) pending

/-- Witnesses `xs`, of type `type?`, that `body` holds of, chosen as the text says:
`Rule.choose` once per witness, with the text's names, each after the first chosen from what the
claim leaves once the earlier ones are, the `rest.1` the previous choice binds
(`Hygiene.choiceRemainderName`). -/
partial def walkChooseWith (s witnesses body : Syntax)
    (cited : Array Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (reason? : Option (LocalDecl × Expr) := none) (reasons : Array Syntax := #[])
    (words : Array (Word × Syntax) := #[])
    (facts : Option LocalDecl × Array LocalDecl := (none, #[])) :
    ValidateM (List Syntax) := do
  let some first := ruleArgs? term ``Rule.choose 5
    | abort s m!"the text chooses witnesses, but the proof applies no `Rule.choose`:\
        {indentExpr term}"
  -- The words of a general sentence's reasons, each of the existential and its proof.
  unless words.isEmpty do
    let exists_ := mkApp2 (mkConst ``Exists term.consumeMData.getAppFn.constLevels!) first[0]!
      first[1]!
    reportWords words facts.1 facts.2 (!reasons.isEmpty) exists_ first[3]!
  let (xs, _) := witnessesOf witnesses
  -- The claim that witnesses exist, as the text states it, the types it leaves open those of
  -- the proof's existential.
  let exists_ := mkApp2 (mkConst ``Exists term.consumeMData.getAppFn.constLevels!) first[0]! first[1]!
  try
    let claim ← elabWitnessClaim witnesses ⟨body⟩ (some exists_)
    compare s "claim" claim exists_
    recordChoiceProperty witnesses body claim (← instantiateMVars exists_)
  catch e => report s m!"the text does not elaborate in the proof's context: {e.toMessageData}"
  let cited ← Numbering.resolveCitations cited
  if let some c ← unusedCitation? first[3]! cited (justificationsIn s) then
    report s (unusedCitationMessage c cited)
  for reason in reasons do
    unless ← usesCitation first[3]! #[reason] (justificationsIn s) do
      report s m!"the justification does not use {reason}, which the sentence cites"
  -- A reason with a proof (`Because p, there exist …`, `walkBecause`): the existence proof
  -- uses it.
  if let some (r, reasonProof) := reason? then
    unless ← usesReason first[3]! r reasonProof do
      report s m!"the text gives{indentExpr r.type}\nas the reason, but the justification does \
        not use it"
  -- A later witness from another existential than the claim's rest would have a type and a
  -- property the claim does not state. `claim?` is what the text says exists there.
  let rec each (i : Nat) (term : Expr) (remaining? : Option Expr) (claim? : Option Expr) :
      ValidateM (List Syntax) := do
    if i == xs.size then
      return ← match reason? with
        | some (r, _) => withoutReason r.fvarId term (walk rest term target pending)
        | none => walk rest term target pending
    let some a := ruleArgs? term ``Rule.choose 5
      | abort s m!"the text chooses {xs.size} witnesses, but the proof chooses {i}"
    if let some remaining := remaining? then
      unless a[3]!.consumeMData == remaining do
        report s m!"the text chooses {xs[i]!} from the claim it states, but the proof chooses it \
          from{indentExpr a[3]!}"
    let found? ← claim?.bindM fun claim => do inText (existentialOf? (← replacedIn claim))
    enter s a[4]! (some xs[i]!.getId) fun x body => saying x (found?.map ({ type? := some ·.type })) do
      let left? := found?.map (·.property.beta #[x])
      let next (chosen body' : Expr) :=
        saying chosen (left?.map ({ type? := some · })) (each (i + 1) body' (some chosen) left?)
      if i + 1 == xs.size then
        enterGenerated s body xs[0]!
          (unused? := some m!"the property of the chosen value is not used by the rest of the proof") next
      else
        -- What remains to be chosen has a name no source can write: a witness the text calls `rest`
        -- is still the witness when a later sentence names it.
        enter s body (some Hygiene.choiceRemainderName) next
  each 0 term none (← readAgain target (elabWitnessClaim witnesses ⟨body⟩ none))

/-- `Choose x, y such that p`. -/
partial def walkChoose (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat) :
    ValidateM (List Syntax) :=
  walkChooseWith s s[1] s[4] (citedTerms s[6])
    ((s[8].getArgs.toList.map fun c => (mkNode `Arta.choiceConsequence #[c] : Syntax)) ++ rest) term target pending

/-- `Let x, y be such that p`, also after a binder, `Let v ∈ U be such that p`: variables
introduced as `Let` introduces them (`walkGroup`), then the supposition `p`, as `Let x, y. Suppose
p.`. It never chooses, and takes no justification. -/
partial def walkLetBe (s : Syntax) (g : Binders.Group) (p : Syntax) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let xs := g.names
  let written := (sourceText (← getFileMap).source p).trimAscii.toString
  let (citation, justification) := letObligation s
  unless (citedTerms citation).isEmpty && (justificationTerm justification).isNone do
    report s m!"`Let … be such that` only introduces, assuming nothing exists, so it takes no \
      justification or citation: {letBeChoiceAdvice xs written}"
  if (ruleArgs? term ``Rule.choose 5).isSome then
    abort s m!"the proof chooses here, but `Let … be such that` only introduces, assuming \
      nothing exists: {letBeChoiceAdvice xs written}"
  walkGroup s g term target fun term target => do
    if (ruleArgs? term ``Rule.cases 4).isSome then
      abort s m!"the proof supposes a case here, but `Let … be such that` supposes what the goal \
        assumes of the variables it introduces"
    walkSuppose s p rest term target pending

/-- Check what an induction generalizes against what the text says (`, for every y and z`).
Lean reverts the generalized variables and passes them to the eliminator after its own
arguments, so these, `extra`, are read from the kernel term, not found by name. Each must be a
variable the text names, one the inducted expression `inducted` mentions, or depend on the
eliminator's targets (`targets`: the value inducted on and its type's indices) or on what is
reverted before it, as everything that depends on a generalized variable is generalized with
it; and each variable the text names must be among them. Otherwise the induction hypothesis
holds for more than the text says. -/
partial def checkGeneralized (s inducted generalized : Syntax) (extra : Array Expr)
    (targets : Array Expr) (what := "the induction") : ValidateM Unit := do
  try checkGeneralizing generalized catch e => report s e.toMessageData
  let named := (generalizedNames generalized).map (·.getId)
  let mentioned : Array Name := Id.run do
    let mut names := #[]
    for t in inducted.topDown do
      -- A dotted name, as `l.length`, mentions its root, `l`.
      if t.isIdent then names := names.push t.getId |>.push t.getId.getRoot
    return names
  let mut sources := targets
  let mut reverted : Array Name := #[]
  for x in extra do
    let name? ← if x.isFVar then
        pure (some (← x.fvarId!.getUserName).eraseMacroScopes) else pure none
    let dependent := (← inferType x).hasAnyFVar fun f => sources.contains (.fvar f)
    unless name?.any (named.contains ·) || name?.any (mentioned.contains ·) || dependent do
      report s m!"{what} generalizes {name?.getD `_}, which the text does not name"
    if let some name := name? then reverted := reverted.push name
    sources := sources.push x
  for name in named do
    unless reverted.contains name do
      report s m!"the text generalizes {name}, but the induction does not"

/-- The arguments an eliminator application `app` passes beyond the eliminator's own: what
Lean reverted to generalize it. -/
partial def revertedArgs (app : Expr) : MetaM (Array Expr) := do
  let arity ← forallTelescope (← inferType app.getAppFn) fun xs _ => pure xs.size
  return app.getAppArgs.extract arity app.getAppNumArgs

/-- `We use strong induction on e`: `Rule.induction`, whose step leads, through the variables
the induction introduces, to `Rule.inductionStep` recording `e`, where the text continues. -/
partial def walkInduction (s inducted generalized : Syntax) (rest : List Syntax) (term : Expr)
    (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  -- The step binds the value and the hypothesis anonymously. The text calls the value by the variable inducted on,
  -- or by the name `m = e` gives it, or else by the name that the elaborator chose of what the text names
  -- (`induceStrongly`); and it calls the hypothesis `ih`.
  -- A variable, not an expression such as `l.length`, which is a dotted identifier too.
  -- `m = e` names the value of `e`, which is then the expression inducted on.
  let (named?, inducted) := match namedInducted? inducted with
    | some (name, rhs) => (some name.getId, rhs)
    | none => (none, inducted)
  let isVariable := named?.isNone && inducted.isIdent &&
    ((← getLCtx).findFromUserName? inducted.getId).isSome
  let scope := (← read).missing.foldl (·.enter ·) (← Names.scopeHere)
  let value ← if isVariable then pure inducted.getId else named?.getDM (freshValueName scope)
  let outer ← getLCtx
  checkAccounted s term
  -- The whole application, reached through what names an expression's value first, the
  -- variables it generalizes passed after its own arguments.
  let walked ← underApplication { outer } (fun e => e.isAppOf ``Rule.induction && e.getAppNumArgs ≥ 3)
      term (kind := fun _ => .implDetail) fun way induction => do
    let a := induction.getAppArgs
    -- What the induction is on here is what the text's words mean where it stands.
    let read : TermElabM (Option Expr) := withLCtx outer (instancesIn outer (← getLocalInstances)) <|
      leavingNoTrace <| Unanswered.trial? <| elabHere inducted (some (mkConst ``Nat))
    let (same, equation?) ← match ← read with
      | some value => analyzes way a[1]! value (names := named?.isSome)
      | none => pure (false, none)
    unless same do report s m!"the text's induction is on {inducted}, but the proof's is on{indentExpr a[1]!}"
    namingEquation way equation? (← Hygiene.generatedIdent (mkIdent value)).getId fun way => do
    let generalizedFVars ← revertedArgs induction
    checkGeneralized s inducted generalized generalizedFVars #[a[1]!]
    -- The step is walked where the elaborator was, without the variables the induction
    -- generalized, which it introduces again.
    let before ← getLCtx
    let lctx ← eraseWithDependents before (generalizedFVars.filter (·.isFVar) |>.map (·.fvarId!))
    withRetainedNumbering <| withLCtx lctx (instancesIn lctx (← getLocalInstances)) do
    pastBinders (← way.into induction 2) a[2]! 2 fun inner body => do
      let own := way.ruleOwn inner
      let some ih := own[1]? | abort s m!"the induction's step binds no hypothesis"
      unless (← dependencyView (withoutUnusedClaims body)).containsFVar ih.fvarId! do
        report s m!"the proof does not use the induction hypothesis"
      withLCtx (namedAs (← getLCtx) own #[value, `ih]) (← getLocalInstances) do
      -- The record's strong induction (`ArtaReader.Hygiene`), as the elaborator's.
      Hygiene.recordStrong ih.fvarId! (← Hygiene.siteOf s inducted) (← inferType ih)
      let walked ← underApplication inner (·.isAppOfArity ``Rule.inductionStep 3) body fun way e => do
        let b := e.getAppArgs
        compareText s inducted "expression inducted on" b[0]! (type? := some (mkConst ``Nat))
        -- The step, in which a supposition's clause speaks of this induction.
        withReader ({ · with strongInduction? := some (b[0]!, ih.fvarId!) }) <|
          saying own[0]! (some { type? := mkConst ``Nat }) <|
            -- The sentence calls the step's value so, if it has a name for it.
            (if isVariable || named?.isSome then introducedAs value own[0]! else id) <|
            alongWay way <| whereNothingApart outer <| walk rest b[2]! (target.restated b[1]!) pending
      let some remaining := walked
        | abort s m!"the induction's step is not marked where its text begins:{indentExpr body}"
      return remaining
  let some remaining := walked
    | abort s m!"the text uses induction, but the proof applies no `Rule.induction`"
  return remaining

/-- `We use induction on x`, then a `Case` for each rule: `Rule.structural x` around the
eliminator's application, whose arguments for its rules are the cases, each marked
`Rule.case k` after the rule's binders. Each case's text must name its rule, and is walked
with the rule's fields named as its pattern names them and its induction hypotheses after
them; some case must use an induction hypothesis, or the induction is a case analysis. -/
partial def walkStructural (s inducted generalized : Syntax) (rest : List Syntax) (term : Expr)
    (target : Goal) (pending : Nat) (induction := true) (principle? : Option Syntax := none)
    (further : Array Syntax := #[]) :
    ValidateM (List Syntax) := do
  -- An unfolding left to each case, this analysis's only: the walks within see none.
  let caseUnfolding? := (← read).caseUnfolding?
  withReader ({ · with caseUnfolding? := none }) do
  let rule := if induction then ``Rule.structural else ``Rule.casesOf
  -- An induction at indices that are not variables (`Rule.structuralAt`): each case's text
  -- begins where its indices are unified, at `Rule.unified`.
  let indexed := induction && (ruleArgs? term ``Rule.structuralAt 4).isSome
  let rule := if indexed then ``Rule.structuralAt else rule
  let some a ← openingArgs? s term rule 4
    | abort s m!"the text uses {if induction then "structural induction" else "a case analysis"}, \
        but the proof applies no `{rule}`:{indentExpr term}"
  -- The value is read at its own type, not as a proposition: the cases of a `Bool` are of
  -- the `Bool`, not of the proposition that it is `true`. Several values, by a principle that
  -- takes them, are the marker's pairs, in order.
  let some values := Cases.markerTargets a[1]! (further.size + 1)
    | abort s m!"the text names {further.size + 1} values the induction is on, but the proof's \
        induction is on{indentExpr a[1]!}"
  for (written, value) in (#[inducted] ++ further).zip values do
    compareText s written "variable inducted on" value (some (← inferType value)) (ofVariable := true)
  -- The text's cases: `Case`s and `In … , S` sentences, in any order.
  let (caseItems, after) := rest.span isCaseItem
  -- The variable the cases are of, which `In each case` defines in each case as its value.
  let value? := if inducted.isIdent && further.isEmpty then some inducted.getId else none
  -- What is free in each case, the values and the variables that are indices of their types (`hideIndices`).
  let apart ← takenApart (#[inducted] ++ further) values target
  -- The eliminator's application, reached through what binds the value first, as the cases
  -- of an expression are those of its value, named by `Exists.casesOn`.
  let isEliminator (e : Expr) : Bool := e.getAppArgs.any (caseIn? · |>.isSome)
  let found ← underApplication { outer := ← getLCtx } isEliminator a[3]! fun way elimApp => do
    let elim := elimApp.getAppFn
    let info ← getElimExprInfo elim
    let some major := info.targetsPos.back? >>= (elimApp.getAppArgs[·]?)
      | abort s m!"the proof's eliminator is of no value:{indentExpr elimApp}"
    -- The principle is applied to the values the marker records, in order.
    let (same, equation?) ← if further.isEmpty then analyzes way major a[1]! else do
      let applied ← Cases.explicitTargetValues elimApp info
      pure (applied.size == values.size && (← (applied.zip values).allM fun (x, y) => isOneThing x (way.here y)), none)
    unless same do
      report s m!"the proof applies {elim} to{indentExpr major}\nnot to what its induction records,\
        {indentExpr a[1]!}"
    analyzing way inducted target a[1]! major equation? fun of? => do
    let of ← if further.isEmpty then pure #[of?] else
      ((#[inducted] ++ further).zip values).mapM fun (stx, value) => valueSaid? stx target value
    -- The equation of an expression with its value is the latest fact of each of its cases.
    namingEquation way equation? `this fun way => do
    -- What depends on the targets, the value and its indices, Lean generalizes by itself.
    let targets := info.targetsPos.filterMap (elimApp.getAppArgs[·]?)
    -- At fixed indices, the equations of the generalization are passed as `rfl`, which the
    -- text does not name.
    let generalizedFVars := (← revertedArgs elimApp).filter fun x =>
      !indexed || !(x.isAppOfArity ``Eq.refl 2 || x.isAppOfArity ``HEq.refl 2)
    checkGeneralized s inducted generalized generalizedFVars (targets.push major)
      (if induction then "the induction" else "the case analysis")
    -- The principle is the one the text cites (`using P`), or else the type's own.
    let expected ← match principle? with
      | some p => realizeGlobalConstNoOverload p
      | none => Cases.eliminatorFor a[1]! induction
    unless elim.constName? == some expected do
      report s m!"the text inducts by {expected}, but the proof applies{indentExpr elim}"
    -- The proofs of the principle's rules that are cases, each marked with the number of its rule, with how
    -- many variables each binds.
    let rules ← Cases.ruleInfos info
    let mut premises := #[]
    for (position, k) in (← Cases.rulePositions elim info).zipIdx do
      let some rule := rules[k]? | abort s m!"the eliminator has no rule {k}"
      let some (count, marked) := elimApp.getAppArgs[position]? >>= (caseIn? ·)
        | abort s m!"the proof of rule {rule.name} does not begin with its case"
      unless marked == k do abort s m!"the proof marks the case of rule {rule.name} as one of rule {marked}"
      premises := premises.push (position, k, rule, count)
    -- The proof of rule `k`, the variables that it binds entered.
    let underPremise {α : Type} (position count : Nat) (visit : Cases.Way → Expr → ValidateM α) : ValidateM α := do
      pastBinders (← way.intoCase elimApp position) elimApp.getAppArgs[position]! count visit
    -- The part names a case heading may use: the principle's declared ones, or `base case` and
    -- `inductive step` where it declares none and has one case without an induction hypothesis
    -- and one with (`Arta.casePartNames`, as the elaborator reads them).
    let env ← getEnv
    let ruleAlts ← premises.mapM fun (position, k, _, count) =>
      withRetainedNumbering <| underPremise position count fun inner _ => Cases.altOf elimApp k (way.ruleOwn inner)
    let partNames (alt : Cases.Alt) : Array (List String) :=
      Arta.casePartNames env (some expected) ruleAlts alt
    let claimed ← IO.mkRef (#[] : Array (Syntax × Nat))
    let hypotheses ← IO.mkRef 0
    let used ← IO.mkRef false
    let unfoldedSome ← IO.mkRef false
    -- Each case is read and walked where the elaborator was, the inducted variable and those generalized
    -- gone, as the induction clears them: `Case n + 2` names a new `n`, and `Case p :: rows`
    -- after `for every rows` a new `rows`.
    let outer ← getLCtx
    -- An induction on several values clears each of them, as it binds each again.
    let taken := (if further.isEmpty then #[major] else values.push major).filterMap (·.fvarId?)
    let cleared ← eraseWithDependents outer (generalizedFVars.filterMap (·.fvarId?) ++ taken)
    -- Lean leaves in a case a value on which a later one depends, or the theorem itself, as on a standing variable
    -- (`hideReplaced`). A tactic that binds its whole context again, as `wlog` does, puts it into the case's proof.
    -- So it has its type here too, but a name that no text can write, and it is no entry of the source's context.
    let unnamed ← Cases.unnamed
    let left := premises.any fun (position, _) => elimApp.getAppArgs[position]!.hasAnyFVar taken.contains
    let lctx := if !left then cleared else outer.foldl (init := cleared) fun lctx d =>
      if taken.contains d.fvarId then lctx.addDecl ((d.setUserName unnamed).setKind .implDetail) else lctx
    for (position, k, rule, count) in premises do
      withRetainedNumbering <| withLCtx lctx (instancesIn lctx (← getLocalInstances)) <|
          underPremise position count fun inner body => whereApart apart do
        let some b := ruleArgs? body ``Rule.case 3 | abort s m!"the case's proof is not marked"
        -- Whether the unfolding left to each case changes this one, where the elaborator makes it.
        if let some unfolding := caseUnfolding? then
          recordCaseGoalUnfolding unfolding b[1]!
          let changes : TermElabM Bool := withoutModifyingState do
            unfolding.changes (← mkFreshExprMVar b[1]!).mvarId!
          if ← changes then unfoldedSome.set true
        -- A case the proof omits must be one a hypothesis makes impossible, found so again here.
        if b[2]!.isAppOfArity ``Rule.omitted 2 then
          recordOmittedUnfolding caseUnfolding?
          let refuted : TermElabM Bool := withoutModifyingState do
            let g ← reduceCase caseUnfolding? (← mkFreshExprMVar b[1]!).mvarId!
            return (← refuteByHypothesis? g).isSome
          unless ← refuted do
            report s m!"the proof omits a case of rule {rule.name} that no hypothesis makes \
              impossible:{indentExpr b[1]!}"
          return
        let binders := way.ruleOwn inner
        inCase inner binders targets (← saidByRule elimApp k binders of) do
        -- Which case of the text is this rule's, and the names it gives the rule's binders.
        let alt := { ← Cases.altOf elimApp k binders with indexNames := apart.indexNames }
        -- `In each case` names the fields where the text names none, but for a name that the text has there.
        let some item ← caseItemFor caseItems (← claimed.get) alt (defaultCaseNames alt (← namesHere))
            (induction := induction) (partNames := partNames)
          | report s m!"the proof has a case for rule {rule.name}, but the text gives none"
            return
        let c := item.sentence
        let each := c.getKind == ``Arta.eachCaseSentence
        claimed.modify (·.push (c, item.pattern))
        let ihs := (binders.zip alt.isHypothesis).filterMap fun (x, ih) => if ih then some x else none
        hypotheses.modify (· + ihs.size)
        -- `In each case` lets the variable that the cases are of stand for the case's value, so none of the rule's
        -- has its name.
        let names := if each then item.names.map fun n => if value? == some n then .anonymous else n else item.names
        withLCtx (namedAs (← getLCtx) binders names) (← getLocalInstances) do
        -- An indexed case transports its hypotheses through unification. An unused
        -- argument of that transport is not a use of the induction hypothesis.
        let pruned ← dependencyView (withoutUnusedClaims b[2]!)
        if ihs.any (pruned.containsFVar ·.fvarId!) then used.set true
        let sentences := item.sentences
        -- `In each case` defines the variable the cases are of as the case's value.
        let walkCase (proof : Expr) (goal : Goal) : ValidateM (List Syntax) := do
          -- `In … , S` cites, as the induction hypotheses, the case's own.
          let record ← IO.mkRef ({ current := #[], ownOnly := induction } : EachCaseHypotheses)
          -- The case of an induction is the record's innermost induction in it
          -- (`ArtaReader.Hygiene`), as the elaborator's; a strong induction's hypothesis the split
          -- reintroduced is still the record's.
          Hygiene.carryStrong (outer.foldl (fun ids d => ids.push d.fvarId) #[])
          let frame? ← if induction then
              some <$> Hygiene.caseFrameHere (← Hygiene.siteOf s inducted) (ihs.map (·.fvarId!))
            else pure none
          let walkText (proof : Expr) (goal : Goal) : ValidateM (List Syntax) :=
            Hygiene.withCaseFrame frame? <|
            if each then do
              let names ← ihs.mapM (·.fvarId!.getUserName)
              withEachCaseHypotheses (ihs.map (·.fvarId!)) names record
                (walk sentences proof goal 0)
            else do
              withWalkedBlock (← Blocks.blockSite? .case c (caseBlock c)) sentences goal <|
                walk sentences proof goal 0
          let walkHere (proof : Expr) (goal : Goal) : ValidateM (List Syntax) := do
            let some name := if each then value? else none | walkText proof goal
            -- Where the proof does not define the variable, the text has its name all the same.
            let .letE n type value body _ := proof.consumeMData | besideMissing #[name] (walkText proof goal)
            unless n == name do return ← besideMissing #[name] (walkText proof goal)
            -- The variable stands for the case's value, as the text reads it there
            unless ← isDefEq value alt.value do
              report c m!"`In each case` lets {name} stand for the case's value,\
                {indentExpr alt.value}\nbut the proof defines it as{indentExpr value}"
            let said? := (major.fvarId?.bind ((← read).said.get? ·)).map ({ · with value? := some major })
            withLetDecl name type value fun x => saying x said? (walkText (body.instantiate1 x) goal)
          -- The case's hypotheses read as the elaborator left them: the unfolding left to
          -- each case made in it, and a case whose statements were restated by proofs begun
          -- after them.
          withUnfolded? caseUnfolding? do
            let reduce (g : MVarId) : MetaM (Option MVarId) := some <$> reduceCase caseUnfolding? g
            match ← underReduction inner proof goal reduce walkHere with
            | some left => pure left
            | none => walkHere proof goal
        -- `, where p`: a case of an expression states its equation, bound again in the case, which a label names.
        let equation? := equation?.map inner.here
        -- An induction's case that states its hypothesis fields named them already
        -- (`caseItemFor`).
        let renames ← if each || (caseClause c).getNumArgs == 0 || induction then pure #[] else
          match equation? with
          | some equation => do
            try premiseNamesHere (caseClause c) #[equation] binders
            catch e => do report (caseClause c) e.toMessageData; pure #[]
          | none => do
            report (caseClause c) m!"only a case of an inversion states what its rule's premises \
              give, and of an expression its equation"
            pure #[]
        let caseLctx := renames.foldl (fun l (x, n) => Cases.naming l x n) (← getLCtx)
        -- The pattern names the constructor's fields, not the hypotheses that dependent
        -- elimination generalizes and binds again, which keep the names they had.
        recordCase c (← ruleConstructor elimApp rule.name)
          (caseBinderNames caseLctx binders) alt.disjunct? outer item.pattern (matchedRule? := alt.name)
        -- Beside the case's block, the cases the text gives later, and the walk's others.
        let left ← withLCtx caseLctx (← getLocalInstances) <|
            besideNamesOf item.patterns <| besideBlock (pending + laterItems caseItems c) do
          if indexed then do
            let some left ← underApplication inner (·.isAppOfArity ``Rule.unified 2) b[2]! fun way u =>
                alongWay way (walkCase u.appArg! (target.restated u.appFn!.appArg!))
              | abort c m!"the case's indices are not unified where its proof begins"
            pure left
          else walkCase b[2]! (target.restated b[1]!)
        if let s' :: _ := left then report s' m!"the case's block continues past its proof"
    checkCaseItems caseItems (← claimed.get) "the induction's rules"
    -- An unfolding left to each case changes some case (`elabUnfoldingCases`).
    if let some unfolding := caseUnfolding? then
      unless ← unfoldedSome.get do report s unfolding.unchangedMessage
    if induction && (← hypotheses.get) > 0 && !(← used.get) then
      report s m!"the proof does not use an induction hypothesis: no case does, so the \
        induction is a case analysis"
  if found.isNone then
    abort s m!"the text uses induction, but the proof applies no eliminator with cases"
  afterClose after pending

/-- `Substituting e for x`, for each substitution in turn: `Rule.substitution x e h` around
the substitution, whose replaced term and replacement must be the text's, and the proof
continuing at its `Rule.substituted`, with the binders on the way to it entered. A variable
eliminated, and its equation, are gone from there on, as they are for the elaborator. -/
partial def walkSubstitution (s : Syntax) (pairs : List (Syntax × Syntax)) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let (replacement, replaced) :: more := pairs
    | abort s m!"the substitution names nothing to substitute"
  let some a ← openingArgs? s term ``Rule.substitution 6 (substitutions := pairs.length)
    | abort s m!"the text substitutes {replacement} for {replaced}, but the proof applies no \
        `Rule.substitution`:{indentExpr term}"
  compareText s replaced "term substituted for" a[1]! none (ofVariable := true)
  compareText s replacement "replacement" a[2]! (← inferType a[1]!) (ensureType := true)
  -- The goal as the text writes it, with the text's replacement for the term.
  let replaced? ← asWritten replaced target none
  let type? ← replaced?.mapM fun replaced => inText (inferType replaced)
  let replacement? ← type?.bindM (asWritten replacement target · (ensureType := true))
  let target ← target.next target fun written => do
    let (some replaced, some replacement) := (replaced?, replacement?) | return none
    return some ((← kabstract written replaced).instantiate1 replacement)
  let carrier? ← substitutionCarrierFromText? replacement a[2]!
  let equation := if a[3]!.isAppOfArity ``Eq.symm 4 then a[3]!.appArg! else a[3]!
  let gone := if eliminates a[1]! a[2]! then #[a[1]!, equation].filter (·.isFVar) else #[]
  -- With them, the hypotheses that mention them, which the substitution restated: the proof
  -- binds the restatements on the way to `Rule.substituted`, and the old ones are gone. One the
  -- proof goes on using as it is, Lean's `subst` kept (`substitutedContext`).
  let continuation := (a[5]!.find? (·.isAppOfArity ``Rule.substituted 2)).getD a[5]!
  let outer ← getLCtx
  let lctx ← substitutedContext outer (gone.map (·.fvarId!)) continuation
  let found ← withRetainedNumbering <|
    withLCtx lctx (instancesIn lctx (← getLocalInstances)) <|
    underApplication { outer } (·.isAppOfArity ``Rule.substituted 2) a[5]! fun way e =>
      alongWay way (known := replacement?.toArray.map (a[1]!, ·)) <| whereNothingApart outer <|
      withSubstitutionCarrier carrier? e.appFn!.appArg! fun goal => do
        let target := target.restated goal
        if more.isEmpty then walk rest e.appArg! target pending
        else walkSubstitution s more rest e.appArg! target pending
  let some remaining := found
    | abort s m!"the substitution leaves no goal marked `Rule.substituted`:{indentExpr a[5]!}"
  return remaining

/-- `The desired result follows from X := j`, and `In each case, …` in one case: the proof
closes the goal by `j`, which uses each result cited. -/
partial def walkDesired (s : Syntax) (cited : Array Cited) (justification? : Option Syntax)
    (rest : List Syntax) (term : Expr) (pending : Nat) : ValidateM (List Syntax) := do
  let some (.closes _ _ proof none) ← useOf? term
    | abort s m!"the text says the desired result follows, but the proof does not close the \
        goal here:{indentExpr term}"
  for c in ← Numbering.resolveCitations (resultsCited cited) do
    unless ← usesCitation proof #[c] justification?.toArray do
      report s m!"the justification does not use {c}, which the sentence cites"
  -- The induction hypotheses cited, where the validator knows them by name; where it cannot
  -- find them, the text's citation of them is not checked, which is reported.
  let hypotheses ← try citedHypotheses s cited
    catch e =>
      report s m!"the check could not find the induction hypotheses the sentence cites: \
        {e.toMessageData}"
      pure #[]
  for ihs in hypotheses do
    unless ← usesFact proof ihs do
      report s m!"the justification does not use the induction hypothesis the sentence cites"
  afterClose rest pending

/-- `We consider how h was derived`, then a `Case` for each rule that can apply:
`Rule.inversion h` around Lean's case analysis, each case marked `Rule.case k`, `k` the rule.
Each case of the text names a rule; a case stating `, where p` must state all the rule's
premises, each one the case knows, and the values `p` names are those it introduces. -/
partial def walkInversion (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) (inverted : Syntax := s[3]) : ValidateM (List Syntax) := do
  let some a ← openingArgs? s term ``Rule.inversion 4
    | abort s m!"the text inverts a derivation, but the proof applies no `Rule.inversion`:\
        {indentExpr term}"
  compareText s inverted "derivation inverted" a[1]! (formula := false) (ofVariable := true)
  let some typeName := (← whnfD a[0]!).getAppFn.constName?
    | abort s m!"the derivation inverted is not of an inductive relation"
  let some (.inductInfo info) := (← getEnv).find? typeName
    | abort s m!"the derivation inverted is not of an inductive relation"
  -- An unfolding left to each case, this analysis's only: the walks within see none.
  let caseUnfolding? := (← read).caseUnfolding?
  withReader ({ · with caseUnfolding? := none }) do
  let (caseItems, after) := rest.span isCaseItem
  let claimed ← IO.mkRef (#[] : Array (Syntax × Nat))
  let unfoldedSome ← IO.mkRef false
  -- The derivation has no name in its cases, as the elaborator renames it: a rule's field may have it.
  withLCtx (namedAs (← getLCtx) #[a[1]!.consumeMData] #[← Cases.unnamed]) (← getLocalInstances) do
  -- What is free in the case of each rule: the variables that Lean's `cases` replaces there.
  let outer ← getLCtx
  let replaced? ← if info.numIndices == 0 then pure none else
    (← valueSaid? inverted target a[1]!).bindM fun (_, type) =>
      inText <| leavingNoTrace <| Cases.variablesReplaced? info type
  -- The case of rule `k`, with the variables `bound` on the `way` to it, the rule's `fields` among them, and those
  -- that the text knows, `known`. The names that are free there are so already.
  let walkCase (way : Cases.Way) (bound known : Array Expr) (k : Nat) (fields : Array (Option Expr))
      (goal proof : Expr) : ValidateM Unit := do
    -- Whether the unfolding left to each case changes this one, where the elaborator makes it.
    if let some unfolding := caseUnfolding? then
      withRetainedNumbering (recordCaseGoalUnfolding unfolding goal)
      let changes : TermElabM Bool := withoutModifyingState do
        unfolding.changes (← mkFreshExprMVar goal).mvarId!
      if ← changes then unfoldedSome.set true
    let rule ← Cases.inversionAlt info k fields
    -- A case the proof omits, as the unfolding left to each case makes it visibly impossible,
    -- must be found so again here; it takes no case of the text.
    if proof.consumeMData.isAppOfArity ``Rule.omitted 2 then
      recordOmittedUnfolding caseUnfolding?
      let refuted : TermElabM Bool := withoutModifyingState do
        let g ← reduceCase caseUnfolding? (← mkFreshExprMVar goal).mvarId! (inversion := true)
        return (← refuteByHypothesis? g).isSome
      unless ← refuted do
        report s m!"the proof omits a case of rule {rule.name} that no hypothesis makes \
          impossible:{indentExpr goal}"
      return
    let some item ← caseItemFor caseItems (← claimed.get) rule (defaultCaseNames rule (← namesHere))
      | report s m!"the proof has a case for rule {rule.name}, but the text gives none"
    let c := item.sentence
    claimed.modify (·.push (c, item.pattern))
    -- The fields the case's pattern names, and the values its stated premises introduce, named
    -- as the text names them.
    let mut lctx := namedAs (← getLCtx) rule.binders item.names
    if c.getKind == ``Arta.caseSentence && (caseClause c).getNumArgs != 0 then
      let renames ← try premiseNamesHere (caseClause c) known rule.binders
        catch e =>
          -- The case states what its rule does not give: its block cannot be read.
          report (caseClause c) e.toMessageData
          return
      for (fvarId, name) in renames do
        lctx := Cases.naming lctx fvarId name
    recordCase c info.ctors[k]! (caseBinderNames lctx bound) none lctx item.pattern (matchedRule? := rule.name)
    -- The case's hypotheses read as the elaborator left them: the unfolding left to each case
    -- made in it, and a case whose statements were restated by proofs begun after them.
    let walkText (proof : Expr) (goal : Goal) : ValidateM (List Syntax) := do
      let site? ← if c.getKind == ``Arta.caseSentence then Blocks.blockSite? .case c (caseBlock c)
        else pure none
      withWalkedBlock site? item.sentences goal (walk item.sentences proof goal 0)
    let goal := target.restated goal
    let reduce (g : MVarId) : MetaM (Option MVarId) :=
      some <$> reduceCase caseUnfolding? g (inversion := true)
    let left ← withLCtx lctx (← getLocalInstances) <|
        besideNamesOf item.patterns <| withUnfolded? caseUnfolding? <|
        besideBlock (pending + laterItems caseItems c) do
      match ← underReduction way proof goal reduce walkText with
      | some left => pure left
      | none => walkText proof goal
    if let s' :: _ := left then report s' m!"the case's block continues past its proof"
  -- The analysis of the derivation, which alone has cases, one for each rule.
  let analysisOf := mkCasesOnName info.name
  let major := info.numParams + 1 + info.numIndices
  descend { outer } a[3]! fun way analysis => do
    let args := analysis.getAppArgs
    unless analysis.isAppOf analysisOf && args.size > major + info.numCtors do
      if (ruleArgs? analysis ``Rule.case 3).isSome then
        abort s m!"the proof has a case outside the analysis of{indentExpr a[1]!}"
      return false
    let (same, equation?) ← analyzes way args[major]! a[1]!
    unless same do
      report s m!"the text considers how{indentExpr a[1]!}\nwas derived, but the proof how\
        {indentExpr args[major]!}\nwas"
    let targets := args.extract (info.numParams + 1) (major + 1)
    analyzing way inverted target a[1]! args[major]! equation? fun of? => do
    -- The equation of an expression with its value is the latest fact of each of its cases.
    namingEquation way equation? `this fun way => do
    for (constructor, k) in info.ctors.zipIdx do
      let position := major + 1 + k
      forEachCase (← way.intoCase analysis position) args[position]! fun inner marked goal proof => do
        unless marked == k do
          abort s m!"the proof marks the case of rule {constructor} as one of rule {marked}"
        -- The rule's fields, each the variable that it is in the case, if the analysis leaves it one.
        let own := way.ruleOwn inner
        inCase inner own targets (← saidByRule analysis k own #[of?]) <|
          whereApart { outer, variables := (replaced?.bind (·[k]?)).getD #[] } <|
          walkCase inner (inner.bound.extract way.bound.size) (way.knownIn inner) k (own.map inner.variable?) goal proof
    return true
  checkCaseItems caseItems (← claimed.get)
    m!"the rules that can derive the statement inverted"
  -- An unfolding left to each case changes some case (`elabUnfoldingCases`).
  if let some unfolding := caseUnfolding? then
    unless ← unfoldedSome.get do report s unfolding.unchangedMessage
  afterClose after pending

/-- The claims and cases of a simultaneous induction by `r`, applied as `recApp` to its motives and
its rules (`args`): each claim the statement of one motive, found by its statement, every other
motive `True` of every value, whose rules the proof proves with no case; each case of the text
names its rule, its induction hypotheses named after their claims, `(b) for t`, each walked in
`lctx` with what its rule binds on the `way`; and some case uses an induction hypothesis. Where the induction
is on the claims' values, `named?` is their name, which each claim binds. The induction takes `apart` apart. The claims
are read at the goal `target`. Returns, in the text's order, each claim's motive, by number, and the claim. -/
partial def walkSimultaneousCases (s : Syntax) (caseItems : List Syntax)
    (claimed : IO.Ref (Array (Syntax × Nat))) (r : Cases.SimultaneousElim) (way : Cases.Way) (recApp : Expr)
    (lctx : LocalContext) (apart : Apart) (parts : Bool) (target : Goal) (pending : Nat) :
    ValidateM (Array Nat × Array Expr) := do
  let args := recApp.getAppArgs
  let firstMinor := r.numParams + r.numMotives
  let motives := args.extract r.numParams firstMinor
  -- Each claim concerns the type of one motive, found by its binders; the motive is its
  -- statement, or, where several claims concern the type, which only the goal's parts may, the
  -- conjunction of theirs.
  let mut labels : Array (Array Char) := Array.replicate motives.size #[]
  let mut stated : Array (Array Expr) := Array.replicate motives.size #[]
  -- Each claim as the text writes it, where letters are read.
  let mut written : Array (Array (Option Expr)) := Array.replicate motives.size #[]
  let mut order := #[]
  let mut claims := #[]
  -- A principle's claims state its motives in its order (`assignClaimMotives`).
  let ordered := !r.ruleNames.isEmpty
  for (label, claimStx) in simultaneousClaims s do
    let some c := label.toString.toList.head? | continue
    let claim ← try elabHere claimStx (some (mkSort .zero))
      catch e => do report claimStx e.toMessageData; continue
    let mut concerns := false
    let first := if ordered then (order.back?.map (· + 1)).getD 0 else 0
    for i in [first:motives.size] do
      if !parts && !labels[i]!.isEmpty then continue
      let motiveType ← inferType motives[i]!
      let arity ← lambdaTelescope motives[i]! fun xs _ => pure xs.size
      let candidate? ← forallBoundedTelescope claim arity fun ys body => do
        unless ys.size == arity do return none
        let candidate ← mkLambdaFVars ys body
        let typed : TermElabM Bool :=
          withoutModifyingState (isDefEq (← inferType candidate) motiveType)
        if ← typed then return some candidate else return none
      if let some candidate := candidate? then
        labels := labels.modify i (·.push c)
        stated := stated.modify i (·.push candidate)
        let written? ← asWritten claimStx target (some (mkSort .zero)) (ofClaim := true)
        written := written.modify i (·.push (written?.map ownWords))
        order := order.push i
        claims := claims.push claim
        concerns := true
        break
    unless concerns do
      report claimStx m!"the claim ({c}) is the statement of no motive of the proof's \
        induction:{indentExpr claim}"
  -- The parameters of the recursor's types as the text writes them.
  let parameters? ← if r.numParams == 0 then pure (if (← read).readsText then some #[] else none) else
    written.flatten.findSomeM? fun claim? => claim?.bindM fun claim => inText (r.parametersOf? claim)
  for i in [:motives.size] do
    let statement? ← match stated[i]!.toList with
      | [] => pure none
      | [m] => pure (some m)
      | first :: _ => some <$> lambdaTelescope first fun ys _ =>
          mkLambdaFVars ys (Cases.conjunctionOf (stated[i]!.toList.map (·.beta ys)))
    let some statement := statement? | continue
    let same : TermElabM Bool := withoutModifyingState (isDefEq motives[i]! statement)
    unless ← same do
      let which := ", ".intercalate (labels[i]!.toList.map fun c => s!"({c})")
      report s m!"the claims {which} are not the statement of the proof's induction's motive:\
        {indentExpr motives[i]!}"
  -- Every other motive is `True` of every value, and its rules are proved with no case.
  for i in [:motives.size] do
    unless labels[i]!.isEmpty do continue
    let trivial ← lambdaTelescope motives[i]! fun _ body => pure (body.isConstOf ``True)
    unless trivial do
      report s m!"the proof's induction has a motive no claim states:{indentExpr motives[i]!}"
  let hypotheses ← IO.mkRef 0
  let used ← IO.mkRef false
  -- The types of the values whose rules each `Case` names, which must be one.
  let named ← IO.mkRef (#[] : Array (Syntax × Expr))
  for j in [:r.numMinors] do
    let some minor := args[firstMinor + j]? | abort s m!"the recursor is applied to no rule {j}"
    unless (minor.find? (·.isAppOfArity ``Rule.case 3)).isSome do
      if (minor.find? fun x => x.isConst && (`Arta.Rule).isPrefixOf x.constName!).isSome then
        report s m!"the proof gives rule {j} of the induction a proof the text does not give"
      continue
    forEachCase (← way.intoCase recApp (firstMinor + j)) minor fun inner marked goal proof => do
      unless marked == j do abort s m!"the proof marks the case of rule {j} as one of rule {marked}"
      let bound := inner.bound.extract way.bound.size
      let own := way.ruleOwn inner
      -- The case's context: `lctx`, with what the rule binds.
      let current ← getLCtx
      let (base, missing) := Cases.asNamed apart.outer apart.variables <|
        bound.foldl (init := lctx) fun l b => match current.find? b.fvarId! with
          | some d => l.addDecl d
          | none => l
      let alt ← Cases.simultaneousAltOf recApp r j own (bound.filter (!own.contains ·)) labels
      for c in caseItems do
        unless c.getKind == ``Arta.caseSentence do continue
        let names? ← withLCtx base (instancesIn base (← getLocalInstances)) do
          try leavingNoTrace (Cases.patternNames? (casePattern c) alt)
          catch error => Unanswered.rethrow error; pure none
        if names?.isSome then
          let type ← instantiateMVars (← inferType alt.value)
          unless (← named.get).contains (c, type) do named.modify (·.push (c, type))
      -- What the rule says of its case, whose values are the text's where the parameters are.
      let said? ← parameters?.bindM fun parameters => inText <| leavingNoTrace do
        let recApp := mkAppN recApp.getAppFn (parameters ++ args.extract r.numParams)
        Unanswered.trial? (Cases.simultaneousAltOf recApp r j own #[] #[])
      besideMissing missing <| inCase inner own #[] { types := (said?.map (·.types)).getD #[] } do
      let some item ← withLCtx base (instancesIn base (← getLocalInstances)) do
          caseItemFor caseItems (← claimed.get) alt (defaultCaseNames alt (← namesHere)) (induction := true)
        | report s m!"the proof has a case for rule {alt.name}, but the text gives none"
      claimed.modify (·.push (item.sentence, item.pattern))
      -- The case proves the claims of the motive that its rule concludes.
      let claims? := (alt.motive?.bind (written[·]?)).bind (·.toList.mapM id)
      let ihs := (alt.binders.zip alt.isHypothesis).filterMap fun (b, ih) => if ih then some b else none
      hypotheses.modify (· + ihs.size)
      if ihs.any ((← dependencyView (withoutUnusedClaims proof)).containsFVar ·.fvarId!) then used.set true
      let caseLctx := namedAs base alt.binders item.names
      recordCase item.sentence (← Cases.recursorRuleCtor r j)
        (caseBinderNames caseLctx bound) none base item.pattern (matchedRule? := alt.name)
      let c := item.sentence
      let site? ← if c.getKind == ``Arta.caseSentence then
          Blocks.blockSite? .case c (caseBlock c) else pure none
      -- `In … , S` cites, as the induction hypotheses, the case's own, as for an induction.
      let record ← IO.mkRef ({ current := #[] } : EachCaseHypotheses)
      let names := ihs.map fun b => (caseLctx.find? b.fvarId!).map (·.userName) |>.getD .anonymous
      let left ← withLCtx caseLctx (instancesIn caseLctx (← getLocalInstances)) do
        -- The case is the record's innermost induction in it (`ArtaReader.Hygiene`).
        let frame ← Hygiene.caseFrameHere (← Hygiene.siteOf s .missing) (ihs.map (·.fvarId!))
        Hygiene.withCaseFrame (some frame) <| besideNamesOf item.patterns <|
          claimedOf claims? (said?.getD alt).values.toList said?.isSome fun written? => do
          let goal := Goal.of goal written?
          besideBlock (pending + laterItems caseItems c) <|
            if c.getKind == ``Arta.eachCaseSentence then
              withEachCaseHypotheses (ihs.map (·.fvarId!)) names record
                (walk item.sentences proof goal 0)
            else withWalkedBlock site? item.sentences goal (walk item.sentences proof goal 0)
      if let s' :: _ := left then report s' m!"the case's block continues past its proof"
  if (← hypotheses.get) > 0 && !(← used.get) then
    report s m!"the proof does not use an induction hypothesis: no case does, so the \
      induction is a case analysis"
  for c in caseItems do
    let types := (← named.get).filterMap fun (c', t) => if c' == c then some t else none
    if types.size > 1 then
      let shown ← types.mapM fun t => return s!"`{← ppExpr t}`"
      report (casePattern c) m!"this case names a rule of several types of the induction, \
        {" and ".intercalate shown.toList}: say which by the type of its value, as \
        `Case ([] : {toString (← ppExpr types[0]!)})`"
  return (order, claims)

/-- `We prove the following simultaneously, by induction on x, y and z using P:` and its claims, then
a `Case` for each rule of a claimed motive: `Rule.simultaneous` around the principle `P` the text
cites, applied to the values the text names, which the marker records, and generalizing nothing; its
motives the claims, each found among them by its statement, every other `True` of every value,
whose rules the proof proves with no case; each case of the text names its rule; and some case
uses an induction hypothesis. -/
partial def walkSimultaneousBy (s : Syntax) (targets : Array Syntax) (principle : Syntax)
    (rest : List Syntax) (a : Array Expr) (target : Goal) (pending : Nat) : ValidateM (List Syntax) := do
  let some values := Cases.markerTargets a[1]! targets.size
    | abort s m!"the text names {targets.size} values the induction is on, but the proof's \
        induction is on{indentExpr a[1]!}"
  for (written, value) in targets.zip values do
    compareText s written "variable inducted on" value (some (← inferType value)) (ofVariable := true)
  let name ← try realizeGlobalConstNoOverload principle
    catch e => abort principle e.toMessageData
  let r ← try Cases.SimultaneousElim.ofPrinciple name catch e => abort principle e.toMessageData
  let apart ← takenApart targets values target
  let (caseItems, after) := rest.span isCaseItem
  let claimed ← IO.mkRef (#[] : Array (Syntax × Nat))
  let found ← underApplication { outer := ← getLCtx } (·.isAppOf r.name) a[3]! fun way app => do
    let args := app.getAppArgs
    let firstMinor := r.numParams + r.numMotives
    let arity := firstMinor + r.numMinors + r.numTargets
    unless args.size == arity do
      report s m!"the induction generalizes what the text does not name"
    let majors := args.extract (firstMinor + r.numMinors) arity
    for (major, value) in majors.zip values do
      unless ← isOneThing major value do
        report s m!"the induction is on{indentExpr major}\nnot on the text's{indentExpr value}"
    -- The cases are read without the values, which each case binds again.
    let erased := values.filter (·.isFVar)
    let lctx ← eraseWithDependents (← getLCtx) (erased.map (·.fvarId!))
    discard <| withRetainedNumbering <|
      walkSimultaneousCases s caseItems claimed r way app lctx apart false target pending
  if found.isNone then
    abort s m!"the text uses simultaneous induction by {name}, but the proof applies no {name}"
  checkCaseItems caseItems (← claimed.get) m!"the rules of the motives the claims state"
  afterClose after pending

/-- `We prove the following simultaneously, by induction on h:` and its claims, where the claims
are the parts of the goal, each binding `h` as its value, then a `Case` for each
rule of every type a claim concerns: `Rule.simultaneousParts` around the conjunction's proof, each
part's by its claim's type's recursor, the recursors of one block, applied to the same motives and
cases and to nothing more. -/
partial def walkSimultaneousParts (s : Syntax) (rest : List Syntax) (a : Array Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let .derivations judgments := simultaneousSubjectOf s
    | abort s m!"the text inducts on values, but the proof proves the goal's parts by \
        `Rule.simultaneousParts`"
  let conjunction ← instantiateMVars a[0]!
  let count := (simultaneousClaims s).size
  let some proofs := conjunctionProofs (← instantiateMVars a[1]!) count
    | abort s m!"the proof of the claims is not a conjunction of {count} proofs"
  let some firstProof := proofs.head? | abort s m!"a simultaneous induction states a claim"
  let some (.recInfo r) := (← getEnv).find? (Cases.partRecursorName firstProof)
    | abort s m!"the proof of the first claim applies no recursor:{indentExpr firstProof}"
  let arity := r.numParams + r.numMotives + r.numMinors
  let some (first, _) := Cases.partRecursor? firstProof arity
    | abort s m!"the proof of the first claim applies no recursor:{indentExpr firstProof}"
  let cores := proofs.map (Cases.partRecursor? · arity)
  for (proof, core?) in proofs.zip cores do
    unless core?.any (·.1.getAppArgs == first.getAppArgs) do
      report s m!"the claims' proofs do not apply their recursors to the same motives and cases, \
        and to nothing more:{indentExpr proof}"
  let (caseItems, after) := rest.span isCaseItem
  let claimed ← IO.mkRef (#[] : Array (Syntax × Nat))
  -- The cases are read in the context, which the induction leaves as it is.
  let outer ← getLCtx
  let (order, claims) ←
    walkSimultaneousCases s caseItems claimed r { outer } first outer { outer, variables := #[] } true
      target pending
  -- The head names the judgment of each motive the claims concern, in the order they first
  -- concern it, each once.
  let motives := first.getAppArgs.extract r.numParams (r.numParams + r.numMotives)
  let concerned := order.toList.eraseDups
  let subjects ← concerned.mapM fun k => do
    let some i := order.idxOf? k | throwError "no claim concerns motive {k}"
    let arity ← lambdaTelescope motives[k]! fun ys _ => pure ys.size
    forallBoundedTelescope claims[i]! arity fun ys _ => do
      let some value := ys.back? | throwError "a claim binds no value"
      mkLambdaFVars ys.pop (← inferType value)
  let named ← judgments.toList.mapM fun j => do
    try some <$> elabJudgment j catch e => do report j e.toMessageData; pure none
  let agrees : TermElabM Bool := withoutModifyingState do
    unless subjects.length == named.length do return false
    for (subject, judgment?) in subjects.zip named do
      let some judgment := judgment? | return false
      unless ← isDefEq subject judgment do return false
    return true
  unless ← agrees do
    report s[9] m!"the head does not name, in the order the claims first concern them, each once, \
      the judgments whose derivations they concern:{indentD (" and ".intercalate (← subjects.mapM
        fun e => lambdaTelescope e fun _ b => return toString (← ppExpr b)))}"
  -- Each claim proved by its type's recursor, in the order of the claims.
  let recursors ← Cases.blockRecursors r
  let labels := (simultaneousClaims s).map (·.1)
  for (((core?, k), label), i) in ((cores.zip order.toList).zip labels.toList).zipIdx do
    let some (core, path) := core? | continue
    let applied := core.getAppFn.constName!
    unless recursors[k]? == some applied do
      report s m!"the proof of claim ({label}) applies {applied}, not its type's recursor \
        {recursors[k]?.getD .anonymous}"
    -- Where several claims concern the type, the claim's part of what the recursor proves.
    let shared := order.count k
    unless path == Cases.partPath ((order.extract 0 i).count k) shared do
      report s m!"the proof of claim ({label}) is not its part of what {applied} proves"
  -- The goal: the conjunction of the claims, in order.
  let parts : TermElabM Bool :=
    withoutModifyingState (isDefEq conjunction (Cases.conjunctionOf claims.toList))
  unless ← parts do
    report s m!"the claims are not, in order, the parts of the goal{indentExpr conjunction}"
  checkCaseItems caseItems (← claimed.get) m!"the rules of the types the claims concern"
  afterClose after pending

/-- `We prove the following simultaneously, by induction on h:` and its claims, then a `Case`
for each rule of every type a claim concerns: `Rule.simultaneous h` around the recursor of `h`'s
type, applied to `h` and generalizing nothing, its motives the claims, each found among them by
its statement, every other motive `True` of every value, whose rules the proof proves with no
case; each case of the text names its rule, its induction hypotheses named after their claims,
`(b) for t`; and some case uses an induction hypothesis. Where the claims are the parts of the
goal, `walkSimultaneousParts`. -/
partial def walkSimultaneous (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  if let some a ← openingArgs? s term ``Rule.simultaneousParts 2 then
    return ← walkSimultaneousParts s rest a target pending
  let some a ← openingArgs? s term ``Rule.simultaneous 4
    | abort s m!"the text uses simultaneous induction, but the proof applies no \
        `Rule.simultaneous`:{indentExpr term}"
  let inducted ← match simultaneousSubjectOf s with
    | .value inducted => pure inducted
    | .principle targets principle => return ← walkSimultaneousBy s targets principle rest a target pending
    | .derivations _ =>
      abort s m!"the text inducts on the derivations its claims concern, but the proof applies \
        `Rule.simultaneous` to a variable"
  compareText s inducted "variable inducted on" a[1]! (some (← inferType a[1]!)) (ofVariable := true)
  let h ← instantiateMVars a[1]!
  let r ← try Cases.simultaneousRecursor h catch e => abort s e.toMessageData
  let apart ← takenApart #[inducted] #[h] target
  let (caseItems, after) := rest.span isCaseItem
  let claimed ← IO.mkRef (#[] : Array (Syntax × Nat))
  let found ← underApplication { outer := ← getLCtx } (·.isAppOf r.name) a[3]! fun way recApp => do
    let args := recApp.getAppArgs
    let firstMinor := r.numParams + r.numMotives
    let arity := firstMinor + r.numMinors + r.numIndices + 1
    unless args.size == arity do
      report s m!"the induction generalizes what the text does not name"
    let some major := args[arity - 1]? | abort s m!"the recursor is applied to no value"
    unless ← isOneThing major h do
      report s m!"the induction is on{indentExpr major}\nnot on the text's{indentExpr h}"
    -- The cases are read without the value and its indices, which each case binds again.
    let erased := (#[h] ++ args.extract (firstMinor + r.numMinors) (arity - 1)).filter (·.isFVar)
    let lctx ← eraseWithDependents (← getLCtx) (erased.map (·.fvarId!))
    discard <| withRetainedNumbering <|
      walkSimultaneousCases s caseItems claimed r way recApp lctx apart false target pending
  if found.isNone then
    abort s m!"the text uses simultaneous induction on{indentExpr h}\nbut the proof applies no \
      {r.name}"
  checkCaseItems caseItems (← claimed.get) m!"the rules of the types the claims concern"
  afterClose after pending

/-- The text's case for a computation's branch `alt`, which knows `known`: the
first `Case` not yet `claimed` whose patterns are the branch's, and whose stated
conditions, each whole, the case knows, with the names it gives the branch's binders, and those that its premises give
(`premiseNamesHere`); or else `In each case` or `In each remaining case`. -/
partial def computationItemFor (items : List Syntax) (claimed : Array (Syntax × Nat))
    (alt : Cases.Alt) (known : Array Expr) :
    ValidateM (Option (Syntax × Array Name × Array (FVarId × Name))) := do
  for c in items do
    unless c.getKind == ``Arta.caseSentence && !claimed.contains (c, 0) do continue
    let names? ← try leavingNoTrace (Cases.computationPatternNames? (casePatterns c) alt)
      catch error => Unanswered.rethrow error; pure none
    let some names := names? | continue
    if (caseClause c).getNumArgs == 0 then return some (c, names, #[])
    -- The premises are read where the patterns' names are the branch's binders'.
    let given? ← try
        some <$> withLCtx (namedAs (← getLCtx) alt.binders names) (← getLocalInstances)
          (premiseNamesHere (caseClause c) known alt.binders (whole := true))
      catch error => Unanswered.rethrow error; pure none
    if let some given := given? then return some (c, names, given)
  for c in items do
    if c.getKind == ``Arta.eachCaseSentence then
      if let .each _ := caseSelectionOf c then return some (c, #[], #[])
  return none

/-- `We consider how f x was computed`, then a `Case` for each branch that remains:
`Rule.computation` around `f`'s functional cases principle, `f.fun_cases_unfolding`, at the
text's computation, each case marked `Rule.case k` after the branch's binders and the hypotheses
the analysis generalized, introduced again. Each case of the text gives the branch's patterns of
the arguments `f` matches on, and may state, each whole, conditions the branch tests; the values
its patterns and premises name are named so. A case the proof omits is one a hypothesis makes
visibly impossible, found so again here. -/
partial def walkComputation (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal)
    (pending : Nat) : ValidateM (List Syntax) := do
  let some a ← openingArgs? s term ``Rule.computation 4
    | abort s m!"the text considers how a value was computed, but the proof applies no \
        `Rule.computation`:{indentExpr term}"
  compareText s s[3] "computation considered" a[1]! (some (← inferType a[1]!))
  let value ← instantiateMVars a[1]!
  -- The computation as the text writes it, and the goal, open where it has the computation.
  let computation? := (← asWritten s[3] target none).filter fun computation =>
    computation.getAppFn.constName? == value.getAppFn.constName? &&
      computation.getAppNumArgs == value.getAppNumArgs
  let open? ← match ← target.writtenHere?, computation? with
    | some written, some computation => inText (some <$> kabstract written computation)
    | _, _ => pure none
  let .const f _ := value.getAppFn
    | abort s m!"the computation considered applies no definition:{indentExpr value}"
  let elimName := f ++ `fun_cases_unfolding
  let shape ← try Cases.computationShape elimName
    catch e => abort s m!"{f} has no functional cases principle: {e.toMessageData}"
  -- What is free in each case, the arguments that the definition matches on, as the text writes them.
  let written := (computation?.map (·.getAppArgs)).getD #[]
  let matched := (shape.callPos.zip written).filterMap fun (i, arg) => if shape.targetPos.contains i then some arg else none
  let apart : Apart := { outer := ← getLCtx, variables := matched.filterMap (·.consumeMData.fvarId?) }
  let (caseItems, after) := rest.span isCaseItem
  let claimed ← IO.mkRef (#[] : Array (Syntax × Nat))
  let found ← underApplication { outer := ← getLCtx } (·.isAppOf elimName) a[3]! fun way elimApp => do
    let args := elimApp.getAppArgs
    unless args.size ≥ shape.arity do
      abort s m!"{elimName} is applied to fewer arguments than it takes"
    -- The principle takes apart the text's computation.
    let call := mkAppN value.getAppFn (shape.callPos.map (args[·]!))
    unless ← isDefEq call value do
      report s m!"the proof takes apart{indentExpr call}\nnot the computation the text \
        considers,{indentExpr value}"
    let targets := shape.targetPos.map (args[·]!)
    -- The principle's arguments as the text writes them, where they are the computation's.
    let argsWritten? := computation?.map fun computation =>
      (shape.callPos.zip computation.getAppArgs).foldl (fun args (i, arg) => args.set! i arg) args
    -- What the analysis generalizes: each hypothesis mentions the computation, an argument it
    -- takes apart, or one generalized before it.
    let reverted := args.extract shape.arity args.size
    let mut sources := targets
    for x in reverted do
      let type ← instantiateMVars (← inferType x)
      let mentions := type.hasAnyFVar (fun y => sources.contains (.fvar y)) ||
        (← kabstract type value).hasLooseBVars
      unless x.isFVar && mentions do
        report s m!"the analysis generalizes{indentExpr x}\nwhich mentions neither the \
          computation nor an argument it takes apart"
      sources := sources.push x
    let cleared := (targets ++ reverted).filter (·.isFVar) |>.map (·.fvarId!)
    let lctx ← eraseWithDependents (← getLCtx) cleared
    withRetainedNumbering <| withLCtx lctx (instancesIn lctx (← getLocalInstances)) do
    for k in [:shape.cases.size] do
      let position := shape.motivePos + 1 + k
      let some minor := args[position]? | abort s m!"{elimName} is applied to no case {k}"
      forEachCase (← way.intoCase elimApp position) minor fun inner marked goal proof => do
        unless marked == k do abort s m!"case {k} of the principle is marked as case {marked}"
        let bound := inner.bound.extract way.bound.size
        let alt ← Cases.computationAltOf elimApp shape k (way.ruleOwn inner)
        -- A case whose `if`s the branch decides begins where they are reduced, at
        -- `Rule.reduced`; one the proof then omits must be one whose goal
        -- the reduction closes, or that a hypothesis then makes visibly impossible, found so
        -- again here.
        let omittedReduced? ← underApplication inner (·.isAppOfArity ``Rule.reduced 2) proof fun _ r => do
          unless r.appArg!.isAppOfArity ``Rule.omitted 2 do return false
          let refuted : TermElabM Bool := withoutModifyingState do
            let g ← mkFreshExprMVar goal
            let some lemmas ← decidedIfs g.mvarId! | return false
            match ← rewriteIfsWith g.mvarId! lemmas none with
            | some (g', _) => return (← refuteByHypothesis? g').isSome
            | none => return true
          unless ← refuted do
            report s m!"the proof omits branch {alt.name}, whose goal its decided `if`s do not \
              close and which no hypothesis then makes impossible:{indentExpr goal}"
          return true
        if omittedReduced? == some true then return
        -- A case the proof omits must be one a hypothesis makes visibly impossible.
        if proof.consumeMData.isAppOfArity ``Rule.omitted 2 then
          let refuted : TermElabM Bool := withoutModifyingState do
            let g ← mkFreshExprMVar goal
            return (← refuteByHypothesis? g.mvarId!).isSome
          unless ← refuted do
            report s m!"the proof omits branch {alt.name}, which no hypothesis makes \
              impossible:{indentExpr goal}"
          return
        -- What the branch computes is made of the principle's arguments, here the text's.
        let written? ← argsWritten?.bindM fun args => inText <| leavingNoTrace <| Unanswered.trial? <|
          Cases.computationAltOf (mkAppN elimApp.getAppFn args) shape k alt.binders
        let targetsWritten := (argsWritten?.map fun args => shape.targetPos.map (args[·]!)).getD #[]
        let said : Cases.SaidCase := match written? with
          | some alt => { types := alt.types, values := alt.values.map some }
          | none => {}
        whereApart apart <| inCase inner alt.binders targetsWritten said do
        let some (c, names, renames) ← computationItemFor caseItems (← claimed.get) alt (way.knownIn inner)
          | report s m!"the proof has a case for branch {alt.name} of {f}'s definition, but the \
              text gives none"
        claimed.modify (·.push (c, 0))
        let mut caseLctx := namedAs (← getLCtx) alt.binders names
        -- A premise may name again a value the patterns named, as `stored` the `written` of
        -- `where parse x = some stored, and written = stored`, which the principle unified.
        let mut aliases := #[]
        for (fvarId, name) in renames do
          let previous := (caseLctx.find? fvarId).map (·.userName)
          if let some pattern := previous then
            if names.contains pattern && pattern != name then aliases := aliases.push (pattern, fvarId)
          caseLctx := Cases.naming caseLctx fvarId name
        -- A premise can name a value that the patterns left implicit. Record that actual
        -- binder's source name too, rather than the inaccessible name in the kernel lambda.
        recordCase c alt.name (caseBinderNames caseLctx bound) none (← getLCtx) (aliases := aliases)
        let isCase := c.getKind == ``Arta.caseSentence
        let sentences := if isCase then Blocks.sentencesOf (caseBlock c) else bodySentences c
        let site? ← if isCase then Blocks.blockSite? .case c (caseBlock c) else pure none
        -- Each hypothesis whose decided `if`s the case rewrote is bound again under its name,
        -- as the elaborator restated it.
        let walkText (proof : Expr) (goal : Goal) : ValidateM (List Syntax) :=
          withWalkedBlock site? sentences goal (walk sentences proof goal 0)
        let goal := Goal.of goal do return (← open?).instantiate1 (← written?).value
        let reduce (g : MVarId) : MetaM (Option MVarId) := do
          let some lemmas ← decidedIfs g | return none
          return (← rewriteIfsWith g lemmas none).map (·.1)
        let left ← withLCtx caseLctx (← getLocalInstances) <|
          besideNamesOf (if isCase then casePatterns c else #[]) <| besideBlock (pending + laterItems caseItems c) do
            match ← underApplication inner (·.isAppOfArity ``Rule.reduced 2) proof fun way r => do
                let reduced ← goal.reducedBy r.appFn!.appArg! reduce
                withRestatements way r.appArg! fun rest => walkText rest reduced with
            | some left => pure left
            | none => walkText proof goal
        if let s' :: _ := left then report s' m!"the case's block continues past its proof"
  if found.isNone then
    abort s m!"the text considers how{indentExpr value}\nwas computed, but the proof applies no \
      {elimName}"
  checkCaseItems caseItems (← claimed.get) m!"the branches of {f}'s definition that remain"
  afterClose after pending

/-- Whether an `enumeratedCases` splits on a proposition by the excluded middle, as the elaborator
decides it: it gives no reason, and its second formula is the negation of its first. -/
partial def splitsProposition (s : Syntax) : ValidateM Bool := do
  let some (p, q) := unjustifiedPair? s | return false
  let negates : TermElabM Bool := leavingNoTrace do
    try isNegationOf (← elabHere q (some (mkSort .zero))) (← elabHere p (some (mkSort .zero)))
    catch _ => pure false
  negates

/-- `We consider the cases p, q, and r`, or `We consider the cases of h` for a disjunction `h`,
then a `Case` for each disjunct in order: `Rule.disjunctionCases` around `Or.elim`, each case
marked `Rule.case k` after its supposition `this`. Each case of the text must state its
disjunct, and its proof must use it. The listed cases, `items?`, must be the disjunction's,
and its justification must use what the sentence cites. A split `ofProposition`, `the cases p and
¬ p` with no reason, is by the excluded middle, and each of its cases begins where its `if`s are
reduced. -/
partial def walkDisjunction (s : Syntax) (items? : Option (Array Syntax)) (rest : List Syntax)
    (term : Expr) (target : Goal) (pending : Nat) (ofProposition := false) :
    ValidateM (List Syntax) := do
  let some a ← openingArgs? s term ``Rule.disjunctionCases 4
    | abort s m!"the text considers the cases of a disjunction, but the proof applies no \
        `Rule.disjunctionCases`:{indentExpr term}"
  -- An unfolding left to each case, which a disjunction's cases never make (`elabUnfoldingCases`
  -- finds it changes none); the walks within see none.
  if let some unfolding := (← read).caseUnfolding? then report s unfolding.unchangedMessage
  withReader ({ · with caseUnfolding? := none }) do
  -- The cases a list gives, the last of them the rest of the disjunction.
  let disjuncts : Array Expr := match items? with
    | some items => Cases.disjunctsUpTo a[0]! items.size
    | none => Cases.disjunctsOf a[0]!
  match items? with
  | some items =>
    unless items.size == disjuncts.size do
      report s m!"the text lists {items.size} cases, but the proof's disjunction has \
        {disjuncts.size}:{indentExpr a[0]!}"
    for (item, disjunct) in items.zip disjuncts do compareText s item "case" disjunct
    if ofProposition then
      unless a[1]!.consumeMData.isAppOf ``Classical.em do
        report s m!"the text gives no reason, so its cases are a proposition and its negation, by \
          the excluded middle, but the proof is by{indentExpr a[1]!}"
    else reportUnusedCitation s a[1]! (← Numbering.resolveCitations (citedTerms s[6]))
  | none =>
    -- A disjunction that the text knows is none by the excluded middle, whose cases it names itself.
    if a[1]!.consumeMData.isAppOf ``Classical.em then
      report s m!"the proof is by the excluded middle, so the text names both cases, `the cases p \
        and ¬ p`"
    else compareText s s[5] "disjunction" a[1]! (formula := false)
  -- A case of a proposition begins where its `if`s are reduced, at `Rule.reduced`: `reduced` is the goal
  -- that the proof records there.
  let walkCase (way : Cases.Way) (ref : Syntax) (sentences : List Syntax) (proof : Expr) (goal : Goal)
      (reduced : Expr → ValidateM Goal) : ValidateM (List Syntax) := do
    let site? ← if ref.getKind == ``Arta.caseSentence then
        Blocks.blockSite? .case ref (caseBlock ref)
      else pure none
    if !ofProposition then
      return ← withWalkedBlock site? sentences goal (walk sentences proof goal 0)
    -- Each hypothesis whose `if`s the case rewrote is bound again under its name, as the
    -- elaborator restated it.
    let some left ← underApplication way (·.isAppOfArity ``Rule.reduced 2) proof fun way r => do
        let goal ← reduced r.appFn!.appArg!
        withRestatements way r.appArg! fun rest =>
          withWalkedBlock site? sentences goal (walk sentences rest goal 0)
      | abort ref m!"the case of the proposition is not marked where its text begins"
    return left
  -- The text's cases: `Case`s, which take the disjunction's cases in order, each stating its
  -- disjunct; `In the case p, S` and `In the cases p and q, S`, which take the cases whose
  -- disjuncts they state, in any order among the `Case`s; and `In each case, S` or `In each
  -- remaining case, S`, which takes the rest. Each takes its cases as the elaborator gives
  -- them, in the text's order, among the cases the proof does not omit.
  let (caseItems, after) := rest.span isCaseItem
  let givenRef ← IO.mkRef (#[] : Array Nat)
  let way : Cases.Way := { outer := ← getLCtx }
  forEachCase way a[3]! fun way k _ proof => do
    if ofProposition then
      if (← underApplication way (·.isAppOfArity ``Rule.reduced 2) proof fun _ r =>
          pure (r.appArg!.isAppOfArity ``Rule.omitted 2)) == some true then return
    givenRef.modify (·.push k)
  let given ← givenRef.get
  -- Whether the text `p` states disjunct `k`.
  let states (p : Syntax) (k : Nat) : ValidateM Bool := do
    let some disjunct := disjuncts[k]? | return false
    let same : TermElabM Bool := leavingNoTrace do
      try isDefEq (← elabHere p none) disjunct catch _ => pure false
    same
  let mut assigned : Std.HashMap Nat (Syntax × Nat) := {}
  let mut claimed : Array (Syntax × Nat) := #[]
  for c in caseItems do
    if c.getKind == ``Arta.caseSentence then
      if let some k := given.find? (!assigned.contains ·) then
        assigned := assigned.insert k (c, 0)
        claimed := claimed.push (c, 0)
    else match caseSelectionOf c with
      | .named patterns =>
        for (p, j) in patterns.zipIdx do
          let unassigned := given.filter (!assigned.contains ·)
          if let some k ← unassigned.findM? (states p ·) then
            assigned := assigned.insert k (c, j)
            claimed := claimed.push (c, j)
      | .each _ =>
        for k in given do
          unless assigned.contains k do
            assigned := assigned.insert k (c, 0)
            unless claimed.contains (c, 0) do claimed := claimed.push (c, 0)
  forEachCase way a[3]! fun way k goal proof => do
    -- The case supposes its disjunct, by the variable that the side of the disjunction binds.
    let some this := way.premises.reverse.findSome? (·.own.back?)
      | abort s m!"a case of the disjunction supposes nothing"
    let some disjunct := disjuncts[k]? | abort s m!"the proof has a case for no disjunct, {k}"
    unless ← isDefEq (← inferType this) disjunct do
      abort s m!"the proof's case for{indentExpr disjunct}\nsupposes{indentExpr (← inferType this)}"
    withLCtx (namedAs (← getLCtx) #[this] #[`this]) (← getLocalInstances) do
    -- A case of a proposition the proof omits must be one its hypotheses visibly refute once
    -- its `if`s are reduced, or whose goal they close, found so again here; it takes no case
    -- of the text.
    if ofProposition then
      let omitted? ← underApplication way (·.isAppOfArity ``Rule.reduced 2) proof fun _ r => do
        unless r.appArg!.isAppOfArity ``Rule.omitted 2 do return false
        -- The rewriting of the case's `if`s leaves no binder in the proof.
        unless ← Accounted.needsNoText r.appFn!.appArg! this (k == 0) do
          report s m!"the proof omits a case of the proposition that no hypothesis makes \
            impossible and whose goal its `if`s do not close:{indentExpr disjunct}"
        return true
      if omitted? == some true then return
    let some (c, patternIndex) := assigned[k]?
      | report s m!"the proof has a case for{indentExpr disjunct}\nbut the text gives none"
    recordCase c .anonymous #[] (some disjunct) (← getLCtx) patternIndex
      (branchIndex? := some k)
    let isCase := c.getKind == ``Arta.caseSentence
    if isCase then
      compareText c (casePattern c) "case" (← inferType this)
      if (caseClause c).getNumArgs != 0 then
        report (caseClause c) m!"only a case of an inversion states what its rule's premises \
          give, and of an expression its equation"
    unless (withoutUnusedClaims proof).containsFVar this.fvarId! do
      report c (if isCase then m!"the proof of this case does not use its supposition"
        else m!"the proof of a case does not use its supposition")
    -- `Case (h) p` names the supposition.
    let here ← getLCtx
    let lctx := match (if isCase then caseLabel? c else none) with
      | some label => Cases.naming here this.fvarId! label
      | none => here
    -- What the text says that the case supposes: as the case states it, or else the analysis. The second case of a
    -- proposition is its negation, whichever way the text states that.
    let supposed? : Option Syntax ←
      if ofProposition && k == 1 then some <$> `(¬ $(⟨(items?.bind (·[0]?)).getD s[5]⟩))
      else match (if isCase then none else some (caseSelectionOf c)), items? with
        | none, _ => pure (some (casePattern c))
        | some (.named patterns), _ => pure patterns[patternIndex]?
        | some (.each _), some items => pure items[k]?
        | some (.each _), none => pure none
    alongWay way do
    saying this (← supposed?.bindM (typeSaid · target)) do
    let goal := target.restated goal
    -- Read before the supposition has its label's name.
    let reduced (recorded : Expr) : ValidateM Goal := do
      withLCtx here (← getLocalInstances) <| goal.reducedBy recorded fun g => do
        (← rewriteIfsBy g (k == 0)).mapM fun (g, _) => reduceMatches g
    let left ← withLCtx lctx (← getLocalInstances) <| besideBlock (pending + laterItems caseItems c) <|
      walkCase way c (if isCase then Blocks.sentencesOf (caseBlock c) else bodySentences c) proof goal
        reduced
    if let s' :: _ := left then report s' m!"the case's block continues past its proof"
  checkCaseItems caseItems claimed m!"the disjunction's cases"
  afterClose after pending

/-- `Without loss of generality, suppose p`: Mathlib's `wlog` term, whose branch under the
supposition `Rule.withoutLoss` marks. The rest of the text continues there, in the context
of the binders around the branch, which the search enters as it descends. -/
partial def walkWlog (s : Syntax) (rest : List Syntax) (term : Expr) (target : Goal) (pending : Nat)
    (reasons : WalkReasons := { sentence := s }) : ValidateM (List Syntax) := do
  checkAccounted s term
  let rec marked : Expr → Bool
    | .lam _ _ body _ | .letE _ _ _ body _ | .mdata _ body => marked body
    | e => (ruleArgs? e ``Rule.withoutLoss 3).isSome
  -- `wlog` binds the context again: a strong induction's hypothesis is still the record's.
  let before := (← getLCtx).foldl (fun ids d => ids.push d.fvarId) #[]
  -- The reduction's proof is the term outside the marked branch, which must use what the
  -- sentence cites.
  let cited ← Numbering.resolveCitations (citedTerms s[3])
  -- What the sentence's reasons cite (`By X, without loss of generality, …`), and their words,
  -- checked of the reduction's proof too.
  let reasonCited ← Numbering.resolveCitations (← reasons.resolved)
  unless cited.isEmpty && reasonCited.isEmpty && reasons.words.isEmpty do
    -- The marked branch without its proof, standing for a term of every variable in scope there,
    -- so that the arguments `wlog` passes to the branch, among them the reduction's proof, stay
    -- in the term rather than being dropped with the branch's now unused binders.
    let outside ← Meta.transform term (pre := fun e => do
      if (ruleArgs? e ``Rule.withoutLoss 3).isSome then
        return .done (mkAppN (mkConst ``True.intro) (← getLCtx).getFVars)
      return .continue)
    if let some c ← unusedCitation? outside cited (justificationsIn s) then
      report s (unusedCitationMessage c cited)
    for reason in reasonCited do
      unless ← usesCitation outside #[reason] (justificationsIn reasons.sentence) do
        report reasons.sentence m!"the justification does not use {reason}, which the sentence cites"
    reportWords reasons.words (← lastFact) (← recentFacts) (!reasonCited.isEmpty)
      (← inferType outside) outside
  -- The binders outside the marked branch are the eliminator's: available to read its term, but out of
  -- the source context's numbering.
  let found ← underApplication { outer := ← getLCtx } (·.isAppOfArity ``Rule.withoutLoss 3) term
      (kind := fun e => if marked e then .default else .implDetail) fun way branch => do
    let a := branch.getAppArgs
    Hygiene.carryStrong before
    compareText s s[2] "supposition" a[0]!
    -- The supposition is the binder around the branch that states it.
    let supposed ← way.bound.filterM fun x => do
      if (← x.fvarId!.getDecl).isImplementationDetail then return false
      withReducible (isDefEq (← inferType x) a[0]!)
    if !supposed.isEmpty && (← unusedIn a[2]! supposed) then
      report s m!"the proof does not use the supposition made without loss of generality"
    withLCtx (namedAs (← getLCtx) supposed.back?.toArray #[`this]) (← getLocalInstances) <| alongWay way do
      let branch := walk rest a[2]! (target.restated a[1]!) pending
      match supposed.back? with
      | some this => saying this (← typeSaid s[2] target) branch
      | none => branch
  let some remaining := found
    | abort s m!"the text assumes without loss of generality, but the proof has no branch \
        marked `Rule.withoutLoss`"
  return remaining

end

/-- Enable realizations for the definitions of this module that `value` uses, directly or through
one another, whose realizations are not enabled here. A `match` in a theorem's proof, as in a local
`Define`'s value, makes its matcher, and the matcher its `_sparseCasesOn`, on the proof's own
environment branch, where Lean enables their realizations; the theorem's environment afterwards has
the definitions but not that branch's realizations. A reader or a certificate that unfolds the
local afterwards asks for the matcher's equations, which Lean realizes only where they are enabled
(SE7's `mem_readsReadings`). -/
partial def enableUsedRealizations (value : Expr) : CoreM Unit :=
  discard <| visit value.getUsedConstants {}
where
  /-- Each of `cs` not `seen`, after the definitions it uses: a realization reads the environment
  in which it was enabled, so a matcher's `_sparseCasesOn` is enabled before the matcher. -/
  visit (cs : Array Name) (seen : NameSet) : CoreM NameSet :=
    cs.foldlM (init := seen) fun seen c => do
      if seen.contains c then return seen
      let env ← getEnv
      let some (.defnInfo info) := env.find? c | return seen.insert c
      unless (env.getModuleIdxFor? c).isNone && !env.areRealizationsEnabledForConst c do
        return seen.insert c
      let seen ← visit info.value.getUsedConstants (seen.insert c)
      enableRealizationsForConst c
      return seen

/-- What writes the statement of a theorem, and so the letters of its goal. -/
inductive StatementSource where
  /-- A heading's text, which is read again here. -/
  | text (body : Syntax)
  /-- The header of a `theorem`, `binders : type`, which Lean elaborates and is read again here. -/
  | header (signature : Syntax)
  /-- What a heading generates, as an instance's obligation, or the class of propositions that an `instance` is of: a
  definition writes it, and its ∃s have no letters. -/
  | generated

/-- The goal that a theorem of the type `type` states, as its statement writes it; not written where the statement
cannot be read, or states another type, which `validateCommand` reports. -/
def StatementSource.goal (source : StatementSource) (type : Expr) (sections : Array (Name × Name)) : TermElabM Goal := do
  let variables := (← readThe Term.Context).sectionFVars
  let (variables, uids) := (sections.filterMap fun (uid, _) => (variables.find? uid).map (·, uid)).unzip
  let read : TermElabM (Option Expr) ← match source with
    | .text body => pure do
      return (← StatementCheck.read body type variables uids).toOption.map (·.stated)
    | .header signature => pure do
      let stated ← StatementCheck.headerType signature
      return (← StatementCheck.overSections stated type variables uids).toOption.map (·.1)
    | .generated => return .of type type
  leavingNoTrace do
    try return .stated type (← read)
    catch e =>
      Unanswered.rethrow e
      return .of type none

/-- Whether a value of `type` could have a type with indices, or be a pair of values one of which does, as the marker of an
analysis of several values is (`Cases.markerTargets`). -/
partial def canHaveIndices (env : Environment) (type : Expr) : Bool :=
  let type := type.consumeMData
  if type.isAppOfArity ``PProd 2 then canHaveIndices env type.appFn!.appArg! || canHaveIndices env type.appArg!
  else match type.getAppFn.constName?.bind env.find? with
    | some (.inductInfo info) => info.numIndices > 0
    | _ => true

/-- Whether the walk of `value`, the proof that the text `block` has, needs what the text says of its variables
(`Scope.readsText`). The letters of a goal are read of these, where a claim is its goal by the goal's letters
(`Rule.closesWith`) or names the witness of its own ∃ by the letter (`taking x = t`). So is what an analysis takes apart,
where that is of a type with indices, or the arguments of a definition, some of which the text can leave out
(`takenApart`), and what a case's stated premises name (`premiseNamesHere`). Nothing else reads them, and any other proof
is walked without. -/
def needsText (env : Environment) (block : Syntax) (value : Expr) : Bool :=
  let analyses := [``Rule.structural, ``Rule.structuralAt, ``Rule.casesOf, ``Rule.inversion, ``Rule.simultaneous]
  let needed (e : Expr) : Bool :=
    e.isConstOf ``Rule.closesWith || e.isConstOf ``Rule.computation ||
      (e.isApp && analyses.any e.getAppFn.isConstOf && canHaveIndices env e.getAppArgs[0]!)
  let reads (s : Syntax) : Bool :=
    s.isOfKind ``Arta.witness || (s.isOfKind ``Arta.caseSentence && (caseClause s).getNumArgs != 0)
  (block.find? reads).isSome || (value.find? needed).isSome

/--
Validate a theorem's proof: the sentences of `block` against its kernel term `value`, a
proof of `type`, which `statement` writes. The value's leading binders are the theorem's parameters, section
variables among them; `sections` gives each section variable's unique id and name, so that
local notation that refers to one finds the parameter standing for it. The section's own
variable has no name there: once an induction has taken the parameter `n` apart, `Case n + 1`
names a new `n`. A stop leaves what the walk had found until then.
-/
partial def validate (statement : StatementSource) (block : Syntax) (type value : Expr)
    (sections : Array (Name × Name) := #[]) (record? : Option (IO.Ref WalkRecord) := none) :
    TermElabM Found := do
  enableUsedRealizations value
  if let some record := record? then
    let outside := (← getLCtx).foldl (fun set d => set.insert d.fvarId) {}
    record.modify fun r => { r with outside }
  -- The labelled list the statement declares, whose items its labels name: its conclusion's.
  let labelled? := Numbering.labelledAround? (← getEnv) block
  let readsText := needsText (← getEnv) block value
  let rec start (value : Expr) (type : Goal) : ValidateM Unit := do
    match value.consumeMData, type.recorded.consumeMData with
    | .lam _ t body bi, .forallE n _ typeBody _ =>
      -- The statement names its parameters, but for those that Lean names in each reading of it.
      let letter := ((← type.forall?).map (·.1)).getD n
      let name := if letter.hasMacroScopes && n.hasMacroScopes then n else letter
      withLocalDecl name bi t fun x => do
        let uids := sections.filter (·.2 == name.eraseMacroScopes)
        let own := (← readThe Term.Context).sectionFVars
        let mut lctx ← getLCtx
        unless name.hasMacroScopes do
          for (uid, _) in uids do
            if let some (.fvar hidden) := own.find? uid then
              lctx := lctx.setUserName hidden (← mkFreshUserName name)
        let register (ctx : Term.Context) : Term.Context :=
          let fvars := uids.foldl (fun m (uid, _) => m.insert uid x) ctx.sectionFVars
          { ctx with sectionFVars := fvars }
        withLCtx lctx (← getLocalInstances) <| withTheReader Term.Context register do
          type.introducing x (typeBody.instantiate1 x) fun type =>
            introducedAs name x (start (body.instantiate1 x) type)
    | _, _ =>
      -- What a justification may contain (ArtaReader/Opaque.lean), read with the statement's
      -- parameters in scope; a local only a sentence adds is the elaborator's to resolve.
      if ← checkIsOn arta.justification.structural then
        for (inner, message) in ← structuralJustificationsM block (permissive := true) do
          report inner m!"{message}"
      let target := if readsText then type else .of type.recorded none
      -- A labelled conclusion is no `∀`, so the statement's parameters are bound here, the
      -- section's included ones before them.
      let items ← match labelled? with
        | some s =>
          let itemsOf (type : Expr) := Labels.listItems s.site s.labels.size type
          (← itemsOf target).mapM (target.parts · itemsOf)
        | none => pure none
      let left ← withReader ({ · with statementItems? := items })
        (walk (Blocks.sentencesOf block) value target 0)
      if let s :: _ := left then report s m!"the proof ends before this sentence"
  let run : ValidateM Unit := do
    -- A sentence inside a justification is prose the walk never reads, since it reads a
    -- justification as a term.
    for inner in sentencesInJustifications (← getEnv) block do
      report inner m!"{sentenceInJustificationMessage}"
    let stated ← statement.goal type sections
    -- The walk has a budget of its own, which the reading of the statement does not spend.
    withCurrHeartbeats do
    try start value stated
    catch e =>
      Unanswered.rethrow e
      let message ← e.toMessageData.toString
      unless message == abortTag do
        report block m!"validation could not finish: {e.toMessageData}"
  let domains : ValidateM Unit := do
    for finding in ← Junk.requiredDomainFindings type (some value) `«this theorem» do
      reportPolicy block finding.messageData
  -- The remarks of the proof, whose facts need not be used.
  let remarks := Id.run do
    let mut found := #[]
    for r in block.topDown do
      if r.isOfKind ``Arta.remarkSentence then
        if let (some start, some stop) := (r.getPos?, r.getTailPos?) then
          found := found.push (start, stop)
    return found
  let stopOf (check : ValidateM Unit) : ValidateM (Option Exception) :=
    tryCatchRuntimeEx (do check; return none) fun stop => return some stop
  let both : ValidateM (Option Exception) := do return (← stopOf run).or (← stopOf domains)
  let (stop?, mismatches) ← (both.run { remarks, blocks := ← IO.mkRef #[], record?, readsText }).run #[]
  return { mismatches, stop? }

/-- Whether a declaration's proof is built from ArtaReader's rules (`Prerequisites.builtFromRules`). -/
def builtFromRules (info : ConstantInfo) : Bool :=
  Prerequisites.builtFromRules info

/-- The name and value of a `theorem` command, of a named `instance` of a class of
propositions, which Lean declares as a theorem, or of a heading's result, by the lowerings
registered in `env` (`Theorems.lower`). -/
def theoremValueIn? (env : Environment) (cmd : Syntax) : Option (Syntax × Syntax) :=
  (Arta.Theorems.lower env cmd)[0]?.map fun l => (l.name, l.value)

/-- The name and proof block of each declaration of `cmd` whose proof is a tactic block, by the
lowerings registered in `env` (`Theorems.lower`). -/
def theoremBlocksIn (env : Environment) (cmd : Syntax) : Array (Syntax × Syntax) :=
  (Arta.Theorems.lower env cmd).filterMap fun l => l.block?.map (l.name, ·)

/-- The name and proof block of the first declaration of `cmd` whose proof is a tactic block, by
the lowerings registered in `env` (`Theorems.lower`). -/
def theoremBlockIn? (env : Environment) (cmd : Syntax) : Option (Syntax × Syntax) :=
  (theoremBlocksIn env cmd)[0]?

/-- `theoremBlockIn?` by ArtaReader's own lowerings, without those other modules register, for a
caller with no environment at hand. -/
def theoremBlock? (cmd : Syntax) : Option (Syntax × Syntax) :=
  ((Arta.Theorems.lowerWith (fun _ => none) cmd).filterMap fun l => l.block?.map (l.name, ·))[0]?

/-- The statement of the heading `cmd`, if it declares the theorem named `id` from a statement
written in ArtaReader that no conclusion hook declares otherwise. -/
def statementOf? (env : Environment) (cmd id : Syntax) : Option Syntax := do
  let h ← Arta.Theorems.Heading.ofSyntax? cmd
  guard (h.body.isOfKind ``Arta.Theorems.statement && h.name == id)
  let formula := Arta.Preamble.conclusionBody h.body[1]
  guard (Arta.Theorems.conclusionHookAttribute.getValues env formula.getKind).isEmpty
  return h.body

/-- The signature, `binders : type`, of the `theorem` command in `cmd` that declares `id`, if it
is one. -/
def leanSignatureOf? (cmd id : Syntax) : Option Syntax :=
  (cmd.find? fun s => s.isOfKind ``Lean.Parser.Command.theorem &&
    s[1][0].getId == id.getId && s[1][0].getPos? == id.getPos?).map (·[2])

/-- What writes the statement of the theorem that `cmd` declares as `id`: a heading's text also where its
conclusion is a labeled list, which `statementOf?` leaves to the list's own elaborator. -/
def statementSource (env : Environment) (cmd id : Syntax) : StatementSource :=
  if let some body := statementOf? env cmd id then .text body else
  match Arta.Theorems.Heading.ofSyntax? cmd with
  | some h =>
    if h.body.isOfKind ``Arta.Theorems.statement && h.name == id &&
        (Arta.Preamble.conclusionBody h.body[1]).isOfKind `Arta.LabelledLists.labelledBody then .text h.body
    else .generated
  | none => match leanSignatureOf? cmd id with
    | some signature => .header signature
    | none => .generated

/-- The declaration identity shared by elaboration, validation and certification. -/
abbrev declarationName? := DeclarationNames.declarationName?

open Command in
/-- The library results that the text of `decl`, a transcription, names although the library
result it transcribes does not follow them. The proof term shows what a proof uses, except a
lemma that holds by definition, which `simp` applies without a trace, as `simp only
[LambdaS.density_apply]` would in the proof of `density_apply` itself. -/
def laterNamed (decl : Name) (block : Syntax) : CommandElabM (Array Mismatch) := do
  let some result ← liftCoreM (Transcription.transcribed? decl) | return #[]
  -- A block's transcription names its theorems as itself, its place the block's first.
  let results ← liftCoreM (Transcription.transcribedAll decl)
  let place ← liftCoreM (Transcription.placeOf result)
  let library ← liftCoreM (Transcription.libraryOf result)
  let scope ← liftTermElabM Prerequisites.scope
  let mut found := #[]
  for id in block.topDown do
    unless id.isIdent do continue
    for (name, fields) in ← resolveGlobalName id.getId do
      unless fields.isEmpty && (scope.env.getModuleIdxFor? name).isSome &&
          library.isPrefixOf (scope.moduleOf name) do continue
      unless ← liftCoreM (Transcription.isResult name) do continue
      if ← liftCoreM (place.precedes name) then continue
      let what := if results.contains name then m!"{Transcription.nameOf name} itself"
        else Transcription.nameOf name
      found := found.push { ref := id, message := m!"the text names {what}, which the library \
        does not prove before {Transcription.nameOf result}: a transcription may assume only the \
        results before the one it transcribes" }
  return found

open Command in
/--
What the check of the proofs of the theorems `cmd` declares finds, if they are written in ArtaReader: a
theorem command itself, or any command containing one, as `#guard_msgs in` does. For
`c₁ in c₂`, which is `section c₁ c₂ end`, `c₂` is validated in the scope `c₁` sets, so that
`open … in` applies to its claims as it did when they were elaborated. The names are those of
the theorems checked. A stop in one ends neither the check of the next nor what was found.
-/
partial def findingsIn (cmd : Syntax)
    (observe? : Option (Name × (Syntax → Option Syntax → Syntax → TheoremVal → WalkRecord → TermElabM Unit)) := none) : CommandElabM (Array Name × Found) := do
  if cmd.getKind == ``Lean.Parser.Command.in then
    elabCommand (← `(command| section))
    -- Closed however the validation ends, or the scope `c₁` sets, as an option, would outlive it.
    try
      elabCommand cmd[0]
      return ← findingsIn cmd[2] observe?
    finally
      elabCommand (← `(command| end))
  if let some h := Theorems.Heading.ofSyntax? cmd then
    if h.kind == .definition then
      if let some proof := h.proof? then
        if h.body[1].getKind != `Arta.Definitions.uniqueSentence &&
            h.body[1].getKind != `Arta.Definitions.formulaSentence &&
            h.body[1].getKind != `Arta.Definitions.recursionSentence then
          return (#[], { mismatches := #[{ ref := proof, message := m!"this definition has nothing to prove" }] })
        if h.body[1].getKind == `Arta.Definitions.recursionSentence then
          return (#[], { mismatches := #[{ ref := proof, message := ProofParts.recursionAdvice }] })
        unless ProofParts.isPartitioned proof do
          return (#[], { mismatches := #[{ ref := proof, message := m!"a definition's obligation needs part headings; a bare `Proof` is never allowed under a definition" }] })
  let blocks := theoremBlocksIn (← getEnv) cmd
  unless blocks.isEmpty do
    let mut names := #[]
    let mut found : Found := {}
    for (id, block) in blocks do
      let some name ← declarationName? id | continue
      let some (.thmInfo info) := (← getEnv).find? name | continue
      -- A private theorem is a helper, read as ArtaReader text only if it is written in ArtaReader,
      -- its proof built from ArtaReader's rules; a transcription always is.
      let transcribes ← liftCoreM (Transcription.transcribed? name)
      if isPrivateName name && transcribes.isNone && !builtFromRules (.thmInfo info) then
        continue
      let scope ← getScope
      let statement? := statementOf? (← getEnv) cmd id
      let source := statementSource (← getEnv) cmd id
      let walked ← runTermElabM fun xs => do
        let sections ← (scope.varUIds.zip xs).mapM fun (uid, x) =>
          return (uid, (← x.fvarId!.getUserName).eraseMacroScopes)
        -- A statement written in ArtaReader is checked as its proof is (`ArtaReader.StatementCheck`);
        -- a Lean header, for the premises its theorem takes from the Lean setup.
        let stated ← Found.of <| match statement? with
          | some body => do
            let found ← StatementCheck.check body info.type xs scope.varUIds
            return found.map fun (ref, message) => { ref, message }
          | none => do
            let header? := (leanSignatureOf? cmd id).map (discard <| StatementCheck.headerType ·)
            let found ← StatementCheck.checkSetup info.type xs scope.varUIds header?
            return found.map fun message => { ref := id, message }
        if let some (selected, observe) := observe? then
          if name == selected then
            let record ← IO.mkRef ({} : WalkRecord)
            let found := stated ++ (← validate source block info.type info.value sections (some record))
            if found.mismatches.isEmpty && found.stop?.isNone then
              withoutModifyingState <| withCurrHeartbeats <| observe cmd statement? block info (← record.get)
            return found
        return stated ++ (← validate source block info.type info.value sections)
      -- A statement that holds for a junk reason.
      let junk ← runTermElabM fun _ => Found.of do
        return (← leavingNoTrace (junkWitnessFailure? name info.type)).toArray.map ({ ref := id, message := · })
      names := names.push name
      found := found ++ walked ++ junk ++ { mismatches := ← laterNamed name block }
    return (names, found)
  -- A transcription is written in ArtaReader, never a bare term.
  if let some (id, _) := theoremValueIn? (← getEnv) cmd then
    let some name ← declarationName? id | return (#[], {})
    if (← liftCoreM (Transcription.transcribed? name)).isSome then
      return (#[name], { mismatches := #[{ ref := cmd, message := m!"{Transcription.nameOf name} transcribes a \
        library result, but its proof is not written in ArtaReader: write `:= by` and its \
        sentences" }] })
  cmd.getArgs.foldlM (init := (#[], {})) fun (names, found) arg => do
    let (others, more) ← findingsIn arg observe?
    return (names ++ others, found ++ more)

open Command in
/-- Validate the proofs of the theorems `cmd` declares (`findingsIn`). Returns their names and the mismatches found. If
there is none, what stopped the check of one is thrown (`Found.decided`). -/
def validateCommand (cmd : Syntax)
    (observe? : Option (Name × (Syntax → Option Syntax → Syntax → TheoremVal → WalkRecord → TermElabM Unit)) := none) :
    CommandElabM (Array Name × Array Mismatch) := do
  let (names, found) ← findingsIn cmd observe?
  return (names, ← found.decided)

/-- `arta_validated theorem …`: elaborate the theorem, then validate its proof against
its text, reporting each mismatch as an error. `arta-lean check` validates every theorem
without it, from outside the file. A directive, not a word of the language, so a keyword.
-/
syntax (name := artaValidated) "arta_validated " command : command

@[command_elab artaValidated] def elabArtaValidated : Command.CommandElab := fun stx => do
  let cmd := stx[1]
  Command.elabCommand cmd
  for mismatch in (← validateCommand cmd).2 do
    reportFailure mismatch.ref mismatch.message

/-- `/-- doc -/ arta_validated theorem …`: the same, the docstring the theorem's, as a docstring
before any declaration is. -/
syntax (name := artaValidatedDoc) docComment "arta_validated " command : command

@[command_elab artaValidatedDoc] def elabArtaValidatedDoc : Command.CommandElab := fun stx => do
  let doc := stx[0]
  let cmd := stx[2]
  unless Arta.Theorems.isDeclaration cmd do
    throwErrorAt doc "a docstring before `arta_validated` documents the declaration after it, \
      but this is not one"
  let modifiers := cmd[0]
  unless modifiers[0].getNumArgs == 0 do
    throwErrorAt doc "the declaration after `arta_validated` has a docstring already"
  let documented : Syntax := cmd.setArg 0 (modifiers.setArg 0 (mkNullNode #[doc]))
  Command.elabCommand documented
  for mismatch in (← validateCommand documented).2 do
    reportFailure mismatch.ref mismatch.message

/-- The commands of `stx`, through `cmd₁ in cmd₂`, as `include h in theorem …`,
`#guard_msgs in cmd` and `arta_validated cmd`: each one Lean elaborates. -/
partial def commandsIn (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.in then commandsIn stx[0] ++ commandsIn stx[2]
  else if stx.isOfKind ``Lean.guardMsgsCmd then commandsIn stx[stx.getNumArgs - 1]
  else if (stx.getArgs.find? (·.isAtom)).any (·.getAtomVal.trimAscii.toString == "arta_validated") then
    commandsIn stx.getArgs.back!
  else if stx.isOfKind ``Lean.Parser.Command.mutual then stx[1].getArgs.flatMap commandsIn
  else #[stx]

/-- Whether a claim closes a goal of the proof `value` with a witness, which no `Take` of the text gives. -/
def suppliesWitness (value : Expr) : Bool :=
  (value.find? fun e => e.isAppOfArity ``Rule.closesWith 4 && (e.getArg! 2 |>.find? (·.isConstOf ``Exists.intro)).isSome).isSome

/-- Refuse, where a text is read, what the checks refuse for want of a `Take` (`checkGlue`), in the same words. The reader
completes a claim to the goal by what the names in scope name. Which of these a sentence introduces, and which of the
goal's letters the text writes, only the walk of the text knows, so the reader asks it, for the few proofs where a claim
supplies a witness. Like the clash guard, this cannot be switched off. -/
def takeLinter : Linter where
  name := `arta.take
  run stx := do
    let env ← getEnv
    let supplied ← (commandsIn stx).anyM fun command => (theoremBlocksIn env command).anyM fun (id, _) => do
      let some name ← declarationName? id | return false
      return ((env.find? name).bind (·.value? (allowOpaque := true))).any suppliesWitness
    unless supplied do return
    -- Lean puts back the state after a linter: the walk's variables, some of which the reader remembers
    -- (`definitionEquations`), must not be those of a later command.
    modify fun state => { state with ngen := state.ngen.mkChild.1 }
    let logged := (← get).messages
    let (_, found) ← findingsIn stx
    modify ({ · with messages := logged })
    let wanted := found.mismatches.filter (·.wantsTake)
    for { ref, message, .. } in wanted do logErrorAt ref message
    if wanted.isEmpty then if let some stop := found.stop? then
      -- That the proof has a step which the walk does not know, the check of the file says, and not the build.
      unless Unanswered.ofMessage? stop.toMessageData == some .unknownStep do throw stop

initialize addLinter takeLinter

end Arta.Validate
