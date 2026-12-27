import ArtaReader.Assertions
import ArtaReader.JunkValues
import ArtaReader.Theorems
import ArtaReader.ApplicationDomains

/-!
# Statements that hold for a junk reason

A statement that holds with a degenerate witness may hold for a reason the text does not mean:
"for every ε > 0 there is N with 1/N < ε" holds with N = 0, since Lean's 1/0 is 0, though the
text means a positive N. `arta-lean check` refuses such a statement, unless the
theorem says the witness is the one it means: `@[degenerate_witness "why"]`.

The check gives each of the first two existentials the statement leads with, once its binders
are introduced, a degenerate witness in turn, and asks whether inspection then closes what
remains. A statement inspection closes outright is easy whatever its witness, and is not
refused. The check is free for a statement that leads with no existential.

The degenerate-witness check finds a junk value only through a leading existential and only where
inspection then closes the statement. The junk-value check, below, finds the junk values
themselves: every occurrence of an operation of the registry
(`ArtaReader/JunkValues.lean`) in a definition, a statement, or a ArtaReader sentence's formula, whose
side condition is neither in scope there nor acknowledged (`junk_ok "why"`).
-/

namespace Arta

open Lean Meta Elab Tactic

register_option arta.junkWitnessHeartbeats : Nat := {
  -- About three CPU-seconds: a statement that holds for a junk reason closes in milliseconds once
  -- it has the witness, and a check that inspection cannot settle within this finds nothing.
  defValue := 100000
  descr := "heartbeat budget, in thousands, for the degenerate-witness check of one statement, \
    all its inspections together; a check that runs out finds nothing, so a file may raise the \
    budget but not lower it below this default"
}

/-- The term that `text` writes, a row of one of the reader's own tables. Each name in it is the constant
that the library has under it (`mkCIdent`), whatever the book or a variable in scope is called, except a
name that the text binds and one for which `isPlace` holds. Where the library has no such constant here,
there is no term, so that nothing else with the name is taken for it. -/
def libraryTerm? (text : String) (isPlace : Name → Bool := fun _ => false) :
    CoreM (Option Syntax) := do
  let env ← getEnv
  let .ok stx := Parser.runParserCategory env `term text | return none
  let mut bound : Array Name := #[]
  for part in stx.topDown do
    if part.isOfKind ``Lean.binderIdent then bound := bound.push part[0].getId
  let named := (Names.identsIn stx).map (·.getId) |>.filter fun name =>
    !isPlace name && !bound.contains name
  unless named.all (Prerequisites.isLibraryConstant env) do return none
  return some <| ← stx.replaceM fun part => pure <|
    if part.isIdent && named.contains part.getId then some (mkCIdentFrom part part.getId).raw
    else none

/-- Witnesses a reader would call degenerate, in the order tried: Lean's junk values and the
empty and full structures. Not 1, a common witness a small statement means. -/
def degenerateWitnesses : List String := ["0", "∅", "Set.univ", "⊥", "⊤", "[]"]

/-- `@[degenerate_witness "why"]`: the statement's degenerate witness is the one the text means,
for the reason given, so that `arta-lean check` does not refuse it. -/
syntax (name := degenerateWitnessAttr) "degenerate_witness " str : attr

/-- The reason a theorem gives for its degenerate witness (`degenerate_witness`). -/
initialize degenerateWitnessReason : ParametricAttribute String ←
  registerParametricAttribute {
    name := `degenerateWitnessAttr
    descr := "the statement's degenerate witness is the one the text means, for the reason given"
    getParam := fun _ stx => match stx with
      | `(attr| degenerate_witness $reason:str) => return reason.getString
      | _ => throwError "write `@[degenerate_witness \"why the witness is meant\"]`"
  }

/-- Whether inspection closes `claim`, for a check that finds nothing where it runs out
(`junkWitnessBudgets`). -/
def inspectionFinds (claim : Expr) : TacticM Bool :=
  tryCatchRuntimeEx (closesByInspection claim) fun _ => pure false

/-- The degenerate witnesses, one for each of the first `depth` existentials the main goal leads
with once its binders are introduced, with which inspection closes what remains, if there are
any. `chosen` are those given so far. The state is restored. Where Lean stops at a limit before it has a
witness, another can still show the fault, so the search goes on, and `stopped` keeps the first such error. -/
partial def degenerateClosure (stopped : IO.Ref (Option Exception)) (depth : Nat := 2)
    (chosen : Array String := #[]) : TacticM (Option (Array String)) := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| intros))
    withMainContext do
      let target ← whnfR (← instantiateMVars (← getMainTarget))
      -- With no existential left, or none more to choose, the witnesses chosen must leave a
      -- goal that inspection closes.
      let rest? := target.app2? ``Exists
      if rest?.isNone || depth == 0 then
        if chosen.isEmpty then return none
        return if ← inspectionFinds (← getMainTarget) then some chosen else none
      let some (α, p) := rest? | return none
      for source in degenerateWitnesses do
        let attempt ← saveState
        let some stx ← libraryTerm? source | continue
        let given ← try
            let w ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx α
            Term.synthesizeSyntheticMVarsNoPostponing
            let w ← instantiateMVars w
            if w.hasExprMVar then pure false else
              let [rest] ← (← getMainGoal).apply
                  (mkApp3 (mkConst ``Exists.intro [← getLevel α]) α p w)
                | pure false
              replaceMainGoal [rest]
              pure true
          catch error =>
            if (Unanswered.ofMessage? error.toMessageData).isSome then stopped.modify (·.or (some error))
            pure false
        if given then
          if let some found ← degenerateClosure stopped (depth - 1) (chosen.push source) then
            return some found
        attempt.restore
      return none
  finally saved.restore

/-- Whether the statement `type` leads with an existential once its binders are introduced. -/
def leadsWithExists (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ conclusion => do
    return (← whnfR conclusion).isAppOfArity ``Exists 2

/-- The budgets the degenerate-witness check runs on: its own, and those of the inspections it
asks (`inspectionFinds`) and of the instance searches and evaluations they make. A check that
runs out finds nothing, so it runs with each at least its default (`withBudgetFloors`): a file
that lowered one would switch the check off. A search passes over no instance for its size. -/
def junkWitnessBudgets : List BudgetFloor :=
  -- `arta.evidentHeartbeats 0` shares what is left among the attempts, less than each's own.
  [{ option := arta.junkWitnessHeartbeats, zeroIsUnlimited := true },
   { option := arta.evidentHeartbeats, zeroIsUnlimited := false },
   { option := arta.decideHeartbeats, zeroIsUnlimited := true },
   { option := synthInstance.maxHeartbeats, zeroIsUnlimited := true },
   anyInstanceSize]

/-- The degenerate witnesses with which the statement `type` holds, though inspection does not
close it outright, if there are any (`degenerateClosure`). The check has a budget of its own,
`arta.junkWitnessHeartbeats`, counted from its start, not the command's: one that runs out,
which Lean reports as a runtime exception, finds nothing. So it runs on a floor the file cannot
lower: its budgets at least their defaults (`junkWitnessBudgets`), and its own budget in place
of the command's, never the smaller of the two. A witness that Lean could not try is another matter:
unless a second one shows the fault, there is no answer, and its error goes on. -/
def junkWitnesses? (type : Expr) : TermElabM (Option (Array String)) := do
  unless ← leadsWithExists type do return none
  withBudgetFloors junkWitnessBudgets do
    let budget := arta.junkWitnessHeartbeats.get (← getOptions) * 1000
    let goal ← mkFreshExprMVar type
    let found ← IO.mkRef none
    let stopped ← IO.mkRef none
    tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := budget }) <| withCurrHeartbeats do
        discard <| Tactic.run goal.mvarId! do
          let outright ← inspectionFinds type
          unless outright do found.set (← degenerateClosure stopped))
      fun _ => pure ()
    if let some witnesses ← found.get then return some witnesses
    if let some error ← stopped.get then throw error
    return none

/-- Why `arta-lean check` refuses the theorem `name` of statement `type`, if it does: its statement
holds with a degenerate witness, and the theorem does not say the witness is meant. -/
def junkWitnessFailure? (name : Name) (type : Expr) : TermElabM (Option MessageData) := do
  if (degenerateWitnessReason.getParam? (← getEnv) name).isSome then return none
  let some witnesses ← junkWitnesses? type | return none
  return some m!"the statement holds with the degenerate witness \
    {", ".intercalate witnesses.toList}, which inspection then closes: it may hold for a junk \
    reason, as `∃ N, 1 / N < ε` holds with N = 0 because Lean's 1 / 0 is 0. State the constraint \
    the text means (`∃ N > 0`, `N : ℕ+`), or, if the witness is the one the text means, say so: \
    `@[degenerate_witness \"why\"]`"

/-! ## Operations used where their side condition may fail

The junk-value check reads the elaborated terms of a module's declarations: a definition's type and
value (for a recursive definition, its equations), a theorem's or an axiom's statement, an inductive
type's constructors, and the formulas of a ArtaReader proof, which its kernel term records as the
formula arguments of `Arta.Rule`'s rules and the binder types of the proof's continuations. A
justification is Lean, not text, and is not read.

At each occurrence of a registry operation the check asks whether one of its side conditions is
*available*: in scope there, as a binder or premise, an `if h :` branch, a conjunct, a disjunct's
negation, an antecedent, membership in the range of a finite sum or of an integral, or a property
field of a structure-typed variable (a subtype's, a `Fin`'s, a block's `2 ≤ Z`) or of a
local function application written in the condition (`withAppliedFieldFacts`); a fact of a
result the theorem's proof cites, a theorem written in ArtaReader that a justification uses, at any
arguments: its conclusion or a conjunct of it, as it states it or through a coercion, for the
statement and every formula of the proof. A fact is
tried only on a condition of its relation that it matches at reducible transparency, instances
included, so that a walk citing many results stays cheap; or derivable
from those by a
derivation lemma (`Junk.derivationLemmas`, `@[junk_condition]`), matched at that transparency too
unless it gives the domain of an application convention, or by a closing tactic
(`Junk.closingTactics`), each within the budget `arta.junkValueHeartbeats`. A theorem's later premises count for an earlier one,
since the theorem assumes them together, and so does a conjunct for its sibling; a binder's own
type never counts for itself. An occurrence whose condition is not available is a finding: an
error of `arta-lean check`, unless it is acknowledged, inside `junk_ok "why" e` or in a declaration
marked `@[junk_ok "why"]`, which `arta-lean check` lists after its verdict for the fidelity read.
Where nothing closes a condition and a closer ran out of its budget, there is no telling whether it is
available (`Answer`): that is a finding too, but one without an answer, which leaves the check without a
verdict wherever an answer could refuse the text (`Junk.Mode.effectOf`).

A finding names the operation, the side it occurs on, and the condition missing. A hypothesis or a
definition is a place a degenerate witness can satisfy; a conclusion is one that may hold only by
the junk value. A choice's predicate (`Classical.choose`, `Exists.choose`, a `Choose` sentence) is
read as a hypothesis, since the chosen witness satisfies it.
-/

universe u

register_option arta.junkValueHeartbeats : Nat := {
  defValue := 5000
  descr := "heartbeat budget, in thousands, for each closer that tries a side condition of a \
    junk-value operation; if one runs out and none closes the condition, the check has no verdict; \
    0: whatever the walk has left"
}

register_option arta.junkValueWalkHeartbeats : Nat := {
  -- Ten times Lean's default for a declaration. The heaviest walk measured, F132's
  -- `fixed_power_separation`, took 604169 thousand, about 18 s.
  defValue := 2000000
  descr := "heartbeat budget, in thousands, for the junk-value check's walk of one declaration, \
    its closers and steps included, counted from its start; a walk that runs out fails the check"
}

/-- `junk_ok "why" e` is `e`, whose junk values the text means, for the reason given: the
junk-value check does not refuse the operations inside it, and `arta-lean check` lists them. -/
abbrev junkOk {α : Sort u} (_why : String) (a : α) : α := a

/-- `junk_ok "why" e`: the junk values of the operations in `e` are meant, for the reason given
(`Arta.junkOk`). -/
syntax (name := junkOkTerm) "junk_ok " str term:max : term

macro_rules
  | `(junk_ok $why:str $e) => `(Arta.junkOk $why $e)

/-- `@[junk_ok "why"]`: every junk value in the declaration is meant, for the reason given. -/
syntax (name := junkOkAttr) "junk_ok " str : attr

/-- The reason a declaration gives for its junk values (`junk_ok`). -/
initialize junkOkReason : ParametricAttribute String ←
  registerParametricAttribute {
    name := `junkOkAttr
    descr := "the declaration's junk values are meant, for the reason given"
    getParam := fun _ stx => match stx with
      | `(attr| junk_ok $reason:str) => return reason.getString
      | _ => throwError "write `@[junk_ok \"why the junk values are meant\"]`"
  }

/-- `@[junk_condition]`: a lemma that derives a junk-value operation's side condition from a fact
of another form, as `IsReducedCuspDenominator L h c → c ≠ 0`, which the check tries by `apply`. -/
initialize junkConditionAttr : TagAttribute ←
  registerTagAttribute `junk_condition
    "a lemma deriving a junk-value operation's side condition, tried by the junk-value check"

namespace Junk

open Lean Meta Elab Term Tactic

/-- An occurrence of a registry operation whose side condition is not available. -/
structure Finding where
  /-- The declaration it occurs in. -/
  decl : Name
  /-- The operation's label and its junk value (`Junk.Operation`). -/
  label : String
  junk : String
  side : Side
  /-- The occurrence and the conditions missing, as Lean prints them there. -/
  occurrence : String
  missing : String
  /-- The reason given, if the junk value is acknowledged. -/
  acknowledged : Option String
  /-- Why the check could not finish reading the declaration, if it could not. -/
  unfinished : Option (Unanswered × String) := none
  /-- What the check cannot tell, why, and what Lean said there, if there is such a thing: whether the conditions
  `missing` are available, or whether the conventions `cited` cover a junk value here. None where the text
  acknowledges the junk value and cites no convention that could cover it: such a text passes with either answer. -/
  undecided : Option (Unanswered × String) := none
  /-- The conventions the declaration cites that cover the junk value, if they do: the operation is
  theirs, on their type, and its side condition holds in every case but their degenerate ones. -/
  conventions : Array String := #[]
  /-- The conventions the declaration cites, all of them. -/
  cited : Array String := #[]
  /-- A convention the declaration cites that covers none of its junk values, if this finding is
  that citation rather than a junk value. -/
  unusedConvention : Option String := none
  /-- An application convention's domain is mandatory, independent of junk-value policy. -/
  requiredDomain : Bool := false
  deriving Inhabited

/-- Where the finding is, as a reader names it. -/
def Finding.place (f : Finding) : String :=
  let decl := privateToUserName f.decl
  match f.side with
  | .hypothesis => s!"a hypothesis of {decl}, which a degenerate witness can satisfy"
  | .definition => s!"the definition of {decl}, which a degenerate witness can satisfy"
  | .conclusion => s!"a conclusion of {decl}, which may hold only by its junk value"

/-- Why the finding is no answer, if it is none: the check could not finish reading the declaration, or could not tell
whether the conditions are available, or whether the conventions cited cover a junk value. -/
def Finding.unanswered? (f : Finding) : Option Unanswered :=
  (f.unfinished <|> f.undecided).map (·.1)

/-- What the finding says of its conditions, with `remark` on them: that they are not available, or what the check
cannot tell. -/
private def Finding.condition (f : Finding) (remark : String := "") : String :=
  match f.undecided with
  | none => s!"`{f.missing}`, which is not in scope{remark}"
  | some (_, what) => s!"`{f.missing}`{remark}, and the check cannot tell {what.dropEndWhile (· == '.')}"

private def Finding.messageText (f : Finding) : String :=
  if let some (_, why) := f.unfinished then
    s!"the junk-value check could not finish reading {privateToUserName f.decl}: {why}"
  else if let some name := f.unusedConvention then
    s!"the junk-value check finds no junk value in {privateToUserName f.decl} that the convention \
      \"{name}\" it cites covers: remove `under {name}`"
  else if f.requiredDomain then
    s!"application domain: `{f.occurrence}` in {privateToUserName f.decl} needs {f.condition}"
  else if f.undecided.isSome && !f.cited.isEmpty then
    s!"junk value: {f.label} `{f.occurrence}` in {f.place}: it needs {f.condition s!" ({f.junk})"}"
  else if !f.conventions.isEmpty then
    s!"junk value under {" and ".intercalate f.conventions.toList}: {f.label} `{f.occurrence}` in \
      {privateToUserName f.decl} without `{f.missing}`"
  else
  match f.acknowledged with
  | some why => s!"junk value acknowledged: {f.label} `{f.occurrence}` in {privateToUserName f.decl} \
      without `{f.missing}`: \"{why}\""
  | none =>
    let cited := if f.cited.isEmpty then "" else
      s!", and the conventions it cites, {" and ".intercalate f.cited.toList}, do not cover it"
    let needs := f.condition s!" ({f.junk})"
    s!"junk value: {f.label} `{f.occurrence}` in {f.place}: it needs {needs}{cited}. State the condition, or \
      acknowledge the junk value: `junk_ok \"why\"`"

/-- The finding as a diagnostic, which says whether it is an answer. -/
def Finding.messageData (f : Finding) : MessageData :=
  let message := toMessageData f.messageText
  f.unanswered?.elim message (·.tagMessage message)

/-- What a finding is: a junk value a convention the declaration cites covers, one the text
acknowledges, one it does neither for, a cited convention that covers none, or a declaration the
check could not finish reading, which is a failure of the check, not a finding about the text. -/
inductive Finding.Kind where
  | convention
  | acknowledged
  | unacknowledged
  | unusedConvention
  | unread
  | requiredDomain
  deriving DecidableEq, Repr

def Finding.kind (f : Finding) : Finding.Kind :=
  if f.unfinished.isSome then .unread
  else if f.requiredDomain then .requiredDomain
  else if f.unusedConvention.isSome then .unusedConvention
  else if !f.conventions.isEmpty then .convention
  else if f.acknowledged.isSome then .acknowledged
  else .unacknowledged

/-- What `arta-lean check` and `arta-lean dev junk` do with an unacknowledged junk value (`--junk=MODE`):
fail on it, the default and what every regression test uses, or report it and pass, which the
corpus tier uses until the corpus rewrite sorts its findings. The mode
never excuses a declaration the check could not read or a missing application domain. -/
inductive Mode where
  | fail
  | report
  deriving DecidableEq, Repr

def Mode.ofString? : String → Option Mode
  | "fail" => some .fail
  | "report" => some .report
  | _ => none

/-- Whether a finding of kind `kind` fails the check in mode `mode`. -/
def Mode.fails (mode : Mode) : Finding.Kind → Bool
  | .convention | .acknowledged => false
  | .unacknowledged => mode == .fail
  | .unusedConvention | .unread | .requiredDomain => true

/-- What a finding does to the check that reads it. -/
inductive Effect where
  /-- An observed defect: the text is refused. -/
  | refuses
  /-- The check has no verdict. -/
  | stops (why : Unanswered)
  /-- The text passes, and the check reports the finding. -/
  | passes

/-- What the finding `f` does to a check in mode `mode`. One without an answer has shown no defect. The check has no
verdict then if the finding would fail it, or if the declaration cites a convention, in either mode: one that covers no
junk value is refused (`readFindings`), and the check cannot tell which conventions cover one. Without this, a text
could lower a limit and have a convention accepted that covers nothing. -/
def Mode.effectOf (mode : Mode) (f : Finding) : Effect :=
  match f.unanswered? with
  | some why => if mode.fails f.kind || !f.cited.isEmpty then .stops why else .passes
  | none => if mode.fails f.kind then .refuses else .passes

/-- A closer: whether it closes a goal soundly (`closesSoundly`), the state restored unless it
does; the head of the goals it can close, if it closes only those, as a derivation lemma closes
only goals of its conclusion's form; and its name in the cost report. -/
structure Closer where
  head? : Option Name
  /-- The first argument says whether the goal is the domain of an application convention (`closesByLemma`). -/
  closes : Bool → MVarId → TacticM Answer
  label : String
  /-- A derivation with one proof premise can be tried first when that predicate
  is already stated. This is only an ordering hint; its checked proof still has
  to close the actual goal. -/
  premiseHead? : Option Name := none
  /-- Whether it is for goals with a coercion only, as `norm_cast` is. -/
  forCasts : Bool := false

/-- What each closer has cost, by label: attempts, closures, and milliseconds; `arta-lean dev junk`
reports it, so that the closers' order and budget are set from measurements. -/
initialize closerCosts : IO.Ref (Std.HashMap String (Nat × Nat × Nat)) ← IO.mkRef {}

/-- The walk's place: the declaration, the side it is reading, the acknowledgment in force, the
conventions the declaration cites, how side conditions are closed, with the closers tried only
once a convention's case is excluded, what it has found, and which conditions it has decided, each as
a domain or as a side condition, with the facts in scope when it did. -/
structure Walk where
  decl : Name
  side : Side
  acknowledged : Option String
  conventions : Array Convention := #[]
  closers : Array Closer
  conventionClosers : Array Closer := #[]
  found : IO.Ref (Array Finding)
  seen : IO.Ref (Std.HashSet String)
  decided : IO.Ref (Std.HashMap (Bool × Expr × Array Expr) Answer)
  /-- A native or replay check reads only mandatory application domains. -/
  requiredOnly : Bool := false

/-- Text as one line, at most `limit` characters. -/
def shortText (text : String) (limit : Nat := 160) : String :=
  let line := " ".intercalate ((text.split Char.isWhitespace).toList.map (·.toString)
    |>.filter (!·.isEmpty))
  if line.length ≤ limit then line else (line.take limit).toString ++ " …"

/-- `e` as Lean prints it here, on one line, within Lean's default budget: only a message's words rest on it. -/
def showExpr (e : Expr) : TermElabM String :=
  tryCatchRuntimeEx (withinBudget (200000 * 1000) do return shortText (toString (← ppExpr e)))
    fun _ => pure "(a term the check could not print)"

/-- A template's placeholder: `xk`, the `k`th explicit argument, or `tk`, its type. -/
def placeholder? : Name → Option (Bool × Nat)
  | .str .anonymous s =>
    if s.length < 2 || (s.front != 'x' && s.front != 't') then none
    else (s.drop 1).toString.toNat?.map (s.front == 't', ·)
  | _ => none

/-- The proposition `template` states of the explicit arguments `xs` (`Junk.Operation`), if it can
be stated here, with the library's notions (`libraryTerm?`). -/
def stateCondition (template : String) (xs : Array Expr) : TermElabM (Option Expr) := do
  let some stx ← libraryTerm? template (placeholder? · |>.isSome) | return none
  try
    let stx ← stx.replaceM fun s => do
      if s.isIdent then
        if let some (type, k) := placeholder? s.getId then
          if h : k < xs.size then
            return some (← exprToSyntax (← if type then inferType xs[k] else pure xs[k]))
      return none
    let p ← Term.withoutErrToSorry do
      let p ← Term.elabTerm stx (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars p
    if p.hasExprMVar || p.hasSorry then return none
    return some p
  catch error => Unanswered.rethrow error; return none

/-- A registered domain uses its exact predicate constant, never a name re-resolved in the
reader's current namespace. The printed condition remains diagnostic text only. -/
def stateDomain (domain : ApplicationDomains.Domain) (fn : Expr) (args xs : Array Expr) :
    TermElabM (Option Expr) := do
  try
    let .const _ levels := fn | return none
    let condition := domain.condition.instantiateLevelParams domain.levelParams levels
    lambdaTelescope condition fun parameters body => do
      let replacements := parameters.mapIdx fun i parameter =>
        if let some actual := args[i]? then actual
        else if let some explicit := domain.explicitPositions.idxOf? i then
          xs[explicit]?.getD parameter
        else parameter
      let p ← instantiateMVars (body.replaceFVars parameters replacements)
      if p.hasExprMVar || p.hasSorry || p.hasAnyFVar (fun id =>
          parameters.any (·.isFVarOf id)) then return none
      return some p
  catch error => Unanswered.rethrow error; return none

/-- Whether `run` closes `goal` soundly: no goal left, no `sorry`, no error logged. A run that fails
does not, and one that stops at a limit, or at a fault of its own, might have (`Unanswered`), whether it throws that
or only logs it. The state is restored unless it does. -/
def closesSoundlyBy (goal : MVarId) (run : TacticM Unit) : TacticM Answer := do
  let saved ← saveState
  let attempt : TermElabM Answer := withEnableInfoTree false <| Unanswered.thrown do
    let remaining ← Tactic.run goal <| withoutRecover run
    unless remaining.isEmpty do return .no
    let proof ← instantiateMVars (mkMVar goal)
    return .ofBool (!proof.hasSorry && !proof.hasExprMVar && !(← Core.getMessageLog).hasErrors)
  let closed ← tryCatchRuntimeEx attempt fun error =>
    return if (Unanswered.ofMessage? error.toMessageData).isSome then .stopped error else .no
  unless closed.isYes do saved.restore
  return closed

/-- Whether `tactic` closes `goal` soundly (`closesSoundlyBy`). -/
def closesSoundly (goal : MVarId) (tactic : Syntax) : TacticM Answer :=
  closesSoundlyBy goal (evalTactic tactic)

/-- The facts in scope, the propositions among the local declarations. -/
def factsInScope : MetaM (Array Expr) := do
  (← getLCtx).foldlM (init := #[]) fun facts d => do
    if d.isImplementationDetail then return facts
    let t ← instantiateMVars d.type
    return if ← isProp t then facts.push t else facts

/-- The facts in scope that state the relation `p` states, as `cF ≠ 0` does for `↑cF ≠ 0`: those
`exact_mod_cast` may close `p` with, tried one by one rather than all at once, since normalizing
every fact in a large context is costly. -/
def castCandidates (p : Expr) : MetaM (Array Expr) := do
  let some head := p.getAppFn.constName? | return #[]
  -- A side of the fact that is not a literal must occur in `p`, as `cF` does in `↑cF`.
  let occurs (a : Expr) : Bool := a.isRawNatLit || (a.isAppOf ``OfNat.ofNat) ||
    (p.find? (· == a)).isSome
  (← getLCtx).foldlM (init := #[]) fun found d => do
    if d.isImplementationDetail then return found
    let t ← instantiateMVars d.type
    unless t.getAppFn.constName? == some head do return found
    let sides := t.getAppArgs.extract (t.getAppNumArgs - 2) t.getAppNumArgs
    return if sides.all occurs then found.push d.toExpr else found

/-- `k` with the facts `ps` in scope, each as a local of its own. -/
def withEachFact {α : Type} (ps : List Expr) (k : TermElabM α) : TermElabM α :=
  ps.foldr (fun p k => withLocalDeclD `junk_fact p fun _ => k) k

/-- The properties a structure-typed term `x` carries, its fields that are propositions, as
`blk.two_le_Z : 2 ≤ blk.Z` for a block, `n.property : 0 < ↑n` for `n : ℕ+`, `i.isLt` for
`i : Fin n`: at most `limit`, and none for an instance. -/
def fieldFacts (x : Expr) (limit : Nat := 16) : TermElabM (List Expr) := do
  try
    let t ← whnfD (← instantiateMVars (← inferType x))
    let .const name _ := t.getAppFn | return []
    let env ← getEnv
    if (getStructureInfo? env name).isNone || isClass env name then return []
    let mut facts := []
    for field in getStructureFieldsFlattened env name (includeSubobjectFields := false) do
      if facts.length ≥ limit then break
      let some proj := getProjFnForField? env name field | continue
      try
        let fact ← inferType (← mkAppM proj #[x])
        if ← isProp fact then facts := facts ++ [fact]
      catch error => Unanswered.rethrow error
    return facts
  catch error => Unanswered.rethrow error; return []

/-- `k` with the proposition fields of structure-valued local applications written in `p`.
Only one local-application level: a curried `f a b` counts, but `f (g a)` does not. The
arguments must be in scope; a subterm beneath a binder with loose variables is not a value
here. This reads syntax only, never unfolds a definition or searches the newly exposed facts.
`forEach` visits each distinct subterm once; `fieldFacts` keeps its per-structure bound. -/
def withAppliedFieldFacts {α : Type} (p : Expr) (k : TermElabM α) : TermElabM α := do
  let lctx ← getLCtx
  let collect : StateRefT (List Expr) TermElabM Unit := p.forEach fun e => do
    unless e.isApp && e.getAppFn.isFVar do return
    if e.hasLooseBVars || e.hasMVar || e.hasAnyFVar (fun id => (lctx.find? id).isNone) then return
    if e.getAppArgs.any (fun a =>
        (a.find? fun t => t.isApp && t.getAppFn.isFVar).isSome) then return
    let facts ← fieldFacts e
    modify (· ++ facts)
  let (_, facts) ← collect.run []
  withEachFact facts k

/-- Whether the side condition `p` is available here: some closer proves it, each within a budget
of its own, so that one that fails expensively, as a search for an order on a field that has none,
does not starve those after it. A closer for goals of another form is not tried. Decided once for
each condition and facts in scope, and apart for a condition that is the `required` domain of an
application convention, whose lemmas may unfold definitions (`closesByLemma`). The state is restored. -/
def available (w : Walk) (p : Expr) (required : Bool) : TermElabM Answer := do
  -- The first closer is `assumption`. An identical stated hypothesis needs no
  -- metavariable, extra field facts, or classification of the whole context for
  -- the cache key. In particular, repeated polynomial applications keep using
  -- the same stated polynomial hypothesis without rebuilding that key.
  if (← getLCtx).any (fun d => !d.isImplementationDetail && d.type == p) then return .yes
  let facts ← factsInScope
  let key := (required, p, facts)
  if let some known := (← w.decided.get)[key]? then return known
  -- The additional facts depend only on `p` and its locals, so the original cache key suffices.
  let result ← withoutModifyingState <| withAppliedFieldFacts p do
    let goal ← mkFreshExprMVar p
    let head? := p.getAppFn.constName?
    let casts ← (← castCandidates p).mapM fun h => do
      let tactic ← `(tactic| exact_mod_cast $(← exprToSyntax h))
      return { head? := none, closes := fun _ => (closesSoundly · tactic), label := "exact_mod_cast h" : Closer }
    let (stated, others) := (w.closers.extract 1 w.closers.size).partition fun closer =>
      closer.head? == head? && closer.premiseHead?.any fun head =>
        facts.any (·.getAppFn.isConstOf head)
    let closers := w.closers.extract 0 1 ++ stated ++ casts ++ others
    let coercions := coeExt.getState (← getEnv)
    let hasCast := (p.find? fun e => match e with
      | .const n _ => coercions.contains n
      | _ => false).isSome
    let closed ← IO.mkRef Answer.no
    discard <| Tactic.run goal.mvarId! do
      let goal ← getMainGoal
      closed.set <| ← anyYes closers fun closer => do
        if closer.head?.isSome && closer.head? != head? then return .no
        if closer.forCasts && !hasCast then return .no
        let start ← IO.monoMsNow
        let closes ← askWithin arta.junkValueHeartbeats do
          try closer.closes required goal catch error => Unanswered.rethrow error; return .no
        let spent := (← IO.monoMsNow) - start
        closerCosts.modify fun costs =>
          let (n, k, ms) := costs.getD closer.label (0, 0, 0)
          costs.insert closer.label (n + 1, if closes.isYes then k + 1 else k, ms + spent)
        return closes
    closed.get
  w.decided.modify (·.insert key result)
  return result

/-- The lemmas a book registers with `@[junk_condition]`, in this module and those it imports. -/
def taggedConditionLemmas (env : Environment) : Array Name := Id.run do
  let mut found := junkConditionAttr.ext.getState env |>.toArray
  for i in [:env.header.moduleNames.size] do
    found := found ++ junkConditionAttr.ext.getModuleEntries env i
  return found

/-- The conclusion's head and, for a one-premise derivation, that premise's head.
These immutable hints are prepared once per walk, not once per occurrence. -/
private def lemmaHeads (name : Name) : MetaM (Option Name × Option Name) := do
  -- Not reducing, which would read `a ≠ b` as `a = b → False`.
  forallTelescope (← getConstInfo name).type fun parameters conclusion => do
    let premises ← parameters.filterM fun parameter => do
      return !(← parameter.fvarId!.getBinderInfo).isInstImplicit &&
        (← isProp (← inferType parameter))
    let premiseHead? : Option Name ← match premises with
      | #[premise] => pure ((← inferType premise).getAppFn.constName?)
      | _ => pure none
    return (conclusion.getAppFn.constName?, premiseHead?)

/-- Whether the theorem `name` is written in ArtaReader, a book's or the Almanac's: its proof
applies ArtaReader's rules. -/
def isArtaTheorem (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.thmInfo t) => t.value.getUsedConstants.any (`Arta.Rule).isPrefixOf
  | _ => false

/-- The results the proof `value` of the theorem `name` cites: the theorems written in ArtaReader
that its justifications use (`isArtaTheorem`), as `By radical_pos, …  := … (radical_pos xs).1`
cites `radical_pos`; not `name` itself, nor a declaration Lean generates for it. -/
def citedResults (env : Environment) (name : Name) (value : Expr) : Array Name :=
  value.getUsedConstants.filter fun c =>
    !name.isPrefixOf c && isArtaTheorem env c

/-- A fact a cited result states (`citedFacts`): the term that proves it, at holes for the result's
arguments; what it states over those arguments, `∀ xs, p`, with the result's universe parameters
and the number of its arguments; and the head of the relation `p` (`relationHead?`). -/
structure CitedFact where
  term : Term
  levelParams : List Name
  arity : Nat
  statement : Expr
  head? : Option Name
  deriving Inhabited

/-- The head of the relation `p` states, as unification at reducible transparency reads it:
`Not` for `a ≠ b`, `LT.lt` for `b > a`; none for an application of a variable. -/
def relationHead? (p : Expr) : MetaM (Option Name) :=
  return (← whnfR p).getAppFn.constName?

/-- What the cited result `name` states, as terms whose arguments unification finds: the result
applied to a hole for each explicit argument, `‹_›` for a premise, and each conjunct of its
conclusion, `And.left (radical_pos _)` for `radical_pos : ∀ xs, 0 < (radical xs).1 ∧ …`. At most
`limit`. -/
def citedFacts (name : Name) (limit : Nat := 16) : MetaM (Array CitedFact) := do
  let info ← getConstInfo name
  -- Not reducing, which would read `a ≠ b` as `a = b → False`.
  forallTelescope info.type fun xs conclusion => do
    let mut args : Array Term := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      unless decl.binderInfo.isExplicit do continue
      args := args.push (← if ← isProp decl.type then `(‹_›) else `(_))
    let whole : Term := Syntax.mkApp (mkCIdent name) args
    -- `fact` states `p`: it, if no conjunction, and its conjuncts.
    let rec facts (fuel : Nat) (fact : Term) (p : Expr) : Array (Term × Expr) :=
      match fuel with
      | 0 => #[]
      | fuel + 1 =>
        if p.isAppOfArity ``And 2 then
          facts fuel (Syntax.mkApp (mkCIdent ``And.left) #[fact]) p.appFn!.appArg! ++
            facts fuel (Syntax.mkApp (mkCIdent ``And.right) #[fact]) p.appArg!
        else #[(fact, p)]
    (facts 8 whole (← instantiateMVars conclusion)).extract 0 limit |>.mapM fun (term, p) => do
      return { term, levelParams := info.levelParams, arity := xs.size,
               statement := ← mkForallFVars xs p, head? := ← relationHead? p }

/-- `p` with its casts normalized as `norm_cast` normalizes them, or `p` if it cannot be. -/
def castNormalized (p : Expr) : MetaM Expr := do
  try return (← NormCast.derive p).expr catch error => Unanswered.rethrow error; return p

/-- The facts the results a proof cites state (`citedFacts`), by the head of the relation each
states, those of no constant head under `none`; and what one walk has decided of them, each once:
whether a fact matches a goal (`CitedFacts.matches`), and the facts and goals with their casts
normalized (`castNormalized`). -/
structure CitedFacts where
  facts : Array CitedFact
  byHead : Std.HashMap (Option Name) (Array Nat)
  matched : IO.Ref (Std.HashMap (Nat × Bool × Expr) Bool)
  normalizedFacts : IO.Ref (Std.HashMap Nat Expr)
  normalizedGoals : IO.Ref (Std.HashMap Expr Expr)

/-- The facts the results `cited` state, indexed for one walk. -/
def CitedFacts.ofResults (cited : Array Name) : MetaM CitedFacts := do
  let facts ← cited.flatMapM fun c => try citedFacts c catch error => Unanswered.rethrow error; pure #[]
  let byHead := facts.size.fold (init := {}) fun i _ (index : Std.HashMap (Option Name) (Array Nat)) =>
    index.alter facts[i].head? fun is => some ((is.getD #[]).push i)
  return { facts, byHead, matched := ← IO.mkRef {}, normalizedFacts := ← IO.mkRef {},
           normalizedGoals := ← IO.mkRef {} }

/-- What the `i`th fact states, its casts normalized under its arguments, once for the walk. -/
def CitedFacts.normalizedFact (c : CitedFacts) (i : Nat) : MetaM Expr := do
  if let some known := (← c.normalizedFacts.get)[i]? then return known
  let fact := c.facts[i]!
  let normalized ← forallBoundedTelescope fact.statement fact.arity fun xs p => do
    mkForallFVars xs (← castNormalized p)
  c.normalizedFacts.modify (·.insert i normalized)
  return normalized

/-- The goal `p`, its casts normalized, once for the walk if it has no metavariable. -/
def CitedFacts.normalizedGoal (c : CitedFacts) (p : Expr) : MetaM Expr := do
  if p.hasMVar then return ← castNormalized p
  if let some known := (← c.normalizedGoals.get)[p]? then return known
  let normalized ← castNormalized p
  c.normalizedGoals.modify (·.insert p normalized)
  return normalized

/-- Whether what the `i`th fact states, or, `cast`, its normalized form, unifies with `goal` at
some arguments, at reducible transparency and instances': a test, cheap beside elaborating the
fact, that `exact` or `exact_mod_cast` may close `goal` with it. Decided once for the walk for a
goal without metavariables, since it depends on the fact and the goal only. -/
def CitedFacts.matches (c : CitedFacts) (i : Nat) (cast : Bool) (goal : Expr) : MetaM Bool := do
  let key := (i, cast, goal)
  let memo := !goal.hasMVar
  if memo then
    if let some known := (← c.matched.get)[key]? then return known
  let fact := c.facts[i]!
  let statement ← if cast then c.normalizedFact i else pure fact.statement
  let result ← withoutModifyingState do
    let levels ← fact.levelParams.mapM fun _ => mkFreshLevelMVar
    let (_, _, stated) ← forallMetaBoundedTelescope
      (statement.instantiateLevelParams fact.levelParams levels) fact.arity
    withReducibleAndInstances (isDefEq stated goal)
  if memo then c.matched.modify (·.insert key result)
  return result

/-- Whether a fact the cited results state closes `goal` soundly: of those whose relation is the
goal's, those whose statement matches it (`CitedFacts.matches`), by `exact`; or, `cast`, through a
coercion, by `exact_mod_cast`, which closes `0 < ((radical xs).1 : ℝ)` from `0 < (radical xs).1`.
Each fact a cheap test refuses is not elaborated, and one tried is its own attempt, so that one
`exact_mod_cast` recovering with `sorry` does not stop the rest. -/
def CitedFacts.closes (c : CitedFacts) (cast : Bool) (goal : MVarId) : TacticM Answer := do
  if c.facts.isEmpty then return .no
  let p ← instantiateMVars (← goal.getType)
  let target ← if cast then c.normalizedGoal p else pure p
  let heads := [← relationHead? p, ← relationHead? target, none].eraseDups
  let candidates := heads.toArray.flatMap (c.byHead.getD · #[]) |>.qsort (· < ·)
  anyYes candidates fun i => do
    -- Through no coercion, `exact_mod_cast` is `exact`, tried already.
    if cast && target == p && (← c.normalizedFact i) == c.facts[i]!.statement then return .no
    unless ← c.matches i cast target do return .no
    let term := c.facts[i]!.term
    let tactic ← if cast then `(tactic| exact_mod_cast $term) else `(tactic| exact $term)
    closesSoundly goal tactic

/-- Whether `apply` closes `goal` soundly once `premise` closes each goal it leaves, as
`apply l <;> premise` would. The state is restored unless it does. Unless `unfolding`, the lemma has to
match the goal as the text has it, with only reducible definitions and instances unfolded: to see that a
lemma for `0 < (q : ℝ)` does not give `0 < (0 : ℝ)`, Lean would otherwise unfold the reals, and would stop
at the limit there. It is `unfolding` for the domain of an application convention: a book states its domains
over types of its own, whose lemmas meet a text about ℂ only behind the definition of its field. -/
def closesByLemma (unfolding : Bool) (apply : Syntax) (premise : MVarId → TacticM Answer) (goal : MVarId) :
    TacticM Answer :=
  closesSoundlyBy goal do
    if unfolding then evalTactic apply else withReducibleAndInstances (evalTactic apply)
    let closed ← allYes (← getGoals).toArray fun g => do
      if ← g.isAssigned then return .yes else premise g
    unless ← closed.get do throwError "a premise of the lemma is not closed"
    setGoals []

/-- The closers, parsed in the environment: the facts in scope, the cheap closing tactics, the facts
of the results the proof cites (`cited`, `CitedFacts.closes`), directly and through a coercion,
the derivation lemmas present, each for goals of its conclusion's form, and the other closing
tactics, those it can parse. A derivation lemma's premises are closed as a condition is, by a fact
in scope or a cited result's: `x ≠ 0` from a cited `0 < x`. -/
def closers (cited : Array Name := #[]) : MetaM (Array Closer) := do
  let env ← getEnv
  let parse (source : String) : Option Syntax :=
    (Parser.runParserCategory env `tactic source).toOption
  let tactics (sources : Array String) : Array Closer :=
    sources.filterMap fun source =>
      (parse source).map fun tactic =>
        { head? := none, closes := fun _ => (closesSoundly · tactic), label := shortText source 40 }
  let facts ← CitedFacts.ofResults cited
  let citedClosers : Array Closer := #[
    { head? := none, closes := fun _ => facts.closes false, label := "a cited result" },
    { head? := none, closes := fun _ => facts.closes true, forCasts := true,
      label := "a cited result, with casts" }]
  -- Parsed here, not quoted, so that `Fact.out` is the environment's, not a hygienic name.
  let premises : Array (MVarId → TacticM Answer) :=
    (#["assumption", "infer_instance", "exact Fact.out"].filterMap parse).map (fun tactic => (closesSoundly · tactic))
      ++ #[facts.closes false, facts.closes true]
  let premise (g : MVarId) : TacticM Answer := anyYes premises (· g)
  let lemmas := (derivationLemmas.toArray ++ taggedConditionLemmas env).filter env.contains
  let lemmaClosers ← lemmas.filterMapM fun l => do
    let some apply := parse s!"apply {l}" | return none
    let (head?, premiseHead?) ← try lemmaHeads l catch error => Unanswered.rethrow error; pure (none, none)
    return some { head?, premiseHead?, closes := (closesByLemma · apply premise), label := s!"apply {l}" }
  let (cheap, costly) := closingTactics.toArray.partition (cheapClosingTactics.contains ·)
  let casts := (tactics castClosingTactics.toArray).map ({ · with forCasts := true })
  return tactics #["assumption"] ++ tactics cheap ++ citedClosers ++ lemmaClosers ++
    tactics costly ++ casts

/-- The complement of a convention's degenerate case `p`, as a fact the closers read: `a ≠ b` for
`a = b`; in a linear order, `b ≤ a` for `a < b` and `b < a` for `a ≤ b`; `¬p` otherwise. -/
def complement (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  match p.getAppFnArgs with
  | (``Eq, #[_, a, b]) => mkAppM ``Ne #[a, b]
  | (``LT.lt, #[α, _, a, b]) =>
    if ← hasInstance `LinearOrder α then mkAppM ``LE.le #[b, a] else return mkNot p
  | (``LE.le, #[α, _, a, b]) =>
    if ← hasInstance `LinearOrder α then mkAppM ``LT.lt #[b, a] else return mkNot p
  | _ => return mkNot p

/-- Whether the convention `c` is one of the operation `op` at the explicit arguments `xs`: its
operation's, and on its type, reduced as in the operation registry, if it is for one type only. -/
def Convention.isFor (c : Convention) (op : Operation) (xs : Array Expr) : MetaM Bool := do
  unless c.operation == op.label do return false
  let some carrier := c.carrier? | return true
  let some x := xs[0]? | return false
  return (← typeOf x).getAppFn.isConstOf carrier

/-- Whether some side condition of `op` at `xs` is available once the degenerate cases of the
conventions `cs` are excluded, each case's complement (`complement`) a fact in scope, with the
closers for those facts (`Walk.conventionClosers`) tried after the others. -/
def availableExcluding (w : Walk) (op : Operation) (xs : Array Expr) (cs : Array Convention) :
    TermElabM Answer := do
  let mut facts := #[]
  for c in cs do
    let some p ← stateCondition c.case xs | return .no
    facts := facts.push (← complement p)
  let w := { w with closers := w.closers ++ w.conventionClosers }
  facts.toList.foldr (fun p k => withLocalDeclD `junk_fact p fun _ => k) do
    anyYes op.conditions.toArray fun alternative => allYes alternative.toArray fun template => do
      let some p ← stateCondition template xs | return .no
      available w p (required := false)

/-- The conventions the walk's declaration cites that cover an occurrence of `op` at `xs` whose
side conditions are not available: those of the operation, on its type (`Convention.isFor`), once
their cases are excluded (`availableExcluding`); of them, those it needs, each one whose case the
others do not exclude. And whether they cover it: there are none if they do not, or if there is
no telling whether they do or which it needs. -/
def coveringConventions (w : Walk) (op : Operation) (xs : Array Expr) : TermElabM (Array String × Answer) := do
  let relevant ← w.conventions.filterM (·.isFor op xs)
  if relevant.isEmpty then return (#[], .no)
  let covered ← availableExcluding w op xs relevant
  unless covered.isYes do return (#[], covered)
  if relevant.size == 1 then return (relevant.map (·.name), covered)
  let mut needed := #[]
  for c in relevant do
    match ← availableExcluding w op xs (relevant.filter (·.name != c.name)) with
    | .yes => pure ()
    | .no => needed := needed.push c
    | .stopped error => return (#[], .stopped error)
  return ((if needed.isEmpty then relevant else needed).map (·.name), covered)

/-- The closers tried only once a convention's degenerate case is excluded, for a fact its
complement gives with one in scope: `0 < x` from `0 ≤ x` and `x ≠ 0`, when a convention for a zero
base or argument is cited. Those the environment cannot parse are skipped. -/
def conventionClosers : MetaM (Array Closer) := do
  let env ← getEnv
  return #["exact LE.le.lt_of_ne' ‹_› ‹_›", "exact LE.le.lt_of_ne ‹_› ‹_›"].filterMap fun source =>
    (Parser.runParserCategory env `tactic source).toOption.map fun tactic =>
      { head? := some ``LT.lt, closes := fun _ => (closesSoundly · tactic), label := source }

/-- Record an occurrence of `op`, `e`, whose explicit arguments are `xs`, unless one alternative of its side
conditions is available. An alternative that no closer refutes, but at which one stopped, leaves the
occurrence undecided: it may have no junk value. A convention that would cover one does not settle that, since a
convention that covers nothing is refused. The text's acknowledgment does, where no convention would cover it. -/
def checkApplied (w : Walk) (op : Operation) (e : Expr) (xs : Array Expr)
    (required : Bool := false)
    (state : String → Array Expr → TermElabM (Option Expr) := stateCondition) :
    TermElabM Unit := do
  unless ← (try op.applies xs catch error => Unanswered.rethrow error; pure false) do return
  let mut missing? : Option (Array String) := none
  let mut undecided? : Option (Array String × Exception) := none
  for alternative in op.conditions do
    let mut missing := #[]
    let mut stopped := #[]
    for template in alternative do
      match ← state template xs with
      | none => missing := missing.push s!"{template} (which the check could not state here)"
      | some p => match ← available w p required with
        | .yes => pure ()
        | .no => missing := missing.push (← showExpr p)
        | .stopped error => stopped := stopped.push (← showExpr p, error)
    if !missing.isEmpty then
      if missing?.isNone then missing? := some missing
    else
      let some (_, error) := stopped[0]? | return
      if undecided?.isNone then undecided? := some (stopped.map (·.1), error)
  let missing := " and ".intercalate ((undecided?.map (·.1) <|> missing?).getD #[]).toList
  let (conventions, covered) ← if required then pure (#[], .no) else coveringConventions w op xs
  let acknowledged := if required then none else w.acknowledged
  let cited := w.conventions.map (·.name)
  let stopped? := match covered, undecided? with
    | .stopped error, _ | .yes, some (_, error) =>
      some (s!"whether the conventions it cites, {" and ".intercalate cited.toList}, cover a junk value here", error)
    | .no, some (_, error) => if acknowledged.isSome then none else some ("whether that is in scope", error)
    | _, none => none
  let mut undecided := none
  if let some (what, error) := stopped? then
    let said := shortText (← (← addMessageContext error.toMessageData).toString) 240
    undecided := some (.ofException error, s!"{what}: {said}")
  let occurrence ← showExpr e
  -- One without an answer is another finding than one with: here the check may have stopped, and elsewhere not. So is
  -- one that the text acknowledges: it says nothing about the same occurrence elsewhere.
  let key := toString (repr (op.label, w.side, occurrence, missing, conventions, undecided.isSome, acknowledged))
  if (← w.seen.get).contains key then return
  w.seen.modify (·.insert key)
  let finding : Finding := {
    decl := w.decl, label := op.label, junk := op.junk, side := w.side, occurrence, missing, acknowledged,
    undecided, conventions, cited, requiredDomain := required }
  w.found.modify (·.push finding)

/-- Check an occurrence of `op`, `e`, with explicit arguments `xs`; one with fewer than the
conditions read is read applied to fresh variables. The state is restored. -/
def checkOccurrence (w : Walk) (op : Operation) (e : Expr) (xs : Array Expr)
    (required : Bool := false)
    (state : String → Array Expr → TermElabM (Option Expr) := stateCondition) :
    TermElabM Unit :=
  withoutModifyingState do
    if xs.size ≥ op.arity then return ← checkApplied w op e xs required state
    forallBoundedTelescope (← inferType e) (op.arity - xs.size) fun ys _ => do
      if xs.size + ys.size < op.arity then return
      checkApplied w op (mkAppN e ys) (xs ++ ys) required state

/-- The conjuncts of `p`. -/
partial def conjuncts (p : Expr) : List Expr :=
  if p.isAppOfArity ``And 2 then conjuncts p.appFn!.appArg! ++ conjuncts p.appArg! else [p]

/-- `k` with the fact `p` in scope, if there is one, and each of its conjuncts, so that `a k ≠ 0`
is in scope where `a k ≠ 0 ∧ P` is. -/
def withFact {α : Type} (p? : Option Expr) (k : TermElabM α) : TermElabM α := do
  match p? with
  | some p =>
    let parts := conjuncts p
    withEachFact (if parts.length > 1 then p :: parts else [p]) k
  | none => k

/-- `k` with the facts `ps` in scope. -/
def withFacts {α : Type} (ps : List Expr) (k : TermElabM α) : TermElabM α :=
  ps.foldr (fun p k => withFact (some p) k) k

/-- `k` with what the locals `xs` say in scope, as facts of their own: the conjuncts of a
proposition, so that a premise or a choice's property `p ∧ q` gives `p` and `q`, and the
properties of a structure-typed local (`fieldFacts`). -/
def withConjunctsOf {α : Type} (xs : Array Expr) (k : TermElabM α) : TermElabM α := do
  let mut parts := []
  for x in xs do
    let t ← instantiateMVars (← inferType x)
    if ← isProp t then
      let cs := conjuncts t
      if cs.length > 1 then parts := parts ++ cs
    else
      parts := parts ++ (← fieldFacts x)
  withEachFact parts k

/-- What a range's membership `x ∈ s` says of `x`, by the membership lemmas
(`Junk.membershipLemmas`): `1 ≤ i` and `i ≤ n` for `i ∈ Finset.Icc 1 n`. -/
def unfoldMembership (fact : Expr) : TermElabM (List Expr) := do
  try
    let env ← getEnv
    let mut lemmas : SimpTheorems := {}
    for name in membershipLemmas do
      if env.contains name then lemmas ← lemmas.addConst name
    let ctx ← Simp.mkContext {} (simpTheorems := #[lemmas])
      (congrTheorems := ← getSimpCongrTheorems)
    let (result, _) ← simp fact ctx
    return if result.expr == fact then [] else conjuncts result.expr
  catch error => Unanswered.rethrow error; return []

/-- The negation of `p`. -/
def negation (p : Expr) : Expr := mkApp (mkConst ``Not) p

/-- `k` with the local `x` and what it says in scope (`withConjunctsOf`): its conjuncts, or its
properties, as `0 < n` for `n : ℕ+` and the bound of `i : Fin n`. -/
def withLocal {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → TermElabM α) :
    TermElabM α :=
  withLocalDecl n bi t fun x => withConjunctsOf #[x] (k x)

/-- `k` without the locals `drop` in scope. -/
def withoutLocals {α : Type} (drop : Array Expr) (k : TermElabM α) : TermElabM α := do
  let ids := drop.map (·.fvarId!)
  let lctx := ids.foldl (·.erase ·) (← getLCtx)
  let insts := (← getLocalInstances).filter fun inst => !ids.contains inst.fvar.fvarId!
  withLCtx lctx insts k

/-- Whether `e` contains one of ArtaReader's rules, so is ArtaReader text, not a justification. -/
def containsRule (e : Expr) : Bool :=
  (e.find? fun s => match s with
    | .const n _ => (`Arta.Rule).isPrefixOf n
    | _ => false).isSome

/-- Whether `body`, the body of a `let` in a proof, records the let's equation, `Rule.definedAs`
for its variable: the `let` is a `Let` sentence's, whose written type is a type (`elabLet`,
`defineAs`). The other lets in a proof are ArtaReader's own, with types no sentence writes, as the
case's value `In each case` gives the variable a case analysis is of (`defineCaseValue`), whose
type is the rule's conclusion at the case. -/
def recordsLetEquation (body : Expr) : Bool :=
  let body := body.consumeMData
  body.isAppOfArity ``Arta.Rule.definedAs 6 && body.getAppArgs[1]!.consumeMData == .bvar 0

/-- The heads that fix a fact for their summand or integrand: a finite sum or product over `s`, an
integral over an interval or a set. Each gives the index of the function argument and the template
of the fact over its variable `x0` and the arguments, `x1`, …, it names. -/
def rangeFacts (name : Name) (args : Array Expr) : Option (Nat × String × Array Expr) :=
  if (name == `Finset.sum || name == `Finset.prod) && args.size ≥ 5 then
    some (4, "x0 ∈ x1", #[args[3]!])
  else if name == `intervalIntegral && args.size ≥ 7 then
    some (3, "x0 ∈ Set.uIcc x1 x2", #[args[4]!, args[5]!])
  else if name == `MeasureTheory.integral && args.size ≥ 7 &&
      args[5]!.isAppOf `MeasureTheory.Measure.restrict then
    some (6, "x0 ∈ x1", #[args[5]!.appArg!])
  else none

/-- The side a rule's continuation introduces its binders on: a supposition, a choice, or a case
is a hypothesis; a definition's property is a definition; a claim is a conclusion. -/
def binderSide (rule : Name) : Side :=
  match rule.componentsRev.head? with
  | some (.str _ s) =>
    if ["suppose", "supposeDep", "supposeContrary", "byContradiction", "cases", "letSuch",
        "choose", "wlog", "iff", "induction", "process", "let"].contains s then .hypothesis
    else if ["defineBy", "defineProperties", "definedAs"].contains s then .definition
    else .conclusion
  | _ => .conclusion

/-- The side of a rule's explicit formula: a case's or a supposition's is a hypothesis, a
definition's specification a definition, a claim a conclusion. -/
def formulaSide (rule : Name) : Side :=
  match rule.componentsRev.head? with
  | some (.str _ s) =>
    if ["cases", "withoutLoss", "wlog"].contains s then .hypothesis
    else if ["defineBy", "defineProperties"].contains s then .definition
    else .conclusion
  | _ => .conclusion

/-- The implicit parameters of a rule that hold a formula of the text, which no continuation binds:
`Since p, q`'s reason `p`, the claim of `φ, a contradiction`, the claim `It suffices to show p`
reduces to, a part's statement, a supposition without loss of generality, a chain's terms. -/
def implicitFormulas (rule : Name) : List Name :=
  match rule.componentsRev.head? with
  | some (.str _ s) => match s with
    | "since" => [`p]
    | "contradiction" => [`φ]
    | "suffices" => [`p]
    | "parts" => [`a]
    | "wlog" => [`p]
    | "chain" | "closesSymm" => [`a, `b, `c]
    | "chainMem" => [`a, `b, `S]
    | "chainMemEq" | "chainMemWithin" => [`x, `S, `T]
    | _ => []
  | _ => []

/-- `e` with each projection of a structure's constructor application, `{ x := a, y := b }.y`,
replaced by the field it selects, `b`: what `e` means, the other fields unused. A case of an
induction on a derivation unifies its value with the rule's, as `step` with the step a row
constructs, so a goal the text states of `step.continuations` holds the whole record, whose other
fields, `uses`, its meaning does not read: the junk-value check reads what a formula means, not a
field of a record it never uses. A field it does use is still read. -/
def selectedFields (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e' := e.consumeMData
    -- A projection function applied to a constructor application, `S.y (S.mk a b) args`.
    if let .const f _ := e'.getAppFn then
      if let some info ← getProjectionFnInfo? f then
        let args := e'.getAppArgs
        if let some struct := args[info.numParams]? then
          let struct := struct.consumeMData
          if struct.isAppOf info.ctorName then
            let ctorArgs := struct.getAppArgs
            if let some field := ctorArgs[info.numParams + info.i]? then
              return .done (mkAppN field (args.extract (info.numParams + 1) args.size))
    -- A primitive projection of a constructor application.
    if let .proj _ i struct := e' then
      let struct := struct.consumeMData
      if let .const c _ := struct.getAppFn then
        if let some (.ctorInfo info) := (← getEnv).find? c then
          if let some field := struct.getAppArgs[info.numParams + i]? then
            return .done field
    return .continue)

mutual

/-- Read `e`, a formula of the walk's side, for the registry's operations. -/
partial def visit (w : Walk) (e : Expr) : TermElabM Unit := do
  match e with
  | .mdata _ b => visit w b
  | .proj _ _ s => visit w s
  | .forallE .. => visitForall w e
  | .lam n t b bi =>
    visit w t
    withLocal n bi t fun x => visit w (b.instantiate1 x)
  | .letE n t v b _ =>
    visit w t
    visit w v
    withLetDecl n t v fun x => visit w (b.instantiate1 x)
  | .app .. | .const .. => visitApp w e
  | _ => pure ()

/-- A chain of binders: each binder's type read on the other side, with the binders before it and
the premises after it that do not depend on it in scope; then the body. -/
partial def visitForall (w : Walk) (e : Expr) : TermElabM Unit :=
  forallTelescope e fun xs body => do
    for i in [:xs.size] do
      let t ← inferType xs[i]!
      let mut drop := #[]
      for j in [i:xs.size] do
        let tj ← inferType xs[j]!
        let later := xs.extract i j
        let independent := j > i && (← isProp tj) &&
          !tj.hasAnyFVar (fun id => later.any (·.fvarId! == id))
        unless independent do drop := drop.push xs[j]!
      let kept := (xs.extract 0 xs.size).filter (!drop.contains ·)
      withoutLocals drop (withConjunctsOf kept (visit { w with side := w.side.flip } t))
    withConjunctsOf xs (visit w body)

/-- An application: the connectives that put facts in scope, the choice operators, the
registry's operations; then its explicit arguments, but for proofs. -/
partial def visitApp (w : Walk) (e : Expr) : TermElabM Unit := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isLambda then
    if ApplicationDomains.mentionsDomain (← getEnv) e w.decl then
      let required := { w with requiredOnly := true }
      -- Read written domains before beta reduction discards unused data arguments.
      visit required (← inferType fn)
      lambdaTelescope fn fun xs body => withConjunctsOf xs (visit required body)
      for a in args do
        if ← isProof a then visitProof required none a else visit required a
    if !w.requiredOnly then
      visitDiscardedByBeta w fn args.toList
      visit w e.headBeta
    return
  let .const name _ := fn | do visit w fn; for a in args do visit w a
  if name == ``Arta.junkOk && args.size ≥ 3 then
    let why := match args[1]! with
      | .lit (.strVal s) => s
      | _ => "(a reason that is not a string literal)"
    visit { w with acknowledged := some why } args[2]!
    for a in args.extract 3 args.size do visit w a
    return
  if name == ``Not && args.size == 1 then
    return ← visit { w with side := w.side.flip } args[0]!
  if (name == ``And || name == ``Or) && args.size == 2 then
    let (a, b) := (args[0]!, args[1]!)
    let given (p : Expr) := if name == ``And then p else negation p
    withFact (some (given b)) (visit w a)
    withFact (some (given a)) (visit w b)
    return
  if name == ``ite && args.size ≥ 5 then
    visit w args[1]!
    withFact (some args[1]!) (visit w args[3]!)
    withFact (some (negation args[1]!)) (visit w args[4]!)
    for a in args.extract 5 args.size do visit w a
    return
  if choiceOperators.contains name && args.size ≥ 2 then
    let side := if w.side == .conclusion then .hypothesis else w.side
    visit { w with side } args[1]!
    if let some proof := args[2]? then
      if ApplicationDomains.mentionsDomain (← getEnv) proof w.decl then
        visitProof { w with requiredOnly := true } none proof
    for a in args.extract 3 args.size do visit w a
    return
  if !w.requiredOnly then
    for op in registry do
      if op.head != name then continue
      let infos := (← getFunInfoNArgs fn args.size).paramInfo
      let explicit := (args.zip infos).filterMap fun (a, info) =>
        if info.binderInfo.isExplicit then some a else none
      checkOccurrence w op e explicit
  if let some domain := ApplicationDomains.domain? (← getEnv) name then
    let infos := (← getFunInfoNArgs fn args.size).paramInfo
    let explicit := (args.zip infos).filterMap fun (a, info) =>
      if info.binderInfo.isExplicit then some a else none
    let condition := " ".intercalate
      (domain.predicate.toString :: domain.arguments.toList.map (fun i => s!"x{i}"))
    let operation : Operation := {
      head := name, label := "application domain", junk := "",
      arity := domain.arguments.foldl (fun n i => max n (i + 1)) 0,
      conditions := [[condition]] }
    checkOccurrence w operation e explicit (required := true)
      (state := fun _ xs => stateDomain domain fn args xs)
  visitArgs w name fn args

/-- What beta reduction of a written redex `fn args` discards, which the reduced formula no longer
shows: each binder's type, and each data argument whose binder the body does not mention. -/
partial def visitDiscardedByBeta (w : Walk) (fn : Expr) (args : List Expr) : TermElabM Unit := do
  match fn.consumeMData, args with
  | .lam _ t b _, a :: rest =>
    visit w t
    unless b.hasLooseBVar 0 || (← isProof a) do visit w a
    visitDiscardedByBeta w (b.instantiate1 a) rest
  | _, _ => pure ()

/-- The explicit data arguments of an application; a summand or an integrand with the fact its
range gives (`rangeFacts`). Proof fields and implicit data arguments are also read for mandatory
domains, without changing which arguments optional junk-value checks read. -/
partial def visitArgs (w : Walk) (name : Name) (fn : Expr) (args : Array Expr) :
    TermElabM Unit := do
  let infos := (← getFunInfoNArgs fn args.size).paramInfo
  let range? := rangeFacts name args
  for i in [:args.size] do
    let a := args[i]!
    if let some info := infos[i]? then
      if info.isProp then
        if ApplicationDomains.mentionsDomain (← getEnv) a w.decl then
          visitProof { w with requiredOnly := true } none a
        continue
      unless info.binderInfo.isExplicit && !info.isInstance do
        if ApplicationDomains.mentionsDomain (← getEnv) a w.decl then
          visit { w with requiredOnly := true } a
        continue
    match range?, a with
    | some (k, template, named), .lam n t b bi =>
      if k == i then
        visit w t
        withLocal n bi t fun x => do
          -- A sum over `s.filter p` also gives `p x`.
          let filtered? := named[0]?.bind fun s =>
            if s.isAppOfArity `Finset.filter 4 then some (mkApp s.appFn!.appFn!.appArg! x).headBeta
            else none
          let member? ← stateCondition template (#[x] ++ named)
          let unfolded ← match member? with
            | some member => unfoldMembership member
            | none => pure []
          withFact member? <| withFact filtered? <| withFacts unfolded <|
            visit w (b.instantiate1 x)
        continue
      visit w a
    | _, _ => visit w a

/-- Read a proof, `e`: each ArtaReader rule's explicit formulas and data, and the binder types of its
continuations, on `binder?`'s side if they are a rule's. The optional junk-value walk leaves
justifications opaque; mandatory domains also apply to native proof-local declarations and
justifications. Only optional junk checks remove unused record fields (`selectedFields`): a
written application still needs its domain when a surrounding projection discards it. -/
partial def visitProof (w : Walk) (binder? : Option Side) (e : Expr) : TermElabM Unit := do
  let fields (e : Expr) : MetaM Expr := if w.requiredOnly then pure e else selectedFields e
  match e with
  | .mdata _ b => visitProof w binder? b
  | .lam n t b bi =>
    if w.requiredOnly && binder?.isNone then
      -- Read the whole function type together, preserving independent later antecedents.
      visit w (← inferType e)
      return ← lambdaTelescope e fun xs body =>
        withConjunctsOf xs (visitProof w none body)
    if let some side := binder? then visit { w with side } (← fields t)
    withLocal n bi t fun x => visitProof w binder? (b.instantiate1 x)
  | .letE n t v b _ =>
    if w.requiredOnly then
      visit w t
      if ← isProp t then visitProof w none v
      else visit { w with side := .definition } v
    else
      -- The type a `Let` writes is a formula of the text: a `let` whose body records its equation
      -- is a sentence's, not a justification's or ArtaReader's own. Its value is read here or, for a
      -- `Let` opening the proof, in the type of its equation `x_def`.
      if recordsLetEquation b then visit { w with side := .definition } (← selectedFields t)
      if binder?.isSome then visit { w with side := .definition } (← selectedFields v)
    withLetDecl n t v fun x =>
      if w.requiredOnly then withConjunctsOf #[x] (visitProof w binder? (b.instantiate1 x))
      else visitProof w binder? (b.instantiate1 x)
  | .app .. | .const .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isLambda then
      if !w.requiredOnly then return ← visitProof w binder? e.headBeta
      -- Beta reduction can erase an unused binder's written proposition.
      visitProof w binder? fn
      for a in args do
        if ← isProof a then visitProof w none a else visit w a
      return
    if let .const name levels := fn then
      if w.requiredOnly then
        if let some proof := ApplicationDomains.auxiliaryProof? (← getEnv) w.decl name then
          if ApplicationDomains.mentionsDomain (← getEnv) proof.value w.decl then
            let body := proof.value.instantiateLevelParams proof.levelParams levels
            return ← visitProof w binder? (mkAppN body args).headBeta
      if (`Arta.Rule).isPrefixOf name then
        let infos := (← getFunInfoNArgs fn args.size).paramInfo
        let implicit := implicitFormulas name
        let params ← forallTelescope (← inferType fn) fun xs _ =>
          xs.mapM fun x => return (← x.fvarId!.getUserName)
        for i in [:args.size] do
          let a := args[i]!
          -- An argument past the rule's own parameters, which its result, a function, takes.
          let some info := infos[i]? | do
            if containsRule a || w.requiredOnly then
              if ← isProof a then visitProof w none a else if w.requiredOnly then visit w a
            continue
          if info.isProp then
            if containsRule a then visitProof w (some (binderSide name)) a
            else if w.requiredOnly && ApplicationDomains.mentionsDomain (← getEnv) a w.decl then
              visitProof w none a
          else if info.binderInfo.isExplicit || params[i]?.any implicit.contains then
            visit { w with side := formulaSide name } (← fields a)
        return
    if w.requiredOnly then
      -- A head that is not a name, a projection or an annotated term, is read as well.
      unless fn.isConst || fn.isFVar do visitProof w none fn
      let infos := (← getFunInfoNArgs fn args.size).paramInfo
      for i in [:args.size] do
        let a := args[i]!
        -- An argument past the head's parameters, which its result, a function, takes: `id h a`.
        let some info := infos[i]? | do
          if ← isProof a then visitProof w none a else visit w a
          continue
        if info.isProp then visitProof w none a
        else if info.binderInfo.isExplicit ||
            ApplicationDomains.mentionsDomain (← getEnv) a w.decl then
          visit w a
    else
      for a in args do
        if containsRule a then visitProof w none a
  | .proj _ _ s => if w.requiredOnly then visitProof w none s
  | _ => pure ()

end

/-- Whether the value `v` of a definition is compiled from recursion, so that its equations, not
its value, are what the text wrote. -/
def isRecursive (v : Expr) : Bool :=
  (v.find? fun s => match s with
    | .const ``WellFounded.fix _ => true
    | .const (.str _ "brecOn") _ | .const (.str _ "binductionOn") _ => true
    | _ => false).isSome

/-- Declarations whose mandatory application domains are read. Source evidence includes internal
names; ordinary names include declarations added by ArtaReader without a source range. Generated
projections, equations and recursors are checked through their source declaration. A reserved
name is generated only without a source range of its own: an authored `where eq_1` is source. -/
def isDomainChecked (env : Environment) (name : Name) : Bool :=
  let ranged := (declRangeExt.find? (level := .exported) env name <|>
    declRangeExt.find? (level := .server) env name).isSome
  (ranged || !(privateToUserName name).isInternalDetail) &&
    (ranged || !isReservedName env name) &&
    !isAuxRecursor env name && !isNoConfusion env name &&
    !env.isProjectionFn name && !Meta.isMatcherCore env name &&
    match env.find? name with
    | some (.thmInfo _) | some (.axiomInfo _) | some (.defnInfo _) | some (.opaqueInfo _)
    | some (.inductInfo _) => true
    | _ => false

/-- Whether `name` is one of Lean's generated equation, injectivity, induction, size and congruence
theorems, which the junk-value check reads through their source declaration. Their suffixes say what
they might be, and the absence of a declaration range that they are: Lean records one for every
declaration the text writes, and none for these. A source declaration named `inj` or `eq_def` is
still source. -/
def isGeneratedTheorem (env : Environment) (name : Name) : Bool :=
  match privateToUserName name with
  | .str _ s =>
    ["eq_def", "eq_unfold", "induct", "induct_unfolding", "mutual_induct", "inj", "injEq",
        "sizeOf_spec", "congr_simp", "fun_cases"].contains s &&
      (declRangeExt.find? (level := .exported) env name <|>
        declRangeExt.find? (level := .server) env name).isNone
  | _ => true

/-- The declarations the junk-value check reads: source declarations other than instances and
Lean's generated theorems. -/
def isChecked (env : Environment) (name : Name) : Bool :=
  !isGeneratedTheorem env name && isDomainChecked env name && !Meta.isInstanceCore env name

/-- Whether a declaration's mathematical text can mention a required application domain. A
structure's written field types are in its constructor type, not the inductive type itself. -/
def mentionsDomain (env : Environment) (info : ConstantInfo) : Bool :=
  ApplicationDomains.mentionsDomain env info.type info.name ||
    (info.value? (allowOpaque := true)).any (ApplicationDomains.mentionsDomain env · info.name) ||
    match info with
    | .inductInfo i => i.ctors.any fun name =>
      (env.find? name).any (fun constructor =>
        ApplicationDomains.mentionsDomain env constructor.type info.name)
    | _ => false

/-- Every declaration the reader checks: historical junk-value declarations, plus other source
declarations containing a required domain. Ordinary instances do not enter the junk-value walk. -/
def isRead (env : Environment) (name : Name) : Bool :=
  isChecked env name ||
    (isDomainChecked env name && (env.find? name).any (mentionsDomain env))

/-- The junk-value findings of the declaration `name`, acknowledged or not, in the order found.
The walk has a budget of its own, `arta.junkValueWalkHeartbeats`, counted from its start: it
reads a declaration already elaborated, whose own budget its elaboration has spent, and some
walks need more than Lean's default for a declaration. Within it each closer has a budget of its
own (`arta.junkValueHeartbeats`), never more than the walk has left (`askWithin`). A walk that
fails, running out included, is
reported as a finding of its own, so that a declaration never passes for want of a reading.
Its searches pass over no instance for its size: Lean does not say that it did.
The analysis returns diagnostic data only: discard its speculative proofs and metavariables so
that its simplifier's auxiliary lemmas never become declarations of the book being read. -/
private def readFindings (name : Name) (cited : Array Name) (requiredOnly : Bool)
    (read : Walk → TermElabM Unit) : TermElabM (Array Finding) := withoutModifyingState do
  let env ← getEnv
  let found ← IO.mkRef #[]
  let seen ← IO.mkRef ({} : Std.HashSet String)
  let decided ← IO.mkRef ({} : Std.HashMap (Bool × Expr × Array Expr) Answer)
  let walkBudget := arta.junkValueWalkHeartbeats.get (← getOptions)
  let conventions := if requiredOnly then #[] else
    (citedConventions env name).filterMap (findConvention? env)
  let log ← Core.getMessageLog
  Core.setMessageLog {}
  try
    tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxHeartbeats := walkBudget * 1000 }) <|
        withOptions (floorBudgets [anyInstanceSize]) <| withCurrHeartbeats do
      -- Preparing the cited facts can elaborate too. It belongs to this walk's budget,
      -- not to the caller's, which validation or a preceding declaration may have spent.
      let closers ← closers cited
      let conventionClosers ← if conventions.isEmpty then pure #[] else Junk.conventionClosers
      let w : Walk := {
        decl := name, side := .conclusion, acknowledged := junkOkReason.getParam? env name,
        conventions, closers, conventionClosers, found, seen, decided, requiredOnly }
      read w)
      fun e => do
        let why ← (try e.toMessageData.toString catch _ => pure "an exception")
        let why := if e.isMaxHeartbeat then s!"it ran out of heartbeats (the walk has \
          `arta.junkValueWalkHeartbeats`, {walkBudget} thousand): {why}" else why
        let finding : Finding := {
          decl := name, label := "the junk-value check", junk := "", side := .definition,
          occurrence := toString name, missing := "", acknowledged := none,
          unfinished := some (.ofException e, shortText why) }
        found.modify (·.push finding)
  finally
    Core.setMessageLog log
  -- A cited convention covers some junk value of the declaration, or its citation is refused. Where a finding has no
  -- answer there is no telling, and the finding stops the check (`Mode.effectOf`).
  let all ← found.get
  if all.any (·.unanswered?.isSome) then return all
  let used := all.flatMap (·.conventions)
  let unused := conventions.filter (!used.contains ·.name) |>.map fun c => {
    decl := name, label := "the convention clause", junk := "", side := .conclusion,
    occurrence := c.name, missing := "", acknowledged := none, unusedConvention := some c.name
    : Finding }
  return all ++ unused

/-- Read one declaration's mathematical text, using the same walk for optional junk-value
findings and mandatory application domains. -/
def findings (name : Name) (requiredOnly : Bool := false) : TermElabM (Array Finding) := do
  let env ← getEnv
  let some info := env.find? name | return #[]
  let requiredOnly := requiredOnly || !isChecked env name
  if requiredOnly && !mentionsDomain env info then return #[]
  let cited := match info with
    | .thmInfo t => citedResults env name t.value
    | _ => #[]
  readFindings name cited requiredOnly fun w => do
    match info with
    | .thmInfo t =>
      visit w t.type
      if requiredOnly || t.value.getUsedConstants.any (`Arta.Rule).isPrefixOf then
        visitProof w none t.value
      if !requiredOnly && ApplicationDomains.mentionsDomain env t.value name then
        visitProof { w with requiredOnly := true } none t.value
    | .axiomInfo a => visit w a.type
    | .opaqueInfo o =>
      visit w o.type
      if ApplicationDomains.mentionsDomain env o.value name then
        visit { w with requiredOnly := true } o.value
    | .defnInfo d =>
      let w := { w with side := .definition }
      visit w d.type
      if isRecursive d.value then
        for eqn in (← getEqnsFor? name).getD #[] do visit w (← getConstInfo eqn).type
      else visit w d.value
    | .inductInfo i =>
      for c in i.ctors do visit { w with side := .definition } (← getConstInfo c).type
    | _ => pure ()

/-- Mandatory domains in a fully elaborated formula and, optionally, a ArtaReader proof. The
surrounding context contributes its stated facts; no junk-value acknowledgment is an opt-out.
Readers call this again in their independently reconstructed contexts. -/
def requiredDomainFindings (expression : Expr) (proof? : Option Expr := none)
    (name : Name := `«this formula») : TermElabM (Array Finding) := do
  let env ← getEnv
  unless ApplicationDomains.mentionsDomain env expression name ||
      proof?.any (ApplicationDomains.mentionsDomain env · name) do return #[]
  let cited := (proof?.map (citedResults env name)).getD #[]
  readFindings name cited true fun w => do
    let locals := (← getLCtx).foldl (fun xs d => xs.push d.toExpr) #[]
    withConjunctsOf locals do
      visit w expression
      if let some proof := proof? then visitProof w none proof

end Junk

open Lean Elab Command in
/-- Application domains are checked after complete commands, so a later antecedent can supply
the condition. This check has no disabling option; readers independently repeat it. -/
def applicationDomainLinter : Linter where
  name := `arta.applicationDomains
  run := withSetOptionIn fun command => do
    let env ← getEnv
    unless ApplicationDomains.registrations.getState env do return
    let names := (Prerequisites.declaredIn (← getInfoTrees)).toArray.qsort Name.lt
    for name in names do
      unless Junk.isDomainChecked env name do continue
      for finding in ← liftTermElabM (Junk.findings name (requiredOnly := true)) do
        logErrorAt command finding.messageData
    if command.isOfKind ``Lean.Parser.Command.example ||
        (command.isOfKind ``Lean.Parser.Command.declaration &&
          command[1].isOfKind ``Lean.Parser.Command.example) then
      -- Lean discards an example's temporary declaration after saving its environment here.
      -- Read that source example, not unrelated generated declarations in the same tree.
      let examples := (← getInfoTrees).foldl
          (init := (#[] : Array (Name × Environment))) fun found tree =>
        tree.foldInfo (init := found) fun ctx info found =>
          match info with
          | .ofTermInfo ti =>
            match ti.isBinder, ti.expr.constName? with
            | true, some name =>
              if privateToUserName name == ctx.currNamespace ++ `_example &&
                  (ctx.env.getModuleIdxFor? name).isNone && ctx.env.contains name &&
                  !found.any (·.1 == name) then found.push (name, ctx.env)
              else found
            | _, _ => found
          | _ => found
      for (name, exampleEnv) in examples do
        for finding in ← liftTermElabM
            (withEnv exampleEnv (Junk.findings name (requiredOnly := true))) do
          logErrorAt command finding.messageData

initialize Lean.Elab.Command.addLinter applicationDomainLinter

/-- The junk-value findings of the declarations `names` the check reads (`Junk.isRead`), by
declaration, in the order given. -/
def junkValueFindings (names : Array Name) : TermElabM (Array Junk.Finding) := do
  let env ← getEnv
  names.filter (Junk.isRead env) |>.foldlM (init := #[]) fun all name =>
    return all ++ (← Junk.findings name)

open Lean Elab Command in
/-- Elaborate `cmd`, then run the junk-value check on the declarations it adds, reporting each
finding as an error and each acknowledged one, or one under a cited convention, as information, if the check
has an answer. -/
def elabJunkChecked (cmd : Syntax) : CommandElabM Unit := do
  let before : Std.HashSet Name := .ofList ((← getEnv).constants.map₂.toList.map (·.1))
  elabCommand cmd
  let added := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (!before.contains ·)
  let added := added.toArray.qsort (·.toString < ·.toString)
  for f in ← liftTermElabM (junkValueFindings added) do
    match Junk.Mode.fail.effectOf f with
    | .passes => logInfoAt cmd f.messageData
    | .refuses | .stops _ => logErrorAt cmd f.messageData

open Lean Elab Command in
/-- `junk_checked cmd`: elaborate `cmd`, then run the junk-value check on the declarations it adds,
reporting each finding as an error and each acknowledged one as information. `arta-lean check`
runs the check on every command without it. -/
elab "junk_checked " cmd:command : command => elabJunkChecked cmd

open Lean Elab Command in
/-- `/-- doc -/ junk_checked def …`: the same, the docstring the declaration's. -/
elab doc:docComment "junk_checked " cmd:command : command => do
  unless Arta.Theorems.isDeclaration cmd.raw do
    throwErrorAt doc "a docstring before `junk_checked` documents the declaration after it, but \
      this is not one"
  let modifiers := cmd.raw[0]
  unless modifiers[0].getNumArgs == 0 do
    throwErrorAt doc "the declaration after `junk_checked` has a docstring already"
  elabJunkChecked (cmd.raw.setArg 0 (modifiers.setArg 0 (mkNullNode #[doc])))

/-! ## Registering a convention

A junk value a source relies on deliberately is a registered convention, which only the Almanac's chunks register, so that a book cannot
widen its own check:

    register_junk_convention "total real division" for "division" on ℝ at "x1 = 0"
      real_division_by_zero : ∀ x : ℝ, x / 0 = 0 := div_zero

registers the convention `total real division`: the junk value of the registry's operation
`division` (`Junk.registry`), on `ℝ`, in the degenerate case `x1 = 0` over the operation's explicit
arguments, as its side conditions are written; and declares the theorem `real_division_by_zero`,
its defining equation. The equation is a checked fact, and it must be the operation's equation in
that case: its conclusion an equation whose left side is the operation, on the convention's type,
at arguments where the case holds, by reduction or by the equation's own hypotheses. An equation
of something else, `x / 1 = x`, is refused, as is one Lean does not accept. The equation cites its
own convention, which covers its junk value.
-/

/-- `register_junk_convention "name" for "operation" on T at "case" equation : φ := proof`: register
a junk-value convention, in a chunk of the Almanac only (`Arta.Junk.Convention`). -/
syntax (name := registerJunkConvention) "register_junk_convention " str ppSpace &"for " str
  (ppSpace &"on " term:max)? ppSpace &"at " str
  ppIndent(ppLine ident " : " term " := " term) : command

namespace Junk

open Lean Meta Elab Term Command

/-- Whether the convention `c`'s case holds at the explicit arguments `xs`, by reduction or by a
fact in scope: `x / 0` is division at `x1 = 0`, and `x` under `x < 0` is at `x0 < 0`. -/
def caseHolds (c : Convention) (xs : Array Expr) : TermElabM Bool := do
  let some p ← stateCondition c.case xs | return false
  if let some (_, a, b) := p.eq? then
    if ← isDefEq a b then return true
  (← factsInScope).anyM fun fact => isDefEq fact p

/-- Whether `type` is the defining equation of the convention `c`: under its binders and
hypotheses, an equation whose left side is `c`'s operation, on its type, at arguments where `c`'s
case holds (`caseHolds`). -/
def isDefiningEquation (c : Convention) (type : Expr) : TermElabM Bool :=
  forallTelescope type fun _ conclusion => do
    let some (_, lhs, _) := conclusion.eq? | return false
    let .const head _ := lhs.getAppFn | return false
    let args := lhs.getAppArgs
    let infos := (← getFunInfoNArgs lhs.getAppFn args.size).paramInfo
    let xs := (args.zip infos).filterMap fun (a, info) =>
      if info.binderInfo.isExplicit then some a else none
    registry.anyM fun op => do
      unless op.head == head && op.label == c.operation && xs.size ≥ op.arity do return false
      unless ← (try op.applies xs catch error => Unanswered.rethrow error; pure false) do return false
      unless ← c.isFor op xs do return false
      caseHolds c xs

/-- A convention's name: words, as a statement's clause reads them (`Preamble.conventionNamesOf`),
without `and`, which joins two. -/
def isConventionName (name : String) : Bool :=
  !name.isEmpty && name.all (fun ch => ch.isAlpha || ch == ' ' || ch == '-' || ch == '\'') &&
    Preamble.conventionNamesOf name == #[name]

@[command_elab registerJunkConvention] def elabRegisterJunkConvention : CommandElab := fun stx => do
  let env ← getEnv
  unless Prerequisites.libraryKindOf env == some .chunk do
    throwErrorAt stx[0] "only the Almanac's chunks (`arta_chunk`) register a junk-value \
      convention, so that a book cannot widen its own check: cite one the Almanac \
      registers, `Then, under …, q`, or acknowledge the junk value, `junk_ok \"why\"`"
  let some name := stx[1].isStrLit? | throwUnsupportedSyntax
  unless isConventionName name do
    throwErrorAt stx[1] "a convention's name is words, as `total real division`, without `and`, \
      which joins two in a statement's clause"
  if (conventionExt.getState env).contains name then
    throwErrorAt stx[1] "a convention is registered as \"{name}\" already"
  let some operation := stx[3].isStrLit? | throwUnsupportedSyntax
  unless registry.any (·.label == operation) do
    let labels := (registry.map (·.label)).eraseDups
    throwErrorAt stx[3] m!"no operation of the junk-value registry is \"{operation}\": the registry \
      has {", ".intercalate (labels.map fun l => s!"\"{l}\"")}"
  let carrier? ← if stx[4].getNumArgs == 0 then pure none else do
      let type := stx[4][1]
      let head? ← runTermElabM fun _ => do
        let e ← Term.withoutErrToSorry (Term.elabTerm type none)
        Term.synthesizeSyntheticMVarsNoPostponing
        return (← whnfR (← instantiateMVars e)).getAppFn.constName?
      let some head := head? | throwErrorAt type "the type a convention is for is a constant, as `ℝ`"
      pure (some head)
  let some case := stx[6].isStrLit? | throwUnsupportedSyntax
  let id := stx[7]
  -- The defining equation, a theorem Lean checks.
  let theoremCmd ← `(command| theorem $(⟨id⟩):ident : $(⟨stx[9]⟩) := $(⟨stx[11]⟩))
  elabCommand theoremCmd
  let some declName ← DeclarationNames.declarationName? id
    | throwErrorAt id "the convention's defining equation was not declared"
  let some info := (← getEnv).find? declName
    | throwErrorAt stx[9] "the convention's defining equation was not declared"
  if info.type.hasSorry || info.value?.any (·.hasSorry) then
    throwErrorAt stx[9] "the convention's defining equation is not proved: a convention's equation \
      is a checked fact"
  let convention : Convention :=
    { name, operation, carrier?, case, equation := declName, module := env.mainModule }
  let defining ← runTermElabM fun _ => isDefiningEquation convention info.type
  unless defining do
    throwErrorAt stx[9] m!"this is not the defining equation of {operation} in the case `{case}`: \
      its conclusion must be an equation whose left side is {operation}\
      {match carrier? with | some c => m!" on {c}" | none => m!""} at arguments where the case \
      holds, by reduction or by the equation's hypotheses"
  modifyEnv (conventionExt.addEntry · convention)
  modifyEnv (citedConventionsExt.addEntry · (declName, name))

end Junk

end Arta
