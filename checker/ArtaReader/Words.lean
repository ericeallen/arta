import ArtaReader.Claims
import ArtaReader.Cases
import ArtaReader.General

/-!
# Claims, their reasons, and the general sentence's parts

The general sentence (`Arta.generalSentence`, G5) is a lead, its reasons and its move. Here are
its parts that concern claims and reasons: the leads and the reason words, generated from the word
table (`Arta.claimWords`, `declareSentenceWords`), which stays the one source for them; the
reasons `By X`, `Because p` (also `Since p`) and a cited subject, `3.21 implies that`; what a reason
cites (`citedList`); the claim as a move (`claimMove`); and the general sentence's elaborator. A
claim word of the table is no sentence form of its own: `Then q` is the lead `Then` and the claim
`q`, `Hence q` the reason word `Hence` and the claim.
-/

namespace Arta

open Lean Meta Elab Command Tactic

/-- The syntax of a phrase: its words non-reserved, so that no identifier is taken from
Lean or Mathlib, optional words in `(…)?`, and its first word in either case. -/
def phraseSyntax (phrase : String) : String :=
  " ".intercalate <| (phraseWords phrase).zipIdx.map fun (w, i) =>
    let atom := s!"&\"{w.text}\""
    if w.optional && i > 0 then s!"(ppSpace {atom})?"
    -- The first word may also be written in lowercase, as after "To do this, …".
    else if i == 0 && w.text.front.isUpper then
      s!"({atom} <|> &\"{w.text.decapitalize}\")"
    else atom

/-- Elaborate one command given as source text. -/
def elabCommandText (text : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok command => elabCommand command
  | .error e => throwError "could not declare {text}: {e}"

/-- The name a reason is bound under, which no justification can write, so that `this` still
names the latest fact; `‹p›` refers to it. It is not hygienic either, so that a justification's
`next a b` or `rename_i`, which name the inaccessible hypotheses, leave it alone. -/
def reasonBinderName : Name := .num `reason 1

/-- Remove the reason `r`, named `name`, from the local context of each goal
that has it, in place, after the move it is the reason for: the sentences after it cannot cite
it, and `Thus` and the latest fact do not see it, though the proof term keeps it in scope
(`Matches.reasoned`). Each goal keeps its identity, by which a later sentence finds its place, an
open case or a part, as `MVarId.clear`, which makes a new goal, would not. The copies a move
binds again of it go too: Mathlib's `wlog` reverts every hypothesis and its branch binds the
reason again, under its name, `reason.1`, which no other hypothesis has. A goal in which something
depends on the reason, its type or a later hypothesis, keeps it, but as an implementation detail,
which no citation, `‹p›`, `Thus` or the latest fact, nor automation, sees: the text cannot use it
after the move, as the certificate marks it gone (`Step.reasonedBy`). The goals `others`, open
before the sentence, are left alone. -/
def hideReason (r : FVarId) (name : Name) (others : List MVarId := []) :
    TacticM Unit := do
  for goal in ← getGoals do
    if others.contains goal then continue
    goal.withContext do
      let lctx ← getLCtx
      let mut hidden : Array LocalDecl := #[]
      for d in lctx do
        if d.isImplementationDetail then continue
        if d.fvarId == r then hidden := hidden.push d
        -- A copy has the reason's name, which no other fact has; an operation's derived fact,
        -- named `this` as every claim is, has no copy taken.
        else if name == reasonBinderName && d.userName == name then hidden := hidden.push d
      let target ← instantiateMVars (← goal.getType)
      let mut erased := #[]
      let mut dependedOn := #[]
      for h in hidden do
        let mentions (e : Expr) : Bool := e.containsFVar h.fvarId
        let mut dependent := mentions target
        for d in lctx do
          if d.index > h.index then
            if mentions (← instantiateMVars d.type) ||
                (d.value?.any fun v => mentions v) then dependent := true
        if dependent then dependedOn := dependedOn.push h.fvarId
        else erased := erased.push h.fvarId
      unless erased.isEmpty && dependedOn.isEmpty do
        goal.modifyLCtx fun lctx =>
          let lctx := erased.foldl (fun l x => l.erase x) lctx
          dependedOn.foldl (fun l x => l.setKind x .implDetail) lctx

/-- Run `move`, the move of a sentence whose reason `reason`, proved by `reasonProof`, has a proof
(`Because p, S`, an operation before `S`): `Rule.because`, the reason the next fact of the move's
goal, named `name`, given to `move`; then the reason is gone from the goals the move leaves
(`hideReason`). -/
def withReason (reason reasonProof : Expr) (move : FVarId → TacticM Unit)
    (name : Name := reasonBinderName) : TacticM Unit := do
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  let target ← goal.getType
  let body ← mkFreshExprSyntheticOpaqueMVar (← mkArrow reason target)
  goal.assign (mkAppN (mkConst ``Rule.because) #[reason, target, reasonProof, body])
  let (r, inner) ← body.mvarId!.intro name
  setGoals (inner :: others)
  move r
  hideReason r name others

/-- The assertion that a move's proof uses the reason `r`, proved by `reasonProof`
(`usesReason`); `unused` says that it does not. -/
def usesReasonAssertion (stx : Syntax) (r : FVarId) (reasonProof : Expr) (unused : MessageData) :
    Assertion := fun proof => do
  unless ← Arta.usesReason proof (← r.getDecl) reasonProof do assertionFails stx unused

/-- Prove the claim `chain` of the sentence `stx` from `reason`, proved by `reasonProof`,
and continue with it: `Rule.because`, then the claim's rule, as a claim without a reason
continues. The justification must use the reason; `unused` says that it does not. It does not
see the facts `hidden`, which the rest of the proof sees again. A reason that is a new fact, as
an operation derives, is the latest fact itself, and is named `this` (`reasonName`). -/
def sinceWith (stx : Syntax) (reason reasonProof : Expr) (chain : Syntax) (unused : MessageData)
    (hidden : Array FVarId := #[]) (reasonName : Name := reasonBinderName) (word : Word := .note)
    (also : Assertion := fun _ => pure ()) (hints : Array Syntax := #[])
    (hypothesis? : Option Syntax := none) : TacticM Unit :=
  withReason reason reasonProof (name := reasonName) fun r => do
    let inner ← getMainGoal
    let others := (← getGoals).drop 1
    -- The claim is proved where the facts operated on are not seen: a goal of its own, which
    -- nothing else uses, so that the rest of the proof, under `inner`, still sees them.
    let proving ← if hidden.isEmpty then pure inner else do
      let scratch ← inner.withContext do mkFreshExprSyntheticOpaqueMVar (← inner.getType)
      scratch.mvarId!.tryClearMany hidden
    setGoals [proving]
    let usesReason : Assertion := fun proof => do
      usesReasonAssertion stx r reasonProof unused proof
      also proof
    -- A claim for every value in a range, "we conclude that q for each k ∈ Fin n", is the
    -- claim "if k ∈ Fin n, then q".
    -- `Because r, if p, then q`: the claim under `p`, `hypothesis?`.
    let range? ← match hypothesis? with
      | some p => pure (some p)
      | none => rangeOf? chain
    let proved ← match range? with
      | some range =>
        proveIfClaim stx range chain word none usesReason hints (ranged := hypothesis?.isNone)
      | none => proveClaim stx chain word (also := usesReason) (hints := hints)
    -- The goals open besides this one stay open after it.
    setGoals (inner :: others)
    let more := consequencesOf chain
    -- A claim with no ending that does not state the goal is noted, and then used as the fact
    -- `this` (`asFact := false`), as a reasoned claim always was: a fact so noted does not also
    -- complete an equivalence of conditions, whose last implication the next sentence may
    -- still state. Any other claim is used as a claim without a reason is.
    let target ← inner.getType
    let noted ← if proved.ending.isNone && proved.named?.isNone then do
        let saved ← saveState
        let closes := (← provesGoal proved.claim proved.proof target).isSome
        saved.restore
        pure (!closes || !more.isEmpty)
      else pure false
    if noted then
      let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow proved.claim target)
      inner.assign (mkAppN (mkConst ``Rule.note) #[proved.claim, target, proved.proof, rest])
      let (claimed, restGoal) ← rest.mvarId!.intro `this
      setGoals (restGoal :: others)
      useClaim { proved with proof := .fvar claimed } (asFact := false) (final := more.isEmpty)
    else useClaim proved (final := more.isEmpty)
    -- What follows the claim, its consequences among it, does not see the reason.
    hideReason r reasonName others
    elabConsequences more

/-- The standalone endings of an argument: completeness, a completed implication,
or a contradiction. All spellings are modes of one sentence production. -/
declare_syntax_cat arta_ending (behavior := both)
@[run_parser_attribute_hooks] def endingModes : Parser.Parser := modeCategory `arta_ending
syntax (name := endingProduction) endingModes : arta_sentence

/-- `This is a contradiction`: the latest fact, whatever it is named, contradicts what precedes it,
which closes the goal, as a claim's ending `, a contradiction` says (the standalone ending of that
ending): the contradiction negates the latest fact or is negated by it, or failing that closes by
inspection, and it must involve the latest fact. -/
syntax (name := isContradiction) (&"This" <|> &"this") &"is" &"a" &"contradiction" :
  arta_ending

@[tactic isContradiction] def elabIsContradiction : Tactic := fun stx => withMainContext do
  let some fact ← lastFact
    | throwErrorAt stx "`This is a contradiction`, but no fact precedes it"
  let target ← getMainTarget
  let claim ← instantiateMVars fact.type
  let absurd ← mkFreshExprSyntheticOpaqueMVar (← mkArrow claim (mkConst ``False))
  let (claimed, falsity) ← absurd.mvarId!.intro `this
  unless ← (directContradiction falsity claimed : TacticM Bool) <||>
      (Option.isSome <$> evidenceCheck (firstCloser falsity stockOracle)) do
    -- Reported, and admitted, so that the rest of the proof still checks.
    assertionFails stx m!"`This is a contradiction`, but no contradiction with the latest \
      fact{indentExpr claim}\ncloses by inspection; state what it contradicts"
    falsity.assign (← mkSorry (mkConst ``False) (synthetic := true))
  let uses ← falsity.withContext do
    let falsity ← instantiateMVars (mkMVar falsity)
    pure (falsity.hasSyntheticSorry || (← usesFact falsity #[← claimed.getDecl]))
  unless uses do
    assertionFails stx m!"`This is a contradiction`, but the contradiction does not involve the \
      latest fact: what precedes it is already contradictory"
  closeMainGoal `Arta (mkAppN (mkConst ``Rule.contradiction)
    #[claim, target, fact.toExpr, ← instantiateMVars absurd])

/-- The induction hypothesis, as a reason: `our induction hypothesis`, or, in a case of a
structural induction, `the induction hypothesis for g`, the hypothesis `ihg` for its field `g`. -/
syntax inductionHypothesis := (&"our" <|> &"Our" <|> &"the" <|> &"The") &"induction" &"hypothesis"
  (&"for" ident)?

/-- The induction hypotheses of a case, together: `the induction hypotheses`. -/
syntax inductionHypotheses := (&"our" <|> &"Our" <|> &"the" <|> &"The") &"induction" &"hypotheses"

/-- The definition of a value the proof introduced with its defining property, as `Choose
S such that p` introduces `S` with `hS : p`: `the definition of S`. -/
syntax definitionOf := (&"the" <|> &"The") &"definition" &"of" ident

/-- A name `the definitions of` lists, never `the` or `our`, which begin the list's next item. -/
syntax definedNameItem := notFollowedBy(&"the" <|> &"The" <|> &"our" <|> &"Our") ident

/-- The names `the definitions of` lists, as prose lists them, `f and g`, `f, g, and h`: several
need the `and`, so that the comma after a list, `By the definitions of f and g, q`, is never read
as joining another name, as a cited list's items are joined (`citedList`). -/
syntax definedNames := definedNameItem
  (atomic((atomic(", " definedNameItem))* (",")? &"and" definedNameItem))?

/-- The definitions of several values or notions, one item of a cited list (G6's `the definition
of Names`): `the definitions of f and g`, `the definitions of f, g, and h`, each name cited as `the
definition of` cites it. -/
syntax definitionsOf := (&"the" <|> &"The") &"definitions" &"of" definedNames

/-- A simultaneous induction's hypothesis for a field, cited by its claim's label: `(b) for t`,
the hypothesis named so. -/
syntax claimHypothesis := "(" ident ")" &"for" ident

/-- The hypothesis a `By` reason cites, for the induction hypothesis (`ih`), a simultaneous
induction's (`(b) for t`), and the definition of a value `S` (`hS`), and otherwise the reason
itself. -/
def citedReason (reason : Syntax) : Syntax :=
  if reason.getKind == ``inductionHypothesis then
    if reason[3].getNumArgs != 0 then mkIdent (Cases.hypothesisName reason[3][1].getId)
    else mkIdent `ih
  else if reason.getKind == ``claimHypothesis then
    let label := reason[1].getId.toString
    match label.toList with
    | [c] => mkIdent (Cases.claimHypothesisName c reason[4].getId)
    | _ => reason
  else if reason.getKind == ``definitionOf then
    mkIdent (reason[3].getId.appendBefore "h")
  else reason

/-- The constant a cited name `x` denotes: the one global constant it resolves to in scope,
or `x` as written if it resolves to none or to several. The certificate's round trip reads a cited
name the same way (`Certify.RoundTrip.resolveCited`), so the text and the semantics cite one
constant. -/
def citedConstant (x : Name) : CoreM Name := do
  match (← resolveGlobalName x).filter (·.2.isEmpty) with
  | [(global, _)] => return global
  | _ => return x

/-- The equations by which a book or a library defines the notion `x`, a resolved name, in the
order they are tried: `X_def`, then `isX_def` for `IsX`, its last component decapitalized. They
are arta-semantics' `libraryDefinitionNames`, which ArtaReader cannot import;
the reader tests proves the two equal. -/
def definitionEquationNames (x : Name) : List Name :=
  let defined : Name := match x with
    | .str p s => .str p (s ++ "_def")
    | x => .str x "_def"
  [defined, match x with
    | .str p s => .str p (s.decapitalize ++ "_def")
    | _ => defined]

/-- What a reason cites, as `citedReason`, except that "the definition of X" for a value the
proof defined, `Define X = t`, cites its equation `X_def`, and for a notion the book defines,
not a value the proof introduced, its defining equation, `X_def` (or
`x_def` for a predicate `IsX`): "the definition of the trace of an operator" is `trace_def`.
`none` if it names neither. -/
def resolvedReason? (reason : Syntax) : TermElabM (Option Syntax) := do
  -- Under hygiene, `this` is the record's latest fact, and the names inside justifications are
  -- no sentence's to cite (`ArtaReader/JustificationNames.lean`).
  if let some resolved ← Hygiene.visibleReason? reason then return some resolved
  -- The induction hypothesis of a structural case is named after its field.
  if reason.getKind == ``inductionHypothesis then
    let field? := if reason[3].getNumArgs != 0 then some reason[3][1].getId else none
    -- Under hygiene, the record's, and never Lean's `ih` where the record has none.
    if ← Hygiene.enabled then
      match ← Hygiene.citedHypothesis field? with
      | .ok d => return some (mkIdent d.userName)
      | .error why => throwErrorAt reason why
    let cited? ← Cases.citedHypothesis? field?
    return some (cited?.map (fun d => (mkIdent d.userName).raw) |>.getD (citedReason reason))
  unless reason.getKind == ``definitionOf do return some (citedReason reason)
  -- A value the proof defined, `Define S = …`: its equation, `S_def`.
  let equation := reason[3].getId.appendAfter "_def"
  if let some d := (← getLCtx).findFromUserName? equation then
    if (← definitionEquations.get).contains d.fvarId then return some (mkIdent equation)
  let hypothesis := (citedReason reason).getId
  -- The hypothesis `Choose S such that p` generated, under hygiene a name no source writes.
  if let some d ← Hygiene.findGenerated? hypothesis then return some (mkIdent d.userName)
  let x := reason[3].getId
  let global? ← bookDefinition? x
  -- A value in scope shadows the book's definition of the same name, as a reader reads `x`:
  -- with no equation of its own, it has no definition to cite.
  if ((← getLCtx).findFromUserName? x).isSome then
    if let some found := global? then
      throwErrorAt reason[3] m!"`{x}` here is the value in scope, which has no definition the \
        proof gave; it shadows `{found.getId}`, the book's definition of that name"
    return none
  return global?
where
  /-- The book's or the library's definition of `x`: its defining equation, `X_def` (or `x_def`
  for a predicate `IsX`), or else its equations. The equations are named after the constant `x`
  resolves to (`citedConstant`), not after `x` as written, and looked up exactly, as
  arta-semantics' `DefinitionCited` finds them in the signature: `the definition of IsX`
  written in namespace `Foo` cites `Foo.isX_def`, in the text and in the semantics alike. -/
  bookDefinition? (x : Name) : TermElabM (Option Ident) := do
    let env ← getEnv
    for candidate in definitionEquationNames (← citedConstant x) do
      if env.contains candidate then return some (mkIdent candidate)
    -- A definition of the library or the book: its equations, which the justification must
    -- use, as a function defined by well-founded recursion is unfolded only by them.
    try
      let found ← realizeGlobalConstNoOverload (mkIdent x)
      if (← getEnv).find? found matches some (.defnInfo _) then return some (mkIdent found)
    catch _ => pure ()
    return none

/-- `This contradicts X` (also `X and Y`, `X, Y, and Z`): the latest fact, whatever it is named
(`lastFact`, as `This implies` reads it), contradicts `X`, a fact or a result, which closes the
goal; the contradiction must use the fact and each `X`. A claim says the same with the ending
`, which contradicts X`. -/
syntax (name := contradictsSentence) (&"This" <|> &"this") &"contradicts" contradicted :
  arta_ending

@[tactic contradictsSentence] def elabContradicts : Tactic := fun stx => withMainContext do
  refuseListedAfter stx[2][0] stx[2][1].getArgs
  -- What it cites, resolved as `By` resolves it: `the definition of S`, its equation `S_def`.
  let cited ← (finalListItems stx[2][0] stx[2][1].getArgs).mapM fun item => do
    if item.getKind == ``definitionOf then return (← resolvedReason? item).getD item[3]
    return item
  let some fact ← lastFact
    | throwErrorAt stx "`This contradicts`, but no fact precedes it"
  let target ← getMainTarget
  let claim ← instantiateMVars fact.type
  let absurd ← mkFreshExprSyntheticOpaqueMVar (← mkArrow claim (mkConst ``False))
  let (claimed, falsity) ← absurd.mvarId!.intro `this
  unless ← contradictWith falsity claimed cited do
    -- Reported, and admitted, so that the rest of the proof still checks.
    assertionFails stx[2] m!"the latest fact{indentExpr claim}\ncontradicts none of what the \
      text says it contradicts"
    falsity.assign (← mkSorry (mkConst ``False) (synthetic := true))
  reportUncontradicted stx falsity cited
  closeMainGoal `Arta (mkAppN (mkConst ``Rule.contradiction)
    #[claim, target, fact.toExpr, ← instantiateMVars absurd])

/-- How an "if p, then q" claim begins: `If`, or `if` after a lead or a reason, `Conversely, if`,
`Hence if` (`Arta.generalSentence`). -/
syntax ifLead := &"If" <|> "if"

/--
`If p, then q`: the claim that `p` implies `q`, where `q` may be a chain, as in "If u ∈ U,
then (φ + ψ) u = φ u + ψ u = 0". The names `p` uses that are not yet in scope are bound
for every value, as "If u ∈ U" binds `u`, and `q` is proved under `this : p`. The claim
may close the goal. Its consequences hold under `p` too: "If T is injective, then
dim range T = dim W, which implies that T is surjective". After a lead, `Conversely, if p, then
q` says the same; after a reason, `Hence if p, then q` (also `Thus`, `So`) that the claim follows
from what precedes it, `By X, if p, then q` that its proof uses `X`. `If k ∈ Fin n, then q`, for a type such as `Fin n` (Axler's "If k ∈ {1, …,
n}"), is the claim that `q` holds for every `k`; `If u, w ∈ V, then q` ranges both.
-/
syntax (name := ifSentence) ifLead (atomic(ranging) <|> withPosition(ifFormula)) ", " &"then"
  claimChain : arta_sentence

@[tactic ifSentence] def elabIf : Tactic := fun stx =>
  elabIfClaim stx stx[1] stx[4] .note none

/--
`If B, then q`: the claim `q` under a binding (`ArtaReader.Binders`, the one binder grammar) that
`If p, then q`'s hypothesis does not write: names of a type, `If x, y : τ, then q`, which ranges
them over the type as `If x, y ∈ τ, then q` does; a binding with a condition, `If x ∈ S such that
p, then q` (`If x ∈ S ∧ p`), `If x > 0 such that p, then q`, `If x such that p, then q` (`If p`,
binding `x`); groups joined by `and`, `If x ∈ S and y > 0, then q`. Where `If p, then q` reads the
same words, it is that sentence.
-/
syntax (name := ifBinding) (priority := mid) ifLead Arta.Binders.binders ", " &"then"
  claimChain : arta_sentence

/-- The hypothesis of `If B, then q`, or `If p, then q`'s own (`bindersHypothesis`), refusing a
binding it cannot read. -/
def ifHypothesisOf {m : Type → Type} [Monad m] [MonadError m] (stx : Syntax) : m (Syntax × Array Ident) :=
  if stx.getKind == ``ifBinding then
    match bindersHypothesis stx[1] with
    | .ok h => pure h
    | .error (ref, msg) => throwErrorAt ref msg
  else pure (stx[1], #[])

/-- The names the hypothesis binds are the bare names the binding writes, in order, where it writes
some: `If x such that p` binds `x` and only `x`. -/
def checkBareNames (bare : Array Ident) (hypothesis : Syntax) : TermElabM Unit := do
  if bare.isEmpty then return
  let (count, fn) ← ifHypothesis hypothesis
  let names ← lambdaBoundedTelescope fn count fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
  unless names == bare.map (·.getId) do
    throwErrorAt (mkNullNode bare) m!"the binding names {bare.map (·.getId)}, but the condition \
      binds {names}"

@[tactic ifBinding] def elabIfBinders : Tactic := fun stx => withMainContext do
  let (hypothesis, bare) ← ifHypothesisOf stx
  checkBareNames bare hypothesis
  elabIfClaim stx hypothesis stx[4] .note none

/-- The claim `chain` of the sentence `stx`, for every value in its range if it has one
("Thus p(T)v = 0 for all v ∈ V"), which is then the claim "if v ∈ V, then …". -/
def elabRangedClaim (stx chain : Syntax) (word : Word) (also : Assertion := fun _ => pure ())
    (hints : Array Syntax := #[]) : TacticM Unit := do
  match ← rangeOf? chain with
  | some range =>
    if let some node := rangeNode? chain then checkBareNames (rangeBare node) range
    elabIfClaim stx range chain word none also hints (ranged := true)
  | none => elabClaimChain stx chain word also hints

/-! ## The general sentence: what reasons cite, the reasons, the claim as a move (G5, G6)

`Arta.generalSentence` reads a lead, reasons and a move. The leads and the reason words are
generated from the word table (`declareSentenceWords`, after this namespace), which stays the one
source for them. The other reasons and the claim are declared here, with their elaborators
(`@[arta_reason_elab]`, `@[arta_move_elab]`). -/

/-- A result or a fact cited as a term: a name, a number (`3.21`, a result a book numbers or a
display numbered before), a hypothesis named as a phrase (`the positivity hypothesis`), an
instance `h x`, or a fact's statement `‹p›`. -/
syntax (name := citedTerm) citedTermParser : arta_cited

/-- `definition`, `assumption`, `hypothesis`: not a result, but what the claim is: `By
definition` gives the word `.definition`, `By assumption` and `By hypothesis` the word
`.recall`. -/
syntax (name := citedWord) (priority := high) (&"definition" <|> &"assumption" <|> &"hypothesis" <|> &"extensionality") :
  arta_cited

/-- The induction hypothesis, `the induction hypothesis` or `the induction hypothesis for g`. -/
syntax (name := citedInduction) (priority := high) inductionHypothesis : arta_cited

/-- The induction hypotheses of a case, together. -/
syntax (name := citedInductions) (priority := high) inductionHypotheses : arta_cited

/-- A simultaneous induction's hypothesis for a field, by its claim's label: `(b) for t`. -/
syntax (name := citedClaimHypothesis) (priority := high) claimHypothesis : arta_cited

/-- The definition of a value the proof introduced, or of a notion the book defines: `the
definition of S`. -/
syntax (name := citedDefinition) (priority := high) definitionOf : arta_cited

/-- The definitions of several values or notions: `the definitions of f and g`. -/
syntax (name := citedDefinitions) (priority := high) definitionsOf : arta_cited

/-- `this`: the latest fact, as `This implies that q` cites it, the word `.latest`. -/
syntax (name := citedThis) (priority := high) (&"this" <|> &"This") : arta_cited

/-- `the equation above`: the latest equation, as `The equation above implies that q` cites it,
the word `.equation`. -/
syntax (name := citedEquationAbove) (priority := high) (&"the" <|> &"The") &"equation" &"above" :
  arta_cited

/-- `By X,` (also `By X and Y,`, `By X, Y, and Z,`, `By definition,`, `By the induction
hypothesis for g,`, and with `we have` after it): what the move's obligations use, each item cited;
`By definition` says the claim holds by unfolding definitions, `By assumption` that it is a
hypothesis. A name that names no result or hypothesis is an error. -/
syntax (name := byCited) (&"By" <|> &"by") citedList "," (atomic(ppSpace &"we" &"have"))? :
  arta_reason

/-- The one reason of a sentence beginning `By X,`, if it has exactly that reason and
cites exactly one item. Reduction uses this to apply a result backward or check a native bridge. -/
def singleByReason? (reasons : Array Syntax) : Option Syntax := do
  let #[reason] := reasons | none
  unless reason.getKind == ``byCited do none
  let #[item] := citedListItems reason[1] | none
  return item

/-- `Because p,` (also `Since p,`, and with `we have`, `we conclude that` or `we know that` after
it): `p` is already known, a fact of the argument, an instance, a field of what is known, or
evident by inspection, and the move's obligations use it. It is bound for the move alone: what
follows the move cannot cite it. -/
syntax (name := becauseReason) (&"Because" <|> &"because" <|> &"Since" <|> &"since") formula ","
  (atomic(ppSpace &"we" (&"have" <|> (&"conclude" &"that") <|> (&"know" &"that"))))? :
  arta_reason

/-- The verbs after a subject reason's list (`subjectVerb`). -/
def subjectVerbs : List String :=
  ["implies", "shows", "gives", "means", "imply", "show", "give", "mean"]

/-- Whether a subject's verb lies ahead of `s.pos` in the sentence, outside brackets, before its
first `:=` there: only then may a subject reason begin here, so that no other sentence
pays for reading its first term as a citation, and a word formula such as `for all ε > 0, …` is
read only as the formula it is. Leaves no trace in `s` when it succeeds. -/
partial def subjectAheadFn : Parser.ParserFn := fun c s =>
  let rec go (t : Parser.ParserState) (depth : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      if t.hasError || c.atEnd t.pos then false else
      let read := Parser.tokenFn [] c t
      if read.hasError then false else
      let token := read.stxStack.back
      let text := Layout.tokenText token
      if depth == 0 && token.isIdent && subjectVerbs.contains text then true
      else if depth == 0 && text == ":=" then false
      else
        let depth := if ["(", "[", "{", "⟨", "⦃", "‹"].contains text then depth + 1
          else if [")", "]", "}", "⟩", "⦄", "›"].contains text then depth - 1 else depth
        go (Parser.whitespace c read.popSyntax) depth fuel
  if go s 0 200 then s else s.mkError "a subject's verb ahead"

/-- A subject reason may begin here (`subjectAheadFn`). -/
def subjectAhead : Parser.Parser := { fn := subjectAheadFn }

/-- The check prints nothing. -/
@[combinator_formatter subjectAhead] def subjectAhead.formatter : PrettyPrinter.Formatter :=
  pure ()

/-- The check parenthesizes nothing. -/
@[combinator_parenthesizer subjectAhead] def subjectAhead.parenthesizer :
    PrettyPrinter.Parenthesizer := pure ()

attribute [run_parser_attribute_hooks] subjectAhead

/-- The verb after a subject reason's list: `implies` (also `shows`, `gives`, `means`, and the
plurals' `imply`, …). -/
syntax subjectVerb := &"implies" <|> &"shows" <|> &"gives" <|> &"means" <|> &"imply" <|> &"show" <|>
  &"give" <|> &"mean"

/-- What the sentence's subject cites, as `By` cites it (G6's Subject, one `citedList`): `3.21
implies that`, `8.1 and 8.3 imply that`, `doubleSeven implies that`, `h implies that`, `the
definition of S implies that`, `the induction hypothesis for m implies that`, and `This implies
that`, `This means that`, `This gives us that`, `The equation above shows that`, `Our induction
hypothesis implies that`: what the move's obligations use, as `By 3.21,` says; `this` and `the
equation above` say the latest fact or equation (`citedWord?`). -/
syntax (name := subjectReason) subjectAhead citedList (&"now")? subjectVerb (ppSpace &"us")?
    (ppSpace &"that")? : arta_reason

/-- The word of the reason `Because` or `Since`, as the text writes it, for messages. -/
def becauseWord (reason : Syntax) : String :=
  (firstAtom reason).capitalize

@[arta_reason_elab byCited] def readByCited : ReasonElab := fun stx =>
  pure (.cited (citedListItems stx[1]) stx)

@[arta_reason_elab becauseReason] def readBecause : ReasonElab := fun stx =>
  pure (.known stx[1] stx)

@[arta_reason_elab subjectReason] def readSubject : ReasonElab := fun stx =>
  pure (.cited (citedListItems stx[0]) stx)

/-- The claim as a move (G7): a chain of links, with its ending and its consequences, after a lead
or a reason, `Then q`, `By X, q`, `Thus q := j`; alone only where a word formula begins it,
`There exist x such that p, as desired`. Its priority is low: a move that spells out words a claim
would read as a formula, as `there exist … such that` does, is that move (A1). -/
syntax (name := claimMove) (priority := low) claimChain : arta_move

/-- The reasons of the general sentence `stx`, read by their elaborators
(`@[arta_reason_elab]`). The keywords of `By definition` and `By assumption` are words. -/
def readReasons (stx : Syntax) (reasons : Array Syntax) : TacticM MoveReasons := do
  let mut gathered : MoveReasons := { sentence := stx, refs := reasons }
  for reason in reasons do
    let read ← match reasonElabAttribute.getValues (← getEnv) reason.getKind with
      | reader :: _ => reader reason
      | [] => throwErrorAt reason m!"no elaborator reads the reason {reason.getKind}"
    match read with
    | .word w ref => gathered := { gathered with words := gathered.words.push (w, ref) }
    | .cited items ref =>
      for item in items do
        match citedWord? item with
        | some word => gathered := { gathered with words := gathered.words.push (word, ref) }
        | none =>
          -- A range of labels cites each of its items (`Numbering.citationMembers`).
          let members := Numbering.citationMembers (← getEnv) item
          gathered := { gathered with cited := gathered.cited ++ members }
    | .known p ref =>
      if gathered.known?.isSome || gathered.proof?.isSome then
        throwErrorAt ref "a sentence gives one reason that is presented as known"
      gathered := { gathered with known? := some (p, ref) }
    | .proof reason proof name hidden ref =>
      if gathered.known?.isSome || gathered.proof?.isSome then
        throwErrorAt ref "a sentence gives one reason that is presented as known"
      gathered := { gathered with proof? := some (reason, proof, name, hidden, ref) }
  return gathered

/-- What a cited item names, resolved as `By X` resolves it: the induction hypothesis in scope
(an error if there is none, or several and the text does not say which), a simultaneous
induction's, the definition of a value or a notion, or the result a number names. `single` if the
sentence cites it alone, for the message of a definition that is not found. -/
def resolveCitedItem (item : Syntax) (single : Bool) : TacticM Syntax := do
  if item.getKind == ``inductionHypothesis then
    let field? := if item[3].getNumArgs != 0 then some item[3][1].getId else none
    -- Under hygiene, the record says why there is none: the case's own, or several.
    if ← Hygiene.enabled then
      if let .error why ← withMainContext (Hygiene.citedHypothesis field?) then
        throwErrorAt item why
    if (← withMainContext (Cases.citedHypothesis? field?)).isNone then
      let hypotheses ← withMainContext Cases.inductionHypotheses
      let names := ", ".intercalate (hypotheses.map (toString ·.userName)).toList
      let message := match field?, hypotheses.size with
        | _, 0 => m!"the text cites the induction hypothesis, but no induction is in progress"
        | some field, _ => m!"the text cites the induction hypothesis for {field}, but there is \
            none; the hypotheses are {names}"
        | none, _ => m!"the text cites the induction hypothesis, but the case has several, \
            {names}; say which, as `the induction hypothesis for g`"
      throwErrorAt item message
  let some resolved ← withMainContext (resolvedReason? item)
    | if single then
        throwErrorAt item m!"the text cites the definition of {item[3].getId}, but the proof \
          introduced no `{(citedReason item).getId}` defining it, nor does the book state one \
          (`{item[3].getId}_def`)"
      else
        throwErrorAt item m!"the text cites the definition of {item[3].getId}, but the proof \
          introduced no `{(citedReason item).getId}` defining it, nor does the book state one"
  return (← Numbering.resolveCitations #[resolved])[0]!

/-- The items the reasons cite, resolved (`resolveCitedItem`). -/
def MoveReasons.resolvedCited (reasons : MoveReasons) : TacticM (Array Syntax) := do
  let origins ← resolveCitationOrigins reasons.cited fun item =>
    return #[← resolveCitedItem item (single := reasons.cited.size == 1)]
  recordCitationOrigins reasons.sentence origins (← getMainTarget)
  return origins.map (·.resolved)

/-- The assertion that a proof uses each of `cited`, which the sentence `stx` cites. -/
def citedUsed (stx : Syntax) (cited : Array Syntax) : Assertion := fun proof => do
  for reason in cited do
    unless ← usesCitation proof #[reason] (justificationsIn stx) do
      assertionFails stx m!"the justification does not use {reason}, which the sentence cites"

/-- The one word of the reasons, refusing a second: the claim checks one. -/
def MoveReasons.oneWord (reasons : MoveReasons) : TacticM Word := do
  if let some (_, ref) := reasons.words[1]? then
    throwErrorAt ref "a sentence gives one reason word"
  return reasons.word

/-- What `words` assert of the obligation `claim`, proved by `proof`, which a move other than a
claim has: each word's assertion (`wordFailure`), `Clearly` that the obligation closes by
inspection; `fact?` and `recent` the latest fact and the facts of the argument before the
sentence. -/
def checkWords (words : Array (Word × Syntax)) (fact? : Option LocalDecl)
    (recent : Array LocalDecl) (cites : Bool) (claim proof : Expr)
    (citations : Array Syntax := #[]) : TacticM Unit := do
  for (word, ref) in words do
    if word == .clearly then
      unless ← closesByInspection claim do
        assertionFails ref m!"Clearly presents this step as easy, but it does not close by \
          inspection"
    else
      checkWord word ref fact? recent proof claim cites citations

/-- Elaborate the claim `chain` of the general sentence `stx` after the reason `Because p`
(`known`): `p` known, the claim's justification using it (`sinceWith`). -/
def elabKnownClaim (stx known p chain : Syntax) (word : Word) (also : Assertion)
    (hints : Array Syntax) : TacticM Unit := withMainContext do
  let said := becauseWord known
  let reason ← instantiateMVars (← elabProposition p)
  if reason.hasExprMVar then
    throwErrorAt p "the reason is not fully determined:{indentExpr reason}"
  let reasonProof ← knownReasonProof p said reason
  sinceWith stx reason reasonProof chain
    m!"{said} gives{indentExpr reason}\nas the reason for the claim, but the justification \
      does not use it" (word := word) (also := also) (hints := hints)

/-- Refuse `Recall` (and `By assumption`) or `That is` before a claim under an `If` or over a range.
Each says that the claim is a known fact, a hypothesis or the latest fact, but under the `If` or
the range only the claim's conclusion is compared, which the `If`'s own hypothesis or a weaker fact
satisfies: the claim `p → q` is neither of them. `Recall` with a citation asserts the citation's
use instead, and stays. -/
def refuseKnownFactWordUnderOpening (stx : Syntax) (word : Word) (cited : Array Syntax) :
    TacticM Unit := do
  if word == .recall && cited.isEmpty then
    throwErrorAt stx "`Recall` and `By assumption` say that the claim is a hypothesis, but a claim \
      under `If` or over a range would be compared by its conclusion alone, which the claim's own \
      hypothesis or range could state: cite the hypothesis that gives it, `By h, if p, then q`, or \
      recall it as stated, `Recall that p → q`"
  if word == .restatement then
    throwErrorAt stx "`That is` says that the claim restates the latest fact, but a claim under \
      `If` or over a range would be compared by its conclusion alone, which the fact can state \
      without restating the claim: restate the fact as stated, `That is, p → q`, or say that the \
      claim follows from it, `This implies that if p, then q`"

/-- The claim as a move: its reasons' words checked of it (one), what they cite used by its
justification, a reason presented as known used too; then the claim continues the proof, as a
claim does. -/
@[arta_move_elab claimMove] def elabClaimMove : MoveElab := fun move reasons =>
  withMainContext do
    let stx := reasons.sentence
    let chain := move[0]
    let word ← reasons.oneWord
    let cited ← reasons.resolvedCited
    let also := citedUsed stx cited
    if reasons.proof?.isSome then
      throwErrorAt stx "a reason with a proof of its own before a claim is read by its own form"
    if let some (p, known) := reasons.known? then
      -- The reason presented as known is the claim's one reason, as the validator reads it.
      unless reasons.words.isEmpty && cited.isEmpty do
        throwErrorAt known "a claim after a reason presented as known takes no other reason: \
          give it in a sentence of its own"
      return ← elabKnownClaim stx known p chain word also cited
    if (← rangeOf? chain).isSome then refuseKnownFactWordUnderOpening stx word cited
    if cited.isEmpty then elabRangedClaim stx chain word
    else elabRangedClaim stx chain word (hints := cited) (also := also)

/-- `If p, then q` (also `If B, then q`, `ifBinding`) as a move after reasons: the reasons' word
checked of the claim, what they cite used by its justification, and after `Because r` the reason
known and used (`sinceWith`, under `p`). -/
@[arta_move_elab ifSentence, arta_move_elab ifBinding] def elabIfMove : MoveElab :=
  fun move reasons => withMainContext do
    let stx := reasons.sentence
    if reasons.proof?.isSome then
      throwErrorAt stx "a reason with a proof of its own before `If p, then q` is read by its own \
        form"
    let (hypothesis, bare) ← ifHypothesisOf move
    checkBareNames bare hypothesis
    let word ← reasons.oneWord
    -- The certified reading takes the latest equation under the `If`, so a hypothesis that is an
    -- equation would satisfy the word in place of the equation above it. No text writes this.
    if word == .equation then
      throwErrorAt stx "`The equation above` before `If` would read the `If`'s own hypothesis if \
        that is an equation: name the equation and cite it, `By h, if p, then q`"
    let cited ← reasons.resolvedCited
    refuseKnownFactWordUnderOpening stx word cited
    match reasons.known? with
    | none =>
      -- A reason word speaks of the argument so far, not of the `If`'s own hypothesis, as the
      -- validator and the checker read it: `This implies that if p, then q` cites the fact before.
      elabIfClaim stx hypothesis move[4] word none (citedUsed stx cited) cited (ranged := true)
    | some (q, known) =>
      unless reasons.words.isEmpty && cited.isEmpty do
        throwErrorAt known "a claim after a reason presented as known takes no other reason"
      let said := becauseWord known
      let reason ← instantiateMVars (← elabProposition q)
      if reason.hasExprMVar then
        throwErrorAt q "the reason is not fully determined:{indentExpr reason}"
      let reasonProof ← knownReasonProof q said reason
      sinceWith stx reason reasonProof move[4]
        m!"{said} gives{indentExpr reason}\nas the reason for the claim, but the justification \
          does not use it" (hypothesis? := some hypothesis)

/-- The general sentence: its reasons read (`readReasons`), then its move, by the move's
elaborator (`@[arta_move_elab]`), given them. A move without one has no obligation for a
reason to be about, so a reason before it is an error (row 2); its lead alone is no reason, and
the move elaborates as it would alone. -/
@[tactic generalSentence] def elabGeneralSentence : Tactic := fun stx =>
    withMainContext <| withAssertionAmbient (fresh := true) do
  let parts := generalParts stx
  let move := parts.move
  -- A move that reads two ways is the ambiguity `rejectAmbiguousSentence` reports.
  if move.getKind == choiceKind then return ← evalTactic move
  let reasons ← readReasons stx parts.reasons
  match moveElabAttribute.getValues (← getEnv) move.getKind with
  | elaborate :: _ => elaborate move reasons
  | [] =>
    unless reasons.isEmpty do
      throwErrorAt (mkNullNode parts.reasons) m!"a reason says what the proof of a step uses, \
        but this sentence's move takes none"
    evalTactic move

/-- Declare, from the word table (`claimWords`), each phrase as a lead (`arta_lead`) if it
asserts nothing, and otherwise as a reason word (`arta_reason`) that gives its word: the syntax
of `Note [that]` is `Arta.Lead.Note_that`, of `Hence` `Arta.ReasonWord.Hence`. Any phrase
may be followed by a comma. -/
def declareSentenceWords : CommandElabM Unit := do
  for (word, phrases) in claimWords do
    for phrase in phrases do
      let name := phraseName phrase
      if word == .note then
        elabCommandText s!"/-- The lead `{phrase}`: it asserts nothing. -/\n\
          syntax (name := Arta.Lead.{name}) {phraseSyntax phrase} (\",\")? : arta_lead"
      else
        elabCommandText s!"/-- The reason `{phrase}`: {word.assertion}. -/\n\
          syntax (name := Arta.ReasonWord.{name}) {phraseSyntax phrase} (\",\")? : \
            arta_reason"
        elabCommandText s!"@[arta_reason_elab Arta.ReasonWord.{name}] \
          def Arta.ReasonWord.read{name} : Arta.ReasonElab := fun stx => \
            pure (.word {reprStr word} stx)"

end Arta


run_cmd Arta.declareSentenceWords
