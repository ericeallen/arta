import ArtaCore.Input.HeadingFormulas
import ArtaCore.Input.InductionContext

/-! A surface context walk, without proof production. The core later rereads
all stated formulas and proves all obligations. Deferred induction records are
resolved before the byte reader returns a core proof. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

private def ticketName : Name := `ArtaCore.Input.Parser.contextualInductionTicket

def inductionTicket (index : Nat) : Proof :=
  .cases #[] (.num ticketName index) #[] none #[]

def inductionTicketIndex? : Proof → Option Nat
  | .cases targets (.num name index) parameters side arms =>
    if targets.isEmpty && parameters.isEmpty && side.isNone && arms.isEmpty && name == ticketName then
      some index else none
  | _ => none

private def continuationTicketName : Name := `ArtaCore.Input.Parser.suppositionContinuation

/-- A continuation that needs the actual hypothesis introduced by `Suppose not`.
The parser reads it only after the contextual walk supplies that hypothesis. -/
def suppositionContinuationTicket (index : Nat) : Proof :=
  .cases #[] (.num continuationTicketName index) #[] none #[]

def suppositionContinuationIndex? : Proof → Option Nat
  | .cases targets (.num name index) parameters side arms =>
    if targets.isEmpty && parameters.isEmpty && side.isNone && arms.isEmpty &&
        name == continuationTicketName then some index else none
  | _ => none

/-- A written `Suppose`, whose reading depends on the goal. -/
structure SuppositionTicket where
  label : Name
  formula : Written
  /-- "for a contradiction", or `Suppose not`. -/
  marked : Bool
  /-- `Suppose not`: the supposition is the goal's negation, which is not written. -/
  negatedGoal : Bool
  /-- The refusal where the goal exposes no premise `p`, if only reading (1) applies: `Now suppose p`
  and `Similarly, suppose p` are then a case, which the pilot does not read. -/
  otherwise? : Option MessageData := none
  /-- The variables of the `Let` whose condition this is, to which only reading (1) applies too. No binder in it
  takes their names. -/
  taken : Array Name := #[]
  deriving Inhabited

private def variableTicketName : Name := `ArtaCore.Input.Parser.variableTicket

/-- A source variable alone is tracked until lowering determines its core path. -/
def variableTicketLabel (index : Nat) : Name := .num variableTicketName index

def variableTicketIndex? : Name → Option Nat
  | .num name index => if name == variableTicketName then some index else none
  | _ => none

/-- Keep the source position of a membership binder through lowering, just as
a variable ticket keeps the written name. Neither ticket enters a core proof. -/
def membershipBinder (name : Name) (position : String.Pos.Raw) : Name :=
  .num (.str name "_artaMembership") position.byteIdx

def membershipBinder? : Name → Option (Name × Nat)
  | .num (.str name "_artaMembership") position => some (name, position)
  | _ => none

/-- The two readings of S4's order; the third outcome is a refusal. -/
inductive SuppositionReading where
  /-- (1) The hypothesis of the goal's implication: plain `suppose`. -/
  | hypothesis
  /-- (2) The negation of the goal: `suffices ¬¬G` cited by the classical result, then `suppose`. -/
  | contradiction
  deriving Inhabited, BEq

private def suppositionTicketName : Name := `ArtaCore.Input.Parser.suppositionTicket

/-- The placeholder label of a written supposition until its reading is fixed. -/
def suppositionTicketLabel (index : Nat) : Name := .num suppositionTicketName index

def suppositionTicketIndex? : Name → Option Nat
  | .num name index => if name == suppositionTicketName then some index else none
  | _ => none

/-- The library's classical double-negation result `¬¬a → a`, cited by the inserted step. -/
def doubleNegationResult : Name := `of_not_not

/-- Lowering learns which goal binder to enter. Only the subsequent artifact
check can fix a written level from its occurrence record. -/
private def matchesReading (context : Context) (stated domain : Expr) : CheckM Bool :=
  withReadingContext context.interface context.telescope <|
    liftM (m := MetaM) (withoutModifyingState (isDefEq stated domain))

/-- The callbacks own the parser's private tickets. -/
structure LoweringHooks (σ : Type) where
  induction : Context → Expr → Nat → StateT σ TermElabM Proof
  continuation : Context → Expr → Nat → StateT σ TermElabM Proof
  supposition : Nat → StateT σ TermElabM SuppositionTicket
  reading : Nat → SuppositionReading → StateT σ TermElabM Unit
  variableName : Name → StateT σ TermElabM Name
  isIffSplit : Name → StateT σ TermElabM Bool

/-- `context`, to read a condition on the variables `taken` that its sentence has just bound. -/
private def besideVariables (context : Context) (taken : Array Name) : Context :=
  {context with interface := withProseReading context.interface (taken := taken)}

/-- S4's fixed order: (1) the goal exposes `Πy:φ′. G′` with `φ ≡ φ′`; (2) otherwise
`φ ≡ ¬G`; (3) otherwise refuse, naming both readings. Returns the reading, the
continuation's context and goal, and the supposition's formula. -/
def readSupposition (context : Context) (goal : Expr) (ticket : SuppositionTicket) :
    TermElabM (SuppositionReading × Context × Expr × Written) := (do
  let negation := mkApp (mkConst ``Not) goal
  let (stated, written) ← if ticket.negatedGoal then
      pure (negation, Written.goalBinderDomain)
    else
      let reader := besideVariables context ticket.taken
      pure (← reader.readWrittenUsing .provisional ticket.formula (some (.sort .zero)), ticket.formula)
  unless ← FormulaReading.provisional.isProp context.interface context.signature context.telescope stated do
    throwError "pilot contextual reader: Suppose states no proposition"
  let addHypothesis (type : Expr) (info : BinderInfo) : CheckM (Context × Expr) := do
    let (telescope, value) ← addVariable context.telescope ticket.label type
    return ({ context with telescope := telescope.setBinderInfo value.fvarId! info }, value)
  let exposed ← context.whnfUsing .provisional goal
  if let .forallE _ domain body info := exposed then
    if ← matchesReading context stated domain then
      let (continued, hypothesis) ← addHypothesis domain info
      let origin ← context.goalSource.afterBinder goal hypothesis
      return (.hypothesis, {continued with goalSource := origin}, body.instantiate1 hypothesis, written)
  if let some refusal := ticket.otherwise? then throwError refusal
  if let (.text condition, false) := (ticket.formula, ticket.taken.isEmpty) then
    if let .forallE _ domain _ _ := exposed then
      if ← FormulaReading.provisional.isProp context.interface context.signature context.telescope domain then
        let next ← withReadingContext context.interface context.telescope <| ppExpr domain
        throwError "the goal's next premise is `{next}`, not `{condition}`"
    throwError "the goal has no premise `{condition}` after the variables of this `Let`"
  if ← matchesReading context stated negation then
    let (continued, _) ← addHypothesis negation .default
    return (.contradiction, {continued with goalSource := .inherited none}, mkConst ``False, written)
  throwError "pilot contextual reader: Suppose {ticket.label} has neither reading: as the \
    hypothesis of an implication, the goal must be an implication whose hypothesis is the \
    supposition, and as a supposition for a contradiction, the supposition must be the \
    negation of the goal; the goal is {goal}"
  : CheckM (SuppositionReading × Context × Expr × Written)).run' {}

/-- The label of the membership a `Let x ∈ S` supposes, `hx✝`, which no text can write. -/
def membershipLabel (binder : Name) : Name := .num (binder.appendBefore "h") 0

/-- which object `Let` introduces is the goal's choice. `Let x` takes the domain the
goal's binder gives it. `Let x ∈ S` with `S` a type introduces an element of `S`. With `S` a
collection, the membership gate decides: if the goal is `Πy:A′. G′` and `G′` exposes a premise
whose head, as stated and not reduced, is `∈` at `y`, the sentence is `let x : A′` then the
supposition `x ∈ S`, `hx✝`, whose formula Suppose checks against the premise; otherwise it
introduces an element of the carrier `↥S`. Returns the domain and the supposed membership. -/
def letDomain (context : Context) (goal : Expr) (binder : Name) (type : Written) :
    TermElabM (Written × Option Written) := (do
  match type with
  | .goalBinderDomain =>
    unless (← context.whnfUsing .provisional goal).isForall do
      throwError "pilot contextual reader: `Let {binder}` needs a goal binder to give its type"
    return (.goalBinderDomain, none)
  | .carrier source =>
    let collection ← context.readWrittenUsing .provisional (.text source)
    let collectionType ← FormulaReading.provisional.infer context.interface context.signature context.telescope collection
    if (← context.whnfUsing .provisional collectionType).isSort then return (type, none)
    let .forallE _ domain body info ← context.whnfUsing .provisional goal | return (type, none)
    let (telescope, value) ← addVariable context.telescope binder domain
    let inside := { context with telescope := telescope.setBinderInfo value.fvarId! info }
    let .forallE _ premise _ _ ← inside.whnfUsing .provisional (body.instantiate1 value) | return (type, none)
    unless premise.getAppFn.isConstOf ``Membership.mem && premise.getAppArgs.contains value do
      return (type, none)
    return (.goalBinderDomain, some (.binderMembership binder source))
  | _ => return (type, none)
  : CheckM (Written × Option Written)).run' {}

/-- Extend Γ as Let/Suppose does, retaining the goal binder's instance flag. -/
def contextualBinder (context : Context) (goal : Expr) (name : Name) (stated : Written)
    (fact : Bool) : TermElabM (Context × Expr) := (do
  let .forallE _ domain body info ← context.whnfUsing .provisional goal
    | throwError "pilot contextual reader: Let/Suppose requires a goal binder"
  let type ← match stated with
    | .binderMembership .. | .goalBinderDomain => pure domain
    | _ => if fact then context.readWrittenUsing .provisional stated (some (.sort .zero)) else context.readTypeUsing .provisional stated
  unless (← FormulaReading.provisional.isProp context.interface context.signature context.telescope type) == fact && (← matchesReading context type domain) do
    throwError "pilot contextual reader: Let/Suppose states a different domain"
  let (telescope, value) ← addVariable context.telescope name domain
  let written ← context.goalSource.afterBinder goal value
  return ({ context with telescope := telescope.setBinderInfo value.fvarId! info, goalSource := written }, body.instantiate1 value)
  : CheckM (Context × Expr)).run' {}

private def contextualClaim (context : Context) (name : Name) (formula : Written) :
    TermElabM (Context × Expr) := (do
  let type ← context.readWrittenUsing .provisional formula (some (.sort .zero))
  let (telescope, _) ← addVariable context.telescope name type
  return ({ context with telescope }, type)
  : CheckM (Context × Expr)).run' {}

/-- C6 uses the equation exposed by this block's goal. A direct reading takes precedence. -/
private def closesBySymmetry (context : Context) (stated goal : Expr) (bare : Bool) : CheckM Bool := do
  let convertible (a b : Expr) := if bare then context.withReducibleFormulas (isDefEq a b)
    else matchesReading context a b
  if ← convertible stated goal then return false
  let equation ← if bare then context.withReducibleFormulas (Meta.whnf goal)
    else context.whnfUsing .provisional goal
  let some (type, lhs, rhs) := equation.eq? | return false
  convertible stated (mkApp3 equation.getAppFn type rhs lhs)

private def contextualDefine (context : Context) (name : Name) (term : Written) : TermElabM Context := (do
  let value ← context.readWrittenUsing .provisional term (formulaRoot := some false)
  let type ← FormulaReading.provisional.infer context.interface context.signature context.telescope value
  let (defined, variableValue) ← addDefinition context.telescope name type value
  let equation ← withTelescope defined <| mkAppM ``Eq #[variableValue, value]
  let (telescope, fact) ← addVariable defined (name.appendAfter "_def") equation
  return { context with telescope, equationMarks := context.equationMarks.push (fact.fvarId!, variableValue.fvarId!) }
  : CheckM Context).run' {}

private def contextualObtain (context : Context) (name : Name) (type : Written)
    (label : Name) (formula : Written) : TermElabM (Context × Expr × GoalSource) := (do
  -- A choice for each index binds the index in the same sentence.
  let bound := match formula with | .pointwiseProperty _ index .. => #[index, name] | _ => #[name]
  let choice ← (besideVariables context bound).readChoiceUsing .provisional name type formula
  let ⟨withVariable, value, formula, _⟩ := choice
  let predicate := withVariable.mkLambda #[value] formula false
  let obligation ← withReadingContext context.interface context.telescope do instantiateMVars (← mkAppM ``Exists #[predicate])
  let (telescope, _) ← addVariable withVariable label formula
  return ({ context with telescope }, obligation, choice.goalSource obligation)
  : CheckM (Context × Expr × GoalSource)).run' {}

/-- The two arms of a split on propositions, `bodies` in the order the text writes them, by the
disjunct each takes: `reversed` if the first heading states the second formula. -/
def casesInOrder (bodies : Array (Array Name × Proof)) (reversed : Bool) :
    Array (Name × Array Name × Proof) :=
  #[`inl, `inr].zipWith (fun name (labels, body) => (name, labels, body))
    (if reversed then bodies.reverse else bodies)

/-- The proposition that the formula `text` states in `context`. -/
def readFormula (context : Context) (text : String) : TermElabM Expr :=
  (context.readWrittenUsing .provisional (.text text) (some (.sort .zero))).run' {}

/-- Why `the cases of e` is refused, `message` if `e` is a proposition, read before any coercion is
applied to it. -/
private def refuseCasesOf {α : Type} (context : Context) (source message : String) : TermElabM α := do
  let subject ← (context.readWrittenUsing .provisional (.text source)).run' {}
  if ← (FormulaReading.provisional.isProp context.interface context.signature context.telescope
      subject).run' {} then throwError message
  if subject.isFVar then
    let type := (context.telescope.get! subject.fvarId!).type
    let head := (← (context.whnfUsing .provisional type).run' {}).getAppFn
    if let .const name _ := head then
      if context.interface.ambient.find? name matches some (.inductInfo _) then
        throwError (outsidePrototype .constructorCases)
  throwError "cases: S16 requires a proposition"

/-- Match the two headings of a split on propositions one to one with the two formulas it states,
all four read in the context and compared as a reader of the page compares them
(`Arta.sameFormula`). Returns whether the headings are in the reverse order. Of
`the cases p and ¬ p`, with no reason, the second formula must also be the negation of the
first (`Arta.isNegationOf`), as the book reader has it. -/
private def matchHeadings (context : Context) (stated : StatedCases) (first second : String) :
    TermElabM Bool := do
  let read := readFormula context
  -- Each comparison is asked by itself: the universe levels that one chooses bind no other.
  let inContext (test : MetaM Bool) : TermElabM Bool := withoutModifyingState <|
    (withReadingContext context.interface context.telescope test).run' {}
  let (p, q) ← match stated with
    | .excludedMiddle p q | .justified p q => pure (← read p, ← read q)
  let (a, b) := (← read first, ← read second)
  let same (heading formula : Expr) := inContext (Arta.sameFormula heading formula)
  let reversed ← if (← same a p) && (← same b q) then pure false
    else if (← same a q) && (← same b p) then pure true
    else
      for (heading, text) in [(a, first), (b, second)] do
        unless (← same heading p) || (← same heading q) do
          throwError "cases: case heading differs from the listed proposition: `{text}`"
      throwError "cases: repeated case heading: `{second}` is the case `{first}` again"
  if let .excludedMiddle p' q' := stated then
    unless ← inContext (Arta.isNegationOf q p) do
      let instead := if ← inContext (Arta.isNegationOf p q) then
          s!"write `the cases {q'} and {p'}`, with the negation second"
        else s!"`{q'}` is not the negation of `{p'}`. Write the negation"
      throwError "cases: missing justification: {instead}, or give a reason on the next line"
  return reversed

mutual
/-- The callback is the only owner of private syntax tickets. This traversal
never runs a closer or checks a justification to learn its continuation Γ. -/
partial def lowerContextualProof {σ : Type}
    (resolve : LoweringHooks σ)
    (context : Context) (goal : Expr) (proof : Proof) : StateT σ TermElabM Proof := do
  if let some index := suppositionContinuationIndex? proof then
    return ← resolve.continuation context goal index
  if let some index := inductionTicketIndex? proof then return ← resolve.induction context goal index
  if let .suppose label _ rest := proof then
    if let some index := suppositionTicketIndex? label then
      let ticket ← resolve.supposition index
      let (reading, continued, remaining, written) ← readSupposition context goal ticket
      resolve.reading index reading
      let rest ← lowerContextualProof resolve continued remaining rest
      return match reading with
        | .hypothesis => .suppose label written rest
        | .contradiction =>
          .suffices { facts := .only #[], results := .only #[doubleNegationResult] }
            .doubleNegatedGoal
            (.term doubleNegationResult.toString) (.suppose label written rest)
  if let .cases targets eliminator params side arms := proof then
    if let #[.refusedSubject source message] := params then
      return ← refuseCasesOf context source message
    if let #[.statedCases stated, .text first, .text second] := params then
      -- Each heading states its formula, so the formulas are done with once they are matched.
      let reversed ← matchHeadings context stated first second
      let headings := if reversed then #[second, first] else #[first, second]
      return ← lowerContextualProof resolve context goal
        (.cases targets eliminator (headings.map .text) side
          (casesInOrder (arms.map (·.2)) reversed))
  match proof with
  | .have remark reason name formula justification rest =>
    let stated := match formula with | .authoredClaim value => value | f => f
    let (continued, type) ← contextualClaim context name stated
    let origin ← (context.formulaSource stated type).run' {}
    let justification ← lowerContextualObligation resolve {context with goalSource := origin} type justification
    let rest ← lowerContextualProof resolve continued goal rest
    return .have remark reason name formula justification rest
  | .show reason .contradictionGoal syntaxWitness =>
    let .only cited := reason.facts | throwError "missing contradiction citations"
    let latest ← (resolveFactUsing .provisional context .this).run' {}
    let refs := cited.set! 0 (.label (context.telescope.get! latest.fvarId!).userName)
    return .show {reason with facts := .only refs} (.authoredClaim .contradictionGoal) syntaxWitness
  | .show reason written justification =>
    let (formula, bare) := match written with
      | .bareEnding _ formula => (formula, true)
      | other => (other, false)
    -- A final claim still has written prose to check when its justification is a term.
    -- Its universe levels remain open until the artifact supplies the occurrence record.
    let type ← if formula matches .currentGoal then pure goal else
      context.readWrittenUsing .provisional formula (some (.sort .zero)) |>.run' {}
    let origin ← if formula matches .currentGoal then pure context.goalSource else (context.formulaSource formula type).run' {}
    let shown := Proof.show reason written (← lowerContextualObligation resolve {context with goalSource := origin} type justification)
    if !(formula matches .currentGoal) && !(bare && formula.isChainFormula) &&
        (← (closesBySymmetry context type goal bare).run' {}) then
      return .suffices {facts := .only #[], results := .only #[]} formula (.term "Eq.symm") shown
    return shown
  | .suffices reason formula justification rest =>
    let type ← context.readWrittenUsing .provisional formula (some (.sort .zero)) |>.run' {}
    let bridge := fun (g : Expr) => Expr.forallE `h type (g.liftLooseBVars 0 1) .default
    let old := context.goalSource
    let written ← (context.sufficesSource formula type goal).run' {}
    let context := {context with partBinders := none}
    let justification ← lowerContextualObligation resolve {context with goalSource := .underBinder old} (bridge goal) justification
    return .suffices reason formula justification (← lowerContextualProof resolve {context with goalSource := written} type rest)
  | .let name type rest =>
    let writtenName ← resolve.variableName name
    let (type, membership) ← letDomain context goal writtenName type
    let (continued, remaining) ← contextualBinder context goal writtenName type false
    let some formula := membership
      | return .let name type (← lowerContextualProof resolve continued remaining rest)
    let label := membershipLabel writtenName
    let (supposed, remaining) ← contextualBinder continued remaining label formula true
    return .let name type (.suppose label formula (← lowerContextualProof resolve supposed remaining rest))
  | .suppose name type rest =>
    let (continued, remaining) ← contextualBinder context goal name type true
    return .suppose name type (← lowerContextualProof resolve continued remaining rest)
  | .letDef name term rest =>
    let continued ← contextualDefine context name term
    return .letDef name term (← lowerContextualProof resolve continued goal rest)
  | .choose reason name type label formula justification rest =>
    let binder := (membershipBinder? name).map Prod.fst |>.getD name
    let (continued, obligation, origin) ← contextualObtain context binder type label formula
    let justification ← lowerContextualObligation resolve {context with goalSource := origin} obligation justification
    return .choose reason name type label formula justification (← lowerContextualProof resolve continued goal rest)
  | .take term rest =>
    let written ← context.goalSource.bindGoal goal
    let (_, predicate, witness, next) ← (context.readTakeUsing .provisional written term).run' {}
    return .take term (← lowerContextualProof resolve {context with goalSource := next}
      (predicate.bindingBody!.instantiate1 witness) rest)
  | .split parts =>
    let (constructor, count) ← constructorHead context goal true .provisional |>.run' {}
    if let some (name, _) := parts[0]? then
      if (← resolve.isIffSplit name) && !constructor.getAppFn.isConstOf ``Iff.intro then
        throwError "scoped sibling suppositions require an iff goal"
    unless count == parts.size do throwError "pilot contextual reader: Split field count differs"
    let mut type ← FormulaReading.provisional.infer context.interface context.signature context.telescope constructor |>.run' {}
    let mut continued := context
    let mut lowered := #[]
    for (name, body) in parts do
      let .forallE _ domain remaining _ ← continued.whnfUsing .provisional type |>.run' {}
        | throwError "pilot contextual reader: Split has no corresponding field"
      let written ← context.goalSource.splitField context.interface.ambient goal constructor lowered.size
      let body ← lowerContextualProof resolve {continued with goalSource := written} domain body
      lowered := lowered.push (name, body)
      let (telescope, fact) ← addVariable continued.telescope name domain |>.run' {}
      continued := { continued with telescope }
      type := remaining.instantiate1 fact
    return .split lowered
  | .cases targets eliminator parameters side arms | .casesFor targets _ eliminator parameters side arms =>
    let generalized := match proof with | .casesFor _ names .. => names | _ => #[]
    let some declaration := context.interface.eliminatorRules.find? (·.name == eliminator)
      | throwError (outsidePrinciple eliminator)
    let mut lowered := #[]
    for (caseName, _) in declaration.cases do
      let matching := arms.filter (·.1 == caseName)
      unless matching.size == 1 do throwError "pilot contextual reader: existing Cases arm missing or repeated"
      let (_, names, body) := matching[0]!
      let minorIndex := lowered.size
      let branch ← inductionCaseContext context declaration targets generalized parameters minorIndex names goal
      let body ← lowerContextualProof resolve (branch.bodyContext context) branch.goal body
      lowered := lowered.push (caseName, names, body)
    -- Existing source disjunction side slots are ordinary terms. Induction's
    -- own side premises are resolved with the imported principle, below.
    if side.any (fun (_, justification) => match justification with | .block _ => true | _ => false) then
      throwError (outsidePrototype .inductionInReason)
    return match proof with
      | .cases .. => .cases targets eliminator parameters side lowered
      | _ => .casesFor targets generalized eliminator parameters side lowered

partial def lowerContextualObligation {σ : Type}
    (resolve : LoweringHooks σ)
    (context : Context) (goal : Expr) : Justification → StateT σ TermElabM Justification
  | .block body => return .block (← lowerContextualProof resolve context goal body)
  | other => return other
end

mutual
partial def containsInductionTicket (proof : Proof) : Bool :=
  (inductionTicketIndex? proof).isSome || (suppositionContinuationIndex? proof).isSome || match proof with
  | .have _ _ _ _ justification rest | .suffices _ _ justification rest =>
    obligationHasTicket justification || containsInductionTicket rest
  | .choose _ _ _ _ _ justification rest => obligationHasTicket justification || containsInductionTicket rest
  | .show _ _ justification => obligationHasTicket justification
  | .let _ _ rest | .suppose _ _ rest | .letDef _ _ rest | .take _ rest => containsInductionTicket rest
  | .split parts => parts.any (fun part => containsInductionTicket part.2)
  | .cases _ _ _ side arms | .casesFor _ _ _ _ side arms =>
    side.any (fun (_, justification) => obligationHasTicket justification) || arms.any (fun arm => containsInductionTicket arm.2.2)
partial def obligationHasTicket : Justification → Bool
  | .block proof => containsInductionTicket proof
  | _ => false
end

/-- Source provenance after contextual lowering: only a written variable alone
ends an argument; a marked supposition carries S7's contradiction premises.
Paths follow the checker's numbering. -/
structure SurfaceBindings where
  contradictions : Array (Array Nat) := #[]
  variablesAlone : Array (Array Nat) := #[]
  memberships : Array (Nat × Array Nat) := #[]
  iffLabels : NameSet := {}
  iffPaths : Array (Array Nat) := #[]

private abbrev FinalizeM := StateT SurfaceBindings (Except String)

private def restoreMembershipBinder (name : Name) (path : Array Nat) : FinalizeM Name := do
  let some (written, position) := membershipBinder? name | return name
  modify fun state => {state with memberships := state.memberships.push (position, path)}
  return written

mutual
private partial def finalizeProof (authoredVariables : Array Name) (tickets : Array SuppositionTicket)
    (readings : Array (Option SuppositionReading)) (path : Array Nat) : Proof → FinalizeM Proof
  | .suppose label formula rest => do
    let some index := suppositionTicketIndex? label
      | return .suppose label formula (← finalizeProof authoredVariables tickets readings (path.push 0) rest)
    let some ticket := tickets[index]? | throw "pilot parser: unknown supposition ticket"
    let reading ← match readings[index]?.join with
      | some reading => pure reading
      | none =>
        if ticket.marked then
          throw s!"pilot parser: Suppose {ticket.label} for a contradiction needs the goal, which a syntax-only reading has not"
        pure .hypothesis
    if ticket.marked || reading == .contradiction then
      modify fun record => { record with contradictions := record.contradictions.push path }
    return .suppose ticket.label formula (← finalizeProof authoredVariables tickets readings (path.push 0) rest)
  | .have remark reason label formula justification rest => do
    let justification ← finalizeObligation authoredVariables tickets readings (path.push 0) justification
    return .have remark reason label formula justification (← finalizeProof authoredVariables tickets readings (path.push 1) rest)
  | .show reason formula justification =>
    return .show reason formula (← finalizeObligation authoredVariables tickets readings (path.push 0) justification)
  | .suffices reason formula justification rest => do
    let justification ← finalizeObligation authoredVariables tickets readings (path.push 0) justification
    return .suffices reason formula justification (← finalizeProof authoredVariables tickets readings (path.push 1) rest)
  | .choose reason name type label formula justification rest => do
    let name ← restoreMembershipBinder name path
    let justification ← finalizeObligation authoredVariables tickets readings (path.push 0) justification
    return .choose reason name type label formula justification
      (← finalizeProof authoredVariables tickets readings (path.push 1) rest)
  | .let name type rest => do
    let writtenName ← match variableTicketIndex? name with
      | none => restoreMembershipBinder name path
      | some index => do
        let some writtenName := authoredVariables[index]? | throw "pilot parser: unknown variable ticket"
        modify fun record => { record with variablesAlone := record.variablesAlone.push path }
        pure writtenName
    return .let writtenName type (← finalizeProof authoredVariables tickets readings (path.push 0) rest)
  | .letDef name term rest => return .letDef name term (← finalizeProof authoredVariables tickets readings (path.push 0) rest)
  | .take term rest => return .take term (← finalizeProof authoredVariables tickets readings (path.push 0) rest)
  | .split parts => do
    if let some (label, _) := parts[0]? then
      if (← get).iffLabels.contains label then
        modify fun state => {state with iffPaths := state.iffPaths.push path}
    let mut lowered := #[]
    for ((name, body), index) in parts.zipIdx do
      lowered := lowered.push (name, ← finalizeProof authoredVariables tickets readings (path.push index) body)
    return .split lowered
  | .cases targets eliminator parameters side arms => do
    let (side, arms) ← finalizeCases authoredVariables tickets readings path side arms
    return .cases targets eliminator parameters side arms
  | .casesFor targets generalized eliminator parameters side arms => do
    let (side, arms) ← finalizeCases authoredVariables tickets readings path side arms
    return .casesFor targets generalized eliminator parameters side arms

private partial def finalizeCases (authoredVariables : Array Name) (tickets : Array SuppositionTicket)
    (readings : Array (Option SuppositionReading)) (path : Array Nat)
    (side : Option (Reason × Justification)) (arms : Array (Name × Array Name × Proof)) :
    FinalizeM (Option (Reason × Justification) × Array (Name × Array Name × Proof)) := do
  let side ← match side with
    | none => pure none
    | some (reason, justification) =>
      pure (some (reason, ← finalizeObligation authoredVariables tickets readings (path.push 0) justification))
  let mut lowered := #[]
  for ((name, binders, body), index) in arms.zipIdx do
    lowered := lowered.push (name, binders, ← finalizeProof authoredVariables tickets readings (path.push (index + 1)) body)
  return (side, lowered)

private partial def finalizeObligation (authoredVariables : Array Name) (tickets : Array SuppositionTicket)
    (readings : Array (Option SuppositionReading)) (path : Array Nat) : Justification → FinalizeM Justification
  | .block body => return .block (← finalizeProof authoredVariables tickets readings path body)
  | other => return other
end

/-- Restore source names and record the exact core paths of surface binders. -/
def finalizeSurfaceBindings (authoredVariables : Array Name) (tickets : Array SuppositionTicket)
    (readings : Array (Option SuppositionReading)) (proof : Proof) (iffLabels : NameSet := {}) :
    TermElabM (Proof × SurfaceBindings) :=
  match (finalizeProof authoredVariables tickets readings #[] proof).run {iffLabels} with
  | .ok result => pure result
  | .error message => throwError message

end ArtaCore.Input.Parser
