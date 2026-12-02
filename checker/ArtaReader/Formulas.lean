import ArtaReader.Structure
import ArtaReader.FunctionConstruction

/-!
# Definitions by a formula

"Define S ∈ ℒ(V) by Sv = ⟨v, e₁⟩f₁ + ⋯ + ⟨v, eₙ⟩fₙ": a value given by what it does to its
arguments. `Define S : τ by S v = e` introduces `S`, known by its defining equation
`hS : ∀ v, S v = e` and nothing else, as the reader knows it (`Rule.defineBy`). The value
behind it is built from the formula: for a function type, the function itself; for a type
such as linear maps, by a constructor the book declares with `@[define_by]`, which takes
the function and whatever else the type requires, such as linearity, which the sentence's
justification proves.
-/

namespace Arta

open Lean Meta Elab Term Tactic

/--
`Define x : τ by x v = e` (also with several arguments, `x u v = e`): `x` is the value of
type `τ` that sends `v` to `e`, known by its defining equation `hx : ∀ v, x v = e`. For a
`τ` that is not a function type, a constructor declared `@[define_by]` builds the value,
and the sentence's justification proves what it requires of the function, such as
linearity: `Define T : V →ₗ[F] W by T v = e := j`. A value that requires nothing, as a function
does, takes no justification or citation.
-/
syntax (name := defineBySentence) ident " : " formula " by" formula (citation)?
  (justification)? : arta_definition

/-- `define x : τ by x v = e := j` after a lead or a reason, `By X, define T : V →ₗ[F] W by T v = e
:= j`: the definition by a formula as a move (`arta_move`), its words in lowercase. -/
syntax (name := defineByMove) &"define" ident " : " formula " by" formula (citation)?
  (justification)? : arta_move

/-- Build the direct value, proving the selected constructor's properties as one obligation. -/
def buildFromFunction (ref : Syntax) (x : Ident) (formula : Syntax) (type : Expr)
    (prove : Expr → TacticM Expr) : TacticM Expr := do
  let construction ← functionConstruction ref x formula type
  let proof? ← if construction.properties.isEmpty then pure none
    else some <$> prove (← construction.requirements)
  construction.finish proof?

/-- Introduce `x`, the value `value` of type `type`, known by its defining property `spec x` and
nothing else (`Rule.defineBy`), which the value satisfies by its definition (`intros; rfl`): what
`Define x : τ by x v = e` and `For each v, define x v = e` both do. -/
def defineByValue (x : Ident) (type spec value : Expr) : TacticM Unit := withMainContext do
  let property := (mkApp spec value).headBeta
  let satisfied ← Tactic.elabTermEnsuringType (← `(by intros; rfl)) property
  synthesizeSyntheticMVarsNoPostponing
  let goal ← getMainGoal
  let target ← goal.getType
  let bodyType ← withLocalDeclD x.getId type fun v => do
    mkForallFVars #[v] (← mkArrow (mkApp spec v).headBeta target)
  let body ← mkFreshExprSyntheticOpaqueMVar bodyType
  goal.assign (mkAppN (mkConst ``Rule.defineBy [← getLevel type])
    #[type, target, spec, value, ← instantiateMVars satisfied, body])
  let (_, inner) ← body.mvarId!.intro x.getId
  let (_, inner) ← inner.intro (← Hygiene.generatedIdent x).getId
  replaceMainGoal [inner]


/-- `Define x : τ by x v = e := j`, what building `x` requires proved meeting `also` (the
sentence's reasons, `elabDefineByMove`) and using `hints`; `reasoned` if reasons precede it, which
an obligation must then exist for. -/
def defineByWith (stx : Syntax) (also : Assertion := fun _ => pure ()) (hints : Array Syntax := #[])
    (reasoned := false) : TacticM Unit := classically <| withMainContext do
  let x : Ident := ⟨stx[1]⟩
  let typeStx := stx[3]
  let formula := stx[5]
  let type ← instantiateMVars (← elabType typeStx)
  let spec ← formulaSpec x typeStx formula
  let cited ← usingCited stx[6]
  let justification? := justificationTerm stx[7]
  -- What building the value requires, proved as a claim is.
  let required ← IO.mkRef false
  let prove (obligation : Expr) : TacticM Expr := do
    required.set true
    let proof ← discharge stx obligation cited justification? ((← columnOf stx) + 2) (hints := hints)
      (requirement := meets also)
    unless proof.hasSorry do also proof
    pure proof
  -- A type defined as a function type, such as `Matrix m n F`, is one.
  let value ← if (← whnf type).isForall then formulaFunction x formula type
    else buildFromFunction stx x formula type prove
  -- A value that requires nothing, as a function does, has no obligation for a justification or
  -- a citation to prove; one written would be read and never checked.
  unless ← required.get do
    if reasoned then
      throwErrorAt stx m!"a reason says what the proof of a step uses, but building `{x.getId}` \
        requires nothing"
    if let some j := justification? then
      throwErrorAt j m!"building `{x.getId}` requires nothing, so this justification proves \
        nothing: remove it"
    if let some c := cited[0]? then
      throwErrorAt c m!"building `{x.getId}` requires nothing, so nothing uses this citation: \
        remove it"
  defineByValue x type spec value

@[tactic defineBySentence] def elabDefineBy : Tactic := fun stx => defineByWith stx

/-- `Define x : τ by x v = e := j` after reasons (`By h, define T : V →ₗ[F] W by T v = e := j`):
what building `x` requires, proved meeting them, each word checked of it, what they cite used by
it, a reason presented as known used too. Building a value that requires nothing takes no reason. -/
@[arta_move_elab defineBySentence, arta_move_elab defineByMove]
def elabDefineByMove : MoveElab := fun move reasons =>
    withMainContext do
  let stx := reasons.sentence
  if reasons.proof?.isSome then
    throwErrorAt stx "a reason with a proof of its own before a definition is read by its own form"
  let fact? ← lastFact
  let recent ← recentFacts
  let cited ← reasons.resolvedCited
  let checks (also : Assertion) : Assertion := fun proof => do
    checkWords reasons.words fact? recent (!cited.isEmpty) (← inferType proof) proof cited
    citedUsed stx cited proof
    also proof
  match reasons.known? with
  | none => defineByWith move (checks fun _ => pure ()) cited (reasoned := true)
  | some (q, known) =>
    let reason ← instantiateMVars (← elabProposition q)
    if reason.hasExprMVar then
      throwErrorAt q "the reason is not fully determined:{indentExpr reason}"
    let reasonProof ← knownReasonProof q (becauseWord known) reason
    withReason reason reasonProof fun r =>
      defineByWith move (checks (usesReasonAssertion stx r reasonProof
        m!"the text gives{indentExpr reason}\nas the reason, but the proof of what building the \
          value requires does not use it")) cited (reasoned := true)

end Arta
