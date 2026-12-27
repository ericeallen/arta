import ArtaReader.Words
import ArtaReader.GeneralizedBinders
import ArtaReader.RealizeCases
import ArtaReader.ProofLocal
import ArtaReader.Blocks
import ArtaReader.DefinitionSyntax
import ArtaReader.PremiseSyntax
import ArtaReader.PhraseTable
import ArtaReader.Library.Premises
import ArtaReader.CaseNames
import ArtaReader.ProofPartsSyntax
import Mathlib.Tactic.Linter.UnusedTactic

/-!
# Structural sentences

Sentences that shape a proof rather than claim a fact: introducing variables and
hypotheses, splitting an "if and only if", choosing witnesses, naming terms, and
restating, reducing, or dividing the goal. Each checks what it states against the goal
it acts on.
-/

namespace Arta

open Lean Meta Elab Tactic

/-- The modes of a supposition, reduction, induction, and case split. Each family is
one sentence production; its alternatives retain their syntax nodes so the elaborator,
validator, and certificate read the same mode. -/
declare_syntax_cat arta_supposition (behavior := both)
declare_syntax_cat arta_reduction (behavior := both)
declare_syntax_cat arta_induction (behavior := both)
declare_syntax_cat arta_case_split (behavior := both)

@[run_parser_attribute_hooks] def suppositionModes : Parser.Parser := modeCategory `arta_supposition
syntax (name := suppositionProduction) (priority := high + 1) suppositionModes : arta_sentence
@[run_parser_attribute_hooks] def reductionModes : Parser.Parser := modeCategory `arta_reduction
syntax (name := reductionProduction) (priority := high) reductionModes : arta_sentence
@[run_parser_attribute_hooks] def inductionModes : Parser.Parser := modeCategory `arta_induction
syntax (name := inductionProduction) (priority := high + 1) inductionModes : arta_sentence
@[run_parser_attribute_hooks] def caseSplitModes : Parser.Parser := modeCategory `arta_case_split
syntax (name := caseSplitProduction) (priority := high) caseSplitModes : arta_sentence


/-- Direct category readers, such as syntax quotations, may retain the family node. -/
@[tactic suppositionProduction, tactic reductionProduction, tactic inductionProduction,
  tactic caseSplitProduction, tactic endingProduction]
def elabProduction : Tactic := fun stx => evalTactic stx[0]

/-- `lctx` without the variables `erased`, and without what depends on them, as a tactic that
clears or reverts them leaves the context: no statement mentions a variable not in it. -/
def eraseWithDependents (lctx : LocalContext) (erased : Array FVarId) : MetaM LocalContext := do
  let mut gone := erased
  for d in lctx do
    if gone.contains d.fvarId then continue
    let type ← instantiateMVars d.type
    if type.hasAnyFVar gone.contains || d.value?.any (·.hasAnyFVar gone.contains) then
      gone := gone.push d.fvarId
  return gone.foldl (fun lctx x => lctx.erase x) lctx

/-- The hypothesis a sentence introduces about `x`: `hx`. -/
def hypIdent (x : Ident) : Ident := mkIdent (x.getId.appendBefore "h")

/-- The name of the equation a definition of `x` records, `x_def`, as Lean names a defining
equation: `hx` would hide a hypothesis the text already calls so, as `(hv : 0 < v₀)` before
`Let v = v₀`. -/
def defIdent (x : Ident) : Ident := mkIdent (x.getId.appendAfter "_def")

/-- How a sentence introducing variables begins: `Let`, or `Now let`, and in lowercase after
"To prove that p,"; `Similarly, let`, as Axler's "Similarly, suppose λ ∈ 𝐅" begins the second
half of a proof like the first. -/
syntax letVerb := &"Let" <|> (&"Now" (",")? &"let") <|> &"let" <|> (&"now" (",")? &"let") <|>
  (&"Similarly" (",")? &"let")

/-- `Let x = t`: a definition of `x` as `t`, named as `Define` names it. -/
syntax letDefinition := Arta.Preamble.bindingName " = " formula

/-- A proof's `Let` binding: the one grammar of every `Let` (`Arta.Binders.letBinders`), and
after its condition a citation or a justification the text may write by mistake, read so that it is
refused, since an introduction has no obligation. After a binding with no condition none is read,
so that Lean's own `let x := e` is never read as `Let x` with a justification. -/
syntax proofLetBinders := Arta.Binders.letGroups
  (Arta.Binders.letSuchThat (citation)? (justification)?)?

/--
`Let` introduces what the goal's `∀` and `→` bind, by the one binder grammar of every `Let`, a
statement's, a proof's, and `Throughout`'s (`Arta.Binders.letBinders`, G2). `Let x, y ∈ S` and
`Let x, y : S` introduce arbitrary elements of `S`, and assume nothing exists:
the two are synonyms, and ArtaReader introduces whichever object the goal's binder needs, a member of
a set with hypotheses `hx`, `hy` where the goal is "for every x ∈ S", or an element of the type
`S`, or of the subtype `↥S` of a set, where the goal is "for every x : S". The writer uses the
notation that reads naturally, `v ∈ U` for elements and `f : X → Y` for maps. `Let x, y : τ ∈ S`
introduces elements of `S` of type `τ`. Other binder predicates (`> t`, `≥ t`, …) introduce `hx`,
`hy` too. Groups are joined as a statement joins them, `Let x ∈ ℕ and y > 0`. A noun phrase in
scope binds as it does in a statement, `Let m be a multiple of 3`, `Let V and W be vector spaces
over F`: each name, with `hm` for what the noun phrase says of it, or of the type a map structure
gives it. `Let x, y be such that p` (also `such that p` after a binding, `Let v ∈ U be such that
p`) introduces the names, then supposes `p` with them, as `Let x, y. Suppose p.` says, where the
goal is "for every x, y such that p". Whatever is stated must match the goal. It may follow `Now`,
as in "Now let x ∈ S". `Let x = t` and `Let x : τ = t` always define, naming `t` as `Define` does.
`Let` never introduces a hypothesis of its own: `Let h : p`, for a proposition `p`, is an error,
since a hypothesis is introduced by `Suppose`, `Suppose p, and call this h`; and it only
introduces, assuming nothing exists, so a justification or a citation is an error. "Fix x" is
written `Let x`, which introduces `x` at the type the goal gives it.
-/
syntax (name := letSentence) (priority := high) letVerb
  (atomic(letDefinition) <|> proofLetBinders) : arta_sentence

/-- The citation and the justification a `Let` writes after its condition, `Let x be such that p
:= j`, which an introduction never takes (`elabLet`): the two optional nodes, empty where it writes
none. -/
def letObligation (stx : Syntax) : Syntax × Syntax :=
  let binders := stx[1]
  -- The condition's optional group holds the condition, the citation and the justification, its
  -- three arguments.
  if binders.getKind == ``proofLetBinders && binders[1].getNumArgs != 0 then
    (binders[1][1], binders[1][2])
  else (mkNullNode, mkNullNode)

/-- Define `x` as `t`: Lean's `let`, so that `x` unfolds to `t`, then its equation `x_def : x = t`
(`Rule.definedAs`), the fact a consequence of the definition uses. -/
def defineAs (x : Ident) (type? : Option Term) (value : Term) : TacticM Unit := do
  match type? with
  | some type => evalTactic (← `(tactic| let $x:ident : $type := $value))
  | none => evalTactic (← `(tactic| let $x:ident := $value))
  withMainContext do
    let goal ← getMainGoal
    let target ← goal.getType
    let some d := (← getLCtx).lastDecl | throwError "the definition of {x} binds nothing"
    let some v := d.value? | throwError "the definition of {x} has no value"
    -- A definition of a proof names a fact, and records no equation: any two proofs of a
    -- proposition are equal.
    if ← isProp d.type then return
    let same ← mkEqRefl d.toExpr
    let equation ← mkEq d.toExpr v
    -- An implementation detail: the text cites it by name, and ArtaReader counts it among the
    -- facts of the argument (`definitionEquations`), but automation does not see it, so that
    -- `linarith` and `simp [*]` search as they did before definitions had equations.
    let (next, body) ← withLocalDecl (defIdent x).getId .default equation (kind := .implDetail)
        fun h => do
      markDefinition h.fvarId!
      let next ← mkFreshExprSyntheticOpaqueMVar target
      return (next, ← mkLambdaFVars #[h] next)
    goal.assign (← mkAppOptM ``Rule.definedAs #[none, d.toExpr, v, same, target, body])
    replaceMainGoal [next.mvarId!]

/-- Introduce `x` with the stated type: `Rule.let`. The rule is applied with `@`, so that a goal
whose binder is implicit, `∀ {x}, P x`, is not first given an implicit lambda, which would
introduce `x` before the text names it. -/
def introTyped (x : Ident) (type : Term) : TacticM Unit := do
  evalTactic (← `(tactic| refine @Arta.Rule.let _ _ fun ($x:ident : $type) => ?_))
  -- `x` comes alone, and ends the argument so far.
  withMainContext do
    if let some d := (← getLCtx).lastDecl then markAlone d.fvarId

/-- Whether the goal "for every `x` with `R x`, …", at once or by its definition, is one whose rest
depends on the hypothesis, `∀ x, ∀ hx : R x, P x hx`, as a statement's proof argument filled from
`such that` makes it: `pred n` under `n ≠ 0` (arta-2.md §5). -/
def restDependsOnBinderHypothesis : TacticM Bool := withMainContext do
  -- A `∀` as Lean shows it up to reducible unfolding, or behind a definition.
  let forallView (e : Expr) : MetaM Expr := do
    let shown ← whnfR e
    if shown.isForall then pure shown else whnfD e
  let .forallE n type body bi ← forallView (← getMainTarget) | return false
  withLocalDecl n bi type fun x => do
    match ← forallView (body.instantiate1 x) with
    | .forallE _ _ rest _ => return rest.hasLooseBVars
    | _ => return false

/-- Introduce `x` with a hypothesis `hx : p`, `p` a bound of `x` (`ArtaReader.Bounds`):
`Rule.letSuch`, or `Rule.letSuchDep` where the rest of the goal depends on the hypothesis. The binder
type is `type`, or the goal's. -/
def introSuch (x : Ident) (type? : Option Term) (p : Term) : TacticM Unit := do
  let binder ← match type? with
    | some type => `(Lean.Parser.Term.funBinder| ($x:ident : $type))
    | none => `(Lean.Parser.Term.funBinder| $x:ident)
  -- The hypothesis `hx`, under hygiene a name no source can write (`Hygiene.generatedName`).
  let hx ← Hygiene.generatedIdent x
  if ← restDependsOnBinderHypothesis then
    evalTactic (← `(tactic|
      refine @Arta.Rule.letSuchDep _ _ _ fun $binder ($hx : $p) => ?_))
  else
    evalTactic (← `(tactic|
      refine @Arta.Rule.letSuch _ _ _ fun $binder ($hx : $p) => ?_))

/-- Whether `d` denotes a type here, directly or through `CoeSort`, rather than a collection
whose elements are meant, as a set or a finset. A set elaborates as a type too, through Lean's
coercion to its subtype, but `x ∈ S` means an element of the set, not of the subtype. Leaves
no trace. -/
def elaboratesToType (d : Syntax) : TermElabM Bool := do
  let saved ← saveState
  let term? ← Unanswered.trial? do
    let e ← Term.elabTerm d none
    Term.synthesizeSyntheticMVarsNoPostponing
    return (← Binders.typeCarrier? (← instantiateMVars e)).isSome
  let result ← match term? with
    | some result => pure result
    | none =>
      -- What is no term may still be a type, as a binder's type written without a sort.
      let type? ← Unanswered.trial? do
        discard <| Term.elabType d
        Term.synthesizeSyntheticMVarsNoPostponing
      pure type?.isSome
  saved.restore
  return result

/-- The carrier whose whole set the goal's next premise literally says its bound variable belongs
to, if it says so. The goal is unfolded as `Let` unfolds it to introduce its binder, so that
`0 ∈ {v | ∀ u ∈ V, p}` has the premise; `boundProperty` reads the binder from the same unfolding.
The premise itself is not: `good e` may reduce to `True`, as membership in `Set.univ` does, without
being a membership premise. Shared with the certificate's reader (`Certify.Slots.boundProperty`),
so that the two read one goal alike. -/
def wholeSetPremiseCarrier? (goal : Expr) : MetaM (Option Expr) := do
  let .forallE _ _ body _ := (← whnf goal).consumeMData | return none
  let .forallE _ predicate _ _ := body.consumeMData | return none
  let predicate := predicate.consumeMData
  let args := predicate.getAppArgs
  if !predicate.getAppFn.isConstOf ``Membership.mem || args.size != 5 ||
      !args[4]!.isBVar || args[4]!.bvarIdx! != 0 then return none
  let .app (.const `Set.univ _) carrier := args[3]!.consumeMData | return none
  return some carrier

/-- Whether the goal's next premise literally says that its bound variable belongs to the
whole set of the named type `s` (`wholeSetPremiseCarrier?`). -/
def goalStatesWholeSetMembership (s : Term) : TacticM Bool := withMainContext do
  let some carrier ← wholeSetPremiseCarrier? (← getMainTarget) | return false
  let saved ← saveState
  let sameCarrier ← try
      let named ← Term.withoutErrToSorry <| Term.elabTerm s none
      Term.synthesizeSyntheticMVarsNoPostponing
      let some namedCarrier ← Binders.typeCarrier? named | return false
      pure (Expr.equal (← instantiateMVars namedCarrier) (← instantiateMVars carrier))
    catch _ => pure false
  saved.restore
  return sameCarrier

/-- Introduce `x` from `Let x ∈ s` or `Let x : s`. A set side introduces membership with
`hx : x ∈ s`; a type side introduces a term of that type, except when the goal literally
states membership in the type's whole set. `typedFirst` gives the type reading priority for
the colon form, retaining its original error when neither reading fits. -/
def introElement (x : Ident) (s : Term) (typedFirst : Bool := false) : TacticM Unit := do
  let saved ← saveState
  -- Without error recovery, so that a set membership that does not elaborate fails here
  -- instead of being admitted.
  let asMember : TacticM Unit :=
    withTheReader Term.Context ({ · with errToSorry := false }) <|
      introSuch x none (← `(satisfies_binder_pred% $x ∈ $s))
  let asTerm : TacticM Unit :=
    withTheReader Term.Context ({ · with errToSorry := false }) <| introTyped x s
  let memberFirst ← if typedFirst then pure false
    else if ← elaboratesToType s.raw then goalStatesWholeSetMembership s
    else pure true
  if memberFirst then
    try asMember
    catch memberError =>
      saved.restore
      try asTerm
      catch _ =>
        saved.restore
        throw memberError
  else
    try asTerm
    catch typeError =>
      saved.restore
      try asMember
      catch memberError =>
        saved.restore
        if typedFirst then throw typeError else throw memberError

/-- Whether a binder predicate is membership, `∈ S`, and if so the set or type `S`. -/
def membershipIn? (pred : Syntax) : Option Term :=
  if pred.getNumArgs == 2 && pred[0].isAtom && pred[0].getAtomVal.trimAscii.toString == "∈" then
    some ⟨pred[1]⟩
  else none

/--
A type followed by `= t` or `∈ S`, as in `Let x : T = t`, split at that relation. A type is
a term, and so is `T = t`, so the parser reads the relation as part of the type. The
relation ends the type's rightmost branch, since arrows bind more loosely than relations:
`Fin m → V = u` is `Fin m → (V = u)`, whose type is `Fin m → V`. The split is the syntax's alone
: `Let x : τ = t` always defines, and `Let x : τ ∈ S` always binds in `S`.
-/
partial def splitTrailingRelation (stx : Syntax) : Option (Syntax × String × Syntax) :=
  match stx with
  | .node _ kind args =>
    if kind == `«term_=_» && args.size == 3 then some (args[0]!, "=", args[2]!)
    else if kind == `«term_∈_» && args.size == 3 then some (args[0]!, "∈", args[2]!)
    else if args.isEmpty then none
    else (splitTrailingRelation args.back!).map fun (last, rel, value) =>
      (stx.setArg (args.size - 1) last, rel, value)
  | _ => none

/-- Whether `stx` elaborates to a type here; leaves no trace. -/
def isType (stx : Syntax) : TacticM Bool := withMainContext do
  let saved ← saveState
  let result ← try
      discard <| Term.withoutErrToSorry <| Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      pure true
    catch _ => pure false
  saved.restore
  return result

/-- Whether `stx` elaborates to a proposition here; leaves no trace. -/
def isProposition (stx : Syntax) : TacticM Bool := withMainContext do
  let saved ← saveState
  let result? ← Unanswered.trial? do
    let e ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    isProp (← instantiateMVars e)
  saved.restore
  return result?.getD false

/-- What is reported of `Let h : p` for a proposition `p`: `Let` introduces variables, and a
hypothesis is introduced by `Suppose`, named in prose, `Suppose p, and call this h`. -/
def letHypothesisMessage (h p : Syntax) (source : String) : MessageData :=
  let written := (sourceText source p).trimAscii.toString
  m!"`Let` introduces variables, and {written} is a proposition: a hypothesis is introduced by \
    `Suppose`, so write `Suppose {written}, and call this the … hypothesis`, a phrase saying what \
    it is, or `Suppose {written}, and call this {h.getId}`"

/-- `Let h : p`, for a proposition `p`, refused (`letHypothesisMessage`). -/
def refuseLetHypothesis (stx : Syntax) (h : Ident) (p : Syntax) : TacticM Unit := do
  throwErrorAt stx (letHypothesisMessage h p (← getFileMap).source)

/-- The type a stated `τ` gives, and the value or set its trailing relation adds, if any: the
syntax's split (`splitTrailingRelation`). -/
def typedBinder (τ : Syntax) : Syntax × Option (String × Syntax) :=
  match splitTrailingRelation τ with
  | some (type, rel, rest) => (type, some (rel, rest))
  | none => (τ, none)

/-- Whether `stated` is `" : " τ`, or another two-part form beginning with `atom`. -/
def beginsWith (stated : Syntax) (atom : String) : Bool :=
  stated.getNumArgs == 2 && stated[0].isAtom && stated[0].getAtomVal.trimAscii.toString == atom

/-- Introduce `xs` as a `Let` states them, `stated` its binder if it has one, `: τ`, `∈ S`, or
another binder predicate, which never defines (`Let x : τ = t` is a definition, `defineAs`):
`Rule.let` for each, or `Rule.letSuch` with its hypothesis `hx` (`Rule.letSuchDep` where the rest
of the goal depends on it). A proposition `p` in `Let h : p`
is refused: a hypothesis is introduced by `Suppose`. -/
def introduceStated (stx : Syntax) (xs : Array Ident) (stated? : Option Syntax) : TacticM Unit := do
  let some stated := stated? | for x in xs do introTyped x (← `(_))
  if beginsWith stated ":" then
    let τ := stated[1]
    match typedBinder τ with
    | (type, some (rel, rest)) =>
      unless ← isType type do
        if ← isProposition τ then refuseLetHypothesis stx xs[0]! τ
      if rel == "=" then
        throwErrorAt stx "`Let x : τ = t` defines one term, and is a sentence of its own"
      for x in xs do
        introSuch x (some ⟨type⟩) (← `(satisfies_binder_pred% $x ∈ $(⟨rest⟩)))
    | (_, none) =>
      if ← isProposition τ then refuseLetHypothesis stx xs[0]! τ
      for x in xs do introElement x ⟨τ⟩ (typedFirst := true)
  else if let some s := membershipIn? stated then
    for x in xs do introElement x s
  else
    for x in xs do introSuch x none (← `(satisfies_binder_pred% $x $(⟨stated⟩)))

/-- The verb of a supposition after the word that begins it: `suppose`, or its synonym
`assume`. -/
syntax supposeWord := &"suppose" <|> &"assume"

/-- How a supposition begins: `Suppose` or `Now suppose`, and `suppose` or `now suppose`
after "To prove that p,"; `Assume` for `Suppose` throughout, except that a sentence does not
begin with lowercase `assume`, Mathlib's tactic. -/
syntax supposeVerb := &"Suppose" <|> &"Assume" <|> (&"Now" (",")? supposeWord) <|>
  &"suppose" <|> (&"now" (",")? supposeWord) <|> (&"Similarly" (",")? supposeWord)

/-- Suppose the goal false: for a goal `¬ P`, suppose `P` (`Rule.supposeContrary`);
otherwise suppose the goal's negation, arguing classically (`Rule.byContradiction`). The
supposition is `this`; the goal becomes `False`. -/
def supposeContrary (supposition? : Option Term) : TacticM Unit := withMainContext do
  let this := mkIdent `this
  let binder ← match supposition? with
    | some p => `(Lean.Parser.Term.funBinder| ($this : $p))
    | none => `(Lean.Parser.Term.funBinder| $this:ident)
  if (← whnfR (← getMainTarget)).isAppOf ``Not then
    evalTactic (← `(tactic| refine Arta.Rule.supposeContrary fun $binder => ?_))
  else
    evalTactic (← `(tactic| refine Arta.Rule.byContradiction fun $binder => ?_))

/-- Whether the rest of the goal "if p, then …", at once or by its definition, depends on the
hypothesis, as on an instance `FiniteDimensional F W` its later terms use. -/
def restDependsOnPremise : TacticM Bool := withMainContext do
  let target ← getMainTarget
  let shown ← whnfR target
  let t ← if shown.isForall then pure shown else whnfD target
  match t with
  | .forallE _ _ body _ => return body.hasLooseBVars
  | _ => return false

/-- Suppose `p`, the supposition named `name`, `this` unless the text calls it otherwise:
`Rule.suppose`, or `Rule.supposeDep` where the rest of the goal depends on the hypothesis.
-/
def supposeThat (p : Term) (name : Name := `this) : TacticM Unit := withMainContext do
  -- Finish the written proposition before applying the rule, as the reader and its slots
  -- do. In a lambda's binder an anonymous constructor can otherwise remain postponed when
  -- `Rule.suppose` first compares the two premises. No unresolved hole may be guessed from
  -- the goal: the fully elaborated proposition must itself be definitionally equal to it.
  let proposition ← Term.withoutErrToSorry <| elabProposition p
  if proposition.hasExprMVar then
    throwErrorAt p "the supposition contains an unresolved placeholder"
  let p ← Term.exprToSyntax proposition
  let h := mkIdent name
  if ← restDependsOnPremise then
    -- With `@`, so that a goal whose binder is an instance, `∀ [h : p], …`, is not first given
    -- an implicit lambda, which would introduce it before the text names it.
    evalTactic (← `(tactic| refine @Arta.Rule.supposeDep _ _ fun ($h : $p) => ?_))
  else
    evalTactic (← `(tactic| refine Arta.Rule.suppose fun ($h : $p) => ?_))

/-- What `Let x be such that p` says where it would choose: what to write instead, `Choose` with
its justification. -/
def letBeChoiceAdvice (xs : Array Ident) (p : String) : MessageData :=
  let names := ", ".intercalate (xs.toList.map (·.getId.toString))
  m!"to choose {names} that the argument shows exist, write `Choose {names} such that {p} := j`"

/-- The premise of the goal "if `q`, then …", at once or by its definition, if it is one: what a
supposition discharges. -/
def goalPremise? : TacticM (Option Expr) := withMainContext do
  let .forallE _ premise _ _ ← whnfD (← getMainTarget) | return none
  return if ← isProp premise then some premise else none

/-- The definition a `Let` states, `Let x = t` or `Let x : τ = t`, if it is one: the name, the
type the text writes, with the whole of what it writes after the colon, and the value. A binding
of one name whose type ends in `= t` is a definition, as the syntax splits it. -/
def letDefinition? (stx : Syntax) : Option (Ident × Option (Syntax × Syntax) × Syntax) := do
  let what := stx[1]
  if what.getKind == ``letDefinition then return (⟨what[0][0]⟩, none, what[2])
  let groups := Binders.groupsOf what
  guard (groups.size == 1 && (Binders.suchThat? what).isNone)
  let g := groups[0]!
  guard (g.names.size == 1)
  let .type τ := g.domain | none
  let (type, some (rel, value)) := typedBinder τ | none
  guard (rel == "=")
  return (g.names[0]!, some (type, τ), value)

/-- The names a `Let` binds, in order: its groups' (`Binders.namesOf`), or a definition's one. -/
def letNames (stx : Syntax) : Array Ident :=
  if stx[1].getKind == ``letDefinition then #[⟨stx[1][0][0]⟩]
  else Binders.namesOf (Binders.groupsOf stx[1])

/-- What the first group of a `Let` states of its names (`Binders.Group.stated?`): its `: τ`, or
its binder predicate's node. -/
def letStated? (stx : Syntax) : Option Syntax :=
  if stx[1].getKind == ``letDefinition then none
  else (Binders.groupsOf stx[1])[0]? >>= (·.stated?)

/-- A `Let` of several groups as that many sentences of one group each, in order, every one with
the sentence's verb, the last with what all the names satisfy together, `such that p`, which it
supposes once every name is introduced: what the sentence's readers read where a `Let` binds one
group. `none` for a `Let` of one group, or a definition. -/
def splitLetGroups (stx : Syntax) : Option (Syntax × Array Syntax) :=
  let binders := stx[1]
  if binders.getKind != ``proofLetBinders then none else
  let groups := binders[0][0].getSepArgs
  if groups.size ≤ 1 then none else
  let one (i : Nat) (g : Syntax) : Syntax :=
    let last := i + 1 == groups.size
    let letGroups := binders[0].setArg 0 (mkNullNode #[g])
    let such := if last then binders[1] else mkNullNode
    stx.setArg 1 ((binders.setArg 0 letGroups).setArg 1 such)
  let parts := groups.mapIdx one
  some (parts[0]!, parts.extract 1 parts.size)

/-- Introduce the names of one group of a `Let`'s binding (`Binders.Group`), as a statement's
items read it (`Preamble.groupItems`): a name group's as it states them (`introduceStated`); a noun
phrase's each as what it is (`Preamble.nounReading`), of the type of a class every type satisfies,
with `hx` for what a class or a property says of it (`introSuch`), or of the type a map structure
gives it. A singular noun phrase binds one name, a plural one several. -/
def introduceGroup (stx : Syntax) (g : Binders.Group) (number := true) : TacticM Unit := do
  if number then
    if let some msg := Binders.nounNumberError? g then throwErrorAt g.ref msg
  match g.domain with
  | .noun constant _ holes =>
    match ← Preamble.nounReading constant holes g.ref with
    | .unconstrained type | .former type => for x in g.names do introTyped x type
    | .supposed property => for x in g.names do introSuch x none (property x)
  | _ => introduceStated stx g.names g.stated?

/-- `Let B such that p`: the names of `B` introduced, each where the goal is "for every x, …",
then the supposition `p`, the premise the goal then has, as `Let x, y. Suppose p.`. -/
def introduceSuchThat (stx : Syntax) (groups : Array Binders.Group) (p : Term) :
    TacticM Unit := withMainContext do
  let xs := Binders.namesOf groups
  let names := ", ".intercalate (xs.toList.map (·.getId.toString))
  let written := (sourceText (← getFileMap).source p).trimAscii.toString
  let answers := m!"`Let {names} be such that p` answers a goal \"for every {names} such that p, \
    …\""
  for g in groups do
    if let some msg := Binders.nounNumberError? g then throwErrorAt g.ref msg
    -- Name by name, each where the goal is "for every x, …", by its definition too, as `Let x`
    -- reads it.
    for x in g.names do
      let quantified ← withMainContext do return (← whnf (← getMainTarget)).isForall
      unless quantified do
        throwErrorAt stx m!"{answers}, but the goal is not \"for every {x.getId}, …\": \
          {letBeChoiceAdvice xs written}"
      try
        withoutRecover do introduceGroup stx { g with names := #[x] } (number := false)
      catch e =>
        throwErrorAt stx m!"{e.toMessageData}\n{letBeChoiceAdvice xs written}"
  let laterAdvice := m!"where its implication comes later, write `Let {names}`, then `Suppose \
    {written}` where the implication is; {letBeChoiceAdvice xs written}"
  let verb := if xs.size == 1 then "is" else "are"
  -- In the context of the variables introduced, so that the goal's premise mentions them.
  withMainContext do
    let some premise ← goalPremise?
      | throwErrorAt stx m!"{answers}, but once {names} {verb} introduced the goal is not \
          \"if p, then …\": {laterAdvice}"
    let saved ← saveState
    let fits ← try
        let supposition ← elabProposition p
        isDefEq premise supposition
      catch _ => pure false
      finally saved.restore
    unless fits do
      throwErrorAt stx m!"{answers}, but once {names} {verb} introduced the goal is \"if q, then \
        …\" for{indentExpr premise}\nnot for p,{indentD written}\n{laterAdvice}"
  supposeThat p

@[tactic letSentence] def elabLet : Tactic := fun stx => classically <| withMainContext do
  if let some (x, typed?, value) := letDefinition? stx then
    if let some (type, written) := typed? then
      -- Always a definition: a proposition written so is refused, since a
      -- hypothesis is introduced by `Suppose`.
      unless ← isType type do
        if ← isProposition written then refuseLetHypothesis stx x written
    defineAs x (typed?.map fun (type, _) => ⟨type⟩) ⟨value⟩
    return
  let binders := stx[1]
  let groups := Binders.groupsOf binders
  let xs := Binders.namesOf groups
  let (citation, justification) := letObligation stx
  unless (citedTerms citation).isEmpty && (justificationTerm justification).isNone do
    let source := (← getFileMap).source
    let written := match Binders.suchThat? binders with
      | some p => (sourceText source p).trimAscii.toString
      | none => "p"
    throwErrorAt stx m!"`Let … be such that` only introduces, assuming nothing exists, so it takes \
      no justification or citation: {letBeChoiceAdvice xs written}"
  match Binders.suchThat? binders with
  | some p => introduceSuchThat stx groups p
  | none => for g in groups do introduceGroup stx g

/-- Whether the goal is "if `p`, then …" for the supposition `p`: an implication as Lean shows it
up to reducible unfolding, as before; or one behind ordinary definitions, as
`WrappedImplication P := P → P`, whose premise is a proposition that `p` states up to definitional
equality. Otherwise the supposition supposes a case, so that a genuine case is still read as one.
Leaves no
trace. -/
def introducesPremise (p : Term) : TacticM Bool := withMainContext do
  let target ← getMainTarget
  if (← whnfR target).isForall then return true
  let .forallE _ premise _ _ ← whnfD target | return false
  unless ← isProp premise do return false
  let saved ← saveState
  try
    let supposition ← elabProposition p
    isDefEq premise supposition
  catch _ => pure false
  finally saved.restore

/-- Whether a supposition says it begins a case: `Now suppose`, or `Similarly, suppose`, as a
case must. -/
def marksCase (stx : Syntax) : Bool :=
  ["Now", "now", "Similarly"].contains (firstAtom stx)

/-- Suppose `p` as a case: the goal is not "if p, then …", so the case `¬ p` must already be
settled, which the justification, or a draft, proves from what precedes (`Rule.cases`). -/
def supposeCase (stx : Syntax) (p : Term) (cited : Array Syntax) (justification? : Option Syntax)
    (name : Name := `this) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let supposition ← elabProposition p
  let other ← discharge stx (← mkArrow (mkNot supposition) target) cited justification?
    ((← lineIndent stx) + 2)
  let body ← mkFreshExprSyntheticOpaqueMVar (← mkArrow supposition target)
  goal.assign (mkAppN (mkConst ``Rule.cases) #[supposition, target, other, body])
  let (_, next) ← body.mvarId!.intro name
  replaceMainGoal [next]

/-- A supposition's formula: a term, bounded as a sentence's formula is (`formula`), that ends
before `, and call this` outside brackets (`StopSlot.naming`). -/
@[run_parser_attribute_hooks] def supposedFormula : Parser.Parser := bounded false namedTerm

/-- The clause of a supposition that acknowledges the induction hypothesis, as in "Now
suppose n > 1, and the desired result holds for all smaller values of n". -/
syntax inductionClause := ", " &"and" (ppSpace &"that")? &"the" &"desired" &"result" &"holds"
  &"for" ((&"all" &"smaller" &"values" &"of" term:lead) <|> formula)

/-- The strong inductions of the proofs in progress, by their hypotheses: each `ih`, with the
expression its induction is on, as the text states it, which an `inductionClause` names.
-/
initialize strongInductions : ProofLocal (Array (FVarId × Expr)) ← ProofLocal.register #[]

/-- The value `n` below which a strong induction's hypothesis, `∀ m, m < n → P m`, holds. -/
def inductionValue? (hypothesis : Expr) : MetaM (Option Expr) :=
  forallBoundedTelescope hypothesis (some 2) fun xs _ => do
    let #[_, below] := xs | return none
    let some (_, _, _, n) := (← instantiateMVars (← inferType below)).consumeMData.app4? ``LT.lt
      | return none
    return some n

/-- What `, and the desired result holds for all smaller values of e` says the values are of:
`e`; none where the clause names one value, `for t`. -/
def smallerValuesOf? (clause : Syntax) : Option Syntax :=
  let values := clause[8]
  if values.getNumArgs == 5 && values[0].isAtom && values[0].getAtomVal == "all" then
    some values[4]
  else none

/-- What is wrong with an `inductionClause`, read where its supposition is made, in the strong
induction on `inducted` whose hypothesis holds below `value`: `all smaller values of e` must name
the expression inducted on, or its value, as `n` for an induction on `dim V`; `for t`, a value the
hypothesis visibly includes, `t < value` closing by inspection, as `n - 1 < n` does where the
supposition is `n > 1`. `none` if nothing is. -/
def inductionClauseFailure (clause : Syntax) (inducted value : Expr) :
    TermElabM (Option MessageData) := do
  let nat := mkConst ``Nat
  let elabNat (stx : Syntax) : TermElabM Expr := do
    instantiateMVars (← classically (Term.withSynthesize (Term.elabTermEnsuringType stx nat)))
  match smallerValuesOf? clause with
  | some e =>
    let stated ← elabNat e
    if ← isDefEq stated inducted <||> isDefEq stated value then return none
    return some m!"the text says the desired result holds for all smaller values of\
      {indentExpr stated}\nbut the induction is on{indentExpr inducted}"
  | none =>
    let t ← elabNat clause[8]
    let below ← mkAppM ``LT.lt #[t, value]
    if ← inspects below then return none
    return some m!"the text says the desired result holds for{indentExpr t}\nbut the induction \
      hypothesis holds below{indentExpr value}\nand{indentExpr below}\ndoes not close by inspection"

/-- Check an `inductionClause` where its supposition is made: a strong induction is in progress,
its hypothesis `ih` in scope, and the clause speaks of it (`inductionClauseFailure`). -/
def checkInductionClause (clause : Syntax) : TacticM Unit := withMainContext do
  let noInduction := "the text says the result holds for smaller values, but no induction is in \
    progress"
  -- Under hygiene, the record's innermost induction, which must be strong.
  if ← Hygiene.enabled then
    let some inner ← Hygiene.innermost? | throwErrorAt clause noInduction
    unless inner.strong do
      throwErrorAt clause m!"the text says the result holds for smaller values, but the innermost \
        induction, {inner.site.describe}, is structural"
    let some (ih, _, inducted) := (← Hygiene.strongHypotheses).find? fun (d, _) =>
        inner.hypotheses.contains d.fvarId
      | throwErrorAt clause noInduction
    let some value ← inductionValue? (← instantiateMVars ih.type) | throwErrorAt clause noInduction
    if let some failure ← inductionClauseFailure clause inducted value then
      throwErrorAt clause failure
    return
  let some ih := (← getLCtx).findFromUserName? `ih | throwErrorAt clause noInduction
  let some (_, inducted) := (← strongInductions.get).find? (·.1 == ih.fvarId)
    | throwErrorAt clause noInduction
  let some value ← inductionValue? (← instantiateMVars ih.type) | throwErrorAt clause noInduction
  if let some failure ← inductionClauseFailure clause inducted value then
    throwErrorAt clause failure

/-- What separates the suppositions of a proof's `Suppose`: `,`, `, and` or `and`, as a
statement's are separated, but never before the clause `, and the desired result holds …` or a
citation, `, using X`. -/
syntax supposeSep := atomic(Preamble.listSep
  notFollowedBy((&"the" &"desired") <|> " using "))

/-- The suppositions of a proof's `Suppose`, as a statement's preamble writes them
(`Preamble.supposition`): each a formula, ending before `and` or `such that` outside brackets,
with its name, `, and call this h`. -/
syntax supposedItems := withPosition(sepBy1(Preamble.supposition, ", ", supposeSep))

/--
`Suppose p` or `Suppose that p`: introduce the hypothesis `this : p`, which must match the
goal's. `Assume` is a synonym, and either may follow `Now`, as in Axler's "now suppose".
Where the goal is not "if p, then …", `Now suppose p` (or `Similarly, suppose p`) supposes a
case, as "Now suppose n > 1" after the case n = 1: the case `¬ p` must already be settled,
which the justification (`:= j`) or a draft proves from what precedes; a plain `Suppose p`
there is an error, since a case says so. In a strong induction on n, `, and
the desired result holds for all smaller values of n` (or `for n - 1`) acknowledges its
hypothesis, `ih`: the clause names the expression inducted on, or its value, and a value it names
is one the hypothesis visibly includes, below n by inspection where the supposition is made.
`Suppose not`: suppose the goal false, as `Suppose for a contradiction` does, without
restating it. `Suppose` only introduces a hypothesis, `this`, or the name `, and call this h` gives
it, `Suppose p, and call this h`, which later sentences cite, `By h, …`. A
hypothesis the rest of the goal depends on, as an instance `FiniteDimensional F W` its later
terms use, is supposed so too (`Rule.supposeDep`). `Suppose v ∈ S`, where `v` is not yet in
scope, is an error, since `Let v ∈ S` introduces `v`, as in "To prove the inclusion in the other
direction, let v ∈ null T". Several suppositions are written as a statement writes them, `Suppose
x ≤ 3, y ≤ 2, and x + y = 5`, each named as it would be alone (G2): each discharges the goal's next
premise, as that many sentences `Suppose p` would; a case supposes one proposition.
-/
syntax (name := supposeSentence) (priority := high) supposeVerb (ppSpace &"that")? supposedItems
  (inductionClause)? (citation)? (justification)? : arta_supposition

/-- The suppositions of a `Suppose`, each its formula with its naming clause, if any. -/
def supposedItemsOf (stx : Syntax) : Array (Syntax × Syntax) :=
  stx[2][0].getSepArgs.map fun item => (item[0], item[1])

/-- A `Suppose` of several suppositions as that many sentences of one each, in order, every one
with the sentence's verb, the last with its clause, citation and justification: what the
sentence's readers read where a sentence supposes one proposition. `none` for a `Suppose` of one. -/
def splitSuppositions (stx : Syntax) : Option (Syntax × Array Syntax) :=
  let items := stx[2][0].getSepArgs
  if items.size ≤ 1 then none else
  let one (i : Nat) (item : Syntax) : Syntax :=
    let last := i + 1 == items.size
    let keep (j : Nat) : Syntax := if last then stx[j] else mkNullNode
    (((stx.setArg 2 (mkNode ``supposedItems #[mkNullNode #[item]])).setArg 3 (keep 3)).setArg 4
      (keep 4)).setArg 5 (keep 5)
  let parts := items.mapIdx one
  some (parts[0]!, parts.extract 1 parts.size)

/-- The forms that begin with a frame and then hold a sentence that may be read as several, with
how each holds it: a label `(b) S`, a declared label of several words, and an aim `To prove that
p, S`. The frame begins what the sentence begins, so it frames the first of its pieces
(`splitSentence?`), as `(b)` on its own line frames the sentence after it. -/
def splitFramers : List (Name × (Syntax → Option Syntax) × (Syntax → Syntax → Syntax)) :=
  [(`Arta.partSentence, (fun s => s[3].getOptional?), fun s p => s.setArg 3 (mkNullNode #[p])),
    (`Arta.wordPartSentence, (fun s => some s[1]), fun s p => s.setArg 1 p),
    (`Arta.toSentence, (fun s => some s[3]), fun s p => s.setArg 3 p)]

/-- A sentence read as several, one group or one supposition each, in order: a `Let` of several
groups (`splitLetGroups`) or a `Suppose` of several suppositions (`splitSuppositions`), through
the production that selects its mode, and through a frame that holds it (`splitFramers`), which
frames the first piece. The pieces, each a sentence of the same kind, and the words of the source
that join them, which no piece contains. Every piece keeps the sentence's verb, so that the later
pieces read again the bytes the first reads. The one split of these sentences: the validator walks
the pieces, and the certificate's translator and tokenizer read them, wherever the sentence is written. `none` for any other sentence. -/
partial def splitSentence? (stx : Syntax) : Option (Array Syntax × Array Syntax) :=
  if productionKinds.contains stx.getKind then
    (splitSentence? stx[0]).map fun (pieces, joins) => (pieces.map (stx.setArg 0 ·), joins)
  else if let some (_, held, hold) := splitFramers.find? (·.1 == stx.getKind) then do
    let (pieces, joins) ← splitSentence? (← held stx)
    return (pieces.modify 0 (hold stx), joins)
  else if stx.getKind == ``letSentence then
    (splitLetGroups stx).map fun (first, more) => (#[first] ++ more, oddArgs stx[1][0][0])
  else if stx.getKind == ``supposeSentence then
    (splitSuppositions stx).map fun (first, more) => (#[first] ++ more, oddArgs stx[2][0])
  else none

/-- Whether `stx` is itself read as several sentences (`splitSentence?`), not through a frame that
holds it (`splitFramers`): the validator walks a frame once and the sentence it holds as pieces. -/
def splitsItself (stx : Syntax) : Bool :=
  (splitSentence? stx).isSome && !splitFramers.any (·.1 == stx.getKind)

/-- The sentences `stx` is read as (`splitSentence?`): its pieces, or itself. -/
def sentencePieces (stx : Syntax) : Array Syntax :=
  ((splitSentence? stx).map (·.1)).getD #[stx]

/-- The formula of a `Suppose` of one supposition, as messages and single-supposition readers
want it; the first, of several. -/
def supposedFormulaOf (stx : Syntax) : Syntax :=
  ((supposedItemsOf stx)[0]?.map (·.1)).getD .missing

/-- The naming clause of a `Suppose` of one supposition (an optional node); the first's, of
several. -/
def supposedNamingOf (stx : Syntax) : Syntax :=
  ((supposedItemsOf stx)[0]?.map (·.2)).getD mkNullNode

/-- The name `, and call this h` gives a supposition's hypothesis, or `this`, the clause's word
not checked. -/
def suppositionName' (naming : Syntax) : MetaM Name :=
  match naming.getOptional? with
  | some clause => namedHypothesis clause[4]
  | none => return `this

/-- The name `, and call this h` gives a supposition's hypothesis, or `this`. -/
def suppositionName (naming : Syntax) : MetaM Name := do
  if let some clause := naming.getOptional? then checkNamingWord clause
  suppositionName' naming

/-- The variable and set of a supposition `v ∈ S` whose `v` is not yet in scope, as Axler's
"suppose v ∈ null T", which `Suppose` refuses: `Let v ∈ S` introduces `v`. -/
def newElement? (p : Syntax) : TacticM (Option (Ident × Term)) := withMainContext do
  unless p.getKind == `«term_∈_» && p[0].isIdent do return none
  if ((← getLCtx).findFromUserName? p[0].getId).isSome then return none
  return some (⟨p[0]⟩, ⟨p[2]⟩)

/-- What is reported of `Suppose v ∈ S` for a `v` not in scope: write `Let v ∈ S`. -/
def freshSupposition (v set : Syntax) (source : String) : MessageData :=
  let written := (sourceText source set).trimAscii.toString
  m!"`{v.getId}` is not in scope, and `Suppose` introduces only a hypothesis, never a variable: \
    write `Let {v.getId} ∈ {written}`"

/-- Suppose condition `a` of the goal's conditions (`Conditions.conditionsOf?`), beginning the
implication from it, its conclusion the condition the text later names; `so?`, a claim `, so p` the
supposition gives. The one supposition of a condition, however the text writes it: `Suppose (a)
holds`, or the condition's formula, `First suppose n = 0`,
an "if and only if" being the two-condition case of the same move at the surface. -/
def supposeConditionAt (stx : Syntax) (a : Nat) (so? : Option Syntax) : TacticM Unit :=
    withMainContext do
  if let some (from_, _) ← Conditions.openImplication? then
    throwErrorAt stx m!"the text supposes a condition, but the implication from \
      ({Conditions.letter from_}) is not yet concluded"
  let goal ← getMainGoal
  let target ← goal.getType
  let some (_, conditions) ← Conditions.conditionsOf? target
    | throwErrorAt stx "the text supposes a labeled condition, but the goal is not that \
        conditions are equivalent"
  -- The implication's conclusion is the condition the text names, and until it does, no
  -- claim can close the implication's goal.
  let conclusion ← mkFreshExprMVar (mkSort Lean.Level.zero) .syntheticOpaque
  let implication ← mkArrow conditions[a]! conclusion
  let body ← mkFreshExprSyntheticOpaqueMVar implication
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow implication target)
  goal.assign (mkAppN (mkConst ``Rule.note) #[implication, target, body, rest])
  let (_, inner) ← body.mvarId!.intro `this
  let (_, outer) ← rest.mvarId!.intro `this
  outer.setTag (Conditions.resumeTag a)
  replaceMainGoal [inner, outer]
  -- `, so p` means what it means after any claim: `p` follows from the latest fact, here the
  -- supposition (abstract-syntax.md §5); a restatement is written `that is`.
  if let some so := so? then elabClaimChain stx so .latest

/-- The condition of the main goal's conditions that `p` states, if the goal states conditions
(`Conditions.conditionsOf?`) and `p` is one of them, up to definitional equality: its index.
Leaves no trace. -/
def conditionOfFormula? (p : Syntax) : TacticM (Option Nat) := withMainContext do
  let some (_, conditions) ← Conditions.conditionsOf? (← getMainTarget) | return none
  let saved ← saveState
  try
    let supposed ← Term.withoutErrToSorry <| elabProposition p
    for c in conditions, i in [0:conditions.size] do
      if ← withNewMCtxDepth (isDefEq supposed c) then return some i
    return none
  catch _ => return none
  finally saved.restore

/-- Suppose `p`, named by `naming`, as one supposition of the `Suppose` sentence `stx`
(`elabSuppose`), `one` if it is the sentence's only one, `cited` and `justification?` its
citations and justification. -/
def supposeOne (stx : Syntax) (p : Term) (naming : Syntax) (one : Bool) (cited : Array Syntax)
    (justification? : Option Syntax) : TacticM Unit := withMainContext do
  let name ← suppositionName naming
  if p.raw.isIdent && p.raw.getId == `not then
    if let some clause := naming.getOptional? then
      throwErrorAt clause "`Suppose not` supposes the goal false, a supposition for a \
        contradiction, which names nothing: write `Suppose for a contradiction that p`, and cite \
        the supposition as `this`"
    unless one do
      throwErrorAt p "`Suppose not` supposes the goal false, alone: write it as a sentence of its \
        own"
    supposeContrary none
  else if let some (x, set) ← newElement? p then
    throwErrorAt stx (freshSupposition x set (← getFileMap).source)
  else if let some a ← (if one && naming.getOptional?.isNone then conditionOfFormula? p
      else pure none) then
    -- A condition of conditions the goal states equivalent, written as its formula.
    supposeConditionAt stx a none
  else if ← introducesPremise p then supposeThat p name
  else
    unless one do
      throwErrorAt p m!"the goal is not \"if p, then …\" for this supposition p, so it supposes a \
        case, and a case supposes one proposition: write `Now suppose p` as a sentence of its own"
    -- A case says so: a plain `Suppose p` read as a case
    -- would silently keep `p` for the rest of the proof where the text meant a hypothetical
    -- argument.
    unless marksCase stx do
      -- Reported, and read as the case, so that the rest of the proof still checks.
      assertionFails stx m!"the goal is not \"if p, then …\" for this supposition p, so it \
        supposes a case, and a case says so: write `Now suppose p`, the other case settled by \
        what precedes; for an argument from p toward a claim, write `We claim that p → q`"
    supposeCase stx p cited justification? name

@[tactic supposeSentence] def elabSuppose : Tactic := fun stx => withMainContext do
  let items := supposedItemsOf stx
  let cited ← usingCited stx[4]
  let justification? := justificationTerm stx[5]
  if items.size > 1 && (!cited.isEmpty || justification?.isSome) then
    throwErrorAt stx "only a case's supposition is justified, and a case supposes one \
      proposition: suppose each in a sentence of its own"
  for (p, naming) in items do
    supposeOne stx ⟨p⟩ naming (items.size == 1) cited justification?
  -- `, and the desired result holds for …`, read where the supposition is made.
  if let some clause := stx[3].getOptional? then checkInductionClause clause

/-- The sentence `sentence`, whose fact is then also called `name`, as `(2.29) S` and `(hlen) S`
name it: `Rule.note` of the fact. -/
def nameFact (labelStx sentence : Syntax) (name : Name) : TacticM Unit := do
  -- `this`, `ih` and `ihx` are ArtaReader's names inside justifications (`ArtaReader.Hygiene`).
  withMainContext (Hygiene.checkChosenName labelStx name)
  let open_ := (← getUnsolvedGoals).length
  evalTactic sentence
  -- A block the sentence opens is named so too, as `As in (A)` names it.
  Blocks.labelBlock sentence name
  -- The label names the fact the sentence leaves for the rest of its goal's proof. A sentence
  -- that closes its goal leaves none, and the label would name a fact of the next goal; one
  -- that opens goals, as a supposition of a condition does, leaves its fact in the first.
  if (← getUnsolvedGoals).length < open_ then
    throwErrorAt labelStx m!"a label names the fact its sentence leaves, but this sentence \
      closes its goal, so no later sentence could cite ({name.toString (escape := false)})"
  withMainContext do
    let goal ← getMainGoal
    let some fact := (← getLCtx).lastDecl
      | throwErrorAt labelStx "the labeled sentence leaves no fact"
    -- A value, as `Let m : ℕ` introduces, is named by its sentence, never by a label.
    unless ← isProp fact.type do
      throwErrorAt labelStx m!"a label names a fact, but this sentence introduces a value, \
        {fact.userName}, which the sentence itself names: write it without the label, \
        `{(← PrettyPrinter.ppCategory `arta_sentence sentence).pretty.trimAscii}`"
    -- The fact keeps its name `this`, and is also the label's: `Rule.note` of it.
    let target ← goal.getType
    let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow fact.type target)
    goal.assign (mkAppN (mkConst ``Rule.note) #[fact.type, target, fact.toExpr, rest])
    let (_, named) ← rest.mvarId!.intro name
    replaceMainGoal [named]

/-- `S, and call this h` for a form that names the fact it leaves as a claim's ending does
(`namingSlot?`), `First suppose p, and call this h`: `S`, its fact then also called `h`
(`nameFact`). Whether `stx` names its fact so. -/
def elabNamedSentence (stx : Syntax) : TacticM Bool := do
  let some (clause, stripped) := namedSentence? stx | return false
  checkNamingWord clause
  let (bare, consequences) := splitChoiceConsequences stripped
  nameFact clause bare (← namedHypothesis clause[4])
  elabConsequences consequences.toList
  return true

/--
`Suppose for a contradiction that p`: argue by contradiction. For a goal `¬ P` the
supposition must be `P`; otherwise it must be the goal's negation, argued classically.
The goal becomes `False`. The supposition is `this`; `, and call this h` also calls it `h`.
`Suppose, for a contradiction, that p` has the same reading.
-/
syntax (name := supposeContradiction)
  (atomic(&"Suppose" "," lookahead("for" &"a" &"contradiction" "," &"that")) <|> supposeVerb)
  " for" &"a" &"contradiction" (",")? (ppSpace &"that")? supposedFormula
  (atomic(namingClause))? : arta_supposition

@[tactic supposeContradiction] def elabSupposeContradiction : Tactic := fun stx => do
  unless ← elabNamedSentence stx do supposeContrary (some ⟨stx[6]⟩)

/-- How a sentence without loss of generality begins. -/
syntax wlogLead := (&"Without" <|> &"without") &"loss" &"of" &"generality" (",")? &"suppose"

/--
`Without loss of generality, suppose p := j`: continue under the hypothesis `this : p`, where `j` justifies the reduction, typically "the other case
follows by symmetry". The reduction's goal has `this : ¬ p` and `symmetry`, the statement
being proved generalized over the context and assuming `p`. Uses Mathlib's `wlog`.
-/
syntax (name := wlogSentence) (priority := high) wlogLead (ppSpace &"that")? formula (citation)?
  (justification)? : arta_supposition

/-- `Without loss of generality, suppose p := j`, the reduction's proof meeting `also` (the reasons
before the sentence, `elabWlogMove`) and using each of `cited`, what they cite. -/
def wlogWith (stx : Syntax) (also : Assertion := fun _ => pure ()) (cited : Array Syntax := #[]) :
    TacticM Unit := withMainContext do
  let supposition := sourceText (← getFileMap).source stx[2]
  let some wlog ← parseTactic s!"wlog this : {supposition} with symmetry"
    | throwError "`Without loss of generality` uses Mathlib's `wlog`; import Mathlib"
  let before := (← getLCtx).foldl (fun ids d => ids.push d.fvarId) #[]
  evalTactic wlog
  let reduction :: main ← getGoals | throwError "`wlog` produced no reduction goal"
  -- `wlog` reverts the context and binds it again: a strong induction's hypothesis is still the
  -- record's (`ArtaReader.Hygiene`).
  for g in reduction :: main do g.withContext (Hygiene.carryStrong before)
  let proof ← reduction.withContext do
    -- What the sentence's reasons cite is cited by the reduction's proof, as its own `using`
    -- is: inside `wlog`'s reduction, whose context `wlog` binds again.
    let proof ← discharge stx (← reduction.getType) ((← usingCited stx[3]) ++ cited)
      (justificationTerm stx[4]) ((← lineIndent stx) + 2) (requirement := meets also)
    unless proof.hasSorry do also proof
    pure proof
  reduction.assign proof
  -- `Rule.withoutLoss` marks the branch that continues under the supposition, `this`,
  -- recording it, so that the proof term shows where the rest of the text continues.
  let mainGoal :: others := main | throwError "`wlog` produced no goal under the supposition"
  let inner ← mainGoal.withContext do
    let some this := (← getLCtx).findFromUserName? `this
      | throwError "`wlog` introduced no supposition"
    let target ← mainGoal.getType
    let inner ← mkFreshExprSyntheticOpaqueMVar target
    mainGoal.assign (mkAppN (mkConst ``Rule.withoutLoss) #[this.type, target, inner])
    pure inner
  setGoals (inner.mvarId! :: others)

@[tactic wlogSentence] def elabWlog : Tactic := fun stx => wlogWith stx

/-- `Without loss of generality, suppose p := j` after reasons (`By symmetry and h, without loss
of generality, suppose p`, `Thus, without loss of generality, …`): the reduction's proof meets
them, each word checked of it, what they cite used by it. A reason presented as known is not read:
Mathlib's `wlog` reverts the context, and the reason with it. -/
@[arta_move_elab wlogSentence] def elabWlogMove : MoveElab := fun move reasons =>
    withMainContext do
  let stx := reasons.sentence
  if reasons.known?.isSome || reasons.proof?.isSome then
    throwErrorAt stx "a reason presented as known before `Without loss of generality` is not \
      read: Mathlib's `wlog` reverts the context, and the reason with it; state it as a fact \
      first"
  let fact? ← lastFact
  let recent ← recentFacts
  let cited ← reasons.resolvedCited
  wlogWith move (cited := cited) fun proof => do
    checkWords reasons.words fact? recent (!cited.isEmpty) (← inferType proof) proof cited

/-- Where a case of a list of cases ends: before its first word `and` outside brackets, or else
where the input ends. No word is reserved, so a formula ends at `and` only here, as a list of
cases is written. -/
partial def andEnd (c : Parser.ParserContext) (s : Parser.ParserState) : String.Pos.Raw :=
  go (Parser.whitespace c s) 0 100000
where
  /-- From the token at `s.pos`, inside `depth` brackets, at most `fuel` tokens more. -/
  go (s : Parser.ParserState) (depth : Nat) : Nat → String.Pos.Raw
    | 0 => c.endPos
    | fuel + 1 =>
      if s.hasError || c.atEnd s.pos then c.endPos else
      let start := s.pos
      let read := Parser.tokenFn [] c s
      if read.hasError then c.endPos else
      let token := read.stxStack.back
      let text := Layout.tokenText token
      if depth == 0 && token.isIdent && text == "and" then start else
      let depth := if ["(", "[", "{", "⟨", "⦃"].contains text then depth + 1
        else if [")", "]", "}", "⟩", "⦄"].contains text then depth - 1 else depth
      go read.popSyntax depth fuel

/-- `p`, read only to the first word `and` outside brackets (`andEnd`). -/
def beforeAndFn (p : Parser.Parser) : Parser.ParserFn := fun c s =>
  let stop := andEnd c s
  if h : stop ≤ c.inputString.rawEndPos then p.fn (c.setEndPos stop h) s else p.fn c s

/-- `p`, bounded before a word `and` (`beforeAndFn`). -/
def beforeAnd (p : Parser.Parser) : Parser.Parser := { p with fn := beforeAndFn p }

/-- `beforeAnd p` prints as `p` does. -/
@[combinator_formatter beforeAnd] def beforeAnd.formatter (p : PrettyPrinter.Formatter) :
    PrettyPrinter.Formatter := p

/-- `beforeAnd p` parenthesizes as `p` does. -/
@[combinator_parenthesizer beforeAnd] def beforeAnd.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- A case of a list of cases: a formula, ending at a comma or at the word `and`. -/
@[run_parser_attribute_hooks] def caseItem : Parser.Parser := beforeAnd formula

/-- The variables an induction generalizes first, `, for every y and z` (also `, for every x,
y, and z`): each case introduces them again under their names, and each induction hypothesis
holds for every value of them. -/
syntax inductionGeneralizing := ", " &"for" &"every" Binders.binders

/-- A further value an induction by a principle is on, after the first: `, y`, `, and y`, or
`and y`. The comma's alternative never reads `, for every`, the induction's generalizing. -/
syntax inductionTarget := atomic(", " notFollowedBy(&"for" &"every") (&"and")? caseItem) <|>
  (&"and" caseItem)

/-- Check the annotations before the induction changes its context, in the context of the goal
it inducts in (the tactic's `withMainContext`), where a variable a proof's `Let` introduced is in
scope as a preamble's is. -/
def checkGeneralizing (stx : Syntax) : TermElabM Unit := do
  if let some clause := stx.getOptional? then checkGeneralizedBindingSource clause[3]

/-- The names an `inductionGeneralizing` gives, in order. -/
def generalizedNames (stx : Syntax) : Array Ident :=
  if stx.getNumArgs == 0 then #[] else
  let node := stx[0]
  Binders.namesOf (Binders.groupsOf node[3])

/--
`We use strong induction on n`: strong induction on the natural number `n`, induction along
`<`. The goal becomes the case `n`, with the induction hypothesis `ih`, that the result holds
for all smaller values. For an expression such as `dim V`, `hn : dim V = n` names its value,
and the result is generalized over the last variable the expression mentions and all that
depends on it, as "induction on dim V" concerns all vector spaces of smaller dimension. There
are no constructor cases: the text splits the cases itself, as Axler does with `If n = 1, then
the desired result holds` and `Now suppose n > 1, and the desired result holds for all smaller
values of n` (or `for n - 1`, a smaller value the hypothesis includes). `, for every y`
generalizes `y` too. `We use strong induction on m = l.length` names the value `m`, and its
equation `hm`, as "We will use induction on m, the length of the list" does.
-/
syntax (name := strongInductionSentence) (priority := high)
  (&"We" <|> &"we") &"use" &"strong" &"induction" &"on" formula (inductionGeneralizing)? : arta_induction

/--
`We use induction on x`: structural induction on `x`, a variable of an inductive type or a
derivation of an inductive relation, ℕ included, by the eliminator Lean uses for its type
(for ℕ, `Nat.recAux`, whose rules are `0` and `n + 1`). The proof goes on with a `Case` for each
rule, whose induction hypotheses are named after the rule's fields, `ihm` for `m`. A proof that
needs every smaller value says `We use strong induction on n`. `, for every y and z`
generalizes `y` and `z` first, so that each hypothesis holds for every value of them. `using
P` inducts by the principle `P` instead of the type's own, as `We use induction on h using
Submodule.span_induction`, whose rules are `P`'s. A principle may take several values, as a
definition's functional induction takes each argument the definition recurses on: the text names
them all, in the principle's order, `We use induction on path, binds, next and inner using
Plan.path.induct`, each a variable; a hypothesis of such a principle is for no single field, and
is `ih`. A principle's parameters before its motive, as the arguments a definition's recursion
keeps fixed, `Γ` in `f.induct : ∀ Γ motive, … → ∀ p φ, motive p φ`, are not named: they are the
arguments of the goal's call of the definition at the values, `f Γ p φ`, or else what the values'
types make them, and an induction whose goal gives neither is refused.
-/
syntax (name := inductionSentence) (priority := high)
  (&"We" <|> &"we") &"use" &"induction" &"on" caseItem (inductionTarget)* (" using " ident)?
    (inductionGeneralizing)? : arta_induction

/-- A further value an `inductionTarget` names, after the words before it, and those words. -/
def inductionTargetParts (t : Syntax) : Array Syntax × Syntax :=
  let parts := if t.getNumArgs == 1 && t[0].getKind == groupKind then t[0].getArgs else t.getArgs
  (parts.pop, parts.back!)

/-- The further values an `inductionSentence` names, after the first. -/
def furtherTargetsOf (stx : Syntax) : Array Syntax :=
  stx[5].getArgs.map (inductionTargetParts · |>.2)

/-- The name a text gives the value of the expression it inducts on, as `m` in `We use strong
induction on m = l.length`, and the expression. An equation is no number, so its left side is always
such a name, bound by the sentence (`refuseBoundNames`). -/
def namedInducted? (stx : Syntax) : Option (Syntax × Syntax) := do
  guard <| stx.isOfKind ``«term_=_»
  -- The name of a standing definition stands in a node of its own (`ArtaReader.IdentSlot`).
  let name := if stx[0].isOfKind IdentSlot.fixedNameKind then stx[0][0] else stx[0]
  guard name.isIdent
  return (name, stx[2])

/-- The name an expression's value gets where the text gives it none (`Names.forValue?`), so that it hides none of
the statement's, as the length `n` of a vector would be; where each letter has a meaning, one no source can write. -/
def freshValueName : MetaM Name := do
  let some name ← Names.forValue? (← Names.scopeHere) | Hygiene.internalName `n
  return name

/-- `goal` without the second copy of a fact that an induction generalizing what mentions
`targets` would generalize twice: a fact called `this` whose statement another fact the text
named also states, as a label names the fact its sentence leaves (`(hx) Suppose p`). The
induction hypothesis then takes the fact once, by the text's name for it. -/
def withoutDuplicateFacts (goal : MVarId) (targets : Array FVarId) : MetaM MVarId :=
    goal.withContext do
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut goal := goal
  for d in decls do
    unless d.userName == `this do continue
    let type ← instantiateMVars d.type
    unless type.hasAnyFVar targets.contains && (← isProp type) do continue
    let named ← decls.anyM fun e => do
      return e.fvarId != d.fvarId && e.userName != `this && !e.userName.hasMacroScopes &&
        (← instantiateMVars e.type) == type
    if named then
      if let some cleared ← observing? (goal.clear d.fvarId) then goal := cleared
  return goal

/-- What an induction on `value`, generalizing `generalized`, generalizes facts about: the
variables `value` mentions and its type's, and those generalized. -/
def inductionTargets (value : Expr) (generalized : Array Ident) : TermElabM (Array FVarId) := do
  let lctx ← getLCtx
  let named := generalized.filterMap fun x => (lctx.findFromUserName? x.getId).map (·.fvarId)
  let mentioned := (collectFVars (collectFVars {} value) (← instantiateMVars (← inferType value))).fvarIds
  return mentioned ++ named

/-- Strong induction on `e`, a natural number: `Rule.induction`, its step marked
`Rule.inductionStep e`. `m = e` names the value `m`, and its equation `hm`; otherwise
`freshValueName` names an expression's value, and its equation has that name after `h`. -/
def induceStrongly (e : Term) (generalized : Array Ident := #[]) : TacticM Unit :=
    withMainContext do
  let (named?, e) : Option Name × Term := match namedInducted? e with
    | some (name, rhs) => (some name.getId, ⟨rhs⟩)
    | none => (none, e)
  -- The value's name, chosen once, where the text gives none.
  let valueName ← named?.elim freshValueName pure
  let equation := Name.mkSimple ("h" ++ valueName.eraseMacroScopes.toString)
  let value ← instantiateMVars (← classically (elabTerm e (some (mkConst ``Nat))))
  replaceMainGoal [← withoutDuplicateFacts (← getMainGoal) (← inductionTargets value generalized)]
  -- The step stays open for the text. It binds the value and the hypothesis under their names, so that whatever
  -- reads the proof term finds the names there.
  let induct (n : Ident) (generalized : Array Ident) : TacticM Unit := do
    let (value, ih) := (mkIdent n.getId, mkIdent `ih)
    if generalized.isEmpty then
      evalTactic (← `(tactic| induction $n:ident using Arta.Rule.induction with | step $value $ih => ?_))
    else
      evalTactic (← `(tactic| induction $n:ident using Arta.Rule.induction
        generalizing $generalized* with | step $value $ih => ?_))
  if value.isFVar && named?.isNone then
    induct ⟨e.raw⟩ generalized
  else
    -- The last variable the expression mentions, which is not an instance or a proof.
    let lctx ← getLCtx
    let mut last? : Option LocalDecl := none
    for id in (collectFVars {} value).fvarIds do
      let decl := lctx.get! id
      if decl.isImplementationDetail || decl.userName.hasMacroScopes then continue
      if (← isProp decl.type) || (← isClass? decl.type).isSome then continue
      if last?.all (·.index < decl.index) then last? := some decl
    let n := mkIdent valueName
    let hn := mkIdent (← Hygiene.generatedName equation)
    evalTactic (← `(tactic| obtain ⟨$n:ident, $hn:ident⟩ : ∃ n, $e = n := ⟨_, rfl⟩))
    let inferred := (last?.map (mkIdent ·.userName)).toArray
    induct n (inferred ++ generalized.filter fun x => !inferred.any (·.getId == x.getId))
  -- Mark where the text continues, recording what the induction is on, as the text says it.
  let goal ← getMainGoal
  goal.withContext do
    let inducted ← if value.isFVar && named?.isNone then classically (elabTerm e (some (mkConst ``Nat))) else do
      let some hn ← Hygiene.findGenerated? equation
        | throwError "the induction lost `{equation}`"
      let some (_, lhs, _) := (← instantiateMVars hn.type).eq? | throwError "`hn` is not an equation"
      pure lhs
    let target ← goal.getType
    let inner ← mkFreshExprSyntheticOpaqueMVar target
    goal.assign (mkAppN (mkConst ``Rule.inductionStep) #[inducted, target, inner])
    -- The hypothesis, by which a supposition's clause finds the induction.
    if let some ih := (← getLCtx).findFromUserName? `ih then
      strongInductions.modify (·.push (ih.fvarId, inducted))
      -- The record's (`ArtaReader.Hygiene`), where the induction began, for messages.
      Hygiene.recordStrong ih.fvarId (← Hygiene.siteOf (← getRef) e) inducted
    replaceMainGoal [inner.mvarId!]

@[tactic strongInductionSentence] def elabStrongInduction : Tactic := fun stx => do
  withMainContext <| checkGeneralizing stx[6]
  induceStrongly ⟨stx[5]⟩ (generalizedNames stx[6])

/-- What the elaborator knows of each case an induction leaves open, by the case's goal: the
rule's index and the rule, in the case's context. Only the elaborator reads it; the validator
reads the rules from the proof term. -/
initialize openCases : ProofLocal (Std.HashMap MVarId (Nat × Cases.Alt)) ← ProofLocal.register {}

/-- `goal`, `replaced` rewritten to `replacement` by `eq` as `simp only [eq]` rewrites it,
through congruence, and nothing else computed: in its target and in each hypothesis that
mentions it, which is restated under its name. Where `replaced` is an instance's subject, as
`p` of `Decidable p` in `if p then …`, no motive is well-typed, and the instance is cast. -/
def rewriteBySimp (goal : MVarId) (replaced eq : Expr) : MetaM (Option MVarId) :=
  goal.withContext do
    let mentioning ← (← getLCtx).foldlM (init := #[]) fun found d => do
      if d.isImplementationDetail || eq.containsFVar d.fvarId then return found
      return if (← kabstract (← instantiateMVars d.type) replaced).hasLooseBVars
        then found.push d.fvarId else found
    let theorems ← ({} : SimpTheorems).add (.other `substitution) #[] eq
    let config : Simp.Config := {
      zeta := false, beta := false, eta := false, etaStruct := .none, iota := false
      proj := false, dsimp := false, zetaUnused := false, zetaHave := false
      implicitDefEqProofs := false }
    let ctx ← Simp.mkContext (config := config) (simpTheorems := #[theorems])
      (congrTheorems := ← getSimpCongrTheorems)
    let (result?, _) ← simpGoal goal ctx #[] (fvarIdsToSimp := mentioning)
    return match result? with
      | some (_, rewritten) => if rewritten == goal then none else some rewritten
      | none => none

/-- `goal`, `replaced` rewritten to `replacement` by `eq` in its target and in each hypothesis
that mentions it, the hypotheses reverted and introduced again under their names, through the
motive that abstracts `replaced`. -/
def rewriteByMotive (goal : MVarId) (replaced replacement eq : Expr) : MetaM MVarId :=
  goal.withContext do
    let mentioning ← (← getLCtx).foldlM (init := #[]) fun found d => do
      if d.isImplementationDetail || eq.containsFVar d.fvarId then return found
      return if (← kabstract (← instantiateMVars d.type) replaced).hasLooseBVars
        then found.push d.fvarId else found
    let (reverted, goal) ← goal.revert mentioning (preserveOrder := true)
    goal.withContext do
      let abstracted ← kabstract (← instantiateMVars (← goal.getType)) replaced
      unless abstracted.hasLooseBVars do
        throwError "{replaced} occurs neither in the goal nor in a hypothesis"
      let motive := mkLambda `x .default (← inferType replaced) abstracted
      unless ← isTypeCorrect motive do
        throwError "replacing {replaced} by {replacement} leaves a statement that is not \
          well-typed:{indentExpr motive}"
      let rewritten ← mkFreshExprSyntheticOpaqueMVar (abstracted.instantiate1 replacement)
      goal.assign (← mkEqMPR (← mkCongrArg motive eq) rewritten)
      return (← rewritten.mvarId!.introNP reverted.size).2

/-- `goal`, `replaced` rewritten to `replacement` by `eq` in its target and in each hypothesis
that mentions it, the hypotheses reverted and introduced again under their names; or, where no
motive is well-typed, as `simp` rewrites (`rewriteBySimp`). -/
def rewriteEverywhere (goal : MVarId) (replaced replacement eq : Expr) : MetaM MVarId := do
  let saved ← saveState
  try rewriteByMotive goal replaced replacement eq
  catch e =>
    -- The motive's failure comes after the hypotheses are reverted, the goal assigned.
    saved.restore
    match ← observing? (rewriteBySimp goal replaced eq) with
    | some (some rewritten) => return rewritten
    | _ => throw e

/-- `e` with each discriminant of a `match` that is `value` abstracted, as the loose bound
variable that a binder around `e` would bind. -/
partial def abstractDiscriminants (e value : Expr) : MetaM Expr :=
  visit e 0
where
  /-- `e`, under `offset` binders. -/
  visit (e : Expr) (offset : Nat) : MetaM Expr := do
    match e with
    | .app .. =>
      let fn := e.getAppFn
      let info? ← match fn.constName? with
        | some name => getMatcherInfo? name
        | none => pure none
      let args ← e.getAppArgs.mapIdxM fun i arg => do
        if let some info := info? then
          -- Before the split, a discriminant is rewritten only where it is visibly the
          -- expression, by reducible unfolding: unfolding here reaches Lean's smart unfolding
          -- of a nested dependent match, which panics on it (Typing). A discriminant equal to
          -- it only by definition is reduced in each case instead (`reduceMatchBy`).
          -- The pure conditions first: a `(← …)` in the condition would run before them,
          -- comparing a discriminant under a binder, with loose bound variables.
          if info.numParams + 1 ≤ i && i < info.numParams + 1 + info.numDiscrs &&
              !arg.hasLooseBVars && arg.toHeadIndex == value.toHeadIndex &&
              arg.headNumArgs == value.headNumArgs then
            if ← withReducible (isDefEq arg value) then return mkBVar offset
        visit arg offset
      return mkAppN (← visit fn offset) args
    | .lam n t b bi => return .lam n (← visit t offset) (← visit b (offset + 1)) bi
    | .forallE n t b bi => return .forallE n (← visit t offset) (← visit b (offset + 1)) bi
    | .letE n t v b nondep =>
      return .letE n (← visit t offset) (← visit v offset) (← visit b (offset + 1)) nondep
    | .mdata d b => return .mdata d (← visit b offset)
    | .proj s i b => return .proj s i (← visit b offset)
    | e => return e

/-- `goal` in a case of the expression `value`, whose value there is `x` by `eq : value = x`:
each hypothesis that mentions it restated about `x`, and in the goal each `match` on it, so
that the goal reads as the text states it and its matches reduce with the case's value. -/
def rewriteCase (goal : MVarId) (value x eq : Expr) : MetaM MVarId := goal.withContext do
  let type ← inferType value
  let mut goal := goal
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet || eq.containsFVar d.fvarId then continue
    let abstracted ← kabstract (← instantiateMVars d.type) value
    unless abstracted.hasLooseBVars do continue
    let motive := mkLambda `y .default type abstracted
    unless ← isTypeCorrect motive do continue
    -- Restated last, after the equation its proof uses; the old statement goes, unless
    -- something depends on it.
    let proof ← mkEqMP (← mkCongrArg motive eq) d.toExpr
    -- A fact named `this` keeps the name for the case's equation, which a text means by it;
    -- restated, it is cited by its statement.
    let name ← if d.userName == `this then mkFreshUserName `this else pure d.userName
    -- A hypothesis the goal or another depends on, as `.found hn` on `hn`, cannot be replaced,
    -- and stays as it is, not shadowed by a restatement.
    let saved ← saveState
    let (_, restated) ← (← goal.assert name (abstracted.instantiate1 x) proof).intro1P
    match ← observing? (restated.clear d.fvarId) with
    | some cleared => goal := cleared
    | none => saved.restore
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let abstracted ← abstractDiscriminants target value
    unless abstracted.hasLooseBVars do return goal
    let motive := mkLambda `y .default type abstracted
    -- A match that names its discriminant's equation, `match h : e with`, has alternatives
    -- typed by `e` itself, and no rewrite of `e` is well-typed; each case reduces it by the
    -- match's congruence equations once the case's value is known (`reduceMatchesByCase`).
    unless ← isTypeCorrect motive do return goal
    goal.replaceTargetEq (abstracted.instantiate1 x) (← mkCongrArg motive eq)

/-- `e` with each `if` whose condition's decision computes reduced to its branch, as `if true =
true then a else b` to `a` once a case has made the condition a constructor's: definitionally,
the decision itself unfolding to `isTrue` or `isFalse`. -/
def reduceDecidedIfs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let isIte := e.isAppOfArity ``ite 5
    unless isIte || e.isAppOfArity ``dite 5 do return .continue
    let args := e.getAppArgs
    let decision ← whnfD args[2]!
    if decision.isAppOfArity ``Decidable.isTrue 2 then
      return .visit (if isIte then args[3]! else mkApp args[3]! decision.appArg!)
    if decision.isAppOfArity ``Decidable.isFalse 2 then
      return .visit (if isIte then args[4]! else mkApp args[4]! decision.appArg!)
    return .continue)

/-- `goal` with each `match` on a constructor in its statements reduced, as Lean's `split`
reduces it: definitionally, so that the proof records nothing. -/
def reduceMatches (goal : MVarId) : MetaM MVarId := goal.withContext do
  let ctx ← Simp.mkContext (config := { zeta := false, zetaDelta := false, decide := false })
    (simpTheorems := #[]) (congrTheorems := {})
  let reduce (e : Expr) : MetaM Expr := do
    let e ← reduceDecidedIfs (← instantiateMVars e)
    return (← dsimp e ctx).1
  let mut goal := goal
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let type ← instantiateMVars d.type
    let reduced ← reduce type
    if reduced != type then goal ← goal.replaceLocalDeclDefEq d.fvarId reduced
  let target ← instantiateMVars (← goal.getType)
  let reduced ← reduce target
  if reduced == target then return goal
  -- The goal restated with no type hint, which the proof would record: the statements are
  -- definitionally equal.
  let restated ← mkFreshExprSyntheticOpaqueMVar reduced (← goal.getTag)
  goal.assign restated
  return restated.mvarId!

/-- The applications of matchers in `e` that mention no variable bound inside `e`, outermost
first. -/
partial def matcherApplications (env : Environment) (e : Expr) : Array Expr :=
  visit e #[]
where
  visit (e : Expr) (found : Array Expr) : Array Expr :=
    match e with
    | .app .. =>
      let found := if !e.hasLooseBVars && e.getAppFn.constName?.any (isMatcherCore env)
        then found.push e else found
      e.getAppArgs.foldl (fun found arg => visit arg found) (visit e.getAppFn found)
    | .lam _ t b _ | .forallE _ t b _ => visit b (visit t found)
    | .letE _ t v b _ => visit b (visit v (visit t found))
    | .mdata _ b | .proj _ _ b => visit b found
    | _ => found

/-- `m`, a `match` one of whose discriminants is `value`, reduced in a case that knows
`eq : value = C a…`, with the proof that `m` equals what it reduces to: by the congruence
equation of the first alternative whose patterns hold, `value`'s by `eq` and each other
discriminant's as it is, and whose earlier alternatives' patterns visibly fail. The
alternative is given `eq` as the match's equation, where the match names it, `match h : value
with`: that match no rewrite of `value` reaches, its alternatives typed by `value` itself. -/
def reduceMatchBy (m value eq : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const name us := m.getAppFn | return none
  let some info ← getMatcherInfo? name | return none
  let args := m.getAppArgs
  if args.size < info.arity then return none
  let firstDiscriminant := info.numParams + 1
  let discriminants := args.extract firstDiscriminant (firstDiscriminant + info.numDiscrs)
  -- A discriminant is the case's expression if it applies the same function to arguments equal
  -- by definition, as `(p.map L).pivot` is `p.pivot` where `map` keeps the coefficients. The
  -- heads are compared first, so that no discriminant with another head is unfolded.
  let isValue (a : Expr) : MetaM Bool :=
    pure (a.toHeadIndex == value.toHeadIndex && a.headNumArgs == value.headNumArgs) <&&>
      isDefEq a value
  -- Another discriminant matches its pattern visibly, by reducible unfolding.
  let same (a b : Expr) : MetaM Bool := withReducible (isDefEq a b)
  unless ← discriminants.anyM isValue do return none
  -- A match whose alternatives do not mention the discriminant is rewritten by the case's
  -- equation, as the cases before the split rewrite it, leaving `match C a with …` for the
  -- reduction of matches on constructors: no equation of the match's own is needed. The
  -- congruence equations a match that names its discriminant's equation needs are added to the
  -- environment where first needed, and an auxiliary of theirs is not shared between modules
  -- that both add them, so they are used only where nothing else serves.
  let isValues ← discriminants.mapM isValue
  let abstracted := mkAppN m.getAppFn <| args.mapIdx fun i arg =>
    if firstDiscriminant ≤ i && (isValues[i - firstDiscriminant]?.getD false) then .bvar 0
    else arg
  let motive := mkLambda `y .default (← inferType value) abstracted
  if ← isTypeCorrect motive then
    let rewritten := (motive.beta #[(← whnfR (← inferType eq)).appArg!]).headBeta
    -- Only where the match's type does not change with its discriminant.
    if ← isDefEq (← inferType m) (← inferType rewritten) then
      -- `motive value` is `m` by definition, the discriminants being the value so.
      let proof ← mkExpectedTypeHint (← mkCongrArg motive eq) (← mkEq m rewritten)
      return some (rewritten, proof)
  for theorem_ in ← Match.genMatchCongrEqns name do
    let reduced? ← observing? do
      let congruence := mkAppN (mkConst theorem_ us) (args.extract 0 info.arity)
      let (premises, _, type) ← forallMetaTelescopeReducing (← inferType congruence)
      -- The patterns' equations first, which fix the pattern variables; then the earlier
      -- alternatives' failures.
      let mut failures := #[]
      for premise in premises do
        let premiseType ← instantiateMVars (← inferType premise)
        if let some (_, lhs, _) := premiseType.eq? then
          if ← isValue lhs then
            unless ← isDefEq premise eq do throwError "the pattern does not hold"
          else unless ← same premise (← mkEqRefl lhs) do throwError "the pattern does not hold"
        else if let some (_, lhs, _, _) := premiseType.heq? then
          if ← isValue lhs then
            unless ← isDefEq premise (← mkHEqOfEq eq) do throwError "the pattern does not hold"
          else unless ← same premise (← mkHEqRefl lhs) do throwError "the pattern does not hold"
        else if Simp.isEqnThmHypothesis premiseType then
          failures := failures.push premise
      for failure in failures do
        let failureType ← instantiateMVars (← inferType failure)
        let some proof ← Simp.dischargeEqnThmHypothesis? failureType
          | throwError "an earlier alternative may apply"
        unless ← isDefEq failure proof do throwError "an earlier alternative may apply"
      let some (lhsType, _, rhsType, rhs) := (← instantiateMVars type).heq?
        | throwError "not a congruence equation"
      unless ← isDefEq lhsType rhsType do throwError "the match's type changes"
      let mut proof ← mkEqOfHEq (← instantiateMVars (mkAppN congruence premises))
      let mut rhs := (← instantiateMVars rhs).headBeta
      for extra in args.extract info.arity args.size do
        proof ← mkCongrFun proof extra
        rhs := (mkApp rhs extra).headBeta
      if proof.hasExprMVar || rhs.hasExprMVar then throwError "a pattern variable is unknown"
      return (rhs, proof)
    if reduced?.isSome then return reduced?
  return none

/-- `goal` with the hypothesis `h` restated as `type` by `proof`, of `h`'s statement equal to
`type`, under its name. The new hypothesis comes after whatever its statement mentions, and the
old one goes where it can. The new statement's proof is marked `Rule.restated`, so that the
validator binds it again as the hypothesis it is. With the variables after the new hypothesis,
which restating it binds again under new ones, each to its new one: what a caller holds of them,
a case's disjunct or its lemmas, it renames so. -/
def restateHypothesis (goal : MVarId) (h : FVarId) (type proof : Expr) :
    MetaM (MVarId × FVarSubst) := goal.withContext do
  let decl ← h.getDecl
  let lctx ← getLCtx
  let after := (collectFVars {} type).fvarIds.foldl (init := decl) fun latest x =>
    match lctx.find? x with
    | some d => if d.index > latest.index then d else latest
    | none => latest
  let marked := mkApp2 (mkConst ``Rule.restated [← getLevel type]) type
    (← mkEqMP proof (mkFVar h))
  let result ← goal.assertAfter after.fvarId decl.userName type marked
  return ((← observing? (result.mvarId.clear h)).getD result.mvarId, result.subst)

/-- `e` with each `match` on `value` reduced in a case that knows `eq : value = C a…`
(`reduceMatchBy`), and the proof that `e` equals it; `none` if no match on `value` reduces.
-/
partial def reduceMatchesBy (e value eq : Expr) : MetaM (Option (Expr × Expr)) := do
  let rec loop (e : Expr) (proof? : Option Expr) (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
    let done := return proof?.map (e, ·)
    if fuel == 0 then return ← done
    for m in matcherApplications (← getEnv) e do
      let some (reduced, step) ← reduceMatchBy m value eq | continue
      let abstracted ← kabstract e m
      unless abstracted.hasLooseBVars do continue
      let motive := mkLambda `y .default (← inferType m) abstracted
      unless ← isTypeCorrect motive do continue
      let step ← mkCongrArg motive step
      let proof ← match proof? with
        | some proof => mkEqTrans proof step
        | none => pure step
      return ← loop (abstracted.instantiate1 reduced).headBeta (some proof) (fuel - 1)
    done
  loop (← instantiateMVars e) none 64

/-- `goal`, in a case that knows `this : value = C a…`, with each `match` on `value` in its
statements that no rewrite of `value` could reach reduced (`reduceMatchesBy`): a `match h :
value with`, whose alternatives take its equation. The case is of `value` or, for a nested
pattern, of a field of its value: in `Case some v` of `l[n]?`, then `Case 0` of `v`, `this`
is `l[n]? = some 0`. With whether any statement was reduced, which is by a proof, and the
variables the restatements bound again, each to its new one (`restateHypothesis`). -/
def reduceMatchesByCase (goal : MVarId) : MetaM (MVarId × Bool × FVarSubst) :=
    goal.withContext do
  let some equation := (← getLCtx).findDeclRev? fun d =>
      if d.userName == `this && (d.type.isEq) then some d else none
    | return (goal, false, {})
  let some (_, value, _) := (← instantiateMVars equation.type).eq? | return (goal, false, {})
  let original := goal
  let mut goal := goal
  let mut renamed : FVarSubst := {}
  -- Each statement restated on its own, one that cannot be left as it is: a hypothesis whose
  -- restatement would revert what cannot be reverted stays. Restating one binds again those
  -- after it, each read under its new variable.
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet || d.fvarId == equation.fvarId then continue
    let .fvar current := renamed.get d.fvarId | continue
    let restated? ← observing? (goal.withContext do
      let some (type, proof) ← reduceMatchesBy (← current.getType) (renamed.apply value)
          (renamed.get equation.fvarId) | failure
      restateHypothesis goal current type proof)
    if let some (restated, rebound) := restated? then
      goal := restated
      renamed := renamed.append rebound
  if let some restated ← observing? (goal.withContext do
      let some (target, proof) ← reduceMatchesBy (← goal.getType) (renamed.apply value)
          (renamed.get equation.fvarId) | failure
      goal.replaceTargetEq target proof) then
    goal := restated
  return (goal, goal != original, renamed)

/-- `goal`, a case whose statements were restated by proofs, with its text beginning after
them, at `Rule.reduced`. -/
def markReduced (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← goal.getType
  let rest ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
  goal.assign (mkApp2 (mkConst ``Rule.reduced) target rest)
  return rest.mvarId!

/-- A case analysis, induction, or inversion: the cases it left open, as it left them, so that
`In each case` knows which of them the text has given, and the variable they are the cases
of, if they are of one, which `In each case` defines in each case as the case's value. -/
structure Analysis where
  cases : Array MVarId
  value? : Option Name := none
  /-- Whether the analysis is an induction, whose cases' hypotheses `In … , S` cites. -/
  induction : Bool := false
  /-- The principle an induction applies, whose declared case names its headings use
  (`ArtaReader.CaseNames`). -/
  eliminator? : Option Name := none

/-- The analyses of the proofs in progress (`Analysis`). -/
initialize analyses : ProofLocal (Array Analysis) ← ProofLocal.register #[]

/-- Why a case analysis omitted a case: a statement in it that makes it impossible, or its
goal closing once its `if`s are reduced by its supposition, as `none = none`. -/
inductive Omission where
  | refuted (statement : Expr)
  | closed

/-- The cases a case analysis omitted, each its goal, the case, and why (`Omission`), for the
message when a text gives one of them. -/
initialize omittedCases : ProofLocal (Array (MVarId × Cases.Alt × Omission)) ← ProofLocal.register #[]

/-- Whether `value`'s type is an inductive family with an index that is not a variable, or
the same variable twice: Lean's `induction`, which a case analysis uses, cannot split it, and
its `cases` can, as an inversion does. -/
def hasFixedIndex (value : Expr) : MetaM Bool := do
  let type ← whnfD (← inferType value)
  let some (.inductInfo info) := (← getEnv).find? (type.getAppFn.constName?.getD .anonymous)
    | return false
  let indices := type.getAppArgs.extract info.numParams (info.numParams + info.numIndices)
  return indices.any (!·.isFVar) || indices.toList.eraseDups.length < indices.size

/-- The equations each case of an induction at fixed indices states of its indices, by their
names in the case, for its `Case` to unify once the case's fields are named. -/
initialize indexEquations : ProofLocal (Std.HashMap MVarId (Array Name × Option (Name × Array Name)))
  ← ProofLocal.register {}

/-- `goal` with `value`, a variable of an inductive family at indices not all distinct
variables, generalized: the goal stated for every value of the family at indices equal to
`value`'s, as `∀ k (v : Vec k), k = n + 1 → P v` for `v : Vec (n + 1)`, and introduced again,
`value` under its name, what depended on it after it, and each equation under a fresh name,
which are returned. -/
def generalizeIndices (goal : MVarId) (value : FVarId) :
    MetaM (MVarId × Array Name × Option (Name × Array Name)) :=
    goal.withContext do
  let decl ← value.getDecl
  let type ← whnfD (← instantiateMVars decl.type)
  let some family := type.getAppFn.constName?
    | throwError "{decl.userName} is not a value of an inductive family"
  let info ← getConstInfoInduct family
  let args := type.getAppArgs
  let params := args.extract 0 info.numParams
  let indices := args.extract info.numParams args.size
  -- The indices generalized: those that are not variables, and a variable already seen.
  let fixed := (List.range indices.size).toArray.filter fun i =>
    !indices[i]!.isFVar || (indices.extract 0 i).contains indices[i]!
  let indexTypes ← fixed.mapM fun i => inferType indices[i]!
  let indexNames ← fixed.mapM fun _ => mkFreshUserName `k
  let equationNames ← fixed.mapM fun _ => mkFreshUserName `index
  let (reverted, g) ← goal.revert #[value] (preserveOrder := true)
  -- What depended on the value, by name, read where it still is.
  let dependents ← (reverted.extract 1 reverted.size).mapM fun x => x.getUserName
  g.withContext do
  let .forallE _ _ body _ ← g.getType
    | throwError "the generalization lost {decl.userName}"
  -- Whether the statement is about the value at its own indices only, stated through the
  -- heterogeneous equality of the generalized value with it (`HEq`).
  let heterogeneous ← IO.mkRef false
  let generalized ← withLocalDecls (indexNames.zipWith (fun n t => (n, .default, fun _ => pure t))
      indexTypes) fun ks => do
    let newIndices := (fixed.zip ks).foldl (fun acc (i, k) => acc.set! i k) indices
    withLocalDeclD decl.userName (mkAppN type.getAppFn (params ++ newIndices)) fun v => do
      let equations ← (fixed.zip ks).mapM fun (i, k) => mkEq k indices[i]!
      withLocalDecls (equationNames.zipWith (fun n t => (n, .default, fun _ => pure t))
          equations) fun hs => do
        -- The statement about the value at any index; where it names the index itself, as
        -- an implicit argument `@size .num e` does, about the index too.
        let statement := body.instantiate1 v
        let narrow ← mkForallFVars (ks ++ #[v] ++ hs) statement
        if ← isTypeCorrect narrow then return narrow
        let broad ← (fixed.zip ks).foldlM (init := statement) fun e (i, k) => do
          return (← kabstract e indices[i]!).instantiate1 k
        let broad ← mkForallFVars (ks ++ #[v] ++ hs) broad
        if ← isTypeCorrect broad then return broad
        -- Otherwise about the value at its own indices, as `Vec.head` needs a nonempty vector:
        -- `∀ k (v' : I k), k = e → ∀ (v : I e), HEq v' v → P v`, as Coq's `dependent
        -- induction` states it.
        heterogeneous.set true
        withLocalDeclD decl.userName decl.type fun own => do
          withLocalDeclD `same (← mkHEq v own) fun same => do
            let about ← mkForallFVars #[own, same] (body.instantiate1 own)
            mkForallFVars (ks ++ #[v] ++ hs) about
  let heterogeneous ← heterogeneous.get
  let generalizedGoal ← mkFreshExprSyntheticOpaqueMVar generalized (← g.getTag)
  -- The goal is the generalized one at `value`'s own indices.
  g.assign (← withLocalDeclD decl.userName decl.type fun v => do
    let rfls ← fixed.mapM fun i => mkEqRefl indices[i]!
    let own ← if heterogeneous then pure #[v, ← mkHEqRefl v] else pure #[]
    mkLambdaFVars #[v] (mkAppN generalizedGoal (fixed.map (indices[·]!) ++ #[v] ++ rfls ++ own)))
  let (_, g) ← generalizedGoal.mvarId!.introNP (2 * fixed.size + 1)
  if heterogeneous then return (g, equationNames, some (decl.userName, dependents))
  let (_, g) ← g.introNP (reverted.size - 1)
  return (g, equationNames, none)

/-- Unify the equations `eqs` of `goal`, as an inversion unifies a rule's conclusion: one
constructor on both sides injected, a variable substituted, the case's own field of `fields`
rather than a variable of the statement where both sides are variables, as `m` of the tail
`w : Vec m` for `m + 1 = n + 1`, and an equation of the same values dropped. An equation it
cannot solve stays, for the text. -/
partial def unifyIndices (goal : MVarId) (eqs : List FVarId) (fields : Array FVarId) :
    MetaM MVarId :=
  match eqs with
  | [] => pure goal
  | eq :: rest => goal.withContext do
    let some (_, a, b) := (← whnfR (← instantiateMVars (← eq.getType))).eq?
      | unifyIndices goal rest fields
    let a ← whnfR (← instantiateMVars a)
    let b ← whnfR (← instantiateMVars b)
    if ← withReducible (isDefEq a b) then
      return ← unifyIndices ((← observing? (goal.clear eq)).getD goal) rest fields
    -- After a substitution, the later equations and fields are where it put them.
    let substitute (symm : Bool) : MetaM (Option MVarId) := do
      let some (subst, g) ← observing? (substCore goal eq symm) | return none
      let moved (xs : List FVarId) := xs.filterMap fun x => (subst.get x).fvarId?
      return some (← unifyIndices g (moved rest) (moved fields.toList).toArray)
    let solved? ← match a, b with
      | .fvar x, .fvar y =>
        if fields.contains x then substitute false
        else if fields.contains y then substitute true
        else substitute ((← x.getDecl).index < (← y.getDecl).index)
      | .fvar x, _ => if b.containsFVar x then pure none else substitute false
      | _, .fvar y => if a.containsFVar y then pure none else substitute true
      | _, _ => do
        let some (ca, _) ← visibleConstructor? a | pure none
        let some (cb, _) ← visibleConstructor? b | pure none
        if ca != cb then pure none else
        match ← observing? (injectionCore goal eq) with
        | some (.subgoal g n) =>
          let (news, g) ← g.introNP n
          pure (some (← unifyIndices g (news.toList ++ rest) fields))
        | _ =>
          -- A successor's, `m + 1 = n + 1`, by `Nat.succ.inj`.
          if ca != ``Nat.succ then pure none else
          let some injected ← observing? (mkAppM ``Nat.succ.inj #[mkFVar eq]) | pure none
          let (new, g) ← (← goal.assert (← mkFreshUserName `index) (← inferType injected)
            injected).intro1P
          let g := (← observing? (g.clear eq)).getD g
          pure (some (← unifyIndices g (new :: rest) fields))
    match solved? with
    | some g => return g
    | none => unifyIndices goal rest fields

/-- Each hypothesis of `goal` named in `names` whose equation premises are solved by the case,
as `.scalar = .scalar → P a`, or `∀ n', m + 1 = n' + 1 → P n' w` with `n'` found to be `m`,
specialized past them, under its name, any premise before the last equation that they do not
solve kept, as `∀ m, P a m` for `∀ m, .scalar = .scalar → P a m`; one whose equations do not
all hold stays as it is. -/
def specializeHypotheses (goal : MVarId) (names : Array Name) : MetaM MVarId := do
  let mut goal := goal
  for name in names do
    goal ← goal.withContext do
      let some d := (← getLCtx).findFromUserName? name | return goal
      let type ← instantiateMVars d.type
      -- The premises up to the last equation.
      let count ← forallTelescopeReducing type fun xs _ => do
        let mut last := 0
        for (x, i) in xs.zipIdx do
          let premise ← whnfR (← inferType x)
          if premise.isEq || premise.isHEq then last := i + 1
        return last
      if count == 0 then return goal
      let binderNames ← forallBoundedTelescope type count fun xs _ =>
        xs.mapM fun x => return (← x.fvarId!.getDecl).userName
      let (args, binderInfos, rest) ← forallMetaBoundedTelescope type count
      for arg in args do
        let premise ← whnfR (← instantiateMVars (← inferType arg))
        if let some (_, a, b) := premise.eq? then
          unless ← isDefEq a b do return goal
          unless ← arg.mvarId!.isAssigned do arg.mvarId!.assign (← mkEqRefl a)
        else if let some (_, a, _, b) := premise.heq? then
          unless ← isDefEq a b do return goal
          unless ← arg.mvarId!.isAssigned do arg.mvarId!.assign (← mkHEqRefl a)
      -- The premises the equations did not solve, bound again.
      let kept ← (args.zipIdx).filterM fun (arg, _) => return !(← arg.mvarId!.isAssigned)
      let rec bind (i : Nat) (xs : Array Expr) : MetaM (Expr × Expr) := do
        if h : i < kept.size then
          let (arg, j) := kept[i]
          withLocalDecl binderNames[j]! binderInfos[j]! (← instantiateMVars (← inferType arg))
            fun x => do
              arg.mvarId!.assign x
              bind (i + 1) (xs.push x)
        else
          let value ← instantiateMVars (mkAppN d.toExpr args)
          let type ← instantiateMVars rest
          return (← mkLambdaFVars xs value, ← mkForallFVars xs type)
      let (value, type) ← bind 0 #[]
      if value.hasExprMVar || type.hasExprMVar then return goal
      let (_, g) ← (← goal.assert name type value).intro1P
      return (← observing? (g.clear d.fvarId)).getD g
  return goal

/-- The case `case` of an induction at fixed indices, its fields named as `named` names them:
its index equations unified (`unifyIndices`), its induction hypotheses specialized where they
are solved (`specializeHypotheses`), and the goal left marked `Rule.unified`, where the text's
proof of it begins. Any other case is as it was. -/
def unifyCase (named case : MVarId) (alt : Cases.Alt) : MetaM MVarId := do
  let some (names, own?) := (← indexEquations.get)[case]? | return named
  named.withContext do
    let lctx ← getLCtx
    let eqs := names.toList.filterMap fun n => (lctx.findFromUserName? n).map (·.fvarId)
    let fields := alt.binders.filterMap (·.fvarId?)
    let hypotheses ← (alt.binders.zip alt.isHypothesis).filterMapM fun (b, isHypothesis) => do
      unless isHypothesis && b.isFVar do return none
      return some (← b.fvarId!.getDecl).userName
    let unified ← unifyIndices named eqs fields
    -- Generalized heterogeneously: the value at its own indices, the case's value once they
    -- are unified, substituted, and what depended on it introduced again under its names.
    let unified ← match own? with
      | none => pure unified
      | some (value, dependents) => do
        let (own, g) ← unified.intro value
        let (same, g) ← g.intro1P
        let (_, g) ← g.introN dependents.size dependents.toList
        g.withContext do
          let some (α, a, β, _) := (← instantiateMVars (← same.getType)).heq? | return g
          unless ← isDefEq α β do return g
          let (h, g) ← (← g.assert (← mkFreshUserName `same) (← mkEq a (mkFVar own))
            (← mkEqOfHEq (mkFVar same))).intro1P
          let g := (← observing? (g.clear same)).getD g
          return (← substCore g h (symm := true)).2
    let specialized ← specializeHypotheses unified hypotheses
    specialized.withContext do
      let target ← specialized.getType
      let rest ← mkFreshExprSyntheticOpaqueMVar target (← specialized.getTag)
      specialized.assign (mkApp2 (mkConst ``Rule.unified) target rest)
      return rest.mvarId!

/-- An unfolding left to each case of the analysis that follows it: the definitions as
`dsimp` lemmas, and where, by name; whether some case has changed. -/
structure CaseUnfolding where
  /-- `dsimp only [names]`, for the definitions' `rfl` equations. -/
  ctx : Simp.Context
  hypotheses : Array Name
  inGoal : Bool
  names : Array Name
  /-- `simp only [names]`, for equations that are not `rfl`, as a definition by well-founded
  recursion has. -/
  simpCtx : Simp.Context := ctx

/-- The unfolding the next case analysis makes in each of its cases, and whether one did. -/
initialize pendingUnfolding : ProofLocal (Option CaseUnfolding) ← ProofLocal.register none
initialize unfoldedInCase : ProofLocal Bool ← ProofLocal.register false

/-- `e` with an unfolding left to each case made, and the proof of `e = e'` if it is not
definitional; none if the unfolding does not change it. -/
def CaseUnfolding.unfold (unfolding : CaseUnfolding) (e : Expr) :
    MetaM (Option (Expr × Option Expr)) := do
  let (unfolded, _) ← dsimp e unfolding.ctx
  if unfolded != e then return some (unfolded, none)
  let (result, _) ← simp e unfolding.simpCtx
  if result.expr == e then return none
  return some (result.expr, result.proof?)

/-- Whether an unfolding left to each case changes `goal`, a case: one of the hypotheses it names,
or the goal's statement if it unfolds there, as `unfoldInCase` makes it. -/
def CaseUnfolding.changes (unfolding : CaseUnfolding) (goal : MVarId) : MetaM Bool :=
    goal.withContext do
  for name in unfolding.hypotheses do
    let some d := (← getLCtx).findFromUserName? name | continue
    if (← unfolding.unfold (← instantiateMVars d.type)).isSome then return true
  return unfolding.inGoal && (← unfolding.unfold (← instantiateMVars (← goal.getType))).isSome

/-- What is reported of an unfolding left to each case that changes none. -/
def CaseUnfolding.unchangedMessage (unfolding : CaseUnfolding) : MessageData :=
  let places := unfolding.hypotheses.map (m!"{·}") ++
    (if unfolding.inGoal then #[m!"the goal"] else #[])
  m!"{unfolding.names} does not unfold in {MessageData.joinSep places.toList ", "}, before the \
    cases or in them"

/-- `goal`, a case, with the pending unfolding (`CaseUnfolding`) made: definitionally, so that
the proof records nothing between the case and its text, where the definitions' equations are
`rfl`, and otherwise by `simp only [names]`'s proof, as for a definition by well-founded
recursion; with whether any statement was restated by a proof, and the variables the
restatements bound again, each to its new one (`restateHypothesis`). -/
def unfoldInCase (unfolding : CaseUnfolding) (goal : MVarId) :
    MetaM (MVarId × Bool × FVarSubst) := goal.withContext do
  let mut goal := goal
  let mut byProof := false
  let mut renamed : FVarSubst := {}
  let unfold := unfolding.unfold
  for name in unfolding.hypotheses do
    let some d := (← goal.getDecl).lctx.findFromUserName? name | continue
    let type ← instantiateMVars d.type
    let some (unfolded, proof?) ← goal.withContext (unfold type) | continue
    match proof? with
    | none => goal ← goal.replaceLocalDeclDefEq d.fvarId unfolded
    | some proof =>
      byProof := true
      let (restated, rebound) ← restateHypothesis goal d.fvarId unfolded proof
      goal := restated
      renamed := renamed.append rebound
    unfoldedInCase.set true
  if unfolding.inGoal then
    let target ← instantiateMVars (← goal.getType)
    if let some (unfolded, proof?) ← goal.withContext (unfold target) then
      match proof? with
      | none =>
        let restated ← mkFreshExprSyntheticOpaqueMVar unfolded (← goal.getTag)
        goal.assign restated
        goal := restated.mvarId!
      | some proof =>
        byProof := true
        goal ← goal.replaceTargetEq unfolded proof
      unfoldedInCase.set true
  return (goal, byProof, renamed)

/-- `goal` with each of `replaced` still in its context made inaccessible, `s` shown as `s✝`.
-/
def hideReplaced (goal : MVarId) (replaced : Array FVarId) : MetaM MVarId := goal.withContext do
  let mut goal := goal
  for x in replaced do
    let some decl := (← getLCtx).find? x | continue
    if decl.userName.hasMacroScopes then continue
    goal ← goal.rename x (← mkFreshUserName decl.userName)
  return goal

/-- Structural induction on `e`, a variable: `Rule.structural e`, around the eliminator Lean
chooses for its type, each case marked `Rule.case k` and left open for a `Case`. Without
`induction`, the case analysis of `e`, `Rule.casesOf e`, by the type's cases eliminator. -/
def induceStructurally (e : Term) (generalized : Array Ident := #[]) (induction := true)
    (principle? : Option Ident := none) (further : Array Term := #[]) : TacticM Unit :=
    withMainContext do
  -- The unfolding an `Unfolding … , we consider the cases of …` leaves to each case, this
  -- analysis's only.
  let unfolding? ← pendingUnfolding.get
  pendingUnfolding.set none
  let value ← instantiateMVars (← classically (elabTerm e none))
  unless value.isFVar || !induction do
    throwErrorAt e m!"structural induction is on a variable, but{indentExpr value}\nis not one; \
      name its value first, or use `We use strong induction on` for a natural number"
  -- The further values a principle takes, each a variable, as a definition's arguments are.
  if !further.isEmpty && principle?.isNone then
    throwErrorAt further[0]! m!"a type's own induction is on one value; a principle that takes \
      several is the text's to cite, `using P`"
  let furtherValues ← further.mapM fun t => do
    let v ← instantiateMVars (← classically (elabTerm t none))
    unless v.isFVar do
      throwErrorAt t m!"an induction on several values is on variables, but{indentExpr v}\nis \
        not one; name its value first"
    pure v
  -- The induction of one of mutually inductive types, or of a nested one, is simultaneous: its
  -- recursor has a motive for each type, which the text states.
  if induction && principle?.isNone then
    if let some typeName := (← whnfD (← inferType value)).getAppFn.constName? then
      if let some (.inductInfo typeInfo) := (← getEnv).find? typeName then
        if typeInfo.all.length != 1 || typeInfo.isNested then
          throwErrorAt e m!"{typeName} is one of mutually inductive types, or a nested one: its \
            induction is simultaneous, `We prove the following simultaneously, by induction on \
            {value}:` and a claim for each type"
  let elimName ← match principle? with
    | some p => realizeGlobalConstNoOverloadWithInfo p
    | none => Cases.eliminatorFor value induction
  let info ← getElimInfo elimName
  let explicitTargets ← Cases.explicitTargetCount info
  unless principle?.isNone || explicitTargets == further.size + 1 do
    throwErrorAt e m!"{elimName} takes {explicitTargets} value(s), but the text names \
      {further.size + 1}: an induction by a principle names each value it takes, in its order"
  let goal ← getMainGoal
  let target ← goal.getType
  let type ← inferType value
  let indexNames ← Cases.indexNamesOf type
  let targetNames ← ((#[value] ++ furtherValues).filter (·.isFVar)).mapM (·.fvarId!.getUserName)
  let inner ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
  -- A value at indices that are not variables is inducted on at every index equal to them.
  let indexed := induction && further.isEmpty && value.isFVar && (← hasFixedIndex value)
  let rule := if indexed then ``Rule.structuralAt
    else if induction then ``Rule.structural else ``Rule.casesOf
  -- What the induction is on, as the marker records it: the value, or the values as nested pairs,
  -- in order (`ArtaSemantics.Term.targets`).
  let marker ← furtherValues.foldrM (init := none) (fun v acc => do
      match acc with
      | none => pure (some v)
      | some rest => pure (some (← mkAppM ``PProd.mk #[v, rest])))
  let marker ← match marker with
    | none => pure value
    | some rest => mkAppM ``PProd.mk #[value, rest]
  let markerType ← inferType marker
  goal.assign (mkAppN (mkConst rule [← getLevel markerType]) #[markerType, marker, target, inner])
  let others := (← getGoals).drop 1
  replaceMainGoal [← if induction then do
      let mut targets ← inductionTargets value generalized
      for v in furtherValues do targets := targets ++ (← inductionTargets v #[])
      withoutDuplicateFacts inner.mvarId! targets
    else pure inner.mvarId!]
  let equationNames ← if indexed then do
      let (generalized, names, own?) ← generalizeIndices inner.mvarId! value.fvarId!
      replaceMainGoal [generalized]
      pure (names, own?)
    else pure (#[], none)
  -- The cases of an expression are those of its value, named, each case knowing that the
  -- expression is that case's value, as `this`: each hypothesis that mentions the expression
  -- is about its value, and so is each `match` on it in the goal (`rewriteCase`).
  let e ← if value.isFVar then pure e else do
    let x := mkIdent (← mkFreshUserName `value)
    -- `this` as the text writes it, not hygienic.
    evalTactic (← `(tactic| obtain ⟨$x:ident, $(mkIdent `this):ident⟩ : ∃ x, $e = x := ⟨_, rfl⟩))
    withMainContext do
      let some named := (← getLCtx).findFromUserName? x.getId | throwError "the value is lost"
      let some equation := (← getLCtx).findFromUserName? `this | throwError "the value is lost"
      replaceMainGoal [← rewriteCase (← getMainGoal) value named.toExpr equation.toExpr]
    pure ⟨x.raw⟩
  -- What is in scope before the cases split, as the goal they split has it: a generalization
  -- of the indices has introduced variables a case does not bind.
  let before ← withMainContext do
    return (← getLCtx).decls.toArray.filterMap id |>.map (·.fvarId)
  let inducted ← getMainGoal
  -- A case analysis too goes through `induction`, with the cases eliminator, which applies it
  -- to `e` directly, as `cases` with an eliminator does not: that generalizes `e` first.
  -- Lean generalizes by itself what depends on the value inducted on and its type's indices,
  -- as an environment `η : UEnv B k` for `e : Tm B D j k`, and refuses to be told to; the text
  -- names them all the same, and the validator checks what was generalized from the term.
  let (generalized, replaced) ← withMainContext do
    let mut automatic : Array FVarId := #[]
    let mut replaced : Array FVarId := #[]
    let major ← instantiateMVars (← classically (elabTerm e none))
    for major in #[major] ++ furtherValues do
      unless major.isFVar do continue
      automatic := automatic.push major.fvarId!
      replaced := replaced.push major.fvarId!
      -- The indices, not the parameters: `j`, `k` of `Tm B D j k`, not `B`, `D`.
      let majorType ← whnfD (← inferType major)
      if let some (.inductInfo info) := (← getEnv).find? (majorType.getAppFn.constName?.getD .anonymous) then
        for index in majorType.getAppArgs.extract info.numParams (info.numParams + info.numIndices) do
          if index.isFVar then
            automatic := automatic.push index.fvarId!
            replaced := replaced.push index.fvarId!
    for decl in ← getLCtx do
      if decl.isImplementationDetail || automatic.contains decl.fvarId then continue
      if (← instantiateMVars decl.type).hasAnyFVar automatic.contains then
        automatic := automatic.push decl.fvarId
    let generalized ← generalized.filterM fun x => do
      let some decl := (← getLCtx).findFromUserName? x.getId | return true
      return !automatic.contains decl.fvarId
    return (generalized, replaced)
  let targets : Array (TSyntax ``Lean.Parser.Tactic.elimTarget) ←
    (#[e] ++ further).mapM fun t => `(Lean.Parser.Tactic.elimTarget| $t:term)
  -- A principle's parameters before its motive, as a definition's fixed arguments in its
  -- functional induction, are the goal's, not values the induction is on: it is applied to them.
  let elimTerm ← withMainContext do
    let major ← instantiateMVars (← classically (elabTerm e none))
    match ← (try Cases.fixedParameters elimName (#[major] ++ furtherValues) (← getMainTarget)
        catch ex => throwErrorAt e ex.toMessageData) with
    | some applied => Term.exprToSyntax applied
    | none => pure (mkCIdent elimName : Term)
  if generalized.isEmpty then
    evalTactic (← `(tactic| induction $targets,* using $elimTerm))
  else
    evalTactic (← `(tactic| induction $targets,* using $elimTerm generalizing $generalized*))
  let goals ← getGoals
  let cases := goals.take (goals.length - others.length)
  let some elimApp := (← instantiateMVars (mkMVar inducted)).find? (·.isAppOf elimName)
    | throwError "the {if induction then "induction" else "case analysis"} applied no {elimName}"
  let rules ← Cases.ruleInfos info
  let mut marked := #[]
  for case in cases do
    -- The statement's indices, which the induction generalized, are not the case's: hidden, as
    -- `s✝`, as those its fields shadow are, so that a text naming one means the case's. So is a standing
    -- variable that the cases are of: Lean keeps it, since the theorem being proved depends on it.
    let case ← hideReplaced case replaced
    -- Lean names a case after its rule, below the tag of the goal it split.
    let tag := (← case.getTag).eraseMacroScopes
    let some k := rules.findIdx? fun alt =>
        alt.name.eraseMacroScopes.getString! == tag.getString!
      | throwError "the {if induction then "induction" else "case analysis"} left a goal, {tag}, \
        that is none of its rules"
    let numFields := rules[k]!.numFields
    marked := marked.push (← case.withContext do
      -- A strong induction's hypothesis the split reintroduced is still the record's.
      Hygiene.carryStrong before
      let new := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
        !d.isImplementationDetail && !before.contains d.fvarId
      let alt := { ← Cases.altOf elimApp k ((new.extract 0 numFields).map (·.toExpr)) with
        indexNames, targetNames }
      let caseTarget ← case.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar caseTarget (.mkSimple s!"case_{alt.name}")
      if induction then
        -- A case its index equations visibly refute is omitted, as an inversion omits it.
        if indexed then
          if let some refuting ← refuteByHypothesis? proof.mvarId! then
            case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget
              (mkApp2 (mkConst ``Rule.omitted) caseTarget proof))
            omittedCases.modify (·.push (proof.mvarId!, alt, .refuted refuting))
            return none
          indexEquations.modify (·.insert proof.mvarId! equationNames)
        case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget proof)
        openCases.modify (·.insert proof.mvarId! (k, alt))
        return some proof.mvarId!
      -- A case's statements with its matches reduced, as the case states them; a case that a
      -- hypothesis makes impossible is omitted, as an inversion omits a rule.
      let (prepared, unfoldedByProof, unfoldRenamed) ← match unfolding? with
        | some unfolding => unfoldInCase unfolding proof.mvarId!
        | none => pure (proof.mvarId!, false, {})
      -- Matches on the case's constructor first, definitionally, exposing those they hold, as a
      -- `match h : V[i]?` inside a match on a subterm's result; then the dependent ones.
      let prepared ← reduceMatches prepared
      let (prepared, reducedByProof, reduceRenamed) ← reduceMatchesByCase prepared
      -- The case's fields as the restatements left them.
      let alt := alt.applyFVarSubst (unfoldRenamed.append reduceRenamed)
      -- The case's text begins after what was restated by proofs.
      let prepared ← if unfoldedByProof || reducedByProof then markReduced prepared
        else pure prepared
      let reduced ← reduceMatches prepared
      if let some refuting ← refuteByHypothesis? reduced then
        case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget
          (mkApp2 (mkConst ``Rule.omitted) caseTarget proof))
        omittedCases.modify (·.push (reduced, alt, .refuted refuting))
        return none
      case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget proof)
      openCases.modify (·.insert reduced (k, alt))
      return some reduced)
  -- The variable the cases are of, which `In each case` lets stand for the case's value; none
  -- for an induction on several values, whose cases are of all of them.
  let value? ← if value.isFVar && further.isEmpty then pure (some (← value.fvarId!.getUserName))
    else pure none
  analyses.modify (·.push { cases := marked.filterMap id, value?, induction,
                             eliminator? := some elimName })
  -- Where the induction began, which the record's cases of it name (`ArtaReader.Hygiene`).
  if induction then Hygiene.recordInductionCases (marked.filterMap id) (← Hygiene.siteOf (← getRef) e)
  setGoals ((marked.filterMap id).toList ++ others)

@[tactic inductionSentence] def elabInduction : Tactic := fun stx => do
  withMainContext <| checkGeneralizing stx[7]
  induceStructurally ⟨stx[4]⟩ (generalizedNames stx[7])
    (principle? := if stx[6].getNumArgs != 0 then some ⟨stx[6][1]⟩ else none)
    (further := (furtherTargetsOf stx).map (⟨·⟩))

/--
`We use strong induction on the size of x` (also `We use induction on the size of x`): strong
induction on `sizeOf x`, Lean's structural size of `x`, generalizing `x`, so that the hypothesis
holds for every value of smaller size, as `We use strong induction on sizeOf x` says.
-/
syntax (name := sizeInductionSentence) (priority := high + 1)
  (&"We" <|> &"we") &"use" (&"strong")? &"induction" &"on" &"the" &"size"
  (notFollowedBy(&"of") ident)? &"of" formula (inductionGeneralizing)? : arta_induction

/-- The name an induction on the size of `x` gives the size, `z` of `the size z of x`, if the
text names it. -/
def sizeName? (stx : Syntax) : Option Syntax :=
  stx[7].getOptional?.map fun name => if name.isIdent then name else name.getArgs.back!

/-- The size an induction on the size of `x` inducts on, as `sizeOf x`, or `z = sizeOf x`
where the text names it, `the size z of x`. -/
def sizeInducted (stx : Syntax) : MacroM Term := do
  let x : Term := ⟨stx[9]⟩
  match sizeName? stx with
  | some name => `($(⟨name⟩):ident = sizeOf $x)
  | none => `(sizeOf $x)

@[tactic sizeInductionSentence] def elabSizeInduction : Tactic := fun stx => do
  withMainContext <| checkGeneralizing stx[10]
  induceStrongly (← liftMacroM (sizeInducted stx)) (generalizedNames stx[10])

/--
`We consider the cases of x`: the case analysis of `x`, a variable of an inductive type, a
`Case` for each rule as an induction has, with no induction hypotheses: `Case 0` and
`Case m + 1` for ℕ, `Case leaf` and `Case node l r` for a tree. `using P` splits by the
principle `P` instead of the type's own, as `We consider the cases of i using Fin.cases`, whose
rules are `zero` and `succ m`. A value of a family at an index that is not a variable, as
`t : Sized (n + 1)`, has only the cases its index allows, found as an inversion finds them,
whose fields a case names as an inversion's does. A proposition has no such sentence: its two cases
are both named (`enumeratedCases`).
-/
syntax (name := casesSentence) (priority := high)
  (&"We" <|> &"we") &"consider" &"the" &"cases" &"of" formula (" using " ident)? : arta_case_split

/-- The cases of the disjunction `disjunction`, proved by `proof`: `Rule.disjunctionCases`
around `Or.elim`, a case for each disjunct in order, supposing it as `this`, each case marked
`Rule.case k` and left open for a `Case`. With `count?`, the number of cases a text lists, the
last case is the rest of the disjunction, so that `We consider the cases p and q ∨ r` has two.
-/
partial def splitDisjunction (disjunction proof : Expr) (count? : Option Nat := none) :
    TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let others := (← getGoals).drop 1
  let cases ← IO.mkRef (#[] : Array MVarId)
  let rec elim (fact type : Expr) (k : Nat) : MetaM Expr := do
    let case (k : Nat) (disjunct : Expr) : MetaM Expr :=
      withLocalDeclD `this disjunct fun this => do
        let proof ← mkFreshExprSyntheticOpaqueMVar target (.mkSimple s!"case_{k}")
        let alt : Cases.Alt :=
          { name := .mkSimple s!"case_{k}", value := disjunct, binders := #[],
            hypothesisFor := #[], disjunct? := some disjunct }
        openCases.modify (·.insert proof.mvarId! (k, alt))
        cases.modify (·.push proof.mvarId!)
        mkLambdaFVars #[this] (mkApp3 (mkConst ``Rule.case) (mkNatLit k) target proof)
    match type.consumeMData.app2? ``Or with
    | some (a, b) =>
      -- The case a text lists last is the rest of the disjunction, split no further.
      unless count?.all (k + 1 < ·) do return mkApp (← case k type) fact
      let left ← case k a
      -- The last disjunct is supposed as `this` directly: bound first as `h`, it would be in
      -- the case twice, and a justification could use `h`, which the text does not name.
      let right ← if (b.consumeMData.app2? ``Or).isSome && count?.all (k + 2 < ·) then
          withLocalDeclD `h b fun h => do mkLambdaFVars #[h] (← elim h b (k + 1))
        else case (k + 1) b
      return mkApp6 (mkConst ``Or.elim) a b target fact left right
    | none => return mkApp (← case k type) fact
  let split ← elim proof disjunction 0
  goal.assign (mkApp4 (mkConst ``Rule.disjunctionCases) disjunction proof target split)
  analyses.modify (·.push { cases := ← cases.get })
  setGoals ((← cases.get).toList ++ others)


/--
`We consider the cases p, q, and r := j` (also `the cases p and q`): `j` proves that one of
them holds, `p ∨ q ∨ r`, and the proof goes on with a `Case` for each, in order, `Case p`,
supposing it as `this`, which the case's proof must use. Each case listed is one case, a
disjunction among them included: the cases `p` and `q ∨ r` are two. A justification left out is
drafted, except where none is owed: `We consider the cases p and ¬ p`, with no reason, also `q = 0
and q ≠ 0`, `x ∈ S and x ∉ S` and a notion's `is` and `is not`, is the excluded middle, and each
case begins with the `if`s on `p` reduced (`splitProposition`). With a reason, as `:= Classical.em
p`, it is a list like any other, and reduces none.
`We consider the cases of h`, for `h` a disjunction, takes its disjuncts as the cases.
-/
syntax (name := enumeratedCases) (&"We" <|> &"we") &"consider" &"the" &"cases" caseItem
  (((", " (&"and")?) <|> &"and") caseItem)* (citation)? (justification)? : arta_case_split

/-- The cases an `enumeratedCases` lists. -/
def listedCases (stx : Syntax) : Array Syntax := #[stx[4]] ++ stx[5].getArgs.map (·[1])

/-- The two formulas of an `enumeratedCases` that gives no reason, `p and q`: exactly two, joined
by `and` alone, with neither a citation nor a justification. Where the second is the negation of
the first (`isNegationOf`) they are the cases of the proposition `p`; otherwise the list owes its
reason, as any list does. -/
def unjustifiedPair? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx[5].getNumArgs == 1 && stx[5][0][0][0].isToken "and" && stx[6].getNumArgs == 0 &&
      stx[7].getNumArgs == 0 then
    some (stx[4], stx[5][0][1])
  else none

/-- Whether `p` and `q` are one formula to a reader of the page, as `¬ a = b` and `a ≠ b` are:
equal with no definition unfolded but a reducible one, for some choice of the universe levels the
text leaves open. That choice is made, as `isDefEq` makes it, so what is read next has the same
levels; a caller that only asks undoes it (`withoutModifyingState`). A formula not fully read is no
other's. -/
def sameFormula (p q : Expr) : MetaM Bool := do
  let (p, q) := (← instantiateMVars p, ← instantiateMVars q)
  if p.hasExprMVar || q.hasExprMVar then return false
  withReducible <| isDefEq p q

/-- Whether `q` is `¬ p` as it stands, as `¬ p`, `a ≠ b`, `a ∉ s` and a notion's `is not` are. A
definition is not unfolded to find the negation in it, for a reader of the page sees none there:
its text gives a reason. -/
def isNegationOf (q p : Expr) : MetaM Bool := sameFormula q (mkNot p)

/-- The tokens of `stx`, in the order the source writes them. -/
def tokensOf (stx : Syntax) : Array Syntax := Id.run do
  let mut tokens := #[]
  for part in stx.topDown (firstChoiceOnly := true) do
    if part.isAtom || part.isIdent then tokens := tokens.push part
  return tokens

/-- `tokens` as `source` writes them, with one space where white space or a comment parts two, and with
each name for which `rename` has another written so. A token keeps its own white space, as the string
`"a  b"` does. (`Syntax.reprint` keeps the line breaks and comments between tokens too.) -/
def onOneLine (source : String) (tokens : Array Syntax)
    (rename : Name → Option Name := fun _ => none) : String := Id.run do
  let mut text := ""
  let mut previous? : Option String.Pos.Raw := none
  for token in tokens do
    let (some start, some stop) := (token.getPos?, token.getTailPos?) | continue
    if previous?.any (· < start) then text := text.push ' '
    let renamed? := if token.isIdent then rename token.getId else none
    text := text ++ (renamed?.map (·.toString)).getD (String.Pos.Raw.extract source start stop)
    previous? := some stop
  return text

/-- `p` denied as a text denies it, `p`'s formulas written as `written` gives them: `a ≠ b` of
`a = b`, `a ∉ s` of `a ∈ s`, `n is not prime` of `n is prime`, and otherwise `¬ p`, with `p` in
parentheses where `¬` would take only the first part of it. -/
def denialText (env : Environment) (written : Syntax → String) (p : Syntax) : String :=
  if p.isOfKind `«term_=_» then s!"{written p[0]} ≠ {written p[2]}"
  else if p.isOfKind `«term_∈_» then s!"{written p[0]} ∉ {written p[2]}"
  else if p.isOfKind `Arta.Phrases.phrase && p[2].isOfKind nullKind && p[3][0].isAtom then
    let verb := Phrases.negativeVerbWords p[3][0].getAtomVal
    " ".intercalate (written p[0] :: verb.toList ++ (p[3].getArgs.extract 1).toList.map written)
  else
    let denied := s!"¬ {written p}"
    match Parser.runParserCategory env `term denied with
    | .ok stx => if stx.isOfKind `«term¬_» && stx[1].structEq p then denied else s!"¬ ({written p})"
    | .error _ => s!"¬ ({written p})"

/-- The case split that `sentence` writes at the margin of a block, by which a formula of several
lines is bounded. -/
def caseSplitAtMargin? (env : Environment) (sentence : String) : Option Syntax :=
  let input := Parser.mkInputContext sentence "<sentence>"
  let read := Layout.withSavedPosFn 0 (Parser.categoryParser `arta_case_split 0).fn
  let state := read.run input { env, options := {} } (Parser.getTokenTable env)
    (Parser.mkParserState sentence)
  if state.allErrors.isEmpty && input.atEnd state.pos then some state.stxStack.back else none

/-- Why `opening of p` is refused, `opening` the sentence's words to `the cases` and `p` a
proposition, and what to write: `opening p and ¬ p`, on one line. A list ends a formula at the word
`and`, so that one with the word in it stands in parentheses; one that reads otherwise on one line,
as a proof by several tactics does, also keeps its lines. Only what has been read back with `p` its
first formula is given to paste, for a line's columns can matter too. -/
def casesOfPropositionMessage (env : Environment) (source opening : String) (p : Syntax) :
    String :=
  let written (stx : Syntax) : String := onOneLine source (tokensOf stx)
  let inParentheses (text : String) : String × String := (s!"({text})", s!"¬ ({text})")
  let statesP : String × String → Bool := fun (first, second) =>
    let split? := caseSplitAtMargin? env s!"We consider the cases {first} and {second}"
    (split?.bind unjustifiedPair?).any fun (stated, _) =>
      stated.structEq p || stated.isOfKind ``Parser.Term.paren && stated[1].structEq p
  let cases := match [(written p, denialText env written p), inParentheses (written p),
      inParentheses (sourceText source p)].find? statesP with
    | some (first, second) => s!"{first} and {second}"
    | none => "p and ¬ p, where p is the proposition"
  s!"a split on a proposition names both of its cases. Write {opening} {cases}."

/-- Refuse `the cases of p`, `p` a proposition, in `sentence`, whose word `of` is `ofWord`
(`casesOfPropositionMessage`). -/
def refuseCasesOfProposition {α : Type} (sentence ofWord p : Syntax) : TacticM α := do
  let source := (← getFileMap).source
  let opening := match ofWord.getPos? with
    | some stop => onOneLine source ((tokensOf sentence).filter (·.getPos?.any (· < stop)))
    | none => "We consider the cases"
  throwErrorAt sentence (casesOfPropositionMessage (← getEnv) source opening p)

/--
`We consider how h was derived` (also `how ‹p› was derived`, the derivation named by its
statement, as when `this` names a later fact): the inversion of `h`, a derivation of an
inductive relation, in `Prop` or `Type`, by Lean's case analysis, which unifies each rule's conclusion with `h`'s statement and refutes
the rules whose conclusion cannot be it. The proof goes on with a `Case` for each rule that
remains, named by the rule, as `Case app`, which may state what the rule's premises give,
`Case app, where HasTy g (.arrow σ τ) ∧ HasTy a σ`, naming the values they introduce, `σ`.
A case may also name the rule's fields as Lean's `cases … with | scalar m _` does: its explicit
fields, or all of them after `@`, in order, `_` passing over one, as one the derivation's
statement fixes. The rules that cannot apply are omitted, Lean having confirmed that they
cannot.
-/
syntax (name := inversionSentence) (priority := high)
  (&"We" <|> &"we") &"consider" &"how" derivedTerm &"was" &"derived" : arta_case_split

/-- The inversion of `named`, a hypothesis: `Rule.inversion` around Lean's case
analysis, each case marked `Rule.case k` and left open for a `Case`. -/
def invert (named : Expr) (marked := true) : TacticM Unit := withMainContext do
  -- The unfolding an `Unfolding … , we consider the cases of …` leaves to each case, this
  -- analysis's only, as at a fixed index the cases of a value are found by inversion.
  let unfolding? ← pendingUnfolding.get
  pendingUnfolding.set none
  let decl ← named.fvarId!.getDecl
  let h : Ident := mkIdent decl.userName
  let some typeName := (← whnfD decl.type).getAppFn.constName?
    | throwErrorAt h m!"{h.getId} is not a derivation of an inductive relation"
  let some (.inductInfo info) := (← getEnv).find? typeName
    | throwErrorAt h m!"{h.getId} is not a derivation of an inductive relation"
  -- A derivation is a proof, or a value of an inductive family, as a typing derivation in
  -- `Type`; a value of a plain inductive type has cases instead.
  unless (← isProp decl.type) || info.numIndices > 0 do
    throwErrorAt h m!"{h.getId} is a value, not a derivation; consider its cases instead, \
      `We consider the cases of {h.getId}`"
  let before := (← getLCtx).decls.toArray.filterMap id |>.map (·.fvarId)
  let goal ← getMainGoal
  let target ← goal.getType
  -- `Rule.inversion` around the analysis, unless a caller has put it around more.
  let inner ← if marked then do
      let inner ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
      goal.assign (mkApp4 (mkConst ``Rule.inversion [← getLevel decl.type]) decl.type
        decl.toExpr target inner)
      pure inner
    else pure (mkMVar goal)
  let others := (← getGoals).drop 1
  replaceMainGoal [inner.mvarId!]
  -- Named afresh, so that `cases` finds it whatever its name, `this` shadowed included.
  let inverted := Name.mkSimple "inverted"
  replaceMainGoal [← inner.mvarId!.rename decl.fvarId inverted]
  evalTactic (← `(tactic| cases $(mkIdent inverted):ident))
  let goals ← getGoals
  let cases := goals.take (goals.length - others.length)
  -- The case analysis, from which a case's fields are read as the validator reads them.
  let analysis ← instantiateMVars inner
  let mut marked := #[]
  for case in cases do
    let tag := (← case.getTag).eraseMacroScopes
    let some k := info.ctors.findIdx? (·.getString! == tag.getString!)
      | throwError "the inversion left a goal, {tag}, that is none of the rules"
    let fieldNames := (← Cases.caseFieldNames info k analysis).getD #[]
    marked := marked.push (← case.withContext do
      let premises := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
        !d.isImplementationDetail && !before.contains d.fvarId
      let caseTarget ← case.getType
      let proof ← mkFreshExprSyntheticOpaqueMVar caseTarget (.mkSimple s!"case_{tag}")
      let premises := premises.map (·.toExpr)
      let alt ← Cases.inversionAlt info k fieldNames premises premises
      let some unfolding := unfolding? | do
        case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget proof)
        openCases.modify (·.insert proof.mvarId! (k, alt))
        return some proof.mvarId!
      -- The unfolding left to each case made in it, its text beginning after what was
      -- restated by proofs, and a case it makes visibly impossible omitted.
      let (prepared, byProof, renamed) ← unfoldInCase unfolding proof.mvarId!
      let alt := alt.applyFVarSubst renamed
      let prepared ← if byProof then markReduced prepared else pure prepared
      let reduced ← reduceMatches prepared
      if let some refuting ← refuteByHypothesis? reduced then
        case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget
          (mkApp2 (mkConst ``Rule.omitted) caseTarget proof))
        omittedCases.modify (·.push (reduced, alt, .refuted refuting))
        return none
      case.assign (mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget proof)
      openCases.modify (·.insert reduced (k, alt))
      return some reduced)
  let open_ := marked.filterMap id
  analyses.modify (·.push { cases := open_ })
  setGoals (open_.toList ++ others)

@[tactic inversionSentence] def elabInversion : Tactic := fun stx => withMainContext do
  -- The derivation is a hypothesis, by its name or its statement, `‹EnvTy ρ Γ›`.
  let named ← instantiateMVars (← elabTerm stx[3] none)
  unless named.isFVar do
    throwErrorAt stx[3] m!"the text inverts{indentExpr named}\nwhich is not a hypothesis; state \
      it as one first"
  invert named

/--
`We consider how f x y was computed`: the cases of how the definition `f`, applied to `x` and `y`,
computed its value, one for each branch of its equations, by Lean's functional cases principle
`f.fun_cases_unfolding`. In each case the arguments `f` matches on are the
values the branch's patterns give them, the case knows the conditions the branch tests, `if`s
and `match`es on other values among them, and `f x y` is the value the branch computes, in the
goal and in each hypothesis that mentions it or an argument it matches on, restated. The proof
goes on with a `Case` for each branch that remains, giving the branch's patterns in order, one
for each argument it matches on, `Case p, q`, nested as deeply as the definition's are, and the
conditions it tests, each whole, `Case [x], where x > 0, and call this hx`, naming the values they
introduce. The branches a hypothesis makes visibly impossible are omitted, as a case analysis
omits them. The arguments `f` matches on are variables: name another value first. A definition
that matches on no argument has its cases by the propositions it tests, `We consider the cases p
and ¬ p`.
-/
syntax (name := computationSentence) (priority := high)
  (&"We" <|> &"we") &"consider" &"how" computedTerm &"was" &"computed" : arta_case_split

/-- `g` with its hypotheses but `except?`, and its goal, simplified by `lemmas`, which rewrite
`if`s to their branches, as stated of the variables the restatements so far bound again: each
hypothesis rewritten restated under its name, its proof marked (`Rule.restated`), so that the
validator binds it again as the hypothesis the case knows; one rewritten to
`False` closes the case, and one rewritten to `True` is cleared, as `simp` leaves them. With the
variables the restatements bound again, each to its new one, which a caller holding any of them
renames (`restateHypothesis`). `none` if the goal closes. -/
def rewriteIfsWith (g : MVarId) (lemmas : FVarSubst → MetaM Simp.Context)
    (except? : Option FVarId) : MetaM (Option (MVarId × FVarSubst)) := do
  let hypotheses ← g.withContext do
    let lctx ← getLCtx
    return lctx.decls.toArray.filterMap id |>.filter (fun d =>
      !d.isImplementationDetail && some d.fvarId != except?) |>.map (·.fvarId)
  -- The latest first: restating a hypothesis binds again those after it, under new variables,
  -- and leaves those before it as they are. The lemmas are stated anew of the new variables, as
  -- the case's supposition, whose `if`s they rewrite in the goal.
  let mut g := g
  let mut renamed : FVarSubst := {}
  let mut ctx ← g.withContext (lemmas renamed)
  for h in hypotheses.reverse do
    let some d := (← g.getDecl).lctx.find? h | continue
    let type ← instantiateMVars d.type
    let rewritten? ← g.withContext <| observing? (simp type ctx)
    let some (result, _) := rewritten? | continue
    if result.expr == type then continue
    if result.expr.isFalse then
      let some proof := result.proof? | return none
      g.withContext do g.assign (← mkFalseElim (← g.getType) (← mkEqMP proof (mkFVar h)))
      return none
    if result.expr.isTrue then
      g := (← observing? (g.clear h)).getD g
      continue
    match result.proof? with
    | some proof =>
      let (restated, rebound) ← restateHypothesis g h result.expr proof
      g := restated
      renamed := renamed.append rebound
      unless rebound.isEmpty do ctx ← g.withContext (lemmas renamed)
    | none => g ← g.replaceLocalDeclDefEq h result.expr
  let simped ← observing? (simpGoal g ctx #[] (fvarIdsToSimp := #[]))
  return match simped with
    | some (some (_, g'), _) => some (g', renamed)
    | some (none, _) => none
    | none => some (g, renamed)

/-- `g`, a case of a proposition supposing it (`positive`) or its negation, as `this`, with
each `if` on the proposition in its hypotheses and its goal rewritten to its branch, and
nothing else: no simprocs, which would also decide what is left, as `none = some v`; the
lemmas are `simp only [if_pos this, dif_pos this]`'s, or `if_neg` and `dif_neg`'s. With the
variables the rewriting bound again (`rewriteIfsWith`). `none` if the rewriting closes the goal,
as it closes `none = none`. -/
def rewriteIfsBy (g : MVarId) (positive : Bool) : MetaM (Option (MVarId × FVarSubst)) := do
  -- Every hypothesis but the supposition, the latest `this`: an earlier fact the text called
  -- `this`, as the claim just before the split, has its `if`s rewritten too.
  let some supposition ← g.withContext do return (← getLCtx).findFromUserName? `this
    | return some (g, {})
  let type ← instantiateMVars supposition.type
  let some condition := if positive then some type else type.not?
    | return some (g, {})
  let congrTheorems ← getSimpCongrTheorems
  -- `if_pos this`, as `simp only` takes it: over the condition's decision and the branches.
  let lemmas (renamed : FVarSubst) : MetaM Simp.Context := do
    let this := renamed.get supposition.fvarId
    let condition := renamed.apply condition
    let mut theorems ← simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
    for name in (if positive then [``if_pos, ``dif_pos] else [``if_neg, ``dif_neg]) do
      let proof ← withLocalDeclD `h (mkApp (mkConst ``Decidable) condition) fun h =>
        mkLambdaFVars #[h] (mkApp3 (mkConst name [mkLevelParam `u]) condition h this)
      theorems ← theorems.add (.other name) #[`u] proof
    Simp.mkContext (simpTheorems := #[theorems]) (congrTheorems := congrTheorems)
  rewriteIfsWith g lemmas supposition.fvarId

/-- The applications of `ite` and `dite` in `e`, outermost first. -/
partial def ifApplications (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  let found := if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then found.push e else found
  match e with
  | .app f a => ifApplications a (ifApplications f found)
  | .lam _ t b _ | .forallE _ t b _ => ifApplications b (ifApplications t found)
  | .letE _ t v b _ => ifApplications b (ifApplications v (ifApplications t found))
  | .mdata _ b | .proj _ _ b => ifApplications b found
  | _ => found

/-- The lemmas that reduce the `if`s of `g`'s hypotheses and goal whose conditions `g` decides:
for `if c then a else b`, `if_pos h` where a hypothesis `h` states `c`, or where `c` is `x = x`,
`if_pos rfl`, and `if_neg h` where `h` states `¬ c`; so too `dif_pos` and `dif_neg`. As a branch
of a definition knows the conditions it tests, which Lean's functional cases principle states
of it but leaves its value's `if`s unreduced. The lemmas as `rewriteIfsWith`
takes them, of the variables restatements bound again; `none` if `g` decides none. -/
def decidedIfs (g : MVarId) : MetaM (Option (FVarSubst → MetaM Simp.Context)) :=
    g.withContext do
  let lctx ← getLCtx
  let known ← lctx.decls.toArray.filterMapM fun d? => do
    let some d := d? | return none
    if d.isImplementationDetail then return none
    unless ← isProp d.type do return none
    return some (d.fvarId, ← instantiateMVars d.type)
  let types := (← lctx.decls.toArray.filterMapM fun d? => do
      let some d := d? | return none
      if d.isImplementationDetail then return none
      return some (← instantiateMVars d.type)).push (← instantiateMVars (← g.getType))
  let mut proofs : Array Expr := #[]
  for type in types do
    for e in ifApplications type do
      if e.hasLooseBVars then continue
      let args := e.getAppArgs
      let c := args[1]!
      let dependent : Bool := e.isAppOfArity ``dite 5
      let byRfl? : MetaM (Option Expr) := do
        let some (_, a, b) := c.eq? | return none
        unless a == b do return none
        return some (← mkEqRefl a)
      let pos? ← match known.find? (·.2 == c) with
        | some (h, _) => pure (some (mkFVar h))
        | none => byRfl?
      let lemma? ← match pos? with
        | some hc => pure (some (mkAppN (mkConst (if dependent then ``dif_pos else ``if_pos)
            e.getAppFn.constLevels!) #[c, args[2]!, hc, args[0]!, args[3]!, args[4]!]))
        | none => match known.find? (·.2 == mkNot c) with
          | some (h, _) => pure (some (mkAppN (mkConst (if dependent then ``dif_neg else ``if_neg)
              e.getAppFn.constLevels!) #[c, args[2]!, mkFVar h, args[0]!, args[3]!, args[4]!]))
          | none => pure none
      if let some lemma := lemma? then
        if ← isTypeCorrect lemma then proofs := proofs.push lemma
  if proofs.isEmpty then return none
  return some fun renamed => do
    let mut theorems : SimpTheorems := {}
    for (proof, i) in proofs.zipIdx do
      theorems ← theorems.add (.other (.mkSimple s!"decided_{i}")) #[] (renamed.apply proof)
    Simp.mkContext (simpTheorems := #[theorems])

/-- The cases of how `value`, an application of a definition, was computed: `Rule.computation`
around the definition's functional cases principle, each case marked `Rule.case k` after the
branch's binders and the hypotheses generalized, restated, and left open for a `Case`; a case a
hypothesis makes visibly impossible omitted. -/
def computeCases (ref : Syntax) (value : Expr) : TacticM Unit := withMainContext do
  let value ← instantiateMVars value
  let .const f _ := value.getAppFn
    | throwErrorAt ref m!"the text considers how{indentExpr value}\nwas computed, but it applies \
        no definition"
  -- The principle realized where `f` is defined, or, for a definition of this module, here

  let elimName ← try casesPrincipleFor f catch e => throwErrorAt ref e.toMessageData
  let shape ← Cases.computationShape elimName
  let args := value.getAppArgs
  unless args.size == shape.callPos.size do
    throwErrorAt ref m!"{f} is applied to {args.size} argument(s), but its cases are of \
      {shape.callPos.size}"
  -- The binders of the principle each argument of the application instantiates.
  let argumentOf (position : Nat) : Option Expr :=
    (shape.callPos.idxOf? position).bind (args[·]?)
  let targets := shape.targetPos.filterMap argumentOf
  if shape.targetPos.isEmpty then
    throwErrorAt ref m!"{f} matches on none of its arguments: its cases are those of the \
      propositions it tests, `We consider the cases p and ¬ p`"
  unless targets.size == shape.targetPos.size && targets.all (·.isFVar) do
    throwErrorAt ref m!"the cases of how{indentExpr value}\nwas computed take apart the \
      arguments {f} matches on, which must be variables: name each value first"
  let targetIds := targets.map (·.fvarId!)
  let fixed := (List.range shape.motivePos).toArray.filterMap argumentOf
  unless fixed.size == shape.motivePos do
    throwErrorAt ref m!"{f}'s principle has an argument its application does not give"
  unless targetIds.toList.eraseDups.length == targetIds.size &&
      fixed.all (fun x => !x.hasAnyFVar targetIds.contains) do
    throwErrorAt ref m!"the arguments {f} matches on are distinct variables that its other \
      arguments do not mention"
  let goal ← getMainGoal
  let target ← goal.getType
  let α ← inferType value
  let inner ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
  goal.assign (mkApp4 (mkConst ``Rule.computation [← getLevel α]) α value target inner)
  let others := (← getGoals).drop 1
  -- What mentions the computation or an argument it takes apart, generalized: reverted here and
  -- introduced again, restated, in each case.
  let mut dependent := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || targetIds.contains d.fvarId then continue
    let type ← instantiateMVars d.type
    if type.hasAnyFVar targetIds.contains || (← kabstract type value).hasLooseBVars then
      dependent := dependent.push d.fvarId
  let (reverted, g) ← inner.mvarId!.revert dependent (preserveOrder := true)
  g.withContext do
    let generalized ← instantiateMVars (← g.getType)
    -- The motive: the goal with the computation its value, and each argument taken apart its
    -- target.
    let abstracted ← kabstract generalized value
    let motive ← withTargets targets 0 #[] fun xs => do
      let α' := (← inferType value).replaceFVars targets xs
      withLocalDeclD `value α' fun v => do
        mkLambdaFVars (xs.push v) ((abstracted.instantiate1 v).replaceFVars targets xs)
    unless ← isTypeCorrect motive do
      throwErrorAt ref m!"the cases of how{indentExpr value}\nwas computed cannot restate the \
        goal and the hypotheses that mention it"
    let elim ← mkConstWithFreshMVarLevels elimName
    let (metas, _, conclusion) ← forallMetaTelescopeReducing (← inferType elim)
    for (position, arg) in shape.callPos.zip args do
      unless ← isDefEq metas[position]! arg do
        throwErrorAt ref m!"{f}'s principle does not apply to{indentExpr value}"
    -- Each case as the principle states it, its motive not yet given: what the branch's
    -- patterns make the arguments, and the value it computes.
    let minors := metas.extract (shape.motivePos + 1) (shape.motivePos + 1 + shape.cases.size)
    let raw ← minors.mapM fun m => inferType m
    unless ← isDefEq metas[shape.motivePos]! motive do
      throwErrorAt ref m!"{f}'s principle does not take the goal as its motive"
    unless ← isDefEq conclusion generalized do
      throwErrorAt ref m!"{f}'s principle does not prove the goal"
    let elimApp ← instantiateMVars (mkAppN elim metas)
    g.assign elimApp
    let caseLctx ← eraseWithDependents (← getLCtx) targetIds
    let mut opened := #[]
    for ((minor, rawType), k) in (minors.zip raw).zipIdx do
      let (name, count) := shape.cases[k]!
      let type ← instantiateMVars (← inferType minor)
      let caseGoal? ← introduceCase type count reverted.size caseLctx fun binders caseTarget => do
        let tag := Name.mkSimple s!"case_{name}"
        let proof ← mkFreshExprSyntheticOpaqueMVar caseTarget tag
        let alt ← computationAlt rawType binders count name
        let marked (body : Expr) := mkApp3 (mkConst ``Rule.case) (mkNatLit k) caseTarget body
        -- The `if`s whose conditions the branch decides, reduced, where Lean's principle leaves
        -- them: the case's text begins after, at `Rule.reduced`.
        let mut rest := proof
        let mut alt := alt
        let names ← alt.premises.mapM fun p => p.fvarId!.getUserName
        if let some lemmas ← decidedIfs proof.mvarId! then
          let some (g', renamed) ← rewriteIfsWith proof.mvarId! lemmas none
            | omittedCases.modify (·.push (proof.mvarId!, alt, .closed))
              return (marked (mkApp2 (mkConst ``Rule.reduced) caseTarget
                (mkApp2 (mkConst ``Rule.omitted) caseTarget proof)), none)
          alt := alt.applyFVarSubst renamed
          rest ← g'.withContext do
            let target ← g'.getType
            let rest ← mkFreshExprSyntheticOpaqueMVar target tag
            g'.assign (mkApp2 (mkConst ``Rule.reduced) target rest)
            pure rest
        -- What the case knows, in its reduced context: each hypothesis restated is the one of
        -- its name there.
        let premises ← rest.mvarId!.withContext do
          let lctx ← getLCtx
          return (alt.premises.zip names).filterMap fun (p, name) =>
            if lctx.contains p.fvarId! then some p else (lctx.findFromUserName? name).map (·.toExpr)
        alt := { alt with premises }
        let restTarget ← rest.mvarId!.getType
        let probe ← rest.mvarId!.withContext (mkFreshExprSyntheticOpaqueMVar restTarget tag)
        if let some refuting ← refuteByHypothesis? probe.mvarId! then
          rest.mvarId!.assign (mkApp2 (mkConst ``Rule.omitted) restTarget probe)
          omittedCases.modify (·.push (probe.mvarId!, alt, .refuted refuting))
          return (marked proof, none)
        openCases.modify (·.insert rest.mvarId! (k, alt))
        return (marked proof, some rest.mvarId!)
      minor.mvarId!.assign caseGoal?.1
      if let some opened' := caseGoal?.2 then opened := opened.push opened'
    analyses.modify (·.push { cases := opened })
    setGoals (opened.toList ++ others)
where
  /-- `k` with a variable for each of `targets` in turn, its type the target's with those before
  it replaced. -/
  withTargets {β : Type} (targets : Array Expr) (i : Nat) (xs : Array Expr)
      (k : Array Expr → MetaM β) : MetaM β := do
    if h : i < targets.size then
      let x := targets[i]
      let type := (← inferType x).replaceFVars (targets.extract 0 i) xs
      withLocalDeclD (← x.fvarId!.getUserName) type fun y => withTargets targets (i + 1) (xs.push y) k
    else k xs
  /-- A case's proof: `fun` over the branch's `count` own binders, inaccessible, and the
  `generalized` hypotheses introduced again under their names, around `k`'s mark, in the case's
  context `lctx` without the arguments taken apart. -/
  introduceCase {β : Type} (type : Expr) (count generalized : Nat) (lctx : LocalContext)
      (k : Array Expr → Expr → MetaM (Expr × β)) : MetaM (Expr × β) := do
    let rec bind (i : Nat) (type : Expr) (binders : Array Expr) : MetaM (Expr × β) := do
      if i < count + generalized then
        let .forallE n domain body bi ← whnfD type
          | throwError "a case of the principle binds less than it should"
        let n ← if i < count then mkFreshUserName n else pure n
        withLocalDecl n bi domain fun x => bind (i + 1) (body.instantiate1 x) (binders.push x)
      else
        -- The definitions the branch makes before its value substituted.
        let caseTarget := Cases.zetaHead (← instantiateMVars type)
        let current ← getLCtx
        -- The case's context: `lctx`, the arguments taken apart gone, and what the case binds.
        let caseLctx := binders.foldl (fun l x => match current.find? x.fvarId! with
          | some d => l.addDecl d
          | none => l) lctx
        let (marked, result) ← withLCtx caseLctx (← getLocalInstances) (k binders caseTarget)
        return (← mkLambdaFVars binders marked, result)
    bind 0 type #[]
  /-- The case of the branch `name`, from the principle's statement of it `rawType`, its motive
  unassigned there, with `binders` for what it binds. -/
  computationAlt (rawType : Expr) (binders : Array Expr) (count : Nat) (name : Name) :
      MetaM Cases.Alt := do
    let own := binders.extract 0 count
    let conclusion := Cases.zetaHead (← instantiateForall rawType own)
    let concluded ← conclusion.getAppArgs.mapM instantiateMVars
    return { name, value := concluded.back?.getD (mkConst ``Unit.unit), binders := own,
             hypothesisFor := own.map fun _ => none, isHypothesis := own.map fun _ => false,
             premises := binders, isExplicit := own.map fun _ => true,
             values := concluded.pop, isComputation := true }

@[tactic computationSentence] def elabComputation : Tactic := fun stx => withMainContext do
  computeCases stx (← instantiateMVars (← classically (elabTerm stx[3] none)))

/-- A claim of a simultaneous induction, `(a) p`, a line of the sentence's own: its label, then the
statement, which ends before the next line at or left of the label. -/
syntax simultaneousClaim := ppLine withPosition("(" ident ")" ppSpace formula)

/-- A claim's binders are its motive's, which a simultaneous induction binds whether its statement
mentions them or not, as the value each claim binds where the claims are the goal's parts, `(h :
Ev n)`: Lean's unused-variables linter is silent on them. -/
@[unused_variables_ignore_fn]
def ignoreUnusedInClaims : Lean.Linter.IgnoreFunction := fun _ stack _ =>
  stack.any fun (s, _) => s.getKind == ``Arta.simultaneousClaim

/-- What a simultaneous induction proving the goal's parts is on: `the derivations of Ev n and Od
n`, the judgments its claims concern, in the order the claims first concern them, each once, their
variables those the claims bind. -/
syntax derivationsSubject := atomic(&"the" &"derivations" &"of") caseItem
  (((", " (&"and")?) <|> &"and") caseItem)*

/-- What a simultaneous induction by a principle the text cites is on: the values the principle
takes, named as an induction names them, then `using P`. -/
syntax principleSubject := caseItem (inductionTarget)* " using " ident

/-- What a simultaneous induction is on: a variable in scope, `h`; the derivations of the
judgments its claims concern (`derivationsSubject`); or the values a cited principle takes
(`principleSubject`). -/
syntax simultaneousSubject := derivationsSubject <|> atomic(principleSubject) <|> ident

/--
`We prove the following simultaneously, by induction on h:`, then the claims, each on a line of
the sentence's own, `(a) ∀ n (h : Even n), P n h`, `(b) ∀ n (h : Odd n), Q n h`: simultaneous
induction on `h`, a value of one of mutually inductive types, or of a nested inductive type, by
its type's recursor, which has a motive for each of the types. Each claim is
the statement of one type's motive for every value of it, its leading binders the type's
indices and the value; one of them, at `h`, is the goal; a type no claim concerns has `True` for
its motive, and its cases need no text. The proof goes on with a `Case` for each rule of every
type a claim concerns, `Case Even.succ hm`, the rule named as for an induction, qualified where
two types have rules of one name; each case proves the claim its rule's type concerns, and has an
induction hypothesis for each field of a type a claim concerns, cited by its claim's label, `By
(b) for hm, …`. `We prove the following simultaneously, by induction on the derivations of Even n
and Odd n:` makes the claims the parts of the goal, `(a) ∀ n, Even n → P n`: the head names the
judgments the claims concern, in the order they first concern them, each once; the goal is the
claims' conjunction, in order; each is proved by its type's recursor, as a library `mutual`
block's theorems are one result's parts; and several parts may concern one type.
`We prove the following simultaneously, by induction on next, s and f using
Skeleton.toTermAt.induct:` is the same induction by a principle the text cites with a motive for
each claim, as a mutual definition's functional induction has one for each function: the head
names the values it takes, in its order, each a variable; each claim states one motive for every
value of its binders; the claim of the motive the principle concludes, at the values, is the goal;
and a `Case` names each rule of a claimed motive by the principle's name for it, `Case case32 n
kind …`, its hypotheses for no single field, cited together as the induction hypotheses. Its
parameters before its motives are the goal's, as for one motive.
-/
syntax (name := simultaneousInduction) (priority := high)
  (&"We" <|> &"we") &"prove" &"the" &"following" &"simultaneously" "," &"by" &"induction" &"on"
  simultaneousSubject ":" (simultaneousClaim)+ : arta_sentence

/-- What a simultaneous induction's head says it is on (`simultaneousSubject`). -/
inductive SimultaneousSubject where
  /-- A variable in scope, by its type's recursor. -/
  | value (x : Syntax)
  /-- The judgments whose derivations its claims concern, the claims the goal's parts. -/
  | derivations (judgments : Array Syntax)
  /-- The values a principle the text cites takes, and the principle. -/
  | principle (targets : Array Syntax) (principle : Syntax)

/-- What a simultaneous induction's head says it is on. -/
def simultaneousSubjectOf (stx : Syntax) : SimultaneousSubject :=
  let subject := stx[9][0]
  if subject.isIdent then .value subject
  else if subject.getKind == ``Arta.principleSubject then
    .principle (#[subject[0]] ++ subject[1].getArgs.map (inductionTargetParts · |>.2)) subject[3]
  else .derivations (#[subject[3]] ++ subject[4].getArgs.map (·.getArgs.back!))

/-- The claims of a simultaneous induction, each its label and statement. -/
def simultaneousClaims (stx : Syntax) : Array (Name × Syntax) :=
  stx[11].getArgs.map fun c => (c[1].getId, c[3])

/-- What a recursor's rule `j` is, read off its statement with the motives not yet given: how
many binders it has, the motive it concludes, by number, and, for each binder, the motive it is
an induction hypothesis of, if it is one. -/
def ruleMotives (motives : Array Expr) (rawType : Expr) : MetaM (Nat × Option Nat × Array (Option Nat)) :=
  forallTelescopeReducing rawType fun ys conclusion => do
    let concludes := motives.findIdx? (· == conclusion.getAppFn)
    let hypotheses ← ys.mapM fun y => do
      forallTelescopeReducing (← inferType y) fun _ c => pure (motives.findIdx? (· == c.getAppFn))
    return (ys.size, concludes, hypotheses)

/-- The claims of a simultaneous induction by `r`, matched to its motives `motives`, each motive
then assigned: for each motive, the labels of the claims that concern its type, in order, and the
motive, `fun is x => p` for the claim `∀ is x, p`, or, where several claims concern one type, the
conjunction of theirs, `fun is x => p ∧ q`; none for a type no claim concerns, whose motive is
`True` of every value; and, in the text's order, each claim's motive, by number, and the claim.
Where the claims are the goal's parts (`parts`), several may concern one type. A principle's
motives may share a type, as a mutual definition's functions on one type do: its claims state them
in the principle's order, each a motive after the one before (`r.ruleNames` nonempty). -/
def assignClaimMotives (stx : Syntax) (r : Cases.SimultaneousElim) (motives : Array Expr)
    (parts : Bool) :
    TacticM (Array (Array Char) × Array Nat × Array (Syntax × Expr)) := do
  let motiveTypes ← motives.mapM fun m => do instantiateMVars (← inferType m)
  -- Each claim, the statement of the motive of the type its value is of, or of its part.
  let mut labels : Array (Array Char) := Array.replicate r.numMotives #[]
  let mut stated : Array (Array Expr) := Array.replicate r.numMotives #[]
  let mut order := #[]
  let mut claims := #[]
  let ordered := !r.ruleNames.isEmpty
  for (label, claimStx) in simultaneousClaims stx do
    let some c := label.toString.toList.head? | throwErrorAt claimStx "a claim's label is a letter"
    unless label.toString.length == 1 do throwErrorAt claimStx "a claim's label is a letter"
    let claim ← elabProposition claimStx
    let mut found := false
    let first := if ordered then (order.back?.map (· + 1)).getD 0 else 0
    for i in [first:r.numMotives] do
      if !parts && !labels[i]!.isEmpty then continue
      let arity ← forallTelescopeReducing motiveTypes[i]! fun ys _ => pure ys.size
      let candidate? ← forallBoundedTelescope claim arity fun ys body => do
        unless ys.size == arity do return none
        let motive ← mkLambdaFVars ys body
        let saved ← saveState
        if ← isDefEq (← inferType motive) motiveTypes[i]! then
          return some motive
        saved.restore
        return none
      if let some motive := candidate? then
        labels := labels.modify i (·.push c)
        stated := stated.modify i (·.push motive)
        order := order.push i
        claims := claims.push (claimStx, claim)
        found := true
        break
    unless found do
      throwErrorAt claimStx m!"this claim states nothing of every value of a type of the \
        induction, `∀ is (x : T is), p`, its binders a type's indices and a value of it, or it \
        states it of a type an earlier claim concerns:{indentExpr claim}"
  -- The motives: the claims, their conjunction where several concern one type, and `True` of
  -- every value of a type no claim concerns.
  for i in [:r.numMotives] do
    let motive ← match stated[i]!.toList with
      | [] => forallTelescopeReducing motiveTypes[i]! fun ys _ =>
          mkLambdaFVars ys (mkConst ``True)
      | [m] => pure m
      | first :: _ => lambdaTelescope first fun ys _ =>
          mkLambdaFVars ys (Cases.conjunctionOf (stated[i]!.toList.map (·.beta ys)))
    unless ← isDefEq motives[i]! motive do
      throwErrorAt stx m!"a claim is not a motive of {r.name}"
  return (labels, order, claims)

/-- A rule's proof: `fun` over its `count` binders, inaccessible, around `k`'s mark in the case's
context `lctx`, for a rule of a claimed type; and for another, `True` proved. Each hypothesis of a
motive several claims share, its binder `i` with `parts` claims, is split into them after the
rule's binders, each `let` its part of the hypothesis (`Cases.simultaneousAltOf`). -/
def simultaneousCaseOf (type : Expr) (count : Nat) (lctx : LocalContext) (claimedRule : Bool)
    (splits : Array (Nat × Nat))
    (k : Array Expr → Expr → MetaM (Expr × MVarId)) : MetaM (Expr × Option MVarId) := do
  let rec bind (i : Nat) (type : Expr) (binders : Array Expr) : MetaM (Expr × Option MVarId) := do
    if i < count then
      let .forallE n domain body bi ← whnfD type
        | throwError "a rule of the recursor binds less than it should"
      withLocalDecl (← mkFreshUserName n) bi domain fun x =>
        bind (i + 1) (body.instantiate1 x) (binders.push x)
    else
      let caseTarget ← instantiateMVars type
      unless claimedRule do return (← mkLambdaFVars binders (mkConst ``True.intro), none)
      let parts ← splits.flatMapM fun (b, n) => do
        let some h := binders[b]? | throwError "a rule of the recursor binds no hypothesis {b}"
        Cases.splitConjunction h (← instantiateMVars (← inferType h)).headBeta n
      withSplits parts.toList #[] fun lets => do
        let all := binders ++ lets
        let current ← getLCtx
        let caseLctx := all.foldl (fun l x => match current.find? x.fvarId! with
          | some d => l.addDecl d
          | none => l) lctx
        let (marked, g) ← withLCtx caseLctx (← getLocalInstances) (k all caseTarget)
        return (← mkLambdaFVars all marked (usedLetOnly := false), some g)
  bind 0 type #[]
where
  /-- Bind each part, its statement and proof, as a `let` of an inaccessible name. -/
  withSplits {α} : List (Expr × Expr) → Array Expr → (Array Expr → MetaM α) → MetaM α
    | [], lets, k => k lets
    | (type, value) :: rest, lets, k => do
      withLetDecl (← mkFreshUserName `ih) type value fun x => withSplits rest (lets.push x) k

/-- The cases of a simultaneous induction by `r`, applied as `recApp`, its rules the minor
premises `minors`, as `rules` describes them (`ruleMotives`), each in the context `caseLctx`: each
rule of a claimed type marked `Rule.case j` after its binders and left open for a `Case`, its
induction hypotheses named after their claims; each other rule `True` proved. The cases left open,
in order. -/
def openSimultaneousCases (r : Cases.SimultaneousElim) (recApp : Expr) (minors : Array Expr)
    (rules : Array (Nat × Option Nat × Array (Option Nat))) (labels : Array (Array Char))
    (caseLctx : LocalContext) : TacticM (Array MVarId) := do
  let mut opened := #[]
  for ((minor, (count, concludes, hypotheses)), j) in (minors.zip rules).zipIdx do
    let type ← instantiateMVars (← inferType minor)
    let claimedRule := concludes.any (!labels[·]!.isEmpty)
    -- The hypotheses of motives several claims share, by binder, and how many claims share each.
    let splits := hypotheses.zipIdx.filterMap fun (k?, b) => k?.bind fun k =>
      let n := labels[k]!.size
      if n > 1 then some (b, n) else none
    let (proof, open?) ← simultaneousCaseOf type count caseLctx claimedRule splits
      fun binders caseTarget => do
        let alt ← Cases.simultaneousAltOf recApp r j binders labels
        let proof ← mkFreshExprSyntheticOpaqueMVar caseTarget (.mkSimple s!"case_{alt.name}")
        openCases.modify (·.insert proof.mvarId! (j, alt))
        return (mkApp3 (mkConst ``Rule.case) (mkNatLit j) caseTarget proof, proof.mvarId!)
    minor.mvarId!.assign proof
    if let some g := open? then opened := opened.push g
  return opened

/-- The judgment a simultaneous induction's head names, `Ev n`, abstracted over the variables
the claims bind, its names not in scope, `fun n => Ev n`. -/
def elabJudgment (stx : Syntax) : TermElabM Expr :=
  withOptions (fun o => (o.setBool `autoImplicit true).setBool `relaxedAutoImplicit true) do
    Term.withAutoBoundImplicit do
      let judgment ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
      instantiateMVars (← mkLambdaFVars xs (← instantiateMVars judgment))

/-- Simultaneous induction proving the parts of the goal: the head names the
judgments, `judgments`, whose derivations the claims concern, of one block of mutually inductive
types or of a nested inductive type, and the goal is the conjunction of the claims, in
order. `Rule.simultaneousParts` around that conjunction's proof, each claim by its type's recursor,
the block's recursors applied to the same motives, the claims and `True`, and the same cases, each
case of a claimed type marked `Rule.case j` and left open for a `Case`. -/
def induceParts (stx : Syntax) (judgments : Array Syntax) : TacticM Unit := withMainContext do
  let x := stx[9]
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some firstStx := judgments[0]? | throwErrorAt x "the head names no judgment"
  -- The judgments, each abstracted over the variables the claims bind, `fun n => Ev n`.
  let named ← judgments.mapM fun j => do
    try elabJudgment j catch e => throwErrorAt j e.toMessageData
  -- The block: the type of the first judgment that is one of mutually inductive types or a nested
  -- one, as a type it nests, `List Sentence`, is not, and its parameters, which the claims share.
  let mut block? : Option (RecursorVal × Syntax × Array Expr × Array FVarId) := none
  for (judgment, jStx) in named.zip judgments do
    let (typeName?, typeArgs, bound) ← lambdaTelescope judgment fun ys body => do
      let body ← whnfD body
      return (body.getAppFn.constName?, body.getAppArgs, ys.map (·.fvarId!))
    let some typeName := typeName?
      | throwErrorAt jStx m!"the derivations of this judgment are of no inductive type:\
          {indentExpr judgment}"
    if let some r ← try some <$> Cases.simultaneousRecursorOf typeName m!"{typeName}"
        catch _ => pure none then
      block? := some (r, jStx, typeArgs, bound)
      break
  let some (r, blockStx, typeArgs, bound) := block?
    | throwErrorAt firstStx m!"none of the judgments the head names is of mutually inductive types \
        or a nested inductive type, whose induction is simultaneous"
  let params := typeArgs.extract 0 r.numParams
  if params.any (fun p => bound.any (p.containsFVar ·)) then
    throwErrorAt blockStx m!"the parameters of this judgment are variables the claims bind, but \
      the claims of a simultaneous induction share the block's parameters"
  let recConst ← mkConstWithFreshMVarLevels r.name
  let (metas, _, _) ← forallMetaTelescopeReducing (← inferType recConst)
  for (m, p) in (metas.extract 0 r.numParams).zip params do
    unless ← isDefEq m p do
      throwErrorAt x m!"the recursor {r.name} does not apply to the claims' parameters"
  let firstMinor := r.numParams + r.numMotives
  let motives := metas.extract r.numParams firstMinor
  let minors := metas.extract firstMinor (firstMinor + r.numMinors)
  -- Each rule as the recursor states it, the motives not yet given.
  let rules ← minors.mapM fun m => do ruleMotives motives (← inferType m)
  let (labels, order, claims) ← assignClaimMotives stx r motives true
  -- The head names the judgment of each motive the claims concern, in the order they first
  -- concern it, each once.
  let concerned := order.toList.eraseDups
  -- Each read off the first claim that concerns the motive, under the claim's own names.
  let subjects ← concerned.mapM fun k => do
    let some i := order.idxOf? k | throwError "no claim concerns motive {k}"
    let arity ← forallTelescopeReducing (← instantiateMVars (← inferType motives[k]!))
      fun ys _ => pure ys.size
    forallBoundedTelescope claims[i]!.2 arity fun ys _ => do
      let some value := ys.back? | throwError "a claim binds no value"
      mkLambdaFVars ys.pop (← inferType value)
  let shown (es : List Expr) : MetaM String := do
    return " and ".intercalate (← es.mapM fun e =>
      lambdaTelescope e fun _ b => return toString (← ppExpr b))
  let mismatch : TacticM Unit := do
    throwErrorAt x m!"the claims concern the derivations of {← shown subjects}, in the order they \
      first concern them, but the head names those of {← shown named.toList}: name each claim's \
      judgment, once, in that order"
  unless subjects.length == named.size do mismatch
  for (subject, judgment) in subjects.zip named.toList do
    unless ← isDefEq subject judgment do mismatch

  -- The goal: the conjunction of the claims, in order.
  unless ← isDefEq target (Cases.conjunctionOf (claims.toList.map (·.2))) do
    let some parts ← Cases.conjunctsUpTo? target claims.size
      | if (← Cases.partsOf target claims.size).isSome then
          throwErrorAt x m!"the goal states the claims under parameters they share:\
            {indentExpr target}\nintroduce them first, as `Let k : ℕ`, so that the claims are \
            the goal's parts"
        throwErrorAt x m!"the claims of an induction on their derivations are the parts of the goal, \
          but the goal is not a conjunction of {claims.size} parts:{indentExpr target}"
    for ((claimStx, claim), part) in claims.zip parts.toArray do
      unless ← isDefEq claim part do
        throwErrorAt claimStx m!"this claim is not the goal's part in its place:{indentExpr claim}\n\
          the part is{indentExpr part}"
    throwErrorAt x m!"the claims are not the parts of the goal{indentExpr target}"
  let recApp := mkAppN recConst metas
  let opened ← openSimultaneousCases r recApp minors rules labels (← getLCtx)
  -- Each claim by its type's recursor, applied to the same motives and cases: where several
  -- claims concern the type, its part of what the recursor proves of each value.
  let recursors ← Cases.blockRecursors r
  let levels := (← instantiateMVars recConst).constLevels!
  let args ← (metas.extract 0 (firstMinor + r.numMinors)).mapM instantiateMVars
  let mut partProofs := #[]
  for ((k, (_, claim)), i) in (order.zip claims).zipIdx do
    let recursorApp := mkAppN (mkConst recursors[k]! levels) args
    let shared := labels[k]!.size
    if shared ≤ 1 then
      partProofs := partProofs.push recursorApp
    else
      let place := (order.extract 0 i).count k
      let arity ← forallTelescopeReducing (← instantiateMVars (← inferType motives[k]!))
        fun ys _ => pure ys.size
      partProofs := partProofs.push (← forallBoundedTelescope claim arity fun ys _ => do
        let whole := mkAppN recursorApp ys
        let parts ← Cases.splitConjunction whole (← instantiateMVars (← inferType whole)).headBeta
          shared
        mkLambdaFVars ys parts[place]!.2)
  let proofs := partProofs.toList
  let some parts ← Cases.conjunctsUpTo? target proofs.length
    | throwErrorAt x m!"the goal is not a conjunction of {proofs.length} parts"
  let others := (← getGoals).drop 1
  goal.assign (mkApp2 (mkConst ``Rule.simultaneousParts) target
    (Cases.conjunctionProof parts proofs))
  analyses.modify (·.push { cases := opened, induction := true })
  Hygiene.recordInductionCases opened (← Hygiene.siteOf (← getRef) .missing)
  setGoals (opened.toList ++ others)

/-- What a split on `values` records it is on: the value, or the values as nested pairs, in order
(`ArtaSemantics.Term.targets`). -/
def splitMarker (values : Array Expr) : MetaM Expr := do
  let some last := values.back? | throwError "a split is on no value"
  (values.pop).foldrM (fun v rest => mkAppM ``PProd.mk #[v, rest]) last

/-- Simultaneous induction by the principle `principleStx` the text cites, on the values `targets`
it takes (`principleSubject`): `Rule.simultaneous` around the principle, its motives the claims
the text states, each found among them by its binders, and `True` for every motive no claim
states, whose rules are proved at once; the claim of the motive the principle concludes, at the
values, the goal; each rule of a claimed motive marked `Rule.case j` after its binders and left
open for a `Case`, named after the principle's premise. -/
def induceSimultaneouslyBy (stx : Syntax) (targets : Array Syntax) (principleStx : Syntax) :
    TacticM Unit := withMainContext do
  let values ← targets.mapM fun t => do
    let v ← instantiateMVars (← elabTerm t none)
    unless v.isFVar do
      throwErrorAt t m!"an induction by a principle is on variables, but{indentExpr v}\nis not \
        one; name its value first"
    pure v
  let name ← realizeGlobalConstNoOverloadWithInfo principleStx
  let r ← try Cases.SimultaneousElim.ofPrinciple name
    catch e => throwErrorAt principleStx e.toMessageData
  unless r.numTargets == values.size do
    throwErrorAt principleStx m!"{name} takes {r.numTargets} value(s), but the text names \
      {values.size}"
  let goal ← getMainGoal
  let target ← goal.getType
  let principle ← mkConstWithFreshMVarLevels name
  let (metas, _, conclusion) ← forallMetaTelescopeReducing (← inferType principle)
  let firstMinor := r.numParams + r.numMotives
  let motives := metas.extract r.numParams firstMinor
  let minors := metas.extract firstMinor (firstMinor + r.numMinors)
  let rules ← minors.mapM fun m => do ruleMotives motives (← inferType m)
  let (labels, _, _) ← assignClaimMotives stx r motives false
  -- The goal: the claim of the motive the principle concludes, at the values.
  for (m, v) in (metas.extract (firstMinor + r.numMinors) metas.size).zip values do
    unless ← isDefEq m v do
      throwErrorAt principleStx m!"{name} does not apply to{indentExpr v}"
  let some k := motives.findIdx? (· == conclusion.getAppFn)
    | throwErrorAt principleStx m!"{name} concludes no motive"
  if labels[k]!.isEmpty then
    throwErrorAt stx m!"no claim states the motive {name} concludes, whose claim at the values is \
      the goal"
  unless ← isDefEq conclusion target do
    throwErrorAt stx m!"the claim of the motive {name} concludes, at the values, \
      is{indentExpr (← instantiateMVars conclusion)}\nnot the goal{indentExpr target}"
  -- Its parameters, as a definition's fixed arguments in its functional induction, are those of
  -- the goal's call of the definition at the values, if its claim makes one.
  try Cases.assignFixedFromCall name (metas.extract 0 r.numParams) values target
  catch e => throwErrorAt principleStx e.toMessageData
  for p in metas.extract 0 r.numParams do
    if (← instantiateMVars p).hasExprMVar then
      throwErrorAt principleStx m!"the goal does not determine {name}'s parameters before its \
        motives: the induction takes them from the goal's call of the definition at the values \
        it is on, or from their types, and neither gives them"
  let marker ← splitMarker values
  let α ← inferType marker
  -- The cases' context: the values, and what depends on them, gone.
  let caseLctx ← eraseWithDependents (← getLCtx) (values.map (·.fvarId!))
  let others := (← getGoals).drop 1
  let opened ← openSimultaneousCases r (mkAppN principle metas) minors rules labels caseLctx
  let app ← instantiateMVars (mkAppN principle metas)
  goal.assign (mkApp4 (mkConst ``Rule.simultaneous [← getLevel α]) α marker target app)
  analyses.modify (·.push { cases := opened, induction := true })
  Hygiene.recordInductionCases opened (← Hygiene.siteOf (← getRef) .missing)
  setGoals (opened.toList ++ others)

/-- Simultaneous induction on the variable `stx[9]`: `Rule.simultaneous` around its type's
recursor, its motives the claims the text states, each the statement of one type's motive, and
`True` for every type no claim concerns, whose cases are proved at once; each case of a claimed
type marked `Rule.case j` after its rule's binders and left open for a `Case`, its induction
hypotheses named after their claims. Where `stx[9]` names no variable in scope, the claims are the
parts of the goal (`induceParts`). -/
def induceSimultaneously (stx : Syntax) : TacticM Unit := withMainContext do
  let x ← match simultaneousSubjectOf stx with
    | .derivations judgments => return ← induceParts stx judgments
    | .principle targets principle => return ← induceSimultaneouslyBy stx targets principle
    | .value x => pure x
  if ((← getLCtx).findFromUserName? x.getId).isNone then
    throwErrorAt x m!"{x.getId} is no variable in scope: where the claims are the goal's parts, the \
      head names their derivations, `by induction on the derivations of Ev n and Od n`"
  let h ← instantiateMVars (← elabTerm x none)
  unless h.isFVar do
    throwErrorAt x m!"simultaneous induction is on a variable, but{indentExpr h}\nis not one"
  let r ← try Cases.simultaneousRecursor h catch e => throwErrorAt x e.toMessageData
  let goal ← getMainGoal
  let target ← goal.getType
  let hType ← whnfD (← inferType h)
  let typeArgs := hType.getAppArgs
  let recConst ← mkConstWithFreshMVarLevels r.name
  let (metas, _, conclusion) ← forallMetaTelescopeReducing (← inferType recConst)
  for (m, p) in (metas.extract 0 r.numParams).zip (typeArgs.extract 0 r.numParams) do
    unless ← isDefEq m p do throwErrorAt x m!"the recursor {r.name} does not apply to {h}"
  let firstMinor := r.numParams + r.numMotives
  let motives := metas.extract r.numParams firstMinor
  let minors := metas.extract firstMinor (firstMinor + r.numMinors)
  -- Each rule as the recursor states it, the motives not yet given.
  let rules ← minors.mapM fun m => do ruleMotives motives (← inferType m)
  let (labels, _, _) ← assignClaimMotives stx r motives false
  -- The goal: the claim of `h`'s type, at `h`.
  let majors := metas.extract (firstMinor + r.numMinors) metas.size
  for (m, v) in majors.zip (typeArgs.extract r.numParams typeArgs.size |>.push h) do
    unless ← isDefEq m v do throwErrorAt x m!"the recursor {r.name} does not apply to {h}"
  let some k := motives.findIdx? (· == conclusion.getAppFn)
    | throwErrorAt x m!"the recursor {r.name} concludes no motive"
  if labels[k]!.isEmpty then
    throwErrorAt x m!"no claim concerns the type of {h}, whose claim at {h} is the goal"
  unless ← isDefEq conclusion target do
    throwErrorAt x m!"the claim concerning {h}'s type, at {h}, is{indentExpr (← instantiateMVars conclusion)}\nnot the goal{indentExpr target}"
  let α ← inferType h
  -- The cases' context: the value, its indices, and what depends on them, gone.
  let erased := (#[h] ++ typeArgs.extract r.numParams typeArgs.size).filter (·.isFVar)
    |>.map (·.fvarId!)
  let caseLctx ← eraseWithDependents (← getLCtx) erased
  let others := (← getGoals).drop 1
  let opened ← openSimultaneousCases r (mkAppN recConst metas) minors rules labels caseLctx
  let recApp ← instantiateMVars (mkAppN recConst metas)
  goal.assign (mkApp4 (mkConst ``Rule.simultaneous [← getLevel α]) α h target recApp)
  analyses.modify (·.push { cases := opened, induction := true })
  Hygiene.recordInductionCases opened (← Hygiene.siteOf (← getRef) .missing)
  setGoals (opened.toList ++ others)

@[tactic simultaneousInduction] def elabSimultaneous : Tactic := fun stx => induceSimultaneously stx

/-- The cases of the proposition `c`: `c`, and `¬ c`, as `We consider the cases c and ¬ c` has
them by the excluded middle, each case's `if`s on `c`, in its hypotheses and its goal, reduced
by its supposition, as Lean's `split` reduces an `if`, and the case's text beginning after, at
`Rule.reduced`. -/
def splitProposition (c : Expr) : TacticM Unit := do
  splitDisjunction (mkOr c (mkNot c)) (mkApp (mkConst ``Classical.em) c)
  let some analysis := (← analyses.get).back? | return
  let table ← openCases.get
  let mut renewed : Array (MVarId × Option MVarId) := #[]
  for g in analysis.cases do
    let some (k, alt) := table[g]? | continue
    let target ← g.getType
    let reducing ← g.withContext (mkFreshExprSyntheticOpaqueMVar target (← g.getTag))
    let some (g', renamed) ← rewriteIfsBy reducing.mvarId! (k == 0)
      | -- Its `if`s reduced, the case's goal closes: it needs no text, and is omitted, as a
        -- case its hypotheses refute is.
        g.assign (mkApp2 (mkConst ``Rule.reduced) target
          (mkApp2 (mkConst ``Rule.omitted) target reducing))
        omittedCases.modify (·.push (g, alt, .closed))
        openCases.modify (·.erase g)
        renewed := renewed.push (g, none)
        continue
    -- The case's disjunct, of the variables the rewriting bound again.
    let alt := alt.applyFVarSubst renamed
    g.assign reducing
    let g' ← reduceMatches g'
    let rest ← g'.withContext do
      let target ← g'.getType
      let rest ← mkFreshExprSyntheticOpaqueMVar target (← g'.getTag)
      g'.assign (mkApp2 (mkConst ``Rule.reduced) target rest)
      pure rest.mvarId!
    -- A case its hypotheses now visibly refute is omitted, as in any case analysis.
    let probe ← rest.withContext do mkFreshExprSyntheticOpaqueMVar (← rest.getType)
    if let some refuting ← refuteByHypothesis? probe.mvarId! then
      rest.assign (mkApp2 (mkConst ``Rule.omitted) (← rest.getType) probe)
      omittedCases.modify (·.push (rest, alt, .refuted refuting))
      openCases.modify (·.erase g)
      renewed := renewed.push (g, none)
      continue
    openCases.modify (·.erase g |>.insert rest (k, alt))
    renewed := renewed.push (g, some rest)
  let renew (g : MVarId) : Option MVarId :=
    match renewed.find? (·.1 == g) with
    | some (_, next?) => next?
    | none => some g
  analyses.modify fun all => all.pop.push
    { analysis with cases := analysis.cases.filterMap renew }
  setGoals ((← getGoals).filterMap renew)

@[tactic enumeratedCases] def elabEnumeratedCases : Tactic := fun stx => withMainContext do
  let props ← (listedCases stx).mapM fun item => do
    instantiateMVars (← elabProposition item)
  -- A pair that owes no reason: a proposition and its negation, by the excluded middle, at the
  -- universe levels that make them so, whichever of the two writes them.
  if let #[p, q] := props then
    if (unjustifiedPair? stx).isSome && (← isNegationOf q p) then
      return ← splitProposition (← instantiateMVars p)
  let disjunction := props.pop.foldr (fun p rest => mkApp2 (mkConst ``Or) p rest) props.back!
  let proof ← discharge stx disjunction ((← usingCited stx[6])) (justificationTerm stx[7])
    ((← lineIndent stx) + 2)
  -- The cases the text lists, the last of them perhaps itself a disjunction.
  splitDisjunction disjunction proof (some props.size)

@[tactic casesSentence] def elabCases : Tactic := fun stx => withMainContext do
  -- The cases of a disjunction are its disjuncts.
  let value ← instantiateMVars (← classically (elabTerm stx[5] none))
  let type ← whnfR (← inferType value)
  let principle? := if stx[6].getNumArgs != 0 then some ⟨stx[6][1]⟩ else none
  if type.isAppOfArity ``Or 2 && principle?.isNone then return ← splitDisjunction type value
  if type.isProp && principle?.isNone then return ← refuseCasesOfProposition stx stx[4] stx[5]
  -- A value of a family at an index that is not a variable has the cases its index allows,
  -- found as an inversion finds them.
  if value.isFVar && principle?.isNone && (← hasFixedIndex value) then
    return ← invert value
  -- So too an expression's, its value named and each hypothesis about it restated, as the
  -- cases of an expression are, `Rule.inversion` recording the expression.
  if principle?.isNone && (← hasFixedIndex value) then
    let goal ← getMainGoal
    let target ← goal.getType
    let valueType ← inferType value
    let inner ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
    goal.assign (mkApp4 (mkConst ``Rule.inversion [← getLevel valueType]) valueType value target
      inner)
    replaceMainGoal [inner.mvarId!]
    let x := mkIdent (← mkFreshUserName `value)
    let e : Term := ⟨stx[5]⟩
    evalTactic (← `(tactic| obtain ⟨$x:ident, $(mkIdent `this):ident⟩ : ∃ x, $e = x := ⟨_, rfl⟩))
    let named ← withMainContext do
      let some named := (← getLCtx).findFromUserName? x.getId | throwError "the value is lost"
      let some equation := (← getLCtx).findFromUserName? `this | throwError "the value is lost"
      replaceMainGoal [← rewriteCase (← getMainGoal) value named.toExpr equation.toExpr]
      pure named.fvarId
    return ← withMainContext do invert (mkFVar named) (marked := false)
  induceStructurally ⟨stx[5]⟩ (induction := false) (principle? := principle?)

/-- A definition an unfolding names, which is not the `we` its sentence goes on with. -/
syntax unfoldedName := notFollowedBy(&"we") ident

/-- Where an unfolding unfolds: a hypothesis, by its name or its statement, or `the goal`. -/
syntax unfoldLocation := notFollowedBy(&"we") ((&"the" &"goal") <|> term:max)

/-- What `the cases` of an unfolding are of, `of e`, by a principle or by its type's. -/
syntax casesOfValue := &"of" formula (" using " ident)?

/-- The two cases of a proposition after an unfolding, `p and ¬ p` (`unjustifiedPair?`). -/
syntax casesOfPair := caseItem &"and" caseItem

/--
`Unfolding f, we consider the cases of e` (also `Unfolding f and g in h, …`, and `in h and the
goal`): the definitions named are unfolded by their equations, in the goal and every hypothesis
or only where the text says, then the cases of `e` are considered, as `We consider the cases of
e` considers them. So a `match` on `e` that a definition hides is reached, as an evaluator's
match on a subterm's value, and each case states it reduced. `Unfolding f, we consider the cases p
and ¬ p` reaches an `if` on `p` so. No other list of cases follows an unfolding.
-/
syntax (name := unfoldingCasesSentence) (priority := high) (&"Unfolding" <|> &"unfolding")
  unfoldedName
  (atomic(((", " (&"and")?) <|> &"and") unfoldedName))*
  (" in " unfoldLocation (atomic(((", " (&"and")?) <|> &"and") unfoldLocation))*)? ","
  &"we" &"consider" &"the" &"cases" (casesOfValue <|> casesOfPair) : arta_sentence

/-- The definitions an unfolding names. -/
def unfoldedNames (stx : Syntax) : Array Ident :=
  #[⟨stx[1].getArgs.back!⟩] ++ stx[2].getArgs.map fun item => ⟨item[1].getArgs.back!⟩

/-- Where an unfolding unfolds, if the text says: each a hypothesis's term, or none for the
goal. -/
def unfoldLocations? (stx : Syntax) : Option (Array (Option Syntax)) :=
  if stx[3].getNumArgs == 0 then none else
  let location (item : Syntax) : Option Syntax :=
    let place := item.getArgs.back!
    if place.getNumArgs == 2 && place[0].isAtom && place[0].getAtomVal == "the" then none
    else some place
  some (#[location stx[3][1]] ++ stx[3][2].getArgs.map (location ·[1]))

/-- The case analysis an unfolding goes on with, as its own sentence: `We consider the cases of e`,
or a list of two cases with no reason. -/
def unfoldedCases (stx : Syntax) : Syntax :=
  let words := stx.getArgs.extract 5 9
  let cases := stx[9]
  if cases.isOfKind ``casesOfPair then
    let second := mkNode groupKind #[mkNode `token.and #[cases[1]], cases[2]]
    mkNode ``enumeratedCases (words ++ #[cases[0], mkNullNode #[second], mkNullNode, mkNullNode])
  else mkNode ``casesSentence (words ++ cases.getArgs)

/-- `goal` with each of `restated`, a hypothesis's new statement under its name and its proof
from the old, bound by a `fun` the proof applies to those proofs; `goal` itself if there are
none. The redex is the proof's own, so it keeps the binders: `MVarId.assertHypotheses` applies a
metavariable instead, which instantiating the proof beta-reduces, leaving each use of the
restatement its proof from the old hypothesis and the case analysis after it no hypothesis of
that name where the old one is gone (`Matches.unfoldingCases` reads these binders). -/
def bindRestatements (goal : MVarId) (restated : Array Hypothesis) : MetaM MVarId :=
    goal.withContext do
  if restated.isEmpty then return goal
  let target ← goal.getType
  let tag ← goal.getTag
  let rec bind (i : Nat) (binders : Array Expr) : MetaM MVarId := do
    if h : i < restated.size then
      withLocalDeclD restated[i].userName restated[i].type fun x => bind (i + 1) (binders.push x)
    else
      let rest ← mkFreshExprSyntheticOpaqueMVar target tag
      goal.assign (mkAppN (← mkLambdaFVars binders rest) (restated.map (·.value)))
      return rest.mvarId!
  bind 0 #[]

/-- `goal` with `hypotheses` and, if `inGoal`, its statement simplified by `ctx`, as `simpGoal`
does, except that each hypothesis restated by a proof is bound in the proof under its name
(`bindRestatements`); none if the simplification proves the goal. -/
def unfoldBeforeCases (goal : MVarId) (ctx : Simp.Context) (simprocs : Simp.SimprocsArray)
    (hypotheses : Array FVarId) (inGoal : Bool) : MetaM (Option MVarId) := goal.withContext do
  let mut goal := goal
  let mut restated := #[]
  let mut replaced := #[]
  for h in hypotheses do
    let decl ← h.getDecl
    let type ← instantiateMVars decl.type
    let ctx := ctx.setSimpTheorems <| ctx.simpTheorems.eraseTheorem (.fvar h)
    let (r, _) ← simp type ctx simprocs
    match r.proof? with
    | some _ =>
      let some (value, type) ← applySimpResult goal (mkFVar h) type r | return none
      restated := restated.push { userName := decl.userName, type, value }
    | none =>
      if r.expr.isFalse then
        goal.assign (← mkFalseElim (← goal.getType) (mkFVar h))
        return none
      goal ← goal.replaceLocalDeclDefEq h r.expr
      replaced := replaced.push h
  if inGoal then
    let (some next, _) ← simpTarget goal ctx simprocs | return none
    goal := next
  goal ← bindRestatements goal restated
  goal.tryClearMany (hypotheses.filter (!replaced.contains ·))

/-- A definition an unfolding names: a value the proof defined, in scope, or a constant. -/
inductive UnfoldedDefinition where
  | local (fvarId : FVarId)
  | global (constant : Name)

/-- The definition `name` names, read as a reader reads it, as the simplifier reads the name it
unfolds by: a value the proof defined, `Define current = …`, which shadows a constant of the
same name, and otherwise a constant. A variable or hypothesis in scope has no value to unfold, and
a name that is neither is refused. -/
def unfoldedDefinition (name : Ident) : TacticM UnfoldedDefinition := do
  if let some decl := (← getLCtx).findFromUserName? name.getId then
    unless decl.isLet do
      throwErrorAt name m!"`{name.getId}` is a variable or hypothesis in scope, not a \
        definition: it has no value to unfold"
    return .local decl.fvarId
  try return .global (← realizeGlobalConstNoOverload name)
  catch _ =>
    throwErrorAt name m!"`{name.getId}` names no definition: there is no value the proof \
      defined, and no constant, of that name"

/-- Whether `e` mentions `definition`. -/
def UnfoldedDefinition.mentionedIn (e : Expr) : UnfoldedDefinition → Bool
  | .local fvarId => e.containsFVar fvarId
  | .global constant => e.getUsedConstants.contains constant

/-- Unfold the definitions `names` by their equations, as `simp only [names]` does, in the
goal and the hypotheses `locations?` names (none, everywhere): `Rule.unfolding` around the
unfolding, and the goal it leaves marked `Rule.unfolded`. Each name is read local-first
(`unfoldedDefinition`). -/
def unfoldDefinitions (names : Array Ident) (locations? : Option (Array (Option Syntax))) :
    TacticM (Option CaseUnfolding) := withMainContext do
  let definitions ← names.mapM unfoldedDefinition
  let lemmas ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $n:ident)
  let { ctx, simprocs, .. } ← mkSimpContext (← `(tactic| simp only [$lemmas,*])) false
  let { ctx := dsimpCtx, .. } ← mkSimpContext (← `(tactic| dsimp only [$lemmas,*])) false
    (kind := .dsimp)
  let (hypotheses, inGoal) ← match locations? with
    | none =>
      let all := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
      pure (all.map (·.fvarId), true)
    | some places =>
      let mut hypotheses := #[]
      for place? in places do
        let some place := place? | continue
        let h ← instantiateMVars (← elabTerm place none)
        unless h.isFVar do throwErrorAt place m!"{h} is not a hypothesis, to unfold in"
        hypotheses := hypotheses.push h.fvarId!
      pure (hypotheses, places.any (·.isNone))
  let goal ← getMainGoal
  let target ← goal.getType
  let unfolds (e : Expr) : MetaM Bool := do
    let e ← instantiateMVars e
    return (← simp e ctx simprocs).1.expr != e
  let mentions (e : Expr) : MetaM Bool := do
    let e ← instantiateMVars e
    return definitions.any (·.mentionedIn e)
  let unfolding ← hypotheses.filterM fun h => do unfolds (← h.getType)
  let inGoalNow ← if inGoal then unfolds target else pure false
  let marked ← mkFreshExprSyntheticOpaqueMVar target
  goal.assign (mkApp2 (mkConst ``Rule.unfolding) target marked)
  let mark (left : MVarId) : TacticM Unit := left.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (← left.getType)
    left.assign (mkApp2 (mkConst ``Rule.unfolded) (← left.getType) rest)
    replaceMainGoal [rest.mvarId!]
  -- A definition that unfolds nowhere yet, as a structural recursion on the value whose cases
  -- are next considered, `Tw.beq t t'` before the cases of `t'`, is unfolded in each case.
  if unfolding.isEmpty && !inGoalNow then
    let places ← hypotheses.filterM fun h => do mentions (← h.getType)
    let goalMentions := inGoal && (← mentions target)
    if locations?.isSome then
      for h in hypotheses do
        unless places.contains h do
          throwError "{names.map (·.getId)} does not unfold in {(← h.getDecl).userName}"
      if inGoal && !goalMentions then
        throwError "{names.map (·.getId)} does not unfold in the goal"
    if places.isEmpty && !goalMentions then
      throwError "{names.map (·.getId)} unfolds nowhere"
    mark marked.mvarId!
    let placeNames ← places.mapM (·.getUserName)
    return some {
      ctx := dsimpCtx, hypotheses := placeNames, inGoal := goalMentions
      names := names.map (·.getId), simpCtx := ctx }
  -- Otherwise each place the text names must change; with none named, some place, and only
  -- those that change are unfolded.
  if let some places := locations? then
    for h in hypotheses do
      unless unfolding.contains h do
        throwError "{names.map (·.getId)} does not unfold in {(← h.getDecl).userName}"
    if places.any (·.isNone) && !inGoalNow then
      throwError "{names.map (·.getId)} does not unfold in the goal"
  let some left ← unfoldBeforeCases marked.mvarId! ctx simprocs unfolding inGoalNow
    | throwError "unfolding {names.map (·.getId)} proves the goal: the case analysis has nothing \
        to do"
  mark left
  return none

/-- The unfolding `Unfolding names in locations?` makes, as one that can be made again,
definitionally (`unfoldInCase`): the hypotheses it names, or all, and whether the goal. Where
the definitions unfold by `rfl` equations, an unfolding leaves no trace in the proof, and the
validator makes it again in its own context. -/
def definitionalUnfolding (names : Array Ident) (locations? : Option (Array (Option Syntax))) :
    TacticM CaseUnfolding := withMainContext do
  discard <| names.mapM unfoldedDefinition
  let lemmas ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $n:ident)
  let { ctx, .. } ← mkSimpContext (← `(tactic| dsimp only [$lemmas,*])) false (kind := .dsimp)
  let { ctx := simpCtx, .. } ← mkSimpContext (← `(tactic| simp only [$lemmas,*])) false
  let (hypotheses, inGoal) ← match locations? with
    | none =>
      let all := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
      pure (all.map (·.userName), true)
    | some places =>
      let mut hypotheses := #[]
      for place? in places do
        let some place := place? | continue
        let h ← instantiateMVars (← elabTerm place none)
        if h.isFVar then hypotheses := hypotheses.push (← h.fvarId!.getUserName)
      pure (hypotheses, places.any (·.isNone))
  return { ctx, hypotheses, inGoal, names := names.map (·.getId), simpCtx }

/-- Refuse, before anything is unfolded, an analysis that an unfolding does not go on with: two
cases of which the second does not deny the first, and `the cases of p`, `p` a proposition, whose
message quotes the whole sentence. -/
def checkUnfoldedCases (stx : Syntax) : TacticM Unit := withMainContext <| withoutModifyingState do
  let cases := unfoldedCases stx
  if let some (p, q) := unjustifiedPair? cases then
    let (first, second) := (← elabProposition p, ← elabProposition q)
    unless ← isNegationOf second first do
      let (env, source) := (← getEnv, (← getFileMap).source)
      let written (part : Syntax) : String := onOneLine source (tokensOf part)
      let advice := if ← isNegationOf first second then
          let opening := onOneLine source <| (tokensOf stx).filter fun token =>
            token.getPos?.any fun place => p.getPos?.any (place < ·)
          s!"Put {written q} first: `{opening} {written q} and {written p}`"
        else s!"Here it is to be `{denialText env written p}`"
      throwErrorAt q "after an unfolding, the second case denies the first. {advice}"
  else if cases[6].getNumArgs == 0 then
    let value ← classically (elabTerm cases[5] none)
    if (← whnfR (← inferType value)).isProp then refuseCasesOfProposition stx cases[4] cases[5]

@[tactic unfoldingCasesSentence] def elabUnfoldingCases : Tactic := fun stx => do
  checkUnfoldedCases stx
  let some pending ← unfoldDefinitions (unfoldedNames stx) (unfoldLocations? stx)
    | evalTactic (unfoldedCases stx)
  pendingUnfolding.set (some pending)
  unfoldedInCase.set false
  try evalTactic (unfoldedCases stx) finally pendingUnfolding.set none
  unless ← unfoldedInCase.get do throwErrorAt stx pending.unchangedMessage

/-- A premise a case states: a formula, ending at a comma, at the word `and`, or before the
case's block. The block is found first, among all the sentence's later lines, and the word `and`
within what comes before it, so that a premise on several lines, `caseUnfolding … =` then `some
(e, t) and`, keeps its continuation lines, which within the premise alone would be read as the
block. -/
@[run_parser_attribute_hooks] def premiseItem : Parser.Parser :=
  beforeBlock (beforeAnd (Parser.termParser 0))

/-- Shared bindings in a Case premise. -/
declare_syntax_cat arta_case_binding (behavior := both)
syntax (name := caseBinding) Arta.Binders.binders : arta_case_binding

/-- A case's explicit binding, read by the shared binder grammar. Plain formulas retain the
ordinary premise reader. -/
def caseBindings : Parser.Parser :=
  let binding := Parser.categoryParser `arta_case_binding 0
  let complete := { binding with fn := fun c s =>
    let parsed := binding.fn c s
    if parsed.hasError || c.atEnd parsed.pos then parsed else
    -- A binder prefix of a formula, as `a ≤ b and b` before `- a = e + 1`, is not a
    -- complete premise. Leave that formula to the ordinary reader instead.
    if [some ",", some "and"].contains ((Layout.wordsAt c parsed parsed.pos).head?) then parsed
    else (parsed.mkError "the end of a binding or a separator before another case premise") }
  -- A premise owns its sentence bound; the tactic block's saved position may be an earlier sentence.
  let p := Parser.withPosition (beforeBlock (Preamble.bounded (some .naming) complete))
  { p with fn := fun c s =>
    let parsed := p.fn c s
    if parsed.hasError then { parsed with cache := s.cache } else
    let binders := parsed.stxStack.back[0]
    if binders[1].getNumArgs != 0 || (Binders.groupsOf binders).any (fun g =>
        match g.domain with | .none => false | _ => true) then parsed
    else s.mkError "a binding with a type, predicate, noun phrase, or condition" }

@[combinator_formatter caseBindings] def caseBindings.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `arta_case_binding
@[combinator_parenthesizer caseBindings] def caseBindings.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `arta_case_binding 0
attribute [run_parser_attribute_hooks] caseBindings

/-- A case's premise: shared binders or a formula, with its optional naming clause. -/
syntax casePremise := (atomic("(" ident ")") ppSpace)?
  (atomic(caseBindings) <|> premiseItem) (atomic(namingClause))?
syntax caseLabel := atomic("(" ident ")") ppSpace
/-- A case's patterns: one, or, for a computation's case, one for each argument the definition
matches on, separated by commas, then the clause that names the case's supposition, `, and call
this h`, which no pattern begins. -/
syntax casePatternList := withPosition(term)
  (atomic(", " notFollowedBy(&"and" &"call") withPosition(term)))* (atomic(namingClause))?
/--
`Case p`, then an indented block: the case of the induction in progress for the rule `p`
names, proved by the block. `p` is the value the case is for, as `Case 0` and `Case m + 1`
for ℕ or `Case x :: xs` for a list, or the rule's name applied to its fields, as `Case app g
a`; its new names name the rule's fields, and the induction hypothesis for each field is
named after it, `ihm` for `m`, which `By the induction hypothesis for m` cites. `_` passes
over a field, which keeps the name it has otherwise: an implicit field standing for an index
is named after the index, as with `Case @lam _ _ Δ Γ σ b hb`. Each rule has its case, in any
order. A case of an inversion names its rule, and may state what the
rule's premises give, `Case app, where HasTy g (.arrow σ τ) and HasTy a σ`, in any order, each
one the case knows, naming the values they introduce, `σ`, and each labeled premise the
hypothesis it is, `where HasTy g (.arrow σ τ), and call this hg`. A case of an expression may state its
equation, `Case some x, where f 0 = some x, and call this hx`, the clause naming it. A case of a disjunction
states its disjunct, `Case v ∈ U`, in order, and a label before it names its supposition,
`Case x < 0, and call this hx`, as `this` would be. A case of a computation, `We consider how f x y was
computed`, gives the branch's patterns of the arguments `f` matches on, in order, `Case p, q`,
nested as deeply as the definition's, and may state the conditions the branch tests, each whole,
as the definition writes it, `Case [x], where x > 0, and call this hx`. An equality the branch
tests that Lean's principle has substituted away, as `written = stored` in the branch of
`if written = stored`, may be stated too, unlabelled: the case knows it when, once the patterns
and the other premises have named the branch's values, its two sides are one value, and its
sides differ as written; its premises read the pattern's name for that value, its block the
premise's. A name a premise
introduces is new even where a constant that names no value of its own has it, as Mathlib's
`hidden`. The `where` clause also reads shared bindings: `h : P` names the known premise `P`;
predicates, noun phrases and `such that` state known properties. Ordinary structural cases state propositions; an inversion
may also state derivations in `Type`.
-/
syntax (name := caseSentence) &"Case" (caseLabel)? casePatternList
  (", " &"where" casePremise ((("," (&"and")?) <|> &"and") casePremise)*)?
  Lean.Parser.Tactic.tacticSeqIndentGt : arta_sentence

/-- The name a naming clause gives, `, and call this h`: the identifier, or the one ArtaReader makes
of a phrase (`Numbering.phraseIdentifier`). -/
def namingName (clause : Syntax) : Name :=
  let named := clause[4]
  if named.getKind == ``hypothesisPhrase then Numbering.phraseIdentifier (phraseWordsOf named)
  else named.getId

/-- The name `Case p, and call this h` gives the case's supposition. -/
def caseLabel? (c : Syntax) : Option Name :=
  (c[2][2].getOptional?).map fun clause => namingName clause

/-- The pattern of a `Case p`, the first of a computation's `Case p, q`. -/
def casePattern (c : Syntax) : Syntax := c[2][0]

/-- The node of a `Case`'s patterns alone, without the clause that names its supposition, which the
pattern list also holds. -/
def casePatternsNode (c : Syntax) : Syntax := mkNullNode #[c[2][0], c[2][1]]

/-- The patterns of a `Case p, q`, in order. -/
def casePatterns (c : Syntax) : Array Syntax := #[c[2][0]] ++ c[2][1].getArgs.map (·[1])

/-- The `, where p and q` clause of a `Case`, empty if it has none. -/
def caseClause (c : Syntax) : Syntax := c[3]

/-- The block that proves a `Case`, or a part heading's (`caseHeading`). -/
def caseBlock (c : Syntax) : Syntax := if c.getKind == `Arta.caseHeading then c[3] else c[4]

/-- The checked premises denoted by one shared binding. A typed hypothesis names its premise;
predicates and noun phrases state the conjunction of their names' properties. -/
def caseBindingPremises (group : Syntax) : Array (Syntax × Option Name) := Id.run do
  let binding := Binders.groupOf group
  match binding.domain with
  | .type type =>
    return binding.names.map fun name =>
      (type.raw.copyHeadTailInfoFrom group, some name.getId)
  | _ =>
    let properties := binding.names.filterMap fun name => binding.propertyTerm name
    let some last := properties.back? | return #[]
    let proposition := properties.pop.foldr (fun p q => Unhygienic.run `($p ∧ $q)) last
    return #[(proposition.raw.copyHeadTailInfoFrom group, none)]

/-- A premise item's meaning, preserving the legacy formula and naming-clause reading. -/
def casePremiseParts (item : Syntax) : Array (Syntax × Option Name) := Id.run do
  let name? := (item[2].getOptional?).map namingName
  unless item[1].getKind == ``caseBinding do return #[(item[1], name?)]
  let binders := item[1][0]
  let groups := binders[0][0].getSepArgs
  let mut parts := groups.flatMap caseBindingPremises
  if let some condition := binders[1].getOptional? then
    parts := parts.push (condition[2], none)
  if let some name := name? then
    if parts.size == 1 then parts := parts.set! 0 (parts[0]!.1, some name)
  return parts

/-- The premises a `Case …, where p and q` states, in order, each with its label if it has
one. -/
def statedPremiseItems (clause : Syntax) : Array Syntax :=
  if clause.getNumArgs == 0 then #[] else #[clause[2]] ++ clause[3].getArgs.map (·[1])

/-- Check how a `Case` names what it knows: by `, and call this h` after its
pattern and after each premise, each clause saying "this" and naming what it may; a prefix label,
`Case (h) p` or `where (h) p`, is refused, saying what to write. -/
def checkCaseNaming (c : Syntax) : MetaM Unit := do
  if c[1].getNumArgs != 0 then
    let label := c[1][0][1]
    throwErrorAt c[1] m!"a case names its supposition after it: write `Case {(casePattern c).reprint.getD "p" |>.trimAscii}, and call this {label.getId}`"
  if let some clause := c[2][2].getOptional? then
    checkNamingWord clause
    discard <| namedHypothesis clause[4]
  for item in statedPremiseItems (caseClause c) do
    if item[0].getNumArgs != 0 then
      throwErrorAt item[0] m!"a case names a premise after it: write `where {item[1].reprint.getD "p" |>.trimAscii}, and call this {item[0][1].getId}`"
    if item[1].getKind == ``caseBinding && item[2].getNumArgs != 0 then
      let parts := casePremiseParts (item.setArg 2 mkNullNode)
      if parts.size != 1 || parts.any (·.2.isSome) then
        throwErrorAt item[2] "a typed binding already names its hypothesis; name a single unlabelled premise with `and call this`"
    if item[1].getKind == ``caseBinding then
      let statements := (casePremiseParts item).map (·.1)
      for binding in Binders.groupsOf item[1][0] do
        if binding.domain matches .none then
          for name in binding.names do
            unless statements.any (fun p => (p.find? fun s =>
                s.isIdent && s.getId == name.getId).isSome) do
              throwErrorAt name "a bare binding's name occurs in its condition"
    if let some clause := item[2].getOptional? then
      checkNamingWord clause
      discard <| namedHypothesis clause[4]

/-- The premises a `Case …, where p and q` states, in order. -/
def statedPremises (clause : Syntax) : Array Syntax :=
  (statedPremiseItems clause).flatMap (fun item => (casePremiseParts item).map (·.1))

/-- The names the premises a `Case …, where p, and call this h, and q` states give, in order. -/
def premiseLabels (clause : Syntax) : Array (Option Name) :=
  (statedPremiseItems clause).flatMap (fun item => (casePremiseParts item).map (·.2))

/-- The equation a case of an expression knows, `this : e = C a…`, its right side the case's
value, if the case is one. -/
def caseEquation? (alt : Cases.Alt) : MetaM (Option Expr) := do
  let some d := (← getLCtx).findFromUserName? `this | return none
  let some (_, _, rhs) := (← instantiateMVars d.type).eq? | return none
  return if ← isDefEq rhs (← instantiateMVars alt.value) then some d.toExpr else none

/-- Whether `pattern` states `alt`'s disjunct, the case of a disjunction or a proposition that
`Case p` gives. -/
def statesDisjunct (pattern : Syntax) (alt : Cases.Alt) : TacticM Bool := do
  let some disjunct := alt.disjunct? | return false
  let saved ← saveState
  let stated? ← try some <$> elabProposition pattern catch _ => pure none
  let same ← match stated? with
    | some stated => isDefEq (← instantiateMVars stated) disjunct
    | none => pure false
  saved.restore
  return same

/-- Whether a computation's case, its `patterns` and its `, where` clause `clause`, names the
branch `alt`: its patterns are the branch's, and the branch knows its stated conditions. -/
def namesBranch (patterns : Array Syntax) (clause : Syntax) (alt : Cases.Alt) : TacticM Bool := do
  unless patterns.size == alt.values.size do return false
  let some names ← try Cases.computationPatternNames? patterns alt catch _ => pure none
    | return false
  if clause.getNumArgs == 0 then return true
  let lctx := (alt.binders.zip names).foldl (init := ← getLCtx) fun lctx (binder, name) =>
    if name.isAnonymous || !binder.isFVar then lctx else lctx.setUserName binder.fvarId! name
  let saved ← saveState
  let known ← try
      discard <| withLCtx lctx (← getLocalInstances) (Cases.premiseNames (statedPremises clause)
        alt.premises (premiseLabels clause) (whole := true))
      pure true
    catch _ => pure false
  saved.restore
  return known

/-- Fail if `pattern` (with the others and the conditions of a computation's case, `patterns` and
`clause`) names a case that a case analysis omitted, saying why it did. -/
def checkNotOmitted (pattern : Syntax) (patterns : Array Syntax := #[pattern])
    (clause : Syntax := mkNullNode) : TacticM Unit := do
  for (goal, alt, omission) in ← omittedCases.get do
    -- Only this proof's: another declaration's goals are gone.
    if ((← getMCtx).findDecl? goal).isNone then continue
    let named ← goal.withContext do
      if alt.disjunct?.isSome then statesDisjunct pattern alt
      else if alt.isComputation then namesBranch patterns clause alt
      else pure (Cases.namesRuleAlone pattern alt ||
        (← Cases.patternNames? pattern alt).isSome)
    if named then
      throwErrorAt pattern (← goal.withContext <| addMessageContext <| match omission with
        | .refuted refuting =>
          m!"this case is impossible, since in it{indentExpr refuting}\nso the case analysis omits it"
        | .closed =>
          m!"this case needs no proof: with its `if`s reduced by its supposition, its goal holds, \
            so the case analysis omits it")

/-- `case` with the binders of `alt` named `names`, where a name is given. A name that the text writes
in `patterns` is new in the case (`Names.meaning?`), as any name that a sentence binds: the variable
that the cases are of is gone from there. In `In the case succ m, S` it stands for the case's value,
and so has a meaning there too (`value?`). -/
def nameCaseBinders (case : MVarId) (alt : Cases.Alt) (names : Array Name)
    (patterns : Array Syntax := #[]) (value? : Option Name := none) : MetaM MVarId := do
  case.withContext do
    let written := patterns.flatMap Cases.patternIdents
    let here := { ← Names.scopeHere with takenApart := alt.targetNames }
    let mut scope := value?.elim here (here.enter ·)
    for (binder, name) in alt.binders.zip names do
      let some x := written.findRev? (·.getId == name) | continue
      let advice := if binder.isFVar then Names.chooseAnother
        else "The statement fixes this field: write `_`."
      let isFact ← isProof binder
      Names.refuseBoundName scope name x advice (pure isFact)
      scope := scope.enter name (isFact := isFact)
  let mut named := case
  for (binder, name) in alt.binders.zip names do
    -- An inversion's field that its rule's conclusion fixed is no value of the case.
    unless name.isAnonymous || !binder.isFVar do named ← named.rename binder.fvarId! name
  return named

/-- A `Case` of a computation's analysis, open as `cases` among `goals`: the first open case whose
branch's patterns are the case's, and whose conditions, if the case states any, the branch tests,
each whole; its values named as the patterns and premises name them, and its block elaborated. -/
def elabComputationCase (stx : Syntax) (goals : List MVarId)
    (cases : List (MVarId × Nat × Cases.Alt)) : TacticM Unit := do
  let patterns := casePatterns stx
  let clause := caseClause stx
  if (caseLabel? stx).isSome then
    throwErrorAt stx[2][2] "this names a case's supposition, which only a case of a disjunction \
      or proposition has; a computation's case states its conditions and names them, `Case p, \
      where q, and call this h`"
  let mut failure? : Option Exception := none
  for (goal, (_, alt)) in cases do
    let some names ← goal.withContext (Cases.computationPatternNames? patterns alt) | continue
    -- A rename assigns the goal renamed, which the open goals then drop: a candidate whose
    -- conditions fail is put back as it was, its goal open for `In each remaining case`.
    let beforeRenames ← saveState
    let mut named ← nameCaseBinders goal alt names patterns
    -- `, where p`: conditions the branch tests, or anything else it knows, each whole.
    if clause.getNumArgs != 0 then
      let current := named
      let renames? ← try
          some <$> current.withContext (Cases.premiseNames (statedPremises clause) alt.premises
            (premiseLabels clause) (whole := true))
        catch error => Unanswered.rethrow error; failure? := some error; pure none
      let some renames := renames?
        | beforeRenames.restore
          continue
      for (fvarId, name) in renames do
        named ← named.rename fvarId name
    let remaining ← withGoalsOutside (goals.filter (· != goal)) <|
      Blocks.withBlock .case stx (caseBlock stx) named (evalTacticAt (caseBlock stx) named)
    unless remaining.isEmpty do Term.reportUnsolvedGoals remaining
    setGoals (goals.filter (· != goal))
    return
  checkNotOmitted (casePattern stx) patterns clause
  if let some failure := failure? then throw failure
  let branches ← cases.mapM fun (goal, (_, alt)) => goal.withContext do
    let shown ← alt.values.mapM fun v => ppExpr v
    return m!"{alt.name} ({MessageData.joinSep (shown.toList.map (m!"{·}")) ", "})"
  throwErrorAt (stx[2]) m!"this case names none of the branches open here: \
    {MessageData.joinSep branches ", "}"

/-- The types of the values of the open `cases` whose rule `pattern` names: more than one where a
simultaneous induction's types nest several of one type, as `List A` and `List B`, whose rules
have one name, `List.nil`. -/
def patternTypes (pattern : Syntax) (cases : List (MVarId × Nat × Cases.Alt)) :
    TermElabM (Array Expr) := do
  let mut types := #[]
  for (goal, (_, alt)) in cases do
    let names? ← try goal.withContext (Cases.patternNames? pattern alt)
      catch error => Unanswered.rethrow error; pure none
    if names?.isNone then continue
    let type ← goal.withContext do instantiateMVars (← inferType alt.value)
    unless types.contains type do types := types.push type
  return types

/-- Refuse a `Case` pattern that names a rule of several types of the induction, which would be
read as the first open, so that a reader could not tell which it means: the rule is named with
the type of its value, `Case ([] : List A)`. -/
def checkUnambiguous (pattern : Syntax) (cases : List (MVarId × Nat × Cases.Alt)) :
    TermElabM Unit := do
  let types ← patternTypes pattern cases
  if types.size > 1 then
    let shown ← types.mapM fun t => return s!"`{← ppExpr t}`"
    throwErrorAt pattern m!"this case names a rule of several types of the induction, \
      {" and ".intercalate shown.toList}: say which by the type of its value, as \
      `Case ([] : {toString (← ppExpr types[0]!)})`"

/-- The induction hypotheses among a case's binders. -/
def hypothesesOf (alt : Cases.Alt) : Array FVarId :=
  (alt.binders.zip alt.isHypothesis).filterMap fun (b, isHypothesis) =>
    if isHypothesis && b.isFVar then some b.fvarId! else none

@[tactic caseSentence] def elabCase : Tactic := fun stx => do
  checkCaseNaming stx
  let pattern := casePattern stx
  let table ← openCases.get
  let goals ← getUnsolvedGoals
  let cases := goals.filterMap fun g => table[g]?.map (g, ·)
  if cases.isEmpty then
    checkNotOmitted pattern (casePatterns stx) (caseClause stx)
    throwErrorAt stx "the text begins a case, but no induction has a case open"
  -- A computation's cases, by the branches' patterns.
  if cases.any (·.2.2.isComputation) then return ← elabComputationCase stx goals cases
  if (casePatterns stx).size > 1 then
    throwErrorAt stx[2][1] "only a case of a computation, `We consider how f x was computed`, \
      gives several patterns"
  -- The cases of a disjunction come in order, each stating its disjunct.
  let disjunctions := cases.filter (·.2.2.disjunct?.isSome)
  if let some (goal, (_, alt)) := disjunctions.foldl (init := none) fun least c =>
      if least.all (·.2.1 > c.2.1) then some c else least then
    let some disjunct := alt.disjunct? | unreachable!
    goal.withContext do
      let stated ← instantiateMVars (← elabProposition pattern)
      unless ← isDefEq stated disjunct do
        throwErrorAt pattern m!"the next case is{indentExpr disjunct}\nbut the text states\
          {indentExpr stated}"
    if (caseClause stx).getNumArgs != 0 then
      throwErrorAt (caseClause stx) "only a case of an inversion states what its rule's premises \
        give, and of an expression its equation"
    -- `Case p, and call this h`: the supposition named.
    let goal' ← match caseLabel? stx with
      | some label => goal.withContext do
        let some supposition := (← getLCtx).findFromUserName? `this | pure goal
        goal.rename supposition.fvarId label
      | none => pure goal
    let remaining ← withGoalsOutside (goals.filter (· != goal)) <|
      Blocks.withBlock .case stx (caseBlock stx) goal' (evalTacticAt (caseBlock stx) goal')
    unless remaining.isEmpty do Term.reportUnsolvedGoals remaining
    setGoals (goals.filter (· != goal))
    return
  checkUnambiguous pattern cases
  let clause := caseClause stx
  let analysesNow ← analyses.get
  for (goal, (_, alt)) in cases do
    -- An induction's case may state its constructor's hypothesis fields and name them, `Case
    -- Ev.succ, where Od m, and call this ho`, naming its rule alone.
    let induction := analysesNow.any fun a => a.induction && a.cases.contains goal
    let fields := induction && clause.getNumArgs != 0 && alt.premises.isEmpty && !alt.isInversion
    let some names ← goal.withContext (Cases.patternNames? pattern alt (alone := fields))
      | continue
    let names ← if fields then
        goal.withContext (Cases.fieldPremiseNames (statedPremises clause) (premiseLabels clause)
          alt names)
      else pure names
    let mut named ← nameCaseBinders goal alt names #[pattern]
    -- `, where p`: an inversion's case states its premises, naming the values they introduce;
    -- a case of an expression, its equation, `this`, which a label names.
    if clause.getNumArgs != 0 && !fields then
      let stated := statedPremises clause
      let known ← if !alt.premises.isEmpty then pure alt.premises
        else named.withContext do
          match ← caseEquation? alt with
          | some equation => pure #[equation]
          | none => throwErrorAt clause "only a case of an inversion states what its rule's \
              premises give, and of an expression its equation"
      for (fvarId, name) in ← named.withContext
          (Cases.premiseNames stated known (premiseLabels clause)) do
        named ← named.rename fvarId name
    -- `Case p, and call this h`: only a case of a disjunction has a supposition to name.
    if (caseLabel? stx).isSome then
      throwErrorAt stx[2][2] "this names a case's supposition, which only a case of a disjunction \
        or proposition has; an expression's case states its equation and names it, `Case p, \
        where e = p, and call this h`"
    -- The case of an induction is the record's innermost induction in its block.
    let frame? ← Hygiene.caseFrame? goal named (hypothesesOf alt)
    named ← unifyCase named goal alt
    let remaining ← withGoalsOutside (goals.filter (· != goal)) <| Hygiene.withCaseFrame frame? <|
      Blocks.withBlock .case stx (caseBlock stx) named (evalTacticAt (caseBlock stx) named)
    unless remaining.isEmpty do Term.reportUnsolvedGoals remaining
    setGoals (goals.filter (· != goal))
    return
  checkNotOmitted pattern
  -- A value is about the names in scope: after `Let k ∈ ℕ`, `k + 1` is no rule's, though `n + 1` may be.
  for (goal, (_, alt)) in cases do goal.withContext do
    let mut scope ← Names.scopeHere
    let mut taken : Array (Name × Names.Meaning × Name) := #[]
    for x in (Cases.patternIdents pattern).map (·.getId) do
      if taken.any (·.1 == x) then continue
      let (some meaning, some new) := (Names.meaning? scope x, ← Names.forValue? scope) | continue
      taken := taken.push (x, meaning, new)
      scope := scope.enter new
    let some (x, meaning, _) := taken[0]? | return
    let another (n : Name) : Option Name := (taken.find? (·.1 == n)).map (·.2.2)
    if (← Cases.patternNames? (Cases.renamePatternIdents another pattern) alt).isSome then
      let written := onOneLine (← getFileMap).source (tokensOf pattern) another
      let letters := if taken.size == 1 then "a letter that has" else "letters that have"
      throwErrorAt pattern (← Names.refusal x meaning s!"Write `Case {written}`, with {letters} none.")
  let rules ← cases.mapM fun (goal, (_, alt)) => goal.withContext do
    return m!"{alt.name} ({← ppExpr alt.value})"
  throwErrorAt pattern m!"this case names none of the rules open here: {MessageData.joinSep rules ", "}"

/--
`We use induction on k, proving P for k = a, …, b`: the stated motive, the textbook's "we prove by induction on k that P(k)" for
the values `a` to `b`, from any start `a`. Its cases are an induction's, each a `Case` and its
block: `Case a`, the start, with `this : a ≤ b`; and `Case j + 1`, the value after `j`, with
`this : a ≤ j`, `this : j + 1 ≤ b` and the induction hypothesis, `P` for `j`. After them, `this :
a ≤ b → P` at `b` is a fact for the rest of the proof (`Rule.statedMotive`). The variable after
`for` is the one inducted on. It replaces Axler's process and its steps.
-/
syntax (name := statedMotive) (&"We" <|> &"we") &"use" &"induction" &"on" ident ","
  &"proving" formulaBeforeFor &"for" ident " = " term "," "…" "," formula : arta_sentence

/-- The parts of a stated motive, `We use induction on k, proving P for k = a, …, b`: the variable,
the state `P`, the start `a` and the last value `b`. -/
def statedMotiveParts (stx : Syntax) : Ident × Syntax × Syntax × Syntax :=
  (⟨stx[4]⟩, stx[7], stx[11], stx[15])

/-- What the stated motive says of its range that its proof does not record: the variable after
`for` is the one inducted on. -/
def checkStatedMotive (stx : Syntax) : MetaM Unit := do
  unless stx[9].getId == stx[4].getId do
    throwErrorAt stx[9] m!"the range is of {stx[9].getId}, but the induction is on {stx[4].getId}: \
      write `for {stx[4].getId} = {(stx[11].reprint.getD "a").trimAscii.toString}, …, \
      {(stx[15].reprint.getD "b").trimAscii.toString}`"

/-- The cases of a stated motive, as `Case` reads an induction's (`Cases.Alt`): the start, with no
binders; and the value after `j`, `j + 1`, its binders `j` and the induction hypothesis for it. -/
def statedMotiveAlts (a : Expr) (j ih : Expr) : MetaM (Cases.Alt × Cases.Alt) := do
  let first : Cases.Alt := { name := `start, value := a, binders := #[], hypothesisFor := #[] }
  let value ← mkAppM ``HAdd.hAdd #[j, mkNatLit 1]
  let next : Cases.Alt :=
    { name := `next, value, binders := #[j, ih], hypothesisFor := #[none, some 0],
      isHypothesis := #[false, true], isExplicit := #[true, true] }
  return (first, next)

@[tactic statedMotive] def elabStatedMotive : Tactic := fun stx => withMainContext do
  checkStatedMotive stx
  let (k, stated, startStx, lastStx) := statedMotiveParts stx
  let a ← instantiateMVars (← classically (elabTerm startStx (some (mkConst ``Nat))))
  let b ← instantiateMVars (← classically (elabTerm lastStx (some (mkConst ``Nat))))
  let state ← instantiateMVars
    (← classically (elabTerm (← `(fun ($k:ident : Nat) => $(⟨stated⟩)))
      (some (← mkArrow (mkConst ``Nat) (mkSort Lean.Level.zero)))))
  let goal ← getMainGoal
  let target ← goal.getType
  let stateAt (e : Expr) := (mkApp state e).headBeta
  let first ← mkFreshExprSyntheticOpaqueMVar
    (← mkArrow (← mkAppM ``LE.le #[a, b]) (stateAt a)) `case_start
  let stepType ← withLocalDeclD `j (mkConst ``Nat) fun jv => do
    let next ← mkAppM ``HAdd.hAdd #[jv, mkNatLit 1]
    let body ← mkArrow (← mkAppM ``LE.le #[a, jv]) (← mkArrow (← mkAppM ``LE.le #[next, b])
      (← mkArrow (stateAt jv) (stateAt next)))
    mkForallFVars #[jv] body
  let step ← mkFreshExprSyntheticOpaqueMVar stepType `case_next
  let finishBody ← mkFreshExprSyntheticOpaqueMVar
    (← mkArrow (← mkArrow (← mkAppM ``LE.le #[a, b]) (stateAt b)) target)
  goal.assign (mkAppN (mkConst ``Rule.statedMotive) #[target, a, b, state, first, step, finishBody])
  -- The cases, their binders introduced, so that `Case a` and `Case j + 1` name them as an
  -- induction's cases are named.
  let (_, firstCase) ← first.mvarId!.intro `this
  firstCase.headBetaType
  let (jv, afterJ) ← step.mvarId!.intro (← mkFreshUserName `j)
  let (facts, stepCase) ← afterJ.introN 3 [`this, `this, (← mkFreshUserName `ih)]
  stepCase.headBetaType
  let (firstAlt, nextAlt) ← stepCase.withContext do
    statedMotiveAlts a (mkFVar jv) (mkFVar facts[2]!)
  openCases.modify (·.insert firstCase (0, firstAlt) |>.insert stepCase (1, nextAlt))
  let analysis : Analysis :=
    { cases := #[firstCase, stepCase], value? := some k.getId, induction := true,
      eliminator? := some ``Rule.statedMotive }
  analyses.modify (·.push analysis)
  Hygiene.recordInductionCases #[firstCase, stepCase] (← Hygiene.siteOf stx k)
  let (_, finish) ← finishBody.mvarId!.intro `this
  replaceMainGoal [firstCase, stepCase, finish]

/-- The words of a stated motive for the process `We do so through the process described below
with m steps, after step k of which P`: `We use induction on k, proving P for k = 1, …, m`. -/
def processConversion (source : String) (stx : Syntax) : String :=
  let text (s : Syntax) : String := match s.getPos?, s.getTailPos? with
    | some start, some stop => String.Pos.Raw.extract source start stop
    | _, _ => "_"
  s!"We use induction on {text stx[13]}, proving {text stx[16]} for {text stx[13]} = 1, …, {text stx[8]}"

/--
`We do so through the process described below with m steps, after step k of which P` (also
`We do this through the process`) is no longer a form of ArtaReader: it is
refused, with the stated motive to write, `We use induction on k, proving P for k = 1, …, m`, which
the development tool --check forms` writes in its place.
-/
syntax (name := processSentence) &"We" &"do" (&"so" <|> &"this") &"through" &"the" &"process"
  (&"described" &"below")? &"with" term:max &"steps" "," &"after" &"step" ident &"of" &"which"
  formula : arta_sentence

@[tactic processSentence] def elabProcess : Tactic := fun stx => do
  let source := (← getFileMap).source
  let written := match stx.getPos?, stx.getTailPos? with
    | some start, some stop => String.Pos.Raw.extract source start stop
    | _, _ => "We do so through the process"
  throwErrorAt stx m!"`{written}` is no longer a form of ArtaReader, an induction over a process's \
    steps: write `{processConversion source stx}`, and its cases `Case 1` and `Case j + 1`"

/-- The first line, after `Step 1`, that is not the first step's: the next line at `Step 1`'s
column or left of it that is not blank, perhaps the general step's `Step k`. -/
def stepTextEnd (lines : Array String) (line column : Nat) : Nat := Id.run do
  let mut i := line
  while i < lines.size do
    let text := lines[i]!
    let indent := (text.toList.takeWhile (· == ' ')).length
    if !text.trimAscii.toString.isEmpty && indent ≤ column then return i
    i := i + 1
  return i

/--
`Step 1` and `Step k, for k = 2, …, m`, the steps of Axler's process, are no longer forms of
ArtaReader: each is refused with the case of the stated motive to write.
`Step 1` is `Case 1`. `Step k` is `Case j + 1`, the case of the value after `j`, whose text speaks
of `k`, defined as `j + 1` in its first sentence, `Define k = j + 1`.
-/
syntax (name := stepSentence) &"Step" (num <|> (ident ("," &"for" ident " = " num "," "…" ","
  term)?)) : arta_sentence

@[tactic stepSentence] def elabStep : Tactic := fun stx => do
  let fileMap ← getFileMap
  let source := fileMap.source
  let some start := stx.getPos? | throwErrorAt stx "a step of a process"
  let some stop := stx.getTailPos? | throwErrorAt stx "a step of a process"
  let written := String.Pos.Raw.extract source start stop
  let position := fileMap.toPosition start
  let lines := (source.splitOn "\n").toArray
  -- The step's text, the lines after it indented under it, which the case's block indents.
  let next := stepTextEnd lines position.line position.column
  let bodyColumn := Id.run do
    for i in [position.line:next] do
      let text := lines[i]!
      if !text.trimAscii.toString.isEmpty then return (text.toList.takeWhile (· == ' ')).length
    return position.column + 2
  let which := stx[1]
  if which.isOfKind numLitKind then
    throwErrorAt stx m!"`{written}` is no longer a form of ArtaReader, a step of a process: write \
      `Case 1`, the first case of the stated motive, `We use induction on k, proving P for k = 1, \
      …, m`"
  let k := which[0].getId
  -- A name for the value before step k that its text does not use.
  let used (n : String) : Bool := (lines.extract position.line next).any fun l =>
    (l.splitOn n).length > 1
  let j := (["j", "i", "l", "p", "q"].find? (!used ·)).getD "j"
  let define := "\n" ++ String.ofList (List.replicate bodyColumn ' ') ++ s!"Define {k} = {j} + 1"
  throwErrorAt stx m!"`{written}` is no longer a form of ArtaReader, a step of a process: write \
    `Case {j} + 1{define}`, the case of the value after {j} of the stated motive, `We use \
    induction on {k}, proving P for {k} = 1, …, m`, whose text speaks of {k}"

/-- What `The desired result follows from …` cites: a result or definition, retaining its
written source and resolved term, or induction hypotheses, of one field or all. -/
inductive Cited where
  | result (origin : CitationOrigin)
  | inductionHypotheses (field? : Option Name)

/-- What `The desired result follows from …` cites (`Cited`), its one `citedList` (G6) read as a
reason's is: the induction hypotheses of a field or of all; `the definition of f`, its definition
`f`; a simultaneous induction's by its claim's label; a result, by name or number. -/
def desiredCitations (stx : Syntax) : Array Cited :=
  if stx[4].getNumArgs == 0 then #[] else
  let list := stx[4][1]
  (finalListItems list[0] list[1].getArgs).map fun cited =>
    if cited.getKind == ``inductionHypotheses then .inductionHypotheses none
    else if cited.getKind == ``inductionHypothesis then
      .inductionHypotheses (if cited[3].getNumArgs != 0 then some cited[3][1].getId else none)
    else
      let resolved :=
        -- `(b) for t`: a simultaneous induction's hypothesis, by its name.
        if cited.getKind == ``claimHypothesis then citedReason cited
        -- `the definition of f`: the definition `f`.
        else if cited.getKind == ``definitionOf then cited[3]
        -- `this`: the fact named `this`, the latest, by its name.
        else if cited.getKind == ``citedThis then mkIdentFrom cited `this
        else cited
      .result { written := cited, resolved }

/-- The list `The desired result follows from …` writes as Lean writes one, `X, Y, Z`, refused
(`refuseListedAfter`). -/
def refuseDesiredList (stx : Syntax) : TacticM Unit := do
  if stx[4].getNumArgs == 0 then return
  let list := stx[4][1]
  refuseListedAfter list[0] list[1].getArgs

/-- The results and definitions among what is cited. -/
def resultsCited (cited : Array Cited) : Array Syntax :=
  cited.filterMap fun | .result origin => some origin.resolved | _ => none

/-- In `In … , S`, the induction hypotheses of the case `S` is checked in, which a citation of
all the induction hypotheses means there, whatever their names, if the analysis is an
induction (`ownOnly`); and whether `S` has cited them in a case that has some, and in one that
has none. In the cases of a case analysis, the induction hypotheses are those in scope, of an
induction around it. -/
structure EachCaseHypotheses where
  current : Array FVarId
  /-- Their names, by which they are found again where a case analysis inside the case has
  reverted and reintroduced them. -/
  names : Array Name := #[]
  ownOnly : Bool := true
  citedWithSome : Bool := false
  citedWithNone : Bool := false

/-- The induction hypotheses of the case `In … , S` is checked in (`EachCaseHypotheses`). -/
initialize eachCaseHypotheses : ProofLocal (Option EachCaseHypotheses) ← ProofLocal.register none

/-- Run `x` for a case of `In … , S` whose induction hypotheses are `ihs`, recording whether it
cited them, as `record` has recorded for the cases before. -/
def withEachCaseHypotheses {α : Type} {m : Type → Type} [Monad m] [MonadLiftT IO m]
    [MonadEnv m] [MonadFinally m] (ihs : Array FVarId) (names : Array Name)
    (record : IO.Ref EachCaseHypotheses) (x : m α) : m α := do
  let outer ← eachCaseHypotheses.get
  let before ← (record.get : IO _)
  eachCaseHypotheses.set (some { before with current := ihs, names })
  try x
  finally
    if let some after ← eachCaseHypotheses.get then (record.set after : IO _)
    eachCaseHypotheses.set outer

/-- The induction hypotheses cited, each those of one field or all; an error if the case has
none to cite. In `In … , S`, all of them are the case's, and a case with none cites none: the
citation is of those the cases have (`EachCaseHypotheses`). -/
def citedHypotheses (ref : Syntax) (cited : Array Cited) : MetaM (Array (Array LocalDecl)) :=
  cited.filterMapM fun
    | .result _ => pure none
    | .inductionHypotheses field? => do
      let found ← match field? with
        | some field => pure (← Cases.citedHypothesis? (some field)).toArray
        | none => do
          -- Under hygiene, the innermost induction's own (`ArtaReader.Hygiene`).
          if ← Hygiene.enabled then
            let lctx ← getLCtx
            pure ((← Hygiene.innermost?).map (·.hypotheses.filterMap lctx.find?) |>.getD #[])
          else Cases.inductionHypotheses
      let each? ← eachCaseHypotheses.get
      -- In the cases of an induction, the case's own, which its justification must use. A case
      -- with none of its own cites those of an induction around it, if any, without requiring
      -- their use.
      let each? := each?.filter (·.ownOnly)
      if let (none, some each) := (field?, each?) then
        let lctx ← getLCtx
        let own := lctx.decls.toArray.filterMap id |>.filter fun d =>
          !d.isImplementationDetail &&
            (each.current.contains d.fvarId || each.names.contains d.userName)
        let inScope := !own.isEmpty || !found.isEmpty
        eachCaseHypotheses.set (some (if inScope then { each with citedWithSome := true }
          else { each with citedWithNone := true }))
        return if own.isEmpty then none else some own
      if found.isEmpty then
        throwErrorAt ref "the text cites the induction hypotheses, but no induction is in \
          progress here"
      return some found

/-- Close the main goal by `justification?` (or a draft), which must use each result `cited`,
as `The desired result follows from X` says. -/
def closeDesired (stx : Syntax) (cited : Array Cited) (justification? : Option Syntax) :
    TacticM Unit := withMainContext do
  let target ← getMainTarget
  let hypotheses ← citedHypotheses stx cited
  -- Keep the authored citation through lowering: a generated hypothesis name alone
  -- cannot tell the reader whether the text named a fact or only referred to `this`.
  let origins ← cited.flatMapM fun
    | .result origin => do
      return (← Numbering.resolveCitations #[origin.resolved]).map fun resolved =>
        { origin with resolved }
    | .inductionHypotheses _ => pure #[]
  let cited := origins.map (·.resolved)
  let inductionOrigins := hypotheses.flatten.map fun decl => {
    written := mkNode ``inductionHypotheses #[]
    resolved := (mkIdent decl.userName).raw : CitationOrigin }
  recordCitationOrigins stx (origins ++ inductionOrigins) target
  let eachUsed (proof : Expr) : TacticM Unit := do
    for c in cited do
      unless ← usesCitation proof #[c] justification?.toArray do
        assertionFails c m!"the justification does not use {c}, which the sentence cites"
    for ihs in hypotheses do
      unless ← usesFact proof ihs do
        assertionFails stx m!"the justification does not use the induction hypothesis the \
          sentence cites"
  -- A draft must use each result too, as the sentence requires, not only one of them; a
  -- justification is checked for each below, by name.
  -- The hypotheses cited are named visibly: the justification may use them, though an inner
  -- induction hides them (`ArtaReader.Hygiene`).
  let proof ← Hygiene.withVisible (hypotheses.flatten.map (·.fvarId)) <|
    discharge stx target (if justification?.isSome then #[] else cited) justification?
      ((← lineIndent stx) + 2) (requirement := meets eachUsed)
  -- An admitted obligation, a draft that failed or a first pass's, is not checked against a
  -- `sorry`.
  unless proof.hasSorry do eachUsed proof
  closeMainGoal `Arta (mkAppN (mkConst ``Rule.closes) #[target, target, ← mkEqRefl target, proof])

/--
`The desired result follows from X, Y, and Z`: the goal holds, by a justification (`:= j`,
or a draft) that uses each result cited, as "The desired result follows from 3.71, 3.70,
and 3.40"; also `from the definitions of f and g`, and with no citation. In lowercase after
`In each case,` or `To do this,`.
-/
syntax (name := desiredFollows) (&"The" <|> &"the") &"desired" &"result" &"follows"
  (ppSpace &"from" followedFrom)? (justification)? : arta_sentence

@[tactic desiredFollows] def elabDesiredFollows : Tactic := fun stx => do
  refuseDesiredList stx
  closeDesired stx (desiredCitations stx) (justificationTerm stx[5])

/-- Which cases `In … , S` speaks of: each case of the analysis in progress, before the text
has given any; each remaining one, after it has given some; or those its patterns name. -/
syntax eachCaseSelector := &"each" (&"remaining")? &"case"
/-- The cases `In the cases p, q, and r, S` names, as `Case` patterns. -/
syntax namedCasesSelector := atomic(&"the" &"cases") caseItem
  (atomic(", " notFollowedBy(&"and") caseItem))* (",")? &"and" caseItem
/-- The case `In the case p, S` names, as a `Case` pattern. -/
syntax namedCaseSelector := &"the" &"case" caseItem
/-- Which cases `In … , S` speaks of (`eachCaseSelector`, `namedCasesSelector`,
`namedCaseSelector`). -/
syntax caseSelector := eachCaseSelector <|> namedCasesSelector <|> namedCaseSelector

/-- The sentence `In … , S` holds, on the comma's own line: what begins on a later line is the
form's block, read with a block's column rules (`Lean.Parser.Tactic.tacticSeqIndentGt`), as the
Definition's grammar gives the form (`Q  In each case, {p̄}`). The contained sentence adds no node
of its own. -/
def sentenceOnCommaLine : Parser.Parser :=
  Parser.notFollowedBy Parser.checkLinebreakBefore "a sentence on the comma's line" >>
    Arta.sentence

/-- The sentence on the comma's line prints as a sentence does. -/
@[combinator_formatter sentenceOnCommaLine]
def sentenceOnCommaLine.formatter : PrettyPrinter.Formatter := Arta.sentence.formatter

/-- The sentence on the comma's line parenthesizes as a sentence does. -/
@[combinator_parenthesizer sentenceOnCommaLine]
def sentenceOnCommaLine.parenthesizer : PrettyPrinter.Parenthesizer := Arta.sentence.parenthesizer

/--
`In each case, S`, `In each remaining case, S`, and `In the cases p, q, and r, S` (also `In the
case p, S`): the sentence `S`, or the indented block of sentences after the comma, is the proof
of each case it speaks of, elaborated and checked afresh in each, as a book's "in each case,
the claim follows from the definitions", or "in the cases var, lam, and ulam, evaluation spends
no fuel", says of cases alike. `In each case` speaks of every case of the analysis in progress,
before the text gives any; `In each remaining case`, of those left after the text has given
some, an error where the text has given them all, since it would speak of none; `In the cases p
and q`, of those its patterns name, as `Case` patterns do, naming their fields, or by a rule's
name alone, as `var`, its fields named as `In each case` names them, in any order among the
`Case`s; a disjunction's or a proposition's by their disjuncts, `In the case ¬ p`. In each case,
the variable the cases are of stands for the case's value, as `e` for `var i` in the case
`var i`, so that `S` may state what it says of each; the fields have their rule's names where
the text names none, if no other field or fact has that name, and each induction hypothesis is
named after its field, `ihn` for `n`.
-/
syntax (name := eachCaseSentence) &"In" caseSelector "," ppSpace
  (atomic(sentenceOnCommaLine) <|> Lean.Parser.Tactic.tacticSeqIndentGt) : arta_sentence

/-- What `In … , S` speaks of (`caseSelector`). -/
inductive CaseSelection where
  | each (remaining : Bool)
  | named (patterns : Array Syntax)

/-- What the sentence `stx`, an `eachCaseSentence`, speaks of. -/
def caseSelectionOf (stx : Syntax) : CaseSelection :=
  let selector := stx[1][0]
  if selector.getKind == ``eachCaseSelector then .each (selector[1].getNumArgs != 0)
  else if selector.getKind == ``namedCaseSelector then .named #[selector[2]]
  else .named (#[selector[2]] ++ selector[3].getArgs.map (·.getArgs.back!) ++ #[selector[6]])

/-- Why `In each remaining case, S` is refused where the text has given every case: it would
speak of no case, so that `S`, checked in none, could say anything. -/
def noCaseRemains : String :=
  "no case remains: the text has given every case of the analysis, so this sentence would speak \
    of none, and nothing would check what it says"

/-- The proof `In … , S` gives each case it speaks of: the sentence, or the block. -/
def eachCaseBody (stx : Syntax) : Syntax := stx[3]

/-- `goal` with `name`, the variable a case analysis is of, defined as the case's value, so
that a text speaking of each case may state what it says of it. Nothing where the value
mentions a variable gone from the case, as a case whose indices were unified may have. -/
def defineCaseValue (goal : MVarId) (alt : Cases.Alt) (name? : Option Name) :
    MetaM MVarId := goal.withContext do
  let some name := name? | return goal
  let value ← instantiateMVars alt.value
  let lctx ← getLCtx
  if value.hasAnyFVar (fun f => !lctx.contains f) then return goal
  let (_, defined) ← (← goal.define name (← inferType value) value).intro1P
  return defined

/-- Run `x`, catching what it throws without undoing what it reported, as a `catch` in
`TacticM`, which restores the state, would. -/
def keepingReports (x : TacticM Unit) : TacticM (Option Exception) := fun ctx s => do
  try x ctx s; return none
  catch e => return some e

/-- `x` with the message log empty, and then the messages before put back ahead of those `x`
leaves, however `x` ends: a timeout, a runtime exception that no `catch` sees, would otherwise
leave the log as `x` left it, the declaration's earlier messages lost. -/
def withOwnMessages {α : Type} (x : TacticM α) : TacticM α := do
  let log ← Core.getMessageLog
  Core.resetMessageLog
  tryFinally x do Core.setMessageLog (log ++ (← Core.getMessageLog))

@[tactic eachCaseSentence] def elabEachCase : Tactic := fun stx => do
  let goals ← getUnsolvedGoals
  let table ← openCases.get
  let some first := goals.find? table.contains
    | -- After an analysis of this proof whose cases the text has all given, none remains.
      if caseSelectionOf stx matches .each true then
        let mctx ← getMCtx
        if (← analyses.get).any (·.cases.any (mctx.findDecl? · |>.isSome)) then
          throwErrorAt stx[1] noCaseRemains
      throwErrorAt stx "the text speaks of the cases, but no case is open"
  let some analysis := (← analyses.get).find? (·.cases.contains first)
    | throwErrorAt stx "the text speaks of the cases, but no case analysis is in progress"
  let open_ := goals.filter analysis.cases.contains
  let given := analysis.cases.filter (!goals.contains ·)
  -- Each case spoken of, with its pattern and the names that it gives the binders, if it has one.
  let selected : Array (MVarId × Option (Syntax × Array Name)) ← match caseSelectionOf stx with
    | .each remaining =>
      if remaining && given.isEmpty then
        throwErrorAt stx[1] "the text has given no case yet, so every case remains: say `In \
          each case`"
      if !remaining && !given.isEmpty then
        throwErrorAt stx[1] m!"the text has given {given.size} of the cases already: say `In \
          each remaining case`"
      pure (open_.toArray.map (·, none))
    | .named patterns => do
      let mut chosen := #[]
      for pattern in patterns do
        let mut found? := none
        for goal in open_ do
          if chosen.any (·.1 == goal) then continue
          let some (_, alt) := table[goal]? | continue
          -- A case of a disjunction or a proposition is named by its disjunct, `¬ p`, in any
          -- order among the `Case`s.
          if alt.disjunct?.isSome then
            if ← goal.withContext (statesDisjunct pattern alt) then
              found? := some (goal, none)
              break
            continue
          -- A rule's name alone, `var`, is its case with the fields named as `In each case`
          -- names them.
          if Cases.namesRuleAlone pattern alt then
            found? := some (goal, none)
            break
          if let some names ← goal.withContext (Cases.patternNames? pattern alt) then
            found? := some (goal, some (pattern, names))
            break
        let some found := found?
          | checkNotOmitted pattern
            throwErrorAt pattern "this case names none of the cases open here"
        chosen := chosen.push found
      pure chosen
  let body := eachCaseBody stx
  -- An unjustified body is a draft in each case, whose own message shows the case's obligation:
  -- every case is tried, and no other error is added.
  let drafted := (body.find? (·.getKind == ``Arta.justification)).isNone
  let record ← IO.mkRef ({ current := #[], ownOnly := analysis.induction } : EachCaseHypotheses)
  for ((case, names?), i) in selected.zipIdx do
    let some (_, alt) := table[case]? | continue
    let named ← match names? with
      | some (pattern, names) => nameCaseBinders case alt names #[pattern] analysis.value?
      | none => case.withContext do
        let lctx ← getLCtx
        let binderNames ← alt.binders.mapM fun b =>
          if b.isFVar then b.fvarId!.getUserName else pure .anonymous
        let inScope (n : Name) : Bool := (lctx.findFromUserName? n).isSome
        nameCaseBinders case alt (defaultCaseNames alt binderNames inScope)
    -- The case of an induction is the record's innermost induction in it.
    let frame? ← Hygiene.caseFrame? case named (hypothesesOf alt)
    let named ← unifyCase named case alt
    let named ← defineCaseValue named alt analysis.value?
    setGoals [named]
    let hypotheses := (alt.binders.zip alt.isHypothesis).filterMap fun (b, isHypothesis) =>
      if isHypothesis && b.isFVar then some b.fvarId! else none
    let hypothesisNames ← named.withContext do
      hypotheses.filterMapM fun h => do return (← getLCtx).find? h |>.map (·.userName)
    -- Whether this case reported an error, its own messages read apart from the earlier ones.
    let failed ← withOwnMessages <| withGoalsOutside (goals.filter fun g =>
        !selected.any (·.1 == g)) do
      let thrown ← Hygiene.withCaseFrame frame? <|
          withEachCaseHypotheses hypotheses hypothesisNames record <| keepingReports do
        -- The body is the text's once: in every case after the first, a replay of it.
        if i == 0 then evalTactic body else Blocks.asReplay (evalTactic body)
        let left ← getUnsolvedGoals
        unless left.isEmpty do Term.reportUnsolvedGoals left
      if let some e := thrown then logException e
      return (← Core.getMessageLog).hasErrors
    -- One case's failure is the sentence's; the others are not tried, their errors the same.
    if failed && !drafted then
      let message ← named.withContext do
        addMessageContext m!"the proof the sentence gives fails in the case {alt.name},\
          {indentExpr alt.value}"
      logErrorAt stx[1] message
      for g in (← getUnsolvedGoals) ++ selected.toList.map (·.1) do
        unless ← g.isAssigned do g.admit
      break
  let cited ← record.get
  if cited.citedWithNone && !cited.citedWithSome then
    logErrorAt stx[1] "the text cites the induction hypotheses, but no case it speaks of has one \
      in scope"
  setGoals (goals.filter fun g => !selected.any (·.1 == g))

/-- The part names of the open case `alt` of an induction by `eliminator?`, among the cases `alts`
of that induction: those the principle declares (`ArtaReader.CaseNames`), or, if it declares none and
has one case without an induction hypothesis and one with, `base case` and `inductive step`. A
stated motive has none: its cases are written by their values. -/
def casePartNames (env : Environment) (eliminator? : Option Name) (alts : Array Cases.Alt)
    (alt : Cases.Alt) : Array (List String) :=
  let hasHypothesis (a : Cases.Alt) : Bool :=
    a.isHypothesis.any id || a.hypothesisFor.any (·.isSome)
  match eliminator? with
  -- A stated motive's cases are written by their values, `Case a` and `Case j + 1`, which the core
  -- records.
  | some ``Rule.statedMotive => #[]
  | some eliminator =>
    if CaseNames.declares env eliminator then CaseNames.declared env eliminator alt.name
    else if (alts.filter hasHypothesis).size == 1 && (alts.filter (!hasHypothesis ·)).size == 1 then
      #[CaseNames.defaultName (hasHypothesis alt)]
    else #[]
  | none => #[]

/--
`Proof of the base case`, then an indented block, after `We use induction on x`: the case of the
induction the heading names by a part name its principle declares, proved by the block, its fields
named as `In each case` names them, the inducted variable's name and the induction hypothesis
after it, `ihn`. A principle declares its names,
`attribute [case_name "base case" zero] Nat.recAux`; one that declares none, and has one case
without an induction hypothesis and one with, has `base case` and `inductive step`; any other, and
the stated motive, whose cases are written by their values, takes `Case` blocks only. A heading
names one case, once, in any order beside the others. `Base case` and `Inductive step` as headings
of their own, which performed an induction the text never stated, are refused with the heading to
write.
-/
syntax (name := caseHeading) &"Proof" (&"of" <|> &"that") ProofParts.descriptor
  Lean.Parser.Tactic.tacticSeqIndentGt : arta_sentence

/-- The words a case heading writes, `base case` of `Proof of the base case`. -/
def caseHeadingWords (stx : Syntax) : List String :=
  CaseNames.headingWords stx[2].getAtomVal

@[tactic caseHeading] def elabCaseHeading : Tactic := fun stx => do
  let words := caseHeadingWords stx
  let goals ← getUnsolvedGoals
  let table ← openCases.get
  let cases := goals.filterMap fun g => table[g]?.map (g, ·)
  let some (first, _) := cases[0]?
    | throwErrorAt stx "the text begins a part of an induction, but no induction has a case open"
  let some analysis := (← analyses.get).find? (·.cases.contains first)
    | throwErrorAt stx "the text begins a part of an induction, but no induction is in progress"
  let env ← getEnv
  let alts := analysis.cases.filterMap fun g => table[g]?.map (·.2)
  let named := cases.filter fun (g, (_, alt)) =>
    analysis.cases.contains g && (casePartNames env analysis.eliminator? alts alt).contains words
  let some (goal, (_, alt)) := named[0]?
    | let names := cases.filterMap fun (g, (_, alt)) =>
        if analysis.cases.contains g then
          (casePartNames env analysis.eliminator? alts alt)[0]?.map (" ".intercalate ·)
        else none
      if names.isEmpty then
        throwErrorAt stx[2] m!"the induction's principle declares no part names, and has not one \
          case without an induction hypothesis and one with: write `Case p` for each case"
      throwErrorAt stx[2] m!"this names none of the induction's open cases: \
        {", ".intercalate (names.map fun n => s!"`{n}`")}"
  let names ← goal.withContext do
    let lctx ← getLCtx
    let binderNames ← alt.binders.mapM fun b =>
      if b.isFVar then b.fvarId!.getUserName else pure .anonymous
    pure (defaultCaseNames alt binderNames (lctx.findFromUserName? · |>.isSome))
  let named ← nameCaseBinders goal alt names
  -- The case of an induction is the record's innermost induction in its block.
  let frame? ← Hygiene.caseFrame? goal named (hypothesesOf alt)
  let named ← unifyCase named goal alt
  let block := stx[3]
  let remaining ← withGoalsOutside (goals.filter (· != goal)) <| Hygiene.withCaseFrame frame? <|
    Blocks.withBlock .case stx block named (evalTacticAt block named)
  unless remaining.isEmpty do Term.reportUnsolvedGoals remaining
  setGoals (goals.filter (· != goal))

/--
`(2.29) S`: the sentence `S` states what Axler displays and numbers 2.29; the fact it leaves
is then also called 2.29, which later sentences cite as the book's results are cited:
`using 2.29`, `By 2.29, …`, `2.29 implies that …`, `Subtracting the last equation from 2.29`.
-/
syntax (name := numberedDisplay) "(" scientific ")" ppSpace Arta.sentence : arta_sentence

@[tactic numberedDisplay] def elabNumberedDisplay : Tactic := fun stx => do
  let some number := stx[1].isLit? scientificLitKind | throwErrorAt stx[1] "a display is numbered"
  if stx[3].getKind == `Arta.similarlySentence then
    throwErrorAt stx[1] "a replay carries no number: certification reads a named fact from a step \
      that continues once, and a replay continues into its block as well. State it with another \
      word to number it, as `(2.29) Also, q := j`"
  nameFact stx[1] stx[3] (.mkSimple number)

/-- How a supposition of a labeled condition begins. -/
syntax conditionLead := supposeVerb <|> (&"First" &"suppose") <|> (&"Finally" (",")? &"suppose") <|>
  (&"Conversely" "," (&"now")? &"suppose")

/--
`Suppose (a) holds`, also `First suppose`, `Now suppose`, `Finally, suppose`, and
`Conversely, now suppose`: begin the implication from condition (a) of a result that "the
following are equivalent", with the supposition `this`. The implication's conclusion is the
condition the text names: `To prove that (b) holds, …` names it, as does its end, `…,
proving that (a) implies (b)` (or `showing that`, `which shows that`, `completing the proof
that`), `Thus (a) implies (b)`, or `This completes the proof that (a) implies (b)`; after
the end, no goal of the implication may remain, counted over the whole proof, so that in a case
the end may close the last case, every earlier one complete, but no earlier one. `, so p` (or
`, so that p`, `; thus p`) restates the condition, as in "Suppose (a) holds, so T is
self-adjoint". The result is
proved once the implications shown connect every condition. The same sentences prove a chain
of implications, `Arta.Implications [p, q, r]`, each condition implying the next, as a
claim that 7.53's implications hold for every operator, once each condition reaches the next;
an instance of a chain or an equivalence proved for every value gives the implications among
the conditions in scope.
-/
syntax (name := supposeCondition) (priority := high + 1) conditionLead (ppSpace &"that")? label
  ppSpace &"holds"
  (((", " &"so" (ppSpace &"that")?) <|> ("; " &"thus")) claimChain)? : arta_supposition

@[tactic supposeCondition] def elabSupposeCondition : Tactic := fun stx => withMainContext do
  if let some (from_, _) ← Conditions.openImplication? then
    throwErrorAt stx m!"the text supposes a condition, but the implication from \
      ({Conditions.letter from_}) is not yet concluded"
  let some (_, conditions) ← Conditions.conditionsOf? (← getMainTarget)
    | throwErrorAt stx "the text supposes a labeled condition, but the goal is not that \
        conditions are equivalent"
  let a ← Labels.labelIndex stx[2] conditions.size
  supposeConditionAt stx a (if stx[4].getNumArgs != 0 then some stx[4][1] else none)

/--
`This completes the proof that (a) implies (b)`: the last fact concludes the implication
open from (a), as a claim ending `, completing the proof that (a) implies (b)` would.
-/
syntax (name := completesImplication) &"This" &"completes" &"the" &"proof" &"that"
  implication : arta_ending

@[tactic completesImplication] def elabCompletesImplication : Tactic := fun stx =>
    withMainContext do
  let some fact ← lastFact
    | throwErrorAt stx "the text concludes an implication with the last fact, but there is none"
  concludeImplication stx stx[5][0] stx[5][2] fact.type fact.toExpr

/--
`We have shown that (a) ⇒ (b) ⇒ (c) ⇒ (a)` (also with `⟹`), optionally `,
completing the proof` or `, which shows that (a), (b), and (c) are equivalent`: each
implication stated is a fact, and together they have proved a result that "the following
are equivalent", which the `which shows that` clause states. It is an error if they have not;
the elaborator and the validator both check each implication and the statement, among the facts
the result closed with.
-/
syntax (name := implicationsShown) &"We" &"have" &"shown" &"that" label
  ((" ⇒" <|> " ⟹") label)+
  (", " ((&"completing" &"the" &"proof") <|> (&"which" (&"shows" <|> &"proves") &"that"
    labelFormula)))? : arta_sentence

/-- The labels `We have shown that (a) ⇒ (b) ⇒ …` chains, in order. -/
def shownLabels (stx : Syntax) : Array Syntax := #[stx[4]] ++ stx[5].getArgs.map (·[1])

@[tactic implicationsShown] def elabImplicationsShown : Tactic := fun stx => do
  if let some goal := (← getUnsolvedGoals).head? then
    if (← Conditions.conditionsOf? (← goal.getType)).isSome then
      -- An implication whose goal a sentence closed without naming it, as a contradiction does
      -- under `To prove that (a) holds`, is a fact here, and the equivalence may follow from it

      unless ← Conditions.closeEquivalence? goal do
        throwErrorAt stx "the text says the implications are shown, but they do not yet \
          connect every condition"
      pruneSolvedGoals
  -- What the sentence says has been shown, and what it shows, read where this proof's latest
  -- result about conditions closed, among the facts that closed it.
  let mctx ← getMCtx
  if let some closed := (← Conditions.closedEquivalences.get).reverse.find?
      (mctx.findDecl? · |>.isSome) then
    closed.withContext do
      let result ← instantiateMVars (← closed.getType)
      let some (_, conditions) ← Conditions.conditionsOf? result | return
      for (label, a, b) in ← Labels.unshown (shownLabels stx) conditions do
        assertionFails label (Labels.unshownMessage a b)
      if stx[6].getNumArgs != 0 && firstAtom stx[6][1] != "completing" then
        let (stated, _) ← Labels.labelStatement stx[6][1][3] conditions none
        unless ← isDefEq stated result do
          assertionFails stx[6][1][3] m!"the text says the implications shown prove\
            {indentExpr stated}\nbut the result is{indentExpr result}"
  if stx[6].getNumArgs != 0 && firstAtom stx[6][1] == "completing" then
    checkComplete stx[6]

/-- `First suppose p`: split an "if and only if" and begin the direction from `p`, supposing
`this : p`; `, and call this h` also calls it `h`. -/
syntax (name := firstSuppose) &"First" &"suppose" supposedFormula (atomic(namingClause))? : arta_supposition

@[tactic firstSuppose] def elabFirstSuppose : Tactic := fun stx => do
  if ← elabNamedSentence stx then return
  -- A condition of conditions the goal states equivalent, written as its formula.
  if let some a ← conditionOfFormula? stx[2] then return ← supposeConditionAt stx a none
  unless (← whnfR (← getMainTarget)).isAppOf ``Iff do
    throwError "`First suppose` begins one direction of an \"if and only if\", \
      but the goal is not one"
  let p : Term := ⟨stx[2]⟩
  evalTactic (← `(tactic| refine Arta.Rule.iff (fun ($(mkIdent `this) : $p) => ?_) ?other_direction))

/-- `Conversely, suppose q`: begin the other direction of an "if and only if", supposing
`this : q`; `, and call this h` also calls it `h`. It has priority, so that this is never read as
the claim word `Conversely` followed by the claim `suppose q`. -/
syntax (name := converselySuppose) (priority := high) &"Conversely" "," &"suppose"
  supposedFormula (atomic(namingClause))? : arta_supposition

@[tactic converselySuppose] def elabConverselySuppose : Tactic := fun stx => do
  if ← elabNamedSentence stx then return
  -- A condition of conditions the goal states equivalent, written as its formula.
  if let some a ← conditionOfFormula? stx[3] then return ← supposeConditionAt stx a none
  supposeThat ⟨stx[3]⟩

/-- `Take t`: supply `t` as the witness for an existential goal; `Take a, b` supplies `a` and
then `b` for its existentials in turn. An existential that bounds its variable, "there is C > 0
such that P", which Lean writes `∃ C > 0, P`, that is `∃ C, C > 0 ∧ P`, takes the bound with the
witness: `Take 1` leaves `P` at 1, and its bound there, `1 > 0`, is an
obligation of the sentence, justified with `:= j` or drafted; so `Take 1, 2` supplies both
witnesses of `∃ C > 0, ∃ Z, P`. Each bound is an obligation of its own, and the sentence's one
justification proves each: `Take ε / 2, ε / 2`, its line followed by `:= by positivity`. A bound is the first part of the
existential's conjunction when that part is a binder predicate on its variable: an order relation
(`>`, `≥`, `<`, `≤`) or `≠` with the variable on either side, as `C > 0` or `0 < C`; or `∈`, `∉`,
`⊆`, `⊂`, `⊇`, or `⊃` with the variable on its left, as `x ∈ S`. `∃ x, x > 0 ∧ P` written out is
the same existential. "There is a unique x > 0 such that P", `∃! x > 0, P`, takes its bound so
too, the existence that follows being `P`. Any other conjunction is not split: its parts are
proved first, as `To prove that p, …` begins the first. -/
syntax (name := takeSentence) (&"Take" <|> &"take") formula (", " formula)* (justification)? :
  arta_sentence

/-- The witnesses a `Take` supplies, in order: `Take a, b` supplies `a` for the first
existential and `b` for the next. -/
def takenWitnesses (stx : Syntax) : Array Syntax :=
  #[stx[1]] ++ stx[2].getArgs.map (·[1])

/-- Whether `e`, under the binder of an existential's variable, is a binder predicate on that
variable, the loose bound variable 0, as Lean's `∃ x > 0, P` writes `x > 0`: an order relation,
`>`, `≥`, `<`, or `≤`, or `≠`, with the variable on either side, as `x > 0` or `0 < x`; or `∈`, `∉`, `⊆`, `⊂`, `⊇`, or `⊃` with the variable on its left, as the `binderPred`
notation writes it, `x ∈ S`. Mathlib writes `⊆` of an order as `≤`, which is then an order
relation. The criterion is the form alone, so `∃ x, x > 0 ∧ P` written out is a bound too, and
`∃ x, Even x ∧ P` is not. -/
def isBinderPredicate (e : Expr) : Bool :=
  let e := e.consumeMData
  let isVariable (a : Expr) : Bool := a.consumeMData == .bvar 0
  -- `x ∈ S` is `Membership.mem S x`, the collection first.
  let isMembership (e : Expr) : Bool :=
    e.isAppOfArity ``Membership.mem 5 && isVariable e.appArg!
  -- The operands of a relation applied to `arity` arguments are its last two.
  let operands (arity : Nat) : Option (Expr × Expr) :=
    if e.getAppNumArgs == arity then some (e.getArg! (arity - 2), e.getArg! (arity - 1))
    else none
  let eitherSide (arity : Nat) : Bool :=
    (operands arity).any fun (a, b) => isVariable a || isVariable b
  let leftSide (arity : Nat) : Bool :=
    (operands arity).any fun (a, _) => isVariable a
  match e.getAppFn with
  | .const ``GT.gt _ | .const ``GE.ge _ | .const ``LT.lt _ | .const ``LE.le _ => eitherSide 4
  | .const ``Ne _ => eitherSide 3
  | .const ``HasSubset.Subset _ | .const ``HasSSubset.SSubset _ | .const ``Superset _
  | .const ``SSuperset _ => leftSide 4
  | .const ``Membership.mem _ => isMembership e
  | .const ``Not _ => e.getAppNumArgs == 1 && isMembership e.appArg!.consumeMData
  | _ => false

/-- The bound of the existential `∃ x, p x`, given `p`: where `p`'s body is a conjunction whose
first part is a binder predicate on `x` (`isBinderPredicate`), as Lean writes `∃ C > 0, q` as
`∃ C, C > 0 ∧ q`, that part and the rest, each as a function of `x`; otherwise none. Nothing is
unfolded: a bound is what the existential writes. -/
def existentialBound? (p : Expr) : Option (Expr × Expr) :=
  match p.consumeMData with
  | .lam n α body bi =>
    match body.consumeMData with
    | .app (.app (.const ``And []) bound) rest =>
      if isBinderPredicate bound then some (.lam n α bound bi, .lam n α rest bi) else none
    | _ => none
  | _ => none

/-- Supply `value` as the witness of `goal`, `∃ x : α, p x` (`Exists.{u} α p`): `Rule.take`, the
goal continuing with `p value`; or, where `p` bounds its variable (`existentialBound?`),
`Rule.takeBounded`, the goal continuing with the rest at `value`, and the bound at `value` a
goal of its own, for the sentence's obligation. Returns the goal that continues and the bound's. -/
def supplyWitness (goal : MVarId) (u : Level) (α p value : Expr) :
    MetaM (MVarId × Option MVarId) := do
  match existentialBound? p with
  | some (bound, rest) =>
    let boundGoal ← mkFreshExprSyntheticOpaqueMVar (bound.beta #[value])
    let body ← mkFreshExprSyntheticOpaqueMVar (rest.beta #[value])
    goal.assign (mkAppN (mkConst ``Rule.takeBounded [u]) #[α, bound, rest, value, boundGoal, body])
    return (body.mvarId!, some boundGoal.mvarId!)
  | none =>
    let body ← mkFreshExprSyntheticOpaqueMVar (p.beta #[value])
    goal.assign (mkAppN (mkConst ``Rule.take [u]) #[α, p, value, body])
    return (body.mvarId!, none)

/-- Whether a witness `Take` supplies is a hole, `_`, which a text does not write. -/
def isHoleWitness (w : Syntax) : Bool :=
  (w.reprint.map (·.trimAscii.toString)) == some "_"

/-- The witnesses `witnesses`, each as the goal's existentials take them in turn, a hole
left for the later witnesses' types or the property to fix: the values, each none if unfixed. -/
def takenValues (witnesses : Array Syntax) : TacticM (Array (Option Expr)) := do
  let mut values := #[]
  for w in witnesses do
    let goal ← getMainGoal
    let (value, rest) ← goal.withContext do
      let .app (.app (.const ``Exists [u]) α) p ← whnfR (← goal.getType)
        | throwErrorAt w "the goal has no existential for this witness"
      let value ← if isHoleWitness w then mkFreshExprMVar α else Term.elabTermEnsuringType w α
      let (rest, _) ← supplyWitness goal u α p value
      pure (value, rest)
    replaceMainGoal [rest]
    values := values.push value
  Term.synthesizeSyntheticMVarsNoPostponing
  values.mapM fun v => do
    let v ← instantiateMVars v
    return if v.hasExprMVar then none else some v

/-- A hole among the witnesses `Take` supplies is refused: a text names
each witness, as "take n and t", and the reader sees each. The error gives the witness the
others fix, where they fix it, so that the text can write it. -/
def refuseHoleWitness (witnesses : Array Syntax) : TacticM Unit := do
  let some i := witnesses.findIdx? isHoleWitness | return
  let values ← withoutModifyingState do
    try takenValues witnesses catch _ => pure #[]
  let some value := values[i]?.join
    | throwErrorAt witnesses[i]! "`Take` names each witness it supplies; write this one, which \
        nothing else here fixes"
  let written ← witnesses.mapIdxM fun j w => do
    if j == i then return (← ppExpr value).pretty
    return (w.reprint.getD "").trimAscii.toString
  throwErrorAt witnesses[i]! m!"`Take` names each witness it supplies; the others fix this one \
    as{indentExpr value}\nso write `Take {", ".intercalate written.toList}`"

/-- Why the goal `goal` takes no witness: it is no existential, as a conjunction, an implication,
or a statement about every value is not; `taken` witnesses came before this one, of `count`. The
message says what to write instead. -/
def noWitnessMessage (goal : Expr) (taken count : Nat) : MetaM MessageData := do
  let shown := indentExpr goal
  let isExists (e : Expr) : MetaM Bool := return (← whnfD e).isAppOfArity ``Exists 2
  -- A formula inside a sentence to write, on one line.
  let written (e : Expr) : MetaM String := return (← ppExpr e).pretty 10000
  let opening := if taken == 0 then m!"`Take` supplies a witness for an existential, but the goal is"
    else m!"`Take` supplies {count} witnesses, but after {taken} of them the goal is"
  match (← whnfR goal).consumeMData with
  | .app (.app (.const ``And _) first) second =>
    let advice ← if ← isExists second then
        pure m!"Prove its first part first, as `To prove that {← written first}, …` begins it, \
          and then take the witness of the part that remains."
      else if ← isExists first then
        pure m!"Begin the part that is an existential with \
          `To prove that {← written first}, take …`."
      else pure m!"Neither of its parts is an existential."
    -- After a witness, the conjunction is what an existential left: its first part bounds no
    -- variable, or `Take` would have taken it with the witness (`isBinderPredicate`).
    let bound := if taken == 0 then m!"" else
      m!"Its first part is no bound of a variable, which `Take` would take with the witness: \
        an order relation or `≠` with the variable on either side, as `a > 1` or `1 < a`, or \
        `∈`, `∉`, `⊆`, `⊂`, `⊇`, or `⊃` with the variable on its left. "
    return m!"{opening} a conjunction, which `Take` does not split:{shown}\n{bound}{advice}"
  | .forallE .. =>
    return m!"{opening}{shown}\nwhich is not an existential: introduce what it is about or \
      assumes first, with `Let` or `Suppose`, and then `Take` the witness."
  | _ => return m!"{opening}{shown}\nwhich is not an existential, so it takes no witness."

/-- Supply `w`, of the `count` witnesses a `Take` names, `taken` of them before it, as the witness
of the main goal's existential; where the existential bounds its variable, the bound at `w` is
returned, a goal for the sentence's obligation (`supplyWitness`). A goal that is no existential
is told what to write instead (`noWitnessMessage`); any other failure, as a witness of the wrong
type, is Lean's own. -/
def takeWitness (w : Syntax) (taken count : Nat) : TacticM (Option MVarId) := do
  let goal ← getMainGoal
  let bounded? ← goal.withContext do
    match ← whnfR (← instantiateMVars (← goal.getType)) with
    | .app (.app (.const ``Exists [u]) α) p =>
      pure ((existentialBound? p).map fun _ => (u, α, p))
    | _ => pure none
  if let some (u, α, p) := bounded? then
    let (rest, bound?) ← goal.withContext do
      -- The tactic-level checker forbids coercions; a witness is ordinary term
      -- elaboration at the existential's domain, just as in the unbounded refine path.
      let value ← withRef w <| runTermElab (Term.elabTermEnsuringType w α)
      supplyWitness goal u α p (← instantiateMVars value)
    replaceMainGoal [rest]
    return bound?
  try evalTactic (← `(tactic| refine Arta.Rule.take $(⟨w⟩) ?_))
  catch failure =>
    goal.withContext do
      let type ← instantiateMVars (← goal.getType)
      if (← whnfD type).isAppOfArity ``Exists 2 then throw failure
      throwErrorAt w (← noWitnessMessage type taken count)
  return none

/-- Prove the bounds `bounds` of the witnesses the `Take` sentence `stx` supplied, each an
obligation of its own, discharged as any other is: by the sentence's one
justification `justification?`, elaborated against each bound, so that `:= by positivity` proves
`ε / 2 > 0` and `δ > 0` alike; or else as a draft of each, recorded for `arta-lean check` each. A
later bound's draft that says only what an earlier one said is not said again. A justification
where no witness has a bound justifies nothing, and is an error. -/
def dischargeBounds (stx : Syntax) (bounds : Array MVarId) (justification? : Option Syntax) :
    TacticM Unit := do
  if bounds.isEmpty then
    if let some j := justification? then
      throwErrorAt j "`Take` is justified for the bounds of its witnesses, as `C > 0` is the \
        bound of \"there is C > 0 such that …\", but no witness here has a bound"
    return
  let mut said : Array String := #[]
  for bound in bounds do
    let before ← Core.getMessageLog
    let claim ← instantiateMVars (← bound.getType)
    let proof ← bound.withContext do
      -- A witness that did not elaborate, its error reported, leaves its bound admitted, rather
      -- than drafted and reported again.
      if claim.hasSyntheticSorry then mkSorry claim (synthetic := true)
      else discharge stx claim #[] justification? ((← lineIndent stx) + 2)
    bound.assign proof
    let added ← ((← Core.getMessageLog).toList.drop before.toList.length).mapM (·.toString)
    if !added.isEmpty && added.all said.contains then
      modifyThe Core.State ({ · with messages := before })
    else said := said ++ added

/-- The property of a goal that there is a unique value with it, `∃! x, p x`, or the same
spelled out, `∃ x, p x ∧ ∀ y, p y → y = x`, the latter's `p` read from its first part. Any
existential of a conjunction gives its first part so; a caller knows from `Rule.takeUnique` that
the goal is a unique existence. -/
def uniqueProperty? (goal : Expr) : MetaM (Option Expr) := do
  match (← whnfR goal).consumeMData with
  | .app (.app (.const `ExistsUnique _) _) p => return some p
  | .app (.app (.const ``Exists _) _) (.lam n α body bi) =>
    match body.consumeMData with
    | .app (.app (.const ``And []) property) _ => return some (.lam n α property bi)
    | _ => return none
  | _ => return none

/-- After `Rule.takeUnique` supplied the witness of `goal`, its state before that `saved`: where
the goal's property bounds its variable (`uniqueProperty?`, `existentialBound?`), as `∃! x > 0,
P` has `x > 0 ∧ P`, the witness takes its bound with it, as for `∃`, by
`Rule.takeUniqueBounded`, the existence that follows being `P` at the witness and the uniqueness
as before. Returns the bound, a goal for the sentence's obligation; none where the property has
no bound, the proof left as it is. -/
def takeUniqueBound (goal : MVarId) (saved : Tactic.SavedState) : TacticM (Array MVarId) := do
  let proof ← instantiateMVars (mkMVar goal)
  unless proof.isAppOfArity ``Rule.takeUnique 5 do return #[]
  let args := proof.getAppArgs
  -- The bound is the goal's, as it is written, not the unified property's.
  let some property ← goal.withContext do uniqueProperty? (← instantiateMVars (← goal.getType))
    | return #[]
  let some (bound, rest) := existentialBound? property | return #[]
  let levels := proof.getAppFn.constLevels!
  let tag ← goal.getTag
  saved.restore
  goal.withContext do
    let (α, t) := (args[0]!, args[2]!)
    let boundGoal ← mkFreshExprSyntheticOpaqueMVar (bound.beta #[t])
    let existence ← mkFreshExprSyntheticOpaqueMVar (rest.beta #[t]) tag
    let uniquenessType ← withLocalDeclD `y α fun y => do
      mkForallFVars #[y] (← mkArrow (mkAnd (bound.beta #[y]) (rest.beta #[y])) (← mkEq y t))
    let uniqueness ← mkFreshExprSyntheticOpaqueMVar uniquenessType `uniqueness
    goal.assign (mkAppN (mkConst ``Rule.takeUniqueBounded levels)
      #[α, bound, rest, t, boundGoal, existence, uniqueness])
    replaceMainGoal [existence.mvarId!, uniqueness.mvarId!]
    return #[boundGoal.mvarId!]

@[tactic takeSentence] def elabTake : Tactic := fun stx => classically <| withMainContext do
  let witnesses := takenWitnesses stx
  refuseHoleWitness witnesses
  let bounds ← if witnesses.size > 1 then
      witnesses.zipIdx.filterMapM fun (w, taken) => takeWitness w taken witnesses.size
    else
      -- "There exists a unique x": the witness, then that it is the only one, a goal tagged
      -- `uniqueness` for "To prove uniqueness, …"; whether written with `∃!` or spelled out.
      let saved ← saveState
      let goal ← getMainGoal
      let unique ← try
          evalTactic (← `(tactic| refine Arta.Rule.takeUnique $(⟨stx[1]⟩) ?_ ?uniqueness))
          pure true
        catch _ =>
          saved.restore
          pure false
      if unique then takeUniqueBound goal saved
      else pure (← takeWitness stx[1] 0 1).toArray
  let written := witnesses.map fun w => (w.reprint.getD "").trimAscii.toString
  recordTakenBounds s!"Take {", ".intercalate written.toList}" bounds (← getMainGoal)
  dischargeBounds stx bounds (justificationTerm stx[3])

/-- A local definition: an explicit value, a formula, or a unique specification. The
same defining left side and unique-value binder are used under a `Definition` heading. -/
declare_syntax_cat arta_definition

/-- The explicit-value mode of `Define`. -/
syntax (name := defineTermSentence) ident ((" : " formula) <|> (" = " formula)) : arta_definition

/-- `Define x = t` names a value, `Define x : τ by x v = e` gives its formula, and
`Define x to be the unique y ∈ τ such that P` gives its unique specification. A construction
block proves existence and uniqueness before introducing the defined object. Uses
`withPositionIfUnset` so a contained `Define` (such as `(2.3) Define …`) preserves the sentence's
`Layout.lineMarginPos` saved by `readSentenceFn` instead of overwriting it with `Define`'s
mid-line column. -/
syntax (name := defineSentence) withPositionIfUnset(&"Define" arta_definition) : arta_sentence

/-- The selected definition mode, with the common `Define` keyword restored. Consumers read
this normalized syntax, preserving each mode's independently checked obligation. -/
def definitionMode (stx : Syntax) : Syntax :=
  mkNode stx[1].getKind (#[stx[0]] ++ stx[1].getArgs)

@[tactic defineSentence] def elabDefine : Tactic := fun stx => evalTactic (definitionMode stx)

@[tactic defineTermSentence] def elabDefineTerm : Tactic := fun stx => classically do
  let x : Ident := ⟨stx[1]⟩
  let stated := stx[2]
  if beginsWith stated "=" then
    defineAs x none ⟨stated[1]⟩
    return
  match typedBinder stated[1] with
  | (type, some ("=", value)) => defineAs x (some ⟨type⟩) ⟨value⟩
  | _ => throwErrorAt stx "`Define` names a term: write `Define x = t` or `Define x : τ = t`"

/-- A verb for what is to be proved: `show` or `prove`, and their synonyms `check` and `verify`. -/
syntax showVerb := &"show" <|> &"prove" <|> &"check" <|> &"verify"

/-- Restate the goal as `stated`, which must be it. The restated goal is a fresh one, so
that a faithful restatement is not mistaken for a no-op. -/
def restateGoal (stated : Syntax) : TacticM Unit := withMainContext do
  let claim ← elabProposition stated
  unless ← isDefEq claim (← getMainTarget) do
    throwErrorAt stated m!"this sentence states the goal, but{indentExpr claim}\nis not\
      {indentExpr (← getMainTarget)}"
  let claim ← instantiateMVars claim
  let restated ← mkFreshExprSyntheticOpaqueMVar claim
  (← getMainGoal).assign (mkAppN (mkConst ``Rule.restate)
    #[claim, ← getMainTarget, ← mkEqRefl claim, restated])
  replaceMainGoal [restated.mvarId!]

/-- `We need to show p`, or `We need to show that p`: restate the goal, which must be `p`. -/
syntax (name := weShow) &"We" &"need" &"to" &"show" (ppSpace &"that")? formula : arta_reduction

@[tactic weShow] def elabWeShow : Tactic := fun stx => restateGoal stx[stx.getNumArgs - 1]

/-- `It remains to show p`: one goal of the part or direction being proved is open, and it is `p`;
the goal `q ∧ p`, or `p ∧ q`, with `q` already known, leaves `p`. -/
syntax (name := remainsSentence) &"It" &"remains" &"to" showVerb (ppSpace &"that")? formula : arta_reduction

/-- Whether a goal is one a ArtaReader split left for later text: the other direction of an
equivalence, a later part, uniqueness, what follows an aim's block, or a condition to resume.
`It remains to show` does not count it: it speaks of the part or direction being proved. -/
def isLaterGoal (g : MVarId) : MetaM Bool := do
  let tag := (← g.getTag).eraseMacroScopes
  let isPart := match tag with
    | .str .anonymous s => s.startsWith "part_"
    | _ => false
  return tag == `other_direction || tag == `uniqueness || tag == `rest_of_aim || isPart ||
    (Conditions.resumesFrom? tag).isSome

/-- `It remains to show q` where the goal is a conjunction one of whose conjuncts is already a
fact: the other, `q`, is what remains (`Rule.remainsRight`, `Rule.remainsLeft`). -/
def remainsConjunct (stated : Syntax) : TacticM Bool := withMainContext do
  let target ← getMainTarget
  let some (a, b) := (← whnfR target).and? | return false
  let claim ← withoutModifyingState (instantiateMVars (← elabProposition stated))
  if ← withoutModifyingState (isDefEq claim target) then return false
  let claim ← instantiateMVars (← elabProposition stated)
  for (known, remaining, rule) in [(a, b, ``Rule.remainsRight), (b, a, ``Rule.remainsLeft)] do
    if ← withReducible (isDefEq claim remaining) then
      if let some fact ← knownFact? known then
        let rest ← mkFreshExprSyntheticOpaqueMVar remaining
        (← getMainGoal).assign (mkApp4 (mkConst rule) a b fact.toExpr rest)
        replaceMainGoal [rest.mvarId!]
        return true
  return false

@[tactic remainsSentence] def elabRemains : Tactic := fun stx => withMainContext do
  let main ← getMainGoal
  let others ← (← getUnsolvedGoals).filterM fun g => return g != main && !(← isLaterGoal g)
  unless others.isEmpty do
    assertionFails stx m!"`It remains to show` says one goal is open, but {others.length + 1} are"
  unless ← remainsConjunct stx[5] do restateGoal stx[5]

/-- `This completes the proof`: no goal of the whole proof remains, outside the block of a case
or a claim that the sentence is in as well as within it. -/
syntax (name := completesSentence) &"This" &"completes" &"the" &"proof" : arta_ending

@[tactic completesSentence] def elabCompletes : Tactic := fun stx => do
  -- The whole proof's, not only the block's.
  let remaining ← openGoalsOfProof
  unless remaining.isEmpty do
    assertionFails stx m!"this sentence says the proof is complete, but {remaining.length} \
      goal(s) remain, the first being{indentD (MessageData.ofGoal remaining[0]!)}"

/-- `We claim p`, or `We claim that p`, then an indented block: prove `p` by the block and
add it as `this`; `We claim that p, and call this h` also calls it `h`. The claim ends before
the block, its own continuation lines indented more deeply than the block's, wherever they begin
(`namedBlockHead`). -/
syntax (name := weClaim) (&"We" <|> &"we") &"claim" (ppSpace &"that")? namedBlockHead
  (atomic(namingClause))? Lean.Parser.Tactic.tacticSeqIndentGt : arta_sentence

@[tactic weClaim] def elabWeClaim : Tactic := fun stx => withMainContext do
  if ← elabNamedSentence stx then return
  let claim ← instantiateMVars (← elabProposition stx[3])
  let proof ← mkFreshExprSyntheticOpaqueMVar claim
  let remaining ← withGoalsOutside (← getUnsolvedGoals) <|
    Blocks.withBlock .claim stx stx[5] proof.mvarId! (evalTacticAt stx[5] proof.mvarId!)
  unless remaining.isEmpty do
    Term.reportUnsolvedGoals remaining
  noteFact claim (← instantiateMVars proof)

/-- `It suffices to show p := j`: prove by `j` that `p` implies the goal, which becomes
`p`. -/
syntax (name := sufficesSentence) (&"It" <|> &"it") &"suffices" &"to" (&"show" <|> &"prove")
  (ppSpace &"that")? formula (citation)? (justification)? : arta_reduction

@[tactic sufficesSentence] def elabSuffices : Tactic := fun stx => withMainContext do
  let goal ← getMainGoal
  let claim ← elabProposition stx[5]
  let reduction ← discharge stx (← mkArrow claim (← getMainTarget)) ((← usingCited stx[6]))
    (justificationTerm stx[7]) ((← lineIndent stx) + 2)
  let remaining ← mkFreshExprSyntheticOpaqueMVar claim
  goal.assign (mkAppN (mkConst ``Rule.suffices) #[claim, ← goal.getType, reduction, remaining])
  replaceMainGoal [remaining.mvarId!]

/--
`Substituting e for x`: `x` replaced by `e` everywhere, by the equation `x = e` (or `e = x`)
that the justification proves, or else the latest hypothesis that states it. A variable `x`
that `e` does not mention is eliminated with its equation, as Lean's `subst` eliminates it,
each hypothesis that mentions it restated with `e`; any other term is rewritten to `e` in the
goal and in each hypothesis that mentions it, through an instance that depends on it, as
`Decidable p` on `p` in `if p then …`, as `simp only [h]` rewrites it. Several substitutions
are made in turn, each read where the ones before it leave the proof: "Substituting x for x'
and y for y'".
-/
syntax substitutionPair := notFollowedBy(&"and") formulaBeforeFor " for "
  (colGt notFollowedBy(&"and") term:max)+
@[inherit_doc substitutionPair]
syntax (name := substitutionSentence) (&"Substituting" <|> &"substituting") substitutionPair
  (atomic("," substitutionPair))* (",")? (&"and" substitutionPair)? (justification)? :
  arta_sentence

/-- The substitutions a sentence names, each its replacement and what it replaces, in order:
the term replaced an application of its first word to the others, as "for f n". -/
def substitutionPairs (stx : Syntax) : Array (Syntax × Syntax) :=
  let replaced (words : Syntax) : Syntax :=
    match words.getArgs.toList.map (·.getArgs.back!) with
    | [word] => word
    | f :: args => Syntax.mkApp ⟨f⟩ (args.toArray.map (⟨·⟩))
    | [] => words
  let pair (p : Syntax) : Syntax × Syntax :=
    (p.getArgs[p.getNumArgs - 3]!, replaced p.getArgs.back!)
  #[pair stx[1]] ++ stx[2].getArgs.map (pair ·[1]) ++
    (if stx[4].getNumArgs == 0 then #[] else #[pair stx[4][1]])

/-- The latest hypothesis stating `replaced = replacement`, or a conjunct of one, its proof,
and whether it states the equation reversed. -/
def equationFor? (replaced replacement : Expr) : MetaM (Option (Expr × Bool)) := do
  (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    -- The hypothesis, or one of its conjuncts, as `a = a' ∧ b = b'` states two equations.
    for (statement, proof) in ← conjunctsOf (← instantiateMVars d.type) d.toExpr do
      let some (_, l, r) := statement.eq? | continue
      if ← withReducible (isDefEq l replaced <&&> isDefEq r replacement) then
        return some (proof, false)
      if ← withReducible (isDefEq l replacement <&&> isDefEq r replaced) then
        return some (proof, true)
    return none

/-- Whether substituting for `replaced` eliminates it: a variable, which its replacement does
not mention. -/
def eliminates (replaced replacement : Expr) : Bool :=
  replaced.isFVar && !replacement.containsFVar replaced.fvarId!

/-- A replacement written as a type, coerced to a representative with exactly that carrier.
The source is read without an expected type, independently of its reading as the replacement
value. An unrelated dependent coercion does not authorize changing any carrier. -/
def substitutionCarrier? (written : Syntax) (replacement : Expr) : TermElabM (Option (Expr × Expr)) := do
  let saved ← saveState
  try
    let type ← Term.withoutErrToSorry <| classically (Term.elabTerm written none)
    Term.synthesizeSyntheticMVarsNoPostponing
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

/-- Normalize a substituted representative's carrier definitionally throughout its dependent
context. Replacing local types directly avoids abstracting an ill-typed equality motive over
the carrier while its operations still depend on the representative. -/
def normalizeSubstitutionCarrier (goal : MVarId) (carrier type : Expr) : MetaM MVarId := do
  let normalize (e : Expr) := Meta.transform e (pre := fun part => do
    if part.hasMVar then return .continue
    if part == carrier then return .done type
    if part.getAppFn == carrier.getAppFn && part.getAppNumArgs == carrier.getAppNumArgs then
      if ← isDefEq part carrier then return .done type
    return .continue)
  let mut goal := goal
  let decls := (← goal.getDecl).lctx.decls.toArray.filterMap id
  for decl in decls do
    let before ← goal.withContext (instantiateMVars decl.type)
    let after ← goal.withContext (normalize before)
    if before != after then goal ← goal.replaceLocalDeclDefEq decl.fvarId after
  goal.withContext do
    let before ← instantiateMVars (← goal.getType)
    let after ← normalize before
    if before == after then return goal
    let rest ← mkFreshExprSyntheticOpaqueMVar after (← goal.getTag)
    goal.assign rest
    return rest.mvarId!

/-- `goal` with `replacement` substituted for `replaced` by `h`, which states
`replaced = replacement`, or the reverse if `reversed`: `Rule.substitution` around the
substitution, and the goal it leaves marked `Rule.substituted`. -/
def substituteIn (goal : MVarId) (replaced replacement h : Expr) (reversed : Bool)
    (carrier? : Option (Expr × Expr) := none) :
    MetaM MVarId := goal.withContext do
  let eq ← if reversed then mkEqSymm h else pure h
  let marked ← mkFreshExprSyntheticOpaqueMVar (← goal.getType)
  goal.assign (← mkAppM ``Rule.substitution #[replaced, replacement, eq, marked])
  let left ← if eliminates replaced replacement then
      -- The equation as a hypothesis, which `subst` eliminates with the variable.
      let (hypothesis, g, reversed) ← match h with
        | .fvar hypothesis => pure (hypothesis, marked.mvarId!, reversed)
        | _ =>
          let (hypothesis, g) ← (← marked.mvarId!.assert `this (← inferType eq) eq).intro1P
          pure (hypothesis, g, false)
      pure (← substCore g hypothesis (symm := reversed)).2
    else rewriteEverywhere marked.mvarId! replaced replacement eq
  let left ← match carrier? with
    | some (carrier, type) => normalizeSubstitutionCarrier left carrier type
    | none => pure left
  left.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (← left.getType)
    left.assign (mkApp2 (mkConst ``Rule.substituted) (← left.getType) rest)
    return rest.mvarId!

/-- `discharge` of `claim`, or none, the state as it was, where it fails or reports an
error. A timeout is thrown on, the earlier messages kept (`withOwnMessages`). -/
def dischargeIfHolds (ref : Syntax) (claim : Expr) (justification? : Option Syntax)
    (indent : Nat) : TacticM (Option Expr) := withOwnMessages do
  -- Saved with the log empty, so that restoring it drops only this attempt's messages.
  let saved ← saveState
  try
    let proof ← Term.withoutErrToSorry (discharge ref claim #[] justification? indent)
    if (← Core.getMessageLog).hasErrors || proof.hasSyntheticSorry then
      saved.restore
      return none
    return some proof
  catch _ =>
    saved.restore
    return none

/-- `x`, or none, the state as it was, where it throws or reports an error. A timeout is thrown
on, the earlier messages kept (`withOwnMessages`). -/
def quietly {α : Type} (x : TacticM α) : TacticM (Option α) := withOwnMessages do
  -- Saved with the log empty, so that restoring it drops only this attempt's messages.
  let saved ← saveState
  try
    let result ← Term.withoutErrToSorry x
    if (← Core.getMessageLog).hasErrors then
      saved.restore
      return none
    return some result
  catch _ =>
    saved.restore
    return none

/-- The proof of `count` substitutions' equations that one justification `j` gives together:
elaborated as a conjunction of `count` propositions, each an equation either way round, as
`⟨h.1, h.2⟩` needs its type known; else as it stands, as `hpt i`, whose conjuncts may nest
otherwise. Where neither elaborates, the first's errors are the sentence's. -/
def elabEquations (j : Syntax) (count : Nat) : TacticM Expr := withMainContext do
  let elab_ (expected? : Option Expr) : TacticM Expr := do
    let proof ← instantiateMVars (← Term.withSynthesize
      (classically (Term.elabTerm j expected?)))
    -- An error elaborating it is reported already; the proof ends there, as Lean's ends at a
    -- failing tactic.
    if proof.hasSyntheticSorry then
      for g in ← getGoals do unless ← g.isAssigned do g.admit
      throwAbortTactic
    let type ← instantiateMVars (← inferType proof)
    if type.hasExprMVar then
      throwErrorAt j m!"the justification does not determine the equations it proves:\
        {indentExpr type}"
    return proof
  let conjunction : TacticM Expr := do
    let parts ← (List.range count).mapM fun _ => mkFreshExprMVar (mkSort .zero)
    return parts.dropLast.foldr mkAnd parts.getLast!
  if let some proof ← quietly (do elab_ (some (← conjunction))) then return proof
  if let some proof ← quietly (elab_ none) then return proof
  -- Neither: the conjunction's attempt again, its errors reported.
  elab_ (some (← conjunction))

/-- `p`, the conjunction a justification of several substitutions proves, with each conjunct
that is an equation only once a definition unfolds, as `Rel a b` for `b = 2 * a`, stated as
that equation, definitionally the same proposition, so that the substitution finds it. -/
partial def equationsStated (p : Expr) : MetaM Expr := do
  if let some (a, b) := (← whnfR p).app2? ``And then
    return mkAnd (← equationsStated a) (← equationsStated b)
  if (← whnfR p).isEq then return p
  let unfolded ← whnfD p
  if unfolded.isEq || unfolded.isAppOfArity ``And 2 then equationsStated unfolded else return p

@[tactic substitutionSentence] def elabSubstitution : Tactic := fun stx => do
  let pairs := substitutionPairs stx
  let mut justification? := justificationTerm stx[5]
  -- One justification for several substitutions proves their equations together, a
  -- conjunction, each either way round: it becomes a fact, whose conjuncts each finds.
  let mut equations? : Option Name := none
  if let some j := justification? then
    if pairs.size > 1 then
      equations? ← withMainContext do
        let proof ← elabEquations j pairs.size
        let type ← equationsStated (← instantiateMVars (← inferType proof))
        let name ← mkFreshUserName `equations
        let (_, g) ← (← (← getMainGoal).assert name type proof).intro1P
        replaceMainGoal [g]
        pure (some name)
      justification? := none
  for (replacementStx, replacedStx) in pairs do
    withMainContext do
      let replaced ← instantiateMVars (← classically (elabTerm replacedStx none))
      let replacement ← instantiateMVars
        (← Term.withSynthesize <|
          classically (Term.elabTermEnsuringType replacementStx (← inferType replaced)))
      if replaced.hasExprMVar || replacement.hasExprMVar then
        throwErrorAt replacedStx "the substitution is not fully determined: {replacement} \
          for {replaced}"
      let carrier? ← substitutionCarrier? replacementStx replacement
      let indent := (← lineIndent stx) + 2
      let found? ← equationFor? replaced replacement
      -- The sentence's one justification was to prove the equation: no second is to be added.
      if let (none, some equations) := (found?, equations?) then
        -- The equations as the substitutions before have left them.
        let stated ← match (← getLCtx).findFromUserName? equations with
          | some d => instantiateMVars d.type
          | none => pure (mkConst ``True)
        throwErrorAt stx[5] m!"the justification proves no equation between {replaced} and \
          {replacement}, either way round:{indentExpr stated}"
      let (h, reversed) ← match found?, justification? with
        | some (proof, reversed), none => pure (proof, reversed)
        | _, _ =>
          -- The justification may prove the equation either way round: each is tried, and
          -- the first if neither holds, for its errors.
          match ← dischargeIfHolds stx (← mkEq replaced replacement) justification? indent with
          | some proof => pure (proof, false)
          | none =>
            match ← dischargeIfHolds stx (← mkEq replacement replaced) justification? indent with
            | some proof => pure (proof, true)
            | none => pure (← discharge stx (← mkEq replaced replacement) #[] justification?
                indent, false)
      replaceMainGoal [← substituteIn (← getMainGoal) replaced replacement h reversed carrier?]

/-- The parts of `proof : claim` for `n` premises: `proof` itself for one, else its left
conjunct and the parts of its right. -/
partial def conjunctParts (claim proof : Expr) (n : Nat) : MetaM (Array Expr) := do
  if n ≤ 1 then return #[proof]
  let some (a, b) := (← whnfR claim).and?
    | throwError "the claim has fewer than {n} parts:{indentExpr claim}"
  return #[mkApp3 (mkConst ``And.left) a b proof] ++
    (← conjunctParts b (mkApp3 (mkConst ``And.right) a b proof) (n - 1))

/-- What a backward step reduces the goal by: the extensionality theorem of its type, the
definitions it unfolds, or a cited result. -/
inductive Backward where
  | extensionality
  | definition
  | result (reason : Syntax)

/-- `proof`, for a result whose conclusion is an equivalence, read as the direction `direction`
(`Iff.mpr` or `Iff.mp`) after its premises. -/
def equivalenceDirection (proof : Expr) (direction : Name) : MetaM Expr := do
  forallTelescopeReducing (← inferType proof) fun xs conclusion => do
    let some (a, b) := conclusion.iff?
      | throwError "the result is not an equivalence"
    mkLambdaFVars xs (mkApp3 (mkConst direction) a b (mkAppN proof xs))

/-- The premises that reduce `target` backward by `by`: a goal for each, in order, and the
proof of `target` from them. A result is applied with its conclusion the goal, or, for an
equivalence, either of its sides. -/
def backwardPremises (by_ : Backward) (target : Expr) : TermElabM (List MVarId × Expr) :=
    classically do
  let g ← mkFreshExprMVar target
  let premises ← match by_ with
    | .extensionality => Lean.Elab.Tactic.Ext.applyExtTheoremAt g.mvarId!
    | .definition => pure [g.mvarId!]
    | .result r =>
      -- Its instances wait for the goal, which may be all that fixes their types, as a
      -- `Fintype ?ι` of a result about sums waits for the sum.
      let x ← Term.withoutErrToSorry (Term.elabTerm r none)
      Term.synthesizeSyntheticMVars (postpone := .yes)
      let x ← instantiateMVars x
      let apply (proof : Expr) : TermElabM (List MVarId) := do
        let saved ← saveState
        try g.mvarId!.apply proof catch e => saved.restore; throw e
      try apply x catch e =>
        try apply (← equivalenceDirection x ``Iff.mpr) catch _ =>
        try apply (← equivalenceDirection x ``Iff.mp) catch _ =>
        throwErrorAt r m!"the goal is not the conclusion of {r}:{indentD e.toMessageData}"
  Term.synthesizeSyntheticMVarsNoPostponing
  let premises ← premises.filterM fun p => return !(← p.isAssigned)
  for p in premises do
    unless ← isProp (← p.getType) do
      throwError "the result leaves a value open,{indentExpr (← p.getType)}\nwhich the goal \
        does not fix"
  return (premises, g)

/-- The statements at each point of the goals Lean's `ext` reduces `g` to, `depth` steps deep
or as deep as it goes, each with how a proof of it completes its goal. -/
def extStatements (g : MVarId) (depth := 100) :
    TermElabM (List (Expr × (Expr → MetaM Unit))) := do
  let lctx ← getLCtx
  let (_, subgoals) ← Lean.Elab.Tactic.Ext.extCore g [] depth (failIfUnchanged := false)
  subgoals.toList.mapM fun (sg, _) => sg.withContext do
    -- The variables `ext` introduced, over which the statement holds.
    let xs := (← getLCtx).decls.toArray.filterMap id |>.filter (!lctx.contains ·.fvarId)
      |>.map (·.toExpr)
    let statement ← mkForallFVars xs (← instantiateMVars (← sg.getType))
    return (statement, fun proof => sg.assign (mkAppN proof xs))

/-- A proof of `statement`, an equation of functions or of another type with extensionality,
from `part`, which states it at each point, or the conjunction of its parts at each point:
`∀ b, f b = g b` for `f = g`. -/
def pointwise? (statement part : Expr) : TermElabM (Option Expr) := do
  let saved ← saveState
  try
    let g ← mkFreshExprMVar statement
    let deep ← extStatements g.mvarId!
    if deep.isEmpty then saved.restore; return none
    let parts ← conjunctParts (← inferType part) part deep.length
    for ((point, complete), p) in deep.zip parts.toList do
      unless ← isDefEq point (← inferType p) do saved.restore; return none
      complete p
    let proof ← instantiateMVars g
    if proof.hasExprMVar then saved.restore; return none
    return some proof
  catch _ => saved.restore; return none

/-- The reduction of the goal `g` to `claim`, whose parts, in order, prove `premises`: each
a statement, and how a proof of it completes `g`. A part may state its premise at each point,
where the premise is an equation of functions (`pointwise?`). -/
def reduceToClaim (stx : Syntax) (claim : Expr) (premises : List (Expr × (Expr → MetaM Unit)))
    (g : Expr) : TermElabM Expr :=
  withLocalDeclD `this claim fun hp => do
    let parts ← try conjunctParts claim hp premises.length catch _ =>
      let needed := premises.map fun (statement, _) => indentExpr statement
      throwErrorAt stx m!"the step reduces the goal to {premises.length} facts,\
        {MessageData.joinSep needed ""}\nbut the text states{indentExpr claim}"
    for ((statement, complete), part) in premises.zip parts.toList do
      let stated ← inferType part
      if ← isDefEq statement stated then complete part
      else match ← pointwise? statement part with
        | some proof => complete proof
        | none =>
          throwErrorAt stx m!"the text states{indentExpr stated}\nwhere the step needs\
            {indentExpr statement}"
    let reduction ← instantiateMVars (← mkLambdaFVars #[hp] (← instantiateMVars g))
    if reduction.hasExprMVar then
      throwErrorAt stx m!"the step leaves a value open:{indentExpr reduction}"
    return reduction

/-- The reduction of `target` to `claim` by `by_`, `claim`'s parts the premises. By
extensionality, where one step does not give the text's claim, as many steps as the claim
states, up to as deep as Lean's `ext` goes: the parts are then the statements at each point,
`∀ j, f j = g j` or `∀ j i, f j i = g j i` for matrices, or the values beneath a subtype,
whichever the text states. -/
def backwardReduction (stx : Syntax) (by_ : Backward) (claim target : Expr) : TermElabM Expr := do
  let saved ← saveState
  let (premises, g) ← backwardPremises by_ target
  let statements ← premises.mapM fun p => do
    return ((← instantiateMVars (← p.getType)), fun proof => p.assign proof)
  try reduceToClaim stx claim statements g
  catch e =>
    if e.isRuntime || e.isInterrupt then throw e
    let .extensionality := by_ | throw e
    saved.restore
    -- Each depth in turn, from one step down, until the statements at a depth are the text's
    -- or a step deeper changes nothing.
    let mut previous : List Expr := []
    for depth in [1:100] do
      let g ← mkFreshExprMVar target
      let deep ← extStatements g.mvarId! depth
      let points := deep.map (·.1)
      if points == previous then break
      previous := points
      try return ← reduceToClaim stx claim deep g
      catch deeper =>
        if deeper.isRuntime || deeper.isInterrupt then throw deeper
        saved.restore
    saved.restore
    throw e

/-- What a `By` sentence's backward step reduces the goal by. -/
def backwardOf (reason : Syntax) : TermElabM Backward := do
  match keywordOf reason with
  | some "extensionality" => return .extensionality
  | some "definition" => return .definition
  | some keyword => throwErrorAt reason m!"`By {keyword}` does not reduce a goal backward"
  | none =>
    let some resolved ← resolvedReason? reason
      | throwErrorAt reason m!"the text cites the definition of {reason[3].getId}, but the \
          proof introduced no `{(citedReason reason).getId}` defining it, nor does the book \
          state one"
    return .result (← Numbering.resolveCitations #[resolved])[0]!

/-- Whether `text`, a term, elaborates here to a proof of `type`. -/
def elaboratesAt (text : String) (type : Expr) : TermElabM Bool := do
  let saved ← saveState
  let ok ← try
      let .ok stx := Parser.runParserCategory (← getEnv) `term text | pure false
      let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx (some type)
      Term.synthesizeSyntheticMVarsNoPostponing
      pure !(← instantiateMVars e).hasSyntheticSorry
    catch _ => pure false
  saved.restore
  return ok

/-- `proof`, of `type`, as text that elaborates to a proof of it here: Lean's printing, or failing
that the explicit printing, which names every argument; none if neither does, as a `match` Lean
prints with a pattern it cannot read back (`| n.succ, h => …`). -/
def termText? (proof type : Expr) : TermElabM (Option String) := do
  let plain := toString (← PrettyPrinter.ppExpr proof)
  if ← elaboratesAt plain type then return some plain
  let explicit ← withOptions (pp.explicit.set · true) do
    return toString (← PrettyPrinter.ppExpr proof)
  return if ← elaboratesAt explicit type then some explicit else none

/-- A reduction led by one `By` reason: its checked native bridge, or a cited backward
application whose explicit justification uses the citation. -/
def elabBackwardSuffices (stx move reason : Syntax) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let claim ← instantiateMVars (← elabProposition move[5])
  let justification? := justificationTerm move[7]
  let reduction ← match ← backwardOf reason, justification? with
    | .result reason, _ =>
      let obligation ← mkArrow claim target
      -- The draft is `X` applied backward, the proof that builds, written as its term, or as
      -- the tactics that apply it where the term does not read back; each checked to elaborate,
      -- and otherwise the draft searches as any does.
      let found? ← if justification?.isSome then pure none else do
        let saved ← saveState
        try
          let reduction ← backwardReduction stx (.result reason) claim target
          match ← termText? reduction obligation with
          | some text => pure (some (reduction, s!"exact {text}"))
          | none =>
            let name := if reason.isIdent then reason.getId.toString
              else toString reason.prettyPrint
            if ← elaboratesAt s!"by intro this; apply {name}; exact this" obligation then
              pure (some (reduction, s!"intro this\napply {name}\nexact this"))
            else pure none
        catch _ => saved.restore; pure none
      discharge stx obligation #[reason] justification? ((← lineIndent stx) + 2) (found? := found?)
    | _, some j =>
      throwErrorAt j "`By extensionality` and `By definition` reduce the goal themselves: the \
        step takes no justification"
    | by_, none => backwardReduction stx by_ claim target
  let remaining ← mkFreshExprSyntheticOpaqueMVar claim
  goal.assign (mkAppN (mkConst ``Rule.suffices) #[claim, target, reduction, remaining])
  replaceMainGoal [remaining.mvarId!]

/-- Witnesses each of a type the text gives, as `(t : Tm B D j k) (d : HasTy Δ Γ t τ)`. The group
reads several names only to refuse them with the forms to write (`refuseSharedTypedWitness`), since
the certified core writes one type for each name. -/
syntax typedWitness := "(" ident+ " : " term ")"

/-- The witnesses a sentence chooses: a binding (`Arta.Binders.groups`), the one binder grammar
of every slot, as `x, y`, `x, y ∈ D`, `x, y : τ`, `x > 0`, `a basis v of V`, joined by `and`; or by
name and type, `(x : α) (y : β)`. A set or type after a relation is a whole term, which ends before
the words `such that` or `and` outside brackets (`StopSlot.statement`), so that `a ∈ Fin m → F`
needs no brackets. -/
syntax witnessNames := (typedWitness)+ <|> Arta.Binders.groups

/-- The witnesses' names and types, `(x : α)`, of a `witnessNames` that gives them: none if
it gives names alone. -/
def typedWitnessesOf (stx : Syntax) : Option (Array (Ident × Term)) := Id.run do
  let mut found := #[]
  for x in stx.topDown do
    if x.getKind == ``typedWitness then
      for name in x[1].getArgs do found := found.push (⟨name⟩, ⟨x[3]⟩)
  return if found.isEmpty then none else some found

/-- Refuse `(a b : ℕ)`: certification reads a typed witness as one name and its type, so the text
would check and never certify. No text in the corpus writes it. -/
def refuseSharedTypedWitness (stx : Syntax) : CoreM Unit := do
  for x in stx.topDown do
    if x.getKind == ``typedWitness && x[1].getNumArgs > 1 then
      let names := x[1].getArgs.map (·.getId)
      let each := " ".intercalate (names.toList.map fun n => s!"({n} : …)")
      let plain := ", ".intercalate (names.toList.map toString)
      throwErrorAt x m!"a typed witness gives one name its type: write `{each}`, or `{plain} : …`"

/-- The groups of a `witnessNames`, in order: each typed witness a group with its type. A list of
names alone, as `Let x, y be such that p` writes them, is one group with no domain. -/
def witnessGroups (stx : Syntax) : Array Binders.Group := Id.run do
  if let some typed := typedWitnessesOf stx then
    return typed.map fun (x, τ) => { names := #[x], domain := .type τ, ref := x }
  for x in stx.topDown do
    if x.getKind == ``Binders.groups then return Binders.groupsOf x
  return #[{ names := stx.getSepArgs.map (⟨·⟩), domain := .none, ref := stx }]

/-- The names and the set or type, if one group states it with `∈`, of a `witnessNames`: `x, y ∈ D`
gives `D`. -/
def witnessesOf (stx : Syntax) : Array Ident × Option Term :=
  let groups := witnessGroups stx
  let names := Binders.namesOf groups
  let side? := if groups.size == 1 then
      match groups[0]!.domain with
      | .pred _ relation side => if relation == "∈" then some side else none
      | _ => none
    else none
  (names, side?)

/-- The names a binding binds (`ArtaReader.Binders`), each with the type its group gives it, a written
type or a type it is said to be in (`x ∈ T`, `T` a type), and what the groups say of the names
otherwise, in order: a set's membership `x ∈ D`, a binder predicate `x > 0`, a noun phrase's `v is a
basis of V`. One reading of a binding for every slot: a choice's claim (`witnessClaim`), and the
statements and functions over the binders of `For each` (`ArtaReader/ForEach.lean`). -/
def bindersTelescope (groups : Array Binders.Group) :
    TermElabM (Array (Ident × Option Term) × Array Term) := do
  let mut binders : Array (Ident × Option Term) := #[]
  let mut said : Array Term := #[]
  for g in groups do
    if let some msg := Binders.nounNumberError? g then throwErrorAt g.ref msg
    let typeOfSide? ← match g.domain with
      | .type τ => pure (some τ)
      | .pred _ relation side => do
        if relation == "∈" && (← elaboratesToType side) then pure (some side) else pure none
      | _ => pure none
    for x in g.names do
      binders := binders.push (x, typeOfSide?)
      if typeOfSide?.isNone then
        if let some q := g.bound x then said := said.push q
  return (binders, said)

/-- The witnesses of `groups`, each with the type its group gives it, and what the claim that they
exist says of them, `witnessClaim`'s body: what the groups say of the names (`bindersTelescope`),
in order, then `p`. -/
def witnessBody (groups : Array Binders.Group) (p : Term) :
    TermElabM (Array (Ident × Option Term) × Term) := do
  let (binders, said) ← bindersTelescope groups
  return (binders, ← said.foldrM (fun q body => `($q ∧ $body)) p)

/-- The claim that the witnesses of `groups` exist with the property `p`: `∃ xs, p`, each name over
its group's type, `∃ x : τ, …`, or a type it is said to be in, `x ∈ T`; then what the groups say
of the names otherwise, a set's membership `x ∈ D`, a binder predicate `x > 0`, a noun phrase's
`v is a basis of V`, in order, before `p`: `∃ x y, x ∈ D ∧ y ∈ D ∧ p`, so that the hypothesis named
after the first witness holds them all and the property, as `Let x ∈ S` gives `hx : x ∈ S`. -/
def witnessClaim (groups : Array Binders.Group) (p : Term) : TermElabM Term := do
  let (binders, body) ← witnessBody groups p
  binders.foldrM (fun (x, τ?) body => match τ? with
    | some τ => `(∃ $x:ident : $τ, $body)
    | none => `(∃ $x:ident, $body)) body

/-- `e` with each instance argument in it synthesized again here, where synthesis finds one
definitionally equal to it: a type as the text would write it, its instances found as the
text's are, not as a cited result's statement reached them (`Ring.toSemiring
(DivisionRing.toRing …)` for `Rat.semiring`). -/
partial def resynthesizeInstances (e : Expr) : MetaM Expr := do
  match e with
  | .app .. =>
    let args ← e.getAppArgs.mapM resynthesizeInstances
    let mut result := e.getAppFn
    for arg in args do
      result := mkApp result (← resynthesized result arg)
    return result
  | .forallE n domain body binder =>
    let domain ← resynthesizeInstances domain
    let body ← if body.hasLooseBVars then pure body else resynthesizeInstances body
    return .forallE n domain body binder
  | e => return e
where
  /-- `arg`, the next argument of `fn`, synthesized again if it is an instance. -/
  resynthesized (fn arg : Expr) : MetaM Expr := do
    let .forallE _ domain _ binder ← whnf (← inferType fn) | pure arg
    if !binder.isInstImplicit then pure arg else
    match ← synthInstance? domain with
    | some found => if ← isDefEq found arg then pure found else pure arg
    | none => pure arg

/-- The claim that the witnesses of `witnesses` exist with `p`, elaborated here, as the text
states it, with the types it gives. If the statement does not fix the witnesses' types, they
are those of `expected?`, the existential they are chosen from, the justification's or the
proof's: `Choose b' such that b'.foo = 0 := ⟨b, rfl⟩` takes `b'`'s type from `⟨b, rfl⟩`, its
instances found here, as the text's own are (`resynthesizeInstances`). -/
def elabWitnessClaim (witnesses : Syntax) (p : Term) (expected? : Option Expr) :
    TermElabM Expr := classically do
  refuseSharedTypedWitness witnesses
  let xs := Binders.namesOf (witnessGroups witnesses)
  let syntaxClaim ← witnessClaim (witnessGroups witnesses) p
  let saved ← saveState
  let error ← try
      let claim ← Term.withoutErrToSorry do
        let claim ← Term.elabTerm syntaxClaim (some (mkSort .zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars claim
      unless claim.hasExprMVar do return claim
      pure m!"the claim that witnesses exist is not fully determined:{indentExpr claim}"
    catch e =>
      -- A name that has no meaning has none whatever the witnesses' types are.
      if Bounds.saysUnknown e.toMessageData then throw e
      pure e.toMessageData
  saved.restore
  let some expected := expected? | throwErrorAt witnesses error
  -- The witnesses' types from the existential, each introduced in turn, then `p` under them.
  let rec within (i : Nat) (existential : Expr) (fvars : Array Expr) : TermElabM Expr := do
    if h : i < xs.size then
      let .app (.app (.const ``Exists _) α) body ← whnfR existential
        | throwErrorAt witnesses m!"{error}\nand the justification proves no existential of \
            {xs.size} witnesses to take their types from"
      withLocalDeclD xs[i].getId (← resynthesizeInstances α) fun x =>
        within (i + 1) (body.beta #[x]) (fvars.push x)
    else
      let body ← Term.elabTerm (← witnessBody (witnessGroups witnesses) p).2 (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      let mut claim ← instantiateMVars body
      for x in fvars.reverse do
        let α ← inferType x
        claim := mkApp2 (mkConst ``Exists [← getLevel α]) α (← mkLambdaFVars #[x] claim)
      return claim
  within 0 (← instantiateMVars expected) #[]

/-- The existential the justification `j` proves, elaborated without an expected type, or none
if it does not elaborate so, as an anonymous constructor does not. -/
def justificationExistential? (j : Option Syntax) : TermElabM (Option Expr) := do
  let some j := j | return none
  let saved ← saveState
  let type? ← try
      let t ← Term.withoutErrToSorry <| classically do
        let t ← Term.elabTerm j none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars t
      pure (some (← instantiateMVars (← inferType t)))
    catch _ => pure none
  saved.restore
  return type?

/-- The property a choice states, after `such that`, a formula: a second `such that` on its line,
outside brackets, means the witnesses' set or type was cut short, and is refused, saying to
bracket the term that contains the words. -/
def choicePropertyFn : Parser.ParserFn := fun c s =>
  match phraseStart? c s s.pos (Layout.lineEnd c s.pos) [["such", "that"]] with
  | some (again, _) =>
    s.mkUnexpectedErrorAt s!"`such that` ends {StopSlot.statement.description} at its first \
      occurrence outside brackets, and occurs again here; bracket the term that contains these \
      words" again
  | none => formula.fn c s

/-- A choice's property (`choicePropertyFn`). -/
def choiceProperty : Parser.Parser := { formula with fn := choicePropertyFn }

/-- A choice's property prints as a formula does. -/
@[combinator_formatter choiceProperty] def choiceProperty.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `term

/-- A choice's property parenthesizes as a formula does. -/
@[combinator_parenthesizer choiceProperty] def choiceProperty.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `term 0

attribute [run_parser_attribute_hooks] choiceProperty

/--
`Choose x, y such that p := j`: prove `∃ x y, p` by `j`, then introduce `x`, `y`, and
`hx : p`, named after the first variable. `Choose x, y ∈ D such that p`: the witnesses range
over `D`, of that type if `D` is a type, or in that set, `hx : x ∈ D ∧ y ∈ D ∧ p`. `D` ends
before `such that`, so it needs no brackets, `Choose a ∈ Fin m → F such that p`, unless it
contains `such that` itself. `, and call this h`
also names the chosen property `h`. Consequences follow the justification, `, which implies q
:= k` or `, so q := k`; the name denotes the choice's property before these consequences.
-/
syntax (name := chooseSentence) &"Choose" witnessNames &"such" &"that" choiceProperty
  (atomic(namingClause))? (citation)? (justification)? (ppLine consequence)* : arta_sentence

/-- Choose the witnesses `xs`, ranging over `domain?` if given, that `p` holds of: prove the
claim that they exist (`witnessClaim`) by the justification or a draft, then `Rule.choose` once
per witness, introducing each and `hx`, named after the first. The statement of each witness is
the claim's, as the text states it, never the justification's. -/
def chooseWitnesses (stx witnesses : Syntax) (p : Term)
    (cited : Array Syntax) (justification? : Option Syntax)
    (also : Expr → TacticM Unit := fun _ => pure ()) : TacticM Unit := withMainContext do
  let (xs, _) := witnessesOf witnesses
  let claim ← elabWitnessClaim witnesses p (← justificationExistential? justification?)
  let proof ← discharge stx claim cited justification? ((← lineIndent stx) + 2)
    (requirement := meets also)
  -- An admitted obligation, a draft that failed or a first pass's, is not checked against a
  -- `sorry`.
  unless proof.hasSorry do also proof
  -- `Rule.choose` once per witness; `rest.1` holds what remains to be chosen, under a name no
  -- source can write, so that a witness the text calls `rest` is never shadowed by it.
  let mut witness := proof
  let mut statement ← instantiateMVars claim
  for i in [:xs.size] do
    let goal ← getMainGoal
    (witness, statement) ← goal.withContext do
      let target ← goal.getType
      let .app (.app (.const ``Exists [u]) α) p ← whnfR statement
        | throwErrorAt stx "choosing witnesses needs an existential claim"
      let body ← mkFreshExprSyntheticOpaqueMVar
        (.forallE `x α (.forallE `h (mkApp p (.bvar 0)).headBeta target .default) .default)
      goal.assign (mkAppN (mkConst ``Rule.choose [u]) #[α, p, target, witness, body])
      let last := i + 1 == xs.size
      -- The hypothesis `hw`, under hygiene a name no source can write (`Hygiene.generatedName`).
      let hw ← Hygiene.generatedIdent xs[0]!
      let (fvars, next) ← body.mvarId!.introN 2
        [xs[i]!.getId, if last then hw.getId else Hygiene.choiceRemainderName]
      -- What remained to be chosen, once chosen from, is not a fact of the argument: it says
      -- again what the facts chosen say, and every later step would read it.
      let next ← match witness with
        | .fvar id => if i > 0 then (try next.clear id catch _ => pure next) else pure next
        | _ => pure next
      replaceMainGoal [next]
      pure (.fvar fvars[1]!, (mkApp p (.fvar fvars[0]!)).headBeta)

/-- How a sentence that witnesses exist begins: `There exist`, `There exists`, `There is`; in
lowercase after a lead or a reason (`Thus there exist …`, `By X, there exist …`). -/
syntax existLead := (&"There" <|> &"there") (&"exist" <|> &"exists" <|> &"is")

/-- `There exist x, y such that p := j` (or `There exists`, `There is`): as
`Choose x, y such that p`,
in Axler's words, as "There exist c₁, …, cₙ ∈ 𝐅 such that …". After reasons, `By X, there exist
…`, `Because p, there exist …`, `Thus there exist …`, the existential's justification uses what
the reasons cite and the reason presented as known, and each reason word is checked of it
(`Arta.generalSentence`). -/
syntax (name := existSentence) existLead witnessNames &"such" &"that" choiceProperty
  (atomic(namingClause))? (citation)? (justification)? (ppLine consequence)* : arta_sentence

/-- `choose x such that p := j` after a lead or a reason, `By 2.28, choose c : τ such that p`:
`Choose`, as a move (`arta_move`), so that `choose` begins no sentence, where Mathlib's tactic
`choose` would be weighed against it. -/
syntax (name := choiceMove) &"choose" witnessNames &"such" &"that" choiceProperty
  (atomic(namingClause))? (citation)? (justification)? (ppLine consequence)* : arta_move

@[tactic chooseSentence, tactic existSentence] def elabChoose : Tactic := fun stx => classically do
  if ← elabNamedSentence stx then return
  chooseWitnesses stx stx[1] ⟨stx[4]⟩ ((← usingCited stx[6])) (justificationTerm stx[7])
  elabConsequences stx[8].getArgs.toList

/-- `There exist x such that p` (also `choose x such that p`) as a move after reasons (G6): `By X
and Y, there exist …`, `By 2.28, choose c : τ such that …`, each item cited used by the
existential's justification; `Because p, there exist …`, `p` known and used; `Thus, there exist
…`, each word checked of the existential. -/
@[arta_move_elab existSentence, arta_move_elab choiceMove]
def elabExistMove : MoveElab := fun move reasons =>
    classically <| withMainContext do
  let stx := reasons.sentence
  if ← elabNamedSentence stx then return
  if reasons.proof?.isSome then
    throwErrorAt stx "a reason with a proof of its own before a choice is read by its own form"
  let fact? ← lastFact
  let recent ← recentFacts
  let words := reasons.words
  let cited ← reasons.resolvedCited
  let p : Term := ⟨move[4]⟩
  -- The existential, as the words check it, elaborated where the move is, a reason in scope.
  let choose (also : Assertion) : TacticM Unit := withMainContext do
    let claim ← if words.isEmpty then pure (mkConst ``True) else
      elabWitnessClaim move[1] p (← justificationExistential? (justificationTerm move[7]))
    let checks : Assertion := fun proof => do
      checkWords words fact? recent (!cited.isEmpty) claim proof cited
      citedUsed stx cited proof
      also proof
    chooseWitnesses stx move[1] p ((← usingCited move[6])) (justificationTerm move[7])
      (also := checks)
  match reasons.known? with
  | none => choose fun _ => pure ()
  | some (q, known) =>
    let reason ← instantiateMVars (← elabProposition q)
    if reason.hasExprMVar then
      throwErrorAt q "the reason is not fully determined:{indentExpr reason}"
    let reasonProof ← knownReasonProof q (becauseWord known) reason
    withReason reason reasonProof fun r =>
      choose (usesReasonAssertion stx r reasonProof
        m!"the text gives{indentExpr reason}\nas the reason, but the justification does not \
          use it")
  elabConsequences move[8].getArgs.toList

/-- `It suffices to show q` as a move after reasons (G6): the obligation that `q` implies the
goal, its justification using what the reasons cite and a reason presented as known, each word
checked of it; then the goal is `q`. `Because p, it suffices to show q := j`. -/
@[arta_move_elab sufficesSentence] def elabSufficesMove : MoveElab := fun move reasons =>
    withMainContext do
  let stx := reasons.sentence
  if reasons.proof?.isSome then
    throwErrorAt stx "a reason with a proof of its own before a reduction is read by its own form"
  if let some reason := singleByReason? reasons.refs then
    if (citedTerms move[6]).isEmpty then
      return ← elabBackwardSuffices stx move reason
  let fact? ← lastFact
  let recent ← recentFacts
  let cited ← reasons.resolvedCited
  let reduce (also : Assertion) : TacticM Unit := withMainContext do
    let goal ← getMainGoal
    let claim ← elabProposition move[5]
    let obligation ← mkArrow claim (← getMainTarget)
    let check : Assertion := fun proof => do
      checkWords reasons.words fact? recent (!cited.isEmpty) obligation proof cited
      citedUsed stx cited proof
      also proof
    let reduction ← discharge stx obligation ((← usingCited move[6])) (justificationTerm move[7])
      ((← lineIndent stx) + 2) (hints := cited) (requirement := meets check)
    unless reduction.hasSorry do check reduction
    let remaining ← mkFreshExprSyntheticOpaqueMVar claim
    goal.assign (mkAppN (mkConst ``Rule.suffices) #[claim, ← goal.getType, reduction, remaining])
    replaceMainGoal [remaining.mvarId!]
  match reasons.known? with
  | none => reduce fun _ => pure ()
  | some (q, known) =>
    let reason ← instantiateMVars (← elabProposition q)
    if reason.hasExprMVar then
      throwErrorAt q "the reason is not fully determined:{indentExpr reason}"
    let reasonProof ← knownReasonProof q (becauseWord known) reason
    withReason reason reasonProof fun r =>
      reduce (usesReasonAssertion stx r reasonProof
        m!"the text gives{indentExpr reason}\nas the reason, but the justification of the \
          reduction does not use it")

/-- A case supposition as a move after reasons, `Thus, now suppose p := j`: the case's obligation, that the other case `¬ p` settles the
goal, is proved meeting the reasons, each word checked of it and what they cite used. A plain
supposition, which has no obligation, takes no reason. -/
@[arta_move_elab supposeSentence] def elabSupposeMove : MoveElab := fun move reasons =>
    withMainContext do
  let stx := reasons.sentence
  -- After a lead alone, as `Finally, suppose q` or `Conversely, now suppose q`, the supposition
  -- is what it is alone: a lead asserts nothing (G5).
  if reasons.isEmpty then return ← evalTactic move
  unless marksCase move do
    throwErrorAt stx m!"a reason says what the proof of a step uses, but a supposition has no \
      proof: write `Suppose`, or `Now suppose` for the remaining case, whose obligation, the \
      other case, the reason is about"
  if reasons.proof?.isSome then
    throwErrorAt stx "a reason with a proof of its own before a case is read by its own form"
  let fact? ← lastFact
  let recent ← recentFacts
  let cited ← reasons.resolvedCited
  -- The case, its obligation checked of the reasons' words and what they cite, and `also`.
  let suppose (also : Assertion) : TacticM Unit := withMainContext do
    let goal ← getMainGoal
    evalTactic move
    match (← instantiateMVars (mkMVar goal)).consumeMData.getAppFnArgs with
    | (``Rule.cases, #[p, target, other, _]) =>
      unless other.hasSorry do
        let obligation ← mkArrow (mkNot p) target
        checkWords reasons.words fact? recent (!cited.isEmpty) obligation other cited
        citedUsed stx cited other
        also other
    | _ => throwErrorAt stx "the case supposition applies no `Rule.cases`"
  match reasons.known? with
  | none => suppose fun _ => pure ()
  | some (q, known) =>
    -- `Because r, now suppose p := j`: `r` known, and used by the other case's proof.
    let reason ← instantiateMVars (← elabProposition q)
    if reason.hasExprMVar then
      throwErrorAt q "the reason is not fully determined:{indentExpr reason}"
    let reasonProof ← knownReasonProof q (becauseWord known) reason
    withReason reason reasonProof fun r =>
      suppose (usesReasonAssertion stx r reasonProof
        m!"the text gives{indentExpr reason}\nas the reason, but the justification of the other \
          case does not use it")

/--
`(a)`, `(b)`, …: begin the proof of the next part of a result stated as a conjunction, as
Axler labels the parts of 5.27. The label must be the part's, `(a)` the first, `(b)` the
second, and so on, and a part's proof must close before the next label. A part that is not
the last splits the goal into the part and the rest (`Rule.parts`); a last part that is
itself a conjunction is split further. A goal that is a conjunction by its definition, as
`IsGreatest s a`, is split as the conjunction it unfolds to. The label may begin the line of the part's first
sentence, as in `(a) First suppose …`.
-/
syntax (name := partSentence) "(" ident ")" (ppSpace Arta.sentence)? : arta_sentence

/-- Whether `label`, the identifier of `(label)`, labels a part, a single letter, rather than
tagging a block, `(A)`, or the retired prefix label `(hlen) Then M.length = W.length`, which is
refused: a fact is named after its statement, `, and call this hlen`. -/
def isPartLabel (label : Syntax) : Bool :=
  let s := label.getId.toString
  s.length == 1 && s.front.isLower

/-- Whether `label` labels a part in `env`: a letter (`isPartLabel`), or a label the statement
being proved declares, which names its item whatever its words (`ArtaReader.Labels`). -/
def isPartLabelIn (env : Environment) (label : Syntax) : Bool :=
  (label.isIdent && isPartLabel label) || Labels.declared env label

/-- Whether `label`, the identifier of `(label)`, is a block's tag, one uppercase letter, `(A)`,
which `As in (A)` cites. -/
def isBlockTag (label : Syntax) : Bool :=
  let s := label.getId.toString
  s.length == 1 && s.front.isUpper

/-- Why `(h) S`, a label naming a fact, is refused, and what to write: the fact named after its
statement, `, and call this h`. Parentheses are only the source's numbering. -/
def labelRetired (name : Name) (sentence : Syntax) : MessageData :=
  if sentence.getKind == ``Arta.letSentence then
    m!"a label names a fact, but this sentence introduces a value, which it names itself: write it \
      without the label, `{(sentence.reprint.getD "Let x").trimAscii}`"
  else if sentence.getKind == ``Arta.supposeSentence then
    m!"a label names no hypothesis: write `Suppose \
      {((supposedFormulaOf sentence).reprint.getD "p").trimAscii}, and call this {name}`"
  else
    m!"a label names no fact: name the fact after the claim that states it, `…, and call this \
      {name}`, before its citations and justification"

/-- The tag of the goal that is the rest of a result from part `label` on. -/
def partTag (label : Char) : Name := .mkSimple s!"part_{label}"

/-- The part a goal tagged `tag` begins: the first, unless an earlier label split it off. -/
def partOf (tag : Name) : Char :=
  match tag with
  | .str .anonymous s => if s.startsWith "part_" && s.length == 6 then s.back else 'a'
  | _ => 'a'

/-- Begin the part `label` names, an identifier such as `a`, in the sentence `sentence`, with
the sentence `inline?` on its line: check that it is the next part, and split it off unless it
is the last. The part is recorded as a block (`Blocks.beginPart`), which completes the part
before it. -/
def beginPart (sentence labelStx : Syntax) (inline? : Option Syntax) : TacticM Unit :=
    withMainContext do
  -- A label the statement declares names its item, by the letter of its place; any other is a
  -- letter, its place in the conjunction (`ArtaReader.Labels`).
  let env ← getEnv
  let label ← match Labels.letterIn env labelStx with
    | .ok letter => pure letter
    | .error _ => throwErrorAt labelStx "a part is labeled by a letter, as `(a)`"
  -- The last item a statement declares is proved whole, a conjunction or not: its label's kind
  -- is the declaration's, not the goal's shape.
  let lastDeclared := match Numbering.labelledAround? env labelStx with
    | some s => Labels.declared env labelStx && (s.indexOf? (Numbering.labelWordsOf labelStx)) ==
        some (s.labels.size - 1)
    | none => false
  let goal ← getMainGoal
  let previous := goal
  let expected := partOf (← goal.getTag)
  unless label == expected do
    -- A text that proved a bound `Take` took as a part of its own labels the parts after it
    -- from the next letter.
    let taken? ← if label.toNat == expected.toNat + 1 then
        takenBoundAsPart? (← instantiateMVars (← goal.getType))
      else pure none
    let why ← match taken? with
      | some taken => pure m!": {← takenBoundMessage taken s!"state only what remains, its \
          parts labelled from ({expected}), and justify the bound on the `Take`"}"
      | none => pure m!""
    throwErrorAt labelStx m!"this is part ({expected}) of the result, but the text labels it \
      ({label}){why}"
  let target ← whnfR (← goal.getType)
  -- A structure of propositions is proved as the conjunction of its fields, part by part,
  -- converted at its first part: a later part's goal is what the earlier ones left, as an
  -- equivalence that is the last conjunct, whose directions are not parts.
  let (goal, target) ← do
    if target.isAppOfArity ``And 2 || label != 'a' || target.isAppOfArity ``Iff 2 then
      pure (goal, target) else
    match ← structureAsConjunction? target with
    | some (conjunction, build) =>
      let proof ← mkFreshExprSyntheticOpaqueMVar conjunction (← goal.getTag)
      goal.assign (mkApp4 (mkConst ``Rule.asConjunction) target conjunction build proof)
      pure (proof.mvarId!, conjunction)
    | none => pure (goal, target)
  -- A goal that is a conjunction by its definition, as `IsGreatest s a`, is proved as the
  -- conjunction it unfolds to. Assigned without a type hint,
  -- as the two are equal by definition, so that the proof shows `Rule.parts` where it splits.
  let (goal, target) ← do
    if target.isAppOfArity ``And 2 || label != 'a' then pure (goal, target) else
    let unfolded ← whnfD target
    if unfolded.isAppOfArity ``And 2 then
      let proof ← mkFreshExprSyntheticOpaqueMVar unfolded (← goal.getTag)
      goal.assign proof
      pure (proof.mvarId!, unfolded)
    else pure (goal, target)
  if target.isAppOfArity ``And 2 && !lastDeclared then
    let first ← mkFreshExprSyntheticOpaqueMVar target.appFn!.appArg!
    -- The later parts may use this one, which "(a)" then cites: `part_a`.
    let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow target.appFn!.appArg! target.appArg!)
    goal.assign (mkApp4 (mkConst ``Rule.parts) target.appFn!.appArg! target.appArg! first rest)
    let (_, restGoal) ← rest.mvarId!.intro (.mkSimple s!"part_{label}")
    restGoal.setTag (partTag (Char.ofNat (label.toNat + 1)))
    replaceMainGoal [first.mvarId!, restGoal]
    Blocks.beginPart sentence (.mkSimple label.toString) inline? previous first.mvarId!
      (some restGoal)
  else Blocks.beginPart sentence (.mkSimple label.toString) inline? previous goal none

@[tactic partSentence] def elabPart : Tactic := fun stx => do
  -- `(A) S`: a block's tag, which `As in (A)` cites; any other label that is not a part's names a
  -- fact, which the naming rule names after its statement instead.
  if !isPartLabelIn (← getEnv) stx[1] && stx[3].getNumArgs != 0 then
    unless isBlockTag stx[1] do
      throwErrorAt stx[1] (labelRetired stx[1].getId stx[3][0])
    return ← nameFact stx[1] stx[3][0] stx[1].getId
  let inline? := if stx[3].getNumArgs != 0 then some stx[3][0] else none
  beginPart stx stx[1] inline?
  if let some inline := inline? then evalTactic inline

/-- `(closed under addition) S`: begin the proof of the item a statement labels with several
words, as `(a) S` begins part (a) (`elabPart`), the part's first sentence `S` on the label's line:
alone on its line, a parenthesis of words is a tactic's, `(exact h)`. A label of one word is
`partSentence`'s, which is tried first. -/
syntax (name := wordPartSentence) (priority := low) label ppSpace Arta.sentence :
  arta_sentence

@[tactic wordPartSentence] def elabWordPart : Tactic := fun stx => do
  unless Labels.declared (← getEnv) stx[0] do
    throwErrorAt stx[0] m!"no item of the statement is labelled {Labels.spelling stx[0]}"
  beginPart stx stx[0] (some stx[1])
  evalTactic stx[1]

/-- `(b) holds`, a labeled condition as what is to be proved. -/
syntax conditionHolds := label ppSpace &"holds"

/-- An aim states a goal, names a labeled part, or reads a premise name declared on an
introduction rule. A stated goal follows `that`; library descriptors are never parsed as terms. -/
syntax toAim :=
  (showVerb ((&"that" (atomic(conditionHolds) <|> formula)) <|> label <|> premiseName)) <|>
  (&"do" &"this") <|> (&"complete" &"the" &"proof" (&"that" (atomic(conditionHolds) <|> formula))?) <|>
  (&"get" &"started")

/--
`To prove that p, S`, and `To show`, `To check`, `To verify`: the sentence `S` begins the
proof of `p`, as in "To prove that T is injective, suppose …". If `p` is the goal, it is
restated, as `We show p` restates it; if it is the first part of a goal "p and q", that part
is split off, `q` remaining. The first-part match tries reducible transparency first, then
ordinary definition unfolding; the latter refuses an aim that also matches another conjunct.
Otherwise `p` is a claim of its own, proved by the sentences from `S` until its proof closes,
then the fact `this`. `To prove that (b) holds, S`, of a labeled condition: the goal is condition
(b), and an implication open whose conclusion no sentence has named concludes it. `To prove
(c), S`: begin part (c), as the label `(c)` does. `To prove
uniqueness, S`: the goal is that a witness is the only one (after `Take t` for "there
exists a unique"). `To prove the other direction, S`, also `the implication (inclusion,
inequality) in the other (opposite) direction`: the goal is the second direction, after
`First suppose`; or, for a goal `a = b` of which a fact states one direction (`b ⊆ a`, or
`≤`), the other direction, which becomes the fact `this` once its proof closes. `To
complete the proof that p, S` is `To prove that p, S`. `To do this,
S`, `To complete the proof, S`, `To get started, S`: `S`.
-/
syntax (name := toSentence) &"To" toAim "," ppSpace Arta.sentence : arta_sentence

/-- What a `toAim` announces. -/
inductive Aim where
  | goal (p : Syntax)
  | condition (label : Syntax)
  | part (label : Syntax)
  | uniqueness
  | otherDirection
  | premise (descriptor : Syntax)
  | undeclared (words : String)
  | nothing

/-- The aim a `toAim` node states. -/
def aimOf (env : Environment) (aim : Syntax) : Aim :=
  let alternative := aim[0]
  let stated (p : Syntax) : Aim :=
    if p.getKind == ``conditionHolds then .condition p[0] else .goal p
  -- `showVerb` followed by what is shown, or a phrase announcing nothing to check.
  if alternative.getNumArgs == 2 && alternative[0].getKind == ``showVerb then
    let shown := alternative[1]
    match atomsOf shown with
    | "that" :: _ => stated shown[1]
    | "(" :: _ => .part shown
    | words => match PremiseNames.kindOf? env words with
      | some .uniqueness => .uniqueness
      | some .otherDirection => .otherDirection
      | some .goal => .premise shown
      | none => .undeclared (" ".intercalate words)
  else if (atomsOf alternative).head? == some "complete" then
    if alternative[3].getNumArgs == 0 then .nothing else stated alternative[3][1]
  else .nothing

/-- The goal is condition `label`; the implication open, if its conclusion is not yet
named, concludes it. -/
def restateCondition (label : Syntax) : TacticM Unit := withMainContext do
  let some (_, conditions) ← conditionsOfProof
    | throwErrorAt label "the text refers to labeled conditions, but the result is not that \
        conditions are equivalent"
  let named := conditions[← Labels.labelIndex label conditions.size]!
  match ← instantiateMVars (← getMainTarget) with
  | .mvar open_ => open_.assign named
  | target =>
    unless ← isDefEq target named do
      throwErrorAt label m!"this sentence states the goal, but{indentExpr named}\nis not\
        {indentExpr target}"

/-- A declared introduction rule identifies the missing premise from its conclusion and
known premises. No relation or equation shape is built into this selection. -/
def beginNamedPremise (aim : Syntax) : TacticM Bool := withMainContext do
  let words := atomsOf aim[0][1]
  let entries := PremiseNames.declarations (← getEnv) words
  let target ← getMainTarget
  let some premise ← PremiseNames.remainingPremise? entries target | return false
  let goal ← getMainGoal
  let block ← mkFreshExprSyntheticOpaqueMVar premise
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow premise target)
  goal.assign (mkAppN (mkConst ``Rule.note) #[premise, target, block, rest])
  let (_, restGoal) ← rest.mvarId!.intro `this
  replaceMainGoal [block.mvarId!, restGoal]
  return true

/-- An already opened goal must also match a premise declared by this descriptor. -/
def namedPremiseMatches (aim : Syntax) (target : Expr) : MetaM Bool := do
  let entries := PremiseNames.declarations (← getEnv) (atomsOf aim[0][1])
  entries.anyM (PremiseNames.matchesGoal · target)

/-- Whether an aim matches a remaining conjunct, including a group of conjuncts. Only the
conjunction structure visible at reducible transparency is traversed; the stated propositions
may agree after unfolding ordinary definitions. Each comparison leaves unification unchanged. -/
private partial def matchesRemainingConjunct (claim target : Expr) : MetaM Bool := do
  if ← withoutModifyingState (withTransparency .default (isDefEq claim target)) then
    return true
  let target ← whnfR target
  let some (first, rest) := target.app2? ``And | return false
  matchesRemainingConjunct claim first <||> matchesRemainingConjunct claim rest

/-- Select the first conjunct cheaply when possible. Unfolding ordinary definitions may select
it only when no other conjunct matches, so an aim never guesses between newly matching parts. -/
private def matchesFirstConjunct (stated : Syntax) (claim first rest : Expr) : TacticM Bool := do
  if ← withoutModifyingState (withReducible (isDefEq claim first)) then return true
  unless ← withoutModifyingState (withTransparency .default (isDefEq claim first)) do
    return false
  if ← matchesRemainingConjunct claim rest then
    throwErrorAt stated "the aim is ambiguous: more than one conjunct matches after unfolding \
      definitions; name the intended part explicitly"
  return true

/-- The common goal-aim operation, for written aims and proof-part headings. -/
def aimAtExpression (stated : Syntax) (claim : Expr) : TacticM Unit := withMainContext do
  let target ← getMainTarget
  if ← withoutModifyingState (isDefEq claim target) then
    let body ← mkFreshExprSyntheticOpaqueMVar claim
    (← getMainGoal).assign (mkApp4 (mkConst ``Rule.restate) claim target (← mkEqRefl target) body)
    replaceMainGoal [body.mvarId!]
    return
  if claim.hasExprMVar then
    throwErrorAt stated m!"the claim is not fully determined:{indentExpr claim}"
  let goal ← getMainGoal
  let conjunction ← whnfR target
  if conjunction.isAppOfArity ``And 2 then
    if ← matchesFirstConjunct stated claim conjunction.appFn!.appArg! conjunction.appArg! then
      let first ← mkFreshExprSyntheticOpaqueMVar claim
      let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow claim conjunction.appArg!)
      goal.assign (mkApp4 (mkConst ``Rule.parts) claim conjunction.appArg! first rest)
      let (_, restGoal) ← rest.mvarId!.intro `this
      restGoal.setTag `rest_of_aim
      replaceMainGoal [first.mvarId!, restGoal]
      return
  let block ← mkFreshExprSyntheticOpaqueMVar claim
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow claim target)
  goal.assign (mkAppN (mkConst ``Rule.note) #[claim, target, block, rest])
  let (_, restGoal) ← rest.mvarId!.intro `this
  restGoal.setTag `rest_of_aim
  replaceMainGoal [block.mvarId!, restGoal]

/-- `To prove that p, …`: restate the goal, split its first part, or begin a claim. -/
def aimAt (stated : Syntax) : TacticM Unit := withMainContext do
  let target ← getMainTarget
  let claim ← withoutModifyingState do instantiateMVars (← elabProposition stated)
  if ← withoutModifyingState (isDefEq claim target) then return ← restateGoal stated
  aimAtExpression stated (← instantiateMVars (← elabProposition stated))

/--
`Remark: S`: the sentence `S`, a claim or a choice, as an aside. It is checked as any such
sentence is, but the rest of the proof need not use what it leaves: the text marks it as no part
of the argument, so a reader knows the argument does not rest on it. It closes no goal. For a sentence the source writes that its own argument does not
need, as Axler's "In particular, range T is finite-dimensional" in 3.21, whose basis already gives
it.
-/
syntax (name := remarkSentence) &"Remark" ":" ppSpace Arta.sentence : arta_sentence

/-- Whether `stx` is a sentence whose move leaves a fact the rest of the proof may leave unused,
which a remark may be: a claim, `If p, then q`, or a choice, alone or after a lead or reasons. -/
def isRemarkable (stx : Syntax) : Bool :=
  let move := if isGeneralSentence stx then (generalParts stx).move else stx
  [``claimMove, ``ifSentence, ``existSentence, ``chooseSentence].contains move.getKind

@[tactic remarkSentence] def elabRemark : Tactic := fun stx => do
  unless isRemarkable stx[2] do
    throwErrorAt stx[2] "a remark states a fact the rest of the proof need not use, a claim or a \
      choice, but this sentence leaves none"
  let open_ := (← getUnsolvedGoals).length
  evalTactic stx[2]
  -- An aside adds its fact and closes nothing, neither the goal nor an implication.
  unless (← getUnsolvedGoals).length == open_ do
    throwErrorAt stx "a remark is an aside, but this one closes a goal"

@[tactic toSentence] def elabTo : Tactic := fun stx => do
  match aimOf (← getEnv) stx[1] with
  | .goal p => aimAt p
  | .condition label => restateCondition label
  | .part label => beginPart stx label (some stx[3])
  | .uniqueness =>
    unless (← (← getMainGoal).getTag).eraseMacroScopes == `uniqueness &&
        (← namedPremiseMatches stx[1] (← getMainTarget)) do
      throwErrorAt stx[1] "the text proves uniqueness, but the goal is not that a witness is \
        the only one"
  | .otherDirection =>
    unless (← (← getMainGoal).getTag).eraseMacroScopes == `other_direction &&
        (← namedPremiseMatches stx[1] (← getMainTarget)) do
      unless ← beginNamedPremise stx[1] do
        throwErrorAt stx[1] "the text proves the other direction, but the goal is neither the \
          second direction of an \"if and only if\" nor an equation of which a fact states one \
          direction"
  | .premise descriptor =>
    unless ← beginNamedPremise stx[1] do
      throwErrorAt descriptor "no declared introduction rule identifies a missing premise of this goal"
  | .undeclared words =>
    throwErrorAt stx[1] "no introduction rule declares the premise name `{words}`; import its \
      library chunk or put `@[premise_name \"{words}\"]` on its introduction rule"
  | .nothing => pure ()
  evalTactic stx[3]

end Arta

-- These sentences assert something about the proof state without changing it.
allow_unused_tactic Arta.completesSentence Arta.implicationsShown
