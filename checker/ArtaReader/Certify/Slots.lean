import Lean
import ArtaReader
import ArtaReader.Certify.Erase
import ArtaReader.Certify.Core
import ArtaReader.Certify.RoundTrip
import ArtaReader.Certify.Search

/-!
# Filling the slots from the walk

.3: each formula the translator asks for
(`Core.FormulaSlot`) as a term of the model, in the context the validator's walk read its
sentence in. The walk records, when asked (`Validate.WalkRecord`), a snapshot of its context at
each sentence and each formula it elaborated there. A slot is filled

- by **reuse**: the walk elaborated the slot's own syntax, and its term is erased, the sentence's
  own binders the slot is under (`FormulaSlot.under`) bound again as the core binds them;
- or else by **elaboration in the snapshot** of its sentence: the slot's binders entered with
  their types as the source gives them (`BinderDomain`), its syntax elaborated against its
  expected type (`Expected`), and erased the same way.

A justification enters by position (§4): its slot is the skeleton's leaf, which the assembly of
step 5.4 supplies; here it is counted and left. An implicit item the walk resolves from the proof
(a case's pattern, a binding's set as a type) is step 5.4's too; the ones that depend only on the
context (the goal, its negation, the names `If p` binds, a name cited) are filled here.

The gate (§6, 5.3): every slot filled, and each **stable**: elaborated once more in the same
context, it erases to the same term. Nothing here is trusted: the round trip of step 5.5
re-elaborates every formula in the context the checker reports. The one exception is the letter of
`taking x = t`, which the proved rows read in the claim as the proof records it. The walk is trusted to say
what the letters of the text's claim are, and the slot is not filled where they differ (`misnamedWitness?`).

The variables are numbered as the walk's context orders them, the theorem's binders first, the
context the walk began in left out (`WalkRecord.outside`); step 5.5's readings check that this
numbering is the certificate's.
-/

namespace Arta.Certify.Slots

open Lean Meta Elab Term
open Arta.Validate (WalkRecord Snapshot Elaboration)
open Arta.Certify.Core (FormulaSlot FormulaRole BinderSpec BinderDomain Expected FromReading
  SlotPoint Slots ImplicitSlot Refusal CasePattern LinkContinuation raiseLoose)

/-! ## Where a slot is read -/

/-- The bytes `stx` reads. -/
def rangeOf? (stx : Syntax) : Option (Nat × Nat) := do
  return ((← stx.getPos?).byteIdx, (← stx.getTailPos?).byteIdx)

/-- Whether the range `inner` is within `outer`. -/
def within (inner outer : Nat × Nat) : Bool := outer.1 ≤ inner.1 && inner.2 ≤ outer.2

/-- The snapshot of the sentence a formula at `range` is read in: the innermost sentence the walk
read that contains it, the first time the walk read it; for a case's premise (`.caseBranch`),
the first sentence of the case's block, the first after it, where the branch's binders are in
scope. An induction clause after a supposition uses its own synthetic snapshot, recorded
after the hypothesis was introduced. -/
def snapshotFor? (record : WalkRecord) (range : Nat × Nat) (point : SlotPoint) :
    Option Snapshot := Id.run do
  let ranged := record.snapshots.filterMap fun s =>
    if s.replayed then none else (rangeOf? s.sentence).map (s, ·)
  if point == .caseBranch then
    let after := ranged.filter (·.2.1 ≥ range.2)
    return (after.foldl (fun best? (s, r) => match best? with
      | some (_, b) => if r.1 < b.1 then some (s, r) else best?
      | none => some (s, r)) none).map (·.1)
  let containing := ranged.filter (within range ·.2)
  -- The innermost: the shortest range; the first recorded among equals.
  return (containing.foldl (fun best? (s, r) => match best? with
    | some (_, b) => if r.2 - r.1 < b.2 - b.1 then some (s, r) else best?
    | none => some (s, r)) none).map (·.1)

/-- Every reading of the sentence that a formula at `range` is read in, the first of them the one
that fills it (`snapshotFor?`): a block read in each of several cases has one for each. A replay
reads the sentence again after a substitution, which is no reading of it where it stands. -/
def readingsAt (record : WalkRecord) (range : Nat × Nat) (point : SlotPoint) : Array Snapshot :=
  match snapshotFor? record range point with
  | none => #[]
  | some first => record.snapshots.filter fun s =>
      !s.replayed && rangeOf? s.sentence == rangeOf? first.sentence

/-- For a case's premise (`.caseBranch`), the names its case's patterns give values that a premise
names again (`ResolvedCase.aliases`), of the innermost case the walk resolved that contains it. Each
time the walk read the case it has values of its own: these are the ones of `lctx`. -/
def caseAliases (record : WalkRecord) (lctx : LocalContext) (range : Nat × Nat) (point : SlotPoint) :
    Array (Name × FVarId) := Id.run do
  unless point == .caseBranch do return #[]
  let containing := record.cases.filterMap fun c =>
    (rangeOf? c.sentence).bind fun r => if within range r then some (c, r) else none
  let innermost := containing.filter fun (_, r) =>
    containing.all fun (_, other) => r.2 - r.1 ≤ other.2 - other.1
  return (innermost.flatMap (·.1.aliases)).filter (lctx.contains ·.2)

/-- `k`'s term, read where each of `aliases` also names its value, `target` giving the value of
each in this context, then said of the values themselves: a pattern's name for a value a premise
named again, read in the case's block, where only the premise's name is in scope. -/
def withAliases (aliases : Array (Name × Expr)) (k : TermElabM Expr) : TermElabM Expr :=
  go aliases.toList #[]
where
  go : List (Name × Expr) → Array Expr → TermElabM Expr
    | [], fvars => do
      let e ← instantiateMVars (← k)
      return e.replaceFVars fvars (aliases.map (·.2))
    | (name, value) :: more, fvars => do
      withLetDecl name (← inferType value) value fun x => go more (fvars.push x)

/-- Run `k` where the walk elaborated: in the local context `lctx` and its instances, the section
variables bound as the walk bound them to the theorem's parameters (`sectionFVars`), so that
local notation that refers to a section variable names the same variables. -/
def withWalkScope {α : Type} (lctx : LocalContext) (localInstances : LocalInstances)
    (sectionFVars : NameMap Expr) (k : TermElabM α) : TermElabM α :=
  withLCtx lctx localInstances <| withTheReader Term.Context ({ · with sectionFVars }) k

/-- `k` in the walk's context at `snap`, labels naming the conditions or the statement's items the
walk had there (`ArtaReader.Labels`). -/
def withSnapshot {α : Type} (snap : Snapshot) (k : TermElabM α) : TermElabM α :=
  Arta.Labels.withScope { conditions? := snap.conditions?, statement? := snap.statement? } <|
    withWalkScope snap.lctx snap.localInstances snap.sectionFVars k

/-! ## Erasing in a snapshot -/

/-- The certificate's variables of `lctx`, in order: those the walk bound, not the context it
began in, and no implementation detail. -/
def variablesOf (record : WalkRecord) (lctx : LocalContext) : Array FVarId :=
  lctx.foldl (init := #[]) fun xs d =>
    if record.outside.contains d.fvarId ||
        (d.isImplementationDetail && !record.numbers.contains d.fvarId) then xs
    else xs.push d.fvarId

/-- The model numbers recorded along this scope's path. A local removed by induction,
substitution, or computation keeps its number in the model; visible locals never shift down
into that gap. Unrecorded locals have no number and fail erasure if a term refers to them. -/
def numberingOf (record : WalkRecord) (lctx : LocalContext) : Numbering :=
  (variablesOf record lctx).foldl (init := {}) fun numbers x =>
    match record.numbers[x]? with
    | some i => numbers.insert x i
    | none => numbers

/-- `e`, elaborated in `lctx` under the variables `bound` the slot binds, erased: the snapshot's
variables numbered in order, and `bound` abstracted, the last the bound variable 0, as the core
records a statement under its sentence's binders. -/
def eraseUnder (record : WalkRecord) (snapshot : LocalContext) (bound : Array Expr) (e : Expr) :
    MetaM (Except String ArtaSemantics.Term) := do
  let e ← instantiateMVars e
  if e.hasExprMVar then return .error "the term has a metavariable"
  let numbering := numberingOf record snapshot
  return eraseShared numbering (e.abstract bound)

/-! ## Entering a slot's binders -/

/-- What the goal `G`'s `i`th existential ranges over, its binders before it entered at `xs`. -/
partial def existentialDomain? (goal : Expr) (i : Nat) (earlier : Array Expr := #[]) :
    MetaM (Option Expr) := do
  -- `Take` also accepts ordinary definitions exposing an existential (for example
  -- `Accepts J check` and `Location.Holds src s`), as its native fallback does by `whnfD`.
  -- Derive the type from that certified goal; no proof value or recorded witness is read here.
  let goal ← whnfD goal
  match goal.app2? ``Exists with
  | some (type, property) =>
    if i == 0 then return some type
    let some value := earlier[0]? | return none
    unless ← isDefEq (← inferType value) type do return none
    let rest := match Arta.existentialBound? property with
      | some (_, rest) => rest.beta #[value]
      | none => property.beta #[value]
    existentialDomain? rest (i - 1) earlier[1:].toArray
  | none => return none

/-- Independently read a bound's domain as a type. A carrier value may coerce to a sort, but
collections with membership retain their element-and-membership reading. -/
private def boundCarrier? (domain : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType domain)
  if type.isSort then return some domain
  let collection ← withNewMCtxDepth do
    let element ← mkFreshTypeMVar
    let membership := mkApp2 (← mkConstWithFreshMVarLevels ``Membership) element type
    return (← synthInstance? membership).isSome
  if collection then return none
  coerceToSort? domain

/-- The side `S` of a `Let`'s bound `x r S` (`FromReading.letBound`), elaborated as written. Where
its text leaves a type open, as `Set.univ` does, the type is the one that makes the relation hold
of the variable the `Let` introduces, at the type of the goal's `∀` (`Rule.letSuch` records it): the
relation as written, elaborated of a local of that type and the side, fixes the side's open types
by unification and nothing else. A goal that binds nothing leaves the side to its own text. -/
def letBoundSide (goal : Expr) (relation side : Syntax) : TermElabM Expr := do
  let alone ← Validate.elabHere side none
  unless alone.hasExprMVar do return alone
  let .forallE name type _ _ ← whnf goal | return alone
  classically <| withoutErrToSorry do
    let set ← elabTerm side none
    withLocalDeclD name type fun x => do
      let related ← Arta.relationSyntax (Arta.firstAtom relation) (← exprToSyntax x)
        (← exprToSyntax set)
      discard <| elabTerm related (some (mkSort .zero))
      synthesizeSyntheticMVarsNoPostponing
    instantiateMVars set

/-- The type of a variable bound by `x r side`: an element's of `side` for `∈`, `∉`, or `side`
itself where it is a type, not a set, as `x ∈ Fin n` ranges `x` over `Fin n`
(`Arta.groupType?`); the type of `side` itself for an order or a subset. -/
def boundType (relation side : Syntax) : TermElabM Expr := do
  let set ← instantiateMVars (← classically (withSynthesize (elabTerm side none)))
  let setType ← inferType set
  match Arta.Certify.firstAtomText relation with
  | "∈" | "∉" =>
    if let some carrier ← boundCarrier? set then return carrier
    let α ← mkFreshTypeMVar
    let u ← mkFreshLevelMVar
    let v ← mkFreshLevelMVar
    let inst := mkApp2 (mkConst ``Membership [u, v]) α setType
    discard <| synthInstance inst
    instantiateMVars α
  | _ => return setType

/-- What a claim's binding says, as the elaborator reads it (`Arta.Binding.read`), `form` its range
or an `If`'s list or formula. -/
def readBinding (form : Syntax) : TermElabM Arta.BindingReading := do
  (← Arta.orRefuse (Arta.bindingOf form)).read

/-- The names the binding binds, in order. -/
def boundNames (reading : Arta.BindingReading) : List Name :=
  reading.names.toList.map (·.1.eraseMacroScopes)

/-- The types of the variables that a formula binds, by Lean's auto-binding, as the elaborator binds
those of `Choose x such that p` (`Arta.ifHypothesis`), by name. -/
def inferredTypes (form : Syntax) : TermElabM (Array (Name × Expr)) := do
  let (count, lam) ← Arta.ifHypothesis form
  lambdaBoundedTelescope lam count fun xs _ =>
    xs.mapM fun x => return ((← x.fvarId!.getUserName), ← inferType x)

/-- One domain and its property function from an independently elaborated whole form. -/
def sourceBinder (source : Core.BindingSource Expr) : TermElabM (Expr × Expr) := do
  match source with
  | .choice choice =>
    let some presented := (← whnf choice).app2? ``Exists
      | throwError "the source's choice does not bind this witness"
    return presented
  | .hypothesis condition =>
    let .lam _ type _ _ := condition.consumeMData
      | throwError "the source's condition does not bind this variable"
    return (type, condition)

/-- Infer an implicit binder group together, before any of its variables are prebound. -/
def inferredSource? (specs : List BinderSpec) : TermElabM (Option (Core.BindingSource Expr)) := do
  let some first := specs.head? | return none
  let .inferred form := first.domain | return none
  unless specs.all (fun spec => match spec.domain with
      | .inferred other => other == form
      | _ => false) do return none
  let (count, body) ← Arta.ifHypothesis form
  unless count == specs.length do return none
  let names ← lambdaBoundedTelescope body count fun xs _ =>
    xs.toList.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
  unless names == specs.map (·.name) do return none
  return some (.hypothesis body)

/-- Independently elaborate the whole source property where it supplies implicit binders. -/
def sourceFor (slot : FormulaSlot) (choice? : Option Expr := none) :
    TermElabM (Option (Core.BindingSource Expr)) := do
  match slot.sourceBinders?, choice? with
  | some (.choice witnesses), some expected =>
    return some (.choice (← Arta.elabWitnessClaim witnesses ⟨slot.stx⟩ (some expected)))
  | some (.choice witnesses), none =>
    let groups := Arta.witnessGroups witnesses
    if groups.size > 1 || groups.any (fun group => group.domain matches .noun ..) then
      return some (.choice (← Arta.elabWitnessClaim witnesses ⟨slot.stx⟩ none))
    else return none
  | some (.hypothesis form), _ =>
    let reading ← readBinding form
    unless boundNames reading == slot.under.map (·.name) do
      throwError "the names the binding binds differ from its binders"
    return some (.hypothesis reading.statement)
  | _, _ => return none

/-- Consume exactly the source binders already entered, keeping its elaborated property. -/
def instantiateSource (source : Core.BindingSource Expr) (bound : Array Expr) : TermElabM Expr := do
  let instantiated ← bound.foldlM (init := source) fun source x => do
    let (_, property) ← sourceBinder source
    pure (source.map fun _ => property.beta #[x])
  return instantiated.value

/-- Run `k` with the binders `specs` entered, in order, at the types the source gives them; the
goal the sentence is read against for `.goal`. A choice's kernel-checked justification may
supply omitted domains, as native `elabWitnessClaim` does; written types still agree with it. -/
partial def withBinders {α : Type} (goal : Expr) (specs : List BinderSpec)
    (k : Array Expr → TermElabM α) (bound : Array Expr := #[])
    (choice? : Option Expr := none) (sourceBinders? : Option (Core.BindingSource Expr) := none) : TermElabM α := do
  -- The names of a claim's binding are entered together, at the types its reading gives them.
  if let some { domain := .binding form, .. } := specs.head? then
    if sourceBinders?.isNone then
      let reading ← readBinding form
      let (own, more) := specs.span (·.domain.isBinding form)
      unless boundNames reading == own.map (·.name) do
        throwError "the names the binding binds differ from its binders"
      return ← lambdaBoundedTelescope reading.statement own.length fun xs _ =>
        withBinders goal more k (bound ++ xs) choice?
  let sourceBinders? ← if sourceBinders?.isNone && choice?.isNone then
      inferredSource? specs else pure sourceBinders?
  match specs with
  | [] => k bound
  | spec :: more =>
    let chosen? ← choice?.mapM fun choice => do
      -- A checked proof may state the existential through a definition, as `S.Nonempty`.
      let some chosen := (← whnf choice).app2? ``Exists
        | throwError "the choice's justification does not supply this existential binder"
      pure chosen
    let presented? ← sourceBinders?.mapM sourceBinder
    let type ← match spec.domain with
      | .type τ => instantiateMVars (← classically (withSynthesize (elabType τ)))
      | .bound r side => boundType r side
      | .binding _ => do
        let some (type, _) := presented? | throwError "the binding binds no {spec.name}"
        pure type
      | .inferred form => do
        if let some (type, _) := presented? then pure type
        else if let some (type, _) := chosen? then
          Arta.resynthesizeInstances type
        else
          let types ← inferredTypes form
          match types.find? (·.1.eraseMacroScopes == spec.name) with
          | some (_, t) => pure t
          | none => throwError "the binding form binds no {spec.name}"
      | .goal => do
        match (← whnfR goal) with
        | .forallE _ t _ _ => pure t
        | _ => throwError "the goal binds nothing for {spec.name}"
      | .step => pure (mkConst ``Nat)
      | .eachFunction source => do
        let (_, fnType) ← Arta.eachChoiceDomains source
        pure fnType
      | .eachIndex source => do
        let (indexType, _) ← Arta.eachChoiceDomains source
        pure indexType
      | .eachDefinition source => do
        let (_, fnType, _) ← Arta.eachDefinition source
        pure fnType
    if let some (chosenType, _) := chosen? then
      unless ← isDefEq type chosenType do
        throwError "the written witness type differs from the choice's existential domain"
    withLocalDeclD spec.name type fun x => do
      -- The goal's next binder, for a `.goal` binder after this one.
      let goal' ← match (← whnfR goal) with
        | .forallE _ _ b _ => pure (b.instantiate1 x)
        | _ => pure goal
      withBinders goal' more k (bound.push x)
        (chosen?.map fun (_, property) => property.beta #[x])
        (match sourceBinders?, presented? with
          | some source, some (_, property) => some (source.map fun _ => property.beta #[x])
          | _, _ => none)

/-- The statement a fact states, `fact?` the fact as written, a name or a term, or else a
statement itself: none, the latest equation selected by the native operation, with the same
head-unfolding and notation exclusions as "the equation above". -/
def factStatement? (fact? : Option Syntax) : TermElabM (Option Expr) := do
  match fact? with
  | some fact =>
    if let some number := fact.isLit? scientificLitKind then
      if let some decl := (← getLCtx).findFromUserName? (.mkSimple number) then
        return some decl.type
      if let some name ← Arta.Numbering.resolve? number then
        return some (← inferType (← mkConstWithFreshMVarLevels name))
      throwError "no display or result is numbered {number}"
    -- A named polymorphic result keeps its telescope until the replacement supplies its
    -- parameters. Synthesizing its implicit instances before that loses this information.
    if fact.isIdent && ((← getLCtx).findFromUserName? fact.getId).isNone then
      let name ← realizeGlobalConstNoOverload fact
      return some (← inferType (← mkConstWithFreshMVarLevels name))
    let e ← instantiateMVars (← classically (withSynthesize (withoutErrToSorry
      (elabTerm fact none))))
    let type ← instantiateMVars (← inferType e)
    return some (if type.isProp then e else type)
  | none =>
    let #[fact] ← Arta.latestEquations 1 | return none
    Arta.equationType? fact.type

/-- The type of the variable `name` that `statement` binds, at its head, under its `∀`s and
`∃`s, as an operation's `taking x = t` reads it. -/
partial def boundVariableType? (statement : Expr) (name : Name) : MetaM (Option Expr) := do
  let statement ← whnfR statement
  if let .forallE n t body _ := statement then
    if n.eraseMacroScopes == name.eraseMacroScopes then return some t
    return ← withLocalDeclD n t fun x => boundVariableType? (body.instantiate1 x) name
  match statement.app2? ``Exists with
  | some (α, .lam n _ body _) =>
    if n.eraseMacroScopes == name.eraseMacroScopes then return some α
    withLocalDeclD n α fun x => boundVariableType? (body.instantiate1 x) name
  | _ => return none

/-- Which ∃ of `statement`, after its leading `∀`s, is the first whose binder `isNamed`: how many stand before it. -/
partial def existentialNamed? (statement : Expr) (isNamed : Name → Bool) : MetaM (Option Nat) :=
  forallTelescopeReducing statement fun _ body => go body 0
where
  go (statement : Expr) (before : Nat) : MetaM (Option Nat) := do
    let some (type, property) := (← whnfR statement).app2? ``Exists | return none
    let .lam binder _ body _ := property.consumeMData | return none
    if isNamed binder then return some before
    withLocalDeclD binder type fun x => go (body.instantiate1 x) (before + 1)

/-- Why `value` is not known to be the witness that the text means by `taking name = value`. The proved rows
look for `name` in the claim as the proof records it (`ArtaSemantics.namedWitnessIn`), with the letters
that the proof chose. The walk alone knows the text's. The rows take also a letter that no text can write, as Lean marks
that of a notation, and the text means none of these. -/
def misnamedWitness? (record : WalkRecord) (name : Name) (value : Syntax) : MetaM (Option String) := do
  let claims := record.witnessed.filter fun claim => rangeOf? claim.value == rangeOf? value
  if claims.isEmpty then return some s!"the walk read no claim that names the witness for {name}"
  let name := name.eraseMacroScopes
  for { lctx, recorded, written, .. } in claims do
    let (meant?, found?) ← withLCtx lctx {} do
      return (← existentialNamed? written fun binder => Names.writable binder && binder == name,
        ← existentialNamed? recorded (·.eraseMacroScopes == name))
    if meant?.isNone then return some s!"the claim, as the text writes it, binds no {name}"
    unless found? == meant? do
      return some s!"the claim, as the text writes it, does not bind {name} where the proof's does"
  return none

/-- The type a slot is elaborated against, in its snapshot. -/
def expectedType? (goal : Expr) : Expected → TermElabM (Option Expr)
  | .none => pure none
  | .prop => pure (some (mkSort .zero))
  | .sort => pure none
  | .ofSlot τ => return some (← instantiateMVars (← classically (withSynthesize (elabType τ))))
  | .typeOf t => do
    let e ← instantiateMVars (← classically (withSynthesize (elabTerm t none)))
    return some (← inferType e)
  | .sideOf fact? => do
    -- The type of the sides of the equation operated on.
    let some statement ← factStatement? fact? | return none
    let some side := Arta.rightSide (← whnfR statement) | return none
    return some (← inferType side)
  | .functionOn fact? => do
    let some statement ← factStatement? fact? | return none
    let some side := Arta.rightSide (← whnfR statement) | return none
    return some (← mkArrow (← inferType side) (← mkFreshTypeMVar))
  | .multiplier .. | .operationOperand _ => pure none
  | .boundBy of? x => do
    -- The type of the variable the statement or fact binds.
    let statement? ← match of? with
      | none => do
        let fact ← Arta.latestFactAbout x (identName x)
        pure (some (← inferType fact))
      | some _ => factStatement? of?
    let some statement := statement? | return none
    let type? ← boundVariableType? statement (identName x)
    let lctx ← getLCtx
    -- A polymorphic result's earlier parameters are telescope locals, not variables in this
    -- sentence. Its replacement supplies those parameters through its own type.
    return type?.filter fun type => !type.hasAnyFVar fun id => !lctx.contains id
  | .namedWitness .. => pure none
  | .fromReading (.witness i) => existentialDomain? goal i
  | .fromReading (.letBound _) => pure none

/-! ## Filling -/

/-- How a slot was filled, or why not. -/
inductive Fill where
  /-- The walk's own elaboration, erased. -/
  | reused (t : ArtaSemantics.Term)
  /-- Elaborated in its sentence's snapshot. -/
  | elaborated (t : ArtaSemantics.Term)
  /-- A justification, which enters by position (step 5.4). -/
  | byPosition
  /-- Not filled, and why. -/
  | unfilled (why : String)

/-- A formula as filled, before erasure: its elaboration abstracted over the slot's own binders
(`FormulaSlot.under`), the last the bound variable 0, and how many there are. The next link of a
chain continues from its right side. -/
structure Stated where
  expr : Expr
  binders : Nat

/-- Where two terms first differ, reading both in the same order, each the subterm there, or
none if they are equal. Both are shared as one graph first, so that each comparison on the way
down meets equal subterms as one object. -/
partial def firstDifference (a b : ArtaSemantics.Term) :
    Option (ArtaSemantics.Term × ArtaSemantics.Term) :=
  let (a, b) := _root_.ShareCommon.shareCommon' (a, b)
  go a b
where
  go (a b : ArtaSemantics.Term) : Option (ArtaSemantics.Term × ArtaSemantics.Term) :=
    if a == b then none else
    let inner : List (ArtaSemantics.Term × ArtaSemantics.Term) := match a, b with
      | .app f x, .app g y => [(f, g), (x, y)]
      | .lam n t u, .lam m t' u' | .pi n t u, .pi m t' u' =>
        if n == m then [(t, t'), (u, u')] else []
      | .letE n t v u, .letE m t' v' u' => if n == m then [(t, t'), (v, v'), (u, u')] else []
      | .proj s i e, .proj s' i' e' => if s == s' && i == i' then [(e, e')] else []
      | _, _ => []
    match inner.findSome? fun (x, y) => go x y with
    | some d => some d
    | none => some (a, b)

/-- Formula elaborations compare structurally up to generated binder names. -/
abbrev eraseBinderNames := Arta.Certify.eraseBinderNames
abbrev sameUpToBinderNames := Arta.Certify.sameUpToBinderNames

/-- `t` with every node after the first `count`, in the order `repr` prints them, replaced by
`Sort`, and how many of `count` are left: a tree of at most `3 * count + 1` nodes, however large
`t`'s is. -/
def firstNodes : (t : ArtaSemantics.Term) → (count : Nat) → ArtaSemantics.Term × Nat
  | _, 0 => (.sort, 0)
  | .app f a, n + 1 =>
    let (f, n) := firstNodes f n
    let (a, n) := firstNodes a n
    (.app f a, n)
  | .lam name t b, n + 1 =>
    let (t, n) := firstNodes t n
    let (b, n) := firstNodes b n
    (.lam name t b, n)
  | .pi name t b, n + 1 =>
    let (t, n) := firstNodes t n
    let (b, n) := firstNodes b n
    (.pi name t b, n)
  | .letE name t v b, n + 1 =>
    let (t, n) := firstNodes t n
    let (v, n) := firstNodes v n
    let (b, n) := firstNodes b n
    (.letE name t v b, n)
  | .proj s i e, n + 1 =>
    let (e, n) := firstNodes e n
    (.proj s i e, n)
  | t, n + 1 => (t, n)

/-- How much of a subterm's `repr` a difference shows. -/
def shownCharacters : Nat := 160

/-- A difference between two terms on one line: each subterm's `repr`, cut short. `repr` prints a
node's constructor before its subterms, so `shownCharacters + 1` nodes print more than is shown,
and no later node changes it or whether it is cut. -/
def differenceText : ArtaSemantics.Term × ArtaSemantics.Term → String
  | (a, b) =>
    let cut (t : ArtaSemantics.Term) :=
      let r := oneLineText (toString (repr (firstNodes t (shownCharacters + 1)).1))
      if r.length > shownCharacters then (r.take shownCharacters).toString ++ "…" else r
    s!"{cut a} against {cut b}"

/-- Why two elaborations of a slot, `t` and `t'`, differ, at their first difference `d`: only in
their binders' names, or as `d` shows. -/
def instability (t t' : ArtaSemantics.Term)
    (d : ArtaSemantics.Term × ArtaSemantics.Term) : String :=
  if sameUpToBinderNames t t' then s!"binder names only: {differenceText d}"
  else differenceText d

/-- The outcome of one slot: how it was filled, and whether a second elaboration agrees. -/
structure SlotOutcome where
  slot : FormulaSlot
  fill : Fill
  /-- `none` if not checked (a justification, or unfilled); stable if a second elaboration erases
  equally but for binder names (`sameUpToBinderNames`). -/
  stable? : Option Bool := none
  /-- The formula filled, before erasure; none if not filled. -/
  stated? : Option Stated := none
  /-- The formula filled, as Lean prints it with the slot's binders in scope, for reports. -/
  shown : String := ""
  /-- The form of the sentence it is read in, the kind of its snapshot's sentence, for reports. -/
  form : Name := .anonymous
  /-- Where a second elaboration first differs, if it does, for reports: of a stable slot, in a
  binder's name only. -/
  difference? : Option String := none

/-- The statement the link `link` continues: the latest filled slot whose syntax is the previous
link's (`LinkContinuation.previous`). -/
def previousStated? (earlier : Array SlotOutcome) (link : LinkContinuation) : Option Stated := do
  let range ← rangeOf? link.previous
  let outcome ← earlier.findRev? fun o => rangeOf? o.slot.stx == some range
  outcome.stated?

/-- A link of a chain after the first, elaborated whole, as the walk elaborates it
(`Validate.textStatements`): its relation, from the previous link's right side as elaborated
(`Arta.rightSide`) to its own continuation `stx`, a proposition, the slot's binders `bound` in
scope. Elaborated alone, the continuation would be a term of the wrong kind: `c` for the link
`= c` after `a = b`, which must be `b = c`. -/
def elaborateLink (earlier : Array SlotOutcome) (link : LinkContinuation) (stx : Syntax)
    (bound : Array Expr) : TermElabM Expr := do
  let some previous := previousStated? earlier link
    | throwError "the statement the link continues is not filled"
  unless previous.binders == bound.size do
    throwError "the link is under {bound.size} binders, the statement it continues under \
      {previous.binders}"
  let some side := Arta.rightSide (previous.expr.instantiateRev bound)
    | throwError "the statement the link continues has no right side"
  let whole ← Arta.relate (Arta.firstAtom link.relation) (← exprToSyntax side) ⟨stx⟩
  Validate.elabHere whole (some (mkSort .zero))

/-- The formula of `Define x : τ by x v = e`, `sentence`, as ArtaReader reads it (`formulaSpec`): a
property of `x`, `∀ v, x v = e`, the formula's own variables bound, at `x`, the slot's binder. -/
def definingProperty (sentence : Syntax) (x : Expr) : TermElabM Expr := do
  match ← Arta.formulaSpec ⟨sentence[1]⟩ sentence[3] sentence[5] with
  | .lam _ _ body _ => return body.instantiate1 x
  | spec => throwError "the formula is not a property of the value it defines:{indentExpr spec}"

/-- `regroupChainShape` records a joined first relation as an operand/relation node, rather
than committing to notation while reading layout. Reconstruct exactly that notation here,
in the source scope, as the native `regroupChain` does before elaborating its statement. -/
partial def relationSyntax (stx : Syntax) : CoreM Syntax := do
  let stx := stx.setArgs (← stx.getArgs.mapM relationSyntax)
  if stx.isOfKind `Arta.relation && stx.getNumArgs == 3 then
    Arta.relationSyntax (Arta.firstAtom stx[1]) stx[0] stx[2] stx[1]
  else pure stx

/-- Read a claim's selected existential witness from its source alone, as `dischargeTaking`
does: leading universals are in scope, and skipped existential witnesses are metavariables
that the written value's type must determine. Abstract the leading variables again so the
value belongs to the sentence's original scope. No proposed proof or witness type is read. -/
def namedWitnessValue (statement : Expr) (name : Name) (value : Syntax) : TermElabM Expr :=
  forallTelescopeReducing statement fun xs body => do
    let mut skipped : Array Expr := #[]
    let mut target ← whnfR body
    repeat
      let some (type, .lam binder _ rest _) := target.app2? ``Exists
        | throwError "the statement has no existential named {name}"
      if binder.eraseMacroScopes == name.eraseMacroScopes then
        let witness ← classically <| withSynthesize <| withoutErrToSorry <|
          elabTermEnsuringType value type
        let witness ← instantiateMVars witness
        for previous in skipped do
          if (← instantiateMVars previous).hasExprMVar then
            throwError "the selected value leaves a preceding witness undetermined"
        return ← mkLambdaFVars xs witness
      let previous ← mkFreshExprMVar type
      skipped := skipped.push previous
      target ← whnfR (rest.instantiate1 previous)
    throwError "the statement has no existential named {name}"

/-- Elaborate a slot's syntax here, against its expected type, under the slot's binders `bound`,
in the sentence `sentence`; a link after the first whole (`elaborateLink`); a judgment of a
simultaneous induction abstracted over its names not in scope (`FormulaRole.judgment`), as
ArtaReader binds them (`ifHypothesis`); the formula of `Define x : τ by x v = e` as a property of
`x` (`definingProperty`). A statement must elaborate to a proposition: `elabHere` does not insist
on its expected type, and a term elaborated in a statement's place is the wrong formula, not a
fill. -/
def elaborate (earlier : Array SlotOutcome) (sentence : Syntax) (slot : FormulaSlot) (goal : Expr)
    (bound : Array Expr) : TermElabM Expr :=
  -- `the desired result` is the goal at the sentence, as the elaborator and the walk read it.
  Arta.WordFormulas.withDesiredResult goal do
  if let .namedWitness statement name := slot.expected then
    let claim ← Validate.elabHere statement (some (mkSort .zero))
    return ← namedWitnessValue claim (identName name) slot.stx
  if slot.expected matches .sort then
    return ← instantiateMVars (← classically (withSynthesize (withoutErrToSorry
      (elabType slot.stx))))
  if let .fromReading (.letBound relation) := slot.expected then
    return ← letBoundSide goal relation slot.stx
  -- `Define w k = e` is read as the elaborator reads it, its `Define` restored to its mode.
  let pointwise := if sentence.getKind == ``Arta.defineSentence then
      Arta.definitionMode sentence else sentence
  if (pointwise.getKind == ``Arta.eachDefine || pointwise.getKind == ``Arta.defineApplied) &&
      slot.stx == (Arta.appliedParts pointwise).value then
    unless bound.size == 1 do throwError "the pointwise definition binds its function"
    return (← Arta.eachDefinition pointwise).2.2.beta #[bound[0]!]
  if sentence.getKind == ``Arta.eachChoose && slot.stx == sentence[7] then
    unless bound.size == 2 do throwError "the pointwise property binds its function and index"
    return ← Arta.eachChoiceAt sentence bound[0]! bound[1]!
  if slot.role == .judgment then return (← Arta.ifHypothesis slot.stx).2
  if slot.role == .inducted then
    let expression := (Arta.namedInducted? slot.stx).map (·.2) |>.getD slot.stx
    return ← Validate.elabHere expression (some (mkConst ``Nat))
  if let .operationOperand op := slot.expected then
    let selected ← Arta.derive op
    let some operand := selected.operands[0]?
      | throwError "the selected operation has no operand"
    return operand
  if let .functionOn fact? := slot.expected then
    let some statement ← factStatement? fact?
      | throwError "the application names no equation"
    let some side := Arta.rightSide (← whnfR statement)
      | throwError "the application's equation has no side"
    let operand : Term := ⟨slot.stx⟩
    -- A fresh argument gives overloaded functions their domain without assuming the
    -- elaborator leaves the application unreduced. The resulting function is eta-expanded.
    return ← withLocalDeclD (← mkFreshUserName `slotArgument) (← inferType side) fun argument => do
      let argumentSyntax ← exprToSyntax argument
      let body ← Validate.elabHere (← `($operand $argumentSyntax)) none
      mkLambdaFVars #[argument] body
  if let .multiplier fact? onRight := slot.expected then
    let some statement ← factStatement? fact?
      | throwError "the multiplication names no equation"
    let some side := Arta.rightSide (← whnfR statement)
      | throwError "the multiplication's equation has no side"
    let sideSyntax ← exprToSyntax side
    let operand : Term := ⟨slot.stx⟩
    let applied ← if onRight then Validate.elabHere (← `($sideSyntax * $operand)) none else do
      -- The language reads left multiplication as a product, or as scalar multiplication,
      -- in the same order as `Arta.derive`.
      let saved ← saveState
      try Validate.elabHere (← `($operand * $sideSyntax)) none
      catch _ =>
        saved.restore
        Validate.elabHere (← `($operand • $sideSyntax)) none
    let applied := applied.consumeMData
    unless applied.isAppOfArity ``HMul.hMul 6 || applied.isAppOfArity ``HSMul.hSMul 6 do
      throwError "the multiplication does not elaborate to a binary product"
    return applied.getAppArgs[if onRight then 5 else 4]!
  -- A definition by a formula, alone or as a general sentence's move after reasons.
  let definition := if Arta.isGeneralSentence sentence then (Arta.generalParts sentence).move
    else sentence
  let definition := if definition.getKind == ``Arta.defineSentence then
      Arta.definitionMode definition
    else definition
  let defining := (definition.getKind == ``Arta.defineBySentence ||
      definition.getKind == ``Arta.defineByMove) &&
    rangeOf? definition[5] == rangeOf? slot.stx && bound.size == 1
  let e ← if let some (names, side) := slot.choiceRange? then
    -- Reconstruct only what the source range states, as native witnessClaim does. The original
    -- property syntax remains the printer/marker slot; no proof supplies its memberships.
    let property : Term := ⟨slot.stx⟩
    let relation := slot.choiceRelation
    let property ← if ← (pure (relation == "∈") <&&> Arta.elaboratesToType side) then
        pure property
      else names.foldrM (fun name rest => do
        let bound ← Arta.relationSyntax relation (mkIdent name) side
        `($(⟨bound⟩) ∧ $rest)) property
    Validate.elabHere property (some (mkSort .zero))
  else match slot.whole? with
    | some link => elaborateLink earlier link slot.stx bound
    | none =>
      if defining then definingProperty definition bound[0]!
      else
        let expected ← match slot.expected with
          | .fromReading (.witness i) => do
            let written := Arta.takenWitnesses sentence
            let mut values : Array Expr := #[]
            for previous in written[:i] do
              let some outcome := earlier.findRev? (fun outcome =>
                  rangeOf? outcome.slot.stx == rangeOf? previous &&
                    outcome.slot.role == .value)
                | throwError "the earlier witness has no independent elaboration"
              let some stated := outcome.stated?
                | throwError "the earlier witness has no elaborated value"
              unless stated.binders == 0 do throwError "a witness value has unexpected local binders"
              values := values.push stated.expr
            let some type ← existentialDomain? goal i values
              | throwError "the reading does not determine this witness's type"
            pure (some type)
          | other => expectedType? goal other
        -- A substitution's replacement and an existential's witness have determined
        -- types. Enforce those types so ordinary coercions are inserted as they are by
        -- the elaborator; a mere hint leaves a bare identifier at its original type.
        let ensureType := (slot.expected matches .fromReading (.witness _)) ||
          (sentence.getKind == ``Arta.substitutionSentence &&
            (slot.expected matches .typeOf _))
        Validate.elabHere (← relationSyntax slot.stx) expected (ensureType := ensureType)
  if slot.expected matches .prop then
    unless ← isProp e do
      throwError "the statement elaborates to{indentExpr e}\nwhich is not a proposition"
  return e

/-- A term the stub's slots would give, standing for a slot not filled, so that the translation
goes on. -/
def placeholder (stx : Syntax) : TermElabM ArtaSemantics.Term := do
  return RoundTrip.sourceTerm (← RoundTrip.textAt stx)

/-- The walk's elaboration of exactly `slot`'s syntax, the first it made, if any; for a link after
the first, of the link whole, the relation whose right operand is the slot's syntax, as
`Validate.textStatements` builds it (`Arta.relate`). -/
def reusable? (record : WalkRecord) (slot : FormulaSlot) : Option Elaboration := do
  guard slot.choiceRange?.isNone
  -- The walk also reparses this condition after prebinding its variables. That equivalent
  -- presentation is not the whole-source elaboration required by the formula round trip.
  if slot.sourceBinders? matches some (.hypothesis _) then none else pure ()
  -- The walk records this value inside its leading binders; the slot stores their lambda.
  if slot.expected matches .namedWitness .. then none else pure ()
  let range ← rangeOf? slot.stx
  let isSlot (stx : Syntax) := rangeOf? stx == some range && stx.getKind == slot.stx.getKind
  if slot.whole?.isSome then
    record.elaborations.find? fun e => e.stx.getNumArgs == 3 && isSlot e.stx[2]
  else record.elaborations.find? fun e => isSlot e.stx

/-- The binders of `slot.under` among the variables `lctx` has beyond the snapshot's, the latest
of each name, in order. -/
def underIn (snapshot lctx : LocalContext) (slot : FormulaSlot) : Option (Array Expr) :=
  slot.under.toArray.mapM fun spec => do
    let d ← lctx.findFromUserName? spec.name
    if snapshot.contains d.fvarId then none else some d.toExpr

/-- Actual local definitions in the source snapshot, erased in its recorded numbering.
Only exact values are folded; failed erasure is not a candidate for abstraction. -/
def localValues (record : WalkRecord) (snapshot : LocalContext) :
    MetaM (List (Nat × ArtaSemantics.Term)) := do
  let numbering := numberingOf record snapshot
  let mut values := []
  for id in variablesOf record snapshot do
    let some decl := snapshot.find? id | continue
    let some value := decl.value? | continue
    let some number := numbering[id]? | continue
    let .ok term := eraseShared numbering (← instantiateMVars value) | continue
    values := (number, term) :: values
  return values

/-- `e`, elaborated under the slot's binders `bound`, erased, with what a report and the next link
need of it. -/
def filledAs (record : WalkRecord) (snapshot : LocalContext) (bound : Array Expr) (e : Expr) :
    MetaM (Except String (ArtaSemantics.Term × Stated × String)) := do
  let e ← instantiateMVars e
  match ← eraseUnder record snapshot bound e with
  | .error why => return .error why
  | .ok t =>
    return .ok (t.foldValues (← localValues record snapshot),
      { expr := e.abstract bound, binders := bound.size }, toString (← ppExpr e))

/-- Fill `slot` from the walk's record, the slots before it filled as `earlier`: by reuse, else by
elaboration in its snapshot; then elaborate once more, and say whether the two agree. A link after
the first is elaborated again in its snapshot, from the previous link as filled, since the walk's
elaboration of it holds the previous link's right side as a metavariable of the walk's. -/
def fill (record : WalkRecord) (earlier : Array SlotOutcome) (slot : FormulaSlot) :
    TermElabM SlotOutcome := do
  if slot.role == .justification then return { slot, fill := .byPosition }
  let some range := rangeOf? slot.stx
    | return { slot, fill := .unfilled "the formula has no position" }
  let some snapshot := snapshotFor? record range slot.point
    | return { slot, fill := .unfilled "the walk read no sentence that contains it" }
  if let .namedWitness _ name := slot.expected then
    if let some why ← misnamedWitness? record (identName name) slot.stx then
      return { slot, fill := .unfilled why }
  let aliases := caseAliases record snapshot.lctx range slot.point
  -- Elaborated in its snapshot.
  -- Labels name the conditions or the statement's items the walk had there (`ArtaReader.Labels`).
  let labels : Arta.Labels.Scope :=
    { conditions? := snapshot.conditions?, statement? := snapshot.statement? }
  let inSnapshot : TermElabM (Except String (ArtaSemantics.Term × Stated × String)) :=
    Arta.Labels.withScope labels <|
    withWalkScope snapshot.lctx snapshot.localInstances snapshot.sectionFVars do
      try
        let sourceBinders? ← sourceFor slot
        withBinders snapshot.goal slot.under (sourceBinders? := sourceBinders?) fun bound => do
          let expr ← withAliases (aliases.map fun (n, x) => (n, .fvar x)) do
            match sourceBinders? with
            | some source => instantiateSource source bound
            | none => elaborate earlier snapshot.sentence slot snapshot.goal bound
          filledAs record snapshot.lctx bound expr
      catch ex =>
        Unanswered.rethrow ex
        return .error (← ex.toMessageData.toString)
  -- Reuse, where the walk elaborated the slot's syntax with its binders in scope.
  if let some e := reusable? record slot then
    if let some bound := underIn snapshot.lctx e.lctx slot then
      if let .ok (t, stated, shown) ← withWalkScope e.lctx e.localInstances e.sectionFVars
          (filledAs record snapshot.lctx bound e.expr : MetaM _) then
        let again ← if slot.whole?.isSome then inSnapshot else
          withWalkScope e.lctx e.localInstances e.sectionFVars do
            try
              -- An untyped choice's property was read within its whole claim, the proof's
              -- existential supplying domains the text leaves open. Read alone, it may take
              -- other instance paths; read the claim again, as the certificate's elaboration does.
              let e' ← match e.choice? with
                | some existential => do
                  let some source ← sourceFor slot existential
                    | throwError "the walk read a choice's property, but the slot binds no choice"
                  instantiateSource source bound
                | none => Validate.elabHere e.stx e.expected? (ensureType := e.ensureType)
              filledAs record snapshot.lctx bound e'
            catch ex =>
              Unanswered.rethrow ex
              return .error (← ex.toMessageData.toString)
        let (stable, difference?) := match again with
          | .ok (t', _) =>
            (sameUpToBinderNames t t', (firstDifference t t').map (instability t t' ·))
          | .error why => (false, some s!"the second elaboration fails: {oneLineText why}")
        return { slot, fill := .reused t, stable? := some stable, stated? := some stated, shown,
                 difference? }
  -- Otherwise, elaborate it in its snapshot.
  match ← inSnapshot with
  | .error why => return { slot, fill := .unfilled why }
  | .ok (t, stated, shown) =>
    let (stable, difference?) := match ← inSnapshot with
      | .ok (t', _) =>
        (sameUpToBinderNames t t', (firstDifference t t').map (instability t t' ·))
      | .error why => (false, some s!"the second elaboration fails: {oneLineText why}")
    return { slot, fill := .elaborated t, stable? := some stable, stated? := some stated, shown,
             difference? }

/-! ## Implicit items -/

/-- How an implicit item was given. -/
inductive ImplicitFill where
  /-- From the snapshot. -/
  | filled
  /-- Not here: the walk's, at the assembly (step 5.4), or not given, and why. -/
  | deferred (why : String)

/-- The outcome of one implicit item. -/
structure ImplicitOutcome where
  kind : String
  fill : ImplicitFill
  /-- The form of the sentence it is read in, if it is read at one, for reports. -/
  form : Name := .anonymous
  /-- What it was given, on one line, for reports (`ImplicitSlot.render`). -/
  shown : String := ""

/-- A term of the model on one line, for reports and tests: constants by name, the context's
variables `#i` by their numbers, bound variables `^i` by their indices, binders by name. -/
partial def termText : ArtaSemantics.Term → String
  | .ref (.const c) => c.toString
  | .ref (.fvar i) => s!"#{i}"
  | .bvar i => s!"^{i}"
  | .sort => "Sort"
  | .natLit n => toString n
  | .strLit s => s.quote
  | .app f a => s!"{termText f} {argument a}"
  | .lam n t b => s!"fun ({n} : {termText t}) => {termText b}"
  | .pi n t b => s!"({n} : {termText t}) → {termText b}"
  | .letE n t v b => s!"let {n} : {termText t} := {termText v}; {termText b}"
  | .proj s i e => s!"{argument e}.{s}.{i}"
where
  argument (t : ArtaSemantics.Term) : String :=
    match t with
    | .app .. | .lam .. | .pi .. | .letE .. => s!"({termText t})"
    | _ => termText t

/-- What an implicit item was given, on one line, for reports and tests. -/
def _root_.Arta.Certify.Core.ImplicitSlot.render : (s : ImplicitSlot) → s.Value → String
  | .pattern _, (.constructor c fields : CasePattern) =>
    s!"the case of {c}, its fields {fields}"
  | .pattern _, (.premise p : CasePattern) => s!"the case that {termText p}"
  | .binderNames _, (names : List Name) => toString names
  | .binderTypes _, (types : ArtaSemantics.BinderTypes) => match types with
    | .each τs => toString (τs.map termText)
    | .none | .shared _ | .noun .. => "none"
  | .hypothesis .., (p? : Option ArtaSemantics.Term) | .property .., (p? : Option ArtaSemantics.Term)
  | .generalizedProperty _, (p? : Option ArtaSemantics.Term) => (p?.map termText).getD "none"
  | .asType _, (τ? : Option ArtaSemantics.Term)
  | .choiceType _, (τ? : Option ArtaSemantics.Term)
  | .nounProperty .., (τ? : Option ArtaSemantics.Term)
  | .nounType _, (τ? : Option ArtaSemantics.Term) => (τ?.map termText).getD "none"
  | .cited _, (n : Name) | .operation _, (n : Name) => n.toString
  | .goal _, (t : ArtaSemantics.Term) | .negatedGoal _, (t : ArtaSemantics.Term)
  | .condition .., (t : ArtaSemantics.Term) | .equivalence .., (t : ArtaSemantics.Term)
  | .generalizedType _, (t : ArtaSemantics.Term) | .sizeOf _, (t : ArtaSemantics.Term) | .eachPointwise _, (t : ArtaSemantics.Term)
  | .witnessType .., (t : ArtaSemantics.Term)
  | .eachDefinitionType _, (t : ArtaSemantics.Term)
  | .namedPremise _, (t : ArtaSemantics.Term)
  | .uniqueType _, (t : ArtaSemantics.Term) | .uniquePredicate _, (t : ArtaSemantics.Term) =>
    termText t

/-- The kind of an implicit slot, as a report names it. -/
def _root_.Arta.Certify.Core.ImplicitSlot.kindName : ImplicitSlot → String
  | .goal _ => "goal" | .negatedGoal _ => "negated goal" | .condition .. => "condition"
  | .equivalence .. => "equivalence" | .pattern _ => "pattern" | .binderNames _ => "binder names"
  | .binderTypes _ => "binder types" | .hypothesis .. => "hypothesis"
  | .generalizedProperty _ => "generalized property"
  | .generalizedType _ => "generalized type"
  | .witnessType .. => "witness type"
  | .property .. => "property" | .asType _ => "as type" | .choiceType _ => "choice type"
  | .nounProperty .. => "noun property" | .nounType _ => "noun type"
  | .sizeOf _ => "size"
  | .namedPremise _ => "named premise"
  | .uniqueType _ => "unique definition type" | .uniquePredicate _ => "unique definition predicate"
  | .eachPointwise _ => "pointwise existence"
  | .eachDefinitionType _ => "pointwise function type"
  | .cited _ => "cited" | .operation _ => "operation"

/-- The syntax an implicit slot is read at, for its snapshot. -/
def _root_.Arta.Certify.Core.ImplicitSlot.ref? : ImplicitSlot → Option Syntax
  | .generalizedType r | .generalizedProperty r => some r
  | .witnessType _ property _ => some property
  | .goal r | .negatedGoal r | .pattern r | .binderNames r | .binderTypes r | .hypothesis r _
  | .property _ _ r | .asType r | .choiceType r
  | .nounProperty _ r | .nounType r
  | .sizeOf r | .eachPointwise r | .eachDefinitionType r | .namedPremise r | .uniqueType r | .uniquePredicate r | .cited r | .operation r | .condition _ r | .equivalence _ r => some r

/-! ## A proof's slots -/

/-- What filling a proof's slots found. -/
structure ProofSlots where
  name : Name
  /-- Untrusted elaboration preferences for independently checked scopes and terms. -/
  walked : WalkRecord := {}
  formulas : Array SlotOutcome := #[]
  implicits : Array ImplicitOutcome := #[]
  /-- The translator's refusal, if it refused. -/
  refused? : Option String := none
  /-- The core text, its formulas filled, each written justification a placeholder by number
  (`Search.justificationPlaceholder`); none if the translator refused. -/
  text? : Option ArtaSemantics.Text := none
  /-- Resolved names explicitly cited as definitions; ordinary `By definition` needs no
  equation-family metadata. Library defining names are selected against the signature later. -/
  definitionCitations : List Name := []
  /-- How many written justifications the text has. -/
  justifications : Nat := 0
  /-- The walk's mismatches, which do not stop the filling. -/
  mismatches : Nat := 0
  /-- Native source/foundation policy diagnostics, separate from the model's relation. -/
  policyFailures : Array String := #[]
  /-- The exception the walk or the filling threw, if one did. -/
  failed? : Option String := none
  /-- Every recorded unfolding candidate, including proof-based restatements and goal
  proposals, erased in its source context. Omitted cases and explicit restatement/goal
  routes need this complete list; it does not describe only local type changes. -/
  unfoldings : Array (ArtaSemantics.Term × ArtaSemantics.Term) := #[]
  /-- Only the recorded changes that actually replaced a source local's type without an
  equation proof. Visible source scopes must not inherit proof-based rewrites. -/
  localTypeUnfoldings : Array (ArtaSemantics.Term × ArtaSemantics.Term) := #[]
  /-- The recorded definitional changes made before entering the cases, in that source scope. -/
  beforeCaseUnfoldings : Array (ArtaSemantics.Term × ArtaSemantics.Term) := #[]

/-- The slots' monad: elaboration, the translator's refusals, and the outcomes so far. -/
abbrev FillM := ExceptT Refusal TermElabM

/-- The stub's answer to an implicit slot. -/
def stubImplicit (s : ImplicitSlot) : FillM s.Value := do
  match ← (RoundTrip.sourceSlots.implicit s : RoundTrip.StubM s.Value).run with
  | .ok v => pure v
  | .error e => throwThe Refusal e

/-- The snapshot an implicit item is read in. -/
def implicitSnapshot? (record : WalkRecord) (s : ImplicitSlot) : Option Snapshot :=
  s.ref?.bind rangeOf? |>.bind (snapshotFor? record · .sentence)

/-- Log an implicit item's outcome, with the form of the sentence it is read in. -/
def logImplicit (record : WalkRecord) (log : IO.Ref ProofSlots) (s : ImplicitSlot)
    (fill : ImplicitFill) : FillM Unit :=
  let form := (implicitSnapshot? record s).map (·.sentence.getKind) |>.getD .anonymous
  log.modify fun p => { p with implicits := p.implicits.push { kind := s.kindName, fill, form } }

/-- The type at which a claim's binding binds each of its names (`ImplicitSlot.binderTypes`), read
in the snapshot `snap`, under one binder for each before it; none for a binding that binds nothing.
-/
def bindingTypes (record : WalkRecord) (snap : Snapshot) (form : Syntax) :
    TermElabM (Except String ArtaSemantics.BinderTypes) := do
  let reading ← readBinding form
  if reading.names.isEmpty then return .ok .none
  lambdaBoundedTelescope reading.statement reading.names.size fun xs _ => ExceptT.run do
    let types ← (List.range xs.size).mapM fun i => ExceptT.mk do
      eraseUnder record snap.lctx (xs.extract 0 i) (← inferType xs[i]!)
    return .each types

/-- What a claim's binding supposes of the names it binds (`ImplicitSlot.hypothesis`), read in the
snapshot `snap`, under one binder for each, in order; none for one that supposes nothing, as
`k ∈ Fin n`, which ranges `k` over the type. -/
def bindingHypothesis (record : WalkRecord) (snap : Snapshot) (form : Syntax) :
    TermElabM (Except String (Option ArtaSemantics.Term)) := do
  let reading ← readBinding form
  unless reading.supposes do return .ok none
  lambdaBoundedTelescope reading.statement reading.names.size fun xs p =>
    return (← eraseUnder record snap.lctx xs p).map some

/-- What a bound `r side` states of the first of the names it binds (`ImplicitSlot.property`),
elaborated in the snapshot `snap`, under one binder. The name a `Let` binds is at the type of the
goal's `∀` it introduces, which is the proof's (`Rule.letSuch` records it), the goal unfolded as the
proof's binder is (`Function.Injective T` to its `∀`); any other at the type the bound gives it
(`boundType`). A bound `∈ T` whose side is a type states nothing: the binding ranges its names
over `T` and introduces no hypothesis, so the property is none. The one exception is a `Let` whose
goal's next premise is membership in `T`'s whole set, which `Let x ∈ T` introduces as `x ∈ T` reads
there, `x ∈ (Set.univ : Set T)`: `∀ x : T` and `∀ x ∈ T` differ only in Lean, so the text says the
same of both. -/
def boundProperty (record : WalkRecord) (snap : Snapshot) (names : List Name)
    (relation side : Syntax) : TermElabM (Except String (Option ArtaSemantics.Term)) := do
  let some first := names.head? | return .error "the bound binds no name"
  let rel := Arta.firstAtom relation
  let introducing := snap.sentence.getKind == ``Arta.letSentence
  if rel == "∈" || rel == "∉" then
    let set ← instantiateMVars (← classically (withSynthesize (elabTerm side none)))
    if let some carrier ← boundCarrier? set then
      let wholeSet := rel == "∈" && introducing &&
        (← Arta.wholeSetPremiseCarrier? snap.goal).any (Expr.equal carrier)
      unless wholeSet do return .ok none
  let goalType? ← if introducing then
      match ← whnf snap.goal with
      | .forallE _ type _ _ => pure (some type)
      | _ => pure none
    else pure none
  let statement (bound : Array Expr) :
      TermElabM (Except String (Option ArtaSemantics.Term)) := do
    let e ← Validate.elabHere (← Arta.relationSyntax rel (mkIdent first) side) (some (mkSort .zero))
    return (← eraseUnder record snap.lctx bound e).map some
  match goalType? with
  | some type => withLocalDeclD first type fun x => statement #[x]
  | none => withBinders snap.goal [{ name := first, domain := .bound relation side }] statement

/-- How the noun phrase of a `Let`'s group `group` reads its names (`Preamble.nounReading`), in
the snapshot's scope. -/
def nounReadingOf (group : Syntax) : TermElabM (Except String Preamble.NounReading) := do
  let some g := Arta.Binders.nounGroup? group | return .error "the group is no noun phrase"
  let .noun constant _ holes := g.domain | return .error "the group is no noun phrase"
  return .ok (← Preamble.nounReading constant holes group)

/-- What a `Let`'s noun phrase says of the first of `names` (`ImplicitSlot.nounProperty`),
elaborated in the snapshot `snap`: the property `C x …` it supposes of the name, under one binder
at the type of the goal's `∀` the `Let` introduces, which is the proof's (`Rule.letSuch` records
it), as `boundProperty` reads a bound's; none where the phrase gives its names a type. -/
def nounProperty (record : WalkRecord) (snap : Snapshot) (names : List Name) (group : Syntax) :
    TermElabM (Except String (Option ArtaSemantics.Term)) := do
  let some first := names.head? | return .error "the noun phrase binds no name"
  match ← nounReadingOf group with
  | .error why => return .error why
  | .ok (.unconstrained _) | .ok (.former _) => return .ok none
  | .ok (.supposed property) =>
    let .forallE _ type _ _ ← whnf snap.goal | return .error s!"the goal binds nothing for {first}"
    withLocalDeclD first type fun x => do
      let e ← Validate.elabHere (property (mkIdent first)) (some (mkSort .zero))
      return (← eraseUnder record snap.lctx #[x] e).map some

/-- The type a `Let`'s noun phrase gives its names (`ImplicitSlot.nounType`), elaborated in the
snapshot `snap`: a class every type satisfies, its universe, or a type former's type, `C …`; none
where the phrase supposes something of each name instead. -/
def nounType (record : WalkRecord) (snap : Snapshot) (group : Syntax) :
    TermElabM (Except String (Option ArtaSemantics.Term)) := do
  match ← nounReadingOf group with
  | .error why => return .error why
  | .ok (.supposed _) => return .ok none
  | .ok (.unconstrained type) | .ok (.former type) =>
    let e ← instantiateMVars (← classically (withSynthesize (elabType type)))
    return (← eraseUnder record snap.lctx #[] e).map some

/-- A bound's set as a type, `↥S`, as the walk compares a binding with no hypothesis
(`Validate.compareTypeText`); none if the side is a term with no reading as a type, as a list
`l` in `Let x ∈ l`, whose binding always introduces a hypothesis. -/
def boundAsType (record : WalkRecord) (snap : Snapshot) (side : Syntax) :
    TermElabM (Except String (Option ArtaSemantics.Term)) := do
  -- Read the domain as a term before asking whether it is a type. Elaborating a collection
  -- against Sort can deprive its tuple literals of their expected element type and leave
  -- deferred errors even if the later fallback succeeds. Use the same term elaboration as
  -- the membership's value slot, then Lean's own type/coercion check (`elabType`'s last step).
  let domain ← Validate.elabHere side none
  let saved ← saveState
  try
    let type ← instantiateMVars (← classically (withSynthesize (withoutErrToSorry
      (ensureType domain))))
    return (← eraseUnder record snap.lctx #[] type).map some
  catch error =>
    Unanswered.rethrow error
    saved.restore
    -- The domain elaborated successfully, but has no reading as a type.
    return .ok none

/-- A case's pattern as the walk resolved it (`Validate.ResolvedCase`), the patterns `stx` of a
`Case` (`Arta.casePatternsNode`) or a selected named group pattern: the constructor of the branch it names and the names it gives
the branch's binders; for a case of a disjunction, the proposition the source writes, elaborated
in the recorded scope. The proof decides which kind of pattern this is, never its formula. -/
def resolvedPattern? (record : WalkRecord) (stx : Syntax) :
    TermElabM (Except String CasePattern) := do
  let some range := rangeOf? stx | return .error "the pattern has no position"
  let some c := record.cases.find? fun c => rangeOf? c.pattern == some range
    | return .error "the walk matched the case to no branch of the proof"
  match c.disjunct? with
  | some _ =>
    withWalkScope c.lctx c.localInstances c.sectionFVars do
      try
        let written := if c.sentence.getKind == ``Arta.caseSentence then c.pattern[0] else c.pattern
        let p ← Validate.elabHere written (some (mkSort .zero))
        return (← eraseUnder record c.lctx #[] p).map .premise
      catch e =>
        Unanswered.rethrow e
        return .error (← e.toMessageData.toString)
  | none => return .ok (.constructor c.constructor c.names.toList)

/-- A mixed choice's independently elaborated source supplies each witness's type, with the
earlier witnesses abstracted in the same order as `Binders.types.each`. -/
partial def sourceWitnessType (record : WalkRecord) (snap : Snapshot) (existence : Expr)
    (index : Nat) (bound : Array Expr := #[]) :
    TermElabM (Except String ArtaSemantics.Term) := do
  let some (domain, property) := (← whnf existence).app2? ``Exists
    | return .error "the source choice has fewer witnesses than its binding"
  if index == 0 then return ← eraseUnder record snap.lctx bound domain
  withLocalDeclD `witness domain fun x =>
    sourceWitnessType record snap (property.beta #[x]) (index - 1) (bound.push x)

/-- What the source leaves implicit at `s`, read at `snap`, one of the readings of its sentence; or why
it cannot be read there. What a reason cites, an operation's declaration and a case's pattern are read
by themselves (`implicitFor`). -/
def implicitIn (record : WalkRecord) (snap : Snapshot) (s : ImplicitSlot) :
    TermElabM (Except String s.Value) :=
  withSnapshot snap do
    try item s
    catch ex =>
      Unanswered.rethrow ex
      return .error (← ex.toMessageData.toString)
where
  item : (s : ImplicitSlot) → TermElabM (Except String s.Value)
  | .cited _ | .operation _ | .pattern _ => return .error "it is read by itself"
  | .goal _ => eraseUnder record snap.lctx #[] snap.goal
  | .negatedGoal _ => do
    -- `Suppose not` introduces P when the goal is ¬ P; otherwise it introduces ¬ G.
    -- Derive that assumption from the source goal, as `supposeContrary` does, not
    -- from the proposed skeleton's hypothesis.
    let goal ← whnfR snap.goal
    let hypothesis := if goal.isAppOf ``Not then goal.appArg! else mkNot snap.goal
    eraseUnder record snap.lctx #[] hypothesis
  | .binderNames p => return .ok (boundNames (← readBinding p))
  | .binderTypes form => bindingTypes record snap form
  | .hypothesis form after => return (← bindingHypothesis record snap form).map (·.map (raiseLoose after 0))
  | .condition c _ => do
    -- The condition the label names, of those the walk's scope has there (`Conditions`).
    let some conditions := snap.conditions? | return .error "the text names no conditions here"
    let some p := conditions[c.toNat - 'a'.toNat]?
      | return .error s!"there is no condition ({c})"
    eraseUnder record snap.lctx #[] p
  | .equivalence ls _ => do
    -- That the conditions are equivalent, as `Conditions.labelStatement` states it: `↔` of two,
    -- `Arta.Equivalent` of more.
    let some conditions := snap.conditions? | return .error "the text names no conditions here"
    let some props := ls.mapM (conditions[·.toNat - 'a'.toNat]?)
      | return .error "a label names no condition"
    let e ← match props with
      | [p, q] => mkAppM ``Iff #[p, q]
      | _ => pure (mkApp (mkConst ``Arta.Equivalent) (← mkListLit (mkSort .zero) props))
    eraseUnder record snap.lctx #[] e
  | .property names r side => boundProperty record snap names r side
  | .asType side => boundAsType record snap side
  | .nounProperty names group => nounProperty record snap names group
  | .nounType group => nounType record snap group
  | .choiceType side => do
    if ← Arta.elaboratesToType side then boundAsType record snap side else return .ok none
  | .witnessType witnesses property index => do
    sourceWitnessType record snap (← Arta.elabWitnessClaim witnesses ⟨property⟩ none) index
  | .eachDefinitionType source => do
    eraseUnder record snap.lctx #[] (← Arta.eachDefinition source).2.1
  | .generalizedType x => do
    eraseUnder record snap.lctx #[] (← Arta.generalizedVariableType x)
  | .generalizedProperty binding => do
    match ← Arta.generalizedDomainProperty binding with
    | none => return .ok none
    | some p => return (← eraseUnder record snap.lctx #[] p).map some
  | .eachPointwise source => do eraseUnder record snap.lctx #[] (← Arta.eachPointwise source)
  | .sizeOf x => do
    -- `sizeOf x`, the measure of `We use induction on the size of x`.
    eraseUnder record snap.lctx #[] (← Validate.elabHere (← `(sizeOf $(⟨x⟩))) none)
  | .uniqueType source => do
    eraseUnder record snap.lctx #[] (← Arta.uniqueDefinitionSpecification source).1
  | .uniquePredicate source => do
    let (_, y, _, _) := Arta.propertyDefinitionParts (← getEnv) source
    let (type, spec) ← Arta.uniqueDefinitionSpecification source
    withLocalDeclD y.getId type fun value =>
      eraseUnder record snap.lctx #[value] (mkApp spec value).headBeta
  | .namedPremise descriptor => do
    if descriptor.isOfKind ``Arta.ProofParts.heading then
      return ← eraseUnder record snap.lctx #[] snap.goal
    let entries := Arta.PremiseNames.declarations (← getEnv) (Arta.atomsOf descriptor)
    let some premise ← Arta.PremiseNames.remainingPremise? entries snap.goal
      | return .error "no declared introduction rule identifies this missing premise"
    eraseUnder record snap.lctx #[] premise

/-- An implicit item, from the snapshot of its sentence where the context decides it; otherwise as
the stub gives it, logged as deferred. -/
def implicitFor (record : WalkRecord) (log : IO.Ref ProofSlots) :
    (s : ImplicitSlot) → FillM s.Value
  | .operation op => do
    let some range := rangeOf? op | throwError "the operation has no source position"
    let some snap := snapshotFor? record range .sentence
      | throwError "the operation has no source context"
    let name ← (withWalkScope snap.lctx snap.localInstances snap.sectionFVars do
      return (← Arta.derive op).operationName : TermElabM Name)
    logImplicit record log (.operation op) .filled
    return name
  | .cited r => do
    logImplicit record log (.cited r) .filled
    if r.isIdent then
      if let some snap := implicitSnapshot? record (.cited r) then
        if let some localDecl := snap.lctx.findFromUserName? (identName r) then
          return localDecl.userName.eraseMacroScopes
        -- A word that names nothing, but labels an axiom of a structure an instance there has,
        -- `By commutativity`: its projection, as the elaborator resolves it
        -- (`Numbering.labelCitation?`).
        if (← resolveGlobalName (identName r)).isEmpty then
          if let .str .anonymous w := identName r then
            let axiom? ← (withSnapshot snap do
              try Numbering.axiomCited? r [w] catch _ => pure none : TermElabM _)
            if let some proj := axiom? then return proj
    stubImplicit (.cited r)
  | .pattern p => do
    match ← resolvedPattern? record p with
    | .ok pattern => logImplicit record log (.pattern p) .filled; return pattern
    | .error why =>
      logImplicit record log (.pattern p) (.deferred why)
      stubImplicit (.pattern p)
  | s => do
    let found ← match implicitSnapshot? record s with
      | some snap => implicitIn record snap s
      | none => pure (.error "the walk read no sentence that contains it")
    match found with
    | .ok value => logImplicit record log s .filled; return value
    | .error why => logImplicit record log s (.deferred why); stubImplicit s

/-- The slots that fill each formula from `record`, logging each outcome in `log`. The implicit
items the context decides are given from the snapshot; the others as the stub gives them, logged
as deferred. -/
def fillingSlots (record : WalkRecord) (log : IO.Ref ProofSlots) : Slots FillM where
  «elab» slot := do
    let outcome ← (fill record (← log.get).formulas slot : TermElabM SlotOutcome)
    let form := (rangeOf? slot.stx).bind (snapshotFor? record · slot.point)
      |>.map (·.sentence.getKind) |>.getD .anonymous
    log.modify fun p => { p with formulas := p.formulas.push { outcome with form } }
    match outcome.fill with
    | .reused t | .elaborated t => return t
    | .byPosition =>
      let k := (← log.get).justifications
      log.modify fun p => { p with justifications := k + 1 }
      return Search.justificationPlaceholder k
    | .unfilled _ => placeholder slot.stx
  implicit s := do
    let value ← implicitFor record log s
    -- The item just logged is this one; what it was given, for reports.
    let shown := s.render value
    log.modify fun p =>
      { p with implicits := p.implicits.modify (p.implicits.size - 1) ({ · with shown }) }
    return value

/-- What the walk of `block` finds, a proof by `value` of `type`, which `statement` writes, and what it records for
`proofSlots`. -/
def walk (statement : Validate.StatementSource) (block : Syntax) (type value : Expr) (sections : Array (Name × Name)) :
    TermElabM (Validate.Found × WalkRecord) := do
  let record ← IO.mkRef ({} : WalkRecord)
  -- The walk within a budget of its own, as `check` runs it, whatever ran before it.
  let found ← withCurrHeartbeats <| Validate.validate statement block type value sections (some record)
  return (found, ← record.get)

/-- Translate `block`, the proof of `name`, with each slot filled from what its walk `found` and recorded (`walk`). A walk
that stopped has not recorded all, so what stopped it is thrown. -/
def proofSlots (name : Name) (block : Syntax) (found : Validate.Found) (walked : WalkRecord) :
    TermElabM ProofSlots := do
  if let some stop := found.stop? then throw stop
  let mismatches := found.mismatches
  let unfoldings ← walked.unfoldings.filterMapM fun u => do
    match ← eraseUnder walked u.lctx #[] u.before, ← eraseUnder walked u.lctx #[] u.after with
    | .ok before, .ok after => return some ((before, after), u.beforeCases, u.replacesLocalType)
    | _, _ => return none
  let beforeCaseUnfoldings := unfoldings.filterMap fun (pair, beforeCases, _) =>
    if beforeCases then some pair else none
  let localTypeUnfoldings := unfoldings.filterMap fun (pair, _, replacesLocalType) =>
    if replacesLocalType then some pair else none
  let unfoldings := unfoldings.map Prod.fst
  let policyFailures ← (mismatches.filter (·.policy)).mapM (·.message.toString)
  let log ← IO.mkRef ({
    name, walked, mismatches := mismatches.size, policyFailures,
    unfoldings, localTypeUnfoldings, beforeCaseUnfoldings } : ProofSlots)
  let sentences := Arta.Certify.blockSentences block
  -- The filling elaborates each formula again, within a budget of its own, as the walk had.
  match ← withCurrHeartbeats (Core.textWithDefinitions sentences (fillingSlots walked log)).run with
  | .ok (text, definitions) =>
    return { ← log.get with text? := some text, definitionCitations := definitions }
  | .error e => return { ← log.get with refused? := some e.why }

open Command in
/-- The slots of the proofs of the theorems `cmd` declares, as `Validate.validateCommand` finds
them, in their scope. -/
partial def slotsCommand (cmd : Syntax) : CommandElabM (Array ProofSlots) := do
  if cmd.getKind == ``Lean.Parser.Command.in then
    elabCommand (← `(command| section))
    try
      elabCommand cmd[0]
      return ← slotsCommand cmd[2]
    finally
      elabCommand (← `(command| end))
  let blocks := Validate.theoremBlocksIn (← getEnv) cmd
  unless blocks.isEmpty do
    return ← blocks.foldlM (init := #[]) fun reports (id, block) => do
      return reports ++ (← theoremSlots id (Validate.statementSource (← getEnv) cmd id) block)
  cmd.getArgs.foldlM (init := #[]) fun acc arg => return acc ++ (← slotsCommand arg)
where
  /-- The slots of the theorem named `id`, which `statement` writes, and whose proof is `block`, if it has
  a ArtaReader proof. -/
  theoremSlots (id : Syntax) (statement : Validate.StatementSource) (block : Syntax) :
      CommandElabM (Array ProofSlots) := do
    let some name ← Validate.declarationName? id
      | return #[]
    let some (.thmInfo info) := (← getEnv).find? name | return #[]
    unless Validate.builtFromRules (.thmInfo info) do return #[]
    let scope ← getScope
    let report ← runTermElabM fun xs => do
      let sections ← (scope.varUIds.zip xs).mapM fun (uid, x) =>
        return (uid, (← x.fvarId!.getUserName).eraseMacroScopes)
      -- One theorem's exception is its own verdict, as `check` reports it at its command.
      tryCatchRuntimeEx
        (do let (found, walked) ← walk statement block info.type info.value sections
            proofSlots name block found walked)
        fun e => return { name, failed? := some (← e.toMessageData.toString) }
    return #[report]

/-! ## Reports -/

/-- A slot's outcome on one line: a formula filled, with the term it was filled with. -/
def SlotOutcome.line (o : SlotOutcome) : CoreM String := do
  let text ← RoundTrip.quoted o.slot.stx
  return match o.fill, o.stable? with
    | .reused _, some false | .elaborated _, some false =>
      s!"unstable {text} as {oneLineText o.shown}: {o.difference?.getD ""}"
    | .unfilled why, _ => s!"unfilled {text}: {oneLineText why}"
    | .byPosition, _ => s!"by position {text}"
    | _, _ => s!"filled {text} as {oneLineText o.shown}"

/-- The counts of a proof's slots, on one line. -/
def ProofSlots.summary (p : ProofSlots) : String :=
  let count (f : SlotOutcome → Bool) := (p.formulas.filter f).size
  let reused := count fun o => o.fill matches .reused _
  let elaborated := count fun o => o.fill matches .elaborated _
  let positional := count fun o => o.fill matches .byPosition
  let unfilled := count fun o => o.fill matches .unfilled _
  let unstable := count fun o => o.stable? == some false
  let implicitFilled := (p.implicits.filter (·.fill matches .filled)).size
  let refused := match p.refused?, p.failed? with
    | some why, _ => s!"; refused: {oneLineText why}"
    | none, some why => s!"; failed: {oneLineText why}"
    | none, none => ""
  s!"{p.name}: {p.formulas.size} formulas: {reused} reused, {elaborated} elaborated, \
    {positional} by position, {unfilled} unfilled, {unstable} unstable; {p.implicits.size} implicit: \
    {implicitFilled} filled, {p.implicits.size - implicitFilled} deferred; \
    {p.mismatches} mismatches{refused}"

/-- Whether every slot of the proof is filled (the gate of step 5.3): the translator read it and
nothing threw, each formula is filled and stable, and each implicit item is given from the walk. -/
def ProofSlots.complete (p : ProofSlots) : Bool :=
  p.refused?.isNone && p.failed?.isNone &&
    p.formulas.all (fun o => !(o.fill matches .unfilled _) && o.stable? != some false) &&
    p.implicits.all (·.fill matches .filled)

/-- A sentence form as a report names it: its kind, without the `Arta.` prefix. -/
def formName (form : Name) : String :=
  if form.isAnonymous then "(no sentence)" else (form.replacePrefix `Arta .anonymous).toString

/-- The proof's slots that are not filled, one line each, with the form each is read in; and,
`renamed`, each formula stable only up to binder names, with where its elaborations differ. -/
def ProofSlots.problemLines (p : ProofSlots) : CoreM (List String) := do
  let formulas ← p.formulas.toList.filterMapM fun o => do
    if (o.fill matches .unfilled _) || o.stable? == some false then
      return some s!"{← o.line} [{formName o.form}]"
    if o.stable? == some true then
      if let some d := o.difference? then
        return some s!"renamed {← RoundTrip.quoted o.slot.stx}: {d} [{formName o.form}]"
    return none
  let implicits := p.implicits.toList.filterMap fun i => match i.fill with
    | .deferred why => some s!"deferred {i.kind}: {oneLineText why} [{formName i.form}]"
    | .filled => none
  return formulas ++ implicits

/-- What a form's slots came to, over the proofs of a report: formulas (justifications, which
enter by position, not counted), unfilled, unstable; implicit items, deferred. -/
structure FormCounts where
  formulas : Nat := 0
  unfilled : Nat := 0
  unstable : Nat := 0
  implicits : Nat := 0
  deferred : Nat := 0

instance : Add FormCounts where
  add a b :=
    { formulas := a.formulas + b.formulas, unfilled := a.unfilled + b.unfilled,
      unstable := a.unstable + b.unstable, implicits := a.implicits + b.implicits,
      deferred := a.deferred + b.deferred }

/-- The counts of each form's slots over `reports`, by form name. -/
def formCounts (reports : Array ProofSlots) : Array (String × FormCounts) :=
  let count (b : Bool) : Nat := if b then 1 else 0
  let table : Std.HashMap String FormCounts := reports.foldl (init := {}) fun table p =>
    let table := p.formulas.foldl (init := table) fun table o =>
      if o.fill matches .byPosition then table else
        table.alter (formName o.form) fun c? =>
          let c := c?.getD {}
          some { c with
            formulas := c.formulas + 1
            unfilled := c.unfilled + count (o.fill matches .unfilled _)
            unstable := c.unstable + count (o.stable? == some false) }
    p.implicits.foldl (init := table) fun table i =>
      table.alter (formName i.form) fun c? =>
        let c := c?.getD {}
        some { c with
          implicits := c.implicits + 1
          deferred := c.deferred + count (i.fill matches .deferred _) }
  table.toArray.qsort (·.1 < ·.1)

/-- A form's counts on one line. -/
def FormCounts.line (form : String) (c : FormCounts) : String :=
  s!"{form}: {c.formulas} formulas, {c.unfilled} unfilled, {c.unstable} unstable; \
    {c.implicits} implicit, {c.deferred} deferred"

/-- `#certify_slots cmd`: elaborate the command, then fill each of its proofs' slots, and report
each slot, and the counts. -/
syntax (name := certifySlotsCommand) "#certify_slots " command : command

@[command_elab certifySlotsCommand] def elabCertifySlots : Command.CommandElab := fun stx => do
  Command.elabCommand stx[1]
  let reports ← slotsCommand stx[1]
  let lines ← Command.liftCoreM <| reports.toList.flatMapM fun r => do
    let slots ← r.formulas.toList.mapM (·.line)
    let implicits := r.implicits.toList.map fun i => match i.fill with
      | .filled => s!"{i.kind} as {oneLineText i.shown}"
      | .deferred why => s!"deferred {i.kind}: {oneLineText why}"
    return r.summary :: (slots ++ implicits).map ("  " ++ ·)
  logInfo (String.intercalate "\n" lines)

end Arta.Certify.Slots
