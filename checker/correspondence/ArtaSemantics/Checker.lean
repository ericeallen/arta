import ArtaSemantics.Certificate
import ArtaSemantics.PrinterInjective

/-!
# The checker

A total function that decides, from a certificate, that a text corresponds to a proof
(`ArtaSemantics.Corr`), returning the trusted claims it cannot decide rather than deciding
them. `ArtaSemantics.Soundness`
proves it sound: if it accepts, and the claims it returns hold, the text corresponds.

The checker walks the certificate's derivation. At each step it reads the row the derivation
names: it matches the text and the proof against the row's shape, computes what the row computes
(`linkStep`, `underClaim`, `chooseRest`, the cases each item takes), checks the row's premises,
and builds the `Step` the row yields. Then it checks what `Corr.step` asserts of every step:
each statement's comparison, returned as a claim, in the context the statement is read in, unless
the two are the same term; each
obligation's discharge, a block by a derivation of its own; each obligation's reasons; the uses;
and each continuation, by a derivation of its own. A premise on a trusted judgment becomes a
claim, made in the context the relation reads the premise in; every other premise is decided.

It reads every row of `Matches`, and every item of every row. Where the relation leaves a choice
open, the certificate makes it: where a text divides between the parts of its proof (`Take t` for
a unique existential, an equivalence by its directions, parts, aims before parts or a claim), and
which case each pattern of `In the cases p and q` takes.
-/

namespace ArtaSemantics.Checker

open ArtaSemantics

/-! ## Checks -/

/-- The outcome of checking a premise: refused (`none`), or accepted on the trusted claims
listed. -/
abbrev Check := Option (List TrustedClaim)

/-- Accepted, on no claims. -/
def pass : Check := some []

/-- Accepted, on the one claim `c`. -/
def trust (c : TrustedClaim) : Check := some [c]

/-- Accepted on the claim that `a` and `b` are definitionally equal in `Γ`, or on no claim if
they are the same term: the kernel's equality is reflexive (`Judgments.conv_refl`). -/
def convClaim (Γ : Context) (a b : Term) : Check := if a = b then pass else trust (.conv Γ a b)

/-- A comparison whose presentation must hold without exceeding its explicit cap. -/
def convClaimWithin (cap : Transparency) (Γ : Context) (a b : Term) : Check :=
  if a = b then pass else trust (.convWithin cap Γ a b)

/-- Accepted if `p` holds, which is decided. -/
def require (p : Prop) [Decidable p] : Check := if p then pass else none

/-- Both checks accepted, on the claims of each. -/
def both : Check → Check → Check
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- The check `f x` of each element `x` of a list accepted, on all their claims. -/
def all {α : Type} (f : α → Check) : List α → Check
  | [] => pass
  | x :: xs => both (f x) (all f xs)

/-- What a row's check yields: none, if the text and the proof are not of the row's shape; or the
step the row yields, and the check of the row's premises. -/
abbrev RowCheck := Option (Step × Check)

/-! ## Names and references -/

/-- What `x` denotes (`Denotes`): the latest entry of the context of that name, unless erased, or
else a constant of the signature; `this`, the latest fact (`thisFact?`). -/
def denotes? (sig : Signature) (Γ : Context) (x : Lean.Name) : Option Ref :=
  if x = `this then Γ.thisFact?.map (.fvar ·.id) else
  match Γ.find? (·.name == x) with
  | some e => if e.kind = .gone then none else some (.fvar e.id)
  | none => if x ∈ sig then some (.const x) else none

/-! ## Reasons -/

/-- Whether the proof uses the latest fact of `Γ`, what `This implies` speaks of. -/
def latestFactUsed (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) : Bool :=
  match Γ.latestFact? with
  | some e => proof.usesCited aux Γ (.fvar e.id)
  | none => false

/-- Whether the proof uses the latest equation of `Γ`, what `The equation above implies` speaks
of. -/
def latestEquationUsed (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) : Bool :=
  match Γ.latestEquation? with
  | some e => proof.usesCited aux Γ (.fvar e.id)
  | none => false

/-- The check that a claim holds by definition (`ByDefinition`), by the rules `why` names: each
comparison of sides, or of a fact with the claim, a trusted claim. -/
def byDefinitionCheck (Γ : Context) (claim : Term) : ByDefinitionWitness → Check
  | .fact i =>
    match Γ[i]? with
    | some e => both (require (e.kind = .fact)) (convClaim Γ e.type claim)
    | none => none
  | .truth => convClaim Γ claim (.ref (.const `True))
  | .equation =>
    match claim with
    | .app (.app (.app (.ref (.const `Eq)) _) a) b => convClaim Γ a b
    | _ => none
  | .equivalence =>
    match claim with
    | .app (.app (.ref (.const `Iff)) a) b => convClaim Γ a b
    | _ => none
  | .conjunction left right =>
    match claim with
    | .app (.app (.ref (.const `And)) a) b =>
      both (byDefinitionCheck Γ a left) (byDefinitionCheck Γ b right)
    | _ => none
  | .everyValue body =>
    match claim with
    | .pi _ τ inner =>
      byDefinitionCheck (Γ.bound .anonymous τ) (inner.instantiate (.ref (.fvar Γ.next))) body
    | _ => none
  | .underHypothesis body =>
    match claim with
    | .pi _ τ inner =>
      both (trust (.isProp Γ τ))
        (byDefinitionCheck (Γ.fact .anonymous τ) (inner.instantiate (.ref (.fvar Γ.next))) body)
    | _ => none

/-- The check that the latest fact of the argument restates the claim (`That is`), as it stands
or, for an equation, the other way round, as the witness says, compared where the claim is,
`Γ`. -/
def restatementCheck (Γ argument : Context) (claim : Term) : ReasonWitness → Check
  | .restatement false =>
    match argument.latestFact? with
    | some e => convClaim Γ e.type claim
    | none => none
  | .restatement true =>
    match argument.latestFact? with
    | some e =>
      match e.type with
      | .app (.app (.app (.ref (.const `Eq)) α) a) b => convClaim Γ (.eq α b a) claim
      | _ => none
    | none => none
  | _ => none

/-- The check that a proof uses what a citation names (`ReasonHolds`, `.cited`). -/
def citedCheck (sig : Signature) (aux : Auxiliaries)
    (Γ : Context) (proof : Skeleton) (cited : Cited)
    (group : Option InductionGroup := none) : Check := match cited with
  | .result name =>
    match denotes? sig Γ name with
    | some r => require (proof.usesCited aux Γ r = true)
    | none => none
  | .inductionHypotheses none => require (inductionHypothesesUsed aux Γ proof group = true)
  | .inductionHypotheses (some field) =>
    require (∃ e ∈ Γ, e.induction = true ∧ e.name = motiveHypothesisName field ∧
      proof.uses aux (.fvar e.id) = true)
  | .definitionOf names =>
    all (fun x =>
      match definitionCited? sig Γ x with
      | some r => require (proof.usesDefinition aux r = true)
      | none => none) names
  | .term t => require (proof.usesCitedTerm aux Γ t = true)

/-- The check that `p` proves `φ` as a fact of `Γ` proves it, or a conjunct of one
(`KnownProof`): each statement's comparison a trusted claim. -/
def knownProofCheck (Γ : Context) : Term → Term → Check
  | .ref (.fvar k), φ =>
    match Γ.find? (·.id == k) with
    | some e => both (require (e.kind = .fact)) (convClaim Γ e.type φ)
    | none => none
  | .app (.app (.app (.ref (.const `And.left)) a) b) q, φ =>
    both (knownProofCheck Γ q (.and a b)) (convClaim Γ a φ)
  | .app (.app (.app (.ref (.const `And.right)) a) b) q, φ =>
    both (knownProofCheck Γ q (.and a b)) (convClaim Γ b φ)
  | _, _ => none


/-- The check of what a reason asserts of an obligation (`ReasonHolds`): decided, but for
`Clearly`, an evident claim, and the comparisons of `Recall`, `That is`, and `By definition`,
whose witnesses say what is compared. -/
def reasonCheck (sig : Signature) (aux : Auxiliaries)
    (Γ argument : Context) (claim : Term) (proof : Skeleton) (cites : Bool)
    (reason : Reason) (witness : ReasonWitness) (group : Option InductionGroup := none) : Check :=
  match reason, witness with
  | .word .note, _ => pass
  | .word .consequence, _ => require (∃ e ∈ argument.recent, proof.uses aux (.fvar e.id) = true)
  | .word (.latest false), _ =>
    both (require (latestFactUsed aux argument proof = true))
      (require (∀ x ∈ argument.definedSince, (claim.refs.contains (.fvar x)) = true))
  | .word (.latest true), _ => require (latestEquationUsed aux Γ proof = true)
  | .word .clearly, _ => trust (.evident Γ claim)
  | .word .recall, w =>
    if cites then pass
    else
      match w with
      | .recall i =>
        match Γ[i]? with
        | some e => both (require (e.isFact = true)) (convClaim Γ e.type claim)
        | none => none
      | _ => none
  | .word .restatement, w =>
    both (restatementCheck Γ argument claim w)
      (require (∀ x ∈ argument.definedSince, (claim.refs.contains (.fvar x)) = true))
  | .word .definition, w =>
    match w with
    | .definition why => byDefinitionCheck Γ claim why
    | _ => none
  | .word .induction, _ =>
    require (∃ e ∈ Γ, e.induction = true ∧ proof.uses aux (.fvar e.id) = true)
  | .cited xs, _ => all (citedCheck sig aux (group := group) Γ proof) xs
  | .fact p, w =>
    match w with
    | .fact i k =>
      match Γ[i]? with
      | some e =>
        match e.type.parts[k]? with
        | some part =>
          both (require (e.isFact = true ∧ proof.uses aux (.fvar e.id) = true))
            (convClaim Γ part p)
        | none => none
      | none => none
    | .factProjection value =>
      both (knownProofCheck Γ value p) (require (proof.usesExpandedValue aux Γ value = true))
    | _ => none
  | .derived .., _ | .unfolding .., _ | .extensionality, _ => pass

/-- The check of each reason of `rs`, the witnesses in order, a missing one read as `none`. -/
def reasonsCheck (sig : Signature) (aux : Auxiliaries)
    (Γ argument : Context) (claim : Term) (proof : Skeleton) (cites : Bool)
    (rs : List Reason) (ws : List ReasonWitness) (group : Option InductionGroup := none) : Check :=
  match rs, ws with
  | [], _ => pass
  | r :: rs, ws =>
    both (reasonCheck sig aux (group := group) Γ argument claim proof cites r (ws.headD .none))
      (reasonsCheck sig aux (group := group) Γ argument claim proof cites rs ws.tail)

/-! ## Premises of the rows -/

/-- The check of `Clearly` before a chain: each link evident, if the sentence says `Clearly`. -/
def clearlyCheck (Γ : Context) (reasons : List Reason) (leaves : List (Term × Skeleton)) :
    Check :=
  if Reason.word .clearly ∈ reasons then all (fun leaf => trust (.evident Γ leaf.1)) leaves
  else pass

/-- The check that a binding states what `Rule.let` introduces (`BindsAlone`). -/
def bindsAloneCheck (Γ : Context) (xs : Binders) (type : Term) : Check :=
  match xs.typeAt 0, xs.asType? with
  | some τ, _ => both (convClaim Γ τ type) (require (xs.property? = none))
  | none, some σ => convClaim Γ σ type
  | none, none => require (xs.property? = xs.supposition?)

/-- The check that a binding states what `Rule.letSuch` introduces (`BindsWith`). -/
def bindsWithCheck (Γ : Context) (x : Lean.Name) (xs : Binders) (type property : Term) : Check :=
  both (require (xs.supposition? = none)) <| both
    (match xs.typeAt 0 with
      | some τ => convClaim Γ τ type
      | none => pass)
    (match xs.property? with
      | some p => convClaim (Γ.bound x type) (p.instantiate (.ref (.fvar Γ.next))) property
      | none => none)


/-- The check that the reason of `Because p` is known, as the witness says. -/
def knownCheck (Γ : Context) (p : Term) : Known → Check
  | .fact i k =>
    match Γ[i]? with
    | some e =>
      match e.type.parts[k]? with
      | some part => both (require (e.isFact = true)) (convClaim Γ part p)
      | none => none
    | none => none
  | .projected proof => knownProofCheck Γ proof p
  | .given => trust (.given Γ p)
  | .evident => trust (.evident Γ p)

/-- The facts an operation operates on (`OperatedOn`), by their proofs: each named one as it
denotes, each written as a term that term, each `none` the next of the latest equations. -/
def operatedOn (sig : Signature) (Γ : Context) :
    List (Option Cited) → List Entry → Option (List Term)
  | [], [] => some []
  | some (.result x) :: on, latest =>
    match denotes? sig Γ x, operatedOn sig Γ on latest with
    | some r, some sources => some (.ref r :: sources)
    | _, _ => none
  | some (.term t) :: on, latest => (operatedOn sig Γ on latest).map (t :: ·)
  | none :: on, e :: latest => (operatedOn sig Γ on latest).map (.ref (.fvar e.id) :: ·)
  | _, _ => none

/-- The check of the eliminator a split applies (`EliminatorFor`): the type's own, a trusted
claim; or the principle the text cites, which must denote. -/
def eliminatorCheck (sig : Signature) (Γ : Context) (target : Term) (induction : Bool) :
    Option Cited → Lean.Name → Check
  | none, e => trust (.eliminator Γ target induction e)
  | some (.result p), e => require (e = p ∧ denotes? sig Γ p = some (.const p))
  | some _, _ => none

/-- What a split may generalize is decided: every quantifier in `Generalizes` ranges over a list. -/
instance (Γ : Context) (on target : Term) (named : List Lean.Name) (erased : List Nat) :
    Decidable (Generalizes Γ on target named erased) := by
  unfold Generalizes
  exact @instDecidableAnd _ _ inferInstance inferInstance

/-- Whether an unfolding is to be made in the hypothesis named `name` (`AtPlace`). -/
def atPlace : Option (List (Option Lean.Name)) → Lean.Name → Bool
  | none, _ => true
  | some ps, name => decide (some name ∈ ps)

/-- Whether the definitions `names` are where `Unfolding … in places?` says (`MentionsAt`). -/
def mentionsAt (Γ : Context) (G : Term) (names : List Lean.Name) :
    Option (List (Option Lean.Name)) → Bool
  | none =>
    decide ((∃ e ∈ Γ, e.kind ≠ .gone ∧ e.kind ≠ .definition ∧
        e.type.mentionsAny Γ names = true) ∨ G.mentionsAny Γ names = true)
  | some ps => ps.all fun
    | some h =>
      match Γ.find? (·.name == h) with
      | some e => decide (e.kind ≠ .gone ∧ e.type.mentionsAny Γ names = true)
      | none => false
    | none => G.mentionsAny Γ names

/-- The check that `Γ'` is `Γ` with the definitions `names` unfolded where `places?` says
(`UnfoldsIn`): each entry kept, or restated at a place named, its unfolding a trusted claim. -/
def unfoldsInCheck (names : List Lean.Name) (places? : Option (List (Option Lean.Name)))
    (Γ Γ' : Context) : Check :=
  both (require (Γ'.length = Γ.length))
    (all (fun p =>
      if p.2 = p.1 then pass
      else
        both (require (p.2 = { p.1 with type := p.2.type } ∧ atPlace places? p.1.name = true))
          (trust (.unfolds Γ names p.1.type p.2.type))) (Γ.zip Γ'))

/-- How a case analysis's cases are read (`CaseUnfolding`): as the branches give them, or with an
unfolding left to each case made in it. -/
inductive CaseView where
  /-- As the branch gives it. -/
  | asGiven
  /-- With the definitions `names` unfolded where `places?` says. -/
  | unfolded (names : List Lean.Name) (places? : Option (List (Option Lean.Name)))

/-- The relation between a case's context as the branch gives it and as it is read. -/
def CaseView.Rel (J : Judgments) : CaseView → Context → Context → Prop
  | .asGiven => (· = ·)
  | .unfolded names places? => UnfoldsIn J names places?

/-- A case's context as it is read, from the context the branch gives and, for an unfolding left
to each case, the one the certificate gives (`unfolded?`), with the check that they are related. -/
def viewContext (view : CaseView) (Γ : Context) (unfolded? : Option Context) :
    Option (Context × Check) :=
  match view, unfolded? with
  | .asGiven, _ => some (Γ, pass)
  | .unfolded names places?, some Γ' => some (Γ', unfoldsInCheck names places? Γ Γ')
  | .unfolded _ _, none => none

/-- The split a case analysis's proof applies, of kind `kind`, and how its cases are read
(`CaseUnfolding`): with no reason, the split itself; with `Unfolding … ,`, the split under a mark
of the unfolding that changes nothing, the unfolding left to each case, at the goal the mark
records, the goal in force up to the kernel's equality. -/
def caseUnfolding (Γ : Context) (G : Term) (kind : SplitKind) :
    List Reason → Skeleton →
      Option (Lean.Name × Term × SplitBindings × List Branch × CaseView × Check)
  | [], .split k e t erased branches =>
    if k = kind then some (e, t, erased, branches, .asGiven, pass) else none
  | [.unfolding names places?], .unfolding G₁ G₂ [] [] (.split k e t erased branches) =>
    if G₂ = G₁ ∧ k = kind then
      some (e, t, erased, branches, .unfolded names places?,
        both (convClaim Γ G₁ G) (require (mentionsAt Γ G₁ names places? = true)))
    else none
  | _, _ => none

/-- The binders a case's premises name (`PremisesKnown`), the witnesses giving each premise's
binder in order, `none` for a computation's unlabeled equality whose sides are one term: the
labels they give, and the check that each premise is that binder's statement, compared in the
branch's context. -/
def premisesKnown (Γ : Context) (mode : PremiseMode) (binds : List Bind) :
    List Nat → List (Option Label × Term) → List (Option Nat) →
      Option (List (Nat × Lean.Name) × Check)
  | _, [], [] => some ([], pass)
  | used, (label?, p) :: ps, none :: ks =>
    if mode = .whole ∧ label? = none ∧ p.isReflexiveEq = true then
      premisesKnown Γ mode binds used ps ks
    else none
  | used, (label?, p) :: ps, some k :: ks =>
    match binds[k]? with
    | some b =>
      if mode.accepts b = true ∧ k ∉ used ∧
          (mode.anyFact = true ∨ (b.name = `this ∧ b.type.isEq = true)) then
        match suppositionNames label?, premisesKnown Γ mode binds (k :: used) ps ks with
        | some names, some (labels, known) =>
          some (names.map (k, ·) ++ labels, both (convClaim (Γ.withBinds [] binds) p b.type) known)
        | _, _ => none
      else none
    | none => none
  | _, _, _ => none

local instance : DecidableEq Text := Text.decEq

/-- How a split's branches are taken by the items of the text (`CasesAssign`), as the certificate
says: the continuations, one for each branch not omitted, and the check of what each case
asserts. -/
def casesAssign (mode : PremiseMode) (view : CaseView) (Γ : Context) (items : Text) :
    CaseUses → List Branch → List CaseTaken → Option (List Continuation × List (Context × Context) × Check)
  | used, [], [] => some ([], [], require ((∀ i < items.length, i ∈ used) ∧ used.patternsCovered items = true))
  | used, .mk c binds goal proof :: branches, first :: taken =>
    match first.unwrapped? with
    | none => none
    | some (head, body?) =>
      match head with
      | .given i premises unfolded? =>
        match items[i]? with
        | some (.mk [] none [] (.split (.case (some c') names none stated body)) []) =>
          if c' = c ∧ i ∉ used ∧ names.length ≤ binds.length then
            let actual := body?.getD body
            if Text.eraseJustifications actual = Text.eraseJustifications body then
              match premisesKnown Γ mode binds [] (mode.read stated) premises with
              | some (labels, known) =>
                match viewContext view (Γ.withBinds (caseNames names labels 0 binds) binds) unfolded?,
                  casesAssign mode view Γ items (used.addItem i) branches taken with
                | some (ctx, viewed), some (conts, views, rest) =>
                  some (⟨ctx, goal, actual, proof, none, [],
                    (if body?.isSome then .rejustified (.block (items.length - i) 0)
                     else .block (items.length - i) 0), .inherit⟩ :: conts,
                    (Γ.withBinds (caseNames names labels 0 binds) binds, ctx) :: views,
                    both known (both viewed rest))
                | _, _ => none
              | none => none
            else none
          else none
        | _ => none
      | .each i unfolded? =>
        match items[i]? with
        | some (.mk (.scope (.each remaining) :: frames) lead reasons m cs) =>
          if remaining = (i != 0) then
            let body : Text := [.mk frames lead reasons m cs]
            let actual := body?.getD body
            if Text.eraseJustifications actual = Text.eraseJustifications body then
              match viewContext view (Γ.withBinds [] binds) unfolded?,
                casesAssign mode view Γ items (used.addItem i) branches taken with
              | some (ctx, viewed), some (conts, views, rest) =>
                some (⟨ctx, goal, actual, proof, none, [],
                  (if body?.isSome then .rejustified (.from (items.length - i))
                   else .from (items.length - i)), caseInductionGroup mode Γ.next ctx⟩ :: conts,
                  (Γ.withBinds [] binds, ctx) :: views, both viewed rest)
              | _, _ => none
            else none
          else none
        | _ => none
      | .named i j unfolded? =>
        match items[i]? with
        | some (.mk (.scope (.constructors first patterns) :: frames) lead reasons m cs) =>
          match (first :: patterns)[j]? with
          | some (c', names) =>
            if c' = c ∧ (i, j) ∉ used.patterns ∧ names.length ≤ binds.length then
              let body : Text := [.mk frames lead reasons m cs]
              let actual := body?.getD body
              if Text.eraseJustifications actual = Text.eraseJustifications body then
                match viewContext view (Γ.withBinds names binds) unfolded?,
                  casesAssign mode view Γ items (used.addPattern i j) branches taken with
                | some (ctx, viewed), some (conts, views, rest) =>
                  some (⟨ctx, goal, actual, proof, none, [],
                    (if body?.isSome then .rejustified (.from (items.length - i))
                     else .from (items.length - i)), caseInductionGroup mode Γ.next ctx⟩ :: conts,
                    (Γ.withBinds names binds, ctx) :: views, both viewed rest)
                | _, _ => none
              else none
            else none
          | none => none
        | _ => none
      | .omitted unfolded? =>
        if proof.isOmitted then
          match viewContext view (Γ.withBinds [] binds) unfolded?,
            casesAssign mode view Γ items used branches taken with
          | some (ctx, viewed), some (conts, views, rest) =>
            some (conts, (Γ.withBinds [] binds, ctx) :: views,
              both viewed (both (trust (.evident ctx .falsity)) rest))
          | _, _ => none
        else none
      | .withBody _ _ => none
  | _, _, _ => none

/-- A supplied case context must agree exactly without an unfolding, or satisfy its named
unfolding. The supplied context is never silently ignored. -/
def caseViewCheck : CaseView → Context → Context → Check
  | .asGiven, original, actual => require (original = actual)
  | .unfolded names places?, original, actual => unfoldsInCheck names places? original actual

/-- One independently checked view per actual continuation, without dropping or reordering
branches. A nested view or a replay cannot masquerade as an original source case body. -/
def caseContinuations (view : CaseView) : List Continuation → List CaseVariant →
    Option (List Continuation × Check)
  | [], [] => some ([], pass)
  | original :: originals, actual :: actuals =>
    if original.place.isCaseBody = true ∧
        original.text.eraseJustifications = actual.text.eraseJustifications then
      match caseContinuations view originals actuals with
      | some (continued, rest) =>
        some ({ original with ctx := actual.ctx, text := actual.text, place := .rejustified original.place } :: continued,
          both (caseViewCheck view original.ctx actual.ctx) rest)
      | none => none
    else none
  | _, _ => none

/-- A disjunction under its source's optional deferred unfolding. The normal introduction
reasons remain separate from the prefix whose unfolding is checked in every actual case. -/
structure DisjunctionView where
  reasons : List Reason
  statement : Term
  proof : Skeleton
  branches : List Branch
  view : CaseView
  premises : Check

/-- Read the actual disjunction node, retaining normal reasons or checking one deferred prefix,
at the goal its mark records, the goal in force up to the kernel's equality. -/
def disjunctionView (Γ : Context) (G : Term) : List Reason → Skeleton → Option DisjunctionView
  | reasons, .disjunction statement proof branches =>
    some ⟨reasons, statement, proof, branches, .asGiven, pass⟩
  | [.unfolding names places?], .unfolding before after [] []
      (.disjunction statement proof branches) =>
    if after = before then
      some ⟨[], statement, proof, branches, .unfolded names places?,
        both (convClaim Γ before G) (require (mentionsAt Γ before names places? = true))⟩
    else none
  | _, _ => none

/-- A list's elements but the last, and the last. -/
def splitLast {α : Type} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: more => (splitLast more).map fun (init, last) => (x :: init, last)


/-- Whether an unfolding is to be made in the goal (`GoalAt`). -/
def goalAt : Option (List (Option Lean.Name)) → Bool
  | none => true
  | some ps => decide (none ∈ ps)

/-- Whether each place an unfolding names changes: each hypothesis named is restated, and the
goal, if named, unfolds to something else (`UnfoldsBefore`). -/
def placesChange (restated : List (Lean.Name × Term)) (unfolded G : Term) :
    Option (List (Option Lean.Name)) → Bool
  | none => true
  | some ps => ps.all fun
    | some h => restated.any fun r => decide (r.1 = h)
    | none => decide (unfolded ≠ G)

/-- The check that an unfolding before a case analysis is what the proof records
(`UnfoldsBefore`): each restated hypothesis the entry it replaces, at a place named, its
unfolding a trusted claim; the goal unfolded if it is a place, kept otherwise; each place named
changed, and some place changed. -/
def unfoldsBeforeCheck (Γ : Context) (G : Term) (names : List Lean.Name)
    (places? : Option (List (Option Lean.Name))) (erased : List Nat)
    (restated : List (Lean.Name × Term)) (unfolded : Term) : Check :=
  both (require (erased.length = restated.length))
    (both (all (fun p =>
        match Γ.find? (·.name == p.2.1) with
        | some e =>
          both (require (e.id = p.1 ∧ e.kind ≠ .gone ∧ e.kind ≠ .definition ∧
              atPlace places? e.name = true))
            (trust (.unfolds Γ names e.type p.2.2))
        | none => none) (erased.zip restated))
      (both (if goalAt places? then trust (.unfolds Γ names G unfolded) else require (unfolded = G))
        (both (require (placesChange restated unfolded G places? = true))
          (require (restated ≠ [] ∨ unfolded ≠ G)))))

/-- Check an unmarked definitional restatement before the split, preserving all named places. -/
def unfoldsBeforeViewCheck (Γ : Context) (G : Term) (names : List Lean.Name)
    (places? : Option (List (Option Lean.Name))) (actual : Context) (unfolded : Term) : Check :=
  both (require (mentionsAt Γ G names places? = true))
    (both (unfoldsInCheck names places? Γ actual)
      (both (if goalAt places? then trust (.unfolds Γ names G unfolded)
        else require (unfolded = G))
        (require (contextPlacesChange Γ actual G unfolded places? = true))))

/-- Whether a frame labels its sentence part `c` (`PartLabel`). -/
def partLabel (c : Char) : Frame → Bool
  | .label (.part c') => decide (c' = c)
  | .aim (.label (.part c')) => decide (c' = c)
  | _ => false

/-- How a result's parts take the text from part `c` on (`PartsAssign`), the certificate giving
the number of each split-off part's sentences after its first: the continuations, one for each
part, each part a block, named by its label, after the part before it. -/
def partsAssign : List Nat → Option Block → List Block → Context → Term → Char → Sentence →
    Text → Skeleton → Option (List Continuation)
  | n :: splits, previous?, labeled, Γ, _, c, .mk (f :: frames) lead reasons m cs, more,
      .parts first second firstProof restProof =>
    if partLabel c f then
      match more.drop n with
      | next :: rest =>
        let part : Block :=
          ⟨some (partLabelName c), Γ, .mk frames lead reasons m cs :: more.take n⟩
        (partsAssign splits (some part) (part :: labeled) (Γ.fact (partName c) first) second
          (nextPart c) next rest restProof).map
          (⟨Γ, first, .mk frames lead reasons m cs :: more.take n, firstProof, previous?,
            labeled, .from (more.length + 1), .part c⟩ :: ·)
      | [] => none
    else none
  | [], previous?, labeled, Γ, G, c, .mk (f :: frames) lead reasons m cs, text, proof =>
    if partLabel c f then
      some [⟨Γ, G, .mk frames lead reasons m cs :: text, proof, previous?, labeled, .rest, .part c⟩]
    else none
  | _, _, _, _, _, _, _, _, _ => none

/-- The cases `In each case, S` takes of a disjunction, by number (`EachCase`): the step of each,
`S` its proof. -/
def eachCase (Γ : Context) (branches : List Branch) (sentence : Sentence) (place : Place)
    (previous? : Option Block) : List Nat → Option Step
  | [] => some {}
  | k :: ks =>
    match branches[k]? with
    | some (.mk _ binds goal proof) =>
      match caseSupposition? binds with
      | some _ =>
        (eachCase Γ branches sentence place previous? ks).map
          ((disjunctCase Γ [] binds goal [sentence] proof place previous?).append ·)
      | none => none
    | _ => none

/-- The cases `In the cases p and q, S` takes (`NamedCases`), each pattern the case the
certificate gives (`ks`), still to be given: the cases taken after, the step of each, `S` its
proof, and the check that each case's disjunct is its pattern. -/
def namedCases (Γ : Context) (disjuncts : List Term) (branches : List Branch) («given» : List Nat)
    (sentence : Sentence) (place : Place) (previous? : Option Block) :
    List Nat → List Term → List Nat → Option (List Nat × Step × Check)
  | taken, [], _ => some (taken, {}, pass)
  | taken, p :: ps, k :: ks =>
    match disjuncts[k]?, branches[k]? with
    | some d, some (.mk _ binds goal proof) =>
      if k ∈ given ∧ k ∉ taken ∧ (caseSupposition? binds).isSome then
        (namedCases Γ disjuncts branches given sentence place previous? (k :: taken) ps ks).map
          fun (taken', s, rest) =>
            (taken', (disjunctCase Γ [] binds goal [sentence] proof place previous?).append s,
              both (convClaim Γ p d) rest)
      else none
    | _, _ => none
  | _, _ :: _, [] => none

/-- How a disjunction's items take its cases (`DisjunctItems`), from the cases `taken` before:
`Case p` the first case still to be given; `In the cases p and q` the cases the certificate gives
(`named`, consumed in the text's order), one at least; `In each case`, first, or `In each
remaining case`, later, all those still to be given, of which there is one. -/
def disjunctItems (Γ : Context) (disjuncts : List Term) (branches : List Branch)
    («given» : List Nat) :
    List Nat → List Nat → Bool → Option Block → Text → Option (Step × Check)
  | _, taken, _, _, [] => some ({}, require (∀ k ∈ given, k ∈ taken))
  | named, taken, first, previous?, item :: items =>
    match item with
    | .mk [] none [] (.split (.case none [] label? [(none, q)] body)) [] =>
      match (given.filter (· ∉ taken)).head? with
      | some k =>
        match branches[k]?, suppositionNames label? with
        | some (.mk _ binds goal proof), some names =>
          match caseSupposition? binds with
          | some b =>
            (disjunctItems Γ disjuncts branches given named (k :: taken) false
                (some ⟨none, Γ.caseContext names binds, body⟩) items).map
              fun (s, rest) =>
                (Step.append (Step.append { statements := [(Γ.caseContext names binds, q, b.type)] }
                    (disjunctCase Γ names binds goal body proof (.block (items.length + 1) 0)
                      previous?)) s,
                  both (require (k ∈ given ∧ k ∉ taken ∧
                      ∀ k' ∈ given, k' ∉ taken → k ≤ k')) rest)
          | none => none
        | _, _ => none
      | none => none
    | .mk (.scope (.named patterns) :: frames) lead reasons m cs =>
      match namedCases Γ disjuncts branches given (.mk frames lead reasons m cs)
          (.from (items.length + 1)) previous? taken patterns (named.take patterns.length) with
      | some (taken', t, cases) =>
        if patterns = [] then none else
        (disjunctItems Γ disjuncts branches given (named.drop patterns.length) taken' false none
          items).map fun (s, rest) => (t.append s, both cases rest)
      | none => none
    | .mk (.scope (.each remaining) :: frames) lead reasons m cs =>
      if remaining = !first ∧ given.filter (· ∉ taken) ≠ [] then
        match eachCase Γ branches (.mk frames lead reasons m cs) (.from (items.length + 1))
            previous? (given.filter (· ∉ taken)),
          disjunctItems Γ disjuncts branches given named
            (taken ++ given.filter (· ∉ taken)) false none items with
        | some t, some (s, rest) => some (t.append s, rest)
        | _, _ => none
      else none
    | _ => none

/-- The check that each case a proposition's case analysis omits needs no text (`OmittedCase`):
its goal evident, if the witness says so, else its hypotheses' `False`. -/
def omittedCheck (Γ : Context) : List Branch → List Bool → Check
  | [], _ => pass
  | .mk _ binds goal proof :: branches, ws =>
    both
      (if proof.isOmitted then
        if ws.headD false then trust (.evident (Γ.withBinds [] binds) goal)
        else trust (.evident (Γ.withBinds [] binds) .falsity)
      else pass)
      (omittedCheck Γ branches ws.tail)

/-! ## The rows

One function for each row of `Matches` in the fragment, named after it: on a text and a proof of
the row's shape, the step it yields and the check of its premises, decided, or returned as
trusted claims. -/

/-- `Matches.ifDesired`. -/
def ifDesiredRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none reasons (.ifDesired xs (.mk ob d)) [] :: text,
    .note claim G' (.under binds' proof) rest =>
    if xs ≠ { names := [] } then
      match underClaim xs Γ.next claim with
      | some (binds, conclusion) =>
        if binds' = binds then
          some ({ statements := (Γ, G', G) :: (Γ.withBinds [] binds, G, conclusion) ::
                    (underStatements xs Γ.next binds).map (Γ.withBinds [] binds, ·),
                  obligations := [⟨Γ.withBinds [] binds, conclusion, some d, proof,
                    reasons ++ ob.map (Reason.instantiate xs Γ.next), some Γ, 0⟩],
                  uses := [(rest, Γ.next)],
                  continuations := [⟨Γ.fact `this claim, G', text, rest, none, [], .rest, .inherit⟩] }, pass)
        else none
      | none => none
    else none
  | _, _ => none

/-- `Matches.desiredImplicit`: the source leaves the closing formula implicit. -/
def desiredImplicitRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk [] none [] (.close .desired (some (.mk ob d))) []], .closes claim closed proof =>
    some ({ primary := [0], statements := [(Γ, claim, G), (Γ, closed, G)],
            obligations := [⟨Γ, claim, some d, proof, ob, none, 0⟩] }, pass)
  | _, _ => none

/-- `Matches.contradicts`. -/
def contradictsRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk [] none [] (.close (.contradiction against (.mk absurdReasons absurdD)) none) []],
    .contradiction stated G' (.leaf j) absurd =>
    match Γ.latestFact? with
    | some e =>
      if j = .ref (.fvar e.id) then
        some ({ statements := [(Γ, e.type, stated), (Γ, G', G)],
                obligations := [⟨Γ.factAlias `this stated e.id, .falsity, some absurdD, absurd,
                  .cited against :: absurdReasons, none, 0⟩],
                uses := [(absurd, Γ.next)] }, pass)
      else none
    | none => none
  | _, _ => none

/-- `Matches.exist`. -/
def existRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.bind xs (some (.mk ob d))) [] :: text,
    .choose domain property G' proof rest =>
    match xs.names, xs.property? with
    | [x], some p =>
      if xs.further? = none then
        some ({ primary := [0], statements := (Γ.bound x domain, p.instantiate (.ref (.fvar Γ.next)), property) ::
                  (xs.choiceTypeStatements Γ.next [domain]).map (Γ, ·) ++ [(Γ, G', G)],
                obligations := [⟨Γ, .exists domain (property.abstract Γ.next), some d, proof, ob, none, 0⟩],
                uses := [(rest, Γ.next + 1)], restUses := [0],
                continuations :=
                  [⟨(Γ.bound x domain).fact (hypothesisName x) property, G', text, rest, none,
                      [], .rest, .inherit⟩] },
          pass)
      else none
    | _, _ => none
  | _, _ => none

/-- `Matches.existEach`. The operation's source proof is the final argument of its kernel call. -/
def existEachRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.bindEach indices xs pointwise (.mk ob d)) [] :: text,
    .choose domain@(.pi _binder indexType valueType) property G' (.leaf derived) rest =>
    match indices.names, xs.names, xs.property?, derived with
    | [k], [x], some p, .app _ written =>
      if indices.bound? = none ∧ indices.further? = none ∧
          indices.property? = none ∧ indices.asType? = none ∧ xs.further? = none then
        some ({
          primary := [0],
          statements := (Γ.bound x domain,
              (Term.pi k indexType p).instantiate (.ref (.fvar Γ.next)), property) ::
            (indices.typeStatements Γ.next [indexType]).map (Γ, ·) ++
            (xs.choiceTypeStatements Γ.next [valueType]).map (fun (a, b) =>
              (Γ.bound k indexType, a.instantiate (.ref (.fvar Γ.next)),
                b.instantiate (.ref (.fvar Γ.next)))) ++ [(Γ, G', G)],
          obligations := [⟨Γ, pointwise, some d, .leaf written, ob, none, 0⟩],
          uses := [(rest, Γ.next + 1)], restUses := [0],
          continuations := [⟨(Γ.bound x domain).fact (hypothesisName x) property, G', text, rest,
            none, [], .rest, .inherit⟩] },
          trust (.derives Γ `Arta.Rule.eachChoice [] [pointwise] [written]
            (.exists domain (property.abstract Γ.next)) derived))
      else none
    | _, _, _, _ => none
  | _, _ => none

/-- `Matches.existSeveral`. -/
def existSeveralRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.bind xs (some (.mk ob d))) [] :: text,
    .choose domain property G' proof body =>
    match xs.names, xs.property? with
    | x :: y :: more, some p =>
      if G' = G ∧ xs.further? = none then
        match chooseRest (hypothesisName x) ((Γ.bound x domain).fact (.num `rest 1) property) property
            (y :: more) body with
        | some (Γ', domains, last, rest) =>
          some ({ primary := [0], statements :=
                    (Γ', p.instantiateAll (chosenVariables Γ.next (more.length + 2)), last) ::
                      (xs.choiceTypeStatements Γ.next (domain :: domains)).map (Γ', ·),
                  obligations := [⟨Γ, .exists domain (property.abstract Γ.next), some d, proof,
                    ob, none, 0⟩],
                  uses := [(rest, Γ'.next - 1)], restUses := [0],
                  continuations := [⟨Γ', G, text, rest, none, [], .rest, .inherit⟩] }, pass)
        | none => none
      else none
    | _, _ => none
  | _, _ => none

/-- `Matches.suffices`. -/
def sufficesRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suffices q (.mk ob d) false) [] :: text, .suffices claim G' proof body =>
    if G' = G then
      some ({ primary := [0], statements := [(Γ, q, claim)],
              obligations := [⟨Γ, .arrow claim G, some d, proof, ob, none, 0⟩],
              continuations := [⟨Γ, claim, text, body, none, [], .rest, .inherit⟩] }, pass)
    else none
  | _, _ => none

/-- `Matches.sufficesExtensionality`: the reserved operation recomputes the actual backward
bridge; the skeleton and original source anchor retain its exact proof. -/
def sufficesExtensionalityRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [.extensionality] (.suffices q (.mk [] .implied) false) [] :: text,
      .suffices claim G' (.leaf reduction) body =>
    if G' = G then
      some ({ statements := [(Γ, q, claim)],
              continuations := [⟨Γ, claim, text, body, none, [], .rest, .inherit⟩] },
        trust (.derives Γ `Arta.Backward.extensionality [] [claim, G] []
          (.arrow claim G) reduction))
    else none
  | _, _ => none

/-- `Matches.sufficesByDefinition` and the explicit sentence's `Matches.sufficesDefinition`. -/
def sufficesByDefinitionRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suffices p (.mk rs .implied) _) [] :: text, .restate statement G' body =>
    if G' = G ∧ (rs = [] ∨ rs = [.word .definition]) then
      some ({ statements := [(Γ, p, statement), (Γ, statement, G)],
              continuations := [⟨Γ, statement, text, body, none, [], .rest, .inherit⟩] }, pass)
    else none
  | .mk [] none [] (.suffices q (.mk [.word .definition] .implied) false) [] :: text,
      .suffices claim G' (.leaf reduction) body =>
    if G' = G then
      some ({ statements := [(Γ, q, claim)],
              continuations := [⟨Γ, claim, text, body, none, [], .rest, .inherit⟩] },
        trust (.derives Γ `Arta.Backward.definition [] [claim, G] []
          (.arrow claim G) reduction))
    else none
  | _, _ => none

/-- `Matches.remainsConjunct`, the known fact the entry at `index`. -/
def remainsConjunctRow (Γ : Context) (G : Term) (index : Nat) (knownFirst : Bool) :
    Text → Skeleton → RowCheck
  | .mk [] none [] (.suffices q (.mk [] .implied) true) [] :: text,
    .remains known remaining fact body =>
    match Γ[index]? with
    | some e =>
      if e.kind = .fact ∧ fact = .ref (.fvar e.id) then
        some ({ statements := [(Γ, e.type, known), (Γ, q, remaining)],
                continuations := [⟨Γ, remaining, text, body, none, [], .rest, .inherit⟩] },
          if knownFirst then convClaim Γ (.and known remaining) G
          else convClaim Γ (.and remaining known) G)
      else none
    | none => none
  | _, _ => none

/-- `Matches.introduce`. -/
def introduceRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.bind xs none) [] :: text, .let type bodyGoal body =>
    match xs.names with
    | x :: more =>
      if xs.further? = none ∨ xs.supposition? = none then
        some ({ continuations :=
                [⟨Γ.variable x type, bodyGoal, introduceRest xs (.ref (.fvar Γ.next)) more text,
                    body, none, [], .rest, .inherit⟩] },
          bindsAloneCheck Γ xs type)
      else none
    | [] => none
  | _, _ => none

/-- `Matches.introduceSuch`. -/
def introduceSuchRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.bind xs none) [] :: text, .letSuch type property bodyGoal body =>
    match xs.names with
    | x :: more =>
      if xs.further? = none ∨ xs.supposition? = none then
        some ({ continuations := [⟨(Γ.bound x type).fact (hypothesisName x) property, bodyGoal,
                introduceRest xs (.ref (.fvar Γ.next)) more text, body, none, [], .rest, .inherit⟩] },
          bindsWithCheck Γ x xs type property)
      else none
    | [] => none
  | _, _ => none

/-- `Matches.introduceSuchDep`: as `Matches.introduceSuch`, the rest's goal depending on the
hypothesis. -/
def introduceSuchDepRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.bind xs none) [] :: text, .letSuchDep type property bodyGoal body =>
    match xs.names with
    | x :: more =>
      if xs.further? = none ∨ xs.supposition? = none then
        some ({ continuations := [⟨(Γ.bound x type).fact (hypothesisName x) property, bodyGoal,
                introduceRest xs (.ref (.fvar Γ.next)) more text, body, none, [], .rest, .inherit⟩] },
          bindsWithCheck Γ x xs type property)
      else none
    | [] => none
  | _, _ => none

/-- `Matches.define`. -/
def defineRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.define x type? t none) [] :: text, .define type value binder body =>
    if binder = Γ.next then
    some ({ statements := (Γ, t, value) :: type?.toList.map (Γ, ·, type),
            continuations :=
              [⟨definitionEntry Γ x type value :: Γ.boundValue x type value, G, text, body, none, [],
                  .rest, .inherit⟩] },
      pass)
    else none
  | _, _ => none

/-- `Matches.defineFact`. -/
def defineFactRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.define h type? t none) [] :: text, .defineFact statement proof binder body =>
    if binder = Γ.next then
    some ({ statements := (Γ, t, proof) :: type?.toList.map (Γ, ·, statement),
            continuations := [⟨Γ.factValue h statement proof, G, text, body, none, [], .rest, .inherit⟩] }, pass)
    else none
  | _, _ => none

/-- `Matches.defineBy`: with no obligation, the text discharging nothing. -/
def defineByRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.defineBy x τ spec (.mk ob d)) [] :: text,
    .defineBy type spec' property value obligation? body =>
    let step : Step :=
      { primary := [0], statements := [(Γ, τ, type), (Γ, .lam .anonymous τ spec, spec')],
        obligations := ⟨Γ, .app spec' value, none, .leaf value, ob, none, 0⟩ ::
          obligation?.toList.map fun (φ, proof) => ⟨Γ, φ, some d, proof, [], none, 0⟩,
        continuations := [⟨(Γ.bound x type).fact (hypothesisName x) property, G, text, body,
            none, [], .rest, .inherit⟩] }
    match obligation?, d with
    | some _, _ => some (step, pass)
    | none, .implied => some (step, pass)
    | none, _ => none
  | _, _ => none

/-- `Matches.defineUnique`. -/
def defineUniqueRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.defineUnique x τ spec (.mk ob d)) [] :: text,
    .defineUnique type spec' uniqueness property witness body =>
    some ({ primary := [0], statements := [(Γ, τ, type), (Γ, .lam .anonymous τ spec, spec')],
            obligations := [⟨Γ, .uniquely type spec', some d, witness, ob, none, 0⟩],
            continuations := [⟨(((Γ.bound x type).fact (appendAfter x "_unique")
                uniqueness).fact (hypothesisName x) property), G, text, body, none, [], .rest, .inherit⟩] },
                    pass)
  | _, _ => none

/-- `Matches.witness`: every witness of the sentence, in turn, with the bounds' obligations. -/
def witnessRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.witness ts ob?) [] :: text, proof =>
    match takeChain G ts proof with
    | some (statements, bounds, goal, body) =>
      if ts ≠ [] ∧ bounds.isEmpty = ob?.isNone then
        some ({ statements := statements.map (Γ, ·), obligations := boundObligations Γ bounds ob?,
                continuations := [⟨Γ, goal, text, body, none, [], .rest, .inherit⟩] }, pass)
      else none
    | none => none
  | _, _ => none

/-- `Matches.witnessBounds`: one written term slot, with its actual ordered bound leaves. -/
def witnessBoundsRow (Γ : Context) (G : Term) (actual : List Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.witness ts (some (.mk reasons (.term _)))) [] :: text, proof =>
    match takeChain G ts proof with
    | some (statements, bounds, goal, body) =>
      if ts ≠ [] ∧ bounds ≠ [] ∧ actual.length = bounds.length then
        some ({ statements := statements.map (Γ, ·),
                obligations := boundObligationsAt Γ bounds reasons actual,
                continuations := [⟨Γ, goal, text, body, none, [], .rest, .inherit⟩] }, pass)
      else none
    | none => none
  | _, _ => none

/-- `Matches.suppose`. -/
def supposeRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p mode) [] :: text, .suppose hypothesis conclusion body =>
    match mode.hypothesisName? with
    | some name =>
      some ({ statements := [(Γ, p, hypothesis)],
              continuations := [⟨Γ.fact name hypothesis, conclusion, text, body, none, [],
                  .rest, .inherit⟩] }, pass)
    | none => none
  | _, _ => none

/-- `Matches.supposeDep`. -/
def supposeDepRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p mode) [] :: text, .supposeDep hypothesis bodyGoal body =>
    match mode.hypothesisName? with
    | some name =>
      some ({ statements := [(Γ, p, hypothesis)],
              continuations := [⟨Γ.fact name hypothesis, bodyGoal, text, body, none, [],
                  .rest, .inherit⟩] }, pass)
    | none => none
  | _, _ => none

/-- `Matches.supposeCase`. -/
def supposeCaseRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p (.case (.mk ob d) name?)) [] :: text, .casesOf case G' proof body =>
    if G' = G then
      some ({ primary := [0], statements := [(Γ, p, case)],
              obligations := [⟨Γ, .arrow (.neg case) G, some d, proof, ob, none, 0⟩],
              uses := [(body, Γ.next)],
              continuations := [⟨Γ.fact (name?.getD `this) case, G, text, body, none, [], .rest, .inherit⟩] },
        pass)
    else none
  | _, _ => none

/-- `Matches.withoutLoss`, the supposition the binder at `index`. -/
def withoutLossRow (aux : Auxiliaries) (Γ : Context) (index : Nat) :
    Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p (.withoutLoss (.mk ob d))) [] :: text,
    .wlog supposition reductionGoal reduction binds body routes =>
    match binds[index]?, wlogGoal reductionGoal Γ.next binds.length,
        wlogReductionHypothesis? reductionGoal with
    | some b, some goal, some hypothesis =>
      if body.uses aux (.fvar (Γ.next + index)) = true then
        some ({ primary := [0], statements := [(Γ, .neg p, hypothesis)],
                obligations := [⟨Γ, reductionGoal, some d, reduction, ob, none, 0⟩],
                continuations := [⟨Γ.withWlogBinds binds routes, goal, text, body, none, [], .rest, .inherit⟩] },
          convClaim (Γ.withWlogBinds binds routes) b.type supposition)
      else none
    | _, _, _ => none
  | _, _ => none

/-- `Matches.supposeContrary`, spelled plainly or for a contradiction. -/
def supposeContraryRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p .plain) [] :: text, .supposeContrary hypothesis body
  | .mk [] none [] (.suppose p .byContradiction) [] :: text, .supposeContrary hypothesis body =>
    some ({ statements := [(Γ, p, hypothesis)], uses := [(body, Γ.next)], restUses := [0],
            continuations := [⟨Γ.fact `this hypothesis, .falsity, text, body, none, [], .rest, .inherit⟩] },
                pass)
  | _, _ => none

/-- `Matches.byContradiction`. -/
def byContradictionRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p .byContradiction) [] :: text, .byContradiction G' body =>
    if G' = G then
      some ({ statements := [(Γ, p, .neg G)], uses := [(body, Γ.next)], restUses := [0],
              continuations := [⟨Γ.fact `this p, .falsity, text, body, none, [], .rest, .inherit⟩] }, pass)
    else none
  | _, _ => none

/-- `Matches.substitute`. -/
def substituteRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.substitute [(e, x)] (some (.mk ob d))) [] :: text,
    .substitution type x' e' equation erased restated goal' proof routes =>
    some ({ statements := [(Γ, x, x'), (Γ, e, e')],
            obligations := [⟨Γ, .eq type x' e', some d, equation, ob, none, 0⟩],
            continuations := [⟨Γ.substituted erased restated routes, goal', text, proof, none,
                [], .rest, .inherit⟩] },
      pass)
  | _, _ => none

/-- The check that a substitution's proof `j` of `x = e` is a known fact's (`KnownEquation`):
turned round where it is `Eq.symm`, with its actual conclusion compared independently to
the substitution's equation, as the elaborator permits definitionally equal types and terms. -/
def knownEquationCheck (Γ : Context) (type x e : Term) : Term → Check
  | .app (.app (.app (.app (.ref (.const `Eq.symm)) type') e') x') q =>
    both (knownProofCheck Γ q (.eq type' e' x'))
      (convClaim Γ (.eq type' x' e') (.eq type x e))
  | j => knownProofCheck Γ j (.eq type x e)

/-- `Matches.substituteKnown`. -/
def substituteKnownRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.substitute [(e, x)] none) [] :: text,
    .substitution type x' e' (.leaf j) erased restated goal' proof routes =>
    some ({ statements := [(Γ, x, x'), (Γ, e, e')],
            continuations := [⟨Γ.substituted erased restated routes, goal', text, proof, none,
                [], .rest, .inherit⟩] },
      knownEquationCheck Γ type x' e' j)
  | _, _ => none

/-- Read the next ordered pair where the preceding substitution leaves the proof. -/
def substituteMoreKnownRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.substitute ((e, x) :: next :: more) none) [] :: text,
    .substitution type x' e' (.leaf j) erased restated goal' proof routes =>
    some ({ statements := [(Γ, x, x'), (Γ, e, e')],
            continuations := [⟨Γ.substituted erased restated routes, goal',
              moveSentence [] (.substitute (next :: more) none) :: text, proof, none,
              [], .rest, .inherit⟩] }, knownEquationCheck Γ type x' e' j)
  | _, _ => none

/-- `Matches.substituteBundle`. -/
def substituteBundleRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.substitute ((e, x) :: next :: more)
      (some (.mk reasons (.term source)))) [] :: text,
    .substitution type x' e' (.leaf j) erased restated goal' proof routes =>
    some ({ statements := [(Γ, x, x'), (Γ, e, e')],
            obligations := [⟨Γ, (substitutionSource (.eq type x' e') j).1,
              some (.term source), .leaf (substitutionSource (.eq type x' e') j).2,
              reasons, none, 0⟩],
            continuations := [⟨Γ.substituted erased restated routes, goal',
              moveSentence [] (.substitute (next :: more) none) :: text, proof, none, [],
              .substitution, .inherit⟩] }, pass)
  | _, _ => none

/-- The shared inline proof must be exactly the actual equation projections' source. -/
def substituteBundleInlineRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.substitute ((e, x) :: next :: more)
      (some (.mk reasons (.term source)))) [] :: text,
    .substitution type x' e' (.leaf j) erased restated nodeGoal rest routes =>
    match inlineSubstitutions (substitutionSource (.eq type x' e') j).2 Γ
        ((e, x) :: next :: more) (.substitution type x' e' (.leaf j) erased restated nodeGoal rest routes) with
    | some (statements, after, goal, proof) =>
      some ({ statements,
              obligations := [⟨Γ, (substitutionSource (.eq type x' e') j).1,
                some (.term source), .leaf (substitutionSource (.eq type x' e') j).2,
                reasons, none, 0⟩],
              continuations := [⟨after, goal, text, proof, none, [], .rest, .inherit⟩] }, pass)
    | none => none
  | _, _ => none

/-- `Matches.completes`. -/
def completesRow (R : Replayable) (Γ : Context) (G : Term) (whole : Text) (proof : Skeleton) :
    RowCheck :=
  match splitLast whole with
  | some (text, .mk [] none [] (.close (.completing .proof) none) []) =>
    some ({ continuations := [⟨Γ, G, text, proof, R.previous?, [], .from (text.length + 1), .inherit⟩],
            reads := [1] },
      require (R.outside = 0))
  | _ => none

/-- `Matches.prepared`: the visible source begins after the checked case preparation. -/
def preparedRow (R : Replayable) (Γ : Context) (G : Term) (text : Text) : Skeleton → RowCheck
  | .prepared _ body =>
    some ({ continuations := [⟨Γ, G, text, body, R.previous?, [], .from text.length, .inherit⟩] }, pass)
  | _ => none

/-- `Matches.block`. -/
def blockRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk [] none [] (.block body) []], proof =>
    some ({ continuations := [⟨Γ, G, body, proof, R.previous?, [], .block 1 0, .inherit⟩] }, pass)
  | _, _ => none

/-- `Matches.consequence`. -/
def consequenceRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | s :: text, proof =>
    match s.splitConsequence with
    | some (first, next) =>
      some ({ continuations :=
        [⟨Γ, G, first :: next :: text, proof, R.previous?, [], .consequence, .inherit⟩] }, pass)
    | none => none
  | [], _ => none

/-- Check the implicit target binding against its independently authenticated branch value. -/
def caseValueCheck (Γ : Context) (on : Term) (expected? : Option Term) (branch : Branch) : Check :=
  if unassociatedCaseLet on branch then none else
  match caseValue? Γ on branch, expected? with
  | none, _ => pass
  | some (ctx, actual), some expected => convClaim ctx actual expected
  | some _, none => none

/-- No required constructor anchor may be omitted or borrowed from another branch. -/
def caseValuesCheck (Γ : Context) (on : Term) (branches : List Branch)
    (values : List (Option Term)) : Check :=
  all (fun item => caseValueCheck Γ on (values[item.2]?.join) item.1) branches.zipIdx

/-- Check one actual change without requiring every individual branch to change. -/
def caseChangeCheck (bound : Nat) (reasons : List Reason) (views : List (Context × Context))
    (goals : List (Option Term)) (routes : List ReboundRoute) : Option CaseGoalChange → Check
  | none => require (reasons = [] ∨ ∃ pair ∈ views, pair.1 ≠ pair.2)
  | some change => match change.place with
    | .goal =>
      match reasons, goals[change.branch]?, views[change.branch]? with
      | [.unfolding names places?], some (some original), some scopes =>
        both (require (goalAt places? = true ∧ original ≠ change.unfolded))
          (trust (.unfolds scopes.1 names original change.unfolded))
      | _, _, _ => none
    | .hypothesis id =>
      match reasons, views[change.branch]? with
      | [.unfolding names places?], some scopes =>
        match scopes.1.find? (·.id == id) with
        | some original =>
          both (require (original.kind = .fact ∧
              scopes.1.named? original.name = some original ∧
              atPlace places? original.name = true ∧ original.type ≠ change.unfolded))
            (trust (.unfolds scopes.1 names original.type change.unfolded))
        | none => none
      | _, _ => none
    | .restatement id =>
      match reasons, views[change.branch]? with
      | [.unfolding names places?], some scopes =>
        match scopes.1.restatement? id with
        | some (original, actual) =>
          both (require (bound ≤ id ∧ atPlace places? original.name = true ∧ original.type ≠ actual.type ∧
              change.unfolded = actual.type))
            (trust (.unfolds scopes.1 names original.type actual.type))
        | none => none
      | _, _ => none
    | .transported source binder =>
      match reasons, views[change.branch]? with
      | [.unfolding names places?], some scopes =>
        match transportedUnfolding? bound routes change.branch scopes.1 source binder change.unfolded with
        | some original =>
          both (require (atPlace places? original.name = true ∧ original.type ≠ change.unfolded))
            (trust (.unfolds scopes.1 names original.type change.unfolded))
        | none => none
      | _, _ => none

/-- `Matches.cases`. -/
def casesRow (sig : Signature) (Γ : Context) (G : Term) (taken : List CaseTaken) (goalChange? : Option CaseGoalChange := none) :
    Text → Skeleton → RowCheck
  | .mk [] none reasons (.split (.cases x principle?)) [] :: items, proof =>
    match caseUnfolding Γ G .cases reasons proof with
    | some (eliminator, target, erased, branches, view, unfolding) =>
      match casesAssign .equation view (Γ.erase erased) items [] branches taken with
      | some (conts, views, assigned) =>
        some ({ statements := [(Γ, x, target)], continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items },
          both unfolding (both (eliminatorCheck sig Γ target false principle? eliminator)
            (both (require (Generalizes Γ x target [] erased))
              (both (caseValuesCheck (Γ.erase erased) x branches erased.caseValues)
                (both assigned (caseChangeCheck (Γ.erase erased).next reasons views erased.caseGoals erased.routes goalChange?))))))
      | none => none
    | none => none
  | _, _ => none

/-- Independently check each domain and condition of already scoped generalized variables. -/
def generalizedBindersCheck (Γ : Context) (xs : Binders) : Check :=
  match xs.generalizedData? Γ with
  | none => none
  | some (types, properties) =>
    both (all (fun pair => convClaim Γ pair.1 pair.2) types)
      (all (fun p => trust (.evident Γ p)) properties)

/-- `Matches.induction`. -/
def inductionRow (sig : Signature) (aux : Auxiliaries) (Γ : Context) (taken : List CaseTaken) :
    Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.induction x principle generalized)) [] :: items,
    .split kind eliminator target erased branches =>
    match kind.structural, principle.cited?, targetStatements Γ x principle.further target with
    | true, some principle?, some statements =>
      match casesAssign .conjuncts .asGiven (Γ.erase erased) items [] branches taken with
      | some (conts, _views, assigned) =>
        some ({ statements, continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items },
          both (eliminatorCheck sig Γ target true principle? eliminator)
            (both (require (Generalizes Γ x target generalized.names erased))
              (both (generalizedBindersCheck Γ generalized)
              (both (require (branches.any (·.hasInductive) = true →
                  branchesUseInductive aux (Γ.erase erased) erased.routes branches = true))
                (both (caseValuesCheck (Γ.erase erased) x branches erased.caseValues) assigned)))))
      | none => none
    | _, _, _ => none
  | _, _ => none

/-- `Matches.inductionAlong`. -/
def inductionAlongRow (Γ : Context) : Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.induction x (.along r name?) generalized)) [] :: text,
    .split .induction eliminator target erased [.mk _ (value :: ih :: binds) goal body] =>
    if eliminator = `Arta.Rule.induction ∧ ih.fact = true ∧ ih.inductionHypothesis = true then
      some ({ statements := [(Γ, x, erased.inductionValue?.getD target)], uses := [(body, Γ.next + 1)],
              continuations :=
                [⟨(Γ.erase erased).withStrongInduction target [name?.getD (Γ.inductedName value x), `ih] value ih binds,
                    goal, text, body, none, [], .rest, .inherit⟩] },
        both (convClaim Γ r .natLt) (both
          (require (Generalizes Γ x (erased.inductionValue?.getD target) generalized.names erased))
          (generalizedBindersCheck Γ generalized)))
    else none
  | _, _ => none

/-- `Matches.inversion`. -/
def inversionRow (Γ : Context) (G : Term) (taken : List CaseTaken)
    (goalChange? : Option CaseGoalChange := none) : Text → Skeleton → RowCheck
  | .mk [] none reasons (.split (.cases h none)) [] :: items, proof =>
    match caseUnfolding Γ G .inversion reasons proof with
    | some (_, target, erased, branches, view, unfolding) =>
      match casesAssign .inversion view (Γ.erase erased) items [] branches taken with
      | some (conts, views, assigned) =>
        some ({ statements := [(Γ, h, target)], continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items },
          both unfolding (both assigned
            (caseChangeCheck (Γ.erase erased).next reasons views erased.caseGoals erased.routes goalChange?)))
      | none => none
    | none => none
  | _, _ => none

/-- The check that the claims of a simultaneous induction are its motives, as the certificate
numbers them (`ClaimsAre`), each comparison a trusted claim. -/
def claimsCheckAmong (Γ : Context) (motives : List Term) (all : List Nat) :
    List Nat → List (Char × Term) → List Nat → Check
  | _, [], [] => pass
  | seen, (_, φ) :: claims, k :: ks =>
    match motives[k]? with
    | some m => both (convClaim Γ φ (m.conjunctMotive (seen.count k) (all.count k)).lambdasAsPis)
        (claimsCheckAmong Γ motives all (seen ++ [k]) claims ks)
    | none => none
  | _, _, _ => none

/-- `claimsCheckAmong`, of all the claims. -/
def claimsCheck (Γ : Context) (motives : List Term) (claims : List (Char × Term))
    (ks : List Nat) : Check :=
  claimsCheckAmong Γ motives ks [] claims ks

/-- `Matches.simultaneous`. -/
def simultaneousRow (sig : Signature) (aux : Auxiliaries) (Γ : Context) (claimed : List Nat)
    (taken : List CaseTaken) : Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.simultaneous on claims)) [] :: items,
    .split (.simultaneous motives) eliminator target erased branches =>
    match on.reading? Γ target, casesAssign .conjuncts .asGiven (Γ.erase erased) items [] branches taken with
    | some (x, statements, principle?), some (conts, _views, assigned) =>
      some ({ statements, continuations := inheritCaseInduction Γ erased.routes 0 branches conts,
              reads := Text.places items },
        both (eliminatorCheck sig Γ target true principle? eliminator)
          (both (require (Generalizes Γ x target [] erased))
            (both (claimsCheck Γ motives claims claimed)
              (both (require (claimed.Nodup ∧ unclaimedTrivial motives claimed = true))
                (both (require (branches.any (·.hasInductive) = true →
                    branchesUseInductive aux (Γ.erase erased) erased.routes branches = true))
                  assigned)))))
    | _, _ => none
  | _, _ => none

/-- The check that each claim's proof applies the recursor of the block of `r` for the claim's
motive, by the witness's numbers (`J.recursor`), each a trusted claim. -/
def recursorsCheck (Γ : Context) (r : Lean.Name) : List Nat → List Lean.Name → Check
  | [], [] => pass
  | k :: ks, e :: es => both (trust (.recursor Γ r k e)) (recursorsCheck Γ r ks es)
  | _, _ => none

/-- The check that a simultaneous induction's head names the judgments of its claims' motives
(`JudgmentsAre`), each comparison a trusted claim. -/
def judgmentsCheck (Γ : Context) (motives : List Term) : List Term → List Nat → Check
  | [], [] => pass
  | j :: judgments, k :: ks =>
    match motives[k]? with
    | some m => both (convClaim Γ j m.motiveSubject) (judgmentsCheck Γ motives judgments ks)
    | none => none
  | _, _ => none

/-- `Matches.simultaneousParts`. -/
def simultaneousPartsRow (aux : Auxiliaries) (Γ : Context) (G : Term) (claimed : List Nat)
    (taken : List CaseTaken) : Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.simultaneous (.derivations judgments) claims)) [] :: items,
    .split (.simultaneousParts motives eliminators) eliminator G' ⟨[], none, [], none, [], []⟩ branches =>
    if G' = G then
      match casesAssign .conjuncts .asGiven Γ items [] branches taken with
      | some (conts, _views, assigned) =>
        some ({ statements := [(Γ, G, claimsConjunction claims)], continuations := conts,
                reads := Text.places items },
          both (judgmentsCheck Γ motives judgments claimed.eraseDups)
            (both (recursorsCheck Γ eliminator claimed.eraseDups eliminators)
              (both (claimsCheck Γ motives claims claimed)
                (both (require (unclaimedTrivial motives claimed = true))
                  (both (require (branches.any (·.hasInductive) = true →
                      branches.any (·.usesInductive aux Γ) = true))
                    assigned)))))
      | none => none
    else none
  | _, _ => none

/-- `Matches.computation`. -/
def computationRow (Γ : Context) (taken : List CaseTaken) : Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.computed e)) [] :: items,
    .split .computation eliminator target erased branches =>
    match target.headOf with
    | .ref (.const f) =>
      if eliminator = funCasesName f then
        match casesAssign .whole .asGiven (Γ.erase erased) items [] branches taken with
        | some (conts, _views, assigned) =>
          some ({ statements := [(Γ, e, target)], continuations := inheritCaseInduction Γ erased.routes 0 branches conts,
                  reads := Text.places items },
            both (require (Generalizes Γ e target [] erased)) assigned)
        | none => none
      else none
    | _ => none
  | _, _ => none

/-- `Matches.aimRestate`. -/
def aimRestateRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk (.aim (.goal p) :: frames) lead reasons m cs :: text, .restate statement G' body =>
    if G'.alphaEq G then
      some ({ statements := [(Γ, p, statement), (Γ, statement, G)],
              continuations := [⟨Γ, statement, .mk frames lead reasons m cs :: text, body,
                R.previous?, [], .rest, .inherit⟩] },
        pass)
    else none
  | _, _ => none

/-- `Matches.aimNothing`. -/
def aimNothingRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk (.aim .nothing :: frames) lead reasons m cs :: text, proof =>
    some ({ continuations := [⟨Γ, G, .mk frames lead reasons m cs :: text, proof, R.previous?,
      [], .rest, .inherit⟩] }, pass)
  | _, _ => none

/-- `Matches.inductionClause`: the clause itself contributes a checked conversion or inspection
claim in the context after its supposition. -/
def inductionClauseRow (R : Replayable) (Γ : Context) (G : Term) (original : Bool) :
    Text → Skeleton → RowCheck
  | .mk (.inductionHypothesis clause :: frames) lead reasons (.suppose p mode) cs :: text, proof =>
    match Γ.strongInduction?, mode.clauseContext? Γ proof with
    | some (target, bound), some after =>
      let checked := match clause with
        | .smallerValuesOf n => convClaim after n (if original then target else bound)
        | .value n => trust (.evident after (.app (.app .natLt n) bound))
      some ({ continuations := [⟨Γ, G, .mk frames lead reasons (.suppose p mode) cs :: text,
        proof, R.previous?, [], .rest, .inherit⟩] }, checked)
    | _, _ => none
  | _, _ => none

/-- `Matches.conditionSuppose`, the implication's text the first `split` sentences after the
supposition. -/
def conditionSupposeRow (R : Replayable) (Γ : Context) (G : Term) (split : Nat) :
    Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p mode) [] :: more,
    .note (.pi n supposed conclusion) G' (.under [b] body) rest =>
    match G.conditions?, G.conditions?.bind (mode.conditionIndex? ·.2 supposed) with
    | some (list, conditions), some k =>
      match conditions[k]? with
      | some condition =>
        if b = ⟨`this, supposed, true, false, none⟩ ∧ Γ.openImplication? = none then
          some ({ statements := (Γ, G', G) :: [(Γ, p, condition), (Γ, condition, supposed)],
                  continuations :=
                    [⟨Γ.supposeCondition supposed
                        ⟨list, k, conclusion, R.outside + rest.goals⟩,
                        conclusion, more.take split, body, none, [],
                        .from ((more.take split).length + (more.drop split).length), .inherit⟩,
                      ⟨Γ.fact `this (.pi n supposed conclusion), G', more.drop split, rest, none,
                        [], .rest, .inherit⟩] }, pass)
        else none
      | none => none
    | _, _ => none
  | _, _ => none

/-- `Matches.aimCondition`. -/
def aimConditionRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk (.aim (.label l) :: frames) lead reasons m cs :: text, proof =>
    match Γ.openImplication?, l.conditionIndex? with
    | some o, some k =>
      match o.list.listElements?.bind (·[k]?) with
      | some condition =>
        some ({ statements := [(Γ, condition, G)],
                continuations := [⟨Γ, G, .mk frames lead reasons m cs :: text, proof, R.previous?,
                  [], .rest, .inherit⟩] }, pass)
      | none => none
    | _, _ => none
  | _, _ => none

/-- `Matches.impliedClaim`. -/
def impliedClaimRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [.conditionImplication] none reasons
      (.claim (.mk (.mk [] .none none none none none)
        [.mk _relation p none (.mk ob d)] (some (.completing (.implication a b))) [])) [] :: text,
      .note claim G' proof rest =>
    match Γ.openImplication?, G.conditions?, a.conditionIndex?, b.conditionIndex? with
    | none, some (_, conditions), some ka, some kb =>
      match conditions[ka]?, conditions[kb]? with
      | some antecedent, some consequent =>
        some ({ primary := [0], statements := [(Γ, G', G), (Γ, p, consequent),
                  (Γ, claim, .arrow antecedent consequent)],
                obligations := [⟨Γ, claim, some d, proof, reasons ++ ob, none, 0⟩],
                uses := [(rest, Γ.next)],
                continuations := [⟨Γ.fact `this claim, G', text, rest, none, [], .rest, .inherit⟩] }, pass)
      | _, _ => none
    | _, _, _, _ => none
  | [.mk frames lead reasons (.claim (.mk xs links (some (.completing (.implication a b))) cs))
      cs'], .implied list ka' kb' closing =>
    match Γ.openImplication?, a.conditionIndex?, b.conditionIndex? with
    | some o, some ka, some kb =>
      match o.list.listElements?.bind (·[kb]?) with
      | some condition =>
        if list = o.list ∧ ka' = ka ∧ kb' = kb ∧ ka = o.supposed ∧ R.outside = o.outside then
          some ({ statements := [(Γ, condition, o.conclusion)],
                  continuations := [⟨Γ, G, [.mk (Frame.afterImplication frames) lead reasons
                    (.claim (.mk xs links (some .desired) cs)) cs'], closing, R.previous?,
                    [], .rest, .inherit⟩] }, pass)
        else none
      | none => none
    | _, _, _ => none
  | _, _ => none

/-- `Matches.impliedCompleting`. -/
def impliedCompletingRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk frames lead reasons
      (.claim (.mk xs links (some (.completing (.implicationAndProof a b))) cs)) cs'], proof =>
    some ({ continuations := [⟨Γ, G, [.mk frames lead reasons
      (.claim (.mk xs links (some (.completing (.implication a b))) cs)) cs'], proof, R.previous?,
      [], .rest, .inherit⟩] }, require (R.outside = 0))
  | _, _ => none

/-- `Matches.impliedCloses`. -/
def impliedClosesRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk [] none [] (.close (.completing (.implication a b)) none) []],
    .implied list ka' kb' (.closes claim G' (.leaf (.ref (.fvar i)))) =>
    match Γ.openImplication?, a.conditionIndex?, b.conditionIndex?, Γ.latestFact? with
    | some o, some ka, some kb, some e =>
      match o.list.listElements?.bind (·[kb]?) with
      | some condition =>
        if list = o.list ∧ ka' = ka ∧ kb' = kb ∧ ka = o.supposed ∧ R.outside = o.outside ∧
            i = e.id then
          some ({ statements := [(Γ, condition, o.conclusion), (Γ, e.type, claim), (Γ, claim, G'), (Γ, G', G)] },
            pass)
        else none
      | none => none
    | _, _, _, _ => none
  | [.mk [] none [] (.close (.completing (.implication a b)) none) []],
    .implied list ka' kb' (.closesWith claim G' bridge (.leaf (.ref (.fvar i)))) =>
    match Γ.openImplication?, a.conditionIndex?, b.conditionIndex?, Γ.latestFact? with
    | some o, some ka, some kb, some e =>
      match o.list.listElements?.bind (·[kb]?) with
      | some condition =>
        if list = o.list ∧ ka' = ka ∧ kb' = kb ∧ ka = o.supposed ∧ R.outside = o.outside ∧
            i = e.id then
          some ({ statements := [(Γ, condition, o.conclusion), (Γ, e.type, claim), (Γ, G', G)] },
            trust (.derives Γ `Arta.Claims.closing [] [claim, G'] [] (.arrow claim G') bridge))
        else none
      | none => none
    | _, _, _, _ => none
  | _, _ => none

/-- `Matches.conditionsClosed`. -/
def conditionsClosedRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [], .conditions equivalence list _ =>
    some ({ statements := [(Γ, Term.conditionsGoal equivalence list, G)] }, pass)
  | _, _ => none

/-- `Matches.shown`: each implication stated, on the claim that the facts give it. -/
def shownRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.shown labels ending?) [] :: text, .conditions equivalence list proof =>
    match list.conditionsNamed labels with
    | some stated =>
      if 2 ≤ stated.length ∧ (ending? = some .completing → text = [] ∧ R.outside = 0) then
        some ({ statements := (ShownEnding.statements G ending?).map (Γ, ·),
                continuations := [⟨Γ, G, text, .conditions equivalence list proof, R.previous?,
                  [], .rest, .inherit⟩] },
          all (fun p => trust (.implication Γ p.1 p.2)) (stated.zip stated.tail))
      else none
    | none => none
  | _, _ => none

/-- `Matches.lead`. -/
def leadRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk frames (some _) reasons m cs :: text, proof =>
    some ({ continuations := [⟨Γ, G, .mk frames none reasons m cs :: text, proof, R.previous?,
      [], .rest, .inherit⟩] }, pass)
  | _, _ => none

/-- `Matches.witnessUnique`, the existence's text the first `split` sentences. -/
def witnessUniqueRow (Γ : Context) (G : Term) (split : Nat) : Text → Skeleton → RowCheck
  | .mk [] none [] (.witness [t] none) [] :: rest,
    .take value instantiated body (some (uniqueness, uniquenessProof)) =>
    if G.uniqueBound? = none then
      some ({ statements := [(Γ, t, value)],
              continuations := [⟨Γ, instantiated, rest.take split, body, none, [],
                  .from ((rest.take split).length + (rest.drop split).length), .inherit⟩,
                ⟨Γ, uniqueness, Text.withoutUniquenessAim (rest.drop split), uniquenessProof, none,
                  [], .rest, .inherit⟩] },
        pass)
    else none
  | _, _ => none

/-- `Matches.witnessUniqueBounded`, the existence's text the first `split` sentences. -/
def witnessUniqueBoundedRow (Γ : Context) (G : Term) (split : Nat) : Text → Skeleton → RowCheck
  | .mk [] none [] (.witness [t] (some (.mk rs d))) [] :: rest,
    .takeBounded value bound instantiated boundProof body (some (uniqueness, uniquenessProof)) =>
    match G.uniqueBound? with
    | some (b, _) =>
      some ({ statements := [(Γ, t, value), (Γ, b.instantiate value, bound)],
              obligations := [⟨Γ, bound, some d, boundProof, rs, none, 0⟩],
              continuations := [⟨Γ, instantiated, rest.take split, body, none, [],
                  .from ((rest.take split).length + (rest.drop split).length), .inherit⟩,
                ⟨Γ, uniqueness, Text.withoutUniquenessAim (rest.drop split), uniquenessProof, none,
                  [], .rest, .inherit⟩] },
        pass)
    | none => none
  | _, _ => none

/-- Whether a converse's supposition is framed as `iff` allows: by nothing, or `To prove the other
direction`. -/
def conversely : List Frame → Bool
  | [] | [.aim .otherDirection] => true
  | _ => false

/-- `Matches.iff`, the forward direction's text the first `split` sentences. -/
def iffRow (Γ : Context) (split : Nat) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p' (.direction true)) [] :: rest, .iff p q forward backward =>
    match rest.drop split with
    | .mk backFrames _backLead [] (.suppose q' backMode) [] :: backwardText =>
      if backMode.isConverse then
        if conversely backFrames then
          some ({ statements := [(Γ, p', p), (Γ, q', q)], reads := [backwardText.length + 1],
                  continuations := [⟨Γ.fact `this p, q, rest.take split, forward, none, [],
                      .from ((rest.take split).length + 1 + backwardText.length), .inherit⟩,
                    ⟨Γ.fact `this q, p, backwardText, backward, none, [], .rest, .inherit⟩] }, pass)
        else
          match backFrames, backward with
          | .label label :: frames, .note aliasClaim backGoal (.leaf j) body =>
            match label.factName? with
            | some name =>
              if conversely frames ∧ aliasClaim = q ∧ j = .ref (.fvar Γ.next) then
                some ({ statements := [(Γ, p', p), (Γ, q', q), (Γ.fact `this q, backGoal, p)],
                        reads := [backwardText.length + 1],
                        continuations := [⟨Γ.fact `this p, q, rest.take split, forward, none, [],
                            .from ((rest.take split).length + 1 + backwardText.length), .inherit⟩,
                          ⟨(Γ.fact `this q).factAlias name q Γ.next,
                            backGoal, backwardText, body,
                            none, [], .rest, .inherit⟩] }, pass)
              else none
            | none => none
          | _, _ => none
      else none
    | _ => none
  | .mk [.label label] none [] (.suppose p' (.direction true)) [] :: rest,
    .iff p q (.note forwardCopied forwardGoal (.leaf forwardJ) forward) backward =>
    match label.factName? with
    | some name =>
      if forwardCopied = p ∧ forwardJ = .ref (.fvar Γ.next) then
        match rest.drop split with
        | .mk backFrames _backLead [] (.suppose q' backMode) [] :: backwardText =>
          if backMode.isConverse then
            if conversely backFrames then
              some ({ statements := [(Γ, p', p), (Γ, q', q), (Γ.fact `this p, forwardGoal, q)],
                      reads := [backwardText.length + 1],
                      continuations := [⟨(Γ.fact `this p).factAlias name p Γ.next, forwardGoal,
                          rest.take split, forward, none, [],
                          .from ((rest.take split).length + 1 + backwardText.length), .inherit⟩,
                        ⟨Γ.fact `this q, p, backwardText, backward, none, [], .rest, .inherit⟩] },
                pass)
            else
              match backFrames, backward with
              | .label backLabel :: frames, .note aliasClaim backGoal (.leaf j) body =>
                match backLabel.factName? with
                | some backName =>
                  if conversely frames ∧ aliasClaim = q ∧ j = .ref (.fvar Γ.next) then
                    some ({ statements := [(Γ, p', p), (Γ, q', q), (Γ.fact `this p, forwardGoal, q),
                              (Γ.fact `this q, backGoal, p)],
                            reads := [backwardText.length + 1],
                            continuations := [⟨(Γ.fact `this p).factAlias name p Γ.next,
                                forwardGoal, rest.take split, forward, none, [],
                                .from ((rest.take split).length + 1 + backwardText.length),
                                .inherit⟩,
                              ⟨(Γ.fact `this q).factAlias backName q Γ.next,
                                backGoal, backwardText, body, none, [], .rest, .inherit⟩] }, pass)
                  else none
                | none => none
              | _, _ => none
          else none
        | _ => none
      else none
    | none => none
  | _, _ => none

/-- `Matches.iffConverse`, the forward direction's text the first `split` sentences. -/
def iffConverseRow (Γ : Context) (split : Nat) : Text → Skeleton → RowCheck
  | .mk [] none [] (.suppose p' (.direction true)) [] :: rest, .iffConverse p q forward backward =>
    some ({ statements := [(Γ, p', p)],
            continuations := [⟨Γ.fact `this p, q, rest.take split, forward, none, [],
                .from ((rest.take split).length + (rest.drop split).length), .inherit⟩,
              ⟨Γ, .pi .anonymous q p, rest.drop split, backward, none, [], .rest, .inherit⟩] }, pass)
  | .mk [.label label] none [] (.suppose p' (.direction true)) [] :: rest,
    .iffConverse p q (.note forwardCopied forwardGoal (.leaf forwardJ) forward) backward =>
    match label.factName? with
    | some name =>
      if forwardCopied = p ∧ forwardJ = .ref (.fvar Γ.next) then
        some ({ statements := [(Γ, p', p), (Γ.fact `this p, forwardGoal, q)],
                continuations := [⟨(Γ.fact `this p).factAlias name p Γ.next, forwardGoal,
                    rest.take split, forward, none, [],
                    .from ((rest.take split).length + (rest.drop split).length), .inherit⟩,
                  ⟨Γ, .pi .anonymous q p, rest.drop split, backward, none, [], .rest, .inherit⟩] },
          pass)
      else none
    | none => none
  | _, _ => none

/-- `Matches.unmarkedCloses`. -/
def unmarkedClosesRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk frames lead reasons (.claim (.mk xs links none cs)) cs'], proof =>
    if proof.closesGoal then
      some ({ continuations := [⟨Γ, G, [.mk frames lead reasons
        (.claim (.mk xs links (some .desired) cs)) cs'], proof, R.previous?, [], .rest, .inherit⟩] }, pass)
    else none
  | _, _ => none

/-- `Matches.completingClaim`. -/
def completingClaimRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | [.mk frames lead reasons (.claim (.mk xs links (some (.completing completed)) cs)) cs'], proof =>
    some ({ continuations := [⟨Γ, G, [.mk frames lead reasons
      (.claim (.mk xs links (some .desired) cs)) cs'], proof, R.previous?, [], .rest, .inherit⟩] },
      require (R.completionAllowed completed = true))
  | _, _ => none

/-- `Matches.obtain`. -/
def obtainRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | text, .obtain value equation (.split kind eliminator target erased branches) =>
    if (kind = .cases ∨ kind = .inversion) ∧ value.fact = false ∧ value.value? = none ∧
        equation.fact = true ∧ equation.value? = none ∧
        equation.type.alphaEq (.eq value.type target (.ref (.fvar Γ.next))) = true then
      some ({ continuations := [⟨Γ.afterObtain value equation, G, text,
              .split kind eliminator target erased branches, R.previous?, [], .rest, .inherit⟩] }, pass)
    else none
  | _, _ => none

/-- Move a no-op deferred unfolding across the checked obtain wrapper, preserving its places. -/
def obtainDeferredRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | text@(.mk [] none [.unfolding names places?] (.split (.cases _ _)) [] :: _),
    .unfolding G₁ G₂ [] [] (.obtain value equation (.split kind eliminator target erased branches)) =>
    if G₁ = G ∧ G₂ = G ∧ (kind = .cases ∨ kind = .inversion) ∧
        value.fact = false ∧ value.value? = none ∧ equation.fact = true ∧ equation.value? = none ∧
        equation.type.alphaEq (.eq value.type target (.ref (.fvar Γ.next))) = true then
      some ({ continuations := [⟨Γ.afterObtain value equation, G, text,
        .unfolding G G [] [] (.split kind eliminator target erased branches), R.previous?, [],
        .rest, .inherit⟩] }, require (mentionsAt Γ G names places? = true))
    else none
  | _, _ => none

/-- `Matches.asConjunction`, on the claim that the conjunction is the structure's fields'. -/
def asConjunctionRow (R : Replayable) (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk (.aim (.goal p) :: frames) lead reasons m cs :: text, .asConjunction result conjunction _ proof =>
    some ({ statements := [(Γ, result, G)],
            continuations := [⟨Γ, conjunction, .mk (.aim (.goal p) :: frames) lead reasons m cs :: text,
        proof, R.previous?, [], .rest, .inherit⟩] }, trust (.premises Γ result conjunction))
  | .mk (f :: frames) lead reasons m cs :: text, .asConjunction result conjunction _ proof =>
    if partLabel 'a' f then
      some ({ statements := [(Γ, result, G)],
              continuations := [⟨Γ, conjunction, .mk (f :: frames) lead reasons m cs :: text,
                proof, R.previous?, [], .rest, .inherit⟩] }, trust (.fields Γ result conjunction))
    else none
  | _, _ => none

/-- `Matches.parts`, each split-off part's sentences after its first as `splits` says. -/
def partsRow (R : Replayable) (Γ : Context) (G : Term) (splits : List Nat) :
    Text → Skeleton → RowCheck
  | .mk (f :: frames) lead reasons m cs :: text, proof =>
    (partsAssign splits R.previous? [] Γ G 'a' (.mk (f :: frames) lead reasons m cs) text
      proof).map fun conts => ({ continuations := conts }, pass)
  | _, _ => none

/-- `Matches.disjunction`, the cases its named patterns take as `named` says. -/
def disjunctionRow (Γ : Context) (named : List Nat) : Text → Skeleton → RowCheck
  | .mk [] none reasons (.split (.listed listed (.mk ob d))) [] :: items,
    .disjunction statement proof branches =>
    match disjunctItems Γ (statement.disjunctsN listed.length) branches (givenBranches branches)
        named [] true none items with
    | some (cases, assigned) =>
      some (Step.append
          { statements := (listed.zip (statement.disjunctsN listed.length)).map (Γ, ·),
            obligations := [⟨Γ, statement, some d, proof, reasons ++ ob, none, 0⟩],
            reads := Text.places items } cases,
        both (require ((statement.disjunctsN listed.length).length = listed.length ∧
          ∀ b ∈ branches, b.isOmitted = false)) assigned)
    | none => none
  | _, _ => none

/-- `Matches.disjunctionOf`, the cases its named patterns take as `named` says. -/
def disjunctionOfRow (Γ : Context) (named : List Nat) : Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.cases h none)) [] :: items,
    .disjunction statement (.leaf j) branches =>
    match disjunctItems Γ statement.disjuncts branches (givenBranches branches) named [] true
        none items with
    | some (cases, assigned) =>
      some (Step.append { statements := [(Γ, h, j)], reads := Text.places items } cases,
        both (require (j.emOf? = none ∧ ∀ b ∈ branches, b.isOmitted = false)) assigned)
    | none => none
  | _, _ => none

/-- `Matches.propositionCases`, whether each omitted branch's goal holds as `goalHolds` says,
the cases its named patterns take as `named` says. The text's second formula is the negation of
its first with only reducible definitions unfolded, as the reader has it (`isNegationOf`): the
proof's formulas alone would let a definition hide the negation, for which a reason is due. -/
def propositionCasesRow (Γ : Context) (goalHolds : List Bool) (named : List Nat) :
    Text → Skeleton → RowCheck
  | .mk [] none [] (.split split) [] :: items,
    .disjunction statement (.leaf (.app (.ref (.const `Classical.em)) p')) branches =>
    match split.proposition? with
    | some (p, q) =>
      match disjunctItems Γ statement.disjuncts branches (givenBranches branches) named [] true
          none items with
      | some (cases, assigned) =>
        some (Step.append
            { statements := [(Γ, p, p'), (Γ, q, p'.not)], reads := Text.places items } cases,
          both (convClaimWithin .reducible Γ q p.not)
            (both (omittedCheck Γ branches goalHolds) assigned))
      | none => none
    | none => none
  | _, _ => none

/-- An unmarked definitional context, checked against the exact names and the goal the proof
records, the goal in force up to the kernel's equality. -/
def unfoldingBeforeViewRow (R : Replayable) (Γ : Context) (G : Term) (actual : Context) :
    Text → Skeleton → RowCheck
  | .mk [] none [.unfolding names places?] (.split split) [] :: items,
    .unfolding G' unfolded [] [] body =>
    some ({ continuations := [⟨actual, unfolded, moveSentence [] (.split split) :: items, body,
      R.previous?, [], .rest, .inherit⟩] },
      both (require (split.followsUnfolding = true))
        (both (convClaim Γ G' G) (unfoldsBeforeViewCheck Γ G' names places? actual unfolded)))
  | _, _ => none

/-- Listed disjunctions, with all introduction evidence and all actual case bodies retained. -/
def disjunctionViewedRow (Γ : Context) (G : Term) (named : List Nat)
    (variants : List CaseVariant) : Text → Skeleton → RowCheck
  | .mk [] none reasons (.split (.listed listed (.mk ob d))) [] :: items, proof =>
    match disjunctionView Γ G reasons proof with
    | some ⟨normal, statement, reasonProof, branches, view, unfolding⟩ =>
      match disjunctItems Γ (statement.disjunctsN listed.length) branches (givenBranches branches)
          named [] true none items with
      | some (cases, assigned) =>
        match caseContinuations view cases.continuations variants with
        | some (actuals, viewed) =>
          some (Step.append
            { statements := (listed.zip (statement.disjunctsN listed.length)).map (Γ, ·),
              obligations := [⟨Γ, statement, some d, reasonProof, normal ++ ob, none, 0⟩],
              reads := Text.places items } { cases with continuations := actuals },
            both unfolding (both
              (require ((statement.disjunctsN listed.length).length = listed.length ∧
                ∀ b ∈ branches, b.isOmitted = false)) (both assigned viewed)))
        | none => none
      | none => none
    | none => none
  | _, _ => none

/-- Known disjunctions, with each case's own independently checked context and text. -/
def disjunctionOfViewedRow (Γ : Context) (G : Term) (named : List Nat)
    (variants : List CaseVariant) : Text → Skeleton → RowCheck
  | .mk [] none reasons (.split (.cases h none)) [] :: items, proof =>
    match disjunctionView Γ G reasons proof with
    | some ⟨[], statement, .leaf j, branches, view, unfolding⟩ =>
      match disjunctItems Γ statement.disjuncts branches (givenBranches branches) named [] true
          none items with
      | some (cases, assigned) =>
        match caseContinuations view cases.continuations variants with
        | some (actuals, viewed) =>
          some (Step.append { statements := [(Γ, h, j)], reads := Text.places items }
            { cases with continuations := actuals },
            both unfolding (both (require (j.emOf? = none ∧
              ∀ b ∈ branches, b.isOmitted = false)) (both assigned viewed)))
        | none => none
      | none => none
    | _ => none
  | _, _ => none

/-- Proposition cases retain the comparison of the text's two formulas, all omitted-case checks
and every actual continuation. -/
def propositionCasesViewedRow (Γ : Context) (G : Term) (goalHolds : List Bool)
    (named : List Nat) (variants : List CaseVariant) : Text → Skeleton → RowCheck
  | .mk [] none reasons (.split split) [] :: items, proof =>
    match split.proposition? with
    | some (p, q) =>
      match disjunctionView Γ G reasons proof with
      | some ⟨[], statement, .leaf (.app (.ref (.const `Classical.em)) p'), branches,
          view, unfolding⟩ =>
        match disjunctItems Γ statement.disjuncts branches (givenBranches branches) named [] true
            none items with
        | some (cases, assigned) =>
          match caseContinuations view cases.continuations variants with
          | some (actuals, viewed) =>
            some (Step.append
              { statements := [(Γ, p, p'), (Γ, q, p'.not)], reads := Text.places items }
              { cases with continuations := actuals },
              both unfolding (both (convClaimWithin .reducible Γ q p.not)
                (both (omittedCheck Γ branches goalHolds) (both assigned viewed))))
          | none => none
        | none => none
      | _ => none
    | none => none
  | _, _ => none

/-- `Matches.unfoldingCases`. -/
def unfoldingCasesRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [.unfolding names places?] (.split split) [] :: items,
    .unfolding G' unfolded erased restated body =>
    some ({ continuations := [⟨(Γ.erase erased).withBinds [] restated, unfolded,
              moveSentence [] (.split split) :: items, body, none, [], .rest, .inherit⟩] },
      both (require (split.followsUnfolding = true)) (both (convClaim Γ G' G)
        (unfoldsBeforeCheck Γ G' names places? erased (restated.map fun b => (b.name, b.type))
          unfolded)))
  | _, _ => none

/-- A conjunction split introduced by the current part's label, before its written aim. -/
def partTailRow (R : Replayable) (Γ : Context) (split : Nat) : Text → Skeleton → RowCheck
  | head :: more, .parts first second firstProof restProof =>
    match R.part? with
    | some (c, _) =>
      let part : Block := ⟨some (partLabelName c), Γ, head :: more.take split⟩
      some ({ continuations := [⟨Γ, first, head :: more.take split, firstProof, R.previous?, [],
          .from ((more.take split).length + (more.drop split).length + 1), .part c⟩,
        ⟨Γ.fact (partName c) first, second, more.drop split, restProof, some part,
          [part], .rest, .part (nextPart c)⟩] }, pass)
    | none => none
  | _, _ => none

/-- `Matches.aimPart`, the aim's text the first `split` sentences after its own. -/
def aimPartRow (R : Replayable) (Γ : Context) (split : Nat) : Text → Skeleton → RowCheck
  | .mk (.aim (.goal p) :: frames) lead reasons m cs :: more,
    .parts first second firstProof restProof =>
    some ({ statements := [(Γ, p, first)],
            continuations := [⟨Γ, first, .mk frames lead reasons m cs :: more.take split,
                firstProof, R.previous?, [],
                .from ((more.take split).length + (more.drop split).length + 1), .inherit⟩,
              ⟨Γ.fact `this first, second, more.drop split, restProof, none, [], .rest, .inherit⟩] }, pass)
  | _, _ => none

/-- `Matches.aimClaim`, the aim's text the first `split` sentences after its own. -/
def aimClaimRow (R : Replayable) (Γ : Context) (G : Term) (split : Nat) :
    Text → Skeleton → RowCheck
  | .mk (.aim (.goal p) :: frames) lead reasons m cs :: more, .note claim G' proof rest =>
    some ({ statements := (Γ, G', G) :: [(Γ, p, claim)], uses := [(rest, Γ.next)],
            continuations :=
              [⟨Γ, claim, .mk frames lead reasons m cs :: more.take split, proof, R.previous?,
                  [], .from ((more.take split).length + (more.drop split).length + 1), .inherit⟩,
                ⟨Γ.fact `this claim, G', more.drop split, rest, none, [], .rest, .inherit⟩] }, pass)
  | _, _ => none

/-- `Matches.aimOtherDirection`, the aim's text the first `split` sentences after its own, the fact
stating a direction the entry at `index`. -/
def aimOtherDirectionRow (R : Replayable) (Γ : Context) (G : Term) (split index : Nat)
    (inOrder : Bool) : Text → Skeleton → RowCheck
  | .mk (.aim .otherDirection :: frames) lead reasons m cs :: more, .note claim G' proof rest =>
    match G, Γ[index]? with
    | .app (.app (.app (.ref (.const `Eq)) _) a) b, some e =>
      match e.type.sides?, e.type.reversed? with
      | some (x, y), some reversed =>
        if e.kind = .fact then
          some ({ statements := (Γ, G', G) :: [(Γ, reversed, claim)], uses := [(rest, Γ.next)],
                  continuations := [⟨Γ, claim, .mk frames lead reasons m cs :: more.take split,
                      proof, R.previous?, [],
                      .from ((more.take split).length + (more.drop split).length + 1), .inherit⟩,
                    ⟨Γ.fact `this claim, G', more.drop split, rest, none, [], .rest, .inherit⟩] },
            if inOrder then both (convClaim Γ x a) (convClaim Γ y b)
            else both (convClaim Γ x b) (convClaim Γ y a))
        else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- `Matches.statedMotive`. -/
def statedMotiveRow (Γ : Context) (G : Term) : Text → Skeleton → RowCheck
  | .mk [] none [] (.split (.statedMotive k state start last)) [] ::
      .mk [] none [] (.split (.motiveCase (.start a) firstText)) [] ::
      .mk [] none [] (.split (.motiveCase (.next jName) stepText)) [] :: restText,
    .statedMotive start' last' state' [firstBind] firstGoal firstProof (j :: facts) stepGoal
      stepProof finishFact finish =>
    if firstBind.fact = true ∧ j.fact = false ∧ facts.length = 3 ∧ (∀ b ∈ facts, b.fact = true) then
      some ({ statements := [(Γ, start, start'), (Γ, last, last'),
                (Γ, .lam k (.ref (.const `Nat)) state, state'), (Γ, a, start')],
              reads := [restText.length + 2, restText.length + 1],
              continuations := [⟨Γ.fact `this firstBind.type, firstGoal, firstText, firstProof, none,
                  [], .block (restText.length + 2) 0, .inherit⟩,
                ⟨Γ.withBinds [jName, `this, `this, motiveHypothesisName jName] (j :: facts),
                  stepGoal, stepText, stepProof, none, [], .block (restText.length + 1) 0,
                  .inherit⟩,
                ⟨Γ.fact `this finishFact, G, restText, finish, none, [], .rest, .inherit⟩] },
            pass)
    else none
  | _, _ => none

/-! ## The ending rows over a claim's body, and the layers -/

/-- `Matches.claimNote`. -/
def claimNoteRow (R : Replayable) (Γ : Context) (G : Term) (body? : Option Text) :
    Text → Skeleton → RowCheck
  | .mk [] none [] m [] :: text, .note claim G' proof rest =>
    match claimBody? R Γ body? m claim proof with
    | some b =>
      match b.ending? with
      | none =>
        some (b.step.append
          { statements := [(Γ, G', G)], uses := [(rest, Γ.next)],
            continuations := [⟨b.fact, G', text, rest, b.block?, [], .rest, .inherit⟩],
            restUses := [0] }, pass)
      | some _ => none
    | none => none
  | _, _ => none

/-- `Matches.claimCloses`, `claimClosesSymm` and `claimClosesWith`, by the proof's closing rule. -/
def claimClosesRow (R : Replayable) (Γ : Context) (G : Term) (body? : Option Text) :
    Text → Skeleton → RowCheck
  | [.mk [] none [] m []], .closes claim G' proof =>
    match claimBody? R Γ body? m claim proof with
    | some b =>
      if b.closes then some (b.step.append { statements := [(Γ, claim, G'), (Γ, G', G)] }, pass)
      else none
    | none => none
  | [.mk [] none [] m []], .closesSymm claim G' proof =>
    match claimBody? R Γ body? m claim proof with
    | some b =>
      if b.closes then some (b.step.append { statements := [(Γ, G', G)] }, pass)
      else none
    | none => none
  | [.mk [] none [] m []], .closesWith claim G' bridge proof =>
    match claimBody? R Γ body? m claim proof with
    | some b =>
      if b.closes then
        some (b.step.append { statements := [(Γ, G', G)] },
          trust (.derives Γ `Arta.Claims.closing [] [claim, G'] [] (.arrow claim G') bridge))
      else none
    | none => none
  | _, _ => none

/-- `Matches.claimContradiction`. -/
def claimContradictionRow (R : Replayable) (Γ : Context) (G : Term) (body? : Option Text) :
    Text → Skeleton → RowCheck
  | [.mk [] none [] m []], .contradiction claim G' proof absurd =>
    match claimBody? R Γ body? m claim proof with
    | some b =>
      match b.ending? with
      | some (.contradiction against (.mk absurdReasons absurdD)) =>
        some (b.step.append
          { statements := [(Γ, G', G)],
            obligations := [⟨Γ.fact `this claim, .falsity, some absurdD, absurd,
              .cited against :: absurdReasons, none, b.slots⟩],
            uses := [(absurd, Γ.next)] }, pass)
      | _ => none
    | none => none
  | _, _ => none

/-- `Matches.reason`, its base row's check `base` read on the sentence without its first
reason. -/
def reasonLayer (base : Text → RowCheck) : Text → RowCheck
  | .mk [] none (r :: rs) m [] :: text =>
    if r.checked then
      match base (.mk [] none rs m [] :: text) with
      | some (s, premises) =>
        if s.primary ≠ [] ∧ s.continuations.all (·.withinTail text.length) = true then
          some (s.addReason r, premises)
        else none
      | none => none
    else none
  | _ => none

/-- The check of a reason with a proof (`ProofReason`), as `why` says it holds: the name the
move's obligations know it by, the facts it hides from them, and the check of its premises; none
if `why` is not of the reason's kind. -/
def proofReasonCheck (sig : Signature) (Γ : Context) :
    Reason → Term → Term → ProofWhy → Option (Lean.Name × List Nat × Check)
  | .fact p, _, _, .known known => some (.num `reason 1, [], knownCheck Γ p known)
  | .derived op variables operands on selection, reason, reasonProof, .operation latest? =>
    let latest := Γ.equationIds (on.countP Option.isNone) latest?
    match operatedOn sig Γ on (Γ.equationsAt latest) with
    | some sources =>
      some (`this, hiddenBy sources,
        both (trust (.latestEquations Γ latest selection))
          (trust (.derives Γ op variables operands sources reason reasonProof)))
    | none => none
  | _, _, _, _ => none

/-- `Matches.reasoned`, its base row's check `base` read, in the context with the reason, on the
sentence without it and the move's proof under `Rule.because`. -/
def reasonedLayer (sig : Signature) (aux : Auxiliaries) (Γ : Context) (why : ProofWhy)
    (base : Context → Text → Skeleton → RowCheck) : Text → Skeleton → RowCheck
  | .mk frames none (r :: rs) m [] :: text, .because reason reasonProof body =>
    match proofReasonCheck sig Γ r reason reasonProof why with
    | some (name, hidden, check) =>
      match base (Γ.fact name reason) (.mk frames none rs m [] :: text) body with
      | some (s, premises) =>
        if s.primary ≠ [] ∧ s.avoids aux hidden = true ∧
            s.continuations.all (·.withinTail text.length) = true then
          some (s.reasonedBy aux Γ r reason reasonProof hidden body, both check premises)
        else none
      | none => none
    | none => none
  | _, _ => none

/-- `Matches.labeled`, its base row's check `base` read on the sentence without its label. -/
def labeledLayer (aux : Auxiliaries) (base : Text → RowCheck) : Text → RowCheck
  | .mk (.label l :: frames) lead rs m cs :: text =>
    match l.factName? with
    | some name =>
      match base (.mk frames lead rs m cs :: text) with
      | some (s, premises) =>
        if s.continuations.all (·.withinTail text.length) = true then
          match s.labelFact aux name with
          | some s' => some (s', premises)
          | none => none
        else none
      | none => none
    | none => none
  | _ => none

/-- `Matches.aside`, its base row's check `base` read on the sentence without `Remark:`. -/
def asideLayer (base : Text → RowCheck) : Text → RowCheck
  | .mk (.aside :: frames) lead rs m cs :: text =>
    match base (.mk frames lead rs m cs :: text) with
    | some (s, premises) =>
      if s.restUses ≠ [] ∧ s.continuations.all (·.withinTail text.length) = true then
        some (s.dropRestUses, premises)
      else none
    | none => none
  | _ => none

/-- The row the certificate names, checked, a replay at the text's beginning naming what `R`
holds. -/
def checkRow (sig : Signature) (aux : Auxiliaries) (R : Replayable) (Γ : Context) (G : Term)
    (text : Text) (proof : Skeleton) : Row → RowCheck
  | .caseTexts base bodies =>
    match checkRow sig aux R Γ G text proof base with
    | none => none
    | some (step, premises) => (step.caseTexts? Γ.next bodies).map (·, premises)
  | .copyUse base choice =>
    match checkRow sig aux R Γ G text proof base with
    | none => none
    | some (step, premises) => match Step.copyUse aux Γ proof step choice with
      | none => none
      | some (copied, part, claim) =>
        some (copied, both premises (convClaimWithin .default Γ part claim))
  | .prepared => preparedRow R Γ G text proof
  | .claimNote body? => claimNoteRow R Γ G body? text proof
  | .claimCloses body? => claimClosesRow R Γ G body? text proof
  | .claimContradiction body? => claimContradictionRow R Γ G body? text proof
  | .reason base => reasonLayer (fun t => checkRow sig aux R Γ G t proof base) text
  | .labeled base => labeledLayer aux (fun t => checkRow sig aux R Γ G t proof base) text
  | .aside base => asideLayer (fun t => checkRow sig aux R Γ G t proof base) text
  | .reasoned why base =>
    reasonedLayer sig aux Γ why (fun Γ' t p => checkRow sig aux R Γ' G t p base) text proof
  | .ifDesired => ifDesiredRow Γ G text proof
  | .desiredImplicit => desiredImplicitRow Γ G text proof
  | .contradicts => contradictsRow Γ G text proof
  | .exist => existRow Γ G text proof
  | .existSeveral => existSeveralRow Γ G text proof
  | .existEach => existEachRow Γ G text proof
  | .suffices => sufficesRow Γ G text proof
  | .sufficesExtensionality => sufficesExtensionalityRow Γ G text proof
  | .sufficesByDefinition => sufficesByDefinitionRow Γ G text proof
  | .remainsConjunct index knownFirst => remainsConjunctRow Γ G index knownFirst text proof
  | .introduce => introduceRow Γ text proof
  | .introduceSuch => introduceSuchRow Γ text proof
  | .introduceSuchDep => introduceSuchDepRow Γ text proof
  | .define => defineRow Γ G text proof
  | .defineFact => defineFactRow Γ G text proof
  | .defineBy => defineByRow Γ G text proof
  | .defineUnique => defineUniqueRow Γ G text proof
  | .witness => witnessRow Γ G text proof
  | .witnessBounds actual => witnessBoundsRow Γ G actual text proof
  | .witnessUnique split => witnessUniqueRow Γ G split text proof
  | .witnessUniqueBounded split => witnessUniqueBoundedRow Γ G split text proof
  | .suppose => supposeRow Γ text proof
  | .supposeDep => supposeDepRow Γ text proof
  | .supposeCase => supposeCaseRow Γ G text proof
  | .withoutLoss index => withoutLossRow aux Γ index text proof
  | .supposeContrary => supposeContraryRow Γ text proof
  | .byContradiction => byContradictionRow Γ G text proof
  | .iff split => iffRow Γ split text proof
  | .iffConverse split => iffConverseRow Γ split text proof
  | .unmarkedCloses => unmarkedClosesRow R Γ G text proof
  | .completingClaim => completingClaimRow R Γ G text proof
  | .substitute => substituteRow Γ text proof
  | .substituteKnown => substituteKnownRow Γ text proof
  | .substituteMoreKnown => substituteMoreKnownRow Γ text proof
  | .substituteBundle => substituteBundleRow Γ text proof
  | .substituteBundleInline => substituteBundleInlineRow Γ text proof
  | .parts splits => partsRow R Γ G splits text proof
  | .asConjunction => asConjunctionRow R Γ G text proof
  | .completes => completesRow R Γ G text proof
  | .consequence => consequenceRow R Γ G text proof
  | .block => blockRow R Γ G text proof
  | .cases taken goal? => casesRow sig Γ G taken goal? text proof
  | .induction taken => inductionRow sig aux Γ taken text proof
  | .inductionAlong => inductionAlongRow Γ text proof
  | .inversion taken goal? => inversionRow Γ G taken goal? text proof
  | .computation taken => computationRow Γ taken text proof
  | .simultaneous claimed taken => simultaneousRow sig aux Γ claimed taken text proof
  | .simultaneousParts claimed taken => simultaneousPartsRow aux Γ G claimed taken text proof
  | .disjunction named => disjunctionRow Γ named text proof
  | .disjunctionOf named => disjunctionOfRow Γ named text proof
  | .propositionCases goalHolds named => propositionCasesRow Γ goalHolds named text proof
  | .disjunctionViews .listed named variants => disjunctionViewedRow Γ G named variants text proof
  | .disjunctionViews .known named variants => disjunctionOfViewedRow Γ G named variants text proof
  | .disjunctionViews (.proposition goals) named variants =>
    propositionCasesViewedRow Γ G goals named variants text proof
  | .unfoldingCases => unfoldingCasesRow Γ G text proof
  | .unfoldingBeforeView actual => unfoldingBeforeViewRow R Γ G actual text proof
  | .partTail split => partTailRow R Γ split text proof
  | .aimPart split => aimPartRow R Γ split text proof
  | .aimClaim split => aimClaimRow R Γ G split text proof
  | .aimRestate => aimRestateRow R Γ G text proof
  | .aimNothing => aimNothingRow R Γ G text proof
  | .aimOtherDirection split index inOrder =>
    aimOtherDirectionRow R Γ G split index inOrder text proof
  | .inductionClause original => inductionClauseRow R Γ G original text proof
  | .conditionSuppose split => conditionSupposeRow R Γ G split text proof
  | .aimCondition => aimConditionRow R Γ G text proof
  | .impliedClaim => impliedClaimRow R Γ G text proof
  | .impliedCompleting => impliedCompletingRow R Γ G text proof
  | .impliedCloses => impliedClosesRow R Γ G text proof
  | .conditionsClosed => conditionsClosedRow Γ G text proof
  | .shown => shownRow R Γ G text proof
  | .lead => leadRow R Γ G text proof
  | .obtain => obtainRow R Γ G text proof
  | .obtainDeferred => obtainDeferredRow R Γ G text proof
  | .statedMotive => statedMotiveRow Γ G text proof

/-! ## What every step asserts -/

/-- What the checker calls to check a block or a continuation: what a replay at its beginning
may name, its context, goal, text, proof, and derivation. -/
abbrev Recur := Replayable → Context → Term → Text → Skeleton → Derivation → Check

/-- Replay the explicitly cited contradiction, retaining its operands and exact proof. -/
def citedContradictionCheck (sig : Signature) (Γ : Context) (against : List Cited)
    (statement proof : Term) : Check :=
  match contradictionTerms sig Γ against with
  | some operands => trust (.derives Γ `Arta.Claims.contradiction [] operands [] statement proof)
  | none => none

/-- The check that an obligation is discharged as the text says (`Discharges`): a justification
is the proof's leaf, a draft's proof is a leaf, a block corresponds by its own derivation, and
what inspection found is a leaf, on the claim that the statement is evident. An obligation the
text discharges with nothing, `.implied`, is refused: no rule discharges it. If `complete`, a
draft is refused too, so that every discharge is written (`Complete`). A cited contradiction
instead replays its explicit opponents against the exact leaf proof. -/
def dischargeCheck (sig : Signature) (recur : Recur) (complete : Bool) (R : Replayable) (o : Obligated)
    (block? : Option Derivation) : Check :=
  match o.discharge?, block? with
  | none, _ => pass
  | some (.term j), _ =>
    match o.proof with
    | .leaf j' => require (j' = j)
    | _ => none
  | some .draft, _ =>
    if complete then none
    else
      match o.proof with
      | .leaf _ => pass
      | _ => none
  | some (.block body), some d => recur R o.ctx o.statement body o.proof d
  | some (.block _), none => none
  | some .implied, _ => none
  | some .inspection, _ =>
    match o.proof with
    | .leaf _ => trust (.evident o.ctx o.statement)
    | _ => none
  | some (.citedContradiction against), _ =>
    match o.proof with
    | .leaf proof => citedContradictionCheck sig o.ctx against o.statement proof
    | _ => none

/-- The check of each obligation's discharge, the blocks' derivations in order, a missing one read
as `none`. -/
def dischargesCheck (sig : Signature) (recur : Recur) (complete : Bool) (R : Replayable) :
    List Obligated → List (Option Derivation) → Check
  | [], _ => pass
  | o :: os, blocks =>
    both (dischargeCheck sig recur complete R o (blocks.headD none))
      (dischargesCheck sig recur complete R os blocks.tail)

/-- The check of each obligation's reasons, the witnesses in order, a missing list read as
empty. -/
def obligationReasonsCheck (sig : Signature) (aux : Auxiliaries)
    (os : List Obligated) (ws : List (List ReasonWitness))
    (group : Option InductionGroup := none) : Check := match os, ws with
  | [], _ => pass
  | o :: os, ws =>
    both (reasonsCheck sig aux (group := group) o.ctx (o.argument?.getD o.ctx) o.statement o.proof
        (o.reasons.any Reason.cites) o.reasons (ws.headD []))
      (obligationReasonsCheck sig aux (group := group) os ws.tail)

/-- The check of each continuation of the step `s`, by the derivations in order, one for each, each
handed what a replay at its beginning may name and the goals outside it (`Replayable.into`). -/
def continuationsCheck (recur : Recur) (R : Replayable) (s : Step) :
    List Continuation → List Derivation → Check
  | [], [] => pass
  | c :: cs, d :: ds =>
    both (recur (R.into s c) c.ctx c.goal c.text c.proof d) (continuationsCheck recur R s cs ds)
  | _, _ => none

/-- The check of what `Corr.step` asserts of a step `s`, beside its row: its statements'
comparisons, each a trusted claim; its obligations' discharges and reasons; its uses, decided;
and its continuations. -/
def stepCheck (recur : Recur) (complete : Bool) (sig : Signature) (aux : Auxiliaries)
    (R : Replayable) (s : Step) (blocks : List (Option Derivation))
    (reasons : List (List ReasonWitness)) (continuations : List Derivation) : Check :=
  both (all (fun p => convClaim p.1 p.2.1 p.2.2) s.statements)
    (both (dischargesCheck sig recur complete (R.block s) s.obligations blocks)
      (both (obligationReasonsCheck sig aux (group := R.inductionGroup?) s.obligations reasons)
        (both (require (∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true))
          (continuationsCheck recur R s s.continuations continuations))))

/-- The checker, walking a derivation at most `fuel` deep, refusing drafts if `complete`. -/
def checkWith (sig : Signature) (aux : Auxiliaries) (complete : Bool) : Nat → Recur
  | 0 => fun _ _ _ _ _ _ => none
  | fuel + 1 => fun R Γ G text proof d =>
    match d with
    | .step row blocks reasons continuations =>
      match checkRow sig aux R Γ G text proof row with
      | some (s, premises) =>
        both premises
          (stepCheck (checkWith sig aux complete fuel) complete sig aux R s blocks reasons
            continuations)
      | none => none

end Checker

open Checker in
/-- The checker: that the text corresponds to the proof in the context `Γ` and the goal `G`, by
the derivation `d`, on the trusted claims it returns; or none. If `complete`, also that every
obligation is discharged by a written justification (`Complete`), a draft refused. -/
def checkDerivation (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term) (text : Text)
    (proof : Skeleton) (d : Derivation) (complete : Bool := false) :
    Option (List TrustedClaim) :=
  checkWith sig aux complete d.depth {} Γ G text proof d

/-- The checker on a certificate: its derivation checked, completeness too if `complete`, and the
trusted claims it needs exactly those the certificate asserts, each with the discharger for its
kind; the certificate's assertions, or none. The version must be this format's. -/
def Certificate.check (sig : Signature) (aux : Auxiliaries) (cert : Certificate)
    (complete : Bool := false) : Option (List Assertion) :=
  if cert.version = 1 ∧ cert.assertions.all Assertion.wellFormed = true then
    match checkDerivation sig aux cert.context cert.goal cert.text cert.skeleton
        cert.derivation complete with
    | some needed =>
      if (∀ c ∈ needed, ∃ a ∈ cert.assertions, a.claim = c) ∧
          (∀ a ∈ cert.assertions, a.claim ∈ needed) then
        some cert.assertions
      else none
    | none => none
  else none

end ArtaSemantics
