import ArtaSemantics.Checker

/-!
# The checker's soundness

If the checker accepts a derivation, on trusted claims each of which holds under the judgments
`J`, the text corresponds to the proof under `J` (`checkDerivation_sound`), and so for a
certificate (`Certificate.check_sound`). The proof is by induction on the checker's fuel, the
derivation's depth: each row's check yields its row of `Matches` (`checkRow_sound`), and what every
step asserts, its statements, discharges, reasons, uses, and continuations, are the premises of
`Corr.step` (`stepCheck_sound`). It holds for every `J`, as the relation is stated for every
interpretation of what it trusts.
-/

namespace ArtaSemantics.Checker

open ArtaSemantics

/-! ## Sound checks -/

/-- A check is sound for `P` under `J`: if it accepts, on claims that all hold under `J`, then `P`
holds. -/
def Sound (J : Judgments) (c : Check) (P : Prop) : Prop :=
  ∀ claims, c = some claims → (∀ t ∈ claims, t.Holds J) → P

variable {J : Judgments}

/-- A check that accepts outright is sound for whatever holds. -/
theorem pass_sound {P : Prop} (h : P) : Sound J pass P := fun _ _ _ => h

/-- A check that refuses is sound for anything. -/
theorem none_sound {P : Prop} : Sound J none P := fun _ h => nomatch h

/-- A trusted claim's check is sound for the claim. -/
theorem trust_sound {t : TrustedClaim} : Sound J (trust t) (t.Holds J) := by
  intro claims h holds
  cases h
  exact holds t (List.mem_singleton_self t)

/-- A comparison's check is sound for the comparison: by reflexivity, if the terms are the same,
and as a trusted claim otherwise. -/
theorem convClaim_sound {Γ : Context} {a b : Term} : Sound J (convClaim Γ a b) (J.conv Γ a b) := by
  unfold convClaim
  split
  · rename_i same
    subst same
    exact pass_sound (J.conv_refl Γ a)
  · exact trust_sound

theorem convClaimWithin_sound {cap : Transparency} {Γ : Context} {a b : Term} : Sound J (convClaimWithin cap Γ a b) (J.conv Γ a b) := by
  unfold convClaimWithin
  split
  · rename_i same
    subst same
    exact pass_sound (J.conv_refl Γ a)
  · exact trust_sound

/-- A decided premise's check is sound for the premise. -/
theorem require_sound {p : Prop} [Decidable p] : Sound J (require p) p := by
  intro claims h _
  unfold require at h
  split at h
  · assumption
  · cases h

/-- Two checks together are sound for both their premises. -/
theorem both_sound {a b : Check} {P Q : Prop} (ha : Sound J a P) (hb : Sound J b Q) :
    Sound J (both a b) (P ∧ Q) := by
  intro claims h holds
  match a, b, h with
  | some x, some y, h =>
    cases h
    exact ⟨ha x rfl fun t mem => holds t (List.mem_append_left y mem),
      hb y rfl fun t mem => holds t (List.mem_append_right x mem)⟩
  | none, _, h => nomatch h
  | some _, none, h => nomatch h

/-- A check sound for `P` is sound for what `P` implies. -/
theorem Sound.mono {c : Check} {P Q : Prop} (h : Sound J c P) (f : P → Q) : Sound J c Q :=
  fun claims found holds => f (h claims found holds)

/-- A replay claim retains exactly the explicit opponents and the kernel proof. -/
theorem citedContradictionCheck_sound {sig : Signature} {Γ : Context} {against : List Cited}
    {φ j : Term} :
    Sound J (citedContradictionCheck sig Γ against φ j) (CitedContradiction J sig Γ against φ j) := by
  unfold citedContradictionCheck
  split
  · rename_i operands found
    exact trust_sound.mono fun derived => ⟨operands, found, derived⟩
  · exact none_sound

/-- The checks of a list's elements together are sound for each element's premise. -/
theorem all_sound {α : Type} {f : α → Check} {P : α → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, Sound J (f x) (P x)) →
      Sound J (all f xs) (∀ x ∈ xs, P x)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | x :: xs, each =>
    (both_sound (each x (List.mem_cons_self ..))
      (all_sound fun y mem => each y (List.mem_cons_of_mem x mem))).mono
      fun ⟨px, pxs⟩ y mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ px
        | inr later => exact pxs y later

/-- Split a row's check `h` into the cases it accepts, closing those it refuses. -/
syntax "split_row " ident : tactic

/-- `split_row h` splits every `match` and `if` of `h`, closing the cases that refute it. -/
macro_rules
  | `(tactic| split_row $h:ident) =>
    `(tactic| repeat' (split at $h:ident <;> try contradiction))

/-! ## Names and references -/

/-- What `denotes?` finds, the name denotes. -/
theorem denotes?_sound {sig : Signature} {Γ : Context} {x : Lean.Name} {r : Ref}
    (h : denotes? sig Γ x = some r) : Denotes sig Γ x r := by
  unfold denotes? at h
  split at h
  · rename_i isThis
    subst isThis
    cases found : Γ.thisFact? with
    | none => simp [found] at h
    | some e =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst h
      exact .latestFact found
  · rename_i notThis
    split at h
    · rename_i e found
      split at h
      · cases h
      · cases h
        exact .inContext notThis found ‹_›
    · rename_i found
      split at h
      · cases h
        exact .inSignature notThis found ‹_›
      · cases h

/-- What `definitionCited?` finds, `the definition of x` cites. -/
theorem definitionCited?_sound {sig : Signature} {Γ : Context} {x : Lean.Name} {r : Ref}
    (h : definitionCited? sig Γ x = some r) : DefinitionCited sig Γ x r := by
  unfold definitionCited? at h
  split at h
  · rename_i notDefined
    split at h
    · rename_i e property
      cases h
      exact .property notDefined property
    · rename_i noProperty
      split at h
      · rename_i c library
        cases h
        exact .library notDefined noProperty library
      · rename_i noLibrary
        split at h
        · cases h
          exact .definition notDefined noProperty noLibrary ‹_›
        · cases h
  · split at h
    · rename_i e equation
      split at h
      · cases h
        exact .equation equation ‹_›
      · cases h
    · cases h

/-! ## Reasons -/

variable {sig : Signature} {aux : Auxiliaries}

/-- If `latestFactUsed` holds, the proof uses the latest fact. -/
theorem latestFactUsed_sound {Γ : Context} {proof : Skeleton}
    (h : latestFactUsed aux Γ proof = true) :
    ∃ e, Γ.latestFact? = some e ∧ proof.usesCited aux Γ (.fvar e.id) = true := by
  unfold latestFactUsed at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- If `latestEquationUsed` holds, the proof uses the latest equation. -/
theorem latestEquationUsed_sound {Γ : Context} {proof : Skeleton}
    (h : latestEquationUsed aux Γ proof = true) :
    ∃ e, Γ.latestEquation? = some e ∧ proof.usesCited aux Γ (.fvar e.id) = true := by
  unfold latestEquationUsed at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- The check of `By definition` is sound for `ByDefinition`. -/
theorem byDefinitionCheck_sound :
    ∀ (why : ByDefinitionWitness) (Γ : Context) (claim : Term),
      Sound J (byDefinitionCheck Γ claim why) (ByDefinition J Γ claim)
  | .fact i, Γ, claim => by
    dsimp only [byDefinitionCheck]
    split
    · rename_i e found
      exact (both_sound require_sound convClaim_sound).mono fun ⟨kind, conv⟩ =>
        .fact (List.mem_of_getElem? found) kind conv
    · exact none_sound
  | .truth, Γ, claim => by
    dsimp only [byDefinitionCheck]
    exact convClaim_sound.mono .truth
  | .equation, Γ, claim => by
    dsimp only [byDefinitionCheck]
    split
    · exact convClaim_sound.mono .equation
    · exact none_sound
  | .equivalence, Γ, claim => by
    dsimp only [byDefinitionCheck]
    split
    · exact convClaim_sound.mono .equivalence
    · exact none_sound
  | .conjunction left right, Γ, claim => by
    dsimp only [byDefinitionCheck]
    split
    · exact (both_sound (byDefinitionCheck_sound left _ _)
        (byDefinitionCheck_sound right _ _)).mono fun ⟨a, b⟩ => .conjunction a b
    · exact none_sound
  | .everyValue body, Γ, claim => by
    dsimp only [byDefinitionCheck]
    split
    · exact (byDefinitionCheck_sound body _ _).mono .everyValue
    · exact none_sound
  | .underHypothesis body, Γ, claim => by
    dsimp only [byDefinitionCheck]
    split
    · exact (both_sound trust_sound (byDefinitionCheck_sound body _ _)).mono
        fun ⟨isProp, holds⟩ => .underHypothesis isProp holds
    · exact none_sound

/-- The check of `That is` is sound for its restatement of the latest fact. -/
theorem restatementCheck_sound {Γ argument : Context} {claim : Term} {w : ReasonWitness} :
    Sound J (restatementCheck Γ argument claim w)
      (∃ e, argument.latestFact? = some e ∧
        (J.conv Γ e.type claim ∨
          ∃ α a b, e.type = .eq α a b ∧ J.conv Γ (.eq α b a) claim)) := by
  unfold restatementCheck
  split
  · split
    · rename_i e found
      exact convClaim_sound.mono fun conv => ⟨e, found, .inl conv⟩
    · exact none_sound
  · split
    · rename_i e found
      split
      · rename_i α a b equation
        exact convClaim_sound.mono fun conv => ⟨e, found, .inr ⟨α, a, b, equation, conv⟩⟩
      · exact none_sound
    · exact none_sound
  · exact none_sound

/-- The check of one citation is sound for what citing it asserts. -/
theorem citedCheck_sound {group : Option InductionGroup} {Γ argument : Context} {claim : Term} {proof : Skeleton} {cites : Bool} :
    ∀ x : Cited, Sound J (citedCheck sig aux (group := group) Γ proof x)
      (ReasonHolds J sig aux (group := group) Γ argument claim proof cites (.cited [x]))
  | .result name => by
    dsimp only [citedCheck]
    split
    · rename_i r found
      refine require_sound.mono fun used => ?_
      intro y mem
      cases List.mem_singleton.1 mem
      exact ⟨r, denotes?_sound found, used⟩
    · exact none_sound
  | .inductionHypotheses none => by
    refine require_sound.mono fun holds => ?_
    intro y mem
    cases List.mem_singleton.1 mem
    exact holds
  | .inductionHypotheses (some field) => by
    refine require_sound.mono fun holds => ?_
    intro y mem
    cases List.mem_singleton.1 mem
    exact holds
  | .definitionOf names => by
    refine (all_sound (P := fun x => ∃ r, DefinitionCited sig Γ x r ∧ proof.usesDefinition aux r = true)
      fun x _ => ?_).mono fun each => ?_
    · split
      · rename_i r found
        exact require_sound.mono fun used => ⟨r, definitionCited?_sound found, used⟩
      · exact none_sound
    · intro y mem
      cases List.mem_singleton.1 mem
      exact each
  | .term t => by
    refine require_sound.mono fun holds => ?_
    intro y mem
    cases List.mem_singleton.1 mem
    exact holds

/-- The check that a proof is a known fact's, or a conjunct's, is sound for `KnownProof`. -/
theorem knownProofCheck_sound {Γ : Context} (p φ : Term) :
    Sound J (knownProofCheck Γ p φ) (KnownProof J Γ p φ) := by
  fun_induction knownProofCheck Γ p φ with
  | case1 k φ e found =>
    exact (both_sound require_sound convClaim_sound).mono fun ⟨fact, conv⟩ =>
      .fact found fact conv
  | case2 => exact none_sound
  | case3 a b q φ ih =>
    exact (both_sound ih convClaim_sound).mono fun ⟨known, conv⟩ => .left known conv
  | case4 a b q φ ih =>
    exact (both_sound ih convClaim_sound).mono fun ⟨known, conv⟩ => .right known conv
  | case5 => exact none_sound


/-- The check of a reason is sound for what it asserts (`ReasonHolds`). -/
theorem reasonCheck_sound {group : Option InductionGroup} {Γ argument : Context} {claim : Term} {proof : Skeleton} {cites : Bool} :
    ∀ (r : Reason) (w : ReasonWitness),
      Sound J (reasonCheck sig aux (group := group) Γ argument claim proof cites r w)
        (ReasonHolds J sig aux (group := group) Γ argument claim proof cites r)
  | .word .note, _ => pass_sound trivial
  | .word .consequence, _ => require_sound
  | .word (.latest false), _ =>
    (both_sound require_sound require_sound).mono fun ⟨used, mentions⟩ =>
      ⟨latestFactUsed_sound used, mentions⟩
  | .word (.latest true), _ => require_sound.mono latestEquationUsed_sound
  | .word .clearly, _ => trust_sound
  | .word .recall, w => by
    dsimp only [reasonCheck]
    split
    · exact pass_sound (.inr ‹_›)
    · split
      · split
        · rename_i e found
          exact (both_sound require_sound convClaim_sound).mono fun ⟨isFact, conv⟩ =>
            .inl ⟨e, List.mem_of_getElem? found, isFact, conv⟩
        · exact none_sound
      · exact none_sound
  | .word .restatement, _ =>
    (both_sound restatementCheck_sound require_sound).mono fun ⟨restates, mentions⟩ =>
      ⟨restates, mentions⟩
  | .word .definition, w => by
    dsimp only [reasonCheck]
    split
    · exact byDefinitionCheck_sound _ _ _
    · exact none_sound
  | .word .induction, _ => require_sound
  | .cited xs, _ =>
    (all_sound fun x _ => citedCheck_sound (group := group) (argument := argument) (claim := claim)
      (cites := cites) x).mono fun each x mem => each x mem x (List.mem_singleton_self x)
  | .fact p, .fact i k => by
    dsimp only [reasonCheck]
    split
    · rename_i e found
      split
      · rename_i part selected
        exact (both_sound require_sound convClaim_sound).mono fun ⟨⟨isFact, used⟩, conv⟩ =>
          .inl ⟨e, List.mem_of_getElem? found, isFact, used, part,
            List.mem_of_getElem? selected, conv⟩
      · exact none_sound
    · exact none_sound
  | .fact p, .factProjection value =>
    (both_sound (knownProofCheck_sound value p) require_sound).mono fun ⟨known, used⟩ =>
      .inr ⟨value, known, used⟩
  | .fact _, .none | .fact _, .recall _ | .fact _, .restatement _
  | .fact _, .definition _ => none_sound
  | .derived .., _ => pass_sound trivial
  | .unfolding .., _ => pass_sound trivial
  | .extensionality, _ => pass_sound trivial

/-- The check of a list of reasons is sound for each. -/
theorem reasonsCheck_sound {group : Option InductionGroup} {Γ argument : Context} {claim : Term} {proof : Skeleton}
    {cites : Bool} : ∀ (rs : List Reason) (ws : List ReasonWitness),
      Sound J (reasonsCheck sig aux (group := group) Γ argument claim proof cites rs ws)
        (∀ r ∈ rs, ReasonHolds J sig aux (group := group) Γ argument claim proof cites r)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | r :: rs, ws =>
    (both_sound (reasonCheck_sound r _) (reasonsCheck_sound rs ws.tail)).mono
      fun ⟨holds, rest⟩ y mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ holds
        | inr later => exact rest y later

/-! ## Premises of the rows -/

/-- The check of `Clearly` before a chain is sound for each link's evidence. -/
theorem clearlyCheck_sound {Γ : Context} {reasons : List Reason}
    {leaves : List (Term × Skeleton)} :
    Sound J (clearlyCheck Γ reasons leaves)
      (Reason.word .clearly ∈ reasons → ∀ leaf ∈ leaves, J.evident Γ leaf.1) := by
  unfold clearlyCheck
  split
  · exact (all_sound fun _ _ => trust_sound).mono fun each _ => each
  · exact pass_sound fun mem => absurd mem ‹_›

/-- The check of a binding alone is sound for `BindsAlone`. -/
theorem bindsAloneCheck_sound {Γ : Context} {xs : Binders} {type : Term} :
    Sound J (bindsAloneCheck Γ xs type) (BindsAlone J Γ xs type) := by
  unfold bindsAloneCheck BindsAlone
  cases xs.typeAt 0 <;> cases xs.asType?
  · exact require_sound
  · exact convClaim_sound
  · exact both_sound convClaim_sound require_sound
  · exact both_sound convClaim_sound require_sound

/-- The check of a binding with a hypothesis is sound for `BindsWith`. -/
theorem bindsWithCheck_sound {Γ : Context} {x : Lean.Name} {xs : Binders} {type property : Term} :
    Sound J (bindsWithCheck Γ x xs type property) (BindsWith J Γ x xs type property) := by
  unfold bindsWithCheck BindsWith
  refine both_sound require_sound (both_sound ?_ ?_)
  · cases xs.typeAt 0 with
    | none => exact pass_sound fun _ none => nomatch none
    | some τ =>
      exact convClaim_sound.mono fun conv τ' same => by
        cases same
        exact conv
  · cases xs.property? with
    | none => exact none_sound
    | some p => exact convClaim_sound.mono fun conv => ⟨p, rfl, conv⟩


/-- The check that `Because p`'s reason is known is sound for `Matches.because`'s premise. -/
theorem knownCheck_sound {Γ : Context} {p : Term} :
    ∀ known : Known, Sound J (knownCheck Γ p known)
      ((∃ e ∈ Γ, e.isFact = true ∧ ∃ part ∈ e.type.parts, J.conv Γ part p) ∨
        J.given Γ p ∨ J.evident Γ p ∨ (∃ proof, KnownProof J Γ proof p))
  | .fact i k => by
    dsimp only [knownCheck]
    split
    · rename_i e found
      split
      · rename_i part partFound
        exact (both_sound require_sound convClaim_sound).mono fun ⟨isFact, conv⟩ =>
          .inl ⟨e, List.mem_of_getElem? found, isFact, part, List.mem_of_getElem? partFound,
            conv⟩
      · exact none_sound
    · exact none_sound
  | .given => by
    dsimp only [knownCheck]
    exact trust_sound.mono fun given => .inr (.inl given)
  | .evident => by
    dsimp only [knownCheck]
    exact trust_sound.mono fun evident => .inr (.inr (.inl evident))

  | .projected proof => by
    dsimp only [knownCheck]
    exact (knownProofCheck_sound proof p).mono fun known => .inr (.inr (.inr ⟨proof, known⟩))

/-- What `operatedOn` computes, the operation operates on (`OperatedOn`). -/
theorem operatedOn_sound {Γ : Context} :
    ∀ {on : List (Option Cited)} {latest : List Entry} {sources : List Term},
      operatedOn sig Γ on latest = some sources → OperatedOn sig Γ on latest sources
  | [], [], sources, h => by
    dsimp only [operatedOn] at h
    cases h
    exact .nil
  | [], _ :: _, _, h => by
    dsimp only [operatedOn] at h
    cases h
  | some (.result x) :: on, latest, sources, h => by
    dsimp only [operatedOn] at h
    split at h
    · rename_i r rest found restFound
      cases h
      exact .named (denotes?_sound found) (operatedOn_sound restFound)
    · cases h
  | some (.definitionOf _) :: _, _, _, h => by
    dsimp only [operatedOn] at h
    cases h
  | some (.inductionHypotheses _) :: _, _, _, h => by
    dsimp only [operatedOn] at h
    cases h
  | some (.term t) :: on, latest, sources, h => by
    dsimp only [operatedOn] at h
    obtain ⟨rest, found, same⟩ := Option.map_eq_some_iff.1 h
    cases same
    exact .term (operatedOn_sound found)
  | none :: on, e :: latest, sources, h => by
    dsimp only [operatedOn] at h
    obtain ⟨rest, found, same⟩ := Option.map_eq_some_iff.1 h
    cases same
    exact .latest (operatedOn_sound found)
  | none :: _, [], _, h => by
    dsimp only [operatedOn] at h
    cases h

/-- The check of a split's eliminator is sound for `EliminatorFor`. -/
theorem eliminatorCheck_sound {Γ : Context} {target : Term} {induction : Bool} :
    ∀ (principle? : Option Cited) (e : Lean.Name),
      Sound J (eliminatorCheck sig Γ target induction principle? e)
        (EliminatorFor J sig Γ target induction principle? e)
  | none, e => by
    dsimp only [eliminatorCheck]
    exact trust_sound
  | some (.result p), e => by
    dsimp only [eliminatorCheck]
    exact require_sound.mono fun ⟨same, denotes⟩ => ⟨same, denotes?_sound denotes⟩
  | some (.definitionOf _), _ => by
    dsimp only [eliminatorCheck]
    exact none_sound
  | some (.inductionHypotheses _), _ => by
    dsimp only [eliminatorCheck]
    exact none_sound
  | some (.term _), _ => by
    dsimp only [eliminatorCheck]
    exact none_sound

/-- If `atPlace` holds, the unfolding is to be made in the hypothesis (`AtPlace`). -/
theorem atPlace_sound {places? : Option (List (Option Lean.Name))} {name : Lean.Name}
    (h : atPlace places? name = true) : AtPlace places? name := by
  cases places? with
  | none => exact fun _ none => nomatch none
  | some ps =>
    intro ps' same
    cases same
    exact of_decide_eq_true h

/-- If `mentionsAt` holds, the definitions are where the text says (`MentionsAt`). -/
theorem mentionsAt_sound {Γ : Context} {G : Term} {names : List Lean.Name}
    {places? : Option (List (Option Lean.Name))} (h : mentionsAt Γ G names places? = true) :
    MentionsAt Γ G names places? := by
  cases places? with
  | none =>
    have holds := of_decide_eq_true h
    exact holds
  | some ps =>
    intro p mem
    have each := List.all_eq_true.1 h p mem
    cases p with
    | some hyp =>
      revert each
      dsimp only
      split
      · rename_i e found
        intro holds
        exact ⟨e, found, of_decide_eq_true holds⟩
      · intro never
        cases never
    | none => exact each

/-- The check of an unfolding in a case's context is sound for `UnfoldsIn`. -/
theorem unfoldsInCheck_sound {names : List Lean.Name} {places? : Option (List (Option Lean.Name))}
    {Γ Γ' : Context} :
    Sound J (unfoldsInCheck names places? Γ Γ') (UnfoldsIn J names places? Γ Γ') := by
  unfold unfoldsInCheck UnfoldsIn
  refine both_sound require_sound (all_sound (P := fun (p : Entry × Entry) => p.2 = p.1 ∨
    (p.2 = { p.1 with type := p.2.type } ∧ AtPlace places? p.1.name ∧
      J.unfolds Γ names p.1.type p.2.type)) fun p _ => ?_)
  split
  · exact pass_sound (.inl ‹_›)
  · exact (both_sound require_sound trust_sound).mono fun ⟨⟨same, place⟩, unfolds⟩ =>
      .inr ⟨same, atPlace_sound place, unfolds⟩

/-- The context `viewContext` reads a case in is related to the branch's as the view says. -/
theorem viewContext_sound {view : CaseView} {Γ ctx : Context} {unfolded? : Option Context}
    {c : Check} (h : viewContext view Γ unfolded? = some (ctx, c)) :
    Sound J c (view.Rel J Γ ctx) := by
  unfold viewContext at h
  split at h
  · cases h
    exact pass_sound rfl
  · cases h
    exact unfoldsInCheck_sound
  · cases h

/-- A case context view is checked independently under the same interpretation. -/
theorem caseViewCheck_sound {view : CaseView} {original actual : Context} :
    Sound J (caseViewCheck view original actual) (view.Rel J original actual) := by
  cases view with
  | asGiven => exact require_sound
  | unfolded => exact unfoldsInCheck_sound

/-- Every actual continuation has its own checked view, and keeps its original proof and place. -/
theorem caseContinuations_sound {view : CaseView} :
    ∀ {originals : List Continuation} {variants : List CaseVariant}
      {actuals : List Continuation} {c : Check},
      caseContinuations view originals variants = some (actuals, c) →
      Sound J c (CaseContinuations (view.Rel J) originals actuals)
  | [], [], _, _, h => by cases h; exact pass_sound .nil
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | original :: originals, variant :: variants, _, _, h => by
    simp only [caseContinuations] at h
    split at h
    · obtain ⟨place, same⟩ := ‹_ ∧ _›
      split at h
      · rename_i actuals c found
        cases h
        exact (both_sound caseViewCheck_sound (caseContinuations_sound found)).mono
          fun ⟨viewed, rest⟩ => .cons place same viewed rest
      · cases h
    · cases h

/-- The disjunction view keeps the exact source front and its ordinary introduction reasons. -/
theorem disjunctionView_sound {Γ : Context} {G : Term} {reasons : List Reason}
    {proof : Skeleton} {data : DisjunctionView}
    (h : disjunctionView Γ G reasons proof = some data) :
    Sound J data.premises (∃ front,
      CaseUnfolding J Γ G (.disjunction data.statement data.proof data.branches) front proof
        (data.view.Rel J) ∧ reasons = front ++ data.reasons ∧
          (front ≠ [] → data.reasons = [])) := by
  unfold disjunctionView at h
  split_row h
  · cases h
    exact pass_sound ⟨[], .none, rfl, fun impossible => False.elim (impossible rfl)⟩
  · obtain rfl : (_ : Term) = _ := ‹_›
    cases h
    exact (both_sound convClaim_sound require_sound).mono fun ⟨conv, mentions⟩ =>
      ⟨_, .eachCase conv (mentionsAt_sound mentions), rfl, fun _ => rfl⟩

/-- What `caseUnfolding` reads of a case analysis's proof is a `CaseUnfolding`. -/
theorem caseUnfolding_sound {Γ : Context} {G : Term} {kind : SplitKind} {reasons : List Reason}
    {proof : Skeleton} {e : Lean.Name} {target : Term} {erased : SplitBindings}
    {branches : List Branch} {view : CaseView} {c : Check}
    (h : caseUnfolding Γ G kind reasons proof = some (e, target, erased, branches, view, c)) :
    Sound J c (CaseUnfolding J Γ G (.split kind e target erased branches) reasons proof
      (view.Rel J)) := by
  unfold caseUnfolding at h
  split_row h
  · obtain rfl := ‹_ = kind›
    cases h
    exact pass_sound .none
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    cases h
    exact (both_sound convClaim_sound require_sound).mono fun ⟨conv, mentions⟩ =>
      .eachCase conv (mentionsAt_sound mentions)

/-- What `premisesKnown` finds of a case's premises is a `PremisesKnown`. -/
theorem premisesKnown_sound {Γ : Context} {mode : PremiseMode} {binds : List Bind} :
    ∀ {used : List Nat} {premises : List (Option Label × Term)} {ks : List (Option Nat)}
      {labels : List (Nat × Lean.Name)} {c : Check},
      premisesKnown Γ mode binds used premises ks = some (labels, c) →
      Sound J c (PremisesKnown J Γ mode binds used premises labels)
  | _, [], [], _, _, h => by
    dsimp only [premisesKnown] at h
    cases h
    exact pass_sound .nil
  | _, [], _ :: _, _, _, h => by
    dsimp only [premisesKnown] at h
    cases h
  | _, _ :: _, [], _, _, h => by
    dsimp only [premisesKnown] at h
    cases h
  | used, (label?, p) :: premises, none :: ks, labels, c, h => by
    dsimp only [premisesKnown] at h
    split at h
    · rename_i condition
      obtain ⟨whole, rfl, reflexive⟩ := condition
      exact (premisesKnown_sound h).mono fun known => .unified whole reflexive known
    · cases h
  | used, (label?, p) :: premises, some k :: ks, labels, c, h => by
    dsimp only [premisesKnown] at h
    split at h
    · rename_i b found
      split at h
      · rename_i condition
        obtain ⟨isFact, unused, which⟩ := condition
        split at h
        · rename_i names labels' known suppositions rest
          cases h
          exact (both_sound convClaim_sound (premisesKnown_sound rest)).mono
            fun ⟨conv, known⟩ =>
            .cons found isFact unused which conv suppositions known
        · cases h
      · cases h
    · cases h

/-- What `casesAssign` finds of a split's branches is a `CasesAssign`. -/
theorem casesAssign_sound {mode : PremiseMode} {view : CaseView} {Γ : Context} {items : Text} :
    ∀ (branches : List Branch) {used : CaseUses} {taken : List CaseTaken}
      {conts : List Continuation} {views : List (Context × Context)} {c : Check},
      casesAssign mode view Γ items used branches taken = some (conts, views, c) →
      Sound J c (CasesAssign J mode (view.Rel J) Γ items used branches conts views)
  | [], used, [], conts, views, c, h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    cases h
    exact require_sound.mono .nil
  | [], _, _ :: _, _, _, _, h => by simp [casesAssign] at h
  | _ :: _, _, [], _, _, _, h => by simp [casesAssign] at h
  | .mk constructor binds goal proof :: branches, used, .given i premises unfolded? :: taken, conts, views,
      c, h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    obtain ⟨rfl, unused, enough⟩ := ‹_ ∧ _›
    cases h
    have found := ‹items[i]? = _›
    have known := premisesKnown_sound (J := J) ‹premisesKnown _ _ _ _ _ _ = _›
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound known (both_sound viewed rest)).mono
      fun ⟨premises, viewed, rest⟩ => .given found unused enough premises viewed rest
  | .mk constructor binds goal proof :: branches, used, .each i unfolded? :: taken, conts, views, c,
      h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    cases h
    have found := ‹items[i]? = _›
    have remaining := ‹_ = (i != 0)›
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound viewed rest).mono fun ⟨viewed, rest⟩ => .each found remaining viewed rest
  | .mk constructor binds goal proof :: branches, used, .named i j unfolded? :: taken,
      conts, views, c, h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    obtain ⟨rfl, unused, enough⟩ := ‹_ ∧ _›
    cases h
    have found := ‹items[i]? = _›
    have selected := ‹(_ :: _)[j]? = _›
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound viewed rest).mono fun ⟨viewed, rest⟩ =>
      .named found selected unused enough viewed rest
  | .mk constructor binds goal proof :: branches, used, .omitted unfolded? :: taken, conts, views, c,
      h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    cases h
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound viewed (both_sound trust_sound rest)).mono
      fun ⟨viewed, impossible, rest⟩ => .omitted ‹_ = true› viewed impossible rest

  | .mk constructor binds goal proof :: branches, used,
      .withBody (.given i premises unfolded?) body :: taken, conts, views, c, h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    obtain ⟨rfl, unused, enough⟩ := ‹_ ∧ _›
    cases h
    have found := ‹items[i]? = _›
    have known := premisesKnown_sound (J := J) ‹premisesKnown _ _ _ _ _ _ = _›
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound known (both_sound viewed rest)).mono
      fun ⟨premises, viewed, rest⟩ => .givenBody found unused enough premises ‹_ = _› viewed rest
  | .mk constructor binds goal proof :: branches, used,
      .withBody (.each i unfolded?) body :: taken, conts, views, c, h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    cases h
    have found := ‹items[i]? = _›
    have remaining := ‹_ = (i != 0)›
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound viewed rest).mono
      fun ⟨viewed, rest⟩ => .eachBody found remaining ‹_ = _› viewed rest
  | .mk constructor binds goal proof :: branches, used, .withBody (.named i j unfolded?) body :: taken,
      conts, views, c, h => by
    dsimp only [casesAssign, CaseTaken.unwrapped?, Option.bind, Option.getD] at h
    split_row h
    obtain ⟨rfl, unused, enough⟩ := ‹_ ∧ _›
    cases h
    have found := ‹items[i]? = _›
    have selected := ‹(_ :: _)[j]? = _›
    have viewed := viewContext_sound (J := J) ‹viewContext _ _ _ = _›
    have rest := casesAssign_sound branches (by assumption)
    exact (both_sound viewed rest).mono fun ⟨viewed, rest⟩ =>
      .namedBody found selected unused enough ‹_ = _› viewed rest
  | .mk _ _ _ _ :: _, _, .withBody (.omitted _) _ :: _, _, _, _, h => by
    cases h
  | .mk _ _ _ _ :: _, _, .withBody (.withBody _ _) _ :: _, _, _, _, h => by
    cases h

/-- `splitLast` splits a list into its elements but the last, and the last. -/
theorem splitLast_sound {α : Type} :
    ∀ {l init : List α} {last : α}, splitLast l = some (init, last) → l = init ++ [last]
  | [], _, _, h => by
    dsimp only [splitLast] at h
    cases h
  | [x], init, last, h => by
    dsimp only [splitLast] at h
    cases h
    rfl
  | x :: y :: more, init, last, h => by
    dsimp only [splitLast] at h
    obtain ⟨⟨init', last'⟩, found, same⟩ := Option.map_eq_some_iff.1 h
    cases same
    rw [splitLast_sound found]
    rfl

/-- `goalAt` decides `GoalAt`. -/
theorem goalAt_iff {places? : Option (List (Option Lean.Name))} :
    goalAt places? = true ↔ GoalAt places? := by
  cases places? with
  | none => exact ⟨fun _ _ none => (nomatch none), fun _ => rfl⟩
  | some ps =>
    constructor
    · intro h ps' same
      cases same
      exact of_decide_eq_true h
    · intro h
      exact decide_eq_true (h ps rfl)

/-- If `placesChange` holds, each place an unfolding names changes. -/
theorem placesChange_sound {restated : List (Lean.Name × Term)} {unfolded G : Term}
    {places? : Option (List (Option Lean.Name))}
    (h : placesChange restated unfolded G places? = true) :
    ∀ ps, places? = some ps →
      (∀ x, some x ∈ ps → ∃ t, (x, t) ∈ restated) ∧
        (none ∈ ps → unfolded ≠ G) := by
  cases places? with
  | none => exact fun _ none => nomatch none
  | some ps =>
    intro ps' same
    cases same
    have each := List.all_eq_true.1 h
    refine ⟨fun x mem => ?_, fun mem => ?_⟩
    · have named := each (some x) mem
      dsimp only at named
      obtain ⟨⟨name, t⟩, found, same⟩ := List.any_eq_true.1 named
      cases of_decide_eq_true same
      exact ⟨t, found⟩
    · have goal := each none mem
      dsimp only at goal
      exact of_decide_eq_true goal

/-- The check of an unfolding before a case analysis is sound for `UnfoldsBefore`. -/
theorem unfoldsBeforeCheck_sound {Γ : Context} {G : Term} {names : List Lean.Name}
    {places? : Option (List (Option Lean.Name))} {erased : List Nat}
    {restated : List (Lean.Name × Term)} {unfolded : Term} :
    Sound J (unfoldsBeforeCheck Γ G names places? erased restated unfolded)
      (UnfoldsBefore J Γ G names places? erased restated unfolded) := by
  unfold unfoldsBeforeCheck
  refine (both_sound require_sound (both_sound
    (all_sound (P := fun (p : Nat × Lean.Name × Term) =>
      ∃ e, Γ.find? (·.name == p.2.1) = some e ∧ e.id = p.1 ∧ e.kind ≠ .gone ∧
        e.kind ≠ .definition ∧ AtPlace places? e.name ∧ J.unfolds Γ names e.type p.2.2)
      fun p _ => ?_) (both_sound (P := (GoalAt places? → J.unfolds Γ names G unfolded) ∧
        (¬ GoalAt places? → unfolded = G)) ?_
      (both_sound require_sound require_sound)))).mono
    fun ⟨length, each, ⟨goal, kept⟩, changes, changed⟩ =>
      ⟨length, each, goal, kept, placesChange_sound changes, changed⟩
  · split
    · rename_i e found
      exact (both_sound require_sound trust_sound).mono
        fun ⟨⟨same, kind, notDefinition, place⟩, unfolds⟩ =>
          ⟨e, found, same, kind, notDefinition, atPlace_sound place, unfolds⟩
    · exact none_sound
  · split
    · rename_i atGoal
      exact trust_sound.mono fun unfolds =>
        ⟨fun _ => unfolds, fun notGoal => absurd (goalAt_iff.1 atGoal) notGoal⟩
    · rename_i notAtGoal
      exact require_sound.mono fun same =>
        ⟨fun atGoal => absurd (goalAt_iff.2 atGoal) notAtGoal, fun _ => same⟩

/-- The unmarked pre-case context and named goal are independently justified. -/
theorem unfoldsBeforeViewCheck_sound {Γ actual : Context} {G unfolded : Term}
    {names : List Lean.Name} {places? : Option (List (Option Lean.Name))} :
    Sound J (unfoldsBeforeViewCheck Γ G names places? actual unfolded)
      (UnfoldsBeforeView J Γ G names places? actual unfolded) := by
  unfold unfoldsBeforeViewCheck
  refine (both_sound require_sound (both_sound unfoldsInCheck_sound
    (both_sound (P := (GoalAt places? → J.unfolds Γ names G unfolded) ∧
      (¬ GoalAt places? → unfolded = G)) ?_ require_sound))).mono
    fun ⟨mentions, context, ⟨goal, kept⟩, changes⟩ =>
      ⟨mentionsAt_sound mentions, context, goal, kept, changes⟩
  split
  · exact trust_sound.mono fun unfolds =>
      ⟨fun _ => unfolds, fun notGoal => absurd (goalAt_iff.1 ‹_›) notGoal⟩
  · exact require_sound.mono fun same =>
      ⟨fun atGoal => absurd (goalAt_iff.2 atGoal) ‹¬ _›, fun _ => same⟩

/-- If `partLabel` holds, the frame labels the part (`PartLabel`). -/
theorem partLabel_sound {c : Char} {f : Frame} (h : partLabel c f = true) : PartLabel c f := by
  unfold partLabel at h
  split at h
  · exact .inl (by rw [of_decide_eq_true h])
  · exact .inr (by rw [of_decide_eq_true h])
  · cases h

/-- What `partsAssign` finds of a result's parts is a `PartsAssign`. -/
theorem partsAssign_sound : ∀ {splits : List Nat} {previous? : Option Block} {labeled : List Block}
    {Γ : Context} {G : Term} {c : Char} {s : Sentence} {more : Text} {proof : Skeleton}
    {conts : List Continuation},
    partsAssign splits previous? labeled Γ G c s more proof = some conts →
      PartsAssign previous? labeled Γ G c s more proof conts
  | n :: splits, previous?, labeled, Γ, G, c, s, more, proof, conts, h => by
    unfold partsAssign at h
    split_row h
    have label := ‹partLabel _ _ = true›
    have dropped := ‹List.drop _ _ = _›
    obtain ⟨rest', assigned, same⟩ := Option.map_eq_some_iff.1 h
    cases same
    refine .split (partLabel_sound label) ?_ (partsAssign_sound assigned)
    rw [← dropped, List.take_append_drop]
  | [], previous?, labeled, Γ, G, c, s, more, proof, conts, h => by
    unfold partsAssign at h
    split_row h
    have label := ‹partLabel _ _ = true›
    cases h
    exact .last (partLabel_sound label)

/-- If `conversely` holds, the converse's supposition is framed as `iff` allows. -/
theorem conversely_sound {frames : List Frame} (h : conversely frames = true) :
    frames = [] ∨ frames = [.aim .otherDirection] := by
  unfold conversely at h
  split at h
  · exact .inl rfl
  · exact .inr rfl
  · cases h

/-- What `eachCase` finds is an `EachCase`. -/
theorem eachCase_sound {Γ : Context} {branches : List Branch} {sentence : Sentence}
    {place : Place} {previous? : Option Block} :
    ∀ {ks : List Nat} {s : Step}, eachCase Γ branches sentence place previous? ks = some s →
      EachCase Γ branches sentence place previous? ks s
  | [], s, h => by
    unfold eachCase at h
    cases h
    exact .nil
  | k :: ks, s, h => by
    unfold eachCase at h
    split_row h
    obtain ⟨rest, each, same⟩ := Option.map_eq_some_iff.1 h
    cases same
    exact .cons ‹branches[k]? = some _› ‹caseSupposition? _ = some _› (eachCase_sound each)

/-- What `namedCases` finds of an item's patterns is a `NamedCases`. -/
theorem namedCases_sound {Γ : Context} {disjuncts : List Term} {branches : List Branch}
    {given : List Nat} {sentence : Sentence} {place : Place} {previous? : Option Block} :
    ∀ {taken : List Nat} {patterns : List Term} {ks taken' : List Nat} {s : Step} {c : Check},
      namedCases Γ disjuncts branches given sentence place previous? taken patterns ks =
        some (taken', s, c) →
      Sound J c (NamedCases J Γ disjuncts branches given sentence place previous? taken patterns
        taken' s)
  | taken, [], ks, taken', s, c, h => by
    cases ks <;> dsimp only [namedCases] at h <;> cases h <;> exact pass_sound .nil
  | taken, p :: patterns, [], taken', s, c, h => by
    dsimp only [namedCases] at h
    cases h
  | taken, p :: patterns, k :: ks, taken', s, c, h => by
    dsimp only [namedCases] at h
    split_row h
    obtain ⟨given, untaken, supposed⟩ := ‹_ ∧ _ ∧ _›
    obtain ⟨b, supposition⟩ := Option.isSome_iff_exists.1 supposed
    have found := ‹disjuncts[k]? = some _›
    have branch := ‹branches[k]? = some _›
    obtain ⟨⟨taken'', s', rest⟩, assigned, same⟩ := Option.map_eq_some_iff.1 h
    cases same
    exact (both_sound convClaim_sound (namedCases_sound assigned)).mono fun ⟨conv, rest⟩ =>
      .cons given untaken found conv branch supposition rest

/-- What `disjunctItems` finds of a disjunction's items is a `DisjunctItems`. -/
theorem disjunctItems_sound {Γ : Context} {disjuncts : List Term} {branches : List Branch}
    {given : List Nat} :
    ∀ {named taken : List Nat} {first : Bool} {previous? : Option Block} {items : Text} {s : Step}
      {c : Check},
      disjunctItems Γ disjuncts branches given named taken first previous? items = some (s, c) →
      Sound J c (DisjunctItems J Γ disjuncts branches given taken first previous? items s)
  | _, taken, first, _, [], s, c, h => by
    unfold disjunctItems at h
    cases h
    exact require_sound.mono .nil
  | named, taken, first, previous?, item :: items, s, c, h => by
    dsimp only [disjunctItems] at h
    split_row h
    · have found := ‹branches[_]? = some _›
      have suppositions := ‹suppositionNames _ = some _›
      have supposition := ‹caseSupposition? _ = some _›
      obtain ⟨⟨rest, restCheck⟩, assigned, same⟩ := Option.map_eq_some_iff.1 h
      cases same
      exact (both_sound require_sound (disjunctItems_sound assigned)).mono
        fun ⟨⟨given, untaken, least⟩, rest⟩ =>
          .case given untaken least found supposition suppositions rest
    · have cases := ‹namedCases _ _ _ _ _ _ _ _ _ _ = some _›
      have named := ‹¬ _ = []›
      obtain ⟨⟨rest, restCheck⟩, assigned, same⟩ := Option.map_eq_some_iff.1 h
      cases same
      exact (both_sound (namedCases_sound cases) (disjunctItems_sound assigned)).mono
        fun ⟨cases, rest⟩ => .named named cases rest
    · obtain ⟨remaining, nonempty⟩ := ‹_ = !first ∧ _›
      have each := eachCase_sound ‹eachCase _ _ _ _ _ _ = Option.some _›
      have assigned := ‹disjunctItems _ _ _ _ _ _ _ _ _ = some _›
      cases h
      exact (disjunctItems_sound assigned).mono fun rest => .each remaining nonempty each rest

/-- The check of a proposition's omitted cases is sound for `OmittedCase` of each. -/
theorem omittedCheck_sound {Γ : Context} :
    ∀ (branches : List Branch) (ws : List Bool),
      Sound J (omittedCheck Γ branches ws)
        (∀ b ∈ branches, b.isOmitted = true → OmittedCase J Γ b)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | .mk constructor binds goal proof :: branches, ws => by
    unfold omittedCheck
    refine (both_sound (P := (Branch.mk constructor binds goal proof).isOmitted = true →
        OmittedCase J Γ (.mk constructor binds goal proof)) ?_
      (omittedCheck_sound branches ws.tail)).mono fun ⟨first, rest⟩ b mem => ?_
    · split
      · split
        · exact trust_sound.mono fun evident _ => .inr evident
        · exact trust_sound.mono fun evident _ => .inl evident
      · exact pass_sound fun omitted => by
          rename_i notOmitted
          exact False.elim (notOmitted omitted)
    · cases List.mem_cons.1 mem with
      | inl same => exact same ▸ first
      | inr later => exact rest b later

/-! ## The rows -/

/-- A row's check is sound for its row: if the text and the proof are of its shape, its premises'
check is sound for the row of `Matches` that yields its step. -/
def RowSound (J : Judgments) (sig : Signature) (aux : Auxiliaries) (R : Replayable)
    (Γ : Context) (G : Term) (text : Text) (proof : Skeleton) (r : RowCheck) : Prop :=
  ∀ s c, r = some (s, c) → Sound J c (Matches J sig aux R Γ G text proof s)

variable {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton}

/-- The check of `Matches.ifDesired` is sound for it. -/
theorem ifDesiredRow_sound :
    RowSound J sig aux R Γ G text proof (ifDesiredRow Γ G text proof) := by
  intro s c h
  unfold ifDesiredRow at h
  split_row h
  have named := ‹_ ≠ ({ names := [] } : Binders)›
  obtain rfl := ‹@Eq (List Bind) _ _›
  cases h
  exact pass_sound (.ifDesired named ‹_›)

/-- The implicit-goal closing row is sound without a synthetic written formula. -/
theorem desiredImplicitRow_sound :
    RowSound J sig aux R Γ G text proof (desiredImplicitRow Γ G text proof) := by
  intro s c h
  unfold desiredImplicitRow at h
  split_row h
  cases h
  exact pass_sound .desiredImplicit

/-- The check of `Matches.contradicts` is sound for it. -/
theorem contradictsRow_sound :
    RowSound J sig aux R Γ G text proof (contradictsRow Γ G text proof) := by
  intro s c h
  unfold contradictsRow at h
  split_row h
  obtain rfl := ‹_ = Term.ref (.fvar _)›
  cases h
  exact pass_sound (.contradicts ‹_›)

/-- The check of `Matches.exist` is sound for it. -/
theorem existRow_sound : RowSound J sig aux R Γ G text proof (existRow Γ G text proof) := by
  intro s c h
  unfold existRow at h
  split_row h
  cases h
  exact pass_sound (.exist ‹Binders.names _ = _› ‹Binders.property? _ = _› ‹_›)

/-- The pointwise-choice row is sound for its exact reserved derivation. -/
theorem existEachRow_sound :
    RowSound J sig aux R Γ G text proof (existEachRow Γ G text proof) := by
  intro s c h
  unfold existEachRow at h
  split_row h
  obtain ⟨bounds, further, property, asType, choiceFurther⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _›
  cases h
  exact trust_sound.mono (.existEach ‹Binders.names _ = _› ‹Binders.names _ = _›
    ‹Binders.property? _ = _› bounds further property asType choiceFurther rfl)

/-- The check of `Matches.existSeveral` is sound for it. -/
theorem existSeveralRow_sound :
    RowSound J sig aux R Γ G text proof (existSeveralRow Γ G text proof) := by
  intro s c h
  unfold existSeveralRow at h
  split_row h
  obtain ⟨rfl, _⟩ := ‹_ ∧ _›
  cases h
  exact pass_sound (.existSeveral ‹Binders.names _ = _› ‹Binders.property? _ = _› ‹_›
    ‹chooseRest _ _ _ _ _ = _›)

/-- The check of `Matches.suffices` is sound for it. -/
theorem sufficesRow_sound : RowSound J sig aux R Γ G text proof (sufficesRow Γ G text proof) := by
  intro s c h
  unfold sufficesRow at h
  split_row h
  obtain rfl := ‹_ = G›
  cases h
  exact pass_sound .suffices

/-- The check of `Matches.sufficesExtensionality` is sound for it. -/
theorem sufficesExtensionalityRow_sound :
    RowSound J sig aux R Γ G text proof (sufficesExtensionalityRow Γ G text proof) := by
  intro s c h
  unfold sufficesExtensionalityRow at h
  split_row h
  obtain rfl := ‹_ = G›
  cases h
  exact trust_sound.mono Matches.sufficesExtensionality

/-- The check of `Matches.sufficesByDefinition` is sound for it. -/
theorem sufficesByDefinitionRow_sound :
    RowSound J sig aux R Γ G text proof (sufficesByDefinitionRow Γ G text proof) := by
  intro s c h
  unfold sufficesByDefinitionRow at h
  split_row h
  · obtain ⟨rfl, which⟩ := ‹_ ∧ _›
    cases h
    exact pass_sound (.sufficesByDefinition which)
  · obtain rfl := ‹_ = G›
    cases h
    exact trust_sound.mono Matches.sufficesDefinition

/-- The check of `Matches.remainsConjunct` is sound for it. -/
theorem remainsConjunctRow_sound {index : Nat} {knownFirst : Bool} :
    RowSound J sig aux R Γ G text proof (remainsConjunctRow Γ G index knownFirst text proof) := by
  intro s c h
  cases knownFirst <;> unfold remainsConjunctRow at h <;> split_row h
  · obtain ⟨kind, rfl⟩ := ‹_ ∧ _›
    cases h
    exact convClaim_sound.mono fun conv =>
      .remainsConjunct (List.mem_of_getElem? ‹Γ[index]? = _›) kind (.inr conv)
  · obtain ⟨kind, rfl⟩ := ‹_ ∧ _›
    cases h
    exact convClaim_sound.mono fun conv =>
      .remainsConjunct (List.mem_of_getElem? ‹Γ[index]? = _›) kind (.inl conv)

/-- The check of `Matches.introduce` is sound for it. -/
theorem introduceRow_sound : RowSound J sig aux R Γ G text proof (introduceRow Γ text proof) := by
  intro s c h
  unfold introduceRow at h
  split_row h
  cases h
  exact bindsAloneCheck_sound.mono (.introduce ‹_› · ‹_›)

/-- The check of `Matches.introduceSuch` is sound for it. -/
theorem introduceSuchRow_sound :
    RowSound J sig aux R Γ G text proof (introduceSuchRow Γ text proof) := by
  intro s c h
  unfold introduceSuchRow at h
  split_row h
  cases h
  exact bindsWithCheck_sound.mono (.introduceSuch ‹_› · ‹_›)

/-- The check of `Matches.introduceSuchDep` is sound for it. -/
theorem introduceSuchDepRow_sound :
    RowSound J sig aux R Γ G text proof (introduceSuchDepRow Γ text proof) := by
  intro s c h
  unfold introduceSuchDepRow at h
  split_row h
  cases h
  exact bindsWithCheck_sound.mono (.introduceSuchDep ‹_› · ‹_›)

/-- The check of `Matches.define` is sound for it. -/
theorem defineRow_sound : RowSound J sig aux R Γ G text proof (defineRow Γ G text proof) := by
  intro s c h
  unfold defineRow at h
  split_row h
  rename_i same
  subst same
  cases h
  exact pass_sound .define

/-- The check of `Matches.defineFact` is sound for it. -/
theorem defineFactRow_sound :
    RowSound J sig aux R Γ G text proof (defineFactRow Γ G text proof) := by
  intro s c h
  unfold defineFactRow at h
  split_row h
  rename_i same
  subst same
  cases h
  exact pass_sound .defineFact

/-- The check of `Matches.defineBy` is sound for it. -/
theorem defineByRow_sound : RowSound J sig aux R Γ G text proof (defineByRow Γ G text proof) := by
  intro s c h
  unfold defineByRow at h
  split_row h
  · cases h
    exact pass_sound (.defineBy fun none => nomatch none)
  · cases h
    exact pass_sound (.defineBy fun _ => rfl)

/-- The check of `Matches.defineUnique` is sound for it. -/
theorem defineUniqueRow_sound :
    RowSound J sig aux R Γ G text proof (defineUniqueRow Γ G text proof) := by
  intro s c h
  unfold defineUniqueRow at h
  split_row h
  cases h
  exact pass_sound .defineUnique

/-- The check of `Matches.witness` is sound for it. -/
theorem witnessRow_sound : RowSound J sig aux R Γ G text proof (witnessRow Γ G text proof) := by
  intro s c h
  unfold witnessRow at h
  split_row h
  obtain ⟨nonempty, bounded⟩ := ‹_ ∧ _›
  cases h
  exact pass_sound (.witness nonempty ‹_› bounded)

/-- The actual bound leaves are checked independently against the written term slot. -/
theorem witnessBoundsRow_sound (actual : List Term) :
    RowSound J sig aux R Γ G text proof (witnessBoundsRow Γ G actual text proof) := by
  intro s c h
  unfold witnessBoundsRow at h
  split_row h
  obtain ⟨nonempty, bounded, length⟩ := ‹_ ∧ _ ∧ _›
  cases h
  exact pass_sound (.witnessBounds nonempty ‹_› bounded length)

/-- The check of `Matches.suppose` is sound for it. -/
theorem supposeRow_sound : RowSound J sig aux R Γ G text proof (supposeRow Γ text proof) := by
  intro s c h
  unfold supposeRow at h
  split_row h
  all_goals
    cases h
    exact pass_sound (.suppose ‹_›)

/-- The check of `Matches.supposeDep` is sound for it. -/
theorem supposeDepRow_sound :
    RowSound J sig aux R Γ G text proof (supposeDepRow Γ text proof) := by
  intro s c h
  unfold supposeDepRow at h
  split_row h
  all_goals
    cases h
    exact pass_sound (.supposeDep ‹_›)

/-- The check of `Matches.supposeCase` is sound for it. -/
theorem supposeCaseRow_sound :
    RowSound J sig aux R Γ G text proof (supposeCaseRow Γ G text proof) := by
  intro s c h
  unfold supposeCaseRow at h
  split_row h
  obtain rfl := ‹_ = G›
  cases h
  exact pass_sound .supposeCase

/-- The check of `Matches.withoutLoss` is sound for it. -/
theorem withoutLossRow_sound {index : Nat} :
    RowSound J sig aux R Γ G text proof (withoutLossRow aux Γ index text proof) := by
  intro s c h
  unfold withoutLossRow at h
  split_row h
  rename_i b goal hypothesis found branch reduction used
  cases h
  exact convClaim_sound.mono fun conv => .withoutLoss ⟨index, b, found, conv, used⟩ branch reduction

/-- The check of `Matches.supposeContrary` is sound for it. -/
theorem supposeContraryRow_sound :
    RowSound J sig aux R Γ G text proof (supposeContraryRow Γ text proof) := by
  intro s c h
  unfold supposeContraryRow at h
  split_row h
  · cases h
    exact pass_sound (.supposeContrary (.inl rfl))
  · cases h
    exact pass_sound (.supposeContrary (.inr rfl))

/-- The check of `Matches.byContradiction` is sound for it. -/
theorem byContradictionRow_sound :
    RowSound J sig aux R Γ G text proof (byContradictionRow Γ G text proof) := by
  intro s c h
  unfold byContradictionRow at h
  split_row h
  obtain rfl := ‹_ = G›
  cases h
  exact pass_sound .byContradiction

/-- The check of `Matches.substitute` is sound for it. -/
theorem substituteRow_sound : RowSound J sig aux R Γ G text proof (substituteRow Γ text proof) := by
  intro s c h
  unfold substituteRow at h
  split_row h
  cases h
  exact pass_sound .substitute

/-- The check of a substitution's equation known is sound for `KnownEquation`. -/
theorem knownEquationCheck_sound {Γ : Context} {type x e : Term} :
    ∀ j, Sound J (knownEquationCheck Γ type x e j) (KnownEquation J Γ type x e j) := by
  intro j
  unfold knownEquationCheck
  split
  · exact (both_sound (knownProofCheck_sound _ _) convClaim_sound).mono fun ⟨known, conv⟩ =>
      .inr ⟨_, _, _, _, rfl, known, conv⟩
  · exact (knownProofCheck_sound _ _).mono .inl

/-- The check of `Matches.substituteKnown` is sound for it. -/
theorem substituteKnownRow_sound :
    RowSound J sig aux R Γ G text proof (substituteKnownRow Γ text proof) := by
  intro s c h
  unfold substituteKnownRow at h
  split_row h
  cases h
  exact (knownEquationCheck_sound _).mono .substituteKnown

/-- Each equation of an ordered sequence is checked in its intermediate context. -/
theorem substituteMoreKnownRow_sound :
    RowSound J sig aux R Γ G text proof (substituteMoreKnownRow Γ text proof) := by
  intro s c h
  unfold substituteMoreKnownRow at h
  split_row h
  cases h
  exact (knownEquationCheck_sound _).mono .substituteMoreKnown

/-- The supplied conjunction is the actual source of the kernel equation projection. -/
theorem substituteBundleRow_sound :
    RowSound J sig aux R Γ G text proof (substituteBundleRow Γ text proof) := by
  intro s c h
  unfold substituteBundleRow at h
  split_row h
  cases h
  exact pass_sound .substituteBundle

/-- The inline sequence checks each ordered pair and exactly the supplied proof's projections. -/
theorem substituteBundleInlineRow_sound :
    RowSound J sig aux R Γ G text proof (substituteBundleInlineRow Γ text proof) := by
  intro s c h
  unfold substituteBundleInlineRow at h
  split_row h
  cases h
  exact pass_sound (.substituteBundleInline ‹_›)

/-- The check of `Matches.completes` is sound for it. -/
theorem completesRow_sound :
    RowSound J sig aux R Γ G text proof (completesRow R Γ G text proof) := by
  intro s c h
  unfold completesRow at h
  split_row h
  cases h
  exact require_sound.mono fun outside => .completes outside (splitLast_sound ‹_›)

/-- The check of `Matches.consequence` is sound for it. -/
theorem consequenceRow_sound :
    RowSound J sig aux R Γ G text proof (consequenceRow R Γ G text proof) := by
  intro s c h
  unfold consequenceRow at h
  split_row h
  cases h
  exact pass_sound (.consequence ‹_›)

/-- The check of `Matches.block` is sound for it. -/
theorem blockRow_sound : RowSound J sig aux R Γ G text proof (blockRow R Γ G text proof) := by
  intro s c h
  unfold blockRow at h
  split_row h
  cases h
  exact pass_sound .block

/-- A checked implicit target binding has its authenticated branch value. -/
theorem caseValueCheck_sound {on : Term} {expected? : Option Term} {branch : Branch} :
    Sound J (caseValueCheck Γ on expected? branch) (CaseValue J Γ on expected? branch) := by
  by_cases associated : unassociatedCaseLet on branch = true
  · simp only [caseValueCheck, CaseValue, associated, ite_true]; exact none_sound
  simp only [caseValueCheck, CaseValue, associated, Bool.false_eq_true, ite_false]
  cases found : caseValue? Γ on branch with
  | none => exact pass_sound trivial
  | some value =>
    obtain ⟨ctx, actual⟩ := value
    cases expected? with
    | none => exact none_sound
    | some expected => exact convClaim_sound

/-- Every branch's implicit target binding is checked in its own scope. -/
theorem caseValuesCheck_sound {on : Term} {branches : List Branch} {values : List (Option Term)} :
    Sound J (caseValuesCheck Γ on branches values) (CaseValues J Γ on branches values) :=
  all_sound fun _ _ => caseValueCheck_sound

/-- The deferred unfolding really changes a branch context, anchored goal, or live hypothesis. -/
theorem caseChangeCheck_sound {bound : Nat} {reasons : List Reason} {views : List (Context × Context)}
    {goals : List (Option Term)} {routes : List ReboundRoute} {change? : Option CaseGoalChange} :
    Sound J (caseChangeCheck bound reasons views goals routes change?)
      (CaseChange J bound reasons views goals routes change?) := by
  cases change? with
  | none => exact require_sound
  | some change =>
    cases h : change.place with
    | goal =>
      simp only [caseChangeCheck, h]
      split
      · exact (both_sound require_sound trust_sound).mono fun ⟨⟨atGoal, different⟩, unfolded⟩ => by
          simp only [CaseChange, h]
          exact ⟨_, _, _, _, rfl, by assumption, by assumption,
            goalAt_iff.1 atGoal, different, unfolded⟩
      · exact none_sound
    | hypothesis id =>
      simp only [caseChangeCheck, h]
      split
      · split
        · exact (both_sound require_sound trust_sound).mono fun ⟨⟨fact, latest, atHyp, different⟩, unfolded⟩ => by
            simp only [CaseChange, h]
            exact ⟨_, _, _, _, rfl, by assumption, by assumption,
              fact, latest, atPlace_sound atHyp, different, unfolded⟩
        · exact none_sound
      · exact none_sound
    | restatement id =>
      simp only [caseChangeCheck, h]
      split
      · split
        · exact (both_sound require_sound trust_sound).mono fun ⟨⟨introduced, atHyp, different, same⟩, unfolded⟩ => by
            simp only [CaseChange, h]
            exact ⟨_, _, _, _, _, rfl, by assumption, by assumption,
              introduced, atPlace_sound atHyp, different, same, unfolded⟩
        · exact none_sound
      · exact none_sound
    | transported source binder =>
      simp only [caseChangeCheck, h]
      split
      · split
        · exact (both_sound require_sound trust_sound).mono fun ⟨⟨atHyp, different⟩, unfolded⟩ => by
            simp only [CaseChange, h]
            exact ⟨_, _, _, _, rfl, by assumption, by assumption,
              atPlace_sound atHyp, different, unfolded⟩
        · exact none_sound
      · exact none_sound

/-- The check of `Matches.cases` is sound for it. -/
theorem casesRow_sound {taken : List CaseTaken} {goalChange? : Option CaseGoalChange} :
    RowSound J sig aux R Γ G text proof (casesRow sig Γ G taken goalChange? text proof) := by
  intro s c h
  unfold casesRow at h
  split_row h
  cases h
  have unfolding := caseUnfolding_sound (J := J) ‹caseUnfolding _ _ _ _ _ = _›
  have assigned := casesAssign_sound (J := J) _ (by assumption)
  exact (both_sound unfolding
    (both_sound (eliminatorCheck_sound _ _)
      (both_sound require_sound (both_sound caseValuesCheck_sound
        (both_sound assigned caseChangeCheck_sound))))).mono
    fun ⟨unfolds, eliminator, generalizes, values, cases, changed⟩ =>
      .cases unfolds eliminator generalizes values cases changed

/-- Generalized binder checks establish exactly their scoped assertions. -/
theorem generalizedBindersCheck_sound {Γ : Context} {xs : Binders} :
    Sound J (generalizedBindersCheck Γ xs) (GeneralizedBinders J Γ xs) := by
  unfold generalizedBindersCheck
  split
  · exact none_sound
  · rename_i types properties found
    exact (both_sound (all_sound (fun _ _ => convClaim_sound))
      (all_sound (fun _ _ => trust_sound))).mono fun ⟨typed, known⟩ =>
        ⟨types, properties, found, typed, known⟩

/-- The check of `Matches.induction` is sound for it. -/
theorem inductionRow_sound {taken : List CaseTaken} :
    RowSound J sig aux R Γ G text proof (inductionRow sig aux Γ taken text proof) := by
  intro s c h
  unfold inductionRow at h
  split_row h
  cases h
  rename_i _ views _ _
  exact (both_sound (eliminatorCheck_sound _ _) (both_sound require_sound
    (both_sound generalizedBindersCheck_sound
    (both_sound require_sound
      (both_sound caseValuesCheck_sound
        (casesAssign_sound (view := .asGiven) (views := views) _ (by assumption))))))).mono
    fun ⟨eliminator, generalizes, binderChecks, inductiveUsed, values, cases⟩ =>
      .induction ‹SplitKind.structural _ = true› ‹Principle.cited? _ = _›
        ‹targetStatements _ _ _ _ = some _› eliminator generalizes binderChecks values cases
        inductiveUsed

/-- The check of `Matches.inductionAlong` is sound for it. -/
theorem inductionAlongRow_sound :
    RowSound J sig aux R Γ G text proof (inductionAlongRow Γ text proof) := by
  intro s c h
  unfold inductionAlongRow at h
  split_row h
  obtain ⟨rfl, isFact, isInduction⟩ := ‹_ ∧ _ ∧ _›
  cases h
  exact (both_sound convClaim_sound (both_sound require_sound generalizedBindersCheck_sound)).mono
    fun ⟨along, generalizes, binderChecks⟩ => .inductionAlong along isFact isInduction generalizes binderChecks

/-- The check of `Matches.inversion` is sound for it. -/
theorem inversionRow_sound {taken : List CaseTaken} {goalChange? : Option CaseGoalChange} :
    RowSound J sig aux R Γ G text proof (inversionRow Γ G taken goalChange? text proof) := by
  intro s c h
  unfold inversionRow at h
  split_row h
  cases h
  have unfolding := caseUnfolding_sound (J := J) ‹caseUnfolding _ _ _ _ _ = _›
  have assigned := casesAssign_sound (J := J) _ (by assumption)
  exact (both_sound unfolding (both_sound assigned caseChangeCheck_sound)).mono
    fun ⟨unfolds, cases, changed⟩ => .inversion unfolds cases changed

/-- The check of a simultaneous induction's claims is sound for `ClaimsAre`. -/
theorem claimsCheckAmong_sound {Γ : Context} {motives : List Term} {all : List Nat} :
    ∀ (seen : List Nat) (claims : List (Char × Term)) (ks : List Nat),
      Sound J (claimsCheckAmong Γ motives all seen claims ks)
        (ClaimsAmong J Γ motives all seen claims ks)
  | _, [], [] => pass_sound .nil
  | _, [], _ :: _ => none_sound
  | _, _ :: _, [] => none_sound
  | seen, (c, φ) :: claims, k :: ks => by
    dsimp only [claimsCheckAmong]
    split
    · rename_i m found
      exact (both_sound convClaim_sound (claimsCheckAmong_sound (seen ++ [k]) claims ks)).mono
        fun ⟨conv, rest⟩ => .cons found conv rest
    · exact none_sound

/-- The check of a simultaneous induction's claims is sound for `ClaimsAre`. -/
theorem claimsCheck_sound {Γ : Context} {motives : List Term} (claims : List (Char × Term))
    (ks : List Nat) : Sound J (claimsCheck Γ motives claims ks) (ClaimsAre J Γ motives claims ks) :=
  claimsCheckAmong_sound [] claims ks

/-- The check of `Matches.simultaneous` is sound for it. -/
theorem simultaneousRow_sound {claimed : List Nat} {taken : List CaseTaken} :
    RowSound J sig aux R Γ G text proof (simultaneousRow sig aux Γ claimed taken text proof) := by
  intro s c h
  unfold simultaneousRow at h
  split_row h
  cases h
  rename_i _ views _ _ _
  exact (both_sound (eliminatorCheck_sound _ _) (both_sound require_sound
    (both_sound (claimsCheck_sound _ _) (both_sound require_sound (both_sound require_sound
      (casesAssign_sound (view := .asGiven) (views := views) _ (by assumption))))))).mono
    fun ⟨eliminator, generalizes, claims, ⟨nodup, trivial⟩, inductiveUsed, cases⟩ =>
      .simultaneous ‹Inducted.reading? _ _ _ = some _› eliminator generalizes claims nodup trivial
        cases inductiveUsed

/-- The check of the recursors the claims' proofs apply is sound for `J.recursor`. -/
theorem recursorsCheck_sound {Γ : Context} {r : Lean.Name} :
    ∀ (ks : List Nat) (es : List Lean.Name),
      Sound J (recursorsCheck Γ r ks es) (es = ks.map (J.recursor Γ r))
  | [], [] => pass_sound rfl
  | [], _ :: _ => none_sound
  | _ :: _, [] => none_sound
  | k :: ks, e :: es => by
    dsimp only [recursorsCheck]
    exact (both_sound trust_sound (recursorsCheck_sound ks es)).mono
      fun ⟨same, rest⟩ => by
        simp only [TrustedClaim.Holds] at same
        simp only [List.map_cons, same, rest]

/-- The check of a simultaneous induction's head is sound for `JudgmentsAre`. -/
theorem judgmentsCheck_sound {Γ : Context} {motives : List Term} :
    ∀ (judgments : List Term) (ks : List Nat),
      Sound J (judgmentsCheck Γ motives judgments ks) (JudgmentsAre J Γ motives judgments ks)
  | [], [] => pass_sound .nil
  | [], _ :: _ => none_sound
  | _ :: _, [] => none_sound
  | j :: judgments, k :: ks => by
    dsimp only [judgmentsCheck]
    split
    · rename_i m found
      exact (both_sound convClaim_sound (judgmentsCheck_sound judgments ks)).mono
        fun ⟨conv, rest⟩ => .cons found conv rest
    · exact none_sound

/-- The check of `Matches.simultaneousParts` is sound for it. -/
theorem simultaneousPartsRow_sound {claimed : List Nat} {taken : List CaseTaken} :
    RowSound J sig aux R Γ G text proof
      (simultaneousPartsRow aux Γ G claimed taken text proof) := by
  intro s c h
  unfold simultaneousPartsRow at h
  split_row h
  cases h
  obtain rfl := ‹_ = G›
  rename_i _ views _ _ _
  exact (both_sound (judgmentsCheck_sound _ _) (both_sound (recursorsCheck_sound _ _)
    (both_sound (claimsCheck_sound _ _) (both_sound require_sound (both_sound require_sound
      (casesAssign_sound (view := .asGiven) (views := views) _ (by assumption))))))).mono
    fun ⟨judged, recursors, claims, trivial, inductiveUsed, cases⟩ =>
      .simultaneousParts judged recursors claims trivial cases inductiveUsed

/-- The check of `Matches.computation` is sound for it. -/
theorem computationRow_sound {taken : List CaseTaken} :
    RowSound J sig aux R Γ G text proof (computationRow Γ taken text proof) := by
  intro s c h
  unfold computationRow at h
  split_row h
  cases h
  obtain rfl := ‹_ = funCasesName _›
  rename_i _ views _ _ _
  exact (both_sound require_sound
      (casesAssign_sound (view := .asGiven) (views := views) _ (by assumption))).mono
    fun ⟨generalizes, cases⟩ => .computation ‹_› generalizes cases

/-- The check of `Matches.aimRestate` is sound for it. -/
theorem aimRestateRow_sound :
    RowSound J sig aux R Γ G text proof (aimRestateRow R Γ G text proof) := by
  intro s c h
  unfold aimRestateRow at h
  split_row h
  cases h
  exact pass_sound (.aimRestate ‹_›)

/-- The check of `Matches.aimNothing` is sound for it. -/
theorem aimNothingRow_sound :
    RowSound J sig aux R Γ G text proof (aimNothingRow R Γ G text proof) := by
  intro s c h
  unfold aimNothingRow at h
  split_row h
  cases h
  exact pass_sound .aimNothing

/-- The check of `Matches.inductionClause` is sound for it. -/
theorem inductionClauseRow_sound {original : Bool} :
    RowSound J sig aux R Γ G text proof (inductionClauseRow R Γ G original text proof) := by
  intro s c h
  unfold inductionClauseRow at h
  split_row h
  all_goals
    cases h
    first
    | exact convClaim_sound.mono fun checked =>
        Matches.inductionClause (original := original) (by assumption) (by assumption)
          (by simp_all [InductionClause.correct])
    | exact trust_sound.mono fun checked =>
        Matches.inductionClause (original := original) (by assumption) (by assumption) checked

/-- The check of `Matches.conditionSuppose` is sound for it. -/
theorem conditionSupposeRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (conditionSupposeRow R Γ G split text proof) := by
  intro s c h
  unfold conditionSupposeRow at h
  split_row h
  obtain ⟨rfl, closed⟩ := ‹_ ∧ _›
  cases h
  have conditions := ‹G.conditions? = some _›
  have index := ‹(G.conditions?.bind _) = some _›
  rw [conditions] at index
  exact pass_sound (.conditionSuppose conditions index ‹_› closed
    (by rw [List.cons_append, List.take_append_drop]))

/-- The check of `Matches.aimCondition` is sound for it. -/
theorem aimConditionRow_sound :
    RowSound J sig aux R Γ G text proof (aimConditionRow R Γ G text proof) := by
  intro s c h
  unfold aimConditionRow at h
  split_row h
  rename_i found
  obtain ⟨conditions, listed, named⟩ := Option.bind_eq_some_iff.1 found
  cases h
  exact pass_sound (.aimCondition ‹_› listed ‹_› named)

/-- The check of `Matches.impliedClaim` is sound for it. -/
theorem impliedClaimRow_sound :
    RowSound J sig aux R Γ G text proof (impliedClaimRow R Γ G text proof) := by
  intro s c h
  unfold impliedClaimRow at h
  split_row h
  · cases h
    exact pass_sound (.conditionClaim ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  · obtain ⟨conditions, listed, named⟩ := Option.bind_eq_some_iff.1 ‹Option.bind _ _ = some _›
    obtain ⟨rfl, rfl, rfl, supposed, outside⟩ := ‹_ ∧ _›
    cases h
    exact pass_sound (.impliedClaim ‹_› listed ‹_› ‹_› supposed named outside)

/-- The check of `Matches.impliedCompleting` is sound for it. -/
theorem impliedCompletingRow_sound :
    RowSound J sig aux R Γ G text proof (impliedCompletingRow R Γ G text proof) := by
  intro s c h
  unfold impliedCompletingRow at h
  split_row h
  cases h
  exact require_sound.mono fun outside => .impliedCompleting outside

/-- The check of `Matches.impliedCloses` is sound for it. -/
theorem impliedClosesRow_sound :
    RowSound J sig aux R Γ G text proof (impliedClosesRow R Γ G text proof) := by
  intro s c h
  unfold impliedClosesRow at h
  split_row h
  all_goals obtain ⟨conditions, listed, named⟩ := Option.bind_eq_some_iff.1 ‹Option.bind _ _ = some _›
  all_goals obtain ⟨rfl, rfl, rfl, supposed, outside, rfl⟩ := ‹_ ∧ _›
  all_goals cases h
  · exact pass_sound (.impliedCloses ‹_› listed ‹_› ‹_› supposed named outside ‹_›)
  · exact trust_sound.mono (.impliedClosesWith ‹_› listed ‹_› ‹_› supposed named outside ‹_›)

/-- The check of `Matches.conditionsClosed` is sound for it. -/
theorem conditionsClosedRow_sound :
    RowSound J sig aux R Γ G text proof (conditionsClosedRow Γ G text proof) := by
  intro s c h
  unfold conditionsClosedRow at h
  split_row h
  cases h
  exact pass_sound .conditionsClosed

/-- The check of `Matches.shown` is sound for it. -/
theorem shownRow_sound :
    RowSound J sig aux R Γ G text proof (shownRow R Γ G text proof) := by
  intro s c h
  unfold shownRow at h
  split_row h
  obtain ⟨two, completing⟩ := ‹_ ∧ _›
  cases h
  exact (all_sound fun _ _ => trust_sound).mono fun shown => .shown ‹_› two shown completing

/-- The check of `Matches.lead` is sound for it. -/
theorem leadRow_sound : RowSound J sig aux R Γ G text proof (leadRow R Γ G text proof) := by
  intro s c h
  unfold leadRow at h
  split_row h
  cases h
  exact pass_sound .lead

/-- The check of `Matches.witnessUnique` is sound for it. -/
theorem witnessUniqueRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (witnessUniqueRow Γ G split text proof) := by
  intro s c h
  unfold witnessUniqueRow at h
  split_row h
  cases h
  exact pass_sound (.witnessUnique (by rw [List.cons_append, List.take_append_drop]) ‹_›)

/-- The check of `Matches.witnessUniqueBounded` is sound for it. -/
theorem witnessUniqueBoundedRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (witnessUniqueBoundedRow Γ G split text proof) := by
  intro s c h
  unfold witnessUniqueBoundedRow at h
  split_row h
  cases h
  exact pass_sound (.witnessUniqueBounded (by rw [List.cons_append, List.take_append_drop]) ‹_›)

/-- The check of `Matches.iff` is sound for it. -/
theorem iffRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (iffRow Γ split text proof) := by
  intro s c h
  unfold iffRow at h
  split_row h
  · rename_i dropped mode framed
    cases h
    exact pass_sound (.iff (conversely_sound framed) mode
      (by rw [List.cons_append, ← dropped, List.take_append_drop]))
  · have dropped := ‹List.drop _ _ = _›
    have mode := ‹Supposition.isConverse _ = true›
    have named := ‹Label.factName? _ = some _›
    obtain ⟨framed, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
    cases h
    exact pass_sound (.iffLabeled (conversely_sound framed) mode named
      (by rw [List.cons_append, ← dropped, List.take_append_drop]))
  · have named := ‹Label.factName? _ = some _›
    obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    have dropped := ‹List.drop _ _ = _›
    have mode := ‹Supposition.isConverse _ = true›
    have framed := ‹conversely _ = true›
    cases h
    exact pass_sound (.iffForwardLabeled (conversely_sound framed) mode named
      (by rw [List.cons_append, ← dropped, List.take_append_drop]))
  · obtain ⟨framed, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›
    obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›
    have dropped := ‹List.drop _ _ = _›
    have mode := ‹Supposition.isConverse _ = true›
    cases h
    exact pass_sound (.iffBothLabeled (conversely_sound framed) mode (by assumption) (by assumption)
      (by rw [List.cons_append, ← dropped, List.take_append_drop]))

/-- The check of `Matches.iffConverse` is sound for it. -/
theorem iffConverseRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (iffConverseRow Γ split text proof) := by
  intro s c h
  unfold iffConverseRow at h
  split_row h
  · cases h
    exact pass_sound (.iffConverse (by rw [List.cons_append, List.take_append_drop]))
  · have named := ‹Label.factName? _ = some _›
    obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    cases h
    exact pass_sound (.iffConverseLabeled named (by rw [List.cons_append, List.take_append_drop]))

/-- The check of `Matches.unmarkedCloses` is sound for it. -/
theorem unmarkedClosesRow_sound :
    RowSound J sig aux R Γ G text proof (unmarkedClosesRow R Γ G text proof) := by
  intro s c h
  unfold unmarkedClosesRow at h
  split_row h
  cases h
  exact pass_sound (.unmarkedCloses ‹_›)

/-- The check of `Matches.completingClaim` is sound for it. -/
theorem completingClaimRow_sound :
    RowSound J sig aux R Γ G text proof (completingClaimRow R Γ G text proof) := by
  intro s c h
  unfold completingClaimRow at h
  split_row h
  cases h
  exact require_sound.mono fun outside => .completingClaim outside

/-- The check of `Matches.obtain` is sound for it. -/
theorem obtainRow_sound :
    RowSound J sig aux R Γ G text proof (obtainRow R Γ G text proof) := by
  intro s c h
  unfold obtainRow at h
  split_row h
  obtain ⟨kind, valueFact, valueValue, equationFact, equationValue, equation⟩ :=
    ‹_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
  cases h
  exact pass_sound (.obtain kind valueFact valueValue equationFact equationValue equation)

/-- Deferred unfolding across an obtain retains both its equation and its original places. -/
theorem obtainDeferredRow_sound :
    RowSound J sig aux R Γ G text proof (obtainDeferredRow R Γ G text proof) := by
  intro s c h
  unfold obtainDeferredRow at h
  split_row h
  obtain ⟨rfl, rfl, kind, valueFact, valueValue, equationFact, equationValue, equation⟩ :=
    ‹_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
  cases h
  exact require_sound.mono fun mentions =>
    .obtainDeferred kind valueFact valueValue equationFact equationValue equation
      (mentionsAt_sound mentions)

/-- The check of `Matches.asConjunction` is sound for it. -/
theorem asConjunctionRow_sound :
    RowSound J sig aux R Γ G text proof (asConjunctionRow R Γ G text proof) := by
  intro s c h
  unfold asConjunctionRow at h
  split at h
  · cases h
    exact trust_sound.mono Matches.aimAsConjunction
  · split_row h
    cases h
    exact trust_sound.mono (.asConjunction (partLabel_sound ‹_›))
  · cases h

/-- The check of `Matches.parts` is sound for it. -/
theorem partsRow_sound {splits : List Nat} :
    RowSound J sig aux R Γ G text proof (partsRow R Γ G splits text proof) := by
  intro s c h
  unfold partsRow at h
  split_row h
  obtain ⟨conts, assigned, same⟩ := Option.map_eq_some_iff.1 h
  cases same
  exact pass_sound (.parts (partsAssign_sound assigned))

/-- The check of `Matches.disjunction` is sound for it. -/
theorem disjunctionRow_sound {named : List Nat} :
    RowSound J sig aux R Γ G text proof (disjunctionRow Γ named text proof) := by
  intro s c h
  unfold disjunctionRow at h
  split_row h
  rename_i assigned
  cases h
  exact (both_sound require_sound (disjunctItems_sound assigned)).mono
    fun ⟨⟨counted, given⟩, items⟩ => .disjunction counted given items

/-- The check of `Matches.disjunctionOf` is sound for it. -/
theorem disjunctionOfRow_sound {named : List Nat} :
    RowSound J sig aux R Γ G text proof (disjunctionOfRow Γ named text proof) := by
  intro s c h
  unfold disjunctionOfRow at h
  split_row h
  rename_i assigned
  cases h
  exact (both_sound require_sound (disjunctItems_sound assigned)).mono
    fun ⟨⟨notExcluded, given⟩, items⟩ => .disjunctionOf notExcluded given items

/-- The check of `Matches.propositionCases` is sound for it. -/
theorem propositionCasesRow_sound {goalHolds : List Bool} {named : List Nat} :
    RowSound J sig aux R Γ G text proof (propositionCasesRow Γ goalHolds named text proof) := by
  intro s c h
  unfold propositionCasesRow at h
  split_row h
  rename_i assigned
  cases h
  exact (both_sound convClaimWithin_sound
      (both_sound (omittedCheck_sound _ _) (disjunctItems_sound assigned))).mono
    fun ⟨negates, omitted, items⟩ =>
      .propositionCases ‹Split.proposition? _ = _› negates omitted items

/-- A source-provided unmarked pre-case context is never accepted without its unfolding check. -/
theorem unfoldingBeforeViewRow_sound {actual : Context} :
    RowSound J sig aux R Γ G text proof (unfoldingBeforeViewRow R Γ G actual text proof) := by
  intro s c h
  unfold unfoldingBeforeViewRow at h
  split_row h
  cases h
  exact (both_sound require_sound (both_sound convClaim_sound unfoldsBeforeViewCheck_sound)).mono
    fun ⟨follows, conv, unfolds⟩ => .unfoldingBeforeView follows conv unfolds

/-- The listed-disjunction view retains introduction evidence and checks every actual case. -/
theorem disjunctionViewedRow_sound {named : List Nat} {variants : List CaseVariant} :
    RowSound J sig aux R Γ G text proof (disjunctionViewedRow Γ G named variants text proof) := by
  intro s c h
  unfold disjunctionViewedRow at h
  split_row h
  cases h
  apply Sound.mono
  · apply both_sound
    · exact disjunctionView_sound ‹_›
    · apply both_sound
      · exact require_sound
      · exact both_sound (disjunctItems_sound ‹_›) (caseContinuations_sound ‹_›)
  rintro ⟨⟨front, unfolding, source, normal⟩, counts, items, views⟩
  obtain ⟨counted, given⟩ := counts
  exact .disjunctionViewed source normal unfolding counted given items views

/-- The known-disjunction view retains its original leaf and all source cases. -/
theorem disjunctionOfViewedRow_sound {named : List Nat} {variants : List CaseVariant} :
    RowSound J sig aux R Γ G text proof (disjunctionOfViewedRow Γ G named variants text proof) := by
  intro s c h
  unfold disjunctionOfViewedRow at h
  split_row h
  cases h
  apply Sound.mono
  · apply both_sound
    · exact disjunctionView_sound ‹_›
    · apply both_sound
      · exact require_sound
      · exact both_sound (disjunctItems_sound ‹_›) (caseContinuations_sound ‹_›)
  rintro ⟨⟨front, unfolding, source, _⟩, counts, items, views⟩
  obtain ⟨notEm, given⟩ := counts
  cases source
  simpa only [List.append_nil] using
    (Matches.disjunctionOfViewed unfolding notEm given items views)

/-- Viewed proposition cases retain the comparison of the two formulas, omitted-case evidence and
every actual proof and source body. -/
theorem propositionCasesViewedRow_sound {goalHolds : List Bool} {named : List Nat}
    {variants : List CaseVariant} :
    RowSound J sig aux R Γ G text proof
      (propositionCasesViewedRow Γ G goalHolds named variants text proof) := by
  intro s c h
  unfold propositionCasesViewedRow at h
  split_row h
  cases h
  refine (both_sound (disjunctionView_sound ‹_›) (both_sound convClaimWithin_sound
    (both_sound (omittedCheck_sound _ _)
      (both_sound (disjunctItems_sound ‹_›) (caseContinuations_sound ‹_›))))).mono ?_
  rintro ⟨⟨front, unfolding, source, _⟩, negates, omitted, items, views⟩
  cases source
  simpa only [List.append_nil] using
    (Matches.propositionCasesViewed ‹Split.proposition? _ = _› negates unfolding omitted items
      views)

/-- The check of `Matches.unfoldingCases` is sound for it. -/
theorem unfoldingCasesRow_sound :
    RowSound J sig aux R Γ G text proof (unfoldingCasesRow Γ G text proof) := by
  intro s c h
  unfold unfoldingCasesRow at h
  split_row h
  cases h
  exact (both_sound require_sound (both_sound convClaim_sound unfoldsBeforeCheck_sound)).mono
    fun ⟨follows, conv, before⟩ => .unfoldingCases follows conv before

/-- A labeled conjunction keeps both actual proofs and every source sentence. -/
theorem partTailRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (partTailRow R Γ split text proof) := by
  intro s c h
  unfold partTailRow at h
  split_row h
  cases h
  exact pass_sound (.partTail ‹R.part? = _› (by rw [List.cons_append, List.take_append_drop]))

/-- The check of `Matches.aimPart` is sound for it. -/
theorem aimPartRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (aimPartRow R Γ split text proof) := by
  intro s c h
  unfold aimPartRow at h
  split_row h
  cases h
  exact pass_sound (.aimPart (by rw [List.cons_append, List.take_append_drop]))

/-- The check of `Matches.aimClaim` is sound for it. -/
theorem aimClaimRow_sound {split : Nat} :
    RowSound J sig aux R Γ G text proof (aimClaimRow R Γ G split text proof) := by
  intro s c h
  unfold aimClaimRow at h
  split_row h
  cases h
  exact pass_sound (.aimClaim (by rw [List.cons_append, List.take_append_drop]))

/-- The check of `Matches.aimOtherDirection` is sound for it. -/
theorem aimOtherDirectionRow_sound {split index : Nat} {inOrder : Bool} :
    RowSound J sig aux R Γ G text proof
      (aimOtherDirectionRow R Γ G split index inOrder text proof) := by
  intro s c h
  cases inOrder <;> unfold aimOtherDirectionRow at h <;> split_row h
  · have kind := ‹Entry.kind _ = EntryKind.fact›
    have found := ‹Γ[index]? = some _›
    have sides := ‹Term.sides? _ = some _›
    have reversed := ‹Term.reversed? _ = some _›
    cases h
    exact (both_sound convClaim_sound convClaim_sound).mono fun ⟨left, right⟩ =>
      .aimOtherDirection (by rw [List.cons_append, List.take_append_drop]) rfl
        (List.mem_of_getElem? found) kind sides (.inr ⟨left, right⟩) reversed
  · have kind := ‹Entry.kind _ = EntryKind.fact›
    have found := ‹Γ[index]? = some _›
    have sides := ‹Term.sides? _ = some _›
    have reversed := ‹Term.reversed? _ = some _›
    cases h
    exact (both_sound convClaim_sound convClaim_sound).mono fun ⟨left, right⟩ =>
      .aimOtherDirection (by rw [List.cons_append, List.take_append_drop]) rfl
        (List.mem_of_getElem? found) kind sides (.inl ⟨left, right⟩) reversed

/-- The check of `Matches.statedMotive` is sound for it. -/
theorem statedMotiveRow_sound :
    RowSound J sig aux R Γ G text proof (statedMotiveRow Γ G text proof) := by
  intro s c h
  unfold statedMotiveRow at h
  split_row h
  obtain ⟨firstFact, jValue, three, facts⟩ := ‹_ ∧ _ ∧ _ ∧ _›
  cases h
  exact pass_sound (.statedMotive firstFact jValue three facts)

/-- The check of `Matches.claimNote` is sound for it. -/
theorem claimNoteRow_sound {body? : Option Text} :
    RowSound J sig aux R Γ G text proof (claimNoteRow R Γ G body? text proof) := by
  intro s c h
  unfold claimNoteRow at h
  split_row h
  cases h
  exact pass_sound (.claimNote (by assumption) (by assumption))

/-- The check of `Matches.claimCloses`, `claimClosesSymm` and `claimClosesWith` is sound for
them. -/
theorem claimClosesRow_sound {body? : Option Text} :
    RowSound J sig aux R Γ G text proof (claimClosesRow R Γ G body? text proof) := by
  intro s c h
  unfold claimClosesRow at h
  split_row h
  · cases h
    exact pass_sound (.claimCloses (by assumption) (by assumption))
  · cases h
    exact pass_sound (.claimClosesSymm (by assumption) (by assumption))
  · cases h
    exact trust_sound.mono fun derives => .claimClosesWith (by assumption) (by assumption) derives

/-- The check of `Matches.claimContradiction` is sound for it. -/
theorem claimContradictionRow_sound {body? : Option Text} :
    RowSound J sig aux R Γ G text proof (claimContradictionRow R Γ G body? text proof) := by
  intro s c h
  unfold claimContradictionRow at h
  split_row h
  cases h
  exact pass_sound (.claimContradiction (by assumption) (by assumption))

/-- A reason layer's check is sound for `Matches.reason` over its base's row. -/
theorem reasonLayer_sound {base : Text → RowCheck}
    (sound : ∀ text', RowSound J sig aux R Γ G text' proof (base text')) :
    RowSound J sig aux R Γ G text proof (reasonLayer base text) := by
  intro s c h
  unfold reasonLayer at h
  split_row h
  obtain ⟨primary, within⟩ := ‹_ ∧ _›
  cases h
  exact (sound _ _ _ (by assumption)).mono fun m => .reason (by assumption) m primary within

/-- The check of a reason with a proof is sound for `ProofReason`. -/
theorem proofReasonCheck_sound {Γ : Context} :
    ∀ {r : Reason} {reason reasonProof : Term} {why : ProofWhy} {name : Lean.Name}
      {hidden : List Nat} {c : Check},
      proofReasonCheck sig Γ r reason reasonProof why = some (name, hidden, c) →
      Sound J c (ProofReason J sig Γ r reason reasonProof name hidden)
  | .fact p, _, _, .known known, _, _, _, h => by
    simp only [proofReasonCheck, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (knownCheck_sound known).mono .known
  | .derived op variables operands on selection, reason, reasonProof, .operation latest?, _, _, _,
      h => by
    simp only [proofReasonCheck] at h
    split at h
    · rename_i sources found
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (both_sound trust_sound trust_sound).mono fun ⟨latest, derives⟩ =>
        .operation (operatedOn_sound found) latest derives
    · cases h
  | .word _, _, _, _, _, _, _, h | .cited _, _, _, _, _, _, _, h
  | .unfolding _ _, _, _, _, _, _, _, h | .extensionality, _, _, _, _, _, _, h
  | .fact _, _, _, .operation _, _, _, _, h
  | .derived .., _, _, .known _, _, _, _, h => by simp [proofReasonCheck] at h

/-- A reasoned layer's check is sound for `Matches.reasoned` over its base's row, read in the
context with the reason. -/
theorem reasonedLayer_sound {why : ProofWhy} {base : Context → Text → Skeleton → RowCheck}
    (sound : ∀ Γ' text' proof', RowSound J sig aux R Γ' G text' proof' (base Γ' text' proof')) :
    RowSound J sig aux R Γ G text proof (reasonedLayer sig aux Γ why base text proof) := by
  intro s c h
  unfold reasonedLayer at h
  split_row h
  obtain ⟨primary, avoids, within⟩ := ‹_ ∧ _ ∧ _›
  cases h
  exact (both_sound (proofReasonCheck_sound ‹proofReasonCheck _ _ _ _ _ _ = _›)
    (sound _ _ _ _ _ ‹base _ _ _ = _›)).mono
    fun both => .reasoned both.1 both.2 primary avoids within

/-- A label layer's check is sound for `Matches.labeled` over its base's row. -/
theorem labeledLayer_sound {base : Text → RowCheck}
    (sound : ∀ text', RowSound J sig aux R Γ G text' proof (base text')) :
    RowSound J sig aux R Γ G text proof (labeledLayer aux base text) := by
  intro s c h
  unfold labeledLayer at h
  split_row h
  cases h
  exact (sound _ _ _ (by assumption)).mono fun m =>
    .labeled (by assumption) m (by assumption) (by assumption)

/-- An aside layer's check is sound for `Matches.aside` over its base's row. -/
theorem asideLayer_sound {base : Text → RowCheck}
    (sound : ∀ text', RowSound J sig aux R Γ G text' proof (base text')) :
    RowSound J sig aux R Γ G text proof (asideLayer base text) := by
  intro s c h
  unfold asideLayer at h
  split_row h
  obtain ⟨restUses, within⟩ := ‹_ ∧ _›
  cases h
  exact (sound _ _ _ (by assumption)).mono fun m => .aside m restUses within

/-- A case-text wrapper retains its checked base row and recomputes every branch transport. -/
theorem caseTextsRow_sound {base : Row} {bodies : Option (List Text)}
    (sound : RowSound J sig aux R Γ G text proof (checkRow sig aux R Γ G text proof base)) :
    RowSound J sig aux R Γ G text proof (checkRow sig aux R Γ G text proof (.caseTexts base bodies)) := by
  intro actual claims found
  simp only [checkRow] at found
  split at found <;> try contradiction
  rename_i step premises read
  obtain ⟨viewed, chosen, pair⟩ := Option.map_eq_some_iff.1 found
  cases pair
  exact (sound step claims read).mono fun matching => Matches.caseTexts matching chosen

/-- A scoped context copy preserves its base row and checks the same existing conversion
judgment, with its independently enforced presentation cap. -/
theorem copyUseRow_sound {base : Row} {choice : UseCopy}
    (sound : RowSound J sig aux R Γ G text proof (checkRow sig aux R Γ G text proof base)) :
    RowSound J sig aux R Γ G text proof (checkRow sig aux R Γ G text proof (.copyUse base choice)) := by
  intro copied claims found
  simp only [checkRow] at found
  split at found <;> try contradiction
  rename_i step premises read
  split at found <;> try contradiction
  rename_i selected part claim chosen
  cases found
  exact (both_sound (sound step premises read)
    (convClaimWithin_sound (cap := .default))).mono fun ⟨matching, same⟩ =>
      .copyUse matching chosen same

/-- Each row's check is sound for its row. -/
theorem checkRow_sound : ∀ (row : Row) {Γ : Context} {text : Text} {proof : Skeleton},
    RowSound J sig aux R Γ G text proof (checkRow sig aux R Γ G text proof row)
  | .caseTexts base bodies => caseTextsRow_sound (checkRow_sound base)
  | .copyUse base choice => copyUseRow_sound (checkRow_sound base)
  | .prepared => by
    intro s c h
    simp only [checkRow, preparedRow] at h
    split_row h
    cases h
    exact pass_sound .prepared
  | .claimNote _ => claimNoteRow_sound
  | .claimCloses _ => claimClosesRow_sound
  | .claimContradiction _ => claimContradictionRow_sound
  | .reason base => reasonLayer_sound fun _ => checkRow_sound base
  | .labeled base => labeledLayer_sound fun _ => checkRow_sound base
  | .aside base => asideLayer_sound fun _ => checkRow_sound base
  | .reasoned _ base => reasonedLayer_sound fun _ _ _ => checkRow_sound base
  | .ifDesired => ifDesiredRow_sound
  | .desiredImplicit => desiredImplicitRow_sound
  | .contradicts => contradictsRow_sound
  | .exist => existRow_sound
  | .existSeveral => existSeveralRow_sound
  | .existEach => existEachRow_sound
  | .suffices => sufficesRow_sound
  | .sufficesExtensionality => sufficesExtensionalityRow_sound
  | .sufficesByDefinition => sufficesByDefinitionRow_sound
  | .remainsConjunct _ _ => remainsConjunctRow_sound
  | .introduce => introduceRow_sound
  | .introduceSuch => introduceSuchRow_sound
  | .introduceSuchDep => introduceSuchDepRow_sound
  | .define => defineRow_sound
  | .defineFact => defineFactRow_sound
  | .defineBy => defineByRow_sound
  | .defineUnique => defineUniqueRow_sound
  | .witness => witnessRow_sound
  | .witnessBounds actual => witnessBoundsRow_sound actual
  | .witnessUnique _ => witnessUniqueRow_sound
  | .witnessUniqueBounded _ => witnessUniqueBoundedRow_sound
  | .suppose => supposeRow_sound
  | .supposeDep => supposeDepRow_sound
  | .supposeCase => supposeCaseRow_sound
  | .withoutLoss _ => withoutLossRow_sound
  | .supposeContrary => supposeContraryRow_sound
  | .byContradiction => byContradictionRow_sound
  | .iff _ => iffRow_sound
  | .iffConverse _ => iffConverseRow_sound
  | .unmarkedCloses => unmarkedClosesRow_sound
  | .completingClaim => completingClaimRow_sound
  | .substitute => substituteRow_sound
  | .substituteKnown => substituteKnownRow_sound
  | .substituteMoreKnown => substituteMoreKnownRow_sound
  | .substituteBundle => substituteBundleRow_sound
  | .substituteBundleInline => substituteBundleInlineRow_sound
  | .parts _ => partsRow_sound
  | .asConjunction => asConjunctionRow_sound
  | .completes => completesRow_sound
  | .consequence => consequenceRow_sound
  | .block => blockRow_sound
  | .cases _ _ => casesRow_sound
  | .induction _ => inductionRow_sound
  | .inductionAlong => inductionAlongRow_sound
  | .inversion _ _ => inversionRow_sound
  | .computation _ => computationRow_sound
  | .simultaneous _ _ => simultaneousRow_sound
  | .simultaneousParts _ _ => simultaneousPartsRow_sound
  | .disjunction _ => disjunctionRow_sound
  | .disjunctionOf _ => disjunctionOfRow_sound
  | .propositionCases _ _ => propositionCasesRow_sound
  | .disjunctionViews .listed _ _ => disjunctionViewedRow_sound
  | .disjunctionViews .known _ _ => disjunctionOfViewedRow_sound
  | .disjunctionViews (.proposition _) _ _ => propositionCasesViewedRow_sound
  | .unfoldingCases => unfoldingCasesRow_sound
  | .unfoldingBeforeView _ => unfoldingBeforeViewRow_sound
  | .partTail _ => partTailRow_sound
  | .aimPart _ => aimPartRow_sound
  | .aimClaim _ => aimClaimRow_sound
  | .aimRestate => aimRestateRow_sound
  | .aimNothing => aimNothingRow_sound
  | .aimOtherDirection _ _ _ => aimOtherDirectionRow_sound
  | .inductionClause _ => inductionClauseRow_sound
  | .conditionSuppose _ => conditionSupposeRow_sound
  | .aimCondition => aimConditionRow_sound
  | .impliedClaim => impliedClaimRow_sound
  | .impliedCompleting => impliedCompletingRow_sound
  | .impliedCloses => impliedClosesRow_sound
  | .conditionsClosed => conditionsClosedRow_sound
  | .shown => shownRow_sound
  | .lead => leadRow_sound
  | .obtain => obtainRow_sound
  | .obtainDeferred => obtainDeferredRow_sound
  | .statedMotive => statedMotiveRow_sound

/-! ## What every step asserts -/

/-- The checker's recursive call is sound for the relation `R`: whatever it accepts, on claims
that hold, is related. -/
def RecurSound (J : Judgments) (recur : Recur)
    (Rel : Replayable → Context → Term → Text → Skeleton → Prop) : Prop :=
  ∀ R Γ G text proof d, Sound J (recur R Γ G text proof d) (Rel R Γ G text proof)

/-- The check of an obligation's discharge is sound for `Discharges`, given that the
recursive call is sound for `Corr`. -/
theorem dischargeCheck_sound {recur : Recur} (sound : RecurSound J recur (CorrAt J sig aux))
    {complete : Bool} {R : Replayable} {o : Obligated} {block? : Option Derivation} :
    Sound J (dischargeCheck sig recur complete R o block?)
      (∀ d, o.discharge? = some d → Discharges J sig aux R o.ctx o.statement d o.proof) := by
  unfold dischargeCheck
  split
  · exact pass_sound fun d some => by
      rw [‹o.discharge? = none›] at some
      cases some
  · have discharge := ‹o.discharge? = _›
    split
    · exact require_sound.mono fun same d some => by
        rw [discharge] at some
        cases some
        rw [‹o.proof = _›, same]
        exact .term
    · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact none_sound
    · split
      · exact pass_sound fun d some => by
          rw [discharge] at some
          cases some
          rw [‹o.proof = _›]
          exact .draft
      · exact none_sound
  · have discharge := ‹o.discharge? = _›
    exact (sound _ _ _ _ _ _).mono fun corr d' some => by
      rw [discharge] at some
      cases some
      exact .block corr
  · exact none_sound
  · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact trust_sound.mono fun evident d some => by
        rw [discharge] at some
        cases some
        rw [‹o.proof = _›]
        exact .inspection evident
    · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact citedContradictionCheck_sound.mono fun evident d some => by
        rw [discharge] at some
        cases some
        rw [‹o.proof = _›]
        exact .citedContradiction evident
    · exact none_sound

/-- The check of each obligation's discharge is sound for each. -/
theorem dischargesCheck_sound {recur : Recur} (sound : RecurSound J recur (CorrAt J sig aux))
    {complete : Bool} {R : Replayable} :
    ∀ (os : List Obligated) (blocks : List (Option Derivation)),
      Sound J (dischargesCheck sig recur complete R os blocks)
        (∀ o ∈ os, ∀ d, o.discharge? = some d →
          Discharges J sig aux R o.ctx o.statement d o.proof)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | o :: os, blocks =>
    (both_sound (dischargeCheck_sound sound) (dischargesCheck_sound sound os blocks.tail)).mono
      fun ⟨first, rest⟩ o' mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ first
        | inr later => exact rest o' later

/-- The check of each obligation's reasons is sound for each (`ReasonsHold`). -/
theorem obligationReasonsCheck_sound {group : Option InductionGroup} :
    ∀ (os : List Obligated) (ws : List (List ReasonWitness)),
      Sound J (obligationReasonsCheck sig aux (group := group) os ws)
        (∀ o ∈ os,
          ReasonsHold J sig aux (group := group) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | o :: os, ws =>
    (both_sound (reasonsCheck_sound o.reasons _) (obligationReasonsCheck_sound os ws.tail)).mono
      fun ⟨first, rest⟩ o' mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ first
        | inr later => exact rest o' later

/-- The check of each continuation is sound for each, for whatever relation the
recursive call is sound for. -/
theorem continuationsCheck_sound {recur : Recur}
    {Rel : Replayable → Context → Term → Text → Skeleton → Prop} (sound : RecurSound J recur Rel)
    {R : Replayable} {s : Step} : ∀ (cs : List Continuation) (ds : List Derivation),
      Sound J (continuationsCheck recur R s cs ds)
        (∀ c ∈ cs, Rel (R.into s c) c.ctx c.goal c.text c.proof)
  | [], [] => pass_sound fun _ mem => nomatch mem
  | [], _ :: _ => none_sound
  | _ :: _, [] => none_sound
  | c :: cs, d :: ds =>
    (both_sound (sound (R.into s c) c.ctx c.goal c.text c.proof d)
      (continuationsCheck_sound sound cs ds)).mono
      fun ⟨first, rest⟩ c' mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ first
        | inr later => exact rest c' later

/-- The check of what every step asserts is sound for `Corr.step`'s premises but its row. -/
theorem stepCheck_sound {recur : Recur} (sound : RecurSound J recur (CorrAt J sig aux))
    {complete : Bool} {R : Replayable} {s : Step} {blocks : List (Option Derivation)}
    {reasons : List (List ReasonWitness)} {continuations : List Derivation} :
    Sound J (stepCheck recur complete sig aux R s blocks reasons continuations)
      ((∀ p ∈ s.statements, J.conv p.1 p.2.1 p.2.2) ∧
        (∀ o ∈ s.obligations, ∀ d, o.discharge? = some d →
          Discharges J sig aux (R.block s) o.ctx o.statement d o.proof) ∧
        (∀ o ∈ s.obligations,
          ReasonsHold J sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons) ∧
        (∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true) ∧
        (∀ c ∈ s.continuations, CorrAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof)) :=
  both_sound (all_sound fun _ _ => convClaim_sound)
    (both_sound (dischargesCheck_sound sound _ _)
      (both_sound (obligationReasonsCheck_sound _ _)
        (both_sound require_sound (continuationsCheck_sound sound _ _))))

/-- The checker is sound at any fuel, whether it refuses drafts or not. -/
theorem checkWith_sound {complete : Bool} :
    ∀ fuel, RecurSound J (checkWith sig aux complete fuel) (CorrAt J sig aux)
  | 0, _, _, _, _, _, _ => none_sound
  | fuel + 1, R, Γ, G, text, proof, .step row blocks reasons continuations => by
    dsimp only [checkWith]
    split
    · exact (both_sound (checkRow_sound row _ _ ‹checkRow _ _ _ _ _ _ _ _ = _›)
        (stepCheck_sound (checkWith_sound fuel))).mono
        fun ⟨row, statements, discharged, reasons, uses, continuations⟩ =>
          .step row statements discharged reasons uses continuations
    · exact none_sound

end Checker

open Checker

/-- **Soundness of the checker.** If it accepts a derivation, on trusted claims each of which
holds under `J`, the text corresponds to the proof under `J`. -/
theorem checkDerivation_sound {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {d : Derivation}
    {complete : Bool} {claims : List TrustedClaim}
    (accepted : checkDerivation sig aux Γ G text proof d complete = some claims)
    (holds : ∀ c ∈ claims, c.Holds J) : Corr J sig aux Γ G text proof :=
  checkWith_sound d.depth {} Γ G text proof d claims accepted holds

/-- **Soundness of the checker on a certificate.** If it accepts a certificate, and each assertion
it returns holds under `J`, the certificate's text corresponds to its proof under `J`. -/
theorem Certificate.check_sound {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} {complete : Bool} {assertions : List Assertion}
    (accepted : cert.check sig aux complete = some assertions)
    (holds : ∀ a ∈ assertions, a.claim.Holds J) :
    Corr J sig aux cert.context cert.goal cert.text cert.skeleton := by
  unfold Certificate.check at accepted
  split at accepted
  · split at accepted
    · rename_i needed found
      split at accepted
      · rename_i covers
        cases accepted
        exact checkDerivation_sound found fun c mem => by
          obtain ⟨a, asserted, same⟩ := covers.1 c mem
          exact same ▸ holds a asserted
      · cases accepted
    · cases accepted
  · cases accepted

end ArtaSemantics
