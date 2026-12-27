import ArtaSemantics.Complete

/-!
# The checker's completeness

The checker never refuses a text that corresponds: if `Corr J sig aux Γ G text proof`, some
derivation is accepted, on trusted claims each of which holds under `J`
(`checkDerivation_accepts`, and `Certificate.check_accepts`). The proof is by induction on the
correspondence: each row of `Matches` has a certificate row whose check yields the same step and
accepts on claims that hold (`checkRow_complete`), and what every step asserts, its statements,
discharges, reasons, uses, and continuations, the checker accepts, given derivations for the
blocks and continuations, at any fuel from the derivation's depth on (`checkWith_step`). The
claims it drops, a statement compared with itself, hold by `Judgments.conv_refl`.

Refusing drafts, the checker decides correspondence and completeness read off one derivation,
`CorrComplete`: it accepts exactly when that holds (`checkDerivation_corrComplete`,
`checkDerivation_accepts_complete`, `Certificate.check_accepts_complete`). The conjunction of
`Corr` and `Complete` is weaker, since each may hold by its own reading: a text whose `In each
remaining case, S` speaks of no case can correspond by a reading in which a draft elsewhere is
read and be complete by one in which it is not (`ArtaSemanticsTest.Completeness`).
-/

namespace ArtaSemantics.Checker

open ArtaSemantics

/-! ## Accepting checks -/

/-- A check accepts, on claims each of which holds under `J`. -/
def Accepts (J : Judgments) (c : Check) : Prop :=
  ∃ claims, c = some claims ∧ ∀ t ∈ claims, t.Holds J

variable {J : Judgments}

theorem pass_accepts : Accepts J pass := ⟨[], rfl, fun _ mem => nomatch mem⟩

theorem trust_accepts {t : TrustedClaim} (h : t.Holds J) : Accepts J (trust t) :=
  ⟨[t], rfl, fun _ mem => by cases List.mem_singleton.1 mem; exact h⟩

theorem citedContradictionCheck_accepts {sig : Signature} {Γ : Context} {against : List Cited} {φ j : Term}
    (h : CitedContradiction J sig Γ against φ j) :
    Accepts J (citedContradictionCheck sig Γ against φ j) := by
  obtain ⟨operands, found, derived⟩ := h
  unfold citedContradictionCheck
  rw [found]
  exact trust_accepts derived

/-- A comparison that holds is accepted: on no claim if the two terms are the same, on its own
claim otherwise. Equal terms ask nothing, by `Judgments.conv_refl`, and the checker drops them. -/
theorem convClaim_accepts {Γ : Context} {a b : Term} (h : J.conv Γ a b) :
    Accepts J (convClaim Γ a b) := by
  unfold convClaim
  split
  · exact pass_accepts
  · exact trust_accepts h

theorem convClaimWithin_accepts {cap : Transparency} {Γ : Context} {a b : Term} (h : J.conv Γ a b) :
    Accepts J (convClaimWithin cap Γ a b) := by
  unfold convClaimWithin
  split
  · exact pass_accepts
  · exact trust_accepts h

theorem require_accepts {p : Prop} [Decidable p] (h : p) : Accepts J (require p) := by
  unfold require
  rw [ite_eq_left h]
  exact pass_accepts

theorem both_accepts {a b : Check} (ha : Accepts J a) (hb : Accepts J b) :
    Accepts J (both a b) := by
  obtain ⟨x, rfl, hx⟩ := ha
  obtain ⟨y, rfl, hy⟩ := hb
  exact ⟨x ++ y, rfl, fun t mem => (List.mem_append.1 mem).elim (hx t) (hy t)⟩

theorem all_accepts {α : Type} {f : α → Check} :
    ∀ {xs : List α}, (∀ x ∈ xs, Accepts J (f x)) → Accepts J (all f xs)
  | [], _ => pass_accepts
  | x :: _, each =>
    both_accepts (each x (List.mem_cons_self ..))
      (all_accepts fun y mem => each y (List.mem_cons_of_mem x mem))

/-! ## Names and references -/

variable {sig : Signature} {aux : Auxiliaries}

/-- What a name denotes, `denotes?` finds. -/
theorem denotes?_complete {Γ : Context} {x : Lean.Name} {r : Ref} (h : Denotes sig Γ x r) :
    denotes? sig Γ x = some r := by
  cases h with
  | inContext notThis found notGone => simp [denotes?, notThis, found, notGone]
  | inSignature notThis found mem => simp [denotes?, notThis, found, mem]
  | latestFact found => simp [denotes?, found]

/-- What `the definition of x` cites, `definitionCited?` finds. -/
theorem definitionCited?_complete {Γ : Context} {x : Lean.Name} {r : Ref}
    (h : DefinitionCited sig Γ x r) : definitionCited? sig Γ x = some r := by
  cases h with
  | equation found kind => simp [definitionCited?, found, kind]
  | property notDefined found =>
    unfold definitionCited?
    rw [ite_eq_left notDefined, found]
  | library notDefined noProperty found =>
    unfold definitionCited?
    rw [ite_eq_left notDefined, noProperty, found]
  | definition notDefined noProperty noLibrary mem =>
    unfold definitionCited?
    rw [ite_eq_left notDefined, noProperty, noLibrary, ite_eq_left mem]

/-! ## Reasons -/

/-- Why a claim holds by definition, the checker accepts, by the witness of its rules. -/
theorem byDefinitionCheck_complete :
    ∀ {Γ : Context} {claim : Term}, ByDefinition J Γ claim →
      ∃ w, Accepts J (byDefinitionCheck Γ claim w)
  | Γ, _, .fact (e := e) mem kind conv => by
    obtain ⟨i, found⟩ := List.getElem?_of_mem mem
    exact ⟨.fact i, by
      simp only [byDefinitionCheck, found]
      exact both_accepts (require_accepts kind) (convClaim_accepts conv)⟩
  | _, _, .truth conv => ⟨.truth, convClaim_accepts conv⟩
  | _, _, .equation conv => ⟨.equation, convClaim_accepts conv⟩
  | _, _, .equivalence conv => ⟨.equivalence, convClaim_accepts conv⟩
  | _, _, .conjunction left right => by
    obtain ⟨wl, hl⟩ := byDefinitionCheck_complete left
    obtain ⟨wr, hr⟩ := byDefinitionCheck_complete right
    exact ⟨.conjunction wl wr, both_accepts hl hr⟩
  | _, _, .everyValue body => by
    obtain ⟨w, hw⟩ := byDefinitionCheck_complete body
    exact ⟨.everyValue w, hw⟩
  | _, _, .underHypothesis isProp body => by
    obtain ⟨w, hw⟩ := byDefinitionCheck_complete body
    exact ⟨.underHypothesis w, both_accepts (trust_accepts (t := .isProp _ _) isProp) hw⟩

/-- A restatement of the latest fact, the checker accepts, by the witness of which side. -/
theorem restatementCheck_complete {Γ argument : Context} {claim : Term}
    (h : ∃ e, argument.latestFact? = some e ∧
      (J.conv Γ e.type claim ∨ ∃ α a b, e.type = .eq α a b ∧ J.conv Γ (.eq α b a) claim)) :
    ∃ w, Accepts J (restatementCheck Γ argument claim w) := by
  obtain ⟨e, found, conv | ⟨α, a, b, equation, conv⟩⟩ := h
  · exact ⟨.restatement false, by simp only [restatementCheck, found]; exact convClaim_accepts conv⟩
  · refine ⟨.restatement true, ?_⟩
    simp only [restatementCheck, found, equation, Term.eq]
    exact convClaim_accepts conv

/-- What citing one thing asserts, the checker accepts. -/
theorem citedCheck_complete {group : Option InductionGroup} {Γ argument : Context} {claim : Term} {proof : Skeleton}
    {cites : Bool} :
    ∀ x : Cited, ReasonHolds J sig aux (group := group) Γ argument claim proof cites (.cited [x]) →
      Accepts J (citedCheck sig aux (group := group) Γ proof x)
  | .result name, h => by
    obtain ⟨r, denotes, used⟩ := h (.result name) (List.mem_singleton_self _)
    simp only [citedCheck, denotes?_complete denotes]
    exact require_accepts used
  | .inductionHypotheses none, h => require_accepts (h _ (List.mem_singleton_self _))
  | .inductionHypotheses (some field), h => require_accepts (h _ (List.mem_singleton_self _))
  | .definitionOf names, h => by
    have each := h (.definitionOf names) (List.mem_singleton_self _)
    refine all_accepts fun x mem => ?_
    obtain ⟨r, cited, used⟩ := each x mem
    simp only [definitionCited?_complete cited]
    exact require_accepts used
  | .term t, h => require_accepts (h _ (List.mem_singleton_self _))

/-- A known fact's proof, or a conjunct's, the checker accepts. -/
theorem knownProofCheck_complete {Γ : Context} :
    ∀ {p φ : Term}, KnownProof J Γ p φ → Accepts J (knownProofCheck Γ p φ)
  | _, _, .fact found kind conv => by
    simp only [knownProofCheck, found]
    exact both_accepts (require_accepts kind) (convClaim_accepts conv)
  | _, _, .left known conv => by
    simp only [knownProofCheck]
    exact both_accepts (knownProofCheck_complete known) (convClaim_accepts conv)
  | _, _, .right known conv => by
    simp only [knownProofCheck]
    exact both_accepts (knownProofCheck_complete known) (convClaim_accepts conv)


/-- What a reason asserts of an obligation, the checker accepts, by a witness. -/
theorem reasonCheck_complete {group : Option InductionGroup} {Γ argument : Context} {claim : Term} {proof : Skeleton}
    {cites : Bool} :
    ∀ r : Reason, ReasonHolds J sig aux (group := group) Γ argument claim proof cites r →
      ∃ w, Accepts J (reasonCheck sig aux (group := group) Γ argument claim proof cites r w)
  | .word .note, _ => ⟨.none, pass_accepts⟩
  | .word .consequence, h => ⟨.none, require_accepts h⟩
  | .word (.latest false), ⟨⟨e, found, used⟩, mentions⟩ =>
    ⟨.none, both_accepts (require_accepts (by simp [latestFactUsed, found, used]))
      (require_accepts mentions)⟩
  | .word (.latest true), ⟨e, found, used⟩ =>
    ⟨.none, require_accepts (by simp [latestEquationUsed, found, used])⟩
  | .word .clearly, h => ⟨.none, trust_accepts h⟩
  | .word .recall, h => by
    cases cites with
    | true => exact ⟨.none, by simp only [reasonCheck, ite_true]; exact pass_accepts⟩
    | false =>
      rcases h with ⟨e, mem, isFact, conv⟩ | never
      · obtain ⟨i, found⟩ := List.getElem?_of_mem mem
        refine ⟨.recall i, ?_⟩
        simp only [reasonCheck, Bool.false_eq_true, ite_false, found]
        exact both_accepts (require_accepts isFact) (convClaim_accepts conv)
      · cases never
  | .word .restatement, ⟨restates, mentions⟩ => by
    obtain ⟨w, hw⟩ := restatementCheck_complete restates
    exact ⟨w, both_accepts hw (require_accepts mentions)⟩
  | .word .definition, h => by
    obtain ⟨w, hw⟩ := byDefinitionCheck_complete h
    exact ⟨.definition w, hw⟩
  | .word .induction, h => ⟨.none, require_accepts h⟩
  | .cited xs, h => ⟨.none, all_accepts fun x mem =>
      citedCheck_complete (group := group) (argument := argument) (claim := claim) (cites := cites) x
        fun y mem' => by cases List.mem_singleton.1 mem'; exact h x mem⟩
  | .fact p, h => by
    rcases h with ⟨e, mem, isFact, used, part, partMem, conv⟩ | ⟨value, known, used⟩
    · obtain ⟨i, found⟩ := List.getElem?_of_mem mem
      obtain ⟨k, selected⟩ := List.getElem?_of_mem partMem
      refine ⟨.fact i k, ?_⟩
      simp only [reasonCheck, found, selected]
      exact both_accepts (require_accepts ⟨isFact, used⟩) (convClaim_accepts conv)
    · exact ⟨.factProjection value,
        both_accepts (knownProofCheck_complete known) (require_accepts used)⟩
  | .derived .., _ => ⟨.none, pass_accepts⟩
  | .unfolding .., _ => ⟨.none, pass_accepts⟩
  | .extensionality, _ => ⟨.none, pass_accepts⟩

/-- What a list of reasons asserts, the checker accepts, by a witness for each. -/
theorem reasonsCheck_complete {group : Option InductionGroup} {Γ argument : Context} {claim : Term} {proof : Skeleton}
    {cites : Bool} :
    ∀ rs : List Reason, (∀ r ∈ rs, ReasonHolds J sig aux (group := group) Γ argument claim proof cites r) →
      ∃ ws, Accepts J (reasonsCheck sig aux (group := group) Γ argument claim proof cites rs ws)
  | [], _ => ⟨[], pass_accepts⟩
  | r :: rs, holds => by
    obtain ⟨w, hw⟩ := reasonCheck_complete r (holds r (List.mem_cons_self ..))
    obtain ⟨ws, hws⟩ := reasonsCheck_complete rs fun r' mem => holds r' (List.mem_cons_of_mem _ mem)
    exact ⟨w :: ws, both_accepts hw hws⟩


/-- What each obligation's reasons assert, the checker accepts, by witnesses for each. -/
theorem obligationReasonsCheck_complete {group : Option InductionGroup} :
    ∀ os : List Obligated, (∀ o ∈ os,
        ReasonsHold J sig aux (group := group) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons) →
      ∃ ws, Accepts J (obligationReasonsCheck sig aux (group := group) os ws)
  | [], _ => ⟨[], pass_accepts⟩
  | o :: os, holds => by
    obtain ⟨w, hw⟩ := reasonsCheck_complete o.reasons (holds o (List.mem_cons_self ..))
    obtain ⟨ws, hws⟩ := obligationReasonsCheck_complete os fun o' mem =>
      holds o' (List.mem_cons_of_mem _ mem)
    exact ⟨w :: ws, both_accepts hw hws⟩

/-! ## Premises of the rows -/

theorem clearlyCheck_complete {Γ : Context} {reasons : List Reason}
    {leaves : List (Term × Skeleton)}
    (h : Reason.word .clearly ∈ reasons → ∀ leaf ∈ leaves, J.evident Γ leaf.1) :
    Accepts J (clearlyCheck Γ reasons leaves) := by
  unfold clearlyCheck
  split
  · exact all_accepts fun leaf mem => trust_accepts (h ‹_› leaf mem)
  · exact pass_accepts

theorem generalizedBindersCheck_complete {Γ : Context} {xs : Binders}
    (h : GeneralizedBinders J Γ xs) : Accepts J (generalizedBindersCheck Γ xs) := by
  obtain ⟨types, properties, found, typed, known⟩ := h
  simp only [generalizedBindersCheck, found]
  exact both_accepts (all_accepts fun pair mem => convClaim_accepts (typed pair mem))
    (all_accepts fun p mem => trust_accepts (t := .evident Γ p) (known p mem))

theorem bindsAloneCheck_complete {Γ : Context} {xs : Binders} {type : Term}
    (h : BindsAlone J Γ xs type) : Accepts J (bindsAloneCheck Γ xs type) := by
  unfold BindsAlone at h
  unfold bindsAloneCheck
  revert h
  cases xs.typeAt 0 <;> cases xs.asType? <;> intro h <;> dsimp only at h ⊢
  · exact require_accepts h
  · exact convClaim_accepts h
  · exact both_accepts (convClaim_accepts h.1) (require_accepts h.2)
  · exact both_accepts (convClaim_accepts h.1) (require_accepts h.2)

theorem bindsWithCheck_complete {Γ : Context} {x : Lean.Name} {xs : Binders} {type property : Term}
    (h : BindsWith J Γ x xs type property) : Accepts J (bindsWithCheck Γ x xs type property) := by
  obtain ⟨plain, typed, p, found, conv⟩ := h
  unfold bindsWithCheck
  rw [found]
  refine both_accepts (require_accepts plain) (both_accepts ?_ (convClaim_accepts conv))
  revert typed
  cases xs.typeAt 0 with
  | none => exact fun _ => pass_accepts
  | some τ => exact fun typed => convClaim_accepts (typed τ rfl)

theorem knownCheck_complete {Γ : Context} {p : Term}
    (h : (∃ e ∈ Γ, e.isFact = true ∧ ∃ part ∈ e.type.parts, J.conv Γ part p) ∨
      J.given Γ p ∨ J.evident Γ p ∨ (∃ proof, KnownProof J Γ proof p)) :
    ∃ known, Accepts J (knownCheck Γ p known) := by
  rcases h with ⟨e, mem, isFact, part, partMem, conv⟩ | given | evident | ⟨proof, known⟩
  · obtain ⟨i, found⟩ := List.getElem?_of_mem mem
    obtain ⟨k, partFound⟩ := List.getElem?_of_mem partMem
    exact ⟨.fact i k, by
      simp only [knownCheck, found, partFound]
      exact both_accepts (require_accepts isFact) (convClaim_accepts conv)⟩
  · exact ⟨.given, trust_accepts given⟩
  · exact ⟨.evident, trust_accepts evident⟩
  · exact ⟨.projected proof, knownProofCheck_complete known⟩

theorem operatedOn_complete {Γ : Context} :
    ∀ {on : List (Option Cited)} {latest : List Entry} {sources : List Term},
      OperatedOn sig Γ on latest sources → operatedOn sig Γ on latest = some sources
  | _, _, _, .nil => rfl
  | _, _, _, .named denotes rest => by
    simp only [operatedOn, denotes?_complete denotes, operatedOn_complete rest]
  | _, _, _, .latest rest => by
    simp only [operatedOn, operatedOn_complete rest, Option.map_some]
  | _, _, _, .term rest => by
    simp only [operatedOn, operatedOn_complete rest, Option.map_some]

/-- A reason with a proof that holds has a witness whose check finds it, its name and hidden
facts, and accepts. -/
theorem proofReasonCheck_complete {Γ : Context} {r : Reason} {reason reasonProof : Term}
    {name : Lean.Name} {hidden : List Nat}
    (h : ProofReason J sig Γ r reason reasonProof name hidden) :
    ∃ why c, proofReasonCheck sig Γ r reason reasonProof why = some (name, hidden, c) ∧
      Accepts J c := by
  cases h with
  | known known =>
    obtain ⟨k, accepts⟩ := knownCheck_complete known
    exact ⟨.known k, _, rfl, accepts⟩
  | @operation _ _ _ _ _ _ latest _ _ on equations derives =>
    exact ⟨.operation (some latest), _,
      by simp [proofReasonCheck, Context.equationIds, operatedOn_complete on],
      both_accepts (trust_accepts (t := .latestEquations _ _ _) equations)
        (trust_accepts (t := .derives _ _ _ _ _ _ _) derives)⟩

theorem eliminatorCheck_complete {Γ : Context} {target : Term} {induction : Bool} :
    ∀ {principle? : Option Cited} {e : Lean.Name},
      EliminatorFor J sig Γ target induction principle? e →
      Accepts J (eliminatorCheck sig Γ target induction principle? e)
  | none, _, h => trust_accepts h
  | some (.result _), _, ⟨same, denotes⟩ =>
    require_accepts ⟨same, denotes?_complete denotes⟩
  | some (.definitionOf _), _, h => nomatch h
  | some (.inductionHypotheses _), _, h => nomatch h
  | some (.term _), _, h => nomatch h

theorem atPlace_complete {places? : Option (List (Option Lean.Name))} {name : Lean.Name}
    (h : AtPlace places? name) : atPlace places? name = true := by
  cases places? with
  | none => rfl
  | some ps => exact decide_eq_true (h ps rfl)

theorem mentionsAt_complete {Γ : Context} {G : Term} {names : List Lean.Name}
    {places? : Option (List (Option Lean.Name))} (h : MentionsAt Γ G names places?) :
    mentionsAt Γ G names places? = true := by
  cases places? with
  | none => exact decide_eq_true h
  | some ps =>
    refine List.all_eq_true.2 fun p mem => ?_
    have each := h p mem
    cases p with
    | some hyp =>
      obtain ⟨e, found, notGone, mentions⟩ := each
      simp only [found]
      exact decide_eq_true ⟨notGone, mentions⟩
    | none => exact each

theorem unfoldsInCheck_complete {names : List Lean.Name}
    {places? : Option (List (Option Lean.Name))} {Γ Γ' : Context}
    (h : UnfoldsIn J names places? Γ Γ') : Accepts J (unfoldsInCheck names places? Γ Γ') := by
  obtain ⟨length, each⟩ := h
  refine both_accepts (require_accepts length) (all_accepts fun p mem => ?_)
  split
  · exact pass_accepts
  · rcases each p mem with same | ⟨same, place, unfolds⟩
    · contradiction
    · exact both_accepts (require_accepts ⟨same, atPlace_complete place⟩) (trust_accepts unfolds)

/-- A case's context, as a view reads it, the checker reads from the certificate. -/
theorem viewContext_complete {view : CaseView} {Γ ctx : Context} (h : view.Rel J Γ ctx) :
    ∃ unfolded? c, viewContext view Γ unfolded? = some (ctx, c) ∧ Accepts J c := by
  cases view with
  | asGiven =>
    cases (h : Γ = ctx)
    exact ⟨none, pass, rfl, pass_accepts⟩
  | unfolded names places? =>
    exact ⟨some ctx, _, rfl, unfoldsInCheck_complete h⟩

/-- The check accepts an independently valid case-context view. -/
theorem caseViewCheck_complete {view : CaseView} {original actual : Context}
    (h : view.Rel J original actual) : Accepts J (caseViewCheck view original actual) := by
  cases view with
  | asGiven => exact require_accepts h
  | unfolded => exact unfoldsInCheck_complete h

theorem caseContinuations_complete {view : CaseView} :
    ∀ {originals actuals : List Continuation}, CaseContinuations (view.Rel J) originals actuals →
      ∃ variants c, caseContinuations view originals variants = some (actuals, c) ∧ Accepts J c
  | _, _, .nil => ⟨[], pass, rfl, pass_accepts⟩
  | _, _, .cons (original := original) (actual := actual) (body := body) place same viewed rest => by
    obtain ⟨variants, c, found, accepted⟩ := caseContinuations_complete rest
    exact ⟨⟨actual, body⟩ :: variants, _, by simp [caseContinuations, place, same, found],
      both_accepts (caseViewCheck_complete viewed) accepted⟩

theorem disjunctionView_complete {Γ : Context} {G statement : Term}
    {reasonProof proof : Skeleton} {branches : List Branch} {front reasons : List Reason}
    {view : Context → Context → Prop}
    (h : CaseUnfolding J Γ G (.disjunction statement reasonProof branches) front proof view)
    (normal : front ≠ [] → reasons = []) :
    ∃ v c, view = v.Rel J ∧
      disjunctionView Γ G (front ++ reasons) proof =
        some ⟨reasons, statement, reasonProof, branches, v, c⟩ ∧ Accepts J c := by
  cases h with
  | none => exact ⟨.asGiven, pass, rfl, by simp [disjunctionView], pass_accepts⟩
  | eachCase conv mentions =>
    have empty := normal (by simp)
    subst reasons
    exact ⟨.unfolded _ _, _, rfl, by simp [disjunctionView],
      both_accepts (convClaim_accepts conv) (require_accepts (mentionsAt_complete mentions))⟩

/-- How a case analysis unfolds, the checker reads, with the same context view. -/
theorem caseUnfolding_complete {Γ : Context} {G : Term} {kind : SplitKind} {e : Lean.Name}
    {target : Term} {erased : SplitBindings} {branches : List Branch} {reasons : List Reason}
    {proof : Skeleton} {view : Context → Context → Prop}
    (h : CaseUnfolding J Γ G (.split kind e target erased branches) reasons proof view) :
    ∃ v c, view = v.Rel J ∧
      caseUnfolding Γ G kind reasons proof = some (e, target, erased, branches, v, c) ∧
      Accepts J c := by
  cases h with
  | none => exact ⟨.asGiven, pass, rfl, by simp [caseUnfolding], pass_accepts⟩
  | eachCase conv mentions =>
    exact ⟨.unfolded _ _, _, rfl, by simp [caseUnfolding],
      both_accepts (convClaim_accepts conv) (require_accepts (mentionsAt_complete mentions))⟩

theorem premisesKnown_complete {Γ : Context} {mode : PremiseMode} {binds : List Bind} :
    ∀ {used : List Nat} {premises : List (Option Label × Term)} {labels : List (Nat × Lean.Name)},
      PremisesKnown J Γ mode binds used premises labels →
      ∃ ks c, premisesKnown Γ mode binds used premises ks = some (labels, c) ∧ Accepts J c
  | _, _, _, .nil => ⟨[], pass, rfl, pass_accepts⟩
  | used, _, _, .cons (k := k) found isFact unused which conv suppositions rest => by
    obtain ⟨ks, c, found', accepts⟩ := premisesKnown_complete rest
    refine ⟨some k :: ks, _, ?_, both_accepts (convClaim_accepts conv) accepts⟩
    simp [premisesKnown, found, isFact, suppositions, found', unused, which]
  | used, _, _, .unified whole reflexive rest => by
    obtain ⟨ks, c, found', accepts⟩ := premisesKnown_complete rest
    subst whole
    exact ⟨none :: ks, c, by simp [premisesKnown, reflexive, found'], accepts⟩

theorem casesAssign_complete {mode : PremiseMode} {view : CaseView} {Γ : Context} {items : Text} :
    ∀ {used : CaseUses} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)},
      CasesAssign J mode (view.Rel J) Γ items used branches conts views →
      ∃ taken c, casesAssign mode view Γ items used branches taken = some (conts, views, c) ∧
        Accepts J c
  | _, _, _, _, .nil all => ⟨[], _, rfl, require_accepts all⟩
  | used, _, _, _, .given (i := i) found unused enough known viewed rest => by
    obtain ⟨ks, kc, known', knownAccepts⟩ := premisesKnown_complete known
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.given i ks unfolded? :: taken, _, ?_,
      both_accepts knownAccepts (both_accepts viewAccepts restAccepts)⟩
    simp [casesAssign, found, caseSentence, moveSentence, unused, enough, known', viewed', rest']
  | used, _, _, _, .each (i := i) found remaining viewed rest => by
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.each i unfolded? :: taken, _, ?_, both_accepts viewAccepts restAccepts⟩
    simp [casesAssign, found, remaining, viewed', rest']
  | used, _, _, _, .named (i := i) (j := j) found selected unused enough viewed rest => by
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.named i j unfolded? :: taken, _, ?_, both_accepts viewAccepts restAccepts⟩
    simp [casesAssign, found, selected, unused, enough, viewed', rest']
  | used, _, _, _, .omitted omitted viewed impossible rest => by
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.omitted unfolded? :: taken, _, ?_, both_accepts viewAccepts
      (both_accepts (trust_accepts (t := .evident _ .falsity) impossible) restAccepts)⟩
    simp only [casesAssign, omitted, ↓reduceIte, viewed', rest']

  | used, _, _, _, .givenBody (i := i) (actual := actual) found unused enough known same viewed rest => by
    obtain ⟨ks, kc, known', knownAccepts⟩ := premisesKnown_complete known
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.withBody (.given i ks unfolded?) actual :: taken, _, ?_,
      both_accepts knownAccepts (both_accepts viewAccepts restAccepts)⟩
    simp [casesAssign, found, caseSentence, moveSentence, unused, enough,
      same, known', viewed', rest']
  | used, _, _, _, .eachBody (i := i) (actual := actual) found remaining same viewed rest => by
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.withBody (.each i unfolded?) actual :: taken, _, ?_,
      both_accepts viewAccepts restAccepts⟩
    simp [casesAssign, found, remaining, same, viewed', rest']

  | used, _, _, _, .namedBody (i := i) (j := j) (actual := actual) found selected unused enough same viewed rest => by
    obtain ⟨unfolded?, vc, viewed', viewAccepts⟩ := viewContext_complete viewed
    obtain ⟨taken, rc, rest', restAccepts⟩ := casesAssign_complete rest
    refine ⟨.withBody (.named i j unfolded?) actual :: taken, _, ?_, both_accepts viewAccepts restAccepts⟩
    simp [casesAssign, found, selected, unused, enough, same, viewed', rest']

theorem splitLast_complete {α : Type} {last : α} :
    ∀ {init : List α}, splitLast (init ++ [last]) = some (init, last)
  | [] => rfl
  | [x] => rfl
  | x :: y :: more => by
    have rest := splitLast_complete (last := last) (init := y :: more)
    simp only [List.cons_append] at rest ⊢
    simp only [splitLast, rest, Option.map_some]

theorem placesChange_complete {restated : List (Lean.Name × Term)} {unfolded G : Term}
    {places? : Option (List (Option Lean.Name))}
    (h : ∀ ps, places? = some ps →
      (∀ x, some x ∈ ps → ∃ t, (x, t) ∈ restated) ∧ (none ∈ ps → unfolded ≠ G)) :
    placesChange restated unfolded G places? = true := by
  cases places? with
  | none => rfl
  | some ps =>
    obtain ⟨named, goal⟩ := h ps rfl
    refine List.all_eq_true.2 fun p mem => ?_
    cases p with
    | some x =>
      obtain ⟨t, found⟩ := named x mem
      exact List.any_eq_true.2 ⟨(x, t), found, decide_eq_true rfl⟩
    | none => exact decide_eq_true (goal mem)

theorem unfoldsBeforeCheck_complete {Γ : Context} {G : Term} {names : List Lean.Name}
    {places? : Option (List (Option Lean.Name))} {erased : List Nat}
    {restated : List (Lean.Name × Term)} {unfolded : Term}
    (h : UnfoldsBefore J Γ G names places? erased restated unfolded) :
    Accepts J (unfoldsBeforeCheck Γ G names places? erased restated unfolded) := by
  obtain ⟨length, each, atGoal, notAtGoal, changes, changed⟩ := h
  refine both_accepts (require_accepts length)
    (both_accepts (all_accepts fun p mem => ?_) (both_accepts ?_
      (both_accepts (require_accepts (placesChange_complete changes)) (require_accepts changed))))
  · obtain ⟨e, found, same, notGone, notDefinition, place, unfolds⟩ := each p mem
    simp only [found]
    exact both_accepts (require_accepts ⟨same, notGone, notDefinition, atPlace_complete place⟩)
      (trust_accepts unfolds)
  · split
    · exact trust_accepts (atGoal (goalAt_iff.1 ‹_›))
    · exact require_accepts (notAtGoal fun goal => ‹¬ _› (goalAt_iff.2 goal))

theorem unfoldsBeforeViewCheck_complete {Γ actual : Context} {G unfolded : Term}
    {names : List Lean.Name} {places? : Option (List (Option Lean.Name))}
    (h : UnfoldsBeforeView J Γ G names places? actual unfolded) :
    Accepts J (unfoldsBeforeViewCheck Γ G names places? actual unfolded) := by
  obtain ⟨mentions, context, atGoal, notAtGoal, changes⟩ := h
  unfold unfoldsBeforeViewCheck
  refine both_accepts (require_accepts (mentionsAt_complete mentions))
    (both_accepts (unfoldsInCheck_complete context)
      (both_accepts ?_ (require_accepts changes)))
  split
  · exact trust_accepts (atGoal (goalAt_iff.1 ‹_›))
  · exact require_accepts (notAtGoal fun goal => ‹¬ _› (goalAt_iff.2 goal))

theorem partLabel_complete {c : Char} {f : Frame} (h : PartLabel c f) : partLabel c f = true := by
  rcases h with rfl | rfl <;> exact decide_eq_true rfl

theorem partsAssign_complete :
    ∀ {previous? : Option Block} {labeled : List Block} {Γ : Context} {G : Term} {c : Char}
      {s : Sentence} {more : Text} {proof : Skeleton} {conts : List Continuation},
      PartsAssign previous? labeled Γ G c s more proof conts →
      ∃ splits, partsAssign splits previous? labeled Γ G c s more proof = some conts
  | _, _, _, _, _, _, _, _, _, .split (partText := partText) label more rest => by
    obtain ⟨splits, rest'⟩ := partsAssign_complete rest
    refine ⟨partText.length :: splits, ?_⟩
    subst more
    simp only [partsAssign, partLabel_complete label, ite_true, List.drop_left',
      List.take_left', rest', Option.map_some]
  | _, _, _, _, _, _, _, _, _, .last label =>
    ⟨[], by simp only [partsAssign, partLabel_complete label]; rfl⟩

theorem eachCase_complete {Γ : Context} {branches : List Branch} {sentence : Sentence}
    {place : Place} {previous? : Option Block} :
    ∀ {ks : List Nat} {s : Step}, EachCase Γ branches sentence place previous? ks s →
      eachCase Γ branches sentence place previous? ks = some s
  | _, _, .nil => rfl
  | _, _, .cons found supposition rest => by
    simp only [eachCase, found, supposition, eachCase_complete rest, Option.map_some]

theorem namedCases_complete {Γ : Context} {disjuncts : List Term} {branches : List Branch}
    {given : List Nat} {sentence : Sentence} {place : Place} {previous? : Option Block} :
    ∀ {taken : List Nat} {patterns : List Term} {taken' : List Nat} {s : Step},
      NamedCases J Γ disjuncts branches given sentence place previous? taken patterns taken' s →
      ∃ ks c, ks.length = patterns.length ∧
        namedCases Γ disjuncts branches given sentence place previous? taken patterns ks =
          some (taken', s, c) ∧ Accepts J c
  | _, _, _, _, .nil => ⟨[], pass, rfl, rfl, pass_accepts⟩
  | taken, _, _, _, .cons (k := k) given' untaken found conv branch isFact rest => by
    obtain ⟨ks, c, length, rest', accepts⟩ := namedCases_complete rest
    refine ⟨k :: ks, _, by simp [length], ?_, both_accepts (convClaim_accepts conv) accepts⟩
    simp only [namedCases, found, branch]
    rw [ite_eq_left ⟨given', untaken, by simp [isFact]⟩]
    simp only [rest', Option.map_some]

/-- In a list in increasing order, the first element with a property is the least. -/
theorem head?_filter_least {l : List Nat} {p : Nat → Bool} {k : Nat}
    (sorted : l.Pairwise (· < ·)) (mem : k ∈ l) (holds : p k = true)
    (least : ∀ k' ∈ l, p k' = true → k ≤ k') : (l.filter p).head? = some k := by
  induction l with
  | nil => cases mem
  | cons a t ih =>
    obtain ⟨below, sortedT⟩ := List.pairwise_cons.1 sorted
    by_cases pa : p a = true
    · rw [List.filter_cons_of_pos pa, List.head?_cons]
      rcases List.mem_cons.1 mem with same | later
      · rw [same]
      · have := below k later
        have := least a (List.mem_cons_self ..) pa
        omega
    · rw [List.filter_cons_of_neg pa]
      rcases List.mem_cons.1 mem with same | later
      · subst same
        exact absurd holds pa
      · exact ih sortedT later fun k' mem' => least k' (List.mem_cons_of_mem _ mem')

theorem disjunctItems_complete {Γ : Context} {disjuncts : List Term} {branches : List Branch}
    {given : List Nat} (sorted : given.Pairwise (· < ·)) :
    ∀ {taken : List Nat} {first : Bool} {previous? : Option Block} {items : Text} {s : Step},
      DisjunctItems J Γ disjuncts branches given taken first previous? items s →
      ∃ named c, disjunctItems Γ disjuncts branches given named taken first previous? items =
        some (s, c) ∧ Accepts J c
  | _, _, _, _, _, .nil all => ⟨[], _, rfl, require_accepts all⟩
  | taken, _, _, _, _, .case (k := k) given' untaken least branch isFact suppositions rest => by
    obtain ⟨named, c, rest', accepts⟩ := disjunctItems_complete sorted rest
    refine ⟨named, _, ?_, both_accepts (require_accepts (p := k ∈ given ∧ k ∉ taken ∧
      ∀ k' ∈ given, k' ∉ taken → k ≤ k') ⟨given', untaken, least⟩) accepts⟩
    have head : (given.filter (· ∉ taken)).head? = some k :=
      head?_filter_least sorted given' (decide_eq_true untaken) fun k' mem' notTaken =>
        least k' mem' (of_decide_eq_true notTaken)
    simp only [disjunctItems, head, branch, suppositions, isFact, rest', Option.map_some]
  | _, _, _, _, _, .named nonempty cases rest => by
    obtain ⟨ks, c, length, cases', accepts⟩ := namedCases_complete cases
    obtain ⟨named, c', rest', accepts'⟩ := disjunctItems_complete sorted rest
    refine ⟨ks ++ named, _, ?_, both_accepts accepts accepts'⟩
    simp only [disjunctItems, ← length, List.take_left', List.drop_left', cases', nonempty,
      ite_false, rest', Option.map_some]
  | _, _, _, _, _, .each remaining nonempty each rest => by
    obtain ⟨named, c, rest', accepts⟩ := disjunctItems_complete sorted rest
    refine ⟨named, _, ?_, accepts⟩
    simp only [disjunctItems, eachCase_complete each, rest']
    rw [ite_eq_left ⟨remaining, nonempty⟩]

/-- The branches a proof gives are in increasing order. -/
theorem givenBranches_sorted (branches : List Branch) :
    (givenBranches branches).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem omittedCheck_complete {Γ : Context} :
    ∀ {branches : List Branch}, (∀ b ∈ branches, b.isOmitted = true → OmittedCase J Γ b) →
      ∃ ws, Accepts J (omittedCheck Γ branches ws)
  | [], _ => ⟨[], pass_accepts⟩
  | .mk c binds goal proof :: branches, each => by
    obtain ⟨ws, accepts⟩ := omittedCheck_complete fun b mem => each b (List.mem_cons_of_mem _ mem)
    by_cases omitted : proof.isOmitted = true
    · rcases each _ (List.mem_cons_self ..) omitted with impossible | holds
      · refine ⟨false :: ws, ?_⟩
        simp only [omittedCheck, omitted, ite_true, List.headD_cons, Bool.false_eq_true, ite_false]
        exact both_accepts (trust_accepts (t := .evident _ .falsity) impossible) accepts
      · refine ⟨true :: ws, ?_⟩
        simp only [omittedCheck, omitted, ite_true, List.headD_cons]
        exact both_accepts (trust_accepts (t := .evident _ goal) holds) accepts
    · refine ⟨false :: ws, ?_⟩
      simp only [omittedCheck, omitted]
      exact both_accepts pass_accepts accepts

theorem conversely_complete {frames : List Frame}
    (h : frames = [] ∨ frames = [.aim .otherDirection]) : conversely frames = true := by
  rcases h with rfl | rfl <;> rfl

/-! ## The rows -/

/-- A substitution's equation known, the checker accepts. -/
theorem knownEquationCheck_complete {Γ : Context} {type x e j : Term}
    (h : KnownEquation J Γ type x e j) : Accepts J (knownEquationCheck Γ type x e j) := by
  rcases h with known | ⟨type', x', e', q, rfl, known, conv⟩
  · cases known with
    | fact found kind conv =>
      simp only [knownEquationCheck, knownProofCheck, found]
      exact both_accepts (require_accepts kind) (convClaim_accepts conv)
    | left known conv =>
      simp only [knownEquationCheck, knownProofCheck]
      exact both_accepts (knownProofCheck_complete known) (convClaim_accepts conv)
    | right known conv =>
      simp only [knownEquationCheck, knownProofCheck]
      exact both_accepts (knownProofCheck_complete known) (convClaim_accepts conv)
  · simp only [knownEquationCheck]
    exact both_accepts (knownProofCheck_complete known) (convClaim_accepts conv)

/-- A simultaneous induction's claims that are its motives, the checker accepts. -/
theorem claimsCheckAmong_complete {Γ : Context} {motives : List Term} {all : List Nat} :
    ∀ {seen : List Nat} {claims : List (Char × Term)} {ks : List Nat},
      ClaimsAmong J Γ motives all seen claims ks →
      Accepts J (claimsCheckAmong Γ motives all seen claims ks)
  | _, _, _, .nil => pass_accepts
  | _, _, _, .cons found conv rest => by
    simp only [claimsCheckAmong, found]
    exact both_accepts (convClaim_accepts conv) (claimsCheckAmong_complete rest)

/-- A simultaneous induction's claims that are its motives, the checker accepts. -/
theorem claimsCheck_complete {Γ : Context} {motives : List Term} {claims : List (Char × Term)}
    {ks : List Nat} (h : ClaimsAre J Γ motives claims ks) :
    Accepts J (claimsCheck Γ motives claims ks) :=
  claimsCheckAmong_complete h

/-- A simultaneous induction's head that names its claims' judgments, the checker accepts. -/
theorem judgmentsCheck_complete {Γ : Context} {motives : List Term} :
    ∀ {judgments : List Term} {ks : List Nat}, JudgmentsAre J Γ motives judgments ks →
      Accepts J (judgmentsCheck Γ motives judgments ks)
  | _, _, .nil => pass_accepts
  | _, _, .cons found conv rest => by
    simp only [judgmentsCheck, found]
    exact both_accepts (convClaim_accepts conv) (judgmentsCheck_complete rest)

/-- The recursors of the claims' types, as `J.recursor` gives them, the checker accepts. -/
theorem recursorsCheck_complete {Γ : Context} {r : Lean.Name} :
    ∀ {ks : List Nat} {es : List Lean.Name}, es = ks.map (J.recursor Γ r) →
      Accepts J (recursorsCheck Γ r ks es)
  | [], [], _ => pass_accepts
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [recursorsCheck]
    exact both_accepts (trust_accepts h.1) (recursorsCheck_complete h.2)

/-- An implicit target binding with the right value passes its finite check. -/
theorem caseValueCheck_complete {Γ : Context} {on : Term} {expected? : Option Term} {branch : Branch}
    (value : CaseValue J Γ on expected? branch) : Accepts J (caseValueCheck Γ on expected? branch) := by
  by_cases associated : unassociatedCaseLet on branch = true
  · simp only [CaseValue, associated, ite_true] at value
  simp only [CaseValue, associated, Bool.false_eq_true, ite_false] at value
  simp only [caseValueCheck, associated, Bool.false_eq_true, ite_false]
  cases found : caseValue? Γ on branch with
  | none => exact pass_accepts
  | some actual =>
    obtain ⟨ctx, actual⟩ := actual
    cases expected? with
    | none => simp only [found] at value
    | some expected =>
      exact convClaim_accepts (by simpa only [found] using value)

/-- Correct implicit target bindings pass in every branch. -/
theorem caseValuesCheck_complete {Γ : Context} {on : Term} {branches : List Branch} {values : List (Option Term)}
    (correct : CaseValues J Γ on branches values) : Accepts J (caseValuesCheck Γ on branches values) :=
  all_accepts fun item mem => caseValueCheck_complete (correct item mem)

/-- A real context, goal, or live-hypothesis change has a finite checkable witness. -/
theorem caseChangeCheck_complete {bound : Nat} {reasons : List Reason} {views : List (Context × Context)}
    {goals : List (Option Term)} {routes : List ReboundRoute} {change? : Option CaseGoalChange}
    (changed : CaseChange J bound reasons views goals routes change?) :
    Accepts J (caseChangeCheck bound reasons views goals routes change?) := by
  cases change? with
  | none => exact require_accepts changed
  | some change =>
    cases h : change.place with
    | goal =>
      simp only [CaseChange, h] at changed
      obtain ⟨names, places?, original, scopes, rfl, goal', scope', atGoal, different, unfolded⟩ := changed
      simp only [caseChangeCheck, h, goal', scope']
      exact both_accepts (require_accepts ⟨goalAt_iff.2 atGoal, different⟩) (trust_accepts unfolded)
    | hypothesis id =>
      simp only [CaseChange, h] at changed
      obtain ⟨names, places?, scopes, original, rfl, scope', found, fact, latest, atHyp,
        different, unfolded⟩ := changed
      simp only [caseChangeCheck, h, scope', found]
      exact both_accepts (require_accepts ⟨fact, latest, atPlace_complete atHyp, different⟩)
        (trust_accepts unfolded)
    | restatement id =>
      simp only [CaseChange, h] at changed
      obtain ⟨names, places?, scopes, original, actual, rfl, scope', restated, introduced, atHyp,
        different, same, unfolded⟩ := changed
      simp only [caseChangeCheck, h, scope', restated]
      exact both_accepts (require_accepts ⟨introduced, atPlace_complete atHyp, different, same⟩)
        (trust_accepts unfolded)
    | transported source binder =>
      simp only [CaseChange, h] at changed
      obtain ⟨names, places?, scopes, original, rfl, scope', routed, atHyp, different, unfolded⟩ := changed
      simp only [caseChangeCheck, h, scope', routed]
      exact both_accepts (require_accepts ⟨atPlace_complete atHyp, different⟩)
        (trust_accepts unfolded)

/-- Each row of the table has a certificate row whose check, on the same text and proof, yields
the row's step, and accepts on claims that hold. -/
theorem checkRow_complete {R : Replayable} {Γ : Context} {G : Term} {text : Text}
    {proof : Skeleton} {s : Step} (m : Matches J sig aux R Γ G text proof s) :
    ∃ row c, checkRow sig aux R Γ G text proof row = some (s, c) ∧ Accepts J c := by
  induction m with
  | @caseTexts _ G text proof step actual bodies matching chosen ih =>
    obtain ⟨base, premises, read, accepted⟩ := ih
    exact ⟨.caseTexts base bodies, premises, by simp only [checkRow, read, chosen, Option.map_some], accepted⟩
  | @copyUse _ G' text' proof' step copied choice part claim matching chosen same ih =>
    obtain ⟨base, premises, read, accepted⟩ := ih
    exact ⟨.copyUse base choice, _, by simp only [checkRow, read, chosen],
      both_accepts accepted (convClaimWithin_accepts (cap := .default) same)⟩
  | claimNote found ending =>
    exact ⟨.claimNote ‹Option Text›, pass, by simp [checkRow, claimNoteRow, found, ending],
      pass_accepts⟩
  | claimCloses found closes =>
    exact ⟨.claimCloses ‹Option Text›, pass, by simp [checkRow, claimClosesRow, found, closes],
      pass_accepts⟩
  | claimClosesSymm found closes =>
    exact ⟨.claimCloses ‹Option Text›, pass, by simp [checkRow, claimClosesRow, found, closes],
      pass_accepts⟩
  | claimClosesWith found closes derives =>
    exact ⟨.claimCloses ‹Option Text›, _, by simp [checkRow, claimClosesRow, found, closes],
      trust_accepts (t := .derives _ _ _ _ _ _ _) derives⟩
  | claimContradiction found ending =>
    exact ⟨.claimContradiction ‹Option Text›, pass,
      by simp [checkRow, claimContradictionRow, found, ending], pass_accepts⟩
  | reason checked matching primary within ih =>
    obtain ⟨base, premises, read, accepted⟩ := ih
    exact ⟨.reason base, premises,
      by simp [checkRow, reasonLayer, checked, read, primary, within], accepted⟩
  | labeled named matching labelled within ih =>
    obtain ⟨base, premises, read, accepted⟩ := ih
    exact ⟨.labeled base, premises,
      by simp [checkRow, labeledLayer, named, read, within, labelled], accepted⟩
  | aside matching restUses within ih =>
    obtain ⟨base, premises, read, accepted⟩ := ih
    exact ⟨.aside base, premises,
      by simp [checkRow, asideLayer, read, restUses, within], accepted⟩
  | reasoned reason matching primary avoids within ih =>
    obtain ⟨base, premises, read, accepted⟩ := ih
    obtain ⟨why, check, found, holds⟩ := proofReasonCheck_complete reason
    exact ⟨.reasoned why base, _,
      by simp [checkRow, reasonedLayer, found, read, primary, avoids, within],
      both_accepts holds accepted⟩
  | ifDesired named found =>
    exact ⟨.ifDesired, pass, by simp [checkRow, ifDesiredRow, named, found], pass_accepts⟩
  | desiredImplicit =>
    exact ⟨.desiredImplicit, pass, by simp [checkRow, desiredImplicitRow], pass_accepts⟩
  | contradicts latest =>
    exact ⟨.contradicts, pass, by simp [checkRow, contradictsRow, latest], pass_accepts⟩
  | exist names property further =>
    exact ⟨.exist, pass, by simp [checkRow, existRow, names, property, further], pass_accepts⟩
  | existEach indexNames names property bounds further indexProperty asType choiceFurther domain derives =>
    cases domain
    exact ⟨.existEach, _,
      by simp [checkRow, existEachRow, indexNames, names, property, bounds, further,
        indexProperty, asType, choiceFurther],
      trust_accepts (t := .derives _ _ _ _ _ _ _) derives⟩
  | existSeveral names property further rest =>
    exact ⟨.existSeveral, pass,
      by simp [checkRow, existSeveralRow, names, property, further, rest], pass_accepts⟩
  | «suffices» => exact ⟨.suffices, pass, by simp [checkRow, sufficesRow], pass_accepts⟩
  | sufficesExtensionality derives =>
    exact ⟨.sufficesExtensionality, _, by simp [checkRow, sufficesExtensionalityRow],
      trust_accepts (t := .derives _ _ _ _ _ _ _) derives⟩
  | sufficesByDefinition which =>
    exact ⟨.sufficesByDefinition, pass, by simp [checkRow, sufficesByDefinitionRow, which],
      pass_accepts⟩
  | sufficesDefinition derives =>
    exact ⟨.sufficesByDefinition, _, by simp [checkRow, sufficesByDefinitionRow],
      trust_accepts (t := .derives _ _ _ _ _ _ _) derives⟩
  | remainsConjunct mem kind conv =>
    obtain ⟨i, found⟩ := List.getElem?_of_mem mem
    rcases conv with conv | conv
    · exact ⟨.remainsConjunct i true, _, by simp [checkRow, remainsConjunctRow, found, kind],
        convClaim_accepts conv⟩
    · exact ⟨.remainsConjunct i false, _, by simp [checkRow, remainsConjunctRow, found, kind],
        convClaim_accepts conv⟩
  | introduce names alone condition =>
    exact ⟨.introduce, _, by simp [checkRow, introduceRow, names, condition],
      bindsAloneCheck_complete alone⟩
  | introduceSuch names binds condition =>
    exact ⟨.introduceSuch, _, by simp [checkRow, introduceSuchRow, names, condition],
      bindsWithCheck_complete binds⟩
  | introduceSuchDep names binds condition =>
    exact ⟨.introduceSuchDep, _, by simp [checkRow, introduceSuchDepRow, names, condition],
      bindsWithCheck_complete binds⟩
  | define => exact ⟨.define, pass, by simp [checkRow, defineRow], pass_accepts⟩
  | defineFact => exact ⟨.defineFact, pass, by simp [checkRow, defineFactRow], pass_accepts⟩
  | @defineBy _ _ _ _ _ _ _ _ _ _ d obligation? _ _ implied =>
    refine ⟨.defineBy, pass, ?_, pass_accepts⟩
    cases obligation? with
    | some _ => simp [checkRow, defineByRow]
    | none =>
      cases implied rfl
      simp [checkRow, defineByRow]
  | defineUnique => exact ⟨.defineUnique, pass, by simp [checkRow, defineUniqueRow], pass_accepts⟩
  | witness nonempty found bounded =>
    exact ⟨.witness, pass, by simp [checkRow, witnessRow, found, nonempty, bounded], pass_accepts⟩
  | @witnessBounds _ _ _ _ _ actual _ _ _ _ _ _ nonempty found bounded length =>
    exact ⟨.witnessBounds actual, pass,
      by simp [checkRow, witnessBoundsRow, found, nonempty, bounded, length], pass_accepts⟩
  | @witnessUnique _ _ _ _ _ _ _ existenceText _ _ _ whole noBound =>
    subst whole
    exact ⟨.witnessUnique existenceText.length, pass,
      by simp [checkRow, witnessUniqueRow, List.take_left', List.drop_left', noBound],
      pass_accepts⟩
  | @witnessUniqueBounded _ _ _ _ _ _ _ _ _ _ _ _ existenceText _ _ _ _ whole found =>
    subst whole
    exact ⟨.witnessUniqueBounded existenceText.length, pass,
      by simp [checkRow, witnessUniqueBoundedRow, List.take_left', List.drop_left', found],
      pass_accepts⟩
  | suppose named => exact ⟨.suppose, pass, by simp [checkRow, supposeRow, named], pass_accepts⟩
  | supposeDep named =>
    exact ⟨.supposeDep, pass, by simp [checkRow, supposeDepRow, named], pass_accepts⟩
  | supposeCase =>
    exact ⟨.supposeCase, pass, by simp [checkRow, supposeCaseRow], pass_accepts⟩
  | withoutLoss used branch reduction =>
    obtain ⟨i, b, found, conv, used⟩ := used
    exact ⟨.withoutLoss i, _, by simp [checkRow, withoutLossRow, found, used, branch, reduction],
      convClaim_accepts conv⟩
  | supposeContrary mode =>
    rcases mode with rfl | rfl <;>
      exact ⟨.supposeContrary, pass, by simp [checkRow, supposeContraryRow], pass_accepts⟩
  | byContradiction =>
    exact ⟨.byContradiction, pass, by simp [checkRow, byContradictionRow], pass_accepts⟩
  | @iff _ _ _ _ _ _ _ forwardText _ _ _ _ _ _ frames mode whole =>
    subst whole
    exact ⟨.iff forwardText.length, pass,
      by simp [checkRow, iffRow, List.take_left', List.drop_left', conversely_complete frames, mode],
      pass_accepts⟩
  | @iffLabeled _ _ _ _ _ _ _ _ forwardText _ _ _ _ _ _ _ _ frames mode named whole =>
    subst whole
    rcases frames with rfl | rfl <;>
      exact ⟨.iff forwardText.length, pass,
      by simp [checkRow, iffRow, List.take_left', List.drop_left', conversely,
        mode, named], pass_accepts⟩
  | @iffForwardLabeled _ _ _ _ _ _ _ _ forwardText _ _ _ _ _ _ _ _ frames mode named whole =>
    subst whole
    exact ⟨.iff forwardText.length, pass,
      by simp [checkRow, iffRow, List.take_left', List.drop_left', conversely_complete frames,
        mode, named], pass_accepts⟩
  | @iffBothLabeled _ _ _ _ _ _ _ _ _ forwardText _ _ _ _ _ _ _ _ _ _ frames mode named backNamed
      whole =>
    subst whole
    rcases frames with rfl | rfl <;>
      exact ⟨.iff forwardText.length, pass,
      by simp [checkRow, iffRow, List.take_left', List.drop_left', conversely,
        mode, named, backNamed], pass_accepts⟩
  | @iffConverse _ _ _ _ _ _ forwardText _ _ _ whole =>
    subst whole
    exact ⟨.iffConverse forwardText.length, pass,
      by simp [checkRow, iffConverseRow, List.take_left', List.drop_left'], pass_accepts⟩
  | @iffConverseLabeled _ _ _ _ _ _ _ _ _ forwardText _ _ _ named whole =>
    subst whole
    exact ⟨.iffConverse forwardText.length, pass,
      by simp [checkRow, iffConverseRow, List.take_left', List.drop_left', named], pass_accepts⟩
  | unmarkedCloses closes =>
    exact ⟨.unmarkedCloses, pass, by simp [checkRow, unmarkedClosesRow, closes], pass_accepts⟩
  | completingClaim outside =>
    exact ⟨.completingClaim, _, by simp [checkRow, completingClaimRow], require_accepts outside⟩
  | substitute => exact ⟨.substitute, pass, by simp [checkRow, substituteRow], pass_accepts⟩
  | substituteKnown known =>
    exact ⟨.substituteKnown, _, by simp [checkRow, substituteKnownRow],
      knownEquationCheck_complete known⟩
  | substituteMoreKnown known =>
    exact ⟨.substituteMoreKnown, _, by simp [checkRow, substituteMoreKnownRow],
      knownEquationCheck_complete known⟩
  | substituteBundleInline found =>
    exact ⟨.substituteBundleInline, pass, by
      simp only [checkRow, substituteBundleInlineRow, found], pass_accepts⟩
  | substituteBundle =>
    exact ⟨.substituteBundle, pass, by simp [checkRow, substituteBundleRow], pass_accepts⟩
  | obtain kind valueFact valueValue equationFact equationValue equation =>
    exact ⟨.obtain, pass, by
      simp [checkRow, obtainRow, kind, valueFact, valueValue, equationFact, equationValue,
        equation], pass_accepts⟩
  | obtainDeferred kind valueFact valueValue equationFact equationValue equation mentions =>
    exact ⟨.obtainDeferred, _, by
      simp [checkRow, obtainDeferredRow, kind, valueFact, valueValue, equationFact,
        equationValue, equation], require_accepts (mentionsAt_complete mentions)⟩
  | asConjunction label fields =>
    rcases label with rfl | rfl <;>
      exact ⟨.asConjunction, _, by simp [checkRow, asConjunctionRow, partLabel],
        trust_accepts (J := J) (t := .fields _ _ _) fields⟩
  | aimAsConjunction premises =>
    exact ⟨.asConjunction, _, by simp [checkRow, asConjunctionRow],
      trust_accepts (J := J) (t := .premises _ _ _) premises⟩
  | parts assign =>
    obtain ⟨splits, found⟩ := partsAssign_complete assign
    exact ⟨.parts splits, pass, by simp [checkRow, partsRow, found], pass_accepts⟩
  | completes outside whole =>
    subst whole
    exact ⟨.completes, _, by simp [checkRow, completesRow, splitLast_complete],
      require_accepts outside⟩
  | consequence split =>
    exact ⟨.consequence, pass, by simp [checkRow, consequenceRow, split], pass_accepts⟩
  | prepared => exact ⟨.prepared, pass, by simp [checkRow, preparedRow], pass_accepts⟩
  | block => exact ⟨.block, pass, by simp [checkRow, blockRow], pass_accepts⟩
  | cases unfolding eliminator generalizes values assign changed =>
    rename_i goalChange?
    obtain ⟨v, uc, rfl, unfolding', unfoldingAccepts⟩ := caseUnfolding_complete unfolding
    obtain ⟨taken, ac, assign', assignAccepts⟩ := casesAssign_complete assign
    exact ⟨.cases taken goalChange?, _, by simp [checkRow, casesRow, unfolding', assign'],
      both_accepts unfoldingAccepts (both_accepts (eliminatorCheck_complete eliminator)
        (both_accepts (require_accepts generalizes)
          (both_accepts (caseValuesCheck_complete values)
            (both_accepts assignAccepts (caseChangeCheck_complete changed)))))⟩
  | induction structural cited stated eliminator generalizes binderChecks values assign inductiveUsed =>
    obtain ⟨taken, ac, assign', assignAccepts⟩ := casesAssign_complete (view := .asGiven) assign
    exact ⟨.induction taken, _, by simp [checkRow, inductionRow, structural, cited, stated, assign'],
      both_accepts (eliminatorCheck_complete eliminator)
        (both_accepts (require_accepts generalizes)
          (both_accepts (generalizedBindersCheck_complete binderChecks)
          (both_accepts (require_accepts inductiveUsed)
            (both_accepts (caseValuesCheck_complete values) assignAccepts))))⟩
  | inductionAlong along isFact isInduction generalizes binderChecks =>
    exact ⟨.inductionAlong, _, by simp [checkRow, inductionAlongRow, isFact, isInduction],
      both_accepts (convClaim_accepts along) (both_accepts (require_accepts generalizes)
        (generalizedBindersCheck_complete binderChecks))⟩
  | @simultaneous _ _ _ _ _ _ _ _ _ witness _ _ _ _ _ _ named eliminator generalizes claims nodup
      trivial assign inductiveUsed =>
    obtain ⟨taken, ac, assign', assignAccepts⟩ := casesAssign_complete (view := .asGiven) assign
    exact ⟨.simultaneous witness taken, _, by simp [checkRow, simultaneousRow, named, assign'],
      both_accepts (eliminatorCheck_complete eliminator)
        (both_accepts (require_accepts generalizes)
          (both_accepts (claimsCheck_complete claims)
            (both_accepts (require_accepts (And.intro nodup trivial))
              (both_accepts (require_accepts inductiveUsed) assignAccepts))))⟩
  | @simultaneousParts _ _ _ _ _ witness _ _ _ _ _ _ judged recursors claims
      trivial assign inductiveUsed =>
    obtain ⟨taken, ac, assign', assignAccepts⟩ := casesAssign_complete (view := .asGiven) assign
    exact ⟨.simultaneousParts witness taken, _,
      by simp [checkRow, simultaneousPartsRow, assign'],
      both_accepts (judgmentsCheck_complete judged)
        (both_accepts (recursorsCheck_complete recursors)
          (both_accepts (claimsCheck_complete claims)
            (both_accepts (require_accepts trivial)
              (both_accepts (require_accepts inductiveUsed) assignAccepts))))⟩
  | computation head generalizes assign =>
    obtain ⟨taken, ac, assign', assignAccepts⟩ := casesAssign_complete (view := .asGiven) assign
    exact ⟨.computation taken, _, by simp [checkRow, computationRow, head, assign'],
      both_accepts (require_accepts generalizes) assignAccepts⟩
  | inversion unfolding assign changed =>
    rename_i goalChange?
    obtain ⟨v, uc, rfl, unfolding', unfoldingAccepts⟩ := caseUnfolding_complete unfolding
    obtain ⟨taken, ac, assign', assignAccepts⟩ := casesAssign_complete assign
    exact ⟨.inversion taken goalChange?, _, by simp [checkRow, inversionRow, unfolding', assign'],
      both_accepts unfoldingAccepts (both_accepts assignAccepts (caseChangeCheck_complete changed))⟩
  | disjunction counted notOmitted items =>
    obtain ⟨named, c, items', accepts⟩ := disjunctItems_complete (givenBranches_sorted _) items
    exact ⟨.disjunction named, _, by simp [checkRow, disjunctionRow, items'],
      both_accepts (require_accepts (And.intro counted notOmitted)) accepts⟩
  | disjunctionOf em notOmitted items =>
    obtain ⟨named, c, items', accepts⟩ := disjunctItems_complete (givenBranches_sorted _) items
    exact ⟨.disjunctionOf named, _, by simp [checkRow, disjunctionOfRow, items'],
      both_accepts (require_accepts (And.intro em notOmitted)) accepts⟩
  | propositionCases on negates omitted items =>
    obtain ⟨ws, omittedAccepts⟩ := omittedCheck_complete omitted
    obtain ⟨named, c, items', accepts⟩ := disjunctItems_complete (givenBranches_sorted _) items
    exact ⟨.propositionCases ws named, _, by simp [checkRow, propositionCasesRow, on, items'],
      both_accepts (convClaimWithin_accepts (cap := .reducible) negates)
        (both_accepts omittedAccepts accepts)⟩
  | disjunctionViewed source normal unfolding counted given items views =>
    cases source
    obtain ⟨view, uc, rfl, unfolds, unfoldAccepts⟩ := disjunctionView_complete unfolding normal
    obtain ⟨named, c, assigned, accepts⟩ := disjunctItems_complete (givenBranches_sorted _) items
    obtain ⟨variants, vc, viewed, viewAccepts⟩ := caseContinuations_complete views
    exact ⟨.disjunctionViews .listed named variants, _,
      by simp [checkRow, disjunctionViewedRow, unfolds, assigned, viewed],
      both_accepts unfoldAccepts (both_accepts (require_accepts (And.intro counted given))
        (both_accepts accepts viewAccepts))⟩
  | disjunctionOfViewed unfolding notEm given items views =>
    obtain ⟨view, uc, rfl, unfolds, unfoldAccepts⟩ :=
      disjunctionView_complete unfolding (reasons := []) (fun _ => rfl)
    simp only [List.append_nil] at unfolds
    obtain ⟨named, c, assigned, accepts⟩ := disjunctItems_complete (givenBranches_sorted _) items
    obtain ⟨variants, vc, viewed, viewAccepts⟩ := caseContinuations_complete views
    exact ⟨.disjunctionViews .known named variants, _,
      by simp [checkRow, disjunctionOfViewedRow, unfolds, assigned, viewed],
      both_accepts unfoldAccepts (both_accepts (require_accepts (And.intro notEm given))
        (both_accepts accepts viewAccepts))⟩
  | propositionCasesViewed on negates unfolding omitted items views =>
    obtain ⟨view, uc, rfl, unfolds, unfoldAccepts⟩ :=
      disjunctionView_complete unfolding (reasons := []) (fun _ => rfl)
    simp only [List.append_nil] at unfolds
    obtain ⟨named, c, assigned, accepts⟩ := disjunctItems_complete (givenBranches_sorted _) items
    obtain ⟨goals, omittedAccepts⟩ := omittedCheck_complete omitted
    obtain ⟨variants, vc, viewed, viewAccepts⟩ := caseContinuations_complete views
    exact ⟨.disjunctionViews (.proposition goals) named variants, _,
      by simp [checkRow, propositionCasesViewedRow, on, unfolds, assigned, viewed],
      both_accepts unfoldAccepts
        (both_accepts (convClaimWithin_accepts (cap := .reducible) negates)
          (both_accepts omittedAccepts (both_accepts accepts viewAccepts)))⟩
  | unfoldingBeforeView follows conv unfolds =>
    exact ⟨.unfoldingBeforeView _, _, by
      simp only [checkRow, unfoldingBeforeViewRow]
      rfl,
      both_accepts (require_accepts follows)
        (both_accepts (convClaim_accepts conv) (unfoldsBeforeViewCheck_complete unfolds))⟩
  | unfoldingCases follows conv before =>
    exact ⟨.unfoldingCases, _, by simp [checkRow, unfoldingCasesRow],
      both_accepts (require_accepts follows)
        (both_accepts (convClaim_accepts conv) (unfoldsBeforeCheck_complete before))⟩
  | @partTail _ _ _ _ _ _ _ _ subText _ _ _ part whole =>
    subst whole
    exact ⟨.partTail subText.length, pass,
      by simp [checkRow, partTailRow, part, List.take_left', List.drop_left'], pass_accepts⟩
  | @aimPart _ _ _ _ _ _ _ _ _ _ _ subText _ _ _ whole =>
    subst whole
    exact ⟨.aimPart subText.length, pass,
      by simp [checkRow, aimPartRow, List.take_left', List.drop_left'], pass_accepts⟩
  | @aimClaim _ _ _ _ _ _ _ _ _ _ _ subText _ _ _ whole =>
    subst whole
    exact ⟨.aimClaim subText.length, pass,
      by simp [checkRow, aimClaimRow, List.take_left', List.drop_left'], pass_accepts⟩
  | aimRestate same => exact ⟨.aimRestate, pass, by simp [checkRow, aimRestateRow, same], pass_accepts⟩
  | aimNothing => exact ⟨.aimNothing, pass, by simp [checkRow, aimNothingRow], pass_accepts⟩
  | @aimOtherDirection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ subText _ _ _ whole goal mem kind
      sides conv reversed =>
    subst whole goal
    obtain ⟨i, found⟩ := List.getElem?_of_mem mem
    rcases conv with ⟨left, right⟩ | ⟨left, right⟩
    · exact ⟨.aimOtherDirection subText.length i true, _,
        by simp [checkRow, aimOtherDirectionRow, found, sides, reversed, kind, Term.eq,
          List.take_left', List.drop_left'],
        both_accepts (convClaim_accepts left) (convClaim_accepts right)⟩
    · exact ⟨.aimOtherDirection subText.length i false, _,
        by simp [checkRow, aimOtherDirectionRow, found, sides, reversed, kind, Term.eq,
          List.take_left', List.drop_left'],
        both_accepts (convClaim_accepts left) (convClaim_accepts right)⟩
  | @inductionClause _ _ _ _ _ _ clause original _ _ _ _ _ _ _ progress scope checked =>
    cases clause with
    | smallerValuesOf n =>
      exact ⟨.inductionClause original, _,
        by simp [checkRow, inductionClauseRow, progress, scope], convClaim_accepts checked⟩
    | value n =>
      exact ⟨.inductionClause original, _,
        by simp [checkRow, inductionClauseRow, progress, scope], trust_accepts (t := .evident _ _) checked⟩
  | @conditionSuppose _ _ _ _ _ _ _ _ _ _ _ _ implicationText _ _ _ _ conditions index named closed
      whole =>
    subst whole
    exact ⟨.conditionSuppose implicationText.length, pass,
      by simp [checkRow, conditionSupposeRow, conditions, index, named, closed, List.take_left',
        List.drop_left'], pass_accepts⟩
  | aimCondition opened listed index named =>
    exact ⟨.aimCondition, pass, by simp [checkRow, aimConditionRow, opened, listed, index, named],
      pass_accepts⟩
  | conditionClaim closed conditions from_ to antecedent consequent =>
    exact ⟨.impliedClaim, pass,
      by simp [checkRow, impliedClaimRow, closed, conditions, from_, to, antecedent, consequent],
      pass_accepts⟩
  | impliedClaim opened listed from_ to supposed named outside =>
    exact ⟨.impliedClaim, pass,
      by simp [checkRow, impliedClaimRow, opened, listed, from_, to, supposed, named, outside],
      pass_accepts⟩
  | impliedCompleting outside =>
    exact ⟨.impliedCompleting, _, by simp [checkRow, impliedCompletingRow],
      require_accepts outside⟩
  | impliedCloses opened listed from_ to supposed named outside latest =>
    exact ⟨.impliedCloses, pass,
      by simp [checkRow, impliedClosesRow, opened, listed, from_, to, supposed, named, outside,
        latest],
      pass_accepts⟩
  | impliedClosesWith opened listed from_ to supposed named outside latest derives =>
    exact ⟨.impliedCloses, _,
      by simp [checkRow, impliedClosesRow, opened, listed, from_, to, supposed, named, outside,
        latest],
      trust_accepts (t := .derives _ _ _ _ _ _ _) derives⟩
  | conditionsClosed =>
    exact ⟨.conditionsClosed, pass, by simp [checkRow, conditionsClosedRow], pass_accepts⟩
  | shown named two shown completing =>
    refine ⟨.shown, _, ?_, all_accepts fun (p : Term × Term) mem =>
      trust_accepts (J := J) (t := .implication _ p.1 p.2) (shown p mem)⟩
    simp only [checkRow, shownRow, named]
    rw [ite_eq_left ⟨two, completing⟩]
  | lead => exact ⟨.lead, pass, by simp [checkRow, leadRow], pass_accepts⟩
  | statedMotive firstFact jValue three facts =>
    exact ⟨.statedMotive, pass,
      by simp [checkRow, statedMotiveRow, firstFact, jValue, three]; exact facts, pass_accepts⟩

/-! ## What every step asserts -/

/-- The depth of a block's derivation, if a block has one. -/
def optDepth : Option Derivation → Nat
  | none => 0
  | some d => d.depth

theorem blocksDepth_cons (b : Option Derivation) (bs : List (Option Derivation)) :
    blocksDepth (b :: bs) = max (optDepth b) (blocksDepth bs) := by
  cases b <;> simp [blocksDepth, optDepth]

/-- The checks of the obligations' discharges, given a derivation accepted from its depth on for
each obligation's block, accept from the greatest depth on. -/
theorem dischargesCheck_accepts {complete : Bool} {R : Replayable} :
    ∀ {os : List Obligated}, (∀ o ∈ os, ∃ b, ∀ n, optDepth b ≤ n →
        Accepts J (dischargeCheck sig (checkWith sig aux complete n) complete R o b)) →
      ∃ bs, ∀ n, blocksDepth bs ≤ n →
        Accepts J (dischargesCheck sig (checkWith sig aux complete n) complete R os bs)
  | [], _ => ⟨[], fun _ _ => pass_accepts⟩
  | o :: os, each => by
    obtain ⟨b, hb⟩ := each o (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := dischargesCheck_accepts fun o' mem => each o' (List.mem_cons_of_mem _ mem)
    refine ⟨b :: bs, fun n le => ?_⟩
    rw [blocksDepth_cons] at le
    exact both_accepts (hb n (by omega)) (hbs n (by omega))

/-- The checks of the continuations, given a derivation accepted from its depth on for each,
accept from the greatest depth on. -/
theorem continuationsCheck_accepts {complete : Bool} {R : Replayable} {s : Step} :
    ∀ {cs : List Continuation}, (∀ c ∈ cs, ∃ d : Derivation, ∀ n, d.depth ≤ n →
        Accepts J (checkWith sig aux complete n (R.into s c) c.ctx c.goal c.text c.proof d)) →
      ∃ ds, ∀ n, derivationsDepth ds ≤ n →
        Accepts J (continuationsCheck (checkWith sig aux complete n) R s cs ds)
  | [], _ => ⟨[], fun _ _ => pass_accepts⟩
  | c :: cs, each => by
    obtain ⟨d, hd⟩ := each c (List.mem_cons_self ..)
    obtain ⟨ds, hds⟩ := continuationsCheck_accepts fun c' mem =>
      each c' (List.mem_cons_of_mem _ mem)
    refine ⟨d :: ds, fun n le => ?_⟩
    simp only [derivationsDepth] at le
    exact both_accepts (hd n (by omega)) (hds n (by omega))

/-- What every step asserts, the checker accepts. -/
theorem stepCheck_accepts {recur : Recur} {complete : Bool} {R : Replayable} {s : Step}
    {blocks : List (Option Derivation)} {reasons : List (List ReasonWitness)}
    {continuations : List Derivation} (statements : ∀ p ∈ s.statements, J.conv p.1 p.2.1 p.2.2)
    (discharged : Accepts J (dischargesCheck sig recur complete (R.block s) s.obligations blocks))
    (reasoned : Accepts J (obligationReasonsCheck sig aux (group := R.inductionGroup?) s.obligations reasons))
    (uses : ∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true)
    (continued : Accepts J (continuationsCheck recur R s s.continuations continuations)) :
    Accepts J (stepCheck recur complete sig aux R s blocks reasons continuations) :=
  both_accepts (all_accepts fun p mem => convClaim_accepts (statements p mem))
    (both_accepts discharged (both_accepts reasoned
      (both_accepts (require_accepts uses) continued)))

/-- A step whose row, discharges, and continuations the checker accepts, it accepts as a whole,
at any fuel from its derivation's depth on. -/
theorem checkWith_step {complete : Bool} {R : Replayable} {Γ : Context} {G : Term} {text : Text}
    {proof : Skeleton} {s : Step} {row : Row} {c : Check}
    (found : checkRow sig aux R Γ G text proof row = some (s, c)) (premises : Accepts J c)
    (statements : ∀ p ∈ s.statements, J.conv p.1 p.2.1 p.2.2)
    (reasons : ∀ o ∈ s.obligations,
      ReasonsHold J sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons)
    (uses : ∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true)
    (blocks : ∀ o ∈ s.obligations, ∃ b, ∀ n, optDepth b ≤ n →
      Accepts J (dischargeCheck sig (checkWith sig aux complete n) complete (R.block s) o b))
    (continuations : ∀ c ∈ s.continuations, ∃ d : Derivation, ∀ n, d.depth ≤ n →
      Accepts J (checkWith sig aux complete n (R.into s c) c.ctx c.goal c.text c.proof d)) :
    ∃ d : Derivation, ∀ n, d.depth ≤ n →
      Accepts J (checkWith sig aux complete n R Γ G text proof d) := by
  obtain ⟨bs, hbs⟩ := dischargesCheck_accepts blocks
  obtain ⟨ws, hws⟩ := obligationReasonsCheck_complete s.obligations reasons
  obtain ⟨ds, hds⟩ := continuationsCheck_accepts continuations
  refine ⟨.step row bs ws ds, fun n le => ?_⟩
  simp only [Derivation.depth] at le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [checkWith, found]
  exact both_accepts premises (stepCheck_accepts statements (hbs m (by omega)) hws uses
    (hds m (by omega)))

/-! ## The checker's completeness -/

mutual

/-- A discharge that corresponds, the checker accepts for any obligation it discharges, by the
derivation of its block, if it is one. -/
theorem discharges_accepts : ∀ {R : Replayable} {Γ : Context} {φ : Term} {dis : Discharge}
    {proof : Skeleton}, Discharges J sig aux R Γ φ dis proof →
    ∃ b, ∀ n, optDepth b ≤ n → ∀ (reasons : List Reason) (argument? : Option Context)
      (slot : Nat),
      Accepts J (dischargeCheck sig (checkWith sig aux false n) false R
        ⟨Γ, φ, some dis, proof, reasons, argument?, slot⟩ b)
  | _, _, _, _, _, .term => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck]
      exact require_accepts trivial⟩
  | _, _, _, _, _, .draft => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck, Bool.false_eq_true, ite_false]
      exact pass_accepts⟩
  | _, _, _, _, _, .inspection evident => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck]
      exact trust_accepts evident⟩
  | _, _, _, _, _, .citedContradiction evident => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck]
      exact citedContradictionCheck_accepts evident⟩
  | _, _, _, _, _, .block corr => by
    obtain ⟨d, hd⟩ := corr_accepts corr
    exact ⟨some d, fun n le _ _ _ => by
      simp only [dischargeCheck]
      exact hd n le⟩

/-- A text that corresponds, the checker accepts by some derivation, at any fuel from the
derivation's depth on. -/
theorem corr_accepts : ∀ {R : Replayable} {Γ : Context} {G : Term} {text : Text}
    {proof : Skeleton}, CorrAt J sig aux R Γ G text proof →
    ∃ d : Derivation, ∀ n, d.depth ≤ n →
      Accepts J (checkWith sig aux false n R Γ G text proof d)
  | _, _, _, _, _, .step m statements discharged reasons uses continuations => by
    obtain ⟨row, c, found, premises⟩ := checkRow_complete m
    refine checkWith_step found premises statements reasons uses ?_
      fun c mem => corr_accepts (continuations c mem)
    intro o mem
    rcases o with ⟨ctx, statement, discharge?, proof, reasons', argument?, slot⟩
    cases discharge? with
    | none => exact ⟨none, fun _ _ => by simp only [dischargeCheck]; exact pass_accepts⟩
    | some dis =>
      obtain ⟨b, hb⟩ := discharges_accepts (discharged _ mem dis rfl)
      exact ⟨b, fun n le => hb n le reasons' argument? slot⟩

end

end ArtaSemantics.Checker

open ArtaSemantics.Checker

namespace ArtaSemantics

/-- **Completeness of the checker.** If the text corresponds to the proof under `J`, the checker
accepts some derivation, on trusted claims each of which holds under `J`: it never refuses a
text that corresponds. -/
theorem checkDerivation_accepts {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton}
    (corr : Corr J sig aux Γ G text proof) :
    ∃ d claims, checkDerivation sig aux Γ G text proof d = some claims ∧
      ∀ c ∈ claims, c.Holds J := by
  obtain ⟨d, hd⟩ := corr_accepts corr
  obtain ⟨claims, found, holds⟩ := hd d.depth (Nat.le_refl _)
  exact ⟨d, claims, found, holds⟩

/-! ## Correspondence and completeness by one reading

`Corr` and `Complete` are each stated over their own reading of the table, so their conjunction
does not say that one derivation reads both. `CorrComplete` does: correspondence whose every
discharge is written. The checker refusing drafts decides it: it accepts exactly when the text
corresponds and is complete by one reading (`checkDerivation_corrComplete`,
`checkDerivation_accepts_complete`). -/

mutual

/-- That an obligation's discharge corresponds to its proof and is written: a justification
`:= j`, the proof's leaf, or a block that corresponds and is complete by one reading. -/
inductive DischargesWritten (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Replayable → Context → Term → Discharge → Skeleton → Prop where
  | term {R : Replayable} {Γ : Context} {φ j : Term} :
      DischargesWritten J sig aux R Γ φ (.term j) (.leaf j)
  | block {R : Replayable} {Γ : Context} {φ : Term} {body : Text} {proof : Skeleton} :
      CorrCompleteAt J sig aux R Γ φ body proof →
      DischargesWritten J sig aux R Γ φ (.block body) proof
  | inspection {R : Replayable} {Γ : Context} {φ j : Term} :
      J.evident Γ φ → DischargesWritten J sig aux R Γ φ .inspection (.leaf j)
  | citedContradiction {R : Replayable} {Γ : Context} {φ j : Term} {against : List Cited} :
      CitedContradiction J sig Γ against φ j → DischargesWritten J sig aux R Γ φ (.citedContradiction against) (.leaf j)

/-- That a text corresponds to a proof and is complete for it, by one reading of the table:
`CorrAt.step`, every discharge written. -/
inductive CorrCompleteAt (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Replayable → Context → Term → Text → Skeleton → Prop where
  | step {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step} :
      Matches J sig aux R Γ G text proof s →
      (∀ p ∈ s.statements, J.conv p.1 p.2.1 p.2.2) →
      (∀ o ∈ s.obligations, ∀ d, o.discharge? = some d →
        DischargesWritten J sig aux (R.block s) o.ctx o.statement d o.proof) →
      (∀ o ∈ s.obligations,
        ReasonsHold J sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons) →
      (∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true) →
      (∀ c ∈ s.continuations,
        CorrCompleteAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof) →
      CorrCompleteAt J sig aux R Γ G text proof

end

/-- That the text of a proof corresponds to it and is complete for it, by one reading. -/
abbrev CorrComplete (J : Judgments) (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term)
    (text : Text) (proof : Skeleton) : Prop :=
  CorrCompleteAt J sig aux {} Γ G text proof

mutual

/-- A discharge written and corresponding is a discharge that corresponds. -/
theorem DischargesWritten.discharges {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge} {proof : Skeleton},
      DischargesWritten J sig aux R Γ φ d proof → Discharges J sig aux R Γ φ d proof
  | _, _, _, _, _, .term => .term
  | _, _, _, _, _, .block both => .block both.corr
  | _, _, _, _, _, .inspection evident => .inspection evident
  | _, _, _, _, _, .citedContradiction evident => .citedContradiction evident

/-- Correspondence and completeness by one reading is correspondence. -/
theorem CorrCompleteAt.corr {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton},
      CorrCompleteAt J sig aux R Γ G text proof → CorrAt J sig aux R Γ G text proof
  | _, _, _, _, _, .step m statements discharged reasons uses continuations =>
    .step m statements (fun o mem d found => (discharged o mem d found).discharges) reasons uses
      fun c mem => (continuations c mem).corr

end

mutual

/-- A discharge written and corresponding is written. -/
theorem DischargesWritten.written {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge} {proof : Skeleton},
      DischargesWritten J sig aux R Γ φ d proof → Written J sig aux R Γ φ d proof
  | _, _, _, _, _, .term => .term
  | _, _, _, _, _, .block both => .block both.complete
  | _, _, _, _, _, .inspection evident => .inspection evident
  | _, _, _, _, _, .citedContradiction evident => .citedContradiction evident

/-- Correspondence and completeness by one reading is completeness. -/
theorem CorrCompleteAt.complete {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton},
      CorrCompleteAt J sig aux R Γ G text proof → CompleteAt J sig aux R Γ G text proof
  | _, _, _, _, _, .step m _ discharged _ _ continuations =>
    .step m (fun o mem d found => (discharged o mem d found).written)
      fun c mem => (continuations c mem).complete

end

namespace Checker

variable {J : Judgments} {sig : Signature} {aux : Auxiliaries}

/-- The check of an obligation's discharge, refusing drafts, is sound for `DischargesWritten`,
given that the recursive call is sound for `CorrCompleteAt`. -/
theorem dischargeCheck_dischargesWritten {recur : Recur}
    (sound : RecurSound J recur (CorrCompleteAt J sig aux)) {R : Replayable} {o : Obligated}
    {block? : Option Derivation} :
    Sound J (dischargeCheck sig recur true R o block?)
      (∀ d, o.discharge? = some d → DischargesWritten J sig aux R o.ctx o.statement d o.proof) := by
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
  · exact none_sound
  · have discharge := ‹o.discharge? = _›
    exact (sound _ _ _ _ _ _).mono fun both d' some => by
      rw [discharge] at some
      cases some
      exact .block both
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

/-- The check of each obligation's discharge, refusing drafts, is sound for each. -/
theorem dischargesCheck_dischargesWritten {recur : Recur}
    (sound : RecurSound J recur (CorrCompleteAt J sig aux)) {R : Replayable} :
    ∀ (os : List Obligated) (blocks : List (Option Derivation)),
      Sound J (dischargesCheck sig recur true R os blocks)
        (∀ o ∈ os, ∀ d, o.discharge? = some d →
          DischargesWritten J sig aux R o.ctx o.statement d o.proof)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | o :: os, blocks =>
    (both_sound (dischargeCheck_dischargesWritten sound)
      (dischargesCheck_dischargesWritten sound os blocks.tail)).mono
      fun ⟨first, rest⟩ o' mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ first
        | inr later => exact rest o' later

/-- The checker, refusing drafts, is sound for `CorrCompleteAt` at any fuel. -/
theorem checkWith_corrComplete :
    ∀ fuel, RecurSound J (checkWith sig aux true fuel) (CorrCompleteAt J sig aux)
  | 0, _, _, _, _, _, _ => none_sound
  | fuel + 1, R, Γ, G, text, proof, .step row blocks reasons continuations => by
    dsimp only [checkWith]
    split
    · exact (both_sound (checkRow_sound row _ _ ‹checkRow _ _ _ _ _ _ _ _ = _›)
        (both_sound (all_sound fun _ _ => convClaim_sound)
          (both_sound (dischargesCheck_dischargesWritten (checkWith_corrComplete fuel) _ _)
            (both_sound (obligationReasonsCheck_sound _ _)
              (both_sound require_sound
                (continuationsCheck_sound (checkWith_corrComplete fuel) _ _)))))).mono
        fun ⟨row, statements, discharged, reasons, uses, continuations⟩ =>
          .step row statements discharged reasons uses continuations
    · exact none_sound

mutual

/-- A discharge that corresponds and is written, the checker refusing drafts accepts, by the
derivation of its block, if it is one. -/
theorem dischargesWritten_accepts : ∀ {R : Replayable} {Γ : Context} {φ : Term} {dis : Discharge}
    {proof : Skeleton}, DischargesWritten J sig aux R Γ φ dis proof →
    ∃ b, ∀ n, optDepth b ≤ n → ∀ (reasons : List Reason) (argument? : Option Context)
      (slot : Nat),
      Accepts J (dischargeCheck sig (checkWith sig aux true n) true R
        ⟨Γ, φ, some dis, proof, reasons, argument?, slot⟩ b)
  | _, _, _, _, _, .term => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck]
      exact require_accepts trivial⟩
  | _, _, _, _, _, .inspection evident => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck]
      exact trust_accepts evident⟩
  | _, _, _, _, _, .citedContradiction evident => ⟨none, fun _ _ _ _ _ => by
      simp only [dischargeCheck]
      exact citedContradictionCheck_accepts evident⟩
  | _, _, _, _, _, .block both => by
    obtain ⟨d, hd⟩ := corrComplete_accepts both
    exact ⟨some d, fun n le _ _ _ => by
      simp only [dischargeCheck]
      exact hd n le⟩

/-- A text that corresponds and is complete by one reading, the checker refusing drafts accepts
by some derivation, at any fuel from the derivation's depth on. -/
theorem corrComplete_accepts : ∀ {R : Replayable} {Γ : Context} {G : Term} {text : Text}
    {proof : Skeleton}, CorrCompleteAt J sig aux R Γ G text proof →
    ∃ d : Derivation, ∀ n, d.depth ≤ n →
      Accepts J (checkWith sig aux true n R Γ G text proof d)
  | _, _, _, _, _, .step m statements discharged reasons uses continuations => by
    obtain ⟨row, c, found, premises⟩ := checkRow_complete m
    refine checkWith_step found premises statements reasons uses ?_
      fun c mem => corrComplete_accepts (continuations c mem)
    intro o mem
    rcases o with ⟨ctx, statement, discharge?, proof, reasons', argument?, slot⟩
    cases discharge? with
    | none => exact ⟨none, fun _ _ => by simp only [dischargeCheck]; exact pass_accepts⟩
    | some dis =>
      obtain ⟨b, hb⟩ := dischargesWritten_accepts (discharged _ mem dis rfl)
      exact ⟨b, fun n le => hb n le reasons' argument? slot⟩

end

end Checker

open Checker

/-- **The checker refusing drafts decides correspondence and completeness by one reading.** If it
accepts a derivation, on trusted claims each of which holds under `J`, the text corresponds to the
proof and is complete for it, both read off the derivation. -/
theorem checkDerivation_corrComplete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {d : Derivation}
    {claims : List TrustedClaim}
    (accepted : checkDerivation sig aux Γ G text proof d (complete := true) = some claims)
    (holds : ∀ c ∈ claims, c.Holds J) : CorrComplete J sig aux Γ G text proof :=
  checkWith_corrComplete d.depth {} Γ G text proof d claims accepted holds

/-- **Completeness of the checker, refusing drafts.** If the text corresponds to the proof and is
complete for it by one reading, under `J`, the checker refusing drafts accepts some derivation, on
trusted claims each of which holds under `J`. -/
theorem checkDerivation_accepts_complete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton}
    (both : CorrComplete J sig aux Γ G text proof) :
    ∃ d claims, checkDerivation sig aux Γ G text proof d (complete := true) = some claims ∧
      ∀ c ∈ claims, c.Holds J := by
  obtain ⟨d, hd⟩ := corrComplete_accepts both
  obtain ⟨claims, found, holds⟩ := hd d.depth (Nat.le_refl _)
  exact ⟨d, claims, found, holds⟩

/-- The certificate whose derivation is `d` and whose assertions are `needed`'s claims, each to be
discharged as `how` says: its check accepts if the derivation's does, on exactly those claims. -/
theorem Certificate.check_of_checkDerivation {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} {d : Derivation} {complete : Bool} {needed : List TrustedClaim}
    (how : TrustedClaim → Discharger) (suits : ∀ c, (⟨c, how c⟩ : Assertion).wellFormed = true)
    (found : checkDerivation sig aux cert.context cert.goal cert.text cert.skeleton d complete =
      some needed) :
    { cert with
        version := 1, derivation := d, assertions := needed.map fun c => ⟨c, how c⟩ }.check
        sig aux complete =
      some (needed.map fun c => ⟨c, how c⟩) := by
  unfold Certificate.check
  have wellFormed : (needed.map fun c => (⟨c, how c⟩ : Assertion)).all Assertion.wellFormed :=
    List.all_eq_true.2 fun a mem => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 mem
      exact suits c
  rw [ite_eq_left ⟨rfl, wellFormed⟩]
  simp only [found]
  rw [ite_eq_left ⟨fun c mem => ⟨⟨c, how c⟩, List.mem_map_of_mem mem, rfl⟩, fun a mem => by
    obtain ⟨c, mem', rfl⟩ := List.mem_map.1 mem
    exact mem'⟩]

/-- **Completeness of the checker on a certificate.** If a certificate's text corresponds to its
proof under `J`, a derivation and the assertions it needs, each to be discharged as `how` says
(any discharger that suits its claim's kind, as the transparency the elaborator compared at, or
the inspection attempt that closed the step), make the certificate accepted, on assertions each of
which holds under `J`. -/
theorem Certificate.check_accepts {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} (how : TrustedClaim → Discharger)
    (suits : ∀ c, (⟨c, how c⟩ : Assertion).wellFormed = true)
    (corr : Corr J sig aux cert.context cert.goal cert.text cert.skeleton) :
    ∃ (d : Derivation) (assertions : List Assertion),
      { cert with version := 1, derivation := d, assertions }.check sig aux = some assertions ∧
        ∀ a ∈ assertions, a.claim.Holds J := by
  obtain ⟨d, needed, found, holds⟩ := checkDerivation_accepts corr
  refine ⟨d, needed.map fun c => ⟨c, how c⟩, Certificate.check_of_checkDerivation how suits found,
    fun a mem => ?_⟩
  obtain ⟨c, mem', rfl⟩ := List.mem_map.1 mem
  exact holds c mem'

/-- **Completeness of the checker on a certificate, refusing drafts.** If a certificate's text
corresponds to its proof and is complete for it by one reading, under `J`, a derivation and the
assertions it needs make the certificate accepted refusing drafts, on assertions each of which
holds. -/
theorem Certificate.check_accepts_complete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} (how : TrustedClaim → Discharger)
    (suits : ∀ c, (⟨c, how c⟩ : Assertion).wellFormed = true)
    (both : CorrComplete J sig aux cert.context cert.goal cert.text cert.skeleton) :
    ∃ (d : Derivation) (assertions : List Assertion),
      { cert with version := 1, derivation := d, assertions }.check sig aux (complete := true) =
        some assertions ∧ ∀ a ∈ assertions, a.claim.Holds J := by
  obtain ⟨d, needed, found, holds⟩ := checkDerivation_accepts_complete both
  refine ⟨d, needed.map fun c => ⟨c, how c⟩, Certificate.check_of_checkDerivation how suits found,
    fun a mem => ?_⟩
  obtain ⟨c, mem', rfl⟩ := List.mem_map.1 mem
  exact holds c mem'

end ArtaSemantics
