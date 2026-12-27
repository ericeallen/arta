import Arta.TelescopeLemmas

namespace Arta
open Term Telescope

namespace CasesSoundness

/-- The rule's dependency selection keeps entries unchanged and in ambient order.
The leastness property of `Dependents` is not needed for soundness. -/
theorem delta_sublist (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.delta.Sublist Γ := by
  rw [d.deltaExact]
  exact List.filter_sublist.trans List.filter_sublist

theorem delta_avoids_targets (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (he : e ∈ d.delta) : e.name ∉ xs := by
  rw [d.deltaExact] at he
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- Every entry exposed by a minor premise is a variable binder. -/
theorem exposes_no_definitions (shape : Exposes H Sg U T Δ T') :
    ∀ e ∈ Δ, e.value = none := by
  induction shape with
  | done => simp
  | bind _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ih e he

private theorem fresh_cons {Γ : Telescope} {Δ : Telescope}
    (h : (Γ.names ++ x :: Δ.names).Nodup) : Γ.fresh x := by
  have hd := (List.nodup_append.mp h).2.2
  exact fun hx => hd x hx x (by simp) rfl

private theorem nodup_bind {Γ : Telescope} {Δ : Telescope}
    (h : (Γ.names ++ x :: Δ.names).Nodup) :
    ((Γ.bind x A).names ++ Δ.names).Nodup := by
  simpa [Telescope.bind, Telescope.names, List.map_append, List.append_assoc] using h

/-- Opening a typed minor yields a well-formed telescope. Its weak-head
exposures give a typed equality with the displayed product. -/
theorem exposes_typed (shape : Exposes H Sg U T Δ T')
    (typed : H.typing Sg U Γ T (.sort u))
    (fresh : (Γ.names ++ Δ.names).Nodup) :
    H.WF Sg U (Γ ++ Δ) ∧ H.IsType Sg U (Γ ++ Δ) T' ∧
      H.equal Sg U Γ T (Δ.pi T') := by
  induction shape generalizing Γ u with
  | @done T T' eq =>
    have exposure := H.H5 typed
    rw [eq] at exposure
    have result := H.H4b typed exposure
    exact ⟨by simpa using (H.X1 typed).1, by simpa using (show H.IsType Sg U Γ T' from ⟨u, result⟩),
      exposure⟩
  | @bind T A B x Δ T' eq tail ih =>
    have exposure := H.H5 typed
    rw [eq] at exposure
    have product := H.H4b typed exposure
    have hx : Γ.fresh x := fresh_cons fresh
    have absent := H.absent_of_fresh product hx
    have hA : ¬ A.occurs x := fun h => absent (Or.inl h)
    have hB : ¬ B.occurs x := fun h => absent (Or.inr h)
    obtain ⟨_, ⟨v, body⟩, _⟩ := H.X2_pi product hx hA hB
    obtain ⟨wf, result, bodyEq⟩ := ih body (nodup_bind fresh)
    have closeBody : Term.all x A (Term.openAt (.free x) 0 B) = .pi A B := by
      simp only [Term.all, Term.close_open B hB]
    have leftTyped : H.typing Sg U Γ
        ((TermContext.piBody x A .hole).fill (Term.openAt (.free x) 0 B)) (.sort u) := by
      simpa only [TermContext.fill, closeBody] using product
    have underBinder : H.equal Sg U
        (Γ ++ (TermContext.piBody x A .hole).binders)
        (Term.openAt (.free x) 0 B) (Δ.pi T') := bodyEq
    have productEq := H.H4_congr leftTyped underBinder
    simp only [TermContext.fill, closeBody] at productEq
    refine ⟨?_, ?_, H.H4_trans exposure productEq⟩
    · simpa only [Telescope.bind, List.append_assoc, List.singleton_append] using wf
    · simpa only [Telescope.bind, List.append_assoc, List.singleton_append] using result

namespace Binding

/-- Opening a newly closed name restores a named term. -/
theorem open_close (t : Term) (h : t.locallyClosedAt n) :
    Term.openAt (.free x) n (t.close x n) = t := by
  induction t generalizing n with
  | bound i => simp [Term.close, Term.openAt, Nat.ne_of_lt h]
  | free y => by_cases hy : y = x <;> simp [Term.close, Term.openAt, hy]
  | const | sort => rfl
  | app f a ihf iha => simp only [Term.close, Term.openAt, ihf h.1, iha h.2]
  | pi A B ihA ihB => simp only [Term.close, Term.openAt, ihA h.1, ihB h.2]
  | lam A b ihA ihb => simp only [Term.close, Term.openAt, ihA h.1, ihb h.2]
  | letE A a b ihA iha ihb =>
    simp only [Term.close, Term.openAt, ihA h.1, iha h.2.1, ihb h.2.2]

theorem close_closed (t : Term) (h : t.locallyClosedAt n) :
    (t.close x n).locallyClosedAt (n + 1) := by
  induction t generalizing n with
  | bound i => exact Nat.lt_trans h (Nat.lt_succ_self n)
  | free y => by_cases hy : y = x <;> simp [Term.close, hy, Term.locallyClosedAt]
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lam A b ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1, iha h.2.1, ihb h.2.2⟩

theorem pi_closed (Δ : Telescope) (body : G.locallyClosedAt 0)
    (named : ∀ e ∈ Δ, e.type.locallyClosedAt 0 ∧
      ∀ a, e.value = some a → a.locallyClosedAt 0) :
    (Δ.pi G).locallyClosedAt 0 := by
  induction Δ with
  | nil => exact body
  | cons d Δ ih =>
    have hd := named d (by simp)
    have ht := ih (fun e he => named e (by simp [he]))
    cases hv : d.value with
    | none =>
      simp only [Telescope.pi, hv, Term.all, Term.locallyClosedAt]
      exact ⟨hd.1, close_closed _ ht⟩
    | some a =>
      simp only [Telescope.pi, hv, Term.lets, Term.locallyClosedAt]
      exact ⟨hd.1, hd.2 a hv, close_closed _ ht⟩

theorem arrows_closed (ms : List Term) (body : G.locallyClosedAt 0)
    (named : ∀ M ∈ ms, M.locallyClosedAt 0) :
    (ms.foldr Term.arrow G).locallyClosedAt 0 := by
  induction ms with
  | nil => exact body
  | cons M ms ih =>
    exact ⟨named M (by simp), Term.locallyClosedAt_mono _
      (ih (fun m hm => named m (by simp [hm]))) (by omega)⟩

/-- An arrow spine can be generated without retaining its anonymous binders. -/
theorem arrow_domains (H : Host) (ms : List Term)
    (typed : H.IsType Sg U Γ (ms.foldr Term.arrow G))
    (body : G.locallyClosedAt 0)
    (named : ∀ M ∈ ms, M.locallyClosedAt 0) :
    ∀ M ∈ ms, H.IsType Sg U Γ M := by
  induction ms with
  | nil => simp
  | cons M ms ih =>
    obtain ⟨u, ht⟩ := typed
    let x := Γ.freshName
    have hx : Γ.fresh x := Telescope.freshName_fresh Γ
    have absent := H.absent_of_fresh ht hx
    have hM : ¬ M.occurs x := fun h => absent (Or.inl h)
    have hG : ¬ (ms.foldr Term.arrow G).occurs x := fun h => absent (Or.inr h)
    obtain ⟨domain, ⟨v, tail⟩, _⟩ := H.X2_pi ht hx hM hG
    have tailClosed := arrows_closed ms body (fun m hm => named m (by simp [hm]))
    rw [Term.open_of_closed _ tailClosed] at tail
    have tail' : H.typing Sg U Γ (ms.foldr Term.arrow G) (.sort v) := by
      simpa using H.X3_type (Δ := []) (by simpa using tail) hG (by simp [Term.occurs]) (by simp)
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact domain
    · exact ih ⟨v, tail'⟩ (fun m hm => named m (by simp [hm])) m hm

end Binding

namespace Binding

theorem substMany_closed (t : Term) (h : t.locallyClosedAt n)
    (values : ∀ p ∈ σ, p.2.locallyClosedAt 0) :
    (Term.substMany σ t).locallyClosedAt n := by
  induction t generalizing n with
  | bound i => exact h
  | free x =>
    simp only [Term.substMany]
    cases he : σ.lookup x with
    | none => trivial
    | some a =>
      obtain ⟨pre, post, hs, _⟩ := List.lookup_eq_some_iff.mp he
      have ha := values (x, a) (by simp [hs])
      exact Term.locallyClosedAt_mono a ha (Nat.zero_le n)
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lam A b ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1, iha h.2.1, ihb h.2.2⟩

end Binding

theorem role_entry_mem (E : Eliminator) (he : e ∈ E.entries r) : e ∈ E.binders :=
  (List.of_mem_zip ((TelescopeLemmas.entries_mem_iff E).mp he)).1

/-- Parameter readings are typed even when the written inputs are supplied. -/
theorem parameter_values_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ a ∈ d.values, a.locallyClosedAt 0 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have count := d.parameterCount.2
  have hib : i < bs.length := by omega
  simpa [hi] using (H.H1_bound (d.parameterRead i hib).typed).1

theorem parameter_substitution_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ p ∈ d.parameters.names.zip d.values, p.2.locallyClosedAt 0 := by
  intro p hp
  exact parameter_values_closed d p.2 (List.of_mem_zip hp).2

/-- The approved representation guard survives the parameter substitution. -/
theorem minor_types_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ M ∈ d.minors, M.locallyClosedAt 0 := by
  intro M hm
  rw [d.minorsExact, d.minorEntriesExact] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨i, _, hai⟩ := List.mem_flatMap.mp ha
  exact Binding.substMany_closed a.type
    (d.declarationValid.1 a (role_entry_mem _ hai)) (parameter_substitution_closed d)

theorem target_annotations_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ e ∈ d.targets, e.type.locallyClosedAt 0 ∧ e.value = none := by
  intro e he
  rw [d.targetsExact] at he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have targetRoles := d.declarationValid.2.2.2.2.1
  rw [targetRoles] at ha
  obtain ⟨i, _, hai⟩ := List.mem_flatMap.mp ha
  have mem := role_entry_mem _ hai
  have noValue := d.declarationValid.2.2.1 a mem
  refine ⟨Binding.substMany_closed a.type (d.declarationValid.1 a mem)
    (parameter_substitution_closed d), ?_⟩
  simp only [noValue, Option.map_none]

namespace Binding

theorem apps_closed (f : Term) (as : List Term)
    (hf : f.locallyClosedAt 0) (ha : ∀ a ∈ as, a.locallyClosedAt 0) :
    (Term.apps f as).locallyClosedAt 0 := by
  unfold Term.apps
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (.app f a) ⟨hf, ha a (by simp)⟩ (fun b hb => ha b (by simp [hb]))

end Binding

private theorem motive_mem (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.declaration.motiveName ∈ d.declaration.binders.names := by
  have hm : (⟨d.declaration.motiveName, d.declaration.targets.pi .prop, none, none⟩ : Entry)
      ∈ d.declaration.entries .motive := by
    rw [d.declarationValid.2.2.2.1]
    simp
  exact List.mem_map.mpr ⟨_, role_entry_mem _ hm, rfl⟩

theorem motive_fresh (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    Γ.fresh d.declaration.motiveName :=
  d.declarationFresh _ (motive_mem d)

/-- Local closure of the target and optional side part of the displayed type. -/
theorem canonical_tail_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    (d.targets.pi (match d.side with
      | none => Term.apps (.free d.declaration.motiveName) d.targets.arguments
      | some Q => Term.arrow Q
        (Term.apps (.free d.declaration.motiveName) d.targets.arguments))).locallyClosedAt 0 := by
  have result : (Term.apps (.free d.declaration.motiveName) d.targets.arguments).locallyClosedAt 0 := by
    apply Binding.apps_closed (.free d.declaration.motiveName) d.targets.arguments (by trivial)
    intro a ha
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp ha
    split at he
    · cases he; trivial
    · contradiction
  apply Binding.pi_closed _ ?_
    (fun e he => ⟨(target_annotations_closed d e he).1,
      by intro a ha; rw [(target_annotations_closed d e he).2] at ha; cases ha⟩)
  cases hs : d.side with
  | none => exact result
  | some Q =>
    exact ⟨(H.H1_bound (d.sideProp Q hs)).1,
      Term.locallyClosedAt_mono _ result (by omega)⟩

/-- The body of the displayed motive product is a named, locally closed term. -/
theorem canonical_body_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    (d.minors.foldr Term.arrow
      (d.targets.pi (match d.side with
        | none => Term.apps (.free d.declaration.motiveName) d.targets.arguments
        | some Q => Term.arrow Q
          (Term.apps (.free d.declaration.motiveName) d.targets.arguments)))).locallyClosedAt 0 :=
  Binding.arrows_closed _ (canonical_tail_closed d) (minor_types_closed d)

private theorem option_elim (side : Option Term) (R : Term) :
    side.elim R (fun Q => Term.arrow Q R) =
      (match side with | none => R | some Q => Term.arrow Q R) := by
  cases side <;> rfl

private theorem side_match (D : Eliminator) (parameters : Telescope) (values : List Term)
    (side : Option Term)
    (sideExact : side = (D.entries .side).head?.map
      (fun e => Term.substMany (parameters.names.zip values) e.type)) (R : Term) :
    CasesInstance.match_1 D parameters values (fun _ _ => Term) side sideExact
      (fun _ => R) (fun Q _ => Term.arrow Q R) =
      side.elim R (fun Q => Term.arrow Q R) := by
  cases side <;> rfl

/-- Erase the unused equality proof introduced by the structure field's match. -/
theorem canonical_typed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    H.typing Sg U Γ (Term.apps d.canonical d.values)
      (Term.all d.declaration.motiveName d.motiveType
        (d.minors.foldr Term.arrow (d.targets.pi (match d.side with
          | none => Term.apps (.free d.declaration.motiveName) d.targets.arguments
          | some Q => Term.arrow Q (Term.apps (.free d.declaration.motiveName) d.targets.arguments))))) := by
  have ht := d.canonicalTyped
  rw [side_match d.declaration d.parameters d.values d.side d.sideExact
    (Term.apps (.free d.declaration.motiveName) d.targets.arguments)] at ht
  rw [option_elim] at ht
  exact ht

/-- Each minor is a type in the context extended by the motive variable. -/
theorem minor_generation (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ M ∈ d.minors, H.IsType Sg U (Γ.bind d.declaration.motiveName d.motiveType) M := by
  obtain ⟨u, ht⟩ := (H.X1 (canonical_typed d)).2
  have hx := motive_fresh d
  have absent := H.absent_of_fresh ht hx
  obtain ⟨_, ⟨v, body⟩, _⟩ := H.X2_pi ht hx
    (fun h => absent (Or.inl h)) (fun h => absent (Or.inr h))
  rw [Binding.open_close (x := d.declaration.motiveName) _ (canonical_body_closed d)] at body
  exact Binding.arrow_domains H _ ⟨v, body⟩
    (canonical_tail_closed d) (minor_types_closed d)

private theorem arm_fresh_motive (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    ((Γ.bind d.declaration.motiveName d.motiveType).names ++ d.armBinders[i]!.names).Nodup := by
  have h := (List.nodup_append.mp (d.armFresh i hi)).1
  have motiveSub : [d.declaration.motiveName].Sublist d.declaration.binders.names :=
    List.singleton_sublist.mpr (motive_mem d)
  have sub : (Γ.names ++ [d.declaration.motiveName] ++ d.armBinders[i]!.names).Sublist
      (Γ.names ++ d.declaration.binders.names ++ d.freshTargets ++ d.armBinders[i]!.names) :=
    ((List.Sublist.refl Γ.names).append motiveSub |>.trans
      (List.sublist_append_left _ _)).append (List.Sublist.refl _)
  simpa only [Telescope.bind, Telescope.names, List.map_append, List.map_cons, List.map_nil]
    using sub.nodup h

/-- Open the minor premise of the rule before substituting the motive. -/
theorem arm_minor_opened (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    H.WF Sg U (Γ.bind d.declaration.motiveName d.motiveType ++ d.armBinders[i]!) ∧
    H.IsType Sg U (Γ.bind d.declaration.motiveName d.motiveType ++ d.armBinders[i]!)
      (Term.apps (.free d.declaration.motiveName) d.armTargets[i]!) ∧
    H.equal Sg U (Γ.bind d.declaration.motiveName d.motiveType) d.minors[i]!
      (d.armBinders[i]!.pi (Term.apps (.free d.declaration.motiveName) d.armTargets[i]!)) := by
  have count := d.armCount.2
  have hm : d.minors[i]! ∈ d.minors := by
    have hmi : i < d.minors.length := by omega
    simp [hmi]
  obtain ⟨u, ht⟩ := minor_generation d _ hm
  have shape := (d.armShapes i hi).2.2.2.2.2.1
  exact exposes_typed shape ht (arm_fresh_motive d hi)

namespace Binding

/-- A raw product with exactly n remaining domains and final result Prop. -/
inductive PropSpine : Nat → Term → Prop where
  | done : PropSpine 0 .prop
  | step : PropSpine n B → PropSpine (n + 1) (.pi A B)

theorem PropSpine.hasBinders (h : PropSpine n T) : HasBinders n T := by
  induction h with
  | done => exact .zero
  | step _ ih => exact .succ ih

theorem PropSpine.close (h : PropSpine n T) : PropSpine n (Term.close x k T) := by
  induction h generalizing k with
  | done => exact .done
  | step h ih => exact .step (ih (k := k + 1))

theorem PropSpine.openAt (h : PropSpine n T) : PropSpine n (Term.openAt a k T) := by
  induction h generalizing k with
  | done => exact .done
  | step h ih => exact .step (ih (k := k + 1))

theorem propSpine_pi (Δ : Telescope) (noDefinitions : ∀ e ∈ Δ, e.value = none) :
    PropSpine Δ.length (Δ.pi .prop) := by
  induction Δ with
  | nil => exact .done
  | cons e Δ ih =>
    simp only [List.length_cons, Telescope.pi, noDefinitions e (by simp), Term.all]
    exact .step ((ih (fun d hd => noDefinitions d (by simp [hd]))).close)

theorem productPrefix_append (as bs : List Term) (T : Term) :
    productPrefix T (as ++ bs) =
      (productPrefix T as).bind (fun U => productPrefix U bs) := by
  induction as generalizing T with
  | nil => rfl
  | cons a as ih => cases T <;> simp [productPrefix, ih]

theorem apps_append (f : Term) (as bs : List Term) :
    Term.apps f (as ++ bs) = Term.apps (Term.apps f as) bs := by
  simp only [Term.apps, List.foldl_append]

/-- X2(c) replays the arguments of a typed declared head at its stated type.
No uniqueness of types, application inversion, or eta principle is used. -/
theorem replay_prop_prefixes (H : Host)
    (head : GenerationHeadType Sg U Γ source K) (sourceTyped : H.typing Sg U Γ (Term.apps source as) T')
    (targetTyped : H.typing Sg U Γ target K) (shape : PropSpine as.length K) :
    ∀ j, j ≤ as.length → ∃ T, productPrefix K (as.take j) = some T ∧
      H.typing Sg U Γ (Term.apps target (as.take j)) T ∧ PropSpine (as.length - j) T := by
  intro j
  induction j with
  | zero => intro _; exact ⟨K, rfl, by simpa [Term.apps] using targetTyped, by simpa using shape⟩
  | succ j ih =>
    intro hj
    have hj' : j < as.length := by omega
    obtain ⟨T, hPrefix, typed, remaining⟩ := ih (by omega)
    have count : as.length - j = (as.length - (j + 1)) + 1 := by omega
    rw [count] at remaining
    cases remaining with
    | @step n B A rest =>
      have arg := H.X2_spine head shape.hasBinders sourceTyped j hj' A B hPrefix
      have next := H.P0_app typed arg
      refine ⟨Term.openAt as[j] 0 B, ?_, ?_, rest.openAt⟩
      · rw [List.take_succ_eq_append_getElem hj', productPrefix_append, hPrefix]
        rfl
      · simpa only [List.take_succ_eq_append_getElem hj', apps_append, Term.apps,
          List.foldl_append, List.foldl_cons, List.foldl_nil] using next

theorem replay_prop (H : Host)
    (head : GenerationHeadType Sg U Γ source K) (sourceTyped : H.typing Sg U Γ (Term.apps source as) T')
    (targetTyped : H.typing Sg U Γ target K) (shape : PropSpine as.length K) :
    H.IsProp Sg U Γ (Term.apps target as) := by
  obtain ⟨T, _, typed, remaining⟩ := replay_prop_prefixes H head sourceTyped targetTyped shape
    as.length (Nat.le_refl _)
  simp only [Nat.sub_self] at remaining
  cases remaining
  simpa using typed

end Binding

namespace Binding

theorem single_substitution (t : Term) : Term.substMany [(x, a)] t = Term.subst x a t := by
  induction t with
  | bound | const | sort => rfl
  | free y =>
    by_cases hy : y = x
    · subst y; simp [Term.substMany, Term.subst]
    · have hb : (y == x) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact hy (eq_of_beq h)
      simp [Term.substMany, Term.subst, List.lookup, hy, hb]
  | app f b ihf ihb => simp only [Term.substMany, Term.subst, ihf, ihb]
  | pi A B ihA ihB => simp only [Term.substMany, Term.subst, ihA, ihB]
  | lam A b ihA ihb => simp only [Term.substMany, Term.subst, ihA, ihb]
  | letE A a b ihA iha ihb => simp only [Term.substMany, Term.subst, ihA, iha, ihb]

theorem single_telescope (Δ : Telescope) :
    Δ.substMany [(x, a)] = Δ.subst x a := by
  have hs : Term.substMany [(x, a)] = Term.subst x a := funext single_substitution
  simp only [Telescope.substMany, Telescope.subst, hs]

theorem subst_apps (f : Term) (as : List Term) :
    Term.subst x a (Term.apps f as) =
      Term.apps (Term.subst x a f) (as.map (Term.subst x a)) := by
  induction as generalizing f with
  | nil => rfl
  | cons b as ih => simpa only [Term.apps, List.foldl_cons, List.map_cons, Term.subst] using ih (.app f b)

theorem subst_list_absent (as : List Term) (absent : ∀ t ∈ as, ¬ t.occurs x) :
    as.map (Term.subst x a) = as := by
  calc
    as.map (Term.subst x a) = as.map id :=
      List.map_congr_left (fun t ht => Term.subst_of_absent t (absent t ht))
    _ = as := List.map_id _

end Binding

private theorem arm_motive_head (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (_hi : i < arms.length) :
    GenerationHeadType Sg U (Γ.bind d.declaration.motiveName d.motiveType ++ d.armBinders[i]!)
      (.free d.declaration.motiveName) d.motiveType := by
  right
  refine ⟨⟨d.declaration.motiveName, d.motiveType, none, none⟩, ?_, rfl, rfl, rfl⟩
  apply List.mem_append_left
  simp [Telescope.bind]

private theorem arm_motive_shape (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) : Binding.PropSpine d.armTargets[i]!.length d.motiveType := by
  have count := (d.armShapes i hi).2.2.2.1
  rw [count, d.targetCount, d.motiveTypeExact]
  exact Binding.propSpine_pi _ (fun e he => (target_annotations_closed d e he).2)

/-- The motive application in the opened minor has type Prop at its stated arity. -/
theorem arm_motive_prop (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    H.IsProp Sg U (Γ.bind d.declaration.motiveName d.motiveType ++ d.armBinders[i]!)
      (Term.apps (.free d.declaration.motiveName) d.armTargets[i]!) := by
  obtain ⟨wf, ⟨u, typed⟩, _⟩ := arm_minor_opened d hi
  have head := arm_motive_head d hi
  obtain ⟨e, he, hName, hType, _⟩ := head.resolve_left (by intro h; rcases h with ⟨c, us, h, _⟩; cases h)
  have motiveTyped := H.P0_var wf he (Term.free.inj hName).symm
  rw [← hType] at motiveTyped
  exact Binding.replay_prop H head typed motiveTyped (arm_motive_shape d hi)

/-- Substituting the typed motive preserves the opened context
and makes the conclusion a proposition, before the arm proof is used. -/
theorem arm_motive_substituted (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    H.WF Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)]) ∧
    H.IsProp Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)])
      (Term.apps d.motive d.armTargets[i]!) := by
  have prop := arm_motive_prop d hi
  have wf := (arm_minor_opened d hi).1
  have substituted := H.H3_type prop d.motiveTyped
  have wf' := H.H3_wf wf d.motiveTyped
  have unchanged := Binding.subst_list_absent d.armTargets[i]!
    ((d.armShapes i hi).2.2.2.2.1) (a := d.motive)
  refine ⟨?_, ?_⟩
  · simpa only [Binding.single_telescope] using wf'
  · simpa only [Binding.single_telescope, Binding.subst_apps, Term.subst,
      ite_true, Host.IsProp, Term.prop, unchanged] using substituted

namespace Binding

theorem subst_close (t : Term) (different : x ≠ y) (fresh : ¬ a.occurs y) :
    Term.subst x a (Term.close y n t) = Term.close y n (Term.subst x a t) := by
  induction t generalizing n with
  | bound | const | sort => rfl
  | free z =>
    by_cases hx : z = x
    · subst z
      simp [Term.close, Term.subst, different, Term.close_of_absent a fresh]
    · by_cases hy : z = y
      · subst z; simp [Term.close, Term.subst, Ne.symm different]
      · simp [Term.close, Term.subst, hx, hy]
  | app f b ihf ihb => simp only [Term.close, Term.subst, ihf, ihb]
  | pi A B ihA ihB => simp only [Term.close, Term.subst, ihA, ihB]
  | lam A b ihA ihb => simp only [Term.close, Term.subst, ihA, ihb]
  | letE A a b ihA iha ihb => simp only [Term.close, Term.subst, ihA, iha, ihb]

theorem subst_pi (Δ : Telescope)
    (different : x ∉ Δ.names) (fresh : ∀ y ∈ Δ.names, ¬ a.occurs y) :
    Term.subst x a (Δ.pi G) = (Δ.subst x a).pi (Term.subst x a G) := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih =>
    have hxy : x ≠ d.name := by intro h; exact different (by simp [Telescope.names, h])
    have htail : x ∉ Telescope.names Δ := by
      intro h
      exact different (List.mem_cons_of_mem d.name h)
    have hf : ¬ a.occurs d.name := fresh d.name (by simp [Telescope.names])
    have hfs : ∀ y ∈ Telescope.names Δ, ¬ a.occurs y :=
      fun y hy => fresh y (List.mem_cons_of_mem d.name hy)
    cases hv : d.value <;>
      simp only [Telescope.pi, hv, Term.all, Term.lets, Term.subst, Telescope.subst,
        List.map_cons, Option.map_none, Option.map_some, subst_close _ hxy hf, ih htail hfs]

def piContext : Telescope → TermContext
  | [] => .hole
  | d :: Δ => match d.value with
    | none => .piBody d.name d.type (piContext Δ)
    | some a => .letBody d.name d.type a (piContext Δ)

theorem piContext_fill (Δ : Telescope) : (piContext Δ).fill G = Δ.pi G := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih => cases hv : d.value <;> simp [piContext, Telescope.pi, hv, TermContext.fill, ih]

theorem piContext_binders (Δ : Telescope) :
    (piContext Δ).binders = Δ.map (fun d => { d with equationFor := none }) := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih => cases hv : d.value <;>
      simp [piContext, hv, TermContext.binders, ih]

/-- Congruence under a whole telescope; equation marks are transported by the
host's existing representation contract, and definitions retain their lets. -/
theorem equal_under_pi (H : Host) (Δ : Telescope)
    (typed : H.typing Sg U Γ (Δ.pi G) T) (eq : H.equal Sg U (Γ ++ Δ) G G') :
    H.equal Sg U Γ (Δ.pi G) (Δ.pi G') := by
  have eq' : H.equal Sg U (Γ ++ (piContext Δ).binders) G G' := by
    have named : ∀ d ∈ Δ, d.value ≠ none → d.equationFor = none := by
      obtain ⟨_, ht, _⟩ := H.equal_typed eq
      intro d hd
      exact (TelescopeLemmas.wf_named H (H.X1 ht).1 d (List.mem_append_right _ hd)).2.2
    apply (H.marks_equal (Γ := Γ ++ Δ) (Γ' := Γ ++ (piContext Δ).binders) ?_).mp eq
    rw [piContext_binders, List.map_append, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d hd
    rcases d with ⟨x, A, value, mark⟩
    cases value with
    | none => rfl
    | some a =>
      have unmarked : mark = none := named _ hd (by simp)
      subst unmarked
      rfl
  have ht : H.typing Sg U Γ ((piContext Δ).fill G) T := by simpa only [piContext_fill] using typed
  simpa only [piContext_fill] using H.H4_congr ht eq'

end Binding

namespace Binding

theorem apps_parts_closed (f : Term) (as : List Term)
    (closed : (Term.apps f as).locallyClosedAt 0) :
    f.locallyClosedAt 0 ∧ ∀ a ∈ as, a.locallyClosedAt 0 := by
  induction as generalizing f with
  | nil => exact ⟨closed, by simp⟩
  | cons a as ih =>
    obtain ⟨hf, ht⟩ := ih (.app f a) closed
    refine ⟨hf.1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hf.2
    · exact ht b hb

end Binding

/-- Weak-head arm targets are closed because the substituted motive application
has been typed, not because the checker guessed their expected types. -/
theorem arm_targets_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) : ∀ t ∈ d.armTargets[i]!, t.locallyClosedAt 0 :=
  (Binding.apps_parts_closed _ _ (H.H1_bound (arm_motive_substituted d hi).2).1).2

private theorem arm_motive_absent (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    ∀ y ∈ d.armBinders[i]!.names, ¬ d.motive.occurs y := by
  intro y hy
  have h := d.armFresh i hi
  have disjoint := (List.nodup_append.mp ((List.nodup_append.mp h).1)).2.2
  have notΓ : y ∉ Γ.names := by
    intro hg
    apply disjoint y ?_ y hy rfl
    simp only [List.mem_append]
    exact Or.inl (Or.inl hg)
  exact H.absent_of_fresh d.motiveTyped notΓ

/-- Abstraction and conversion for an arm, separated from its motive's beta
identity. The child typing is the induction hypothesis at its actual context. -/
theorem arm_abstract_typed (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length)
    (beta : H.equal Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)])
      (Term.apps d.motive d.armTargets[i]!) (d.armDelta[i]!.pi d.armGoal[i]!))
    (child : H.typing Sg U
      (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!)
      e d.armGoal[i]!) :
    H.typing Sg U Γ
      ((d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)]).lambda
        (d.armDelta[i]!.lambda e))
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!) := by
  let C := d.declaration.motiveName
  let Y := d.armBinders[i]!.substMany [(C, d.motive)]
  have opened := (arm_minor_opened d hi).2.2
  have substituted : H.equal Sg U Γ (Term.subst C d.motive d.minors[i]!)
      (Term.subst C d.motive
        (d.armBinders[i]!.pi (Term.apps (.free C) d.armTargets[i]!))) := by
    simpa only [Telescope.subst, List.map_nil, List.append_nil] using
      H.H3_equal (Δ := []) (by simpa using opened) d.motiveTyped
  have apart : C ∉ d.armBinders[i]!.names := by
    intro hm
    have hd := (List.nodup_append.mp ((List.nodup_append.mp (d.armFresh i hi)).1)).2.2
    apply hd C ?_ C hm rfl
    simp only [List.mem_append]
    exact Or.inl (Or.inr (motive_mem d))
  have unchanged : d.armTargets[i]!.map (Term.subst C d.motive) = d.armTargets[i]! :=
    Binding.subst_list_absent d.armTargets[i]! ((d.armShapes i hi).2.2.2.2.1)
  rw [Binding.subst_pi _ apart (arm_motive_absent d hi),
    Binding.subst_apps] at substituted
  simp only [Term.subst, ite_true, unchanged, ← Binding.single_telescope] at substituted
  obtain ⟨T, _, sourceTyped⟩ := H.equal_typed substituted
  have under := Binding.equal_under_pi H Y sourceTyped beta
  have minorEq := H.H4_trans substituted under
  have arm := TelescopeLemmas.Ab (TelescopeLemmas.Ab child)
  exact H.H4a arm (H.H4_symm minorEq)

namespace Binding

theorem substMany_close (t : Term)
    (key : σ.lookup x = none) (fresh : ∀ p ∈ σ, ¬ p.2.occurs x) :
    Term.substMany σ (Term.close x n t) = Term.close x n (Term.substMany σ t) := by
  induction t generalizing n with
  | bound | const | sort => rfl
  | free y =>
    by_cases hy : y = x
    · subst y; simp [Term.close, Term.substMany, key]
    · simp only [Term.close, if_neg hy, Term.substMany]
      cases h : σ.lookup y with
      | none => simp [Term.close, hy]
      | some a =>
        obtain ⟨pre, post, hs, _⟩ := List.lookup_eq_some_iff.mp h
        exact (Term.close_of_absent a (fresh (y, a) (by simp [hs]))).symm
  | app f a ihf iha => simp only [Term.close, Term.substMany, ihf, iha]
  | pi A B ihA ihB => simp only [Term.close, Term.substMany, ihA, ihB]
  | lam A B ihA ihB => simp only [Term.close, Term.substMany, ihA, ihB]
  | letE A a b ihA iha ihb => simp only [Term.close, Term.substMany, ihA, iha, ihb]

theorem substMany_pi (Δ : Telescope)
    (keys : ∀ x ∈ Δ.names, σ.lookup x = none)
    (fresh : ∀ p ∈ σ, ∀ x ∈ Δ.names, ¬ p.2.occurs x) :
    Term.substMany σ (Δ.pi G) = (Δ.substMany σ).pi (Term.substMany σ G) := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    have key : σ.lookup e.name = none := keys e.name (by simp [Telescope.names])
    have hf : ∀ p ∈ σ, ¬ p.2.occurs e.name := fun p hp => fresh p hp _ (by simp [Telescope.names])
    have tail := ih (fun x hx => keys x (by simp [Telescope.names] at hx ⊢; exact Or.inr hx))
      (fun p hp x hx => fresh p hp x (by simp [Telescope.names] at hx ⊢; exact Or.inr hx))
    cases hv : e.value <;>
      simp only [Telescope.pi, hv, Term.all, Term.lets, Telescope.substMany,
        List.map_cons, Option.map_none, Option.map_some, Term.substMany,
        substMany_close _ key hf, tail]

theorem named_substMany (named : TelescopeLemmas.Named Δ)
    (values : ∀ p ∈ σ, p.2.locallyClosedAt 0) :
    TelescopeLemmas.Named (Δ.substMany σ) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  have hn := named e he
  refine ⟨substMany_closed e.type hn.1 values, ?_, ?_⟩
  · intro a ha
    cases hv : e.value with
    | none => simp [hv] at ha
    | some b =>
      simp only [hv, Option.map_some, Option.some.injEq] at ha
      subst a
      exact substMany_closed b (hn.2.1 b hv) values
  · intro h
    exact hn.2.2 (by intro hv; apply h; simp [hv])

end Binding

def freshTargetBinders (d : CasesInstance H L Sg U Γ G xs vs E bs arms) : Telescope :=
  (d.targets.substMany (d.targets.names.zip (d.freshTargets.map Term.free))).mapIdx fun i e =>
    { e with name := d.freshTargets[i]! }

private theorem mapIdx_names (Δ : Telescope) (ns : List Name) (count : Δ.length = ns.length)
    (marks : Nat → Entry → Option Name) :
    (Telescope.names (Δ.mapIdx fun i e => ({ e with name := ns[i]!, equationFor := marks i e } : Entry))) = ns := by
  apply List.ext_getElem
  · simp [Telescope.names, count]
  · intro i hi hj
    simp only [Telescope.names, List.getElem_map, List.getElem_mapIdx]
    exact getElem!_pos ns i hj

theorem freshTargetBinders_names (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    (freshTargetBinders d).names = d.freshTargets := by
  apply mapIdx_names _ _ (by simp [Telescope.substMany, d.freshCounts.1, d.targetCount])

theorem freshTargetBinders_no_definitions (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ e ∈ freshTargetBinders d, e.value = none := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he
  have hi' : i < d.targets.length := by simpa [Telescope.substMany] using hi
  simp only [Telescope.substMany, List.getElem_map]
  rw [(target_annotations_closed d d.targets[i] (List.getElem_mem hi')).2]
  rfl

theorem freshTargetBinders_distinct (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    (freshTargetBinders d).names.Nodup := by
  rw [freshTargetBinders_names]
  exact ((List.nodup_append.mp d.freshAll).1 |> List.nodup_append.mp).2.1

theorem renamedDelta_names (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.renamedDelta.names = d.freshDelta := by
  rw [d.renameDelta]
  apply mapIdx_names _ _ (by simp [Telescope.substMany, d.freshCounts.2])

theorem renaming_values_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ p ∈ (xs.zip (d.freshTargets.map Term.free)) ++
      (d.delta.names.zip (d.freshDelta.map Term.free)), p.2.locallyClosedAt 0 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  all_goals
    obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← he]
    trivial

theorem renamedDelta_named (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (wf : H.WF Sg U Γ) : TelescopeLemmas.Named d.renamedDelta := by
  have named : TelescopeLemmas.Named d.delta :=
    fun e he => TelescopeLemmas.wf_named H wf e ((delta_sublist d).subset he)
  have hn := Binding.named_substMany named (renaming_values_closed d)
  rw [d.renameDelta]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he
  have h := hn _ (List.getElem_mem hi)
  exact ⟨h.1, h.2.1, fun hv => by rw [h.2.2 hv]; rfl⟩

theorem renamedGoal_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) : d.renamedGoal.locallyClosedAt 0 := by
  rw [d.renameGoal]
  exact Binding.substMany_closed G (H.H1_bound goal).1 (renaming_values_closed d)

theorem motive_body_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) : (d.renamedDelta.pi d.renamedGoal).locallyClosedAt 0 :=
  Binding.pi_closed _ (renamedGoal_closed d goal)
    (fun e he => ⟨(renamedDelta_named d (H.X1 goal).1 e he).1,
      (renamedDelta_named d (H.X1 goal).1 e he).2.1⟩)

theorem motive_body_substitution (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (fresh : ∀ a ∈ τ, ∀ x ∈ d.freshDelta, ¬ a.occurs x) :
    Term.substMany (d.freshTargets.zip τ) (d.renamedDelta.pi d.renamedGoal) =
      (d.renamedDelta.substMany (d.freshTargets.zip τ)).pi
        (Term.substMany (d.freshTargets.zip τ) d.renamedGoal) := by
  apply Binding.substMany_pi
  · intro x hx
    rw [renamedDelta_names] at hx
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    apply bne_iff_ne.mpr
    intro h
    have hdis := (List.nodup_append.mp d.freshAll).2.2
    have hp' : p.1 ∈ Γ.names ++ d.declaration.binders.names ++ d.freshTargets :=
      List.mem_append_right _ (List.of_mem_zip hp).1
    exact hdis p.1 hp' x hx h.symm
  · intro p hp x hx
    rw [renamedDelta_names] at hx
    exact fresh p.2 (List.of_mem_zip hp).2 x hx


/-- All prefixes needed for beta reduction are typed before applying Lemma B. -/
theorem arm_motive_prefixes (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    ∀ j, j ≤ d.armTargets[i]!.length → ∃ A,
      H.typing Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)])
        (Term.apps d.motive (d.armTargets[i]!.take j)) A := by
  obtain ⟨wf, ⟨u, typed⟩, _⟩ := arm_minor_opened d hi
  have motiveTyped : H.typing Sg U
      (Γ.bind d.declaration.motiveName d.motiveType ++ d.armBinders[i]!)
      (.free d.declaration.motiveName) d.motiveType := by
    apply H.P0_var wf (e := ⟨d.declaration.motiveName, d.motiveType, none, none⟩) ?_ rfl
    apply List.mem_append_left
    simp [Telescope.bind]
  intro j hj
  obtain ⟨T, _, ht, _⟩ := Binding.replay_prop_prefixes H (arm_motive_head d hi)
    typed motiveTyped (arm_motive_shape d hi) j hj
  have hs := H.H3_type ht d.motiveTyped
  have unchanged := Binding.subst_list_absent (d.armTargets[i]!.take j)
    (fun t ht => (d.armShapes i hi).2.2.2.2.1 t (List.mem_of_mem_take ht)) (a := d.motive)
  refine ⟨Term.subst d.declaration.motiveName d.motive T, ?_⟩
  simpa only [Binding.single_telescope, Binding.subst_apps, Term.subst, ite_true, unchanged] using hs

private theorem arm_delta_names (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) : d.armDelta[i]!.names = d.freshDelta := by
  rw [(d.armShapes i hi).2.2.2.2.2.2.1]
  simpa only [Telescope.substMany, Telescope.names, List.map_map, Function.comp_def]
    using renamedDelta_names d

private theorem arm_delta_apart (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    TelescopeLemmas.DisjointNames
      (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)]) d.armDelta[i]! := by
  intro x hx hΔ
  have dis := (List.nodup_append.mp (d.armFresh i hi)).2.2
  apply dis x ?_ x hΔ rfl
  simp only [Telescope.names, Telescope.substMany, List.map_append, List.map_map,
    Function.comp_def, List.mem_append] at hx ⊢
  rcases hx with hg | hy
  · exact Or.inl (Or.inl (Or.inl hg))
  · exact Or.inr hy

namespace Binding

theorem occurs_apps (f : Term) (as : List Term) :
    (Term.apps f as).occurs x ↔ f.occurs x ∨ ∃ a ∈ as, a.occurs x := by
  induction as generalizing f with
  | nil => simp [Term.apps]
  | cons a as ih =>
    change (Term.apps (.app f a) as).occurs x ↔
      f.occurs x ∨ ∃ b ∈ a :: as, b.occurs x
    rw [ih]
    simp only [Term.occurs, List.mem_cons]
    constructor
    · rintro ((hf | ha) | ⟨b, hb, hbx⟩)
      · exact Or.inl hf
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨b, Or.inr hb, hbx⟩
    · rintro (hf | ⟨b, rfl | hb, hbx⟩)
      · exact Or.inl (Or.inl hf)
      · exact Or.inl (Or.inr hbx)
      · exact Or.inr ⟨b, hb, hbx⟩

end Binding

private theorem arm_targets_avoid_delta (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hi : i < arms.length) :
    ∀ t ∈ d.armTargets[i]!, ∀ x ∈ d.freshDelta, ¬ t.occurs x := by
  intro t ht x hx ho
  have prop := (arm_motive_substituted d hi).2
  have occurs := (Binding.occurs_apps d.motive d.armTargets[i]!).mpr (Or.inr ⟨t, ht, ho⟩)
  have mem := H.H1_free prop occurs
  apply arm_delta_apart d hi x mem
  rwa [arm_delta_names d hi]

/-- Applying the motive to an arm's targets recovers its goal under its dependent binders. -/
theorem arm_motive_beta (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) (hi : i < arms.length) :
    H.equal Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)])
      (Term.apps d.motive d.armTargets[i]!) (d.armDelta[i]!.pi d.armGoal[i]!) := by
  have exactMotive : d.motive = (freshTargetBinders d).lambda (d.renamedDelta.pi d.renamedGoal) :=
    d.motiveExact
  have count : d.armTargets[i]!.length = (freshTargetBinders d).length := by
    have hc := congrArg List.length (freshTargetBinders_names d)
    simp only [Telescope.names, List.length_map] at hc
    rw [(d.armShapes i hi).2.2.2.1, hc, d.freshCounts.1]
  have beta := (TelescopeLemmas.B (motive_body_closed d goal)
    (freshTargetBinders_distinct d) (freshTargetBinders_no_definitions d) count
    (by simpa only [← exactMotive] using arm_motive_prefixes d hi)).1
  rw [← exactMotive, freshTargetBinders_names,
    motive_body_substitution d (arm_targets_avoid_delta d hi),
    ← (d.armShapes i hi).2.2.2.2.2.2.1,
    ← (d.armShapes i hi).2.2.2.2.2.2.2] at beta
  exact beta

/-- Clause I for every arm is obtained before any child induction hypothesis. -/
theorem arm_valid (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) (hi : i < arms.length) :
    H.WF Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!) ∧
    H.IsProp Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!)
      d.armGoal[i]! := by
  have prop := (arm_motive_substituted d hi).2
  have beta := arm_motive_beta d goal hi
  apply TelescopeLemmas.Op (arm_motive_substituted d hi).1 ?_ ?_ ?_ (arm_delta_apart d hi)
    (H.H4b prop beta)
  · rw [(d.armShapes i hi).2.2.2.2.2.2.1]
    apply Binding.named_substMany (renamedDelta_named d (H.X1 goal).1)
    intro p hp
    exact arm_targets_closed d hi p.2 (List.of_mem_zip hp).2
  · rw [(d.armShapes i hi).2.2.2.2.2.2.2]
    apply Binding.substMany_closed _ (renamedGoal_closed d goal)
    intro p hp
    exact arm_targets_closed d hi p.2 (List.of_mem_zip hp).2
  · exact (List.nodup_append.mp (d.armFresh i hi)).2.1

/-- Once the arm's context and goal are valid, its induction hypothesis types
the abstracted arm at the instantiated minor premise. -/
theorem arm_sound (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) (hi : i < arms.length)
    (ih : H.WF Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!) →
      H.IsProp Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!)
        d.armGoal[i]! →
      H.typing Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!)
        e d.armGoal[i]!) :
    H.typing Sg U Γ
      ((d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)]).lambda
        (d.armDelta[i]!.lambda e))
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!) :=
  arm_abstract_typed d hi (arm_motive_beta d goal hi)
    (ih (arm_valid d goal hi).1 (arm_valid d goal hi).2)

namespace Binding

theorem zip_take_right (as : List α) (bs : List β) (n : Nat) :
    as.zip (bs.take n) = (as.take n).zip (bs.take n) := by
  induction n generalizing as bs with
  | zero => simp
  | succ n ih =>
    cases as with
    | nil => simp
    | cons a as =>
      cases bs with
      | nil => simp
      | cons b bs => exact congrArg (List.cons (a, b)) (ih as bs)

end Binding

theorem declaration_named (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    TelescopeLemmas.Named d.declaration.binders := by
  intro e he
  have nodef := d.declarationValid.2.2.1 e he
  exact ⟨d.declarationValid.1 e he, by simp [nodef], by simp [nodef]⟩

theorem canonical_exact (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.canonical = TelescopeLemmas.canonical d.declaration := by
  rw [d.canonicalExact]
  unfold TelescopeLemmas.canonical
  rw [TelescopeLemmas.arguments_map _ d.declarationValid.2.2.1, d.nameMatches]

theorem parameter_instantiation (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    TelescopeLemmas.Instantiates H Sg U Γ (d.declaration.entries .parameter) d.values := by
  have parameters : d.parameters = d.declaration.entries .parameter := d.parameterRoles
  rw [← parameters]
  refine ⟨d.parameterCount.2.trans d.parameterCount.1, ?_⟩
  intro i hi
  have hib : i < bs.length := by rw [d.parameterCount.1]; exact hi
  constructor
  · have typed := (d.parameterRead i hib).typed
    rwa [Binding.zip_take_right] at typed
  · intro a ha
    have mem : d.parameters[i]! ∈ d.declaration.binders := by
      apply role_entry_mem d.declaration
      rw [← parameters]
      simp [hi]
    rw [d.declarationValid.2.2.1 _ mem] at ha
    cases ha

/-- The parameter-prefix premise of Proposition D(3), supplied by D1 and D2.
The rule's typed canonical instance is not used to infer its earlier prefixes. -/
theorem canonical_parameter_prefixes (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (s : Setup H L Sg U) (wf : H.WF Sg U Γ) :
    ∀ i, i ≤ d.values.length → ∃ A,
      H.typing Sg U Γ (Term.apps d.canonical (d.values.take i)) A := by
  have declared : Declared Sg U d.declaration.name d.declaration.levels
      (d.declaration.binders.pi d.declaration.codomain) := by
    simpa only [d.nameMatches] using d.declared
  have canonicalTyped := (TelescopeLemmas.D1 d.declaration s.wellFormed declared
    (declaration_named d) d.declarationValid).2.2
  have apart : TelescopeLemmas.DisjointNames Γ d.declaration.binders := by
    intro x hx he
    exact d.declarationFresh x he hx
  have prefixes := (TelescopeLemmas.D2 d.declaration wf (declaration_named d)
    d.declarationValid apart canonicalTyped (parameter_instantiation d)).1
  simpa only [canonical_exact d] using prefixes

namespace Binding

/-- Assemble the typed-prefix evidence from successive application segments. -/
theorem append_typed_prefixes (H : Host) (as bs : List Term)
    (left : ∀ i, i ≤ as.length → ∃ A, H.typing Sg U Γ (Term.apps f (as.take i)) A)
    (right : ∀ i, i ≤ bs.length → ∃ A,
      H.typing Sg U Γ (Term.apps (Term.apps f as) (bs.take i)) A) :
    ∀ i, i ≤ (as ++ bs).length → ∃ A, H.typing Sg U Γ (Term.apps f ((as ++ bs).take i)) A := by
  intro i hi
  by_cases before : i ≤ as.length
  · simpa only [List.take_append_of_le_length before] using left i before
  · have after : as.length ≤ i := by omega
    have bound : i - as.length ≤ bs.length := by simp only [List.length_append] at hi; omega
    obtain ⟨A, typed⟩ := right (i - as.length) bound
    refine ⟨A, ?_⟩
    simpa only [List.take_append, List.take_of_length_le after, apps_append] using typed

end Binding

section Assembly
open TelescopeLemmas

private theorem length_flatMap_one (is : List Nat) (f : Nat → List α)
    (h : ∀ i ∈ is, (f i).length = 1) : (is.flatMap f).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    omega

/-- The optional proof and the declaration's optional binder have the same size. -/
theorem displayed_side_count (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (present : sideTerm.isSome = d.side.isSome) :
    sideTerm.toList.length = (d.declaration.entries .side).length := by
  have bound := d.declarationValid.2.2.2.2.2.2.2.2.1
  have exactSide := d.sideExact
  generalize d.declaration.entries .side = entries at bound exactSide ⊢
  cases entries with
  | nil =>
    simp only [List.head?_nil, Option.map_none] at exactSide
    rw [exactSide] at present
    cases sideTerm <;> simp_all
  | cons e entries =>
    have entries_nil : entries = [] := List.eq_nil_of_length_eq_zero (by simpa using bound)
    subst entries
    simp only [List.head?_cons, Option.map_some] at exactSide
    rw [exactSide] at present
    cases sideTerm <;> simp_all

/-- The displayed application supplies exactly one argument per raw binder. -/
theorem displayed_argument_count (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (present : sideTerm.isSome = d.side.isSome)
    (armTerms : Nat → Term) :
    (d.values ++ [d.motive] ++ (List.range arms.length).map armTerms ++
      xs.map Term.free ++ sideTerm.toList).length = d.declaration.binders.length := by
  let shape := shape_of_valid d.declaration d.declarationValid
  have hp : d.parameters = d.declaration.entries .parameter := d.parameterRoles
  have parameters : d.values.length = (d.declaration.entries .parameter).length :=
    d.parameterCount.2.trans (d.parameterCount.1.trans (congrArg List.length hp))
  have targets : xs.length = d.declaration.targets.length := by
    rw [d.targetCount, d.targetsExact]
    simp [Telescope.substMany]
  have minors : (TelescopeLemmas.minors d.declaration).length = arms.length := by
    unfold TelescopeLemmas.minors
    rw [length_flatMap_one _ _ (by
      intro i hi
      rw [shape.2.2.2.2.2.1 i, if_pos (List.mem_range.mp hi)])]
    simpa using d.armCount.1.symm
  have hlen := congrArg List.length (displayedBinders_shape d.declaration shape)
  have permLen : d.declaration.displayedBinders.length = d.declaration.binders.length := by
    simpa [Eliminator.displayedBinders] using d.declaration.permutation.length_eq
  rw [permLen] at hlen
  have motive : (d.declaration.entries .motive).length = 1 := by rw [shape.2.2.1]; rfl
  simp only [List.length_append] at hlen
  rw [motive, minors] at hlen
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
  rw [parameters, targets, displayed_side_count d sideTerm present]
  exact hlen.symm

private theorem getElem_append_left_bang [Inhabited α] (as bs : List α)
    (hi : i < as.length) : (as ++ bs)[i]! = as[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getElem_append_right_bang [Inhabited α] (as bs : List α)
    (hi : as.length ≤ i) : (as ++ bs)[i]! = bs[i - as.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

private def parameterTerms (ps : List (BinderRole × Term)) : List Term :=
  ps.filterMap fun p => if p.1 = .parameter then some p.2 else none

private def otherTerms (ps : List (BinderRole × Term)) : List Term :=
  ps.filterMap fun p => if p.1 = .parameter then none else some p.2

private def fillStep (values actual : List Term) (acc : List Term × Nat × Nat)
    (role : BinderRole) : List Term × Nat × Nat :=
  match role with
  | .parameter => (acc.1 ++ [values[acc.2.1]!], acc.2.1 + 1, acc.2.2)
  | _ => (acc.1 ++ [actual[acc.2.2]!], acc.2.1, acc.2.2 + 1)

/-- A role traversal reconstructs a sequence from its two stable projections. -/
private theorem fold_fill (ps : List (BinderRole × Term)) (preP preA out : List Term) :
    ((ps.map Prod.fst).foldl
      (fillStep (preP ++ parameterTerms ps) (preA ++ otherTerms ps))
      (out, preP.length, preA.length)) =
    (out ++ ps.map Prod.snd, (preP ++ parameterTerms ps).length,
      (preA ++ otherTerms ps).length) := by
  induction ps generalizing preP preA out with
  | nil => simp [parameterTerms, otherTerms]
  | cons p ps ih =>
    obtain ⟨r, t⟩ := p
    cases r <;>
      simp only [parameterTerms, otherTerms, List.filterMap_cons,
        reduceCtorEq, ↓reduceIte, List.map_cons, List.foldl_cons,
        fillStep] <;>
      simp only [getElem_append_right_bang _ _ (Nat.le_refl _), Nat.sub_self,
        List.getElem!_cons_zero] <;>
      first
      | simpa only [parameterTerms, otherTerms, List.append_assoc, List.singleton_append, List.length_append,
          List.length_nil, List.length_singleton, List.length_cons, Nat.add_assoc] using ih (preP ++ [t]) preA (out ++ [t])
      | simpa only [parameterTerms, otherTerms, List.append_assoc, List.singleton_append, List.length_append,
          List.length_nil, List.length_singleton, List.length_cons, Nat.add_assoc] using ih preP (preA ++ [t]) (out ++ [t])

private theorem map_idxOf [DecidableEq α] [Inhabited β] (is : List α) (ss : List β)
    (distinct : is.Nodup) (count : ss.length = is.length) :
    is.map (fun i => ss[is.idxOf i]!) = ss := by
  induction is generalizing ss with
  | nil => have hs : ss = [] := List.eq_nil_of_length_eq_zero count; subst ss; rfl
  | cons i is ih =>
    cases ss with
    | nil => simp at count
    | cons s ss =>
      have nd := List.nodup_cons.mp distinct
      have len : ss.length = is.length := by simpa using count
      simp only [List.map_cons, List.idxOf_cons_self, List.getElem!_cons_zero]
      congr 1
      calc
        _ = is.map (fun j => ss[is.idxOf j]!) := by
          apply List.map_congr_left
          intro j hj
          have ne : i ≠ j := fun eq => nd.1 (eq ▸ hj)
          simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr ne]
        _ = ss := ih ss nd.2 len

private theorem prefix_unpermute (is js : List Nat) (ss tail : List Term)
    (distinct : (is ++ js).Nodup) (count : ss.length = is.length) :
    is.map (fun i => (ss ++ tail)[(is ++ js).idxOf i]!) = ss := by
  calc
    _ = is.map (fun i => ss[is.idxOf i]!) := by
      apply List.map_congr_left
      intro i hi
      rw [List.idxOf_append, if_pos hi]
      have hidx : is.idxOf i < ss.length := count ▸ List.idxOf_lt_length_of_mem hi
      exact getElem_append_left_bang _ _ hidx
    _ = ss := map_idxOf is ss (List.nodup_append.mp distinct).1 count

private theorem fold_fill_from_projections (ps : List (BinderRole × Term))
    (values actual : List Term)
    (hp : parameterTerms ps = values) (ha : otherTerms ps = actual) :
    ((ps.map Prod.fst).foldl (fillStep values actual) ([], 0, 0)).1 =
      ps.map Prod.snd := by
  have result := congrArg Prod.fst (fold_fill ps [] [] [])
  simpa only [List.nil_append, List.length_nil, hp, ha] using result

private theorem otherTerms_role_function (ps : List (BinderRole × Term))
    (f : BinderRole → Option Term)
    (hparam : f .parameter = none)
    (hrole : ∀ p ∈ ps, p.1 ≠ .parameter → f p.1 = some p.2) :
    otherTerms ps = (ps.map Prod.fst).filterMap f := by
  unfold otherTerms
  rw [List.filterMap_map]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filterMap_cons, Function.comp_apply]
    have ht := ih (fun q hq => hrole q (by simp [hq]))
    by_cases h : p.1 = .parameter
    · simp [h, hparam, ht]
    · simp [h, hrole p (by simp) h, ht]

private theorem parameterTerms_indexed (is : List Nat) (r : Nat → BinderRole)
    (f : Nat → Term) :
    parameterTerms (is.map fun i => (r i, f i)) =
      (is.filter fun i => r i == .parameter).map f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [parameterTerms, List.filterMap_map] at ih
    by_cases h : r i = .parameter <;> simp [parameterTerms, h, ih]

private theorem flatMap_replicate_one (is : List Nat) (size : Nat → Nat)
    (f : Nat → α) (one : ∀ i ∈ is, size i = 1) :
    is.flatMap (fun i => List.replicate (size i) (f i)) = is.map f := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [one i (by simp), ih (fun j hj => one j (by simp [hj]))]

private theorem displayed_roles (D : Eliminator) (valid : D.Valid) :
    D.displayed.map (fun i => D.roles[i]!) =
      List.replicate (D.entries .parameter).length .parameter ++ [.motive] ++
      (List.range D.caseNames.length).map BinderRole.minor ++
      (List.range D.targets.length).map BinderRole.target ++
      List.replicate (D.entries .side).length .side := by
  have shape := shape_of_valid D valid
  have h := congrArg (List.map Prod.snd) (displayedPairs_shape D shape)
  simp only [displayedPairs, group, minorGroups, targetGroups, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, List.map_const'] at h
  change D.displayed.map (fun i => D.roles[i]!) = _ at h
  have minor := flatMap_replicate_one (List.range D.caseNames.length)
    (fun i => (D.entries (.minor i)).length) BinderRole.minor
    (by intro i hi; rw [shape.2.2.2.2.2.1 i, if_pos (List.mem_range.mp hi)])
  have target := flatMap_replicate_one (List.range D.targets.length)
    (fun i => (D.entries (.target i)).length) BinderRole.target
    (by intro i hi; rw [shape.2.2.2.2.2.2.1 i, if_pos (List.mem_range.mp hi)])
  rw [minor, target, shape.2.2.1] at h
  simpa using h

private def Aligned (f : BinderRole → Option Term) (rs : List BinderRole)
    (ts : List Term) : Prop :=
  ∀ p ∈ rs.zip ts, p.1 ≠ .parameter → f p.1 = some p.2

private theorem aligned_append (h₁ : Aligned f rs₁ ts₁) (h₂ : Aligned f rs₂ ts₂)
    (count : rs₁.length = ts₁.length) :
    Aligned f (rs₁ ++ rs₂) (ts₁ ++ ts₂) := by
  intro p hp
  rw [List.zip_append count] at hp
  rcases List.mem_append.mp hp with h | h
  · exact h₁ p h
  · exact h₂ p h

private theorem aligned_map (is : List Nat) (r : Nat → BinderRole) (a : Nat → Term)
    (supplied : ∀ i ∈ is, r i ≠ .parameter → f (r i) = some (a i)) :
    Aligned f (is.map r) (is.map a) := by
  intro p hp
  rw [List.zip_map'] at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact supplied i hi

private theorem aligned_parameters (vs : List Term) (f : BinderRole → Option Term) :
    Aligned f (List.replicate vs.length .parameter) vs := by
  intro p hp hn
  have hm := (List.of_mem_zip hp).1
  have he : p.1 = .parameter := List.eq_of_mem_replicate hm
  exact False.elim (hn he)

private def assemblyArm (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (es : List Term) (i : Nat) : Term :=
  (d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)]).lambda
    (d.armDelta[i]!.lambda es[i]!)

private def assemblyDisplayed (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) : List Term :=
  d.values ++ [d.motive] ++ (List.range arms.length).map (assemblyArm d es) ++
    xs.map Term.free ++ sideTerm.toList

private def assemblyRole (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) : BinderRole → Option Term
  | .parameter => none
  | .motive => some d.motive
  | .minor i => some (assemblyArm d es i)
  | .target i => some (.free xs[i]!)
  | .side => sideTerm

private theorem aligned_displayed (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term)
    (present : sideTerm.isSome = d.side.isSome) :
    Aligned (assemblyRole d sideTerm es)
      (d.declaration.displayed.map (fun i => d.declaration.roles[i]!))
      (assemblyDisplayed d sideTerm es) := by
  have hp : d.values.length = (d.declaration.entries .parameter).length :=
    d.parameterCount.2.trans (d.parameterCount.1.trans (congrArg List.length d.parameterRoles))
  have ht : xs.length = d.declaration.targets.length := by
    rw [d.targetCount, d.targetsExact]; simp [Telescope.substMany]
  rw [displayed_roles d.declaration d.declarationValid]
  rw [← hp, ← d.armCount.1, ← ht, ← displayed_side_count d sideTerm present]
  unfold assemblyDisplayed
  apply aligned_append
  · apply aligned_append
    · apply aligned_append
      · apply aligned_append
        · exact aligned_parameters _ _
        · intro p hp hn
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
          subst p
          rfl
        · simp
      · exact aligned_map _ _ _ (by intro i hi hn; rfl)
      · simp
    · have rng : (List.range xs.length).map (fun i => Term.free xs[i]!) = xs.map Term.free := by
        apply List.ext_getElem (by simp)
        intro i hi hj
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos xs i (by simpa using hi)]
      rw [← rng]
      exact aligned_map _ _ _ (by intro i hi hn; rfl)
    · simp
  · cases sideTerm with
    | none => simp [Aligned]
    | some t =>
      intro p hp hn
      simp only [Option.toList_some, List.length_singleton, List.replicate_succ,
        List.replicate_zero, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst p
      rfl
  · simp

private def assemblyPairs (D : Eliminator) (ss : List Term) : List (BinderRole × Term) :=
  (List.range D.binders.length).map (fun i => (D.roles[i]!, ss[D.displayed.idxOf i]!))

private theorem assemblyPairs_roles (D : Eliminator) (ss : List Term) :
    (assemblyPairs D ss).map Prod.fst = D.roles := by
  simp only [assemblyPairs, List.map_map, Function.comp_def]
  apply List.ext_getElem (by simp [D.roleCount])
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem!_pos D.roles i hj]

private theorem assemblyPairs_arguments (D : Eliminator) (ss : List Term) :
    (assemblyPairs D ss).map Prod.snd = declaredArguments D ss := by
  simp only [assemblyPairs, declaredArguments, List.map_map, Function.comp_def]

private theorem assemblyPairs_parameters (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) :
    parameterTerms (assemblyPairs d.declaration (assemblyDisplayed d sideTerm es)) = d.values := by
  unfold assemblyPairs
  rw [parameterTerms_indexed]
  change (d.declaration.indices .parameter).map _ = _
  have shape := shape_of_valid d.declaration d.declarationValid
  have hs := shape.2.2.2.2.2.2.2.2
  simp only [List.append_assoc] at hs
  have hn : d.declaration.displayed.Nodup :=
    d.declaration.permutation.symm.nodup List.nodup_range
  have hp : (d.declaration.indices .parameter).length = d.values.length := by
    have hl := congrArg List.length (indexed_role d.declaration .parameter)
    simp only [List.length_map] at hl
    exact hl.trans (congrArg List.length d.parameterRoles.symm) |>.trans
      (d.parameterCount.1.symm.trans d.parameterCount.2.symm)
  rw [hs] at hn ⊢
  unfold assemblyDisplayed
  simp only [List.append_assoc]
  exact prefix_unpermute _ _ _ _ hn hp.symm

private theorem assemblyPairs_other (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term)
    (present : sideTerm.isSome = d.side.isSome) :
    otherTerms (assemblyPairs d.declaration (assemblyDisplayed d sideTerm es)) =
      d.declaration.roles.filterMap (assemblyRole d sideTerm es) := by
  rw [← assemblyPairs_roles d.declaration (assemblyDisplayed d sideTerm es)]
  apply otherTerms_role_function _ _ rfl
  intro p hp nonparam
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have ib : i < d.declaration.binders.length := List.mem_range.mp hi
  have him : i ∈ d.declaration.displayed := d.declaration.permutation.mem_iff.mpr hi
  have jbound := List.idxOf_lt_length_of_mem him
  have hcount := displayed_argument_count d sideTerm present (assemblyArm d es)
  change (assemblyDisplayed d sideTerm es).length = _ at hcount
  have dcount := d.declaration.permutation.length_eq
  simp only [List.length_range] at dcount
  have jterm : d.declaration.displayed.idxOf i < (assemblyDisplayed d sideTerm es).length := by
    omega
  have elem : d.declaration.displayed[d.declaration.displayed.idxOf i] = i :=
    List.getElem_idxOf jbound
  apply aligned_displayed d sideTerm es present
  · apply List.mem_iff_getElem.mpr
    refine ⟨d.declaration.displayed.idxOf i, ?_, ?_⟩
    · simp only [List.length_zip, List.length_map]; omega
    · simp only [List.getElem_zip, List.getElem_map]
      simp only [elem, getElem!_pos (assemblyDisplayed d sideTerm es)
        (d.declaration.displayed.idxOf i) jterm]
  · exact nonparam

/-- The rule's fold and the canonical eliminator application use the same
arguments, even when parameter binders occur between the other roles. -/
theorem assembled_declaredArguments (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term)
    (present : sideTerm.isSome = d.side.isSome) :
    d.assembled sideTerm es =
      Term.apps (Term.apps (.const E d.declaration.levels)
        (declaredArguments d.declaration (assemblyDisplayed d sideTerm es))) d.delta.arguments := by
  have result := fold_fill_from_projections
    (assemblyPairs d.declaration (assemblyDisplayed d sideTerm es)) d.values
    (d.declaration.roles.filterMap (assemblyRole d sideTerm es))
    (assemblyPairs_parameters d sideTerm es) (assemblyPairs_other d sideTerm es present)
  rw [assemblyPairs_roles, assemblyPairs_arguments] at result
  unfold CasesInstance.assembled
  simp only [d.originalOrder]
  change Term.apps (Term.apps (.const E d.declaration.levels)
    ((d.declaration.roles.foldl (fillStep d.values
      (d.declaration.roles.filterMap (assemblyRole d sideTerm es))) ([], 0, 0)).1))
      d.delta.arguments = _
  rw [result]

theorem assembled_declaredArguments_explicit (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term)
    (present : sideTerm.isSome = d.side.isSome) :
    d.assembled sideTerm es =
      Term.apps (Term.apps (.const E d.declaration.levels)
        (declaredArguments d.declaration
          (d.values ++ [d.motive] ++ (List.range arms.length).map (fun i =>
            (d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)]).lambda
              (d.armDelta[i]!.lambda es[i]!)) ++ xs.map Term.free ++ sideTerm.toList)))
        d.delta.arguments := assembled_declaredArguments d sideTerm es present

end Assembly

/-- Beta reduction exposes the constant in declared order,
then the ambient entries instantiate Δ, skipping its definitions. -/
theorem finish (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (wf : H.WF Sg U Γ) (goal : H.IsProp Sg U Γ G)
    (present : sideTerm.isSome = d.side.isSome)
    (prefixes : ∀ i, i ≤ (assemblyDisplayed d sideTerm es).length → ∃ A,
      H.typing Sg U Γ (Term.apps d.canonical ((assemblyDisplayed d sideTerm es).take i)) A)
    (displayedTyped : H.typing Sg U Γ (Term.apps d.canonical (assemblyDisplayed d sideTerm es))
      (Term.apps d.motive (xs.map Term.free)))
    (motiveBeta : H.equal Sg U Γ (Term.apps d.motive (xs.map Term.free)) (d.delta.pi G)) :
    H.typing Sg U Γ (d.assembled sideTerm es) G := by
  have count := displayed_argument_count d sideTerm present (assemblyArm d es)
  change (assemblyDisplayed d sideTerm es).length = d.declaration.binders.length at count
  have conversion := TelescopeLemmas.D3 d.declaration d.declarationValid count
    (by simpa only [canonical_exact d] using prefixes)
  have constantTyped := conversion.2 _ (by simpa only [canonical_exact d] using displayedTyped)
  have result := TelescopeLemmas.T wf (delta_sublist d) (H.H4a constantTyped motiveBeta)
    (H.H1_bound goal).1
  rw [assembled_declaredArguments d sideTerm es present]
  simpa only [d.nameMatches] using result


section TypedPrefixes
open TelescopeLemmas
private theorem target_values_take {H : Host} {Sg : Signature} {Γ Δ : Telescope}
    (values : Instantiates H Sg U Γ Δ ss) (hn : n ≤ Δ.length) :
    Instantiates H Sg U Γ (Δ.take n) (ss.take n) := by
  constructor
  · simp [List.length_take, values.1]
  · intro i hi
    have hin : i < n := Nat.lt_of_lt_of_le hi (by simp only [List.length_take]; exact Nat.min_le_left _ _)
    have hid : i < Δ.length := Nat.lt_of_lt_of_le hin hn
    have his : i < ss.length := by simpa [values.1] using hid
    have htake : (Telescope.names (Δ.take n)).take i = Δ.names.take i := by
      simp [Telescope.names, ← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hin)]
    have hst : (ss.take n).take i = ss.take i := by
      simp [List.take_take, Nat.min_eq_left (Nat.le_of_lt hin)]
    simpa [htake, hst, getElem!_pos, hi, hid, his, hin] using values.2 i hid

private theorem target_pi_append (Δ Θ : Telescope) (G : Term) :
    (Δ ++ Θ).pi G = Δ.pi (Θ.pi G) := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih => cases d.value <;> simp [Telescope.pi, ih]

private theorem target_actuals_noDefinitions (Δ : Telescope) (ss : List Term)
    (h : ∀ d ∈ Δ, d.value = none) (count : ss.length = Δ.length) :
    actuals Δ ss = ss := by
  induction Δ generalizing ss with
  | nil => have hs : ss = [] := List.eq_nil_of_length_eq_zero count; subst ss; rfl
  | cons d Δ ih =>
    cases ss with
    | nil => simp at count
    | cons a ss =>
      have hd := h d (by simp)
      have ht := ih ss (fun e he => h e (by simp [he])) (by simpa using count)
      simpa [actuals, hd] using congrArg (List.cons a) ht

theorem telescope_typed_prefixes {H : Host} {Sg : Signature} {Γ Δ : Telescope}
    {G f : Term} (named : Named Δ) (body : G.locallyClosedAt 0)
    (distinct : Δ.names.Nodup) (apart : DisjointNames Γ Δ)
    (noDefinitions : ∀ d ∈ Δ, d.value = none)
    (fresh : ∀ a ∈ ss, ∀ x ∈ Δ.names, ¬ a.occurs x)
    (typed : H.typing Sg U Γ f (Δ.pi G)) (values : Instantiates H Sg U Γ Δ ss) :
    ∀ i, i ≤ ss.length → ∃ A, H.typing Sg U Γ (Term.apps f (ss.take i)) A := by
  intro i hi
  have hid : i ≤ Δ.length := by simpa [values.1] using hi
  have hn : Named (Δ.take i) := fun d hd => named d (List.mem_of_mem_take hd)
  have hbody : (Telescope.pi (Δ.drop i) G).locallyClosedAt 0 :=
    Binding.pi_closed _ body (fun d hd => ⟨(named d (List.mem_of_mem_drop hd)).1, (named d (List.mem_of_mem_drop hd)).2.1⟩)
  have hnd : (Telescope.names (Δ.take i)).Nodup := by
    apply List.Nodup.sublist (l₂ := Δ.names) _ distinct
    simpa [Telescope.names] using (List.take_sublist i Δ).map Entry.name
  have hapart : DisjointNames Γ (Δ.take i) := by
    intro x hx hx'
    apply apart x hx
    have hsub : (Telescope.names (Δ.take i)).Sublist Δ.names := by
      simpa [Telescope.names] using (List.take_sublist i Δ).map Entry.name
    exact hsub.subset hx'
  have hfresh : ∀ a ∈ ss.take i, ∀ x ∈ Telescope.names (Δ.take i), ¬ a.occurs x := by
    intro a ha x hx
    have hsub : (Telescope.names (Δ.take i)).Sublist Δ.names := by
      simpa [Telescope.names] using (List.take_sublist i Δ).map Entry.name
    exact fresh a (List.mem_of_mem_take ha) x (hsub.subset hx)
  have ht : H.typing Sg U Γ f (Telescope.pi (Δ.take i) (Telescope.pi (Δ.drop i) G)) := by
    rw [← target_pi_append, List.take_append_drop]
    exact typed
  have hv := target_values_take values hid
  have hr := T_plus hbody hnd hapart hfresh ht hv
  rw [target_actuals_noDefinitions _ _ (fun d hd => noDefinitions d (List.mem_of_mem_take hd)) hv.1] at hr
  exact ⟨_, hr⟩

end TypedPrefixes

namespace DisplayedTyping
open TelescopeLemmas

private theorem open_close_subst (t : Term) (h : t.locallyClosedAt n) :
    Term.openAt a n (t.close x n) = Term.subst x a t := by
  induction t generalizing n with
  | bound i => simp [Term.close, Term.openAt, Term.subst, Nat.ne_of_lt h]
  | free y => by_cases hy : y = x <;> simp [Term.close, Term.openAt, Term.subst, hy]
  | const | sort => rfl
  | app f b ihf ihb => simp only [Term.close, Term.openAt, Term.subst, ihf h.1, ihb h.2]
  | pi A B ihA ihB => simp only [Term.close, Term.openAt, Term.subst, ihA h.1, ihB h.2]
  | lam A b ihA ihb => simp only [Term.close, Term.openAt, Term.subst, ihA h.1, ihb h.2]
  | letE A v b ihA ihv ihb => simp only [Term.close, Term.openAt, Term.subst, ihA h.1, ihv h.2.1, ihb h.2.2]

private theorem targets_names (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.targets.names = d.declaration.targets.names := by
  simp [d.targetsExact, Telescope.substMany, Telescope.names, List.map_map, Function.comp_def]

private theorem target_name_mem (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hx : x ∈ d.targets.names) : x ∈ d.declaration.binders.names := by
  rw [targets_names d] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨e, TelescopeLemmas.target_original_mem _
    (TelescopeLemmas.shape_of_valid _ d.declarationValid) he, rfl⟩

private theorem targets_distinct (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.targets.names.Nodup := by
  rw [targets_names d]
  have h := TelescopeLemmas.displayedPairs_perm d.declaration
  have hn : d.declaration.displayedBinders.names.Nodup := by
    simpa [Telescope.names, Eliminator.displayedBinders, TelescopeLemmas.displayedPairs,
      List.map_map, Function.comp_def] using (h.map Entry.name).symm.nodup d.declarationValid.2.1
  rw [TelescopeLemmas.displayedBinders_shape _ (TelescopeLemmas.shape_of_valid _ d.declarationValid)] at hn
  simp only [Telescope.names, List.map_append] at hn
  exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1

private theorem targets_apart (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    TelescopeLemmas.DisjointNames Γ d.targets := by
  intro x hx ht
  exact d.declarationFresh x (target_name_mem d ht) hx

private theorem motive_not_target (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.declaration.motiveName ∉ d.targets.names := by
  have h := TelescopeLemmas.displayedPairs_perm d.declaration
  have hn : d.declaration.displayedBinders.names.Nodup := by
    simpa [Telescope.names, Eliminator.displayedBinders, TelescopeLemmas.displayedPairs,
      List.map_map, Function.comp_def] using (h.map Entry.name).symm.nodup d.declarationValid.2.1
  rw [TelescopeLemmas.displayedBinders_shape _ (TelescopeLemmas.shape_of_valid _ d.declarationValid),
    d.declarationValid.2.2.2.1] at hn
  simp only [Telescope.names, List.map_append, List.map_cons, List.map_nil] at hn
  have hdis := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2
  intro hx
  apply hdis d.declaration.motiveName ?_ d.declaration.motiveName ?_ rfl
  · simp
  · rw [targets_names d] at hx; exact hx

private theorem target_type_absent (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ e ∈ d.targets, ¬ e.type.occurs d.declaration.motiveName := by
  intro e he ho
  obtain ⟨pre, post, hs⟩ := List.mem_iff_append.mp he
  have ht := (H.X1 d.motiveTyped).2
  obtain ⟨u, ht⟩ := ht
  rw [d.motiveTypeExact] at ht
  have hsco := TelescopeLemmas.pi_annotation_scope d.targets
    (fun e he => (target_annotations_closed d e he).2)
    (fun x hx => H.H1_free ht hx) hs ho
  rcases hsco with hc | hc
  · exact motive_fresh d hc
  · exact motive_not_target d (by rw [hs]; simp only [Telescope.names, List.map_append, List.map_cons, List.mem_append]; exact Or.inl hc)

private theorem targets_subst (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    d.targets.subst d.declaration.motiveName d.motive = d.targets := by
  change d.targets.map _ = d.targets
  calc
    _ = d.targets.map id := by
      apply List.map_congr_left
      intro e he
      simp only [id_eq, Term.subst_of_absent e.type (target_type_absent d e he),
        (target_annotations_closed d e he).2, Option.map_none]
      have hv := (target_annotations_closed d e he).2
      cases e
      simpa using hv.symm
    _ = d.targets := List.map_id _

private theorem zip_take_left (as : List α) (bs : List β) (h : bs.length ≤ n) :
    (as.take n).zip bs = as.zip bs := by
  induction n generalizing as bs with
  | zero => have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst bs; simp
  | succ n ih =>
    cases as with
    | nil => simp
    | cons a as =>
      cases bs with
      | nil => simp
      | cons b bs =>
        simpa only [List.take_succ_cons, List.zip_cons_cons] using
          congrArg (List.cons (a,b)) (ih as bs (by simp only [List.length_cons] at h; omega))

private theorem targets_values (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    TelescopeLemmas.Instantiates H Sg U Γ d.targets (xs.map Term.free) := by
  refine ⟨by simpa using d.targetCount, ?_⟩
  intro i hi
  have hix : i < xs.length := by rw [d.targetCount]; exact hi
  obtain ⟨e, he, hname, hvalue, hdata, typed⟩ := d.targetVariables i hix
  refine ⟨?_, ?_⟩
  · rw [zip_take_left _ _ (by simp only [List.length_take]; exact Nat.min_le_left _ _)]
    simpa only [← List.map_take, getElem!_pos, List.length_map, hix, List.getElem_map,
      hname] using typed
  · intro a ha
    have hn := (target_annotations_closed d d.targets[i]! (by simp [hi])).2
    rw [hn] at ha
    cases ha

private theorem actuals_no_definitions (Δ : Telescope) (ss : List Term)
    (h : ∀ e ∈ Δ, e.value = none) (count : ss.length = Δ.length) :
    TelescopeLemmas.actuals Δ ss = ss := by
  induction Δ generalizing ss with
  | nil => have hs : ss = [] := List.eq_nil_of_length_eq_zero count; subst ss; rfl
  | cons d Δ ih =>
    cases ss with
    | nil => simp at count
    | cons a ss =>
      have hd := h d (by simp)
      have ht := ih ss (fun e he => h e (by simp [he])) (by simpa using count)
      simpa [TelescopeLemmas.actuals, hd] using congrArg (List.cons a) ht

private theorem target_actual_fresh (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ a ∈ xs.map Term.free, ∀ x ∈ d.targets.names, ¬ a.occurs x := by
  intro a ha x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨e, heΓ, hname, _⟩ := d.targetVariables i hi
  have hΓ : y ∈ Γ.names := List.mem_map.mpr ⟨e, heΓ, by simpa [getElem!_pos, hi, he] using hname⟩
  intro ho
  change y = x at ho
  subst x
  exact targets_apart d y hΓ hx

private theorem many_absent (t : Term) (fresh : ∀ p ∈ σ, ¬ t.occurs p.1) :
    Term.substMany σ t = t := by
  induction t with
  | bound | const | sort => rfl
  | free x =>
    simp only [Term.substMany]
    cases hs : σ.lookup x with
    | none => rfl
    | some a =>
      obtain ⟨pre, post, hσ, _⟩ := List.lookup_eq_some_iff.mp hs
      exact False.elim (fresh (x, a) (by simp [hσ]) rfl)
  | app f a ihf iha =>
    simp only [Term.substMany, ihf (fun p hp h => fresh p hp (Or.inl h)),
      iha (fun p hp h => fresh p hp (Or.inr h))]
  | pi A B ihA ihB =>
    simp only [Term.substMany, ihA (fun p hp h => fresh p hp (Or.inl h)),
      ihB (fun p hp h => fresh p hp (Or.inr h))]
  | lam A B ihA ihB =>
    simp only [Term.substMany, ihA (fun p hp h => fresh p hp (Or.inl h)),
      ihB (fun p hp h => fresh p hp (Or.inr h))]
  | letE A a b ihA iha ihb =>
    simp only [Term.substMany, ihA (fun p hp h => fresh p hp (Or.inl h)),
      iha (fun p hp h => fresh p hp (Or.inr (Or.inl h))),
      ihb (fun p hp h => fresh p hp (Or.inr (Or.inr h)))]

private theorem substMany_apps (f : Term) (as : List Term) :
    Term.substMany σ (Term.apps f as) =
      Term.apps (Term.substMany σ f) (as.map (Term.substMany σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simpa [Term.apps, Term.substMany] using ih (.app f a)

private theorem arguments_no_definitions (Δ : Telescope) (h : ∀ e ∈ Δ, e.value = none) :
    Δ.arguments = Δ.names.map Term.free := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    simp only [Telescope.arguments, List.filterMap_cons, h e (by simp), Option.isNone_none,
      ↓reduceIte, Telescope.names, List.map_cons]
    exact congrArg (List.cons (.free e.name)) (ih (fun e he => h e (by simp [he])))

private theorem subst_zip_names (ns : List Name) (ss : List Term)
    (distinct : ns.Nodup) (count : ns.length = ss.length) :
    (ns.map Term.free).map (Term.substMany (ns.zip ss)) = ss := by
  induction ns generalizing ss with
  | nil => have hs : ss = [] := List.eq_nil_of_length_eq_zero (by simpa using count.symm); subst ss; rfl
  | cons x ns ih =>
    cases ss with
    | nil => simp at count
    | cons a ss =>
      have hd := (List.nodup_cons.mp distinct).1
      have ht := ih ss (List.nodup_cons.mp distinct).2 (by simpa using count)
      simp only [List.zip_cons_cons, List.map_cons, Term.substMany, List.lookup_cons,
        beq_self_eq_true, Option.getD_some]
      congr 1
      calc
        _ = (ns.map Term.free).map (Term.substMany (ns.zip ss)) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro y hy
          have hne : y ≠ x := by intro h; subst y; exact hd hy
          simp [Term.substMany, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
        _ = ss := ht

private theorem motive_fresh_targets (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ x ∈ d.targets.names, ¬ d.motive.occurs x := by
  intro x hx
  exact H.absent_of_fresh d.motiveTyped (d.declarationFresh x (target_name_mem d hx))

private theorem target_body_subst (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
     :
    Term.substMany (d.targets.names.zip (xs.map Term.free))
      (Term.apps d.motive d.targets.arguments) = Term.apps d.motive (xs.map Term.free) := by
  rw [substMany_apps, many_absent _ (fun p hp => motive_fresh_targets d _ (List.of_mem_zip hp).1)]
  rw [arguments_no_definitions _ (fun e he => (target_annotations_closed d e he).2)]
  rw [subst_zip_names _ _ (targets_distinct d) (by simp only [Telescope.names, List.length_map]; exact d.targetCount.symm)]

private theorem target_apply (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (body : R.locallyClosedAt 0) (typed : H.typing Sg U Γ f (d.targets.pi R)) :
    H.typing Sg U Γ (Term.apps f (xs.map Term.free))
      (Term.substMany (d.targets.names.zip (xs.map Term.free)) R) := by
  have ht := TelescopeLemmas.T_plus body (targets_distinct d) (targets_apart d)
    (target_actual_fresh d) typed (targets_values d)
  rw [actuals_no_definitions _ _ (fun e he => (target_annotations_closed d e he).2)
    (by simp [d.targetCount])] at ht
  exact ht

theorem targets_named (d : CasesInstance H L Sg U Γ G xs vs E bs arms) : Named d.targets := by
  intro e he
  refine ⟨(target_annotations_closed d e he).1, ?_, ?_⟩
  · intro a ha
    rw [(target_annotations_closed d e he).2] at ha
    cases ha
  · simp [(target_annotations_closed d e he).2]

theorem target_prefixes (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (body : R.locallyClosedAt 0) (typed : H.typing Sg U Γ f (d.targets.pi R)) :
    ∀ i, i ≤ (xs.map Term.free).length → ∃ A,
      H.typing Sg U Γ (Term.apps f ((xs.map Term.free).take i)) A := by
  exact telescope_typed_prefixes (targets_named d) body (targets_distinct d) (targets_apart d)
    (fun e he => (target_annotations_closed d e he).2) (target_actual_fresh d) typed (targets_values d)

theorem motive_target_prefixes (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ i, i ≤ (xs.map Term.free).length → ∃ A,
      H.typing Sg U Γ (Term.apps d.motive ((xs.map Term.free).take i)) A := by
  apply target_prefixes d (by trivial : Term.prop.locallyClosedAt 0)
  simpa only [d.motiveTypeExact] using d.motiveTyped

theorem sideGoal_prop (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hs : d.side = some Q) : H.IsProp Sg U Γ (d.sideGoal Q) := by
  have hQ := H.X3_type (d.sideProp Q hs) (d.motiveNotInSide Q hs)
    (by simp [Term.occurs, Term.prop]) (by
      intro e he
      intro ho
      rcases ho with ho | ⟨a, ha, ho⟩
      · exact target_type_absent d e he ho
      · rw [(target_annotations_closed d e he).2] at ha
        cases ha)
  have hab := TelescopeLemmas.Ab hQ
  have hclosed := (H.H1_bound (d.sideProp Q hs)).1
  have ht := target_apply d (R := Term.prop) (by trivial) hab
  have prefixes := telescope_typed_prefixes (targets_named d) (by trivial : Term.prop.locallyClosedAt 0)
    (targets_distinct d) (targets_apart d) (fun e he => (target_annotations_closed d e he).2)
    (target_actual_fresh d) hab (targets_values d)
  have beta := TelescopeLemmas.B hclosed (targets_distinct d)
    (fun e he => (target_annotations_closed d e he).2) (targets_values d).1 prefixes
  exact beta.2 _ ht

theorem arrows_apply (H : Host) (ms es : List Term)
    (typed : H.typing Sg U Γ f (ms.foldr Term.arrow R))
    (count : es.length = ms.length)
    (args : ∀ i, i < ms.length → H.typing Sg U Γ es[i]! ms[i]!)
    (closed : R.locallyClosedAt 0) :
    H.typing Sg U Γ (Term.apps f es) R ∧
      ∀ j, j ≤ es.length → ∃ A, H.typing Sg U Γ (Term.apps f (es.take j)) A := by
  induction ms generalizing es f with
  | nil =>
    have hs : es = [] := List.eq_nil_of_length_eq_zero count
    subst es
    refine ⟨typed, ?_⟩
    intro j hj
    exact ⟨R, by simpa [Term.apps] using typed⟩
  | cons M ms ih =>
    cases es with
    | nil => simp at count
    | cons e es =>
      have head : H.typing Sg U Γ e M := by simpa using args 0 (by simp)
      have tailArgs : ∀ i, i < ms.length → H.typing Sg U Γ es[i]! ms[i]! := by
        intro i hi
        simpa using args (i+1) (by simpa using Nat.succ_lt_succ hi)
      have tailClosed := Binding.arrows_closed ms closed (by
        intro m hm
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
        simpa [getElem!_pos, hi, he] using (H.H1_bound (tailArgs i hi)).2)
      have next := H.arrow_app typed head tailClosed
      obtain ⟨full, prefixes⟩ := ih es next (by simpa using count) tailArgs
      refine ⟨full, ?_⟩
      intro j hj
      cases j with
      | zero => exact ⟨_, by simpa [Term.apps] using typed⟩
      | succ j => simpa [Term.apps] using prefixes j (by simpa using Nat.le_of_succ_le_succ hj)

theorem motive_apply (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    H.typing Sg U Γ (.app (Term.apps d.canonical d.values) d.motive)
      ((d.minors.map (Term.subst d.declaration.motiveName d.motive)).foldr Term.arrow
        (d.targets.pi (match d.side with
          | none => Term.apps d.motive d.targets.arguments
          | some Q => Term.arrow Q (Term.apps d.motive d.targets.arguments)))) := by
  have ht := H.P0_app (canonical_typed d) d.motiveTyped
  rw [open_close_subst _ (canonical_body_closed d)] at ht
  have arrows (ms : List Term) (T : Term) :
      Term.subst d.declaration.motiveName d.motive (ms.foldr Term.arrow T) =
      (ms.map (Term.subst d.declaration.motiveName d.motive)).foldr Term.arrow
        (Term.subst d.declaration.motiveName d.motive T) := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [List.foldr_cons, List.map_cons, Term.arrow, Term.subst, ih]
  rw [arrows, Binding.subst_pi d.targets (motive_not_target d) (motive_fresh_targets d), targets_subst d] at ht
  have argsAbsent : ∀ t ∈ d.targets.arguments, ¬ t.occurs d.declaration.motiveName := by
    rw [arguments_no_definitions _ (fun e he => (target_annotations_closed d e he).2)]
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    intro ho
    change x = d.declaration.motiveName at ho
    subst x
    exact motive_not_target d hx
  have hargs := Binding.subst_list_absent d.targets.arguments argsAbsent (a := d.motive)
  cases hs : d.side with
  | none =>
    simpa only [hs, Binding.subst_apps, Term.subst, ite_true, hargs] using ht
  | some Q =>
    simpa only [hs, Term.arrow, Term.subst, Binding.subst_apps, ite_true, hargs,
      Term.subst_of_absent Q (d.motiveNotInSide Q hs)] using ht

theorem displayed_body_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    (match d.side with
      | none => Term.apps d.motive d.targets.arguments
      | some Q => Term.arrow Q (Term.apps d.motive d.targets.arguments)).locallyClosedAt 0 := by
  have result := Binding.apps_closed d.motive d.targets.arguments (H.H1_bound d.motiveTyped).1
    (by intro a ha; obtain ⟨e, he, hv⟩ := List.mem_filterMap.mp ha; split at hv <;> cases hv; trivial)
  cases hs : d.side with
  | none => exact result
  | some Q => exact ⟨(H.H1_bound (d.sideProp Q hs)).1, Term.locallyClosedAt_mono _ result (by omega)⟩

theorem displayed_tail_closed (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    (d.targets.pi (match d.side with
      | none => Term.apps d.motive d.targets.arguments
      | some Q => Term.arrow Q (Term.apps d.motive d.targets.arguments))).locallyClosedAt 0 := by
  exact Binding.pi_closed _ (displayed_body_closed d)
    (fun e he => ⟨(target_annotations_closed d e he).1,
      by intro a ha; rw [(target_annotations_closed d e he).2] at ha; cases ha⟩)

theorem arms_applied (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (armTerms : List Term) (count : armTerms.length = arms.length)
    (typedArms : ∀ i, i < arms.length → H.typing Sg U Γ armTerms[i]!
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!)) :
    H.typing Sg U Γ (Term.apps (.app (Term.apps d.canonical d.values) d.motive) armTerms)
      (d.targets.pi (match d.side with
        | none => Term.apps d.motive d.targets.arguments
        | some Q => Term.arrow Q (Term.apps d.motive d.targets.arguments))) ∧
    ∀ j, j ≤ armTerms.length → ∃ A,
      H.typing Sg U Γ (Term.apps (.app (Term.apps d.canonical d.values) d.motive)
        (armTerms.take j)) A := by
  apply arrows_apply H _ _ (motive_apply d) (by simpa using count.trans d.armCount.2.symm)
    ?_ (displayed_tail_closed d)
  intro i hi
  have him : i < d.minors.length := by simpa using hi
  have hia : i < arms.length := by rw [← d.armCount.2]; exact him
  simpa [getElem!_pos, him] using typedArms i hia

theorem targets_applied (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (armTerms : List Term) (count : armTerms.length = arms.length)
    (typedArms : ∀ i, i < arms.length → H.typing Sg U Γ armTerms[i]!
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!)) :
    H.typing Sg U Γ
      (Term.apps (Term.apps (.app (Term.apps d.canonical d.values) d.motive) armTerms)
        (xs.map Term.free))
      (match d.side with
        | none => Term.apps d.motive (xs.map Term.free)
        | some Q => Term.arrow (d.sideGoal Q) (Term.apps d.motive (xs.map Term.free))) := by
  have ht := target_apply d (displayed_body_closed d) (arms_applied d armTerms count typedArms).1
  cases hs : d.side with
  | none => simpa only [hs, target_body_subst d] using ht
  | some Q => simpa only [hs, Term.arrow, Term.substMany, target_body_subst d,
      CasesInstance.sideGoal] using ht

theorem displayed_application (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (armTerms : List Term) (count : armTerms.length = arms.length)
    (typedArms : ∀ i, i < arms.length → H.typing Sg U Γ armTerms[i]!
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!))
    (sideTerm : Option Term) (present : sideTerm.isSome = d.side.isSome)
    (typedSide : ∀ Q e, d.side = some Q → sideTerm = some e →
      H.typing Sg U Γ e (d.sideGoal Q)) :
    H.typing Sg U Γ
      (Term.apps (Term.apps d.canonical d.values)
        ([d.motive] ++ armTerms ++ xs.map Term.free ++ sideTerm.toList))
      (Term.apps d.motive (xs.map Term.free)) := by
  have ht := targets_applied d armTerms count typedArms
  cases hs : d.side with
  | none =>
    have hp : sideTerm = none := by cases sideTerm <;> simp_all
    simpa [hs, hp, Term.apps, List.foldl_append] using ht
  | some Q =>
    obtain ⟨e, he⟩ : ∃ e, sideTerm = some e := by cases sideTerm <;> simp_all
    have hr := H.arrow_app (by simpa only [hs] using ht) (typedSide Q e hs he)
      (Binding.apps_closed d.motive (xs.map Term.free) (H.H1_bound d.motiveTyped).1
        (by intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; trivial))
    simpa [he, Term.apps, List.foldl_append] using hr

end DisplayedTyping

/-- Prefix typing for the motive, arms, targets, and optional side argument. -/
theorem displayed_suffix_prefixes (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (armTerms : List Term) (count : armTerms.length = arms.length)
    (typedArms : ∀ i, i < arms.length → H.typing Sg U Γ armTerms[i]!
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!))
    (sideTerm : Option Term) (present : sideTerm.isSome = d.side.isSome)
    (typedSide : ∀ Q e, d.side = some Q → sideTerm = some e → H.typing Sg U Γ e (d.sideGoal Q)) :
    ∀ i, i ≤ ([d.motive] ++ armTerms ++ xs.map Term.free ++ sideTerm.toList).length → ∃ A,
      H.typing Sg U Γ (Term.apps (Term.apps d.canonical d.values)
        (([d.motive] ++ armTerms ++ xs.map Term.free ++ sideTerm.toList).take i)) A := by
  have motivePrefixes : ∀ i, i ≤ [d.motive].length → ∃ A,
      H.typing Sg U Γ (Term.apps (Term.apps d.canonical d.values) ([d.motive].take i)) A := by
    intro i hi
    have cases : i = 0 ∨ i = 1 := by simp only [List.length_singleton] at hi; omega
    rcases cases with rfl | rfl
    · exact ⟨_, by simpa [Term.apps] using canonical_typed d⟩
    · exact ⟨_, by simpa [Term.apps] using DisplayedTyping.motive_apply d⟩
  have first := Binding.append_typed_prefixes H [d.motive] armTerms motivePrefixes
    (by simpa only [Term.apps, List.foldl_cons, List.foldl_nil] using
      (DisplayedTyping.arms_applied d armTerms count typedArms).2)
  have targets := DisplayedTyping.target_prefixes d (DisplayedTyping.displayed_body_closed d)
    (DisplayedTyping.arms_applied d armTerms count typedArms).1
  have beforeSide := Binding.append_typed_prefixes H ([d.motive] ++ armTerms) (xs.map Term.free)
    first (by simpa only [Term.apps, List.foldl_append, List.foldl_cons, List.foldl_nil] using targets)
  apply Binding.append_typed_prefixes H _ sideTerm.toList beforeSide
  intro i hi
  by_cases zero : i = 0
  · subst i
    refine ⟨(match d.side with
      | none => Term.apps d.motive (xs.map Term.free)
      | some Q => Term.arrow (d.sideGoal Q) (Term.apps d.motive (xs.map Term.free))), ?_⟩
    simpa only [List.take_zero, Term.apps, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      DisplayedTyping.targets_applied d armTerms count typedArms
  · cases hs : sideTerm with
    | none => simp only [hs, Option.toList_none, List.length_nil] at hi; omega
    | some e =>
      have one : i = 1 := by simp only [hs, Option.toList_some, List.length_singleton] at hi; omega
      subst i
      refine ⟨Term.apps d.motive (xs.map Term.free), ?_⟩
      simpa only [hs, Option.toList_some, List.take_succ_cons, List.take_zero, Term.apps,
        List.foldl_append, List.foldl_cons, List.foldl_nil] using
        DisplayedTyping.displayed_application d armTerms count typedArms sideTerm present typedSide

namespace Binding
open Term Telescope
variable {Γ Δ : Telescope} {G : Term}

private theorem congrArg₂ (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by cases h; cases k; rfl

def rename (f : Name → Name) : Term → Term
  | .free x => .free (f x)
  | .app a b => .app (rename f a) (rename f b)
  | .pi a b => .pi (rename f a) (rename f b)
  | .lam a b => .lam (rename f a) (rename f b)
  | .letE a b c => .letE (rename f a) (rename f b) (rename f c)
  | t => t

def Supports (ns : List Name) (t : Term) : Prop := ∀ x, t.occurs x → x ∈ ns

theorem close_occurs (t : Term) :
    (Term.close x n t).occurs y ↔ t.occurs y ∧ y ≠ x :=
  TelescopeLemmas.occurs_close_iff t

theorem supports_close (h : Supports ns t) : Supports ns (Term.close x n t) :=
  fun y hy => h y ((close_occurs t).mp hy).1

theorem rename_close (f : Name → Name)
    (injective : ∀ a ∈ ns, ∀ b ∈ ns, f a = f b → a = b)
    (hx : x ∈ ns) (scopeProof : Supports ns t) :
    rename f (Term.close x n t) = Term.close (f x) n (rename f t) := by
  induction t generalizing n with
  | bound | const | sort => rfl
  | free y =>
    by_cases hy : y = x
    · subst y; simp [Term.close, rename]
    · have hfy : f y ≠ f x := fun h => hy (injective y (scopeProof y rfl) x hx h)
      simp [Term.close, rename, hy, hfy]
  | app a b iha ihb =>
    exact congrArg₂ Term.app
      (iha (fun y hy => scopeProof y (Or.inl hy)))
      (ihb (fun y hy => scopeProof y (Or.inr hy)))
  | pi a b iha ihb =>
    exact congrArg₂ Term.pi
      (iha (fun y hy => scopeProof y (Or.inl hy)))
      (ihb (fun y hy => scopeProof y (Or.inr hy)))
  | lam a b iha ihb =>
    exact congrArg₂ Term.lam
      (iha (fun y hy => scopeProof y (Or.inl hy)))
      (ihb (fun y hy => scopeProof y (Or.inr hy)))
  | letE a b c iha ihb ihc =>
    simp only [Term.close, rename]
    rw [iha (fun y hy => scopeProof y (Or.inl hy)),
      ihb (fun y hy => scopeProof y (Or.inr (Or.inl hy))),
      ihc (fun y hy => scopeProof y (Or.inr (Or.inr hy)))]

def renameEntry (f : Name → Name) (e : Entry) : Entry :=
  { e with name := f e.name, type := rename f e.type, value := e.value.map (rename f) }

theorem supports_pi (Δ : Telescope) (body : Supports ns G)
    (annotations : ∀ e ∈ Δ, Supports ns e.type ∧ ∀ a, e.value = some a → Supports ns a) :
    Supports ns (Δ.pi G) := by
  induction Δ with
  | nil => exact body
  | cons e Δ ih =>
    have he := annotations e (by simp)
    have ht := ih (fun e he => annotations e (by simp [he]))
    cases hv : e.value with
    | none =>
      intro y hy
      simp only [Telescope.pi, hv, Term.all, Term.occurs] at hy
      exact hy.elim (he.1 y) (supports_close ht y)
    | some a =>
      intro y hy
      simp only [Telescope.pi, hv, Term.lets, Term.occurs] at hy
      exact hy.elim (he.1 y) (fun h => h.elim (he.2 a hv y) (supports_close ht y))

theorem rename_pi (f : Name → Name) (Δ : Telescope)
    (injective : ∀ a ∈ ns, ∀ b ∈ ns, f a = f b → a = b)
    (names : ∀ x ∈ Δ.names, x ∈ ns) (body : Supports ns G)
    (annotations : ∀ e ∈ Δ, Supports ns e.type ∧ ∀ a, e.value = some a → Supports ns a) :
    rename f (Δ.pi G) = Telescope.pi (Δ.map (renameEntry f)) (rename f G) := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    have he : e.name ∈ ns := names e.name (by simp [Telescope.names])
    have ht := supports_pi Δ body (fun e he => annotations e (by simp [he]))
    have tail := ih (fun x hx => names x (by simp [Telescope.names] at hx ⊢; exact Or.inr hx))
      (fun e he => annotations e (by simp [he]))
    cases hv : e.value <;>
      simp only [Telescope.pi, hv, Term.all, Term.lets, rename, List.map_cons,
        renameEntry, Option.map_none, Option.map_some, rename_close f injective he ht, tail]

theorem rename_identity (f : Name → Name) (t : Term)
    (identity : ∀ x, t.occurs x → f x = x) : rename f t = t := by
  induction t with
  | bound | const | sort => rfl
  | free x => exact congrArg Term.free (identity x rfl)
  | app a b iha ihb =>
    exact congrArg₂ Term.app (iha (fun x hx => identity x (Or.inl hx)))
      (ihb (fun x hx => identity x (Or.inr hx)))
  | pi a b iha ihb =>
    exact congrArg₂ Term.pi (iha (fun x hx => identity x (Or.inl hx)))
      (ihb (fun x hx => identity x (Or.inr hx)))
  | lam a b iha ihb =>
    exact congrArg₂ Term.lam (iha (fun x hx => identity x (Or.inl hx)))
      (ihb (fun x hx => identity x (Or.inr hx)))
  | letE a b c iha ihb ihc =>
    simp only [rename]
    rw [iha (fun x hx => identity x (Or.inl hx)),
      ihb (fun x hx => identity x (Or.inr (Or.inl hx))),
      ihc (fun x hx => identity x (Or.inr (Or.inr hx)))]

theorem substMany_rename (t : Term)
    (agreement : ∀ x, t.occurs x → (σ.lookup x).getD (.free x) = .free (f x)) :
    Term.substMany σ t = rename f t := by
  induction t with
  | bound | const | sort => rfl
  | free x => exact agreement x rfl
  | app a b iha ihb =>
    exact congrArg₂ Term.app (iha (fun x hx => agreement x (Or.inl hx)))
      (ihb (fun x hx => agreement x (Or.inr hx)))
  | pi a b iha ihb =>
    exact congrArg₂ Term.pi (iha (fun x hx => agreement x (Or.inl hx)))
      (ihb (fun x hx => agreement x (Or.inr hx)))
  | lam a b iha ihb =>
    exact congrArg₂ Term.lam (iha (fun x hx => agreement x (Or.inl hx)))
      (ihb (fun x hx => agreement x (Or.inr hx)))
  | letE a b c iha ihb ihc =>
    simp only [Term.substMany, rename]
    rw [iha (fun x hx => agreement x (Or.inl hx)),
      ihb (fun x hx => agreement x (Or.inr (Or.inl hx))),
      ihc (fun x hx => agreement x (Or.inr (Or.inr hx)))]

theorem pi_append (Δ Ξ : Telescope) : (Δ ++ Ξ).pi G = Δ.pi (Ξ.pi G) := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih => cases hv : e.value <;> simp [Telescope.pi, hv, ih]

theorem pi_absent (Δ : Telescope) (body : ¬ G.occurs x)
    (annotations : ∀ e ∈ Δ, ¬ Telescope.mentions e x) : ¬ (Δ.pi G).occurs x := by
  induction Δ with
  | nil => exact body
  | cons e Δ ih =>
    have he := annotations e (by simp)
    have ht := ih (fun e he => annotations e (by simp [he]))
    cases hv : e.value with
    | none =>
      intro h
      simp only [Telescope.pi, hv, Term.all, Term.occurs] at h
      rcases h with h | h
      · exact he (Or.inl h)
      · exact ht ((close_occurs _).mp h).1
    | some a =>
      intro h
      simp only [Telescope.pi, hv, Term.lets, Term.occurs] at h
      rcases h with h | h | h
      · exact he (Or.inl h)
      · exact he (Or.inr ⟨a, hv, h⟩)
      · exact ht ((close_occurs _).mp h).1

theorem wf_mentions (H : Host) (wf : H.WF Sg U Γ) (he : e ∈ Γ)
    (mention : Telescope.mentions e x) : x ∈ Γ.names := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp he
  have sc := TelescopeLemmas.Sc wf hsplit
  have hx : x ∈ Telescope.names pre := by
    rcases mention with hx | ⟨a, hv, hx⟩
    · exact sc.1.1 x hx
    · exact (sc.2 a hv).1 x hx
  rw [hsplit]
  simp only [Telescope.names, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
  exact Or.inl hx

private theorem sublist_snoc (sub : Δ.Sublist (Γ ++ [e])) :
    Δ.Sublist Γ ∨ ∃ Δ', Δ = Δ' ++ [e] ∧ Δ'.Sublist Γ := by
  obtain ⟨pre, post, rfl, hpre, hpost⟩ := List.sublist_append_iff.mp sub
  cases post with
  | nil => exact Or.inl (by simpa using hpre)
  | cons a tail =>
    have hlen := hpost.length_le
    have ht : tail = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlen; omega)
    subst tail
    have ha : a = e := by simpa using hpost.subset (by simp : a ∈ [a])
    subst a
    exact Or.inr ⟨pre, rfl, hpre⟩

/-- A product over entries selected from a well-formed telescope captures all
of the selected names. Scoping prevents a later binder from appearing in an
earlier annotation. -/
theorem wf_pi_captures (H : Host) (wf : H.WF Sg U Γ) (sub : Δ.Sublist Γ) :
    ∀ x ∈ Δ.names, ¬ (Δ.pi G).occurs x := by
  induction wf generalizing Δ G with
  | nil =>
    have hnil : Δ = [] := by simpa using sub
    subst Δ
    simp [Telescope.names]
  | @bind Γ y A u mark wf hy hA ih =>
    rcases sublist_snoc sub with hsub | ⟨Ξ, rfl, hsub⟩
    · exact ih hsub
    · intro x hx
      simp only [Telescope.names, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rw [pi_append]
        exact ih hsub x hx
      · rw [pi_append]
        apply pi_absent
        · simp [Telescope.pi, Term.all, Term.occurs, close_occurs]
          exact fun h => hy (H.H1_free hA h)
        · intro e he hm
          exact hy (wf_mentions H wf (hsub.subset he) hm)
  | @define Γ y a A wf hy ha ih =>
    change Δ.Sublist (Γ ++ [⟨y, A, some a, none⟩]) at sub
    rcases sublist_snoc sub with hsub | ⟨Ξ, rfl, hsub⟩
    · exact ih hsub
    · intro x hx
      simp only [Telescope.names, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rw [pi_append]
        exact ih hsub x hx
      · rw [pi_append]
        apply pi_absent
        · simp only [Telescope.pi, Term.lets, Term.occurs, close_occurs]
          intro h
          rcases h with h | h | h
          · obtain ⟨u, hA⟩ := (H.X1 ha).2
            exact hy (H.H1_free hA h)
          · exact hy (H.H1_free ha h)
          · exact h.2 rfl
        · intro e he hm
          exact hy (wf_mentions H wf (hsub.subset he) hm)

end Binding

namespace Binding
open Term Telescope

theorem twice_substMany_rename (t : Term)
    (agreement : ∀ x, t.occurs x →
      Term.substMany τ ((σ.lookup x).getD (.free x)) = .free (f x)) :
    Term.substMany τ (Term.substMany σ t) = rename f t := by
  induction t with
  | bound | const | sort => rfl
  | free x => exact agreement x rfl
  | app a b iha ihb =>
    exact congrArg₂ Term.app (iha (fun x hx => agreement x (Or.inl hx)))
      (ihb (fun x hx => agreement x (Or.inr hx)))
  | pi a b iha ihb =>
    exact congrArg₂ Term.pi (iha (fun x hx => agreement x (Or.inl hx)))
      (ihb (fun x hx => agreement x (Or.inr hx)))
  | lam a b iha ihb =>
    exact congrArg₂ Term.lam (iha (fun x hx => agreement x (Or.inl hx)))
      (ihb (fun x hx => agreement x (Or.inr hx)))
  | letE a b c iha ihb ihc =>
    simp only [Term.substMany, rename]
    rw [iha (fun x hx => agreement x (Or.inl hx)),
      ihb (fun x hx => agreement x (Or.inr (Or.inl hx))),
      ihc (fun x hx => agreement x (Or.inr (Or.inr hx)))]

theorem zip_lookup_map_free (as bs : List Name) :
    (as.zip (bs.map Term.free)).lookup x = ((as.zip bs).lookup x).map Term.free := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]; split <;> simp_all

theorem zip_lookup_at (as bs : List Name) (count : as.length = bs.length)
    (distinct : as.Nodup) (hi : i < as.length) :
    (as.zip bs).lookup as[i] = some bs[i] := by
  induction as generalizing bs i with
  | nil => simp at hi
  | cons a as ih =>
    cases bs with
    | nil => simp at count
    | cons b bs =>
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < as.length := by simpa using hi
        have hn : as[i] ≠ a := fun he => (List.nodup_cons.mp distinct).1 (he ▸ List.getElem_mem hi')
        simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hn] using
          ih bs (by simpa using count) (List.nodup_cons.mp distinct).2 hi'

theorem zip_lookup_none (as bs : List Name) (hx : x ∉ as) :
    (as.zip bs).lookup x = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  apply bne_iff_ne.mpr
  intro h
  exact hx (h ▸ (List.of_mem_zip hp).1)

theorem zip_lookup_reverse (as bs : List Name) (count : as.length = bs.length)
    (distinct : bs.Nodup) (h : (as.zip bs).lookup x = some y) :
    (bs.zip as).lookup y = some x := by
  obtain ⟨pre, post, hs, _⟩ := List.lookup_eq_some_iff.mp h
  have hp : (x,y) ∈ as.zip bs := by simp [hs]
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  have hia : i < as.length := by simpa only [List.length_zip, count, Nat.min_self] using hi
  have hib : i < bs.length := by omega
  have hx : as[i] = x := by simpa using congrArg Prod.fst he
  have hy : bs[i] = y := by simpa using congrArg Prod.snd he
  simpa only [hx, hy] using zip_lookup_at bs as count.symm distinct hib

end Binding

namespace Binding
open Term Telescope

theorem lookupRenaming_injective (as bs ambient : List Name)
    (count : as.length = bs.length) (distinct : bs.Nodup)
    (apart : ∀ x ∈ ambient, x ∉ bs)
    (hx : x ∈ ambient) (hy : y ∈ ambient)
    (equal : ((as.zip bs).lookup x).getD x = ((as.zip bs).lookup y).getD y) : x = y := by
  cases hxx : (as.zip bs).lookup x with
  | none =>
    cases hyy : (as.zip bs).lookup y with
    | none => simpa [hxx, hyy] using equal
    | some b =>
      obtain ⟨pre, post, hs, _⟩ := List.lookup_eq_some_iff.mp hyy
      have hb : b ∈ bs := (List.of_mem_zip (show (y,b) ∈ as.zip bs by simp [hs])).2
      have he : x = b := by simpa [hxx, hyy] using equal
      exact False.elim (apart x hx (he ▸ hb))
  | some a =>
    cases hyy : (as.zip bs).lookup y with
    | none =>
      obtain ⟨pre, post, hs, _⟩ := List.lookup_eq_some_iff.mp hxx
      have ha : a ∈ bs := (List.of_mem_zip (show (x,a) ∈ as.zip bs by simp [hs])).2
      have he : a = y := by simpa [hxx, hyy] using equal
      exact False.elim (apart y hy (he ▸ ha))
    | some b =>
      have he : a = b := by simpa [hxx, hyy] using equal
      have hxr := zip_lookup_reverse as bs count distinct hxx
      have hyr := zip_lookup_reverse as bs count distinct hyy
      rw [he, hyr] at hxr
      exact (Option.some.inj hxr).symm

def eraseMark (e : Entry) : Entry := { e with equationFor := none }

theorem pi_eraseMark (Δ : Telescope) : Telescope.pi (Δ.map eraseMark) G = Δ.pi G := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih => cases hv : e.value <;> simp [Telescope.pi, eraseMark, hv, ih]

theorem pi_mark_congr (Δ Ξ : Telescope)
    (equal : Δ.map eraseMark = Ξ.map eraseMark) : Δ.pi G = Ξ.pi G := by
  rw [← pi_eraseMark Δ, ← pi_eraseMark Ξ, equal]

end Binding

open Term Telescope

def deltaRename (d : CasesInstance H L Sg U Γ G xs vs E bs arms) (x : Name) : Name :=
  ((d.delta.names.zip d.freshDelta).lookup x).getD x

theorem targets_in_ambient (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hx : x ∈ xs) : x ∈ Γ.names := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨e, he', hn, _⟩ := d.targetVariables i hi
  apply List.mem_map.mpr
  exact ⟨e, he', hn.trans (by simpa only [getElem!_pos xs i hi] using he)⟩

theorem delta_names_avoid_targets (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hx : x ∈ d.delta.names) : x ∉ xs := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact delta_avoids_targets d he

theorem ambient_avoids_freshTargets (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hx : x ∈ Γ.names) : x ∉ d.freshTargets := by
  have h := (List.nodup_append.mp (List.nodup_append.mp d.freshAll).1).2.2
  exact fun hy => h x (List.mem_append_left _ hx) x hy rfl

theorem ambient_avoids_freshDelta (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hx : x ∈ Γ.names) : x ∉ d.freshDelta := by
  have h := (List.nodup_append.mp d.freshAll).2.2
  exact fun hy => h x (List.mem_append_left _ (List.mem_append_left _ hx)) x hy rfl

theorem deltaRename_injective (d : CasesInstance H L Sg U Γ G xs vs E bs arms) :
    ∀ x ∈ Γ.names, ∀ y ∈ Γ.names, deltaRename d x = deltaRename d y → x = y := by
  intro x hx y hy
  exact Binding.lookupRenaming_injective _ _ Γ.names
    (by simpa [Telescope.names] using d.freshCounts.2.symm) (List.nodup_append.mp d.freshAll).2.1
    (fun x hx => ambient_avoids_freshDelta d hx) hx hy

theorem twice_rename_agreement (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (hx : x ∈ Γ.names) :
    Term.substMany (d.freshTargets.zip (xs.map Term.free))
      ((((xs.zip (d.freshTargets.map Term.free)) ++
        (d.delta.names.zip (d.freshDelta.map Term.free))).lookup x).getD (.free x)) =
      .free (deltaRename d x) := by
  let ρ := d.delta.names.zip d.freshDelta
  have hxfresh := ambient_avoids_freshTargets d hx
  by_cases hxs : x ∈ xs
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hxs
    have hif : i < d.freshTargets.length := by rw [d.freshCounts.1]; exact hi
    have hδ : ρ.lookup x = none := Binding.zip_lookup_none _ _ (by
      intro h; exact delta_names_avoid_targets d h hxs)
    have hfresh : d.freshTargets.Nodup := by simpa only [← freshTargetBinders_names d] using freshTargetBinders_distinct d
    have hinner := Binding.zip_lookup_at xs d.freshTargets d.freshCounts.1.symm d.distinctTargets hi
    have houter := Binding.zip_lookup_at d.freshTargets xs d.freshCounts.1 hfresh hif
    rw [he] at hinner
    simp only [List.lookup_append, Binding.zip_lookup_map_free, hinner,
      Option.map_some, Option.or, Option.getD_some]
    have hδ' : (d.delta.names.zip d.freshDelta).lookup x = none := hδ
    simp [Term.substMany, Binding.zip_lookup_map_free, houter, deltaRename, hδ', he]

  · have hnone := Binding.zip_lookup_none xs d.freshTargets hxs
    rw [List.lookup_append, Binding.zip_lookup_map_free, hnone]
    simp only [Option.map_none, Option.or]
    rw [Binding.zip_lookup_map_free]
    cases hδ : (d.delta.names.zip d.freshDelta).lookup x with
    | none =>
      simp [Term.substMany, Binding.zip_lookup_map_free,
        Binding.zip_lookup_none _ _ hxfresh, deltaRename, hδ]

    | some y =>
      obtain ⟨pre, post, hs, _⟩ := List.lookup_eq_some_iff.mp hδ
      have hy : y ∈ d.freshDelta :=
        (List.of_mem_zip (show (x,y) ∈ d.delta.names.zip d.freshDelta by simp [hs])).2
      have hyt : y ∉ d.freshTargets := by
        have hd := (List.nodup_append.mp d.freshAll).2.2
        intro ht
        exact hd y (List.mem_append_right _ ht) y hy rfl
      simp [Term.substMany, Binding.zip_lookup_map_free,
        Binding.zip_lookup_none _ _ hyt, deltaRename, hδ]



open Term Telescope

theorem ambient_supports_delta_annotations
    (d : CasesInstance H L Sg U Γ G xs vs E bs arms) (wf : H.WF Sg U Γ) :
    ∀ e ∈ d.delta, Binding.Supports Γ.names e.type ∧
      ∀ a, e.value = some a → Binding.Supports Γ.names a := by
  intro e he
  refine ⟨?_, ?_⟩
  · exact fun x hx => Binding.wf_mentions H wf ((delta_sublist d).subset he) (Or.inl hx)
  · exact fun a ha x hx => Binding.wf_mentions H wf ((delta_sublist d).subset he) (Or.inr ⟨a,ha,hx⟩)

theorem renamedDelta_twice (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (wf : H.WF Sg U Γ) :
    (d.renamedDelta.substMany (d.freshTargets.zip (xs.map Term.free))).map Binding.eraseMark =
      (d.delta.map (Binding.renameEntry (deltaRename d))).map Binding.eraseMark := by
  have distinct : d.delta.names.Nodup :=
    ((delta_sublist d).map Entry.name).nodup (TelescopeLemmas.wf_names_nodup H wf)
  have hcount : d.delta.names.length = d.freshDelta.length := by
    simpa [Telescope.names] using d.freshCounts.2.symm
  rw [d.renameDelta]
  apply List.ext_getElem
  · simp [Telescope.substMany]
  · intro i hi hj
    have hid : i < d.delta.length := by simpa using hj
    have hif : i < d.freshDelta.length := by rw [d.freshCounts.2]; exact hid
    have hname : deltaRename d d.delta[i].name = d.freshDelta[i]! := by
      unfold deltaRename
      have hlook := Binding.zip_lookup_at d.delta.names d.freshDelta hcount distinct
        (i := i) (by simpa [Telescope.names] using hid)
      have hlook' : (d.delta.names.zip d.freshDelta).lookup d.delta[i].name = some d.freshDelta[i] := by
        simpa only [Telescope.names, List.getElem_map] using hlook
      rw [hlook']
      exact (getElem!_pos d.freshDelta i hif).symm
    have hann := ambient_supports_delta_annotations d wf d.delta[i] (List.getElem_mem hid)
    have htype := Binding.twice_substMany_rename d.delta[i].type
      (f := deltaRename d) (fun x hx => twice_rename_agreement d (hann.1 x hx))
    have hvalue : (d.delta[i].value.map (Term.substMany
        ((xs.zip (d.freshTargets.map Term.free)) ++ (d.delta.names.zip (d.freshDelta.map Term.free))))).map
        (Term.substMany (d.freshTargets.zip (xs.map Term.free))) =
        d.delta[i].value.map (Binding.rename (deltaRename d)) := by
      cases hv : d.delta[i].value with
      | none => rfl
      | some a =>
        simp only [Option.map_some]
        exact congrArg some (Binding.twice_substMany_rename a
          (f := deltaRename d) (fun x hx => twice_rename_agreement d (hann.2 a hv x hx)))
    simp only [Telescope.substMany, List.getElem_map, List.getElem_mapIdx,
      Binding.eraseMark, Binding.renameEntry]
    rw [htype, hvalue, hname]

/-- Restoring the written targets leaves only the alpha renaming of Δ, whose
names are captured by its product. This is the final specialization of C₀. -/
theorem motive_final_specialization (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) :
    Term.substMany (d.freshTargets.zip (xs.map Term.free)) (d.renamedDelta.pi d.renamedGoal) =
      d.delta.pi G := by
  have wf := (H.X1 goal).1
  have fresh : ∀ a ∈ xs.map Term.free, ∀ x ∈ d.freshDelta, ¬ a.occurs x := by
    intro a ha x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact fun h => ambient_avoids_freshDelta d (targets_in_ambient d hy) (h.symm ▸ hx)
  rw [motive_body_substitution d fresh]
  have hg : Term.substMany (d.freshTargets.zip (xs.map Term.free)) d.renamedGoal =
      Binding.rename (deltaRename d) G := by
    rw [d.renameGoal]
    exact Binding.twice_substMany_rename G
      (fun x hx => twice_rename_agreement d (H.H1_free goal hx))
  rw [hg]
  calc
    _ = Telescope.pi (d.delta.map (Binding.renameEntry (deltaRename d)))
        (Binding.rename (deltaRename d) G) :=
      Binding.pi_mark_congr _ _ (renamedDelta_twice d wf)
    _ = Binding.rename (deltaRename d) (d.delta.pi G) :=
      (Binding.rename_pi (deltaRename d) d.delta (deltaRename_injective d)
        (fun x hx => ((delta_sublist d).map Entry.name).subset hx)
        (fun x hx => H.H1_free goal hx) (ambient_supports_delta_annotations d wf)).symm
    _ = d.delta.pi G := by
      apply Binding.rename_identity
      intro x hx
      unfold deltaRename
      rw [Binding.zip_lookup_none _ _ (fun hm => Binding.wf_pi_captures H wf (delta_sublist d) x hm hx)]
      rfl



/-- Applying the motive to the written targets recovers ΠΔ.G. -/
theorem motive_final_beta (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (goal : H.IsProp Sg U Γ G) :
    H.equal Sg U Γ (Term.apps d.motive (xs.map Term.free)) (d.delta.pi G) := by
  have exactMotive : d.motive = (freshTargetBinders d).lambda (d.renamedDelta.pi d.renamedGoal) :=
    d.motiveExact
  have count : (xs.map Term.free).length = (freshTargetBinders d).length := by
    have hc := congrArg List.length (freshTargetBinders_names d)
    simp only [Telescope.names, List.length_map] at hc
    simp only [List.length_map]
    rw [hc, d.freshCounts.1]
  have beta := (TelescopeLemmas.B (H := H) (Sg := Sg) (Γ := Γ)
    (motive_body_closed d goal) (freshTargetBinders_distinct d)
    (freshTargetBinders_no_definitions d) count
    (by simpa only [← exactMotive] using DisplayedTyping.motive_target_prefixes d)).1
  rw [← exactMotive, freshTargetBinders_names, motive_final_specialization d goal] at beta
  exact beta

/-- The Cases branch of T1⁺(P). The lemmas `arm_valid` and
`DisplayedTyping.sideGoal_prop` establish validity for the corresponding induction hypotheses. -/
theorem Cases (s : Setup H L Sg U) (d : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (wf : H.WF Sg U Γ) (goal : H.IsProp Sg U Γ G)
    (present : sideTerm.isSome = d.side.isSome)
    (ihSide : ∀ Q e, d.side = some Q → sideTerm = some e →
      H.WF Sg U Γ → H.IsProp Sg U Γ (d.sideGoal Q) → H.typing Sg U Γ e (d.sideGoal Q))
    (ihArms : ∀ i, i < arms.length →
      H.WF Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!) →
      H.IsProp Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!)
        d.armGoal[i]! →
      H.typing Sg U (Γ ++ d.armBinders[i]!.substMany [(d.declaration.motiveName, d.motive)] ++ d.armDelta[i]!)
        es[i]! d.armGoal[i]!) :
    H.typing Sg U Γ (d.assembled sideTerm es) G := by
  let armTerms := (List.range arms.length).map (assemblyArm d es)
  have count : armTerms.length = arms.length := by simp [armTerms]
  have typedArms : ∀ i, i < arms.length → H.typing Sg U Γ armTerms[i]!
      (Term.subst d.declaration.motiveName d.motive d.minors[i]!) := by
    intro i hi
    simpa [armTerms, assemblyArm, hi] using arm_sound d goal hi (ihArms i hi)
  have typedSide : ∀ Q e, d.side = some Q → sideTerm = some e →
      H.typing Sg U Γ e (d.sideGoal Q) := by
    intro Q e hs he
    exact ihSide Q e hs he wf (DisplayedTyping.sideGoal_prop d hs)
  have suffixPrefixes := displayed_suffix_prefixes d armTerms count typedArms sideTerm present typedSide
  have fullPrefixes := Binding.append_typed_prefixes H d.values
    ([d.motive] ++ armTerms ++ xs.map Term.free ++ sideTerm.toList)
    (canonical_parameter_prefixes d s wf) suffixPrefixes
  apply finish d wf goal present ?_ ?_ (motive_final_beta d goal)
  · simpa only [assemblyDisplayed, armTerms, List.append_assoc] using fullPrefixes
  · simpa only [assemblyDisplayed, armTerms, List.append_assoc, Binding.apps_append] using
      DisplayedTyping.displayed_application d armTerms count typedArms sideTerm present typedSide

end CasesSoundness


/-! A representation check for the raw annotations used by `Exposes`.
These statements are independent of T1 and of all telescope lemma admissions. -/
namespace CasesRepresentation

/-- Closing the telescope captures the dangling index in the minor annotation.
The resulting declared type is the ordinary identity principle on propositions. -/
def leakingDeclaration : Eliminator where
  name := 40
  levels := []
  binders := [⟨20, .prop, none, none⟩, ⟨21, .bound 0, none, none⟩]
  roles := [.motive, .minor 0]
  roleCount := rfl
  motiveName := 20
  targets := []
  caseNames := [30]
  binderCounts := [1]
  caseCount := rfl
  codomain := .free 20
  displayed := [0, 1]
  permutation := by decide

theorem leaking_declared_type :
    leakingDeclaration.binders.pi leakingDeclaration.codomain =
      Term.all 20 .prop (Term.arrow (.free 20) (.free 20)) := rfl

theorem leaking_minor :
    (leakingDeclaration.entries (.minor 0)).map Entry.type = [.bound 0] := rfl

theorem leaking_minor_not_closed :
    ¬ (Term.bound 0).locallyClosedAt 0 := by simp [Term.locallyClosedAt]

/-- The representation guard rejects the malformed declaration. -/
theorem leaking_violates_binder_scoping :
    ¬ (∀ e ∈ leakingDeclaration.binders, e.type.locallyClosedAt 0) := by
  intro hScope
  exact leaking_minor_not_closed
    (hScope ⟨21, .bound 0, none, none⟩ (by simp [leakingDeclaration]))

/-- A raw binder annotation cannot refer to a surrounding bound index. -/
theorem leaking_invalid : ¬ leakingDeclaration.Valid := by
  intro valid
  exact leaking_violates_binder_scoping valid.1

/-- The guard admits the ordinary, named presentation of the same host type. -/
theorem named_identity_binders_scoped :
    ∀ e ∈ ([⟨20, .prop, none, none⟩, ⟨21, .free 20, none, none⟩] : Telescope),
      e.type.locallyClosedAt 0 := by
  simp [Term.locallyClosedAt, Term.prop]

def namedDeclaration : Eliminator :=
  { leakingDeclaration with binders := [⟨20, .prop, none, none⟩, ⟨21, .free 20, none, none⟩] }

theorem named_valid : namedDeclaration.Valid := by
  simp [Eliminator.Valid, namedDeclaration, leakingDeclaration, Eliminator.entries, Eliminator.indices,
    Telescope.names, Telescope.pi, Telescope.arguments, Term.apps, Term.prop, Term.locallyClosedAt]
  refine ⟨?_, by decide, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, Ne.symm hi]
  · intro i j hi hj hij k hk
    have h₀ : i = 0 := by omega
    subst i
    simp at hk

/-- Checking the registered declaration alone cannot fix this example:
`SameDeclaration` also admits the malformed instance of the same closed type. -/
theorem leaking_same_as_named : leakingDeclaration.SameDeclaration namedDeclaration := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- H1 forbids typing precisely the standalone term that `Exposes` receives. -/
theorem bound_zero_untypable (H : Host) : ¬ H.typing Sg U Γ (.bound 0) A := by
  intro typed
  exact Nat.not_lt_zero 0 (H.H1_bound typed).1

/-- Thus W1 of the paper proof cannot be recovered for this malformed raw minor,
in any telescope or at any sort. -/
theorem leaking_minor_generation_impossible (H : Host) :
    ¬ H.IsType Sg U Γ (leakingDeclaration.entries (.minor 0))[0]!.type := by
  rintro ⟨u, typed⟩
  exact bound_zero_untypable H typed

/-- H5 cannot constrain the reduction of that raw annotation: every replacement
below preserves its conclusion on every typed input. -/
theorem override_untyped_preserves_H5 (H : Host) (replacement : Term)
    (typed : H.typing Sg U Γ a A) :
    H.equal Sg U Γ a (if a = .bound 0 then replacement else H.whnf Sg U a) := by
  have different : a ≠ .bound 0 := by
    intro eq
    subst a
    exact bound_zero_untypable H typed
  simpa only [if_neg different] using H.H5 typed

end CasesRepresentation
end Arta
