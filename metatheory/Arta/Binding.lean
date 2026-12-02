import Arta.Cases

/-! Shared binding and dependent application lemmas for justification and proof rules. -/
namespace Arta
open Term Telescope
namespace JustificationSoundness
variable {H : Host} {L : Language H} {Sg : Signature}

namespace Binding

theorem apps_closed (f : Term) (as : List Term)
    (h : (Term.apps f as).locallyClosedAt 0) :
    f.locallyClosedAt 0 ∧ ∀ a ∈ as, a.locallyClosedAt 0 := by
  induction as generalizing f with
  | nil => exact ⟨h, by simp⟩
  | cons a as ih =>
    have h' := ih (.app f a) h
    exact ⟨h'.1.1, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h'.1.2
      · exact h'.2 b hb⟩

theorem apps_closed_of (f : Term) (as : List Term) (hf : f.locallyClosedAt 0)
    (has : ∀ a ∈ as, a.locallyClosedAt 0) : (Term.apps f as).locallyClosedAt 0 := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (.app f a) ⟨hf, has a (by simp)⟩ (fun b hb => has b (by simp [hb]))

theorem substMany_closed_reflect (t : Term)
    (h : (Term.substMany σ t).locallyClosedAt n) : t.locallyClosedAt n := by
  induction t generalizing n with
  | bound => exact h
  | free | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lam A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1, iha h.2.1, ihb h.2.2⟩

theorem close_closed (t : Term) (h : t.locallyClosedAt n) :
    (Term.close x n t).locallyClosedAt (n + 1) := by
  induction t generalizing n with
  | bound i => exact Nat.lt_trans h (Nat.lt_succ_self n)
  | free y =>
    simp only [Term.close]
    split <;> simp [Term.locallyClosedAt]
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lam A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1, iha h.2.1, ihb h.2.2⟩

theorem pi_closed (Δ : Telescope) (hΔ : ∀ e ∈ Δ, e.type.locallyClosedAt 0)
    (hn : ∀ e ∈ Δ, e.value = none) (hG : G.locallyClosedAt 0) :
    (Δ.pi G).locallyClosedAt 0 := by
  induction Δ with
  | nil => exact hG
  | cons e Δ ih =>
    simp only [Telescope.pi, hn e (by simp)]
    exact ⟨hΔ e (by simp), close_closed _
      (ih (fun f hf => hΔ f (by simp [hf])) (fun f hf => hn f (by simp [hf])))⟩

theorem substMany_nil (t : Term) : Term.substMany [] t = t := by
  induction t <;> simp_all [Term.substMany]

theorem lookup_snoc (σ : List (Name × Term)) (fresh : x ∉ σ.map Prod.fst) :
    (σ ++ [(x, a)]).lookup y = ((x, a) :: σ).lookup y := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    rcases p with ⟨z, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    by_cases h : y = x
    · subst y
      have hb : (x == z) = false := beq_eq_false_iff_ne.mpr fresh.1
      simp [List.lookup_cons, hb, ih fresh.2]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr h
      simp [List.lookup_cons, hb, ih fresh.2]

/-- Opening a closed named binder extends simultaneous substitution. Values
are locally closed, but may contain any of the remaining binder names. -/
theorem open_subst_close (t : Term) (ht : t.locallyClosedAt n)
    (hσ : ∀ p ∈ σ, p.2.locallyClosedAt 0) (fresh : x ∉ σ.map Prod.fst) :
    Term.openAt a n (Term.substMany σ (Term.close x n t)) =
      Term.substMany (σ ++ [(x, a)]) t := by
  induction t generalizing n with
  | bound i => simp [Term.close, Term.substMany, Term.openAt, Nat.ne_of_lt ht]
  | free y =>
    rw [Term.close, Term.substMany, lookup_snoc σ fresh]
    by_cases h : y = x
    · subst y; simp [Term.substMany, Term.openAt]
    · simp only [h, ↓reduceIte, Term.substMany]
      have hb : (y == x) = false := beq_eq_false_iff_ne.mpr h
      cases hl : σ.lookup y with
      | none => simp [hl, List.lookup_cons, hb, Term.openAt]
      | some v =>
        have hm : (y, v) ∈ σ := by
          obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hl
          simp
        have hv : v.locallyClosedAt 0 := hσ (y, v) hm
        simp [hl, List.lookup_cons, hb, Term.open_of_closed v hv]
  | const | sort => rfl
  | app f b ihf ihb => simp [Term.close, Term.substMany, Term.openAt, ihf ht.1, ihb ht.2]
  | pi A B ihA ihB => simp [Term.close, Term.substMany, Term.openAt, ihA ht.1, ihB ht.2]
  | lam A b ihA ihb => simp [Term.close, Term.substMany, Term.openAt, ihA ht.1, ihb ht.2]
  | letE A v b ihA ihv ihb =>
    simp [Term.close, Term.substMany, Term.openAt, ihA ht.1, ihv ht.2.1, ihb ht.2.2]

end Binding

namespace Spine

/-- The first n domains agree; the terms after those products may differ. -/
inductive SameDomains : Nat → Term → Term → Prop where
  | done : SameDomains 0 T U
  | step : SameDomains n B C → SameDomains (n + 1) (.pi A B) (.pi A C)

theorem SameDomains.hasBinders (h : SameDomains n T U) : HasBinders n T := by
  induction h with
  | done => exact .zero
  | step _ ih => exact .succ ih

theorem SameDomains.close (h : SameDomains n T U) :
    SameDomains n (Term.close x k T) (Term.close x k U) := by
  induction h generalizing k with
  | done => exact .done
  | step _ ih => exact .step ih

theorem SameDomains.openAt (h : SameDomains n T U) :
    SameDomains n (Term.openAt a k T) (Term.openAt a k U) := by
  induction h generalizing k with
  | done => exact .done
  | step _ ih => exact .step ih

theorem SameDomains.expose (h : SameDomains n T U) (count : as.length < n) :
    ∃ A B C, productPrefix T as = some (.pi A B) ∧
      productPrefix U as = some (.pi A C) := by
  induction as generalizing n T U with
  | nil =>
    cases h with
    | done => simp at count
    | step => exact ⟨_, _, _, rfl, rfl⟩
  | cons a as ih =>
    cases h with
    | done => simp at count
    | step h => exact ih h.openAt (by simpa using count)

theorem prefix_append (T : Term) (as bs : List Term) :
    productPrefix T (as ++ bs) = (productPrefix T as).bind (fun U => productPrefix U bs) := by
  induction as generalizing T with
  | nil => rfl
  | cons a as ih => cases T <;> simp [productPrefix, ih]

/-- X2(c) generates parameter arguments from the exposed type application.
The same domains license each application to the constructor. -/
theorem apply_parameters (h : SameDomains as.length T T')
    (head : GenerationHeadType Sg U Γ c T) (typed : H.typing Sg U Γ (Term.apps c as) V)
    (hf : H.typing Sg U Γ f T') :
    ∃ R, productPrefix T' as = some R ∧ H.typing Sg U Γ (Term.apps f as) R := by
  have prefixes : ∀ i, i ≤ as.length → ∃ R,
      productPrefix T' (as.take i) = some R ∧ H.typing Sg U Γ (Term.apps f (as.take i)) R := by
    intro i
    induction i with
    | zero => intro _; exact ⟨T', rfl, hf⟩
    | succ i ih =>
      intro hi
      obtain ⟨R, hp, hf'⟩ := ih (by omega)
      obtain ⟨A, B, C, hs, ht⟩ := h.expose (as := as.take i) (by simp; omega)
      have heq : R = .pi A C := Option.some.inj (hp.symm.trans ht)
      subst R
      have hi' : i < as.length := by omega
      have ha := H.X2_spine head h.hasBinders typed i hi' A B hs
      have ha' : H.typing Sg U Γ as[i]! A := by simpa only [getElem!_pos as i hi'] using ha
      have htake : as.take (i + 1) = as.take i ++ [as[i]!] := by
        rw [List.take_add_one]
        simp [List.getElem?_eq_getElem hi', getElem!_pos as i hi']
      refine ⟨Term.openAt as[i]! 0 C, ?_, ?_⟩
      · rw [htake, prefix_append, ht]; rfl
      · rw [htake]
        simpa only [Term.apps, List.foldl_append, List.foldl_cons, List.foldl_nil]
          using H.P0_app hf' ha'
  simpa using prefixes as.length (by omega)

theorem same_domains_pi (Δ : Telescope) (hn : ∀ e ∈ Δ, e.value = none) :
    SameDomains Δ.length (Δ.pi G) (Δ.pi G') := by
  induction Δ with
  | nil => exact .done
  | cons e Δ ih =>
    simp only [Telescope.pi, hn e (by simp), List.length_cons]
    exact .step ((ih (fun f hf => hn f (by simp [hf]))).close)

/-- Domain annotations may differ; the terms after n products agree. -/
inductive SameTail : Nat → Term → Term → Prop where
  | done : SameTail 0 T T
  | step : SameTail n B C → SameTail (n + 1) (.pi A B) (.pi A' C)

theorem SameTail.close (h : SameTail n T U) :
    SameTail n (Term.close x k T) (Term.close x k U) := by
  induction h generalizing k with
  | done => exact .done
  | step _ ih => exact .step ih

theorem SameTail.openAt (h : SameTail n T U) :
    SameTail n (Term.openAt a k T) (Term.openAt a k U) := by
  induction h generalizing k with
  | done => exact .done
  | step _ ih => exact .step ih

theorem SameTail.prefix (h : SameTail as.length T U) :
    productPrefix T as = productPrefix U as := by
  induction as generalizing T U with
  | nil => cases h; rfl
  | cons a as ih =>
    cases h with
    | step h => exact ih h.openAt

/-- Replace only domain annotations, leaving binder names and the final term.
This permits arbitrary locally nameless annotations in parameter metadata. -/
def dummyDomains (Δ : Telescope) : Telescope := Δ.map fun e => { e with type := .prop }

theorem dummy_same_tail (Δ : Telescope) (hn : ∀ e ∈ Δ, e.value = none) :
    SameTail Δ.length (Δ.pi G) ((dummyDomains Δ).pi G) := by
  induction Δ with
  | nil => exact .done
  | cons e Δ ih =>
    simp only [Telescope.pi, dummyDomains, List.map_cons, hn e (by simp), List.length_cons]
    exact .step ((ih (fun f hf => hn f (by simp [hf]))).close)

theorem prefix_subst (Δ : Telescope) (as : List Term)
    (hn : ∀ e ∈ Δ, e.value = none) (hd : (Telescope.names Δ).Nodup)
    (hΔ : ∀ e ∈ Δ, e.type.locallyClosedAt 0) (hG : G.locallyClosedAt 0)
    (hσ : ∀ p ∈ σ, p.2.locallyClosedAt 0)
    (disjoint : ∀ x ∈ (Telescope.names Δ), x ∉ σ.map Prod.fst)
    (count : as.length = Δ.length) (has : ∀ a ∈ as, a.locallyClosedAt 0) :
    productPrefix (Term.substMany σ (Δ.pi G)) as =
      some (Term.substMany (σ ++ (Telescope.names Δ).zip as) G) := by
  induction Δ generalizing as σ with
  | nil =>
    have ha : as = [] := List.eq_nil_of_length_eq_zero count
    subst as
    simp [Telescope.pi, productPrefix, Telescope.names]
  | cons e Δ ih =>
    cases as with
    | nil => simp at count
    | cons a as =>
      have he := hn e (by simp)
      have hn' : ∀ f ∈ Δ, f.value = none := fun f hf => hn f (by simp [hf])
      have hΔ' : ∀ f ∈ Δ, f.type.locallyClosedAt 0 := fun f hf => hΔ f (by simp [hf])
      have hd' : (Telescope.names Δ).Nodup := (List.nodup_cons.mp hd).2
      have fresh := disjoint e.name (by simp [Telescope.names])
      simp only [Telescope.pi, he, Term.all, Term.substMany, productPrefix]
      rw [Binding.open_subst_close _ (Binding.pi_closed Δ hΔ' hn' hG) hσ fresh]
      have hσ' : ∀ p ∈ σ ++ [(e.name, a)], p.2.locallyClosedAt 0 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hσ p hp
        · have hp' : p = (e.name, a) := by simpa using hp
          subst p
          exact has a (by simp)
      have disjoint' : ∀ x ∈ (Telescope.names Δ), x ∉ (σ ++ [(e.name, a)]).map Prod.fst := by
        intro x hx
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨disjoint x (List.mem_cons_of_mem _ hx), fun heq =>
          (List.nodup_cons.mp hd).1 (heq ▸ hx)⟩
      have res := ih as hn' hd' hΔ' hσ' disjoint' (by simpa using count)
        (fun b hb => has b (by simp [hb]))
      simpa [Telescope.names, List.append_assoc] using res

/-- Fully consuming a telescope depends on the final term's local closure,
not on the representation of parameter domain annotations. -/
theorem prefix_pi (Δ : Telescope) (as : List Term)
    (hn : ∀ e ∈ Δ, e.value = none) (hd : (Telescope.names Δ).Nodup)
    (hG : G.locallyClosedAt 0) (count : as.length = Δ.length)
    (has : ∀ a ∈ as, a.locallyClosedAt 0) :
    productPrefix (Δ.pi G) as = some (Term.substMany ((Telescope.names Δ).zip as) G) := by
  have ht : SameTail as.length (Δ.pi G) ((dummyDomains Δ).pi G) :=
    count ▸ dummy_same_tail Δ hn
  rw [ht.prefix]
  have h := prefix_subst (dummyDomains Δ) as
    (by intro e he; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he; exact hn f hf)
    (by simpa [dummyDomains, Telescope.names, List.map_map, Function.comp_def] using hd)
    (by intro e he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp he; trivial)
    hG (σ := []) (by simp) (by simp) (by simpa [dummyDomains] using count) has
  simpa [Binding.substMany_nil, dummyDomains, Telescope.names, List.map_map, Function.comp_def] using h

/-- Field-wise dependent application at exactly the simultaneous substitutions
recorded in TupleInstance.fieldsAt. -/
theorem apply_fields (Δ : Telescope) (as : List Term)
    (hn : ∀ e ∈ Δ, e.value = none) (hd : (Telescope.names Δ).Nodup)
    (hΔ : ∀ e ∈ Δ, e.type.locallyClosedAt 0) (hG : G.locallyClosedAt 0)
    (hσ : ∀ p ∈ σ, p.2.locallyClosedAt 0)
    (disjoint : ∀ x ∈ Telescope.names Δ, x ∉ σ.map Prod.fst)
    (count : as.length = Δ.length)
    (args : ∀ i (_hi : i < as.length), H.typing Sg U Γ as[i]!
      (Term.substMany (σ ++ (Telescope.names Δ).zip (as.take i)) Δ[i]!.type))
    (hf : H.typing Sg U Γ f (Term.substMany σ (Δ.pi G))) :
    H.typing Sg U Γ (Term.apps f as) (Term.substMany (σ ++ (Telescope.names Δ).zip as) G) := by
  induction Δ generalizing as σ f with
  | nil =>
    have ha : as = [] := List.eq_nil_of_length_eq_zero count
    subst as
    simpa [Telescope.pi, Telescope.names, Term.apps] using hf
  | cons e Δ ih =>
    cases as with
    | nil => simp at count
    | cons a as =>
      have hn' : ∀ e ∈ Δ, e.value = none := fun f hf => hn f (by simp [hf])
      have hΔ' : ∀ e ∈ Δ, e.type.locallyClosedAt 0 := fun f hf => hΔ f (by simp [hf])
      have hd' := (List.nodup_cons.mp hd).2
      have fresh := disjoint e.name (by simp [Telescope.names])
      have ha : H.typing Sg U Γ a (Term.substMany σ e.type) := by
        simpa using args 0 (by simp)
      have hf' := H.P0_app (by simpa only [Telescope.pi, hn e (by simp), Term.all,
        Term.substMany] using hf) ha
      rw [Binding.open_subst_close _ (Binding.pi_closed Δ hΔ' hn' hG) hσ fresh] at hf'
      have hσ' : ∀ p ∈ σ ++ [(e.name, a)], p.2.locallyClosedAt 0 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hσ p hp
        · have hp' : p = (e.name, a) := by simpa using hp
          subst p
          exact (H.H1_bound ha).1
      have disjoint' : ∀ x ∈ Telescope.names Δ, x ∉ (σ ++ [(e.name, a)]).map Prod.fst := by
        intro x hx
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨disjoint x (List.mem_cons_of_mem _ hx), fun heq =>
          (List.nodup_cons.mp hd).1 (heq ▸ hx)⟩
      have args' : ∀ i (_hi : i < as.length), H.typing Sg U Γ as[i]!
          (Term.substMany ((σ ++ [(e.name, a)]) ++ (Telescope.names Δ).zip (as.take i)) Δ[i]!.type) := by
        intro i hi
        simpa [Telescope.names, List.append_assoc] using args (i + 1) (by simp; omega)
      have res := ih as hn' hd' hΔ' hσ' disjoint' (by simpa using count) args' hf'
      simpa [Telescope.names, List.append_assoc, Term.apps] using res

theorem substMany_apps (σ : List (Name × Term)) (f : Term) (as : List Term) :
    Term.substMany σ (Term.apps f as) =
      Term.apps (Term.substMany σ f) (as.map (Term.substMany σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem lookup_zip_at (xs : List Name) (as : List Term) (hd : xs.Nodup)
    (count : as.length = xs.length) (hi : i < xs.length) :
    (xs.zip as).lookup xs[i] = some as[i] := by
  induction xs generalizing as i with
  | nil => simp at hi
  | cons x xs ih =>
    cases as with
    | nil => simp at count
    | cons a as =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        have hm : xs[i] ∈ xs := List.getElem_mem hi
        have hne : xs[i] ≠ x := fun h => (List.nodup_cons.mp hd).1 (h ▸ hm)
        have hb : (xs[i] == x) = false := beq_eq_false_iff_ne.mpr hne
        simpa [List.lookup_cons, hb] using
          ih as (List.nodup_cons.mp hd).2 (by simpa using count) hi

theorem substMany_result (s : SingleConstructor) (as : List Term)
    (count : as.length = s.parameters.length) (τ : List (Name × Term)) :
    Term.substMany ((s.parameters.names.zip as) ++ τ) s.result =
      Term.apps (.const s.typeName s.levels) as := by
  have hd : s.parameters.names.Nodup := by
    have h := s.distinct
    simp only [Telescope.names, List.map_append, List.nodup_append] at h
    exact h.1
  have hargs : s.parameters.arguments = s.parameters.names.map Term.free := by
    have aux : ∀ Δ : Telescope, (∀ e ∈ Δ, e.value = none) →
        Δ.arguments = Δ.names.map Term.free := by
      intro Δ hn
      induction Δ with
      | nil => rfl
      | cons e Δ ih =>
        simpa [Telescope.arguments, Telescope.names, hn e (by simp)] using
          congrArg (List.cons (Term.free e.name)) (ih (fun f hf => hn f (by simp [hf])))
    exact aux _ (fun e he => s.noDefinitions e (List.mem_append_left _ he))
  rw [SingleConstructor.result, substMany_apps, hargs]
  have hv : (s.parameters.names.map Term.free).map
      (Term.substMany ((s.parameters.names.zip as) ++ τ)) = as := by
    apply List.ext_getElem
    · simpa [Telescope.names] using count.symm
    · intro i hi hi'
      simp only [List.getElem_map, Term.substMany]
      rw [List.lookup_append, lookup_zip_at _ _ hd (by simpa [Telescope.names] using count)
        (by simpa [Telescope.names] using hi)]
      rfl
  rw [hv]
  rfl

end Spine
end JustificationSoundness
end Arta
