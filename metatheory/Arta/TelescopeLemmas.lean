import Arta.Cases

/-! Telescope and eliminator lemmas for soundness. The annotations use named
terms, so their bodies have no dangling bound indices. -/
namespace Arta.TelescopeLemmas
open Term Telescope

variable {H : Host} {Sg : Signature} {Γ Δ : Telescope} {f G e : Term}

/-- Free names and constants of a named annotation. -/
def ScopedTerm (Sg : Signature) (Γ : Telescope) (t : Term) : Prop :=
  (∀ x, t.occurs x → x ∈ Γ.names) ∧ (∀ c, t.constant c → SigContains Sg c)

def DisjointNames (Γ Δ : Telescope) : Prop :=
  ∀ x ∈ Γ.names, x ∉ Δ.names

/-- Named telescope annotations, including the convention that equation marks
are on facts, not on definitions. -/
def Named (Δ : Telescope) : Prop :=
  ∀ d ∈ Δ, d.type.locallyClosedAt 0 ∧
    (∀ a, d.value = some a → a.locallyClosedAt 0) ∧
    (d.value ≠ none → d.equationFor = none)

private theorem typed_scoped (H : Host) (ht : H.typing Sg U Γ t T) :
    ScopedTerm Sg Γ t :=
  ⟨fun _ hx => H.H1_free ht hx, fun _ hc => H.H1_const ht hc⟩

/-- An occurrence in a snoc list is either its final entry or an earlier one. -/
private theorem snoc_split {Γ pre : Telescope} {d e : Entry} {post : Telescope}
    (h : Γ ++ [d] = pre ++ e :: post) :
    (pre = Γ ∧ e = d ∧ post = []) ∨
      ∃ tail, Γ = pre ++ e :: tail ∧ post = tail ++ [d] := by
  rcases List.append_eq_append_iff.mp h with ⟨xs, hp, hs⟩ | ⟨xs, hg, hs⟩
  · cases xs with
    | nil =>
      simp only [List.append_nil] at hp
      simp only [List.nil_append, List.cons.injEq] at hs
      exact Or.inl ⟨hp, hs.1.symm, hs.2.symm⟩
    | cons a xs =>
      have hl := congrArg List.length hs
      simp only [List.length_cons, List.length_nil, List.length_append] at hl
      omega
  · cases xs with
    | nil =>
      simp only [List.append_nil] at hg
      simp only [List.nil_append, List.cons.injEq] at hs
      exact Or.inl ⟨hg.symm, hs.1, hs.2⟩
    | cons a xs =>
      simp only [List.cons_append, List.cons.injEq] at hs
      exact Or.inr ⟨xs, by simpa only [hs.1] using hg, hs.2⟩

/-- Sc: each entry is scoped in precisely its preceding telescope. -/
private theorem sc_all (H : Host) (wf : H.WF Sg U Γ) :
    ∀ pre e post, Γ = pre ++ e :: post →
      ScopedTerm Sg pre e.type ∧
      ∀ a, e.value = some a → ScopedTerm Sg pre a := by
  induction wf with
  | nil =>
    intro pre e post heq
    have hl := congrArg List.length heq
    simp only [List.length_nil, List.length_append, List.length_cons] at hl
    omega
  | @bind Γ x A u equationMark wf hx hA ih =>
    intro pre e post heq
    rcases snoc_split heq with ⟨rfl, rfl, rfl⟩ | ⟨tail, hΓ, hpost⟩
    · exact ⟨typed_scoped H hA, by intro a ha; cases ha⟩
    · exact ih pre e tail hΓ
  | @define Γ x a A wf hx ha ih =>
    intro pre e post heq
    change Γ ++ [⟨x, A, some a, none⟩] = pre ++ e :: post at heq
    rcases snoc_split heq with ⟨rfl, rfl, rfl⟩ | ⟨tail, hΓ, hpost⟩
    · obtain ⟨u, hA⟩ := (H.X1 ha).2
      refine ⟨typed_scoped H hA, ?_⟩
      intro b hb
      cases hb
      exact typed_scoped H ha
    · exact ih pre e tail hΓ

theorem Sc {H : Host} (wf : H.WF Sg U Γ) (split : Γ = pre ++ d :: post) :
    ScopedTerm Sg pre d.type ∧ ∀ a, d.value = some a → ScopedTerm Sg pre a :=
  sc_all H wf pre d post split

/-- A disjoint telescope can be placed before an independently formed one. -/
theorem W {H : Host} (wfΓ : H.WF Sg U Γ) (wfΔ : H.WF Sg U Δ)
    (disjoint : DisjointNames Γ Δ) : H.WF Sg U (Γ ++ Δ) := by
  revert disjoint
  induction wfΔ with
  | nil => intro disjoint; simpa using wfΓ
  | @bind Δ x A u equationMark wfΔ hx hA ih =>
    intro disjoint
    have hdis : ∀ y, y ∈ Γ.names → y ∉ Δ.names := by
      intro y hy hd
      exact disjoint y hy (by simp only [Telescope.names, List.map_append,
        List.map_cons, List.map_nil, List.mem_append]; exact Or.inl hd)
    have wf := ih hdis
    have hfresh : (Γ ++ Δ).fresh x := by
      intro hm
      rcases (show x ∈ Γ.names ∨ x ∈ Δ.names from
        by simpa only [Telescope.names, List.map_append, List.mem_append] using hm) with hg | hd
      · exact disjoint x hg (by simp [Telescope.names])
      · exact hx hd
    have hA' := H.H2_type hA wf (List.sublist_append_right Γ Δ)
    simpa only [List.append_assoc] using
      (WellFormed.bind (equationMark := equationMark) wf hfresh hA')
  | @define Δ x a A wfΔ hx ha ih =>
    intro disjoint
    have hdis : ∀ y, y ∈ Γ.names → y ∉ Δ.names := by
      intro y hy hd
      exact disjoint y hy (by simp only [Telescope.define, Telescope.names, List.map_append,
        List.map_cons, List.map_nil, List.mem_append]; exact Or.inl hd)
    have wf := ih hdis
    have hfresh : (Γ ++ Δ).fresh x := by
      intro hm
      rcases (show x ∈ Γ.names ∨ x ∈ Δ.names from
        by simpa only [Telescope.names, List.map_append, List.mem_append] using hm) with hg | hd
      · exact disjoint x hg (by simp [Telescope.define, Telescope.names])
      · exact hx hd
    have ha' := H.H2_type ha wf (List.sublist_append_right Γ Δ)
    simpa only [Telescope.define, List.append_assoc] using WellFormed.define wf hfresh ha'

/-- W for the host typing judgment. -/
theorem W_type {H : Host} (wfΓ : H.WF Sg U Γ) (wfΔ : H.WF Sg U Δ)
    (disjoint : DisjointNames Γ Δ) (ht : H.typing Sg U Δ t T) :
    H.typing Sg U (Γ ++ Δ) t T :=
  H.H2_type ht (W wfΓ wfΔ disjoint) (List.sublist_append_right Γ Δ)

/-- W for the host equality judgment. -/
theorem W_equal {H : Host} (wfΓ : H.WF Sg U Γ) (wfΔ : H.WF Sg U Δ)
    (disjoint : DisjointNames Γ Δ) (ht : H.equal Sg U Δ t u) :
    H.equal Sg U (Γ ++ Δ) t u :=
  H.H2_equal ht (W wfΓ wfΔ disjoint) (List.sublist_append_right Γ Δ)

/-- Every initial segment of a well-formed telescope is well formed. -/
theorem wf_take (H : Host) (wf : H.WF Sg U Γ) (n : Nat) : H.WF Sg U (Γ.take n) := by
  induction wf with
  | nil => simpa using (WellFormed.nil : H.WF Sg U [])
  | @bind Γ x A u equationMark wf hx hA ih =>
    by_cases hn : n ≤ Γ.length
    · simpa only [List.take_append_of_le_length hn] using ih
    · rw [List.take_of_length_le (by simp only [List.length_append,
        List.length_cons, List.length_nil]; omega)]
      exact .bind wf hx hA
  | @define Γ x a A wf hx ha ih =>
    change H.WF Sg U ((Γ ++ [(⟨x, A, some a, none⟩ : Entry)]).take n)
    by_cases hn : n ≤ Γ.length
    · simpa only [List.take_append_of_le_length hn] using ih
    · rw [List.take_of_length_le (by simp only [List.length_append,
        List.length_cons, List.length_nil]; omega)]
      exact .define wf hx ha

theorem wf_prefix (H : Host) (wf : H.WF Sg U (Γ ++ Δ)) : H.WF Sg U Γ := by
  simpa only [List.take_append_length] using wf_take H wf Γ.length

theorem wf_names_nodup (H : Host) (wf : H.WF Sg U Γ) : Γ.names.Nodup := by
  induction wf with
  | nil => simp [Telescope.names]
  | bind wf hx hA ih =>
    simpa [Telescope.names, Telescope.fresh, List.nodup_append] using And.intro ih hx
  | define wf hx ha ih =>
    simpa [Telescope.define, Telescope.names, Telescope.fresh, List.nodup_append] using And.intro ih hx

/-- The actual arguments at nondefinition positions of an instantiation. -/
def actuals (Δ : Telescope) (ss : List Term) : List Term :=
  (Δ.zip ss).filterMap fun (d, a) => if d.value.isNone then some a else none

/-- Typed substitutions for all entries, including definitional equality at
positions that are definitions (and consume no application argument). -/
def Instantiates (H : Host) (Sg : Signature) (U : Nat) (Γ Δ : Telescope) (ss : List Term) : Prop :=
  ss.length = Δ.length ∧ ∀ i (_hi : i < Δ.length),
    H.typing Sg U Γ ss[i]! (Term.substMany ((Δ.names.take i).zip (ss.take i)) Δ[i]!.type) ∧
    ∀ a, Δ[i]!.value = some a →
      H.equal Sg U Γ ss[i]! (Term.substMany ((Δ.names.take i).zip (ss.take i)) a)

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

private theorem lc_close (t : Term) (h : t.locallyClosedAt n) :
    (t.close x n).locallyClosedAt (n + 1) := by
  induction t generalizing n with
  | bound i => exact Nat.lt_trans h (Nat.lt_succ_self n)
  | free y => by_cases hy : y = x <;> simp [Term.close, hy, Term.locallyClosedAt]
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lam A b ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1, iha h.2.1, ihb h.2.2⟩

theorem occurs_close_iff (t : Term) : (t.close y n).occurs x ↔ t.occurs x ∧ x ≠ y := by
  induction t generalizing n with
  | bound | const | sort => simp [Term.close, Term.occurs]
  | free z =>
    by_cases hzy : z = y
    · simp [Term.close, Term.occurs, hzy, eq_comm]
    · simp only [Term.close, if_neg hzy, Term.occurs]
      constructor
      · intro hz; exact ⟨hz, fun hxy => hzy (hz.trans hxy)⟩
      · exact And.left
  | app f a ihf iha => simp only [Term.close, Term.occurs, ihf, iha]; exact or_and_right.symm
  | pi A B ihA ihB => simp only [Term.close, Term.occurs, ihA, ihB]; exact or_and_right.symm
  | lam A b ihA ihb => simp only [Term.close, Term.occurs, ihA, ihb]; exact or_and_right.symm
  | letE A a b ihA iha ihb => simp only [Term.close, Term.occurs, ihA, iha, ihb]; simp only [or_and_right]

private def bg_close : List Name → Nat → Term → Term
  | [], _, t => t
  | x :: xs, n, t => Term.close x (n + xs.length) (bg_close xs n t)
private def bg_open : List Term → Nat → Term → Term
  | [], _, t => t
  | a :: as, n, t => bg_open as n (Term.openAt a (n + as.length) t)
private def bg_lambdas : List Term → Term → Term
  | [], t => t
  | A :: As, t => .lam A (bg_lambdas As t)

private theorem bg_close_lc (t : Term) (h : t.locallyClosedAt n) :
    (t.close x n).locallyClosedAt (n + 1) := by
  induction t generalizing n with
  | bound i => exact Nat.lt_trans h (Nat.lt_succ_self n)
  | free y => by_cases hy : y = x <;> simp [Term.close, hy, Term.locallyClosedAt]
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | pi A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lam A b ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1, iha h.2.1, ihb h.2.2⟩

private theorem bg_open_close (t : Term) (h : t.locallyClosedAt n) :
    Term.openAt a n (t.close x n) = Term.subst x a t := by
  induction t generalizing n with
  | bound i => simp [Term.close, Term.openAt, Term.subst, Nat.ne_of_lt h]
  | free y => by_cases hy : y = x <;> simp [Term.close, Term.openAt, Term.subst, hy]
  | const | sort => rfl
  | app f b ihf ihb => simp only [Term.close, Term.openAt, Term.subst, ihf h.1, ihb h.2]
  | pi A B ihA ihB => simp only [Term.close, Term.openAt, Term.subst, ihA h.1, ihB h.2]
  | lam A b ihA ihb => simp only [Term.close, Term.openAt, Term.subst, ihA h.1, ihb h.2]
  | letE A v b ihA ihv ihb => simp only [Term.close, Term.openAt, Term.subst, ihA h.1, ihv h.2.1, ihb h.2.2]

private theorem bg_close_closed (xs : List Name) (t : Term) (h : t.locallyClosedAt n) :
    (bg_close xs n t).locallyClosedAt (n + xs.length) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => simpa [bg_close, Nat.add_assoc] using bg_close_lc (x := x) _ ih

private theorem bg_close_absent (xs : List Name) (h : x ∉ xs) :
    bg_close xs n (.free x) = .free x := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    have hxy : x ≠ y := fun he => h (by simp [he])
    have ht : x ∉ xs := fun hx => h (by simp [hx])
    simp [bg_close, ih ht, Term.close, hxy]

private theorem bg_close_other (xs : List Name) (hne : y ≠ x) :
    ¬ (bg_close xs n (.free y)).occurs x := by
  induction xs with
  | nil => exact hne
  | cons z xs ih =>
    intro h
    exact ih ((occurs_close_iff _).mp h).1

private theorem bg_open_fixed (as : List Term) (t : Term) (h : t.locallyClosedAt n) :
    bg_open as n t = t := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ht : Term.openAt a (n + as.length) t = t :=
      Term.open_of_locallyClosedAt t (t.locallyClosedAt_mono h (by omega))
    simpa only [bg_open, ht] using ih

private theorem bg_free (xs : List Name) (as : List Term) (count : as.length = xs.length)
    (distinct : xs.Nodup) (closed : ∀ a ∈ as, a.locallyClosedAt 0) :
    bg_open as n (bg_close xs n (.free y)) = Term.substMany (xs.zip as) (.free y) := by
  induction xs generalizing as with
  | nil =>
    have ha : as = [] := List.eq_nil_of_length_eq_zero count
    subst as; rfl
  | cons x xs ih =>
    cases as with
    | nil => simp at count
    | cons a as =>
      have hc : as.length = xs.length := by simpa using count
      have hnd := List.nodup_cons.mp distinct
      have hclose : (bg_close xs n (.free y)).locallyClosedAt (n + xs.length) :=
        bg_close_closed xs (.free y) trivial
      simp only [bg_close, bg_open]
      rw [hc, bg_open_close _ hclose]
      by_cases hy : y = x
      · subst y
        rw [bg_close_absent xs hnd.1]
        simp only [Term.subst, ↓reduceIte]
        have ha : a.locallyClosedAt n := a.locallyClosedAt_mono (closed a (by simp)) (Nat.zero_le n)
        rw [bg_open_fixed as a ha]
        simp [Term.substMany]
      · rw [Term.subst_of_absent _ (bg_close_other xs hy)]
        rw [ih as hc hnd.2 (fun b hb => closed b (by simp [hb]))]
        simp [Term.substMany, List.lookup, beq_eq_false_iff_ne.mpr hy]

private theorem bg_close_app (xs : List Name) :
    bg_close xs n (.app f a) = .app (bg_close xs n f) (bg_close xs n a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [bg_close, ih, Term.close]
private theorem bg_close_pi (xs : List Name) :
    bg_close xs n (.pi A B) = .pi (bg_close xs n A) (bg_close xs (n+1) B) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [bg_close, ih, Term.close]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
private theorem bg_close_lam (xs : List Name) :
    bg_close xs n (.lam A b) = .lam (bg_close xs n A) (bg_close xs (n+1) b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [bg_close, ih, Term.close]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
private theorem bg_close_let (xs : List Name) :
    bg_close xs n (.letE A a b) = .letE (bg_close xs n A) (bg_close xs n a) (bg_close xs (n+1) b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [bg_close, ih, Term.close]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
private theorem bg_open_app (as : List Term) :
    bg_open as n (.app f a) = .app (bg_open as n f) (bg_open as n a) := by
  induction as generalizing f a with
  | nil => rfl
  | cons b as ih => simp only [bg_open, Term.openAt, ih]
private theorem bg_open_pi (as : List Term) :
    bg_open as n (.pi A B) = .pi (bg_open as n A) (bg_open as (n+1) B) := by
  induction as generalizing A B with
  | nil => rfl
  | cons b as ih => simp only [bg_open, Term.openAt, ih]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
private theorem bg_open_lam (as : List Term) :
    bg_open as n (.lam A b) = .lam (bg_open as n A) (bg_open as (n+1) b) := by
  induction as generalizing A b with
  | nil => rfl
  | cons a as ih => simp only [bg_open, Term.openAt, ih]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
private theorem bg_open_let (as : List Term) :
    bg_open as n (.letE A a b) = .letE (bg_open as n A) (bg_open as n a) (bg_open as (n+1) b) := by
  induction as generalizing A a b with
  | nil => rfl
  | cons v as ih => simp only [bg_open, Term.openAt, ih]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem bg_close_bound (xs : List Name) : bg_close xs n (.bound i) = .bound i := by
  induction xs with | nil => rfl | cons x xs ih => simp [bg_close, ih, Term.close]
private theorem bg_close_const (xs : List Name) : bg_close xs n (.const c us) = .const c us := by
  induction xs with | nil => rfl | cons x xs ih => simp [bg_close, ih, Term.close]
private theorem bg_close_sort (xs : List Name) : bg_close xs n (.sort u) = .sort u := by
  induction xs with | nil => rfl | cons x xs ih => simp [bg_close, ih, Term.close]

private theorem bg_cancel (xs : List Name) (as : List Term) (t : Term)
    (count : as.length = xs.length) (distinct : xs.Nodup)
    (closed : ∀ a ∈ as, a.locallyClosedAt 0) (ht : t.locallyClosedAt n) :
    bg_open as n (bg_close xs n t) = Term.substMany (xs.zip as) t := by
  induction t generalizing n with
  | bound i => rw [bg_close_bound, bg_open_fixed as (.bound i) ht]; rfl
  | free y => exact bg_free xs as count distinct closed
  | const c us => rw [bg_close_const, bg_open_fixed as (.const c us) ht]; rfl
  | sort u => rw [bg_close_sort, bg_open_fixed as (.sort u) ht]; rfl
  | app f a ihf iha => rw [bg_close_app, bg_open_app, Term.substMany, ihf ht.1, iha ht.2]
  | pi A B ihA ihB => rw [bg_close_pi, bg_open_pi, Term.substMany, ihA ht.1, ihB ht.2]
  | lam A b ihA ihb => rw [bg_close_lam, bg_open_lam, Term.substMany, ihA ht.1, ihb ht.2]
  | letE A a b ihA iha ihb => rw [bg_close_let, bg_open_let, Term.substMany, ihA ht.1, iha ht.2.1, ihb ht.2.2]
private def bg_closeDomains (x : Name) : Nat → List Term → List Term
  | _, [] => []
  | n, A :: As => Term.close x n A :: bg_closeDomains x (n+1) As
private def bg_openDomains (a : Term) : Nat → List Term → List Term
  | _, [] => []
  | n, A :: As => Term.openAt a n A :: bg_openDomains a (n+1) As
private theorem bg_closeDomains_length (x : Name) (As : List Term) :
    (bg_closeDomains x n As).length = As.length := by
  induction As generalizing n with
  | nil => rfl
  | cons A As ih => simp [bg_closeDomains, ih]
private theorem bg_openDomains_length (a : Term) (As : List Term) :
    (bg_openDomains a n As).length = As.length := by
  induction As generalizing n with
  | nil => rfl
  | cons A As ih => simp [bg_openDomains, ih]
private theorem bg_close_lambdas (As : List Term) :
    Term.close x n (bg_lambdas As G) =
      bg_lambdas (bg_closeDomains x n As) (Term.close x (n + As.length) G) := by
  induction As generalizing n with
  | nil => rfl
  | cons A As ih =>
    simp only [bg_lambdas, Term.close, bg_closeDomains, ih]
    simp [Nat.add_left_comm, Nat.add_comm]
private theorem bg_open_lambdas (As : List Term) :
    Term.openAt a n (bg_lambdas As G) =
      bg_lambdas (bg_openDomains a n As) (Term.openAt a (n + As.length) G) := by
  induction As generalizing n with
  | nil => rfl
  | cons A As ih =>
    simp only [bg_lambdas, Term.openAt, bg_openDomains, ih]
    simp [Nat.add_left_comm, Nat.add_comm]

private theorem bg_lambda_decomposition (Δ : Telescope)
    (noDefinitions : ∀ d ∈ Δ, d.value = none) :
    ∃ As, As.length = Δ.length ∧
      Δ.lambda G = bg_lambdas As (bg_close Δ.names 0 G) := by
  induction Δ with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d Δ ih =>
    have hd := noDefinitions d (by simp)
    obtain ⟨As, hlen, heq⟩ := ih (fun e he => noDefinitions e (by simp [he]))
    refine ⟨d.type :: bg_closeDomains d.name 0 As, ?_, ?_⟩
    · simp [bg_closeDomains_length, hlen]
    · simp [Telescope.lambda, hd, Term.lambda, heq, bg_close_lambdas,
        bg_lambdas, bg_close, Telescope.names, hlen]

private theorem bg_context_fill (C : TermContext) (ss : List Term) :
    (ss.foldl TermContext.appLeft C).fill t = Term.apps (C.fill t) ss := by
  induction ss generalizing C with
  | nil => rfl
  | cons a ss ih => exact ih (.appLeft C a)
private theorem bg_context_binders (C : TermContext) (ss : List Term) :
    (ss.foldl TermContext.appLeft C).binders = C.binders := by
  induction ss generalizing C with
  | nil => rfl
  | cons a ss ih => exact ih (.appLeft C a)
private theorem bg_equal_apps {H : Host} (ss : List Term)
    (typed : H.typing Sg U Γ (Term.apps f ss) A) (eq : H.equal Sg U Γ f g) :
    H.equal Sg U Γ (Term.apps f ss) (Term.apps g ss) := by
  have ht : H.typing Sg U Γ ((ss.foldl TermContext.appLeft .hole).fill f) A := by
    simpa only [bg_context_fill, TermContext.fill] using typed
  have he : H.equal Sg U (Γ ++ (ss.foldl TermContext.appLeft .hole).binders) f g := by
    simpa only [bg_context_binders, TermContext.binders, List.append_nil] using eq
  simpa only [bg_context_fill, TermContext.fill] using H.H4_congr ht he

private theorem bg_raw_beta {H : Host} {Sg : Signature} {Γ : Telescope}
    (As : List Term) (G : Term) (ss : List Term) (count : ss.length = As.length)
    (prefixes : ∀ i, i ≤ ss.length → ∃ A,
      H.typing Sg U Γ (Term.apps (bg_lambdas As G) (ss.take i)) A) :
    H.equal Sg U Γ (Term.apps (bg_lambdas As G) ss) (bg_open ss 0 G) := by
  cases As with
  | nil =>
    have hs : ss = [] := List.eq_nil_of_length_eq_zero count
    subst ss
    obtain ⟨A, ht⟩ := prefixes 0 (by omega)
    simpa [Term.apps, bg_lambdas, bg_open] using H.H4_refl ht
  | cons T As =>
    cases ss with
    | nil => simp at count
    | cons a ss =>
      have hc : ss.length = As.length := by simpa using count
      obtain ⟨A, hfirst⟩ := prefixes 1 (by simp)
      have hfirst' : H.typing Sg U Γ (.app (.lam T (bg_lambdas As G)) a) A := by
        simpa [bg_lambdas, Term.apps] using hfirst
      have hbeta : H.equal Sg U Γ (.app (.lam T (bg_lambdas As G)) a)
          (bg_lambdas (bg_openDomains a 0 As) (Term.openAt a As.length G)) := by
        simpa only [bg_open_lambdas, Nat.zero_add] using H.H4_beta hfirst'
      have hc' : ss.length = (bg_openDomains a 0 As).length := by
        simpa [bg_openDomains_length] using hc
      have hp' : ∀ i, i ≤ ss.length → ∃ A,
          H.typing Sg U Γ
            (Term.apps (bg_lambdas (bg_openDomains a 0 As) (Term.openAt a As.length G))
              (ss.take i)) A := by
        intro i hi
        obtain ⟨A, ht⟩ := prefixes (i+1) (by simp only [List.length_cons]; omega)
        have ht' : H.typing Sg U Γ
            (Term.apps (.app (.lam T (bg_lambdas As G)) a) (ss.take i)) A := by
          simpa [bg_lambdas, Term.apps, List.take_succ_cons] using ht
        exact ⟨A, H.H4b ht' (bg_equal_apps (ss.take i) ht' hbeta)⟩
      have hrec := bg_raw_beta (bg_openDomains a 0 As) (Term.openAt a As.length G) ss hc' hp'
      obtain ⟨A, hfull⟩ := prefixes (ss.length+1) (by simp)
      have ht : H.typing Sg U Γ
          (Term.apps (.app (.lam T (bg_lambdas As G)) a) ss) A := by
        simpa [bg_lambdas, Term.apps] using hfull
      have he := H.H4_trans (bg_equal_apps ss ht hbeta) hrec
      simpa [bg_lambdas, Term.apps, bg_open, hc] using he
termination_by As.length
decreasing_by simp_all [bg_openDomains_length]

private theorem bg_apps_closed (f : Term) (as : List Term)
    (h : (Term.apps f as).locallyClosedAt 0) :
    f.locallyClosedAt 0 ∧ ∀ a ∈ as, a.locallyClosedAt 0 := by
  induction as generalizing f with
  | nil => exact ⟨h, by simp⟩
  | cons a as ih =>
    obtain ⟨hf, ht⟩ := ih (.app f a) h
    exact ⟨hf.1, fun b hb => by
      rcases List.mem_cons.mp hb with he | hb
      · exact he ▸ hf.2
      · exact ht b hb⟩

theorem B {H : Host} {Sg : Signature} {Γ Δ : Telescope} {G : Term}
    (body : G.locallyClosedAt 0) (distinct : Δ.names.Nodup)
    (noDefinitions : ∀ d ∈ Δ, d.value = none) (count : ss.length = Δ.length)
    (prefixes : ∀ i, i ≤ ss.length → ∃ A,
      H.typing Sg U Γ (Term.apps (Δ.lambda G) (ss.take i)) A) :
    H.equal Sg U Γ (Term.apps (Δ.lambda G) ss)
      (Term.substMany (Δ.names.zip ss) G) ∧
    ∀ A, H.typing Sg U Γ (Term.apps (Δ.lambda G) ss) A →
      H.typing Sg U Γ (Term.substMany (Δ.names.zip ss) G) A := by
  obtain ⟨As, hlen, hdecomp⟩ := bg_lambda_decomposition (G := G) Δ noDefinitions
  obtain ⟨A, hfull⟩ := prefixes ss.length (by omega)
  have hfull' : H.typing Sg U Γ (Term.apps (Δ.lambda G) ss) A := by simpa using hfull
  have hclosed : ∀ a ∈ ss, a.locallyClosedAt 0 := (bg_apps_closed _ _ (H.H1_bound hfull').1).2
  have hp : ∀ i, i ≤ ss.length → ∃ A,
      H.typing Sg U Γ (Term.apps (bg_lambdas As (bg_close Δ.names 0 G)) (ss.take i)) A := by
    simpa only [hdecomp] using prefixes
  have he := bg_raw_beta As (bg_close Δ.names 0 G) ss (count.trans hlen.symm) hp
  rw [bg_cancel Δ.names ss G (by simpa [Telescope.names] using count) distinct hclosed body] at he
  rw [← hdecomp] at he
  exact ⟨he, fun _ ht => H.H4b ht he⟩

private theorem many_nil (t : Term) : Term.substMany [] t = t := by
  induction t <;> simp_all [Term.substMany]

private theorem lookup_mem {σ : List (Name × Term)} (h : σ.lookup x = some a) : (x,a) ∈ σ := by
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem many_lc (t : Term) (ht : t.locallyClosedAt n)
    (hs : ∀ p ∈ σ, p.2.locallyClosedAt 0) : (Term.substMany σ t).locallyClosedAt n := by
  induction t generalizing n with
  | bound i => exact ht
  | free x =>
    simp only [Term.substMany]
    cases h : σ.lookup x with
    | none => trivial
    | some a =>
      have hm : (x, a) ∈ σ := (lookup_mem h)
      exact Term.locallyClosedAt_mono a (hs _ hm) (Nat.zero_le n)
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | pi A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | lam A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA ht.1, iha ht.2.1, ihb ht.2.2⟩

private theorem many_close (t : Term)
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
        simpa using (Term.close_of_absent a (fresh _ (lookup_mem h))).symm
  | app f a ihf iha => simp only [Term.close, Term.substMany, ihf, iha]
  | pi A B ihA ihB => simp only [Term.close, Term.substMany, ihA, ihB]
  | lam A B ihA ihB => simp only [Term.close, Term.substMany, ihA, ihB]
  | letE A a b ihA iha ihb => simp only [Term.close, Term.substMany, ihA, iha, ihb]

private theorem many_extend (t : Term) (fresh : ∀ p ∈ σ, ¬ p.2.occurs x) :
    Term.subst x a (Term.substMany σ t) = Term.substMany (σ ++ [(x, a)]) t := by
  induction t with
  | bound | const | sort => rfl
  | free y =>
    simp only [Term.substMany, List.lookup_append]
    cases h : σ.lookup y with
    | some b =>
      simpa only [Option.some_or, Option.getD_some] using
        Term.subst_of_absent b (fresh _ (lookup_mem h))
    | none =>
      simp only [Option.none_or, Option.getD_none]
      by_cases hy : y = x
      · subst y; simp [Term.subst]
      · have hb : (y == x) = false := by
          cases hbe : y == x
          · rfl
          · exact False.elim (hy (eq_of_beq hbe))
        simp [Term.subst, List.lookup_cons, hy, hb]
  | app f b ihf ihb => simp only [Term.substMany, Term.subst, ihf, ihb]
  | pi A B ihA ihB => simp only [Term.substMany, Term.subst, ihA, ihB]
  | lam A B ihA ihB => simp only [Term.substMany, Term.subst, ihA, ihB]
  | letE A v b ihA ihv ihb => simp only [Term.substMany, Term.subst, ihA, ihv, ihb]

private theorem pi_closed (Δ : Telescope) (hG : G.locallyClosedAt 0)
    (hΔ : ∀ d ∈ Δ, d.type.locallyClosedAt 0 ∧
      ∀ a, d.value = some a → a.locallyClosedAt 0) :
    (Telescope.pi Δ G).locallyClosedAt 0 := by
  induction Δ with
  | nil => exact hG
  | cons d Δ ih =>
    have hd := hΔ d (by simp)
    have htail := ih (fun d hd => hΔ d (by simp [hd]))
    cases d with
    | mk x A value mark =>
      cases value with
      | none => exact ⟨hd.1, lc_close _ htail⟩
      | some a => exact ⟨hd.1, hd.2 a rfl, lc_close _ htail⟩

private theorem pi_lc (Δ : Telescope) (hg : G.locallyClosedAt 0) (named : Named Δ) :
    (Δ.pi G).locallyClosedAt 0 :=
  pi_closed Δ hg (fun d hd => ⟨(named d hd).1, (named d hd).2.1⟩)

/-- Iterate an accumulated simultaneous substitution without substituting
inside earlier replacement values. -/
private theorem instantiate_aux {H : Host} {Δ : Telescope} {σ : List (Name × Term)}
    {ss : List Term} {f G : Term}
    (named : ∀ d ∈ Δ, d.type.locallyClosedAt 0 ∧ ∀ a, d.value = some a → a.locallyClosedAt 0) (body : G.locallyClosedAt 0) (distinct : Δ.names.Nodup)
    (keys : ∀ p ∈ σ, p.1 ∉ Δ.names)
    (closed : ∀ p ∈ σ, p.2.locallyClosedAt 0)
    (freshOld : ∀ p ∈ σ, ∀ x ∈ Δ.names, ¬ p.2.occurs x)
    (freshNew : ∀ i, i < ss.length → ∀ x ∈ Δ.names.drop (i+1), ¬ ss[i]!.occurs x)
    (count : ss.length = Δ.length)
    (values : ∀ i (_hi : i < Δ.length),
      H.typing Sg U Γ ss[i]! (Term.substMany (σ ++ (Δ.names.take i).zip (ss.take i)) Δ[i]!.type) ∧
      ∀ a, Δ[i]!.value = some a → H.equal Sg U Γ ss[i]!
        (Term.substMany (σ ++ (Δ.names.take i).zip (ss.take i)) a))
    (typed : H.typing Sg U Γ f (Term.substMany σ (Δ.pi G))) :
    H.typing Sg U Γ (Term.apps f (actuals Δ ss))
      (Term.substMany (σ ++ Δ.names.zip ss) G) := by
  induction Δ generalizing σ ss f with
  | nil =>
    have hs : ss = [] := List.eq_nil_of_length_eq_zero count
    subst ss
    simpa [actuals, Term.apps, Telescope.pi] using typed
  | cons d ds ih =>
    cases ss with
    | nil => simp at count
    | cons a ass =>
      have hlen : ass.length = ds.length := by simpa using count
      have hname : d.name ∉ Telescope.names ds := (List.nodup_cons.mp distinct).1
      have hnodup : (Telescope.names ds).Nodup := (List.nodup_cons.mp distinct).2
      have hnamed : ∀ d ∈ ds, d.type.locallyClosedAt 0 ∧ ∀ a, d.value = some a → a.locallyClosedAt 0 := fun d hd => named d (List.mem_cons_of_mem _ hd)
      have htail := pi_closed ds body hnamed
      have key : σ.lookup d.name = none := by
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        have hne : d.name ≠ p.1 := fun heq => keys p hp (by simp [Telescope.names, heq])
        simpa using hne
      have hfo : ∀ p ∈ σ, ¬ p.2.occurs d.name :=
        fun p hp => freshOld p hp d.name (by simp [Telescope.names])
      have hval := values 0 (by simp)
      have ha : H.typing Sg U Γ a (Term.substMany σ d.type) := by
        simpa [Telescope.names] using hval.1
      have hc : a.locallyClosedAt 0 := (H.H1_bound ha).1
      have htype : H.typing Sg U Γ (match d.value with
          | none => .app f a | some _ => f)
          (Term.substMany (σ ++ [(d.name,a)]) (Telescope.pi ds G)) := by
        cases hv : d.value with
        | none =>
          have ht : H.typing Sg U Γ f (.pi (Term.substMany σ d.type)
              (Term.close d.name 0 (Term.substMany σ (Telescope.pi ds G)))) := by
            simpa [Telescope.pi, hv, Term.all, Term.substMany, many_close _ key hfo] using typed
          have happ := H.P0_app ht ha
          simpa only [open_close_subst _ (many_lc _ htail closed), many_extend _ hfo] using happ
        | some v =>
          have ht : H.typing Sg U Γ f (.letE (Term.substMany σ d.type)
              (Term.substMany σ v) (Term.close d.name 0 (Term.substMany σ (Telescope.pi ds G)))) := by
            simpa [Telescope.pi, hv, Term.lets, Term.substMany, many_close _ key hfo] using typed
          obtain ⟨u, hT⟩ := (H.X1 ht).2
          have hz := H.H4_let hT
          have hav : H.equal Sg U Γ a (Term.substMany σ v) := by
            simpa [Telescope.names] using hval.2 v hv
          have hr := H.X5 hT ha hav
          have ht' := H.H4a ht (H.H4_trans hz hr)
          simpa only [open_close_subst _ (many_lc _ htail closed), many_extend _ hfo] using ht'
      have hkeys : ∀ p ∈ σ ++ [(d.name,a)], p.1 ∉ Telescope.names ds := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact fun h => keys p hp (List.mem_cons_of_mem _ h)
        · have he : p = (d.name,a) := by simpa using hp
          subst p; exact hname
      have hclosed : ∀ p ∈ σ ++ [(d.name,a)], p.2.locallyClosedAt 0 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact closed p hp
        · have he : p = (d.name,a) := by simpa using hp
          subst p; exact hc
      have hfreshOld : ∀ p ∈ σ ++ [(d.name,a)], ∀ x ∈ Telescope.names ds, ¬ p.2.occurs x := by
        intro p hp x hx
        rcases List.mem_append.mp hp with hp | hp
        · exact freshOld p hp x (List.mem_cons_of_mem _ hx)
        · have he : p = (d.name,a) := by simpa using hp
          subst p; exact freshNew 0 (by simp) x (by simpa [Telescope.names] using hx)
      have hfreshNew : ∀ i, i < ass.length → ∀ x ∈ (Telescope.names ds).drop (i+1), ¬ ass[i]!.occurs x := by
        intro i hi x hx
        simpa [Telescope.names] using freshNew (i+1) (by simpa using Nat.succ_lt_succ hi) x (by simpa [Telescope.names] using hx)
      have hvalues : ∀ i (_hi : i < ds.length),
          H.typing Sg U Γ ass[i]!
            (Term.substMany ((σ ++ [(d.name,a)]) ++ ((Telescope.names ds).take i).zip (ass.take i)) ds[i]!.type) ∧
          ∀ v, ds[i]!.value = some v → H.equal Sg U Γ ass[i]!
            (Term.substMany ((σ ++ [(d.name,a)]) ++ ((Telescope.names ds).take i).zip (ass.take i)) v) := by
        intro i hi
        simpa [Telescope.names, List.take_succ_cons, List.zip_cons_cons, List.append_assoc] using values (i+1) (by simpa using Nat.succ_lt_succ hi)
      have hrec := ih hnamed hnodup hkeys hclosed hfreshOld hfreshNew hlen hvalues htype
      cases hv : d.value <;>
        simpa [actuals, Telescope.names, List.zip_cons_cons, List.filterMap_cons, Term.apps,
          List.foldl_cons, List.append_assoc, hv] using hrec

/-- Substitution does not repair a dangling bound index in a named annotation. -/
private theorem lc_of_many (t : Term) (ht : (Term.substMany σ t).locallyClosedAt n) :
    t.locallyClosedAt n := by
  induction t generalizing n with
  | bound i => exact ht
  | free | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | pi A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | lam A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | letE A v b ihA ihv ihb => exact ⟨ihA ht.1, ihv ht.2.1, ihb ht.2.2⟩

theorem T_plus {H : Host} {Sg : Signature} {Γ Δ : Telescope} {f G : Term}
    (body : G.locallyClosedAt 0)
    (distinct : Δ.names.Nodup) (_apart : DisjointNames Γ Δ)
    (fresh : ∀ a ∈ ss, ∀ x ∈ Δ.names, ¬ a.occurs x)
    (typed : H.typing Sg U Γ f (Δ.pi G)) (values : Instantiates H Sg U Γ Δ ss) :
    H.typing Sg U Γ (Term.apps f (actuals Δ ss))
      (Term.substMany (Δ.names.zip ss) G) := by
  have annotations : ∀ d ∈ Δ, d.type.locallyClosedAt 0 ∧ ∀ a, d.value = some a → a.locallyClosedAt 0 := by
    intro d hd
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hd
    have hid : Δ[i]! = d := by simpa only [getElem!_pos Δ i hi] using he
    have hv := values.2 i hi
    rw [hid] at hv
    refine ⟨lc_of_many d.type (H.H1_bound hv.1).2, ?_⟩
    intro a ha
    obtain ⟨A, _, hright⟩ := H.equal_typed (hv.2 a ha)
    exact lc_of_many a (H.H1_bound hright).1
  apply instantiate_aux (σ := []) annotations body distinct
  · simp
  · simp
  · simp
  · intro i hi x hx
    exact fresh ss[i]! (by simpa only [getElem!_pos ss i hi] using List.getElem_mem hi) x (List.mem_of_mem_drop hx)
  · exact values.1
  · simpa using values.2
  · simpa only [many_nil] using typed

private theorem many_identity (t : Term) (identity : ∀ p ∈ σ, p.2 = .free p.1) :
    Term.substMany σ t = t := by
  induction t with
  | bound | const | sort => rfl
  | free x =>
    simp only [Term.substMany]
    cases h : σ.lookup x with
    | none => rfl
    | some a => exact identity _ (lookup_mem h)
  | app f a ihf iha => simp only [Term.substMany, ihf, iha]
  | pi A B ihA ihB => simp only [Term.substMany, ihA, ihB]
  | lam A B ihA ihB => simp only [Term.substMany, ihA, ihB]
  | letE A v b ihA ihv ihb => simp only [Term.substMany, ihA, ihv, ihb]

private theorem identity_zip (ns : List Name) :
    ∀ p ∈ ns.zip (ns.map Term.free), p.2 = .free p.1 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    intro p hp
    rcases (show p = (n, .free n) ∨ p ∈ ns.zip (ns.map Term.free) from by simpa using hp) with rfl | hp
    · rfl
    · exact ih p hp

private theorem identity_future (ns : List Name) (distinct : ns.Nodup) :
    ∀ i, i < (ns.map Term.free).length → ∀ x ∈ ns.drop (i+1), ¬ (ns.map Term.free)[i]!.occurs x := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    intro i hi x hx
    cases i with
    | zero =>
      simp only [List.drop_succ_cons, List.drop_zero] at hx
      simpa [Term.occurs] using (fun he : n = x => (List.nodup_cons.mp distinct).1 (he ▸ hx))
    | succ i =>
      simpa using ih (List.nodup_cons.mp distinct).2 i (by simpa using hi) x (by simpa using hx)

/-- T in a context containing every telescope entry, regardless of its order. -/
theorem instantiate_entries {H : Host} {Γ Δ : Telescope}
    (wf : H.WF Sg U Γ) (named : Named Δ) (distinct : Δ.names.Nodup)
    (members : ∀ d ∈ Δ, d ∈ Γ)
    (typed : H.typing Sg U Γ f (Δ.pi G)) (body : G.locallyClosedAt 0) :
    H.typing Sg U Γ (Term.apps f Δ.arguments) G := by
  have vals : ∀ i (_hi : i < Δ.length),
      H.typing Sg U Γ (Δ.names.map Term.free)[i]!
        (Term.substMany ((Δ.names.take i).zip ((Δ.names.map Term.free).take i)) Δ[i]!.type) ∧
      ∀ a, Δ[i]!.value = some a → H.equal Sg U Γ (Δ.names.map Term.free)[i]!
        (Term.substMany ((Δ.names.take i).zip ((Δ.names.map Term.free).take i)) a) := by
    intro i hi
    have hm : Δ[i]! ∈ Γ := members _ (by simpa only [getElem!_pos Δ i hi] using List.getElem_mem hi)
    have hid := identity_zip (Δ.names.take i)
    have hi' : i < (Δ.names.map Term.free).length := by simpa [Telescope.names] using hi
    have he : (Δ.names.map Term.free)[i]! = .free Δ[i]!.name := by
      rw [getElem!_pos (Δ.names.map Term.free) i hi', getElem!_pos Δ i hi]
      simp only [Telescope.names, List.getElem_map]
    have htype := H.P0_var wf hm (x := Δ[i]!.name) rfl
    have hlocal := fun a ha => H.H4_local wf hm (x := Δ[i]!.name) rfl (a := a) ha
    constructor
    · simpa only [he, ← List.map_take, many_identity _ hid] using htype
    · intro a ha
      simpa only [he, ← List.map_take, many_identity _ hid] using hlocal a ha
  have ht := instantiate_aux (σ := []) (fun d hd => ⟨(named d hd).1, (named d hd).2.1⟩) body distinct (by simp) (by simp) (by simp)
    (identity_future Δ.names distinct) (by simp [Telescope.names]) (by simpa using vals)
    (by simpa only [many_nil] using typed)
  have hid := identity_zip Δ.names
  have hactual : ∀ (ds : Telescope), actuals ds (ds.names.map Term.free) = ds.arguments := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [actuals, Telescope.names, List.map_cons, List.zip_cons_cons, List.filterMap_cons, Telescope.arguments] at *
      cases h : d.value <;> simp_all
  simpa only [List.nil_append, hactual Δ, many_identity _ hid] using ht

/-- Well-formed telescope entries are named, locally closed annotations. -/
theorem wf_named (H : Host) (wf : H.WF Sg U Γ) : Named Γ := by
  induction wf with
  | nil => simp [Named]
  | @bind Γ x A u mark wf hx hA ih =>
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact ih d hd
    · have he : d = ⟨x,A,none,mark⟩ := by simpa using hd
      subst d
      exact ⟨(H.H1_bound hA).1, by simp, by simp⟩
  | @define Γ x a A wf hx ha ih =>
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact ih d hd
    · have he : d = ⟨x,A,some a,none⟩ := by simpa using hd
      subst d
      exact ⟨(H.H1_bound ha).2, by intro b hb; cases hb; exact (H.H1_bound ha).1, by simp⟩

/-- T: instantiate a sub-telescope with its ambient entries. -/
theorem T (wf : H.WF Sg U Γ) (sub : Δ.Sublist Γ)
    (typed : H.typing Sg U Γ f (Δ.pi G)) (body : G.locallyClosedAt 0) :
    H.typing Sg U Γ (Term.apps f Δ.arguments) G :=
  instantiate_entries wf (fun d hd => wf_named H wf d (sub.subset hd))
    (sub.map Entry.name |>.nodup (wf_names_nodup H wf))
    (fun _ hd => sub.subset hd) typed body

private theorem fresh_of_wf_cons {H : Host} (h : H.WF Sg U (Γ ++ d :: Δ)) : Γ.fresh d.name := by
  have hn : (Γ.names ++ d.name :: Δ.names).Nodup := by
    simpa [Telescope.names] using wf_names_nodup H h
  intro hx
  exact (List.nodup_append.mp hn).2.2 d.name hx d.name (by simp) rfl

/-- Abstract all extension entries; equation marks on assumptions are ignored by host typing. -/
theorem Ab {H : Host} (he : H.typing Sg U (Γ ++ Δ) e G) :
    H.typing Sg U Γ (Telescope.lambda Δ e) (Telescope.pi Δ G) := by
  induction Δ generalizing Γ with
  | nil => simpa [Telescope.lambda, Telescope.pi] using he
  | cons d Δ ih =>
    have hx := fresh_of_wf_cons (H.X1 he).1
    have he₁ : H.typing Sg U (Γ ++ [d]) (Telescope.lambda Δ e) (Telescope.pi Δ G) :=
      ih (Γ := Γ ++ [d]) (by simpa [List.append_assoc] using he)
    cases d with
    | mk x A value mark =>
      cases value with
      | none =>
        have he₂ : H.typing Sg U (Γ.bind x A) (Telescope.lambda Δ e) (Telescope.pi Δ G) :=
          (H.marks_type (by simp [Telescope.bind])).mp he₁
        simpa [Telescope.lambda, Telescope.pi] using H.P0_lam hx he₂
      | some a =>
        have hm : mark = none :=
          (wf_named H (H.X1 he₁).1 ⟨x, A, some a, mark⟩ (by simp)).2.2 (by simp)
        subst hm
        have he₂ : H.typing Sg U (Γ.define x A a) (Telescope.lambda Δ e) (Telescope.pi Δ G) := he₁
        simpa [Telescope.lambda, Telescope.pi] using H.P0_let hx he₂

private theorem open_close_lc (t : Term) (h : t.locallyClosedAt n) :
    Term.openAt (.free x) n (t.close x n) = t := by
  induction t generalizing n with
  | bound i => simp [Term.close, Term.openAt, Nat.ne_of_lt h]
  | free y => by_cases hy : y = x <;> simp [Term.close, Term.openAt, hy]
  | const | sort => rfl
  | app f a ihf iha => simp only [Term.close, Term.openAt, ihf h.1, iha h.2]
  | pi A B ihA ihB => simp only [Term.close, Term.openAt, ihA h.1, ihB h.2]
  | lam A b ihA ihb => simp only [Term.close, Term.openAt, ihA h.1, ihb h.2]
  | letE A a b ihA iha ihb => simp only [Term.close, Term.openAt, ihA h.1, iha h.2.1, ihb h.2.2]

private theorem absent_close (t : Term) : ¬ (t.close x n).occurs x := by
  induction t generalizing n with
  | bound | const | sort => simp [Term.close, Term.occurs]
  | free y => by_cases hy : y = x <;> simp [Term.close, Term.occurs, hy]
  | app f a ihf iha => simp_all [Term.close, Term.occurs]
  | pi A B ihA ihB => simp_all [Term.close, Term.occurs]
  | lam A b ihA ihb => simp_all [Term.close, Term.occurs]
  | letE A a b ihA iha ihb => simp_all [Term.close, Term.occurs]

/-- Opening requires locally closed named entries and an unmarked definition.
These are representation conditions, not host typing premises. -/
private theorem Op_explicit {H : Host} (wf : H.WF Sg U Γ)
    (fresh : DisjointNames Γ Δ) (distinct : (Telescope.names Δ).Nodup)
    (lcG : G.locallyClosedAt 0)
    (lcΔ : ∀ d ∈ Δ, d.type.locallyClosedAt 0 ∧
      ∀ a, d.value = some a → a.locallyClosedAt 0)
    (marks : ∀ d ∈ Δ, d.value ≠ none → d.equationFor = none)
    (hG : H.IsProp Sg U Γ (Telescope.pi Δ G)) :
    H.WF Sg U (Γ ++ Δ) ∧ H.IsProp Sg U (Γ ++ Δ) G := by
  induction Δ generalizing Γ with
  | nil => simpa [Telescope.pi] using And.intro wf hG
  | cons d Δ ih =>
    have hx : Γ.fresh d.name := by
      intro hx
      exact fresh d.name hx (by simp [Telescope.names])
    have hnot : d.name ∉ Telescope.names Δ := (List.nodup_cons.mp distinct).1
    have hdistinct : (Telescope.names Δ).Nodup := (List.nodup_cons.mp distinct).2
    have hfresh : DisjointNames (Γ ++ [d]) Δ := by
      intro x hx hxΔ
      simp only [Telescope.names, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact fresh x hx (List.mem_cons_of_mem d.name hxΔ)
      · exact hnot hxΔ
    have lctail := pi_closed Δ lcG (fun d hd => lcΔ d (by simp [hd]))
    have htailmarks := fun (d : Entry) (hd : d ∈ Δ) => marks d (by simp [hd])
    have htaillc := fun (d : Entry) (hd : d ∈ Δ) => lcΔ d (by simp [hd])
    cases d with
    | mk x A value mark =>
      cases value with
      | none =>
        have hpi : H.typing Sg U Γ (.pi A ((Telescope.pi Δ G).close x 0)) .prop := hG
        have hAx : ¬ A.occurs x :=
          fun h => H.absent_of_fresh hpi hx (Or.inl h)
        obtain ⟨⟨u, hA⟩, _, hB⟩ := H.X2_pi hpi hx hAx (absent_close _)
        have hbody : H.IsProp Sg U (Γ.bind x A) (Telescope.pi Δ G) := by
          simpa only [open_close_lc _ lctail] using hB rfl
        have hbody' : H.IsProp Sg U (Γ ++ [⟨x, A, none, mark⟩]) (Telescope.pi Δ G) :=
          (H.marks_type (by simp [Telescope.bind])).mp hbody
        have wf' : H.WF Sg U (Γ ++ [⟨x, A, none, mark⟩]) := .bind wf hx hA
        simpa [List.append_assoc] using ih wf' hfresh hdistinct htaillc htailmarks hbody'
      | some a =>
        have hlet : H.typing Sg U Γ (.letE A a ((Telescope.pi Δ G).close x 0)) .prop := hG
        obtain ⟨ha, hB⟩ := H.X2_let hlet hx (absent_close _)
        have hm : mark = none := marks ⟨x, A, some a, mark⟩ (List.mem_cons_self) (by simp)
        subst mark
        have hbody : H.IsProp Sg U (Γ.define x A a) (Telescope.pi Δ G) := by
          simpa only [open_close_lc _ lctail] using hB
        have wf' : H.WF Sg U (Γ.define x A a) := .define wf hx ha
        simpa [Telescope.define, List.append_assoc] using
          ih wf' hfresh hdistinct htaillc htailmarks hbody

theorem Op {H : Host} (wf : H.WF Sg U Γ) (named : Named Δ) (body : G.locallyClosedAt 0)
    (distinct : (Telescope.names Δ).Nodup) (apart : DisjointNames Γ Δ)
    (typed : H.IsProp Sg U Γ (Telescope.pi Δ G)) :
    H.WF Sg U (Γ ++ Δ) ∧ H.IsProp Sg U (Γ ++ Δ) G :=
  Op_explicit wf apart distinct body
    (fun d hd => ⟨(named d hd).1, (named d hd).2.1⟩)
    (fun d hd => (named d hd).2.2) typed

/-- Opening a telescope of products at an arbitrary sort. Proposition D
uses this before establishing that the declaration's result is a proposition. -/
theorem Op_type (wf : H.WF Sg U Γ) (named : Named Δ) (body : G.locallyClosedAt 0)
    (noDefinitions : ∀ d ∈ Δ, d.value = none)
    (distinct : Δ.names.Nodup) (apart : DisjointNames Γ Δ)
    (typed : H.IsType Sg U Γ (Δ.pi G)) :
    H.WF Sg U (Γ ++ Δ) ∧ H.IsType Sg U (Γ ++ Δ) G := by
  induction Δ generalizing Γ with
  | nil => simpa [Telescope.pi] using And.intro wf typed
  | cons d ds ih =>
    have hd := noDefinitions d (by simp)
    have hx : Γ.fresh d.name := fun hm => apart _ hm (by simp [Telescope.names])
    have hfresh : DisjointNames (Γ ++ [d]) ds := by
      intro x hm hxds
      rcases (show x ∈ Γ.names ∨ x = d.name from by simpa [Telescope.names] using hm) with hm | rfl
      · exact apart x hm (List.mem_cons_of_mem _ hxds)
      · exact (List.nodup_cons.mp distinct).1 hxds
    have hn : Named ds := fun d hm => named d (List.mem_cons_of_mem _ hm)
    have htail := pi_closed ds body (fun d hm => ⟨(hn d hm).1, (hn d hm).2.1⟩)
    obtain ⟨u, hpi⟩ := typed
    have ht : H.typing Sg U Γ (.pi d.type (Term.close d.name 0 (Telescope.pi ds G))) (.sort u) := by
      simpa [Telescope.pi, hd, Term.all] using hpi
    have ha : ¬ d.type.occurs d.name := fun ho => H.absent_of_fresh ht hx (Or.inl ho)
    obtain ⟨⟨v, hA⟩, ⟨w, hB⟩, _⟩ := H.X2_pi ht hx ha (absent_close _)
    have hB' : H.typing Sg U (Γ ++ [d]) (Telescope.pi ds G) (.sort w) := by
      have hB0 : H.typing Sg U (Γ.bind d.name d.type) (Telescope.pi ds G) (.sort w) := by
        simpa only [open_close_lc _ htail] using hB
      apply (H.marks_type (Γ' := Γ ++ [d]) ?_).mp hB0
      simp [Telescope.bind, Entry.unmark_of_none hd]
    have wf' : H.WF Sg U (Γ ++ [d]) := by
      cases d with
      | mk x A value mark =>
        dsimp at hd
        subst value
        exact .bind wf hx hA
    simpa [List.append_assoc] using ih wf' hn
      (fun d hm => noDefinitions d (List.mem_cons_of_mem _ hm))
      (List.nodup_cons.mp distinct).2 hfresh ⟨w,hB'⟩

variable {H : Host} {Sg : Signature} {Γ Δ : Telescope}

private theorem erase_marks_insert {pre post : Telescope} {d : Entry} (hd : d.value = none) :
    (pre ++ d :: post).map Entry.unmark =
    (pre.bind d.name d.type ++ post).map Entry.unmark := by
  rcases d with ⟨x, A, value, mark⟩
  dsimp at hd
  subst value
  simp [Telescope.bind, List.map_append, List.append_assoc]

private theorem remove_type {pre post : Telescope} {d : Entry} {t T : Term}
    (hd : d.value = none) (ht : H.typing Sg U (pre ++ d :: post) t T)
    (hleft : ¬ t.occurs d.name) (hright : ¬ T.occurs d.name)
    (hsuffix : ∀ e ∈ post, ¬ Telescope.mentions e d.name) :
    H.typing Sg U (pre ++ post) t T := by
  have ht' : H.typing Sg U (pre.bind d.name d.type ++ post) t T :=
    (H.marks_type (erase_marks_insert hd)).mp ht
  exact H.X3_type ht' hleft hright hsuffix

private theorem erase_wf (wf : H.WF Sg U Γ)
    (nd : ∀ e ∈ Γ, e.value = none) (d : Entry) (hd : d ∈ Γ)
    (unused : ∀ e ∈ Γ, ¬ e.type.occurs d.name) : H.WF Sg U (Γ.erase d) := by
  induction wf with
  | nil => simp at hd
  | @bind Γ x A u mark wf hx hA ih =>
    let e : Entry := ⟨x, A, none, mark⟩
    change H.WF Sg U ((Γ ++ [e]).erase d)
    have nde : ∀ q ∈ Γ, q.value = none := fun q hq => nd q (by simp [hq])
    have un : ∀ q ∈ Γ, ¬ q.type.occurs d.name := fun q hq => unused q (by simp [hq])
    by_cases he : d = e
    · subst d
      have hnot : e ∉ Γ := by
        intro hm
        apply hx
        exact List.mem_map.mpr ⟨e, hm, rfl⟩
      rw [List.erase_append_right _ hnot]
      simpa using wf
    · have hmem : d ∈ Γ := by
        rcases List.mem_append.mp hd with h | h
        · exact h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          exact False.elim (he h)
      have wf' := ih nde hmem un
      obtain ⟨pre, post, _, hsplit, herase⟩ := List.exists_erase_eq hmem
      have ht : H.typing Sg U (Γ.erase d) A (.sort u) := by
        rw [hsplit] at hA
        rw [herase]
        apply remove_type (nde d hmem) hA
        · exact unused e (by simp [e])
        · simp [Term.occurs]
        · intro q hq hm
          rcases hm with hm | ⟨v, hv, hm⟩
          · exact un q (by rw [hsplit]; simp [hq]) hm
          · have hnone := nde q (by rw [hsplit]; simp [hq])
            rw [hnone] at hv
            cases hv
      have fresh : Telescope.fresh (Γ.erase d) x := by
        intro hm
        obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hm
        exact hx (List.mem_map.mpr ⟨q, List.mem_of_mem_erase hq, hqx⟩)
      rw [List.erase_append_left _ hmem]
      exact WellFormed.bind wf' fresh ht
  | @define Γ x a A wf hx ha ih =>
    have impossible := nd ⟨x, A, some a, none⟩ (by simp [Telescope.define])
    cases impossible

private theorem entry_type (wf : H.WF Sg U Γ) (d : Entry) (hd : d ∈ Γ) :
    ∃ u, H.typing Sg U Γ d.type (.sort u) := by
  induction wf with
  | nil => simp at hd
  | @bind Γ x A u mark wf hx hA ih =>
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨v, hv⟩ := ih hd
      exact ⟨v, H.H2_type hv (.bind wf hx hA) (List.sublist_append_left _ _)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst d
      exact ⟨u, H.H2_type hA (.bind wf hx hA) (List.sublist_append_left _ _)⟩
  | @define Γ x a A wf hx ha ih =>
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨v, hv⟩ := ih hd
      exact ⟨v, H.H2_type hv (.define wf hx ha) (List.sublist_append_left _ _)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst d
      obtain ⟨u, hA⟩ := (H.X1 ha).2
      exact ⟨u, H.H2_type hA (.define wf hx ha) (List.sublist_append_left _ _)⟩

private theorem eliminate_identity {base source target : Telescope} {e A : Term}
    (original : H.typing Sg U (base ++ source) e A)
    (nd : ∀ d ∈ source, d.value = none) (wf : H.WF Sg U target)
    (members : ∀ d ∈ source, d ∈ target)
    (typed : H.typing Sg U target (Telescope.lambda source e) (Telescope.pi source A)) :
    H.typing Sg U target e A := by
  induction source generalizing base with
  | nil => exact typed
  | cons d source ih =>
    have hd := nd d (by simp)
    have orig : H.typing Sg U ((base ++ [d]) ++ source) e A := by
      simpa only [List.append_assoc, List.singleton_append] using original
    have hab := Ab orig
    have lc := H.H1_bound hab
    have var := H.P0_var wf (members d (by simp)) rfl
    have applied := H.P0_app (by simpa only [Telescope.lambda, Telescope.pi, Term.all, hd] using typed) var
    have applied' : H.typing Sg U target
        (.app (Term.lambda d.name d.type (Telescope.lambda source e)) (.free d.name))
        (Telescope.pi source A) := by
      simpa only [Term.all, open_close_lc _ lc.2] using applied
    have beta : H.equal Sg U target
        (.app (Term.lambda d.name d.type (Telescope.lambda source e)) (.free d.name))
        (Telescope.lambda source e) := by
      simpa only [Term.lambda, open_close_lc _ lc.1] using H.H4_beta applied'
    have next := H.H4b applied' beta
    exact ih orig (fun d hd => nd d (by simp [hd]))
      (fun d hd => members d (by simp [hd])) next

private theorem type_transport {source target : Telescope} {e A : Term}
    (_wf : H.WF Sg U source) (wf' : H.WF Sg U target)
    (nd : ∀ d ∈ source, d.value = none) (perm : source.Perm target)
    (typed : H.typing Sg U source e A) : H.typing Sg U target e A := by
  have hab : H.typing Sg U [] (Telescope.lambda source e) (Telescope.pi source A) :=
    Ab (Γ := []) (by simpa using typed)
  have hweak := H.H2_type hab wf' (List.nil_sublist target)
  exact eliminate_identity (base := []) (by simpa using typed) nd wf'
    (fun d hd => perm.mem_iff.mp hd) hweak

private theorem abstract_equal {base source : Telescope} {e f A : Term}
    (typed : H.typing Sg U (base ++ source) e A)
    (eq : H.equal Sg U (base ++ source) e f)
    (nd : ∀ d ∈ source, d.value = none) :
    H.equal Sg U base (Telescope.lambda source e) (Telescope.lambda source f) := by
  induction source generalizing base with
  | nil => simpa only [List.append_nil, Telescope.lambda] using eq
  | cons d source ih =>
    have hd := nd d (by simp)
    have ht : H.typing Sg U ((base ++ [d]) ++ source) e A := by
      simpa only [List.append_assoc, List.singleton_append] using typed
    have he : H.equal Sg U ((base ++ [d]) ++ source) e f := by
      simpa only [List.append_assoc, List.singleton_append] using eq
    have heq := ih ht he (fun d hd => nd d (by simp [hd]))
    have unmarked : H.equal Sg U (base.bind d.name d.type)
        (Telescope.lambda source e) (Telescope.lambda source f) :=
      (H.marks_equal (by simpa only [List.append_nil] using
        erase_marks_insert (pre := base) (post := []) hd)).mp heq
    have hl : H.typing Sg U base
        (Term.lambda d.name d.type (Telescope.lambda source e))
        (Telescope.pi (d :: source) A) := by
      simpa only [Telescope.lambda, hd] using Ab typed
    have hc := H.H4_congr (C := .lamBody d.name d.type .hole) hl
      (by simpa only [TermContext.binders, List.append_nil, Telescope.bind] using unmarked)
    simpa only [TermContext.fill, Telescope.lambda, hd] using hc

private theorem eliminate_identity_equal {base source target : Telescope} {e f A : Term}
    (original : H.typing Sg U (base ++ source) e A)
    (originalEq : H.equal Sg U (base ++ source) e f)
    (nd : ∀ d ∈ source, d.value = none) (wf : H.WF Sg U target)
    (members : ∀ d ∈ source, d ∈ target)
    (typed : H.typing Sg U target (Telescope.lambda source e) (Telescope.pi source A))
    (eq : H.equal Sg U target (Telescope.lambda source e) (Telescope.lambda source f)) :
    H.equal Sg U target e f := by
  induction source generalizing base with
  | nil => exact eq
  | cons d source ih =>
    have hd := nd d (by simp)
    have orig : H.typing Sg U ((base ++ [d]) ++ source) e A := by
      simpa only [List.append_assoc, List.singleton_append] using original
    have origEq : H.equal Sg U ((base ++ [d]) ++ source) e f := by
      simpa only [List.append_assoc, List.singleton_append] using originalEq
    have lc := H.H1_bound (Ab orig)
    have lcF := (H.H1_bound (Ab (H.H4b orig origEq))).1
    have var := H.P0_var wf (members d (by simp)) rfl
    have applied := H.P0_app (by
      simpa only [Telescope.lambda, Telescope.pi, Term.all, hd] using typed) var
    have applied' : H.typing Sg U target
        (.app (Term.lambda d.name d.type (Telescope.lambda source e)) (.free d.name))
        (Telescope.pi source A) := by
      simpa only [Term.all, open_close_lc _ lc.2] using applied
    have eq' : H.equal Sg U target
        (Term.lambda d.name d.type (Telescope.lambda source e))
        (Term.lambda d.name d.type (Telescope.lambda source f)) := by
      simpa only [Telescope.lambda, hd] using eq
    have appEq := H.H4_congr (C := .appLeft .hole (.free d.name)) applied'
      (by simpa only [TermContext.binders, List.append_nil, Term.lambda] using eq')
    have beta : H.equal Sg U target
        (.app (Term.lambda d.name d.type (Telescope.lambda source e)) (.free d.name))
        (Telescope.lambda source e) := by
      simpa only [Term.lambda, open_close_lc _ lc.1] using H.H4_beta applied'
    have rightTyped := H.H4b applied' appEq
    have betaF : H.equal Sg U target
        (.app (Term.lambda d.name d.type (Telescope.lambda source f)) (.free d.name))
        (Telescope.lambda source f) := by
      simpa only [TermContext.fill, Term.lambda, open_close_lc _ lcF] using H.H4_beta rightTyped
    have next := H.H4b applied' beta
    have nextEq := H.H4_trans (H.H4_symm beta) (H.H4_trans appEq betaF)
    exact ih orig origEq (fun d hd => nd d (by simp [hd]))
      (fun d hd => members d (by simp [hd])) next nextEq

private theorem equal_transport {source target : Telescope} {e f : Term}
    (_wf : H.WF Sg U source) (wf' : H.WF Sg U target)
    (nd : ∀ d ∈ source, d.value = none) (perm : source.Perm target)
    (eq : H.equal Sg U source e f) : H.equal Sg U target e f := by
  obtain ⟨A, typed, _⟩ := H.equal_typed eq
  have hab : H.typing Sg U [] (Telescope.lambda source e) (Telescope.pi source A) :=
    Ab (Γ := []) (by simpa using typed)
  have heq : H.equal Sg U [] (Telescope.lambda source e) (Telescope.lambda source f) :=
    abstract_equal (base := []) (by simpa using typed) (by simpa using eq) nd
  exact eliminate_identity_equal (base := []) (by simpa using typed) (by simpa using eq)
    nd wf' (fun d hd => perm.mem_iff.mp hd)
    (H.H2_type hab wf' (List.nil_sublist target))
    (H.H2_equal heq wf' (List.nil_sublist target))

private theorem permutation_wf
    (wf : H.WF Sg U Γ) (nd : ∀ e ∈ Γ, e.value = none) (perm : Γ.Perm Δ)
    (ordered : ∀ (pre : Telescope) d post, Δ = pre ++ d :: post →
      ∀ x, d.type.occurs x → x ∈ pre.names) : H.WF Sg U Δ := by
  suffices main : ∀ n (source target : Telescope), target.length = n →
      H.WF Sg U source → (∀ e ∈ source, e.value = none) → source.Perm target →
      (∀ (pre : Telescope) d post, target = pre ++ d :: post →
        ∀ x, d.type.occurs x → x ∈ pre.names) → H.WF Sg U target by
    exact main Δ.length Γ Δ rfl wf nd perm ordered
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro source target hlen wf nd perm ordered
    rcases List.eq_nil_or_concat target with ht | ⟨targetPre, d, ht⟩
    · subst target
      exact .nil
    · rw [List.concat_eq_append] at ht
      subst target
      have hnod : (Telescope.names targetPre ++ [d.name]).Nodup := by
        simpa only [Telescope.names, List.map_append, List.map_cons, List.map_nil] using
          (perm.map Entry.name).nodup_iff.mp (wf_names_nodup H wf)
      have hname : d.name ∉ Telescope.names targetPre := by
        intro hm
        exact (List.nodup_append.mp hnod).2.2 d.name hm d.name (by simp) rfl
      have hd : d ∈ source := perm.mem_iff.mpr (by simp)
      have unused : ∀ q ∈ source, ¬ q.type.occurs d.name := by
        intro q hq ho
        rcases List.mem_append.mp (perm.mem_iff.mp hq) with hq | hq
        · obtain ⟨pre, post, heq⟩ := List.mem_iff_append.mp hq
          have hsplit : targetPre ++ [d] = pre ++ q :: (post ++ [d]) := by
            simp [heq, List.append_assoc]
          have hp := ordered pre q (post ++ [d]) hsplit d.name ho
          apply hname
          rw [heq]
          simpa only [Telescope.names, List.map_append] using
            (List.mem_append_left (Telescope.names (q :: post)) hp)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst q
          exact hname (ordered targetPre d [] rfl d.name ho)
      have wf' := erase_wf wf nd d hd unused
      have hnot : d ∉ targetPre := by
        intro hm
        exact hname (List.mem_map.mpr ⟨d, hm, rfl⟩)
      have hper : (source.erase d).Perm targetPre := by
        simpa only [List.erase_append_right _ hnot, List.erase_cons_head,
          List.append_nil] using perm.erase d
      have nd' : ∀ e ∈ source.erase d, e.value = none :=
        fun e he => nd e (List.mem_of_mem_erase he)
      have ho' : ∀ (pre : Telescope) e post, targetPre = pre ++ e :: post →
          ∀ x, e.type.occurs x → x ∈ pre.names := by
        intro pre e post heq x hx
        apply ordered pre e (post ++ [d])
        · simp [heq, List.append_assoc]
        · exact hx
      have hsmall : targetPre.length < n := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have wfp := ih targetPre.length hsmall (source.erase d) targetPre rfl wf' nd' hper ho'
      obtain ⟨u, hA⟩ := entry_type wf d hd
      obtain ⟨pre, post, _, hsplit, herase⟩ := List.exists_erase_eq hd
      have hA' : H.typing Sg U (source.erase d) d.type (.sort u) := by
        rw [hsplit] at hA
        rw [herase]
        apply remove_type (nd d hd) hA (unused d hd)
        · simp [Term.occurs]
        · intro q hq hm
          have hqm : q ∈ source := by rw [hsplit]; simp [hq]
          rcases hm with hm | ⟨v, hv, hm⟩
          · exact unused q hqm hm
          · rw [nd q hqm] at hv
            cases hv
      have hp := type_transport wf' wfp nd' hper hA'
      have hdval := nd d hd
      rcases d with ⟨x, A, value, mark⟩
      dsimp at hdval
      subst value
      exact WellFormed.bind wfp hname hp

/-- Dependency-respecting permutations preserve context formation and both
host judgments. Definitions are excluded exactly as in the appendix's Pm. -/
theorem Pm (wf : H.WF Sg U Γ) (noDefinitions : ∀ d ∈ Γ, d.value = none)
    (perm : Γ.Perm Δ)
    (ordered : ∀ (pre : Telescope) d post, Δ = pre ++ d :: post →
      ∀ x, d.type.occurs x → x ∈ pre.names) :
    H.WF Sg U Δ ∧
    (∀ a A, H.typing Sg U Γ a A → H.typing Sg U Δ a A) ∧
    (∀ a b, H.equal Sg U Γ a b → H.equal Sg U Δ a b) := by
  have wf' := permutation_wf wf noDefinitions perm ordered
  exact ⟨wf', fun _ _ typed => type_transport wf wf' noDefinitions perm typed,
    fun _ _ eq => equal_transport wf wf' noDefinitions perm eq⟩

/-- Shape clauses preceding D0--D2. The converse does not assume D0--D2. -/
def DeclarationShape (E : Eliminator) : Prop :=
  E.binders.names.Nodup ∧ (∀ e ∈ E.binders, e.value = none) ∧
  E.entries .motive = [⟨E.motiveName, E.targets.pi .prop, none, none⟩] ∧
  E.targets = (List.range E.targets.length).flatMap (fun i => E.entries (.target i)) ∧
  E.codomain = Term.apps (.free E.motiveName) E.targets.arguments ∧
  (∀ i, (E.entries (.minor i)).length = if i < E.caseNames.length then 1 else 0) ∧
  (∀ i, (E.entries (.target i)).length = if i < E.targets.length then 1 else 0) ∧
  (E.entries .side).length ≤ 1 ∧
  E.displayed = E.indices .parameter ++ E.indices .motive ++
    ((List.range E.caseNames.length).flatMap fun i => E.indices (.minor i)) ++
    ((List.range E.targets.length).flatMap fun i => E.indices (.target i)) ++ E.indices .side

def DeclarationConditions (E : Eliminator) : Prop :=
  (∀ e ∈ E.entries .parameter, ∀ x ∈ E.binders.names,
    e.type.occurs x → x ∈ (E.entries .parameter).names) ∧
  (∀ p ∈ E.binders.zip E.roles, p.2 = .motive ∨ (∃ i, p.2 = .minor i) →
    ∀ x ∈ E.targets.names ++ (E.entries .side).names, ¬ p.1.type.occurs x) ∧
  (∀ i j, i < E.binders.length → j < E.binders.length → i < j →
    (∃ k, E.roles[i]! = .minor k) → ¬ E.binders[j]!.type.occurs E.binders[i]!.name)

/-- The paper's displayed type has genuine arrows at minor/side roles. A plain
`displayedBinders.pi` would silently bind minor dependencies in the converse. -/
def displayedType (E : Eliminator) : Term :=
  (E.displayed.map fun i => (E.binders[i]!, E.roles[i]!)).foldr (fun (d, r) T =>
    match r with
    | .minor _ | .side => Term.arrow d.type T
    | _ => Term.all d.name d.type T) E.codomain

def canonical (E : Eliminator) : Term :=
  E.displayedBinders.lambda (Term.apps (.const E.name E.levels) E.binders.arguments)

variable {H : Host} {Sg : Signature} {T G : Term}

def closes : BinderRole → Bool
  | .minor _ | .side => false
  | _ => true

def closingNames (ps : List (Entry × BinderRole)) : List Name :=
  ps.filterMap fun p => if closes p.2 then some p.1.name else none

def rolePi (ps : List (Entry × BinderRole)) (G : Term) : Term :=
  ps.foldr (fun p T => match p.2 with
    | .minor _ | .side => Term.arrow p.1.type T
    | _ => Term.all p.1.name p.1.type T) G

theorem rolePi_append : rolePi (ps ++ qs) G = rolePi ps (rolePi qs G) := by
  simp [rolePi, List.foldr_append]

theorem rolePi_prefix_occurs (ps : List (Entry × BinderRole))
    (h : T.occurs x) (absent : x ∉ closingNames ps) : (rolePi ps T).occurs x := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    cases p with
    | mk d r =>
      have htail : x ∉ closingNames ps := by
        intro hx
        apply absent
        cases r <;> first | exact List.mem_cons_of_mem _ hx | exact hx
      have hh := ih htail
      cases r <;> simp_all [rolePi, closingNames, closes, Term.all, Term.arrow,
        Term.occurs, occurs_close_iff]

theorem annotation_scope (ps : List (Entry × BinderRole))
    (closed : ∀ x, ¬ (rolePi ps G).occurs x)
    (split : ps = pre ++ (d, r) :: post) (hx : d.type.occurs x) :
    x ∈ closingNames pre := by
  apply Classical.byContradiction
  intro absent
  have htail : (rolePi ((d, r) :: post) G).occurs x := by
    cases r <;> exact Or.inl hx
  have hh := rolePi_prefix_occurs pre htail absent
  exact closed x (by simpa [split, rolePi_append] using hh)

theorem zip_eq_indexed (E : Eliminator) : E.binders.zip E.roles =
    (List.range E.binders.length).map (fun i => (E.binders[i]!, E.roles[i]!)) := by
  apply List.ext_getElem
  · simp [E.roleCount]
  · intro i hi hj
    have hib : i < E.binders.length := List.lt_length_left_of_zip hi
    have hir : i < E.roles.length := List.lt_length_right_of_zip hi
    simp [List.getElem_zip, List.getElem_map, List.getElem_range, hib, hir]

theorem indexed_role (E : Eliminator) (r : BinderRole) :
    (E.indices r).map (fun i => (E.binders[i]!, E.roles[i]!)) =
    (E.entries r).map (fun d => (d, r)) := by
  rw [Eliminator.entries, zip_eq_indexed]
  simp only [Eliminator.indices, List.filterMap_map, List.map_filterMap]
  induction List.range E.binders.length with
  | nil => rfl
  | cons i is ih =>
    by_cases hr : E.roles[i]! = r
    · simp only [List.filter_cons, List.filterMap_cons, Function.comp_apply, beq_iff_eq, hr, ↓reduceIte, Option.map_some, List.map_cons, ih]
    · simp only [List.filter_cons, List.filterMap_cons, Function.comp_apply, beq_iff_eq, hr, ↓reduceIte, Option.map_none, ih]

def displayedPairs (E : Eliminator) : List (Entry × BinderRole) :=
  E.displayed.map (fun i => (E.binders[i]!, E.roles[i]!))

def group (E : Eliminator) (r : BinderRole) := (E.entries r).map (fun d => (d, r))
def minorGroups (E : Eliminator) := (List.range E.caseNames.length).flatMap (fun i => group E (.minor i))
def targetGroups (E : Eliminator) := (List.range E.targets.length).flatMap (fun i => group E (.target i))

theorem displayedPairs_shape (E : Eliminator) (shape : DeclarationShape E) :
    displayedPairs E = group E .parameter ++ group E .motive ++ minorGroups E ++
      targetGroups E ++ group E .side := by
  rcases shape with ⟨_, _, _, _, _, _, _, _, hs⟩
  simp only [displayedPairs, hs, List.map_append, List.map_flatMap, indexed_role]
  rfl

theorem rolePi_displayed (E : Eliminator) : rolePi (displayedPairs E) E.codomain = displayedType E := rfl

theorem displayedPairs_perm (E : Eliminator) :
    ((displayedPairs E).map Prod.fst).Perm E.binders := by
  have h := E.permutation.map (fun i => E.binders[i]!)
  have hz := congrArg (List.map Prod.fst) (zip_eq_indexed E)
  rw [List.map_fst_zip (by have hcount := E.roleCount; omega)] at hz
  simp only [List.map_map, Function.comp_def] at hz
  rw [← hz] at h
  simpa only [displayedPairs, List.map_map, Function.comp_def] using h

theorem displayedPairs_nodup (E : Eliminator) (h : E.binders.names.Nodup) :
    ((displayedPairs E).map (fun p => p.1.name)).Nodup := by
  have hp := (displayedPairs_perm E).map Entry.name
  simpa only [List.map_map, Function.comp_def] using hp.symm.nodup h

theorem pair_unique {ps : List (Entry × BinderRole)}
    (hn : (ps.map (fun p => p.1.name)).Nodup)
    (hp : p ∈ ps) (hq : q ∈ ps) (hnames : p.1.name = q.1.name) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hp with hpa | hpTail
    · subst p
      rcases List.mem_cons.mp hq with hqa | hqTail
      · exact hqa.symm
      · exact False.elim (hn'.1 (List.mem_map.mpr ⟨q, hqTail, hnames.symm⟩))
    · rcases List.mem_cons.mp hq with hqa | hqTail
      · subst q
        exact False.elim (hn'.1 (List.mem_map.mpr ⟨p, hpTail, hnames⟩))
      · exact ih hn'.2 hpTail hqTail

theorem dependency_in_prefix (pre post : List (Entry × BinderRole))
    (closed : ∀ x, ¬ (rolePi (pre ++ post) G).occurs x)
    (hp : p ∈ pre) (hx : p.1.type.occurs x) :
    ∃ q ∈ pre, closes q.2 = true ∧ q.1.name = x := by
  obtain ⟨before, after, hs⟩ := List.mem_iff_append.mp hp
  have hs' : pre ++ post = before ++ p :: (after ++ post) := by simp [hs, List.append_assoc]
  have hscope := annotation_scope (pre ++ post) closed (d := p.1) (r := p.2) hs' hx
  obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hscope
  have hmem : q ∈ pre := by simp [hs, hq]
  have hcloses : closes q.2 = true := by
    by_cases h : closes q.2 = true
    · exact h
    · simp [h] at hc
  exact ⟨q, hmem, hcloses, by simpa only [hcloses, ↓reduceIte, Option.some.injEq] using hc⟩

theorem displayedPairs_pair_perm (E : Eliminator) :
    (displayedPairs E).Perm (E.binders.zip E.roles) := by
  have h := E.permutation.map (fun i => (E.binders[i]!, E.roles[i]!))
  rw [← zip_eq_indexed] at h
  exact h

theorem entries_mem_iff (E : Eliminator) :
    d ∈ E.entries r ↔ (d, r) ∈ E.binders.zip E.roles := by
  constructor
  · intro hd
    obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp hd
    by_cases hr : p.2 = r
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      have : p = (d, r) := Prod.ext h hr
      simpa [this] using hp
    · simp [hr] at h
  · intro hd
    exact List.mem_filterMap.mpr ⟨(d, r), hd, by simp⟩

theorem group_mem (E : Eliminator) (p : Entry × BinderRole) :
    p ∈ group E r ↔ p.2 = r ∧ p.1 ∈ E.entries r := by
  constructor
  · intro h
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp h
    have hr := congrArg Prod.snd heq
    have he := congrArg Prod.fst heq
    exact ⟨hr.symm, by simpa only [← he] using hd⟩
  · intro ⟨hr, hd⟩
    exact List.mem_map.mpr ⟨p.1, hd, Prod.ext rfl hr.symm⟩

theorem entry_displayed (E : Eliminator) (hd : d ∈ E.entries r) :
    (d, r) ∈ displayedPairs E :=
  (displayedPairs_pair_perm E).mem_iff.mpr ((entries_mem_iff E).mp hd)

theorem minor_bound (E : Eliminator) (shape : DeclarationShape E)
    (hd : d ∈ E.entries (.minor i)) : i < E.caseNames.length := by
  apply Classical.byContradiction
  intro hi
  have hlen := shape.2.2.2.2.2.1 i
  simp only [if_neg hi] at hlen
  have hempty : E.entries (.minor i) = [] := List.eq_nil_of_length_eq_zero hlen
  simp [hempty] at hd

theorem early_closing_role (E : Eliminator)
    (hq : q ∈ group E .parameter ++ group E .motive ++ minorGroups E)
    (hc : closes q.2 = true) : q.2 = .parameter ∨ q.2 = .motive := by
  simp only [List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · exact Or.inl ((group_mem E q).mp hq).1
  · exact Or.inr ((group_mem E q).mp hq).1
  · obtain ⟨i, _, hq⟩ := List.mem_flatMap.mp hq
    have hr := ((group_mem E q).mp hq).1
    simp [hr, closes] at hc

private theorem da_apps_lc (f : Term) (as : List Term) (hf : f.locallyClosedAt 0)
    (ha : ∀ t ∈ as, t.locallyClosedAt 0) : (Term.apps f as).locallyClosedAt 0 := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (.app f a) ⟨hf, ha a (by simp)⟩ (fun t ht => ha t (by simp [ht]))

/-- The declaration's specified codomain consists only of free target names. -/
theorem codomain_closed (E : Eliminator) (valid : E.Valid) : E.codomain.locallyClosedAt 0 := by
  rw [valid.2.2.2.2.2.1]
  apply da_apps_lc (.free E.motiveName) E.targets.arguments (by trivial)
  intro t ht
  obtain ⟨d, _, he⟩ := List.mem_filterMap.mp ht
  split at he
  · cases he; trivial
  · cases he

theorem D4 {H : Host} (E : Eliminator) (shape : DeclarationShape E)
    (typed : H.typing Sg U [] (canonical E) (displayedType E)) :
    DeclarationConditions E := by
  obtain ⟨u, htype⟩ := (H.X1 typed).2
  have closed : ∀ x, ¬ (rolePi (displayedPairs E) E.codomain).occurs x := by
    intro x hx
    have h := H.H1_free htype (by simpa only [rolePi_displayed] using hx)
    simp [Telescope.names] at h
  have hn := displayedPairs_nodup E shape.1
  have hs := displayedPairs_shape E shape
  have closedParam : ∀ x, ¬ (rolePi (group E .parameter ++
      (group E .motive ++ minorGroups E ++ targetGroups E ++ group E .side)) E.codomain).occurs x := by
    simpa only [hs, List.append_assoc] using closed
  have closedEarly : ∀ x, ¬ (rolePi ((group E .parameter ++ group E .motive ++ minorGroups E) ++
      (targetGroups E ++ group E .side)) E.codomain).occurs x := by
    simpa only [hs, List.append_assoc] using closed
  refine ⟨?_, ?_, ?_⟩
  · intro d hd x _ hx
    have hp : (d, BinderRole.parameter) ∈ group E .parameter := (group_mem E _).mpr ⟨rfl, hd⟩
    obtain ⟨q, hq, _, hname⟩ := dependency_in_prefix _ _ closedParam hp hx
    have hq' := ((group_mem E q).mp hq).2
    exact List.mem_map.mpr ⟨q.1, hq', hname⟩
  · intro p hp hrole x hx hocc
    have hpEarly : p ∈ group E .parameter ++ group E .motive ++ minorGroups E := by
      rcases hrole with hmotive | ⟨i, hminor⟩
      · have he : p.1 ∈ E.entries .motive := (entries_mem_iff E).mpr (by rw [← hmotive]; exact hp)
        exact List.mem_append_left _ (List.mem_append_right _ ((group_mem E p).mpr ⟨hmotive, he⟩))
      · have he : p.1 ∈ E.entries (.minor i) := (entries_mem_iff E).mpr (by rw [← hminor]; exact hp)
        have hi := minor_bound E shape he
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          (group_mem E p).mpr ⟨hminor, he⟩⟩)
    obtain ⟨q, hq, hc, hname⟩ := dependency_in_prefix _ _ closedEarly hpEarly hocc
    have hqAll : q ∈ displayedPairs E := by rw [hs]; exact List.mem_append_left _ (List.mem_append_left _ hq)
    have hqr := early_closing_role E hq hc
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨d, hd, hdname⟩ := List.mem_map.mp hx
      rw [shape.2.2.2.1] at hd
      obtain ⟨i, _, hdi⟩ := List.mem_flatMap.mp hd
      have he := entry_displayed E hdi
      have heq := pair_unique hn hqAll he (hname.trans hdname.symm)
      have hr := congrArg Prod.snd heq
      rcases hqr with hqr | hqr <;> simp [hqr] at hr
    · obtain ⟨d, hd, hdname⟩ := List.mem_map.mp hx
      have he := entry_displayed E hd
      have heq := pair_unique hn hqAll he (hname.trans hdname.symm)
      have hr := congrArg Prod.snd heq
      rcases hqr with hqr | hqr <;> simp [hqr] at hr
  · intro i j hi hj _ hminor hocc
    have hpair (k : Nat) (hk : k < E.binders.length) :
        (E.binders[k]!, E.roles[k]!) ∈ displayedPairs E := by
      apply (displayedPairs_pair_perm E).mem_iff.mpr
      rw [zip_eq_indexed]
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    obtain ⟨q, hq, hc, hname⟩ := dependency_in_prefix (displayedPairs E) []
      (by simpa using closed) (hpair j hj) hocc
    have heq := pair_unique hn hq (hpair i hi) hname
    obtain ⟨k, hk⟩ := hminor
    rw [heq, hk] at hc
    contradiction

 variable {e : Entry}

theorem scoped_index {H : Host} {Sg : Signature} {Γ : Telescope}
    (wf : H.WF Sg U Γ) (hi : i < Γ.length) (hx : Γ[i]!.type.occurs x) :
    ∃ j, j < i ∧ j < Γ.length ∧ Γ[j]!.name = x := by
  have split : Γ = Γ.take i ++ Γ[i]! :: Γ.drop (i + 1) := by
    have h := List.take_append_drop i Γ
    rw [List.drop_eq_getElem_cons hi] at h
    rw [getElem!_pos Γ i hi]; exact h.symm
  have hscope := (Sc wf split).1.1 x hx
  obtain ⟨j, hj, hjname⟩ := List.mem_iff_getElem.mp hscope
  have hji : j < i := by
    have hjmin : j < min i Γ.length := by simpa [Telescope.names] using hj
    exact Nat.lt_of_lt_of_le hjmin (Nat.min_le_left _ _)
  have hjΓ : j < Γ.length := by omega
  refine ⟨j, hji, hjΓ, ?_⟩
  simpa [Telescope.names, getElem!_pos, hjΓ] using hjname

theorem names_index_inj {Γ : Telescope} (distinct : Γ.names.Nodup)
    (hi : i < Γ.length) (hj : j < Γ.length) (he : Γ[i]!.name = Γ[j]!.name) : i = j := by
  have hi' : i < Γ.names.length := by simpa [Telescope.names] using hi
  have hj' : j < Γ.names.length := by simpa [Telescope.names] using hj
  apply (List.getElem_inj (h₀ := hi') (h₁ := hj') distinct).mp
  simpa [Telescope.names, getElem!_pos, hi, hj] using he

theorem pair_index (E : Eliminator) (hp : p ∈ E.binders.zip E.roles) :
    ∃ i, i < E.binders.length ∧ E.binders[i]! = p.1 ∧ E.roles[i]! = p.2 := by
  rw [zip_eq_indexed] at hp
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hp
  exact ⟨i, List.mem_range.mp hi, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem minor_absent_all {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (valid : E.Valid)
    (hd : d ∈ E.entries (.minor k)) (he : e ∈ E.binders) : ¬ e.type.occurs d.name := by
  intro hocc
  rcases valid.2 with ⟨hnames, _, _, _, _, _, _, _, _, _, _, hd2⟩
  obtain ⟨m, hm, hmd, hmr⟩ := pair_index E ((entries_mem_iff E).mp hd)
  obtain ⟨n, hn, hne⟩ := List.mem_iff_getElem.mp he
  have hne' : E.binders[n]! = e := by simpa [getElem!_pos, hn] using hne
  obtain ⟨j, hjn, hj, hjname⟩ := scoped_index wf hn (by simpa only [hne'] using hocc)
  have hjm : j = m := names_index_inj hnames hj hm (by simpa only [hmd] using hjname)
  have hmn : m < n := by omega
  have hbad := hd2 m n hm hn hmn ⟨k, hmr⟩
  exact hbad (by simpa only [hne', hmd] using hocc)

def selected (ps : List (Entry × BinderRole)) (r : BinderRole) : Telescope :=
  ps.filterMap (fun p => if p.2 = r then some p.1 else none)

theorem selected_append : selected (ps ++ qs) r = selected ps r ++ selected qs r := by
  simp [selected, List.filterMap_append]

theorem selected_mem : d ∈ selected ps r ↔ (d, r) ∈ ps := by
  constructor
  · intro hd
    obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp hd
    by_cases hr : p.2 = r
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      have : p = (d, r) := Prod.ext h hr
      simpa [this] using hp
    · simp [hr] at h
  · intro hd
    exact List.mem_filterMap.mpr ⟨(d, r), hd, by simp⟩

theorem filtered_scope {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (hnames : E.binders.names.Nodup)
    (hd : d ∈ E.entries r)
    (depends : ∀ x, d.type.occurs x → x ∈ (E.entries r).names) :
    ∃ pre post, E.entries r = pre ++ d :: post ∧
      ∀ x, d.type.occurs x → x ∈ Telescope.names pre := by
  obtain ⟨i, hi, hid, hir⟩ := pair_index E ((entries_mem_iff E).mp hd)
  have hiZip : i < (E.binders.zip E.roles).length := by simp [E.roleCount, hi]
  have hget : (E.binders.zip E.roles)[i] = (d, r) := by
    rw [List.getElem_zip]
    apply Prod.ext
    · simpa [getElem!_pos, hi] using hid
    · simpa [getElem!_pos, show i < E.roles.length by simpa [E.roleCount] using hi] using hir
  have hs : E.binders.zip E.roles = (E.binders.zip E.roles).take i ++
      (d, r) :: (E.binders.zip E.roles).drop (i + 1) := by
    have h := List.take_append_drop i (E.binders.zip E.roles)
    rw [List.drop_eq_getElem_cons hiZip, hget] at h
    exact h.symm
  let pre := selected ((E.binders.zip E.roles).take i) r
  let post := selected ((E.binders.zip E.roles).drop (i + 1)) r
  refine ⟨pre, post, ?_, ?_⟩
  · change selected (E.binders.zip E.roles) r = _
    rw [hs, selected_append]
    simp [selected, pre, post]
  · intro x hx
    obtain ⟨j, hji, hj, hjname⟩ := scoped_index wf hi (by simpa only [hid] using hx)
    obtain ⟨dx, hdx, hxname⟩ := List.mem_map.mp (depends x hx)
    obtain ⟨k, hk, hkdx, hkr⟩ := pair_index E ((entries_mem_iff E).mp hdx)
    have hjk : j = k := names_index_inj hnames hj hk (by simpa only [hkdx] using hjname.trans hxname.symm)
    have hjr : E.roles[j]! = r := by simpa only [hjk] using hkr
    have hjZip : j < (E.binders.zip E.roles).length := by simp [E.roleCount, hj]
    have hjPre : j < ((E.binders.zip E.roles).take i).length := by simp only [List.length_take]; omega
    have hpair : (E.binders[j]!, r) ∈ (E.binders.zip E.roles).take i := by
      apply List.mem_iff_getElem.mpr
      refine ⟨j, hjPre, ?_⟩
      simp [List.getElem_take, List.getElem_zip, ← hjr, hj, E.roleCount]
    exact List.mem_map.mpr ⟨E.binders[j]!, selected_mem.mpr hpair, hjname⟩

theorem entry_pair {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (he : e ∈ E.binders) (hx : e.type.occurs x) :
    ∃ d r, (d, r) ∈ E.binders.zip E.roles ∧ d.name = x := by
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  have hie' : E.binders[i]! = e := by simpa [getElem!_pos, hi] using hie
  obtain ⟨j, _, hj, hjx⟩ := scoped_index wf hi (by simpa [hie'] using hx)
  refine ⟨E.binders[j]!, E.roles[j]!, ?_, hjx⟩
  rw [zip_eq_indexed]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem wf_type_not_self {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (he : e ∈ E.binders) : ¬ e.type.occurs e.name := by
  intro hx
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  have hie' : E.binders[i]! = e := by simpa [getElem!_pos, hi] using hie
  obtain ⟨j, hji, hj, hje⟩ := scoped_index wf hi (by simpa [hie'] using hx)
  have hij := names_index_inj (wf_names_nodup H wf) hj hi (by simpa [hie'] using hje)
  omega

theorem target_mem (E : Eliminator) (shape : DeclarationShape E)
    (hd : d ∈ E.entries (.target i)) : d ∈ E.targets := by
  have hi : i < E.targets.length := by
    apply Classical.byContradiction
    intro hi
    have hl := shape.2.2.2.2.2.2.1 i
    simp only [if_neg hi] at hl
    have hempty := List.eq_nil_of_length_eq_zero hl
    simp [hempty] at hd
  rw [shape.2.2.2.1]
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hd⟩

theorem early_scope {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (valid : E.Valid)
    (hp : p ∈ E.binders.zip E.roles)
    (hr : p.2 = .motive ∨ ∃ i, p.2 = .minor i) (hx : p.1.type.occurs x) :
    x ∈ (E.entries .parameter).names ∨ x = E.motiveName := by
  have shape : DeclarationShape E := by
    rcases valid.2 with ⟨a,b,c,d,e,f,g,h,i,_⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  have he : p.1 ∈ E.binders := (List.of_mem_zip hp).1
  obtain ⟨d, r, hd, hdx⟩ := entry_pair E wf he hx
  have hentry := (entries_mem_iff E).mpr hd
  cases r with
  | parameter => exact Or.inl (List.mem_map.mpr ⟨d, hentry, hdx⟩)
  | motive =>
    have hmot := shape.2.2.1
    rw [hmot] at hentry
    have hd' : d = ⟨E.motiveName, E.targets.pi .prop, none, none⟩ := by simpa using hentry
    exact Or.inr (hdx.symm.trans (congrArg Entry.name hd'))
  | minor i =>
    exact False.elim (minor_absent_all E wf valid hentry he (by simpa only [hdx] using hx))
  | target i =>
    have hforbid := valid.2.2.2.2.2.2.2.2.2.2.2.1 p hp hr x
    have htarget := target_mem E shape hentry
    exact False.elim (hforbid (List.mem_append_left _ (List.mem_map.mpr ⟨d, htarget, hdx⟩)) hx)
  | side =>
    have hforbid := valid.2.2.2.2.2.2.2.2.2.2.2.1 p hp hr x
    exact False.elim (hforbid (List.mem_append_right _ (List.mem_map.mpr ⟨d, hentry, hdx⟩)) hx)

theorem motive_scope {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (valid : E.Valid)
    (hd : d ∈ E.entries .motive) (hocc : d.type.occurs x) :
    x ∈ (E.entries .parameter).names := by
  have hp := (entries_mem_iff E).mp hd
  rcases early_scope E wf valid hp (Or.inl rfl) hocc with hx | hx
  · exact hx
  · have hmot := valid.2.2.2.1
    have hd' : d = ⟨E.motiveName, E.targets.pi .prop, none, none⟩ := by simpa [hmot] using hd
    have hdn : d.name = E.motiveName := congrArg Entry.name hd'
    exact False.elim (wf_type_not_self E wf (List.of_mem_zip hp).1 (by simpa [hdn, hx] using hocc))

theorem shape_of_valid (E : Eliminator) (valid : E.Valid) : DeclarationShape E := by
  rcases valid.2 with ⟨a,b,c,d,e,f,g,h,i,_⟩
  exact ⟨a,b,c,d,e,f,g,h,i⟩

def minors (E : Eliminator) : Telescope :=
  (List.range E.caseNames.length).flatMap fun i => E.entries (.minor i)

theorem displayedBinders_shape (E : Eliminator) (shape : DeclarationShape E) :
    E.displayedBinders = E.entries .parameter ++ E.entries .motive ++ minors E ++
      E.targets ++ E.entries .side := by
  have h := congrArg (List.map Prod.fst) (displayedPairs_shape E shape)
  have ht := shape.2.2.2.1
  simp only [displayedPairs, group, minorGroups, targetGroups, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, List.map_id'] at h
  change E.displayedBinders = _ at h
  rw [← ht] at h
  exact h

theorem telescope_split_unique {Γ pre pre' : Telescope}
    (distinct : Γ.names.Nodup)
    (h : Γ = pre ++ d :: post) (h' : Γ = pre' ++ d :: post') : pre = pre' := by
  have hi : pre.length < Γ.length := by simp [h]
  have hj : pre'.length < Γ.length := by simp [h']
  have hdi : Γ[pre.length]!.name = d.name := by simp [h]
  have hdj : Γ[pre'.length]!.name = d.name := by simp [h']
  have heq := names_index_inj distinct hi hj (hdi.trans hdj.symm)
  have ht : Γ.take pre.length = pre := by simp [h]
  simpa [heq, h'] using ht.symm

theorem pi_prefix_occurs {T : Term} (Δ : Telescope) (nodef : ∀ d ∈ Δ, d.value = none)
    (h : T.occurs x) (absent : x ∉ Δ.names) : (Telescope.pi Δ T).occurs x := by
  induction Δ with
  | nil => exact h
  | cons d Δ ih =>
    have hd := nodef d (by simp)
    have hx : x ≠ d.name := by intro hx; exact absent (by simp [Telescope.names, hx])
    have htail : x ∉ Telescope.names Δ := fun hm => absent (List.mem_cons_of_mem _ hm)
    have hh := ih (fun d hd => nodef d (by simp [hd])) htail
    simp only [Telescope.pi, hd, Term.all, Term.occurs, occurs_close_iff]
    exact Or.inr ⟨hh, hx⟩

theorem pi_annotation_scope {G : Term} {allowed : List Name} (Δ : Telescope) (nodef : ∀ d ∈ Δ, d.value = none)
    (scope : ∀ x, (Δ.pi G).occurs x → x ∈ allowed)
    (split : Δ = pre ++ d :: post) (hx : d.type.occurs x) :
    x ∈ allowed ∨ x ∈ Telescope.names pre := by
  apply Classical.byContradiction
  intro hno
  have ha : x ∉ allowed := fun h => hno (Or.inl h)
  have hp : x ∉ Telescope.names pre := fun h => hno (Or.inr h)
  have hd : d.value = none := nodef d (by simp [split])
  have hhead : (Telescope.pi (d :: post) G).occurs x := by
    simp only [Telescope.pi, hd, Term.all, Term.occurs]
    exact Or.inl hx
  have hall := pi_prefix_occurs pre (fun d hd => nodef d (by simp [split, hd])) hhead hp
  have happend (A B : Telescope) (C : Term) : (A ++ B).pi C = A.pi (B.pi C) := by
    induction A with
    | nil => rfl
    | cons d A ih => cases d.value <;> simp [Telescope.pi, ih]
  exact ha (scope x (by simpa only [split, happend] using hall))

theorem side_unique (E : Eliminator) (shape : DeclarationShape E)
    (hd : d ∈ E.entries .side) (he : e ∈ E.entries .side) : d = e := by
  have hlen := shape.2.2.2.2.2.2.2.1
  cases hs : E.entries .side with
  | nil => simp [hs] at hd
  | cons a as =>
    have hempty : as = [] := by apply List.eq_nil_of_length_eq_zero; simp only [hs, List.length_cons] at hlen; omega
    have hd' : d = a := by simpa [hs, hempty] using hd
    have he' : e = a := by simpa [hs, hempty] using he
    exact hd'.trans he'.symm

theorem side_scope {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (valid : E.Valid)
    (he : e ∈ E.entries .side) (hx : e.type.occurs x) :
    x ∈ (E.entries .parameter).names ∨ x ∈ (E.entries .motive).names ∨ x ∈ E.targets.names := by
  have hpair := (entries_mem_iff E).mp he
  have heAll := (List.of_mem_zip hpair).1
  obtain ⟨d, r, hd, hdx⟩ := entry_pair E wf heAll hx
  have hentry := (entries_mem_iff E).mpr hd
  cases r with
  | parameter => exact Or.inl (List.mem_map.mpr ⟨d, hentry, hdx⟩)
  | motive => exact Or.inr (Or.inl (List.mem_map.mpr ⟨d, hentry, hdx⟩))
  | target i => exact Or.inr (Or.inr (List.mem_map.mpr ⟨d, target_mem E (shape_of_valid E valid) hentry, hdx⟩))
  | minor i => exact False.elim (minor_absent_all E wf valid hentry heAll (by simpa only [hdx] using hx))
  | side =>
    have hde := side_unique E (shape_of_valid E valid) hentry he
    have hxn : x = e.name := hdx.symm.trans (congrArg Entry.name hde)
    exact False.elim (wf_type_not_self E wf heAll (by simpa only [hxn] using hx))

theorem target_original_mem (E : Eliminator) (shape : DeclarationShape E)
    (hd : d ∈ E.targets) : d ∈ E.binders := by
  rw [shape.2.2.2.1] at hd
  obtain ⟨i, _, hd⟩ := List.mem_flatMap.mp hd
  exact (List.of_mem_zip ((entries_mem_iff E).mp hd)).1

theorem displayed_ordered {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (valid : E.Valid)
    (pre : Telescope) (d : Entry) (post : Telescope)
    (split : E.displayedBinders = pre ++ d :: post)
    (hx : d.type.occurs x) : x ∈ pre.names := by
  have shape := shape_of_valid E valid
  have hshape := displayedBinders_shape E shape
  have hperm : E.displayedBinders.Perm E.binders := by
    simpa only [Eliminator.displayedBinders, displayedPairs, List.map_map, Function.comp_def] using displayedPairs_perm E
  have hnd : E.displayedBinders.names.Nodup := by
    simpa only [Telescope.names] using (hperm.map Entry.name).symm.nodup valid.2.1
  have transport (before after : Telescope)
      (hs : E.displayedBinders = before ++ d :: after) (hm : x ∈ before.names) : x ∈ pre.names := by
    have heq := telescope_split_unique hnd split hs
    simpa only [heq] using hm
  have hd : d ∈ E.displayedBinders := by simp [split]
  rw [hshape] at hd
  simp only [List.mem_append] at hd
  rcases hd with (((hd | hd) | hd) | hd) | hd
  · have depends : ∀ y, d.type.occurs y → y ∈ (E.entries .parameter).names := by
      intro y hy
      have hdAll := (List.of_mem_zip ((entries_mem_iff E).mp hd)).1
      obtain ⟨dy, ry, hdy, hn⟩ := entry_pair E wf hdAll hy
      have hymem : y ∈ E.binders.names := List.mem_map.mpr ⟨dy, (List.of_mem_zip hdy).1, hn⟩
      exact valid.2.2.2.2.2.2.2.2.2.2.1 d hd y hymem hy
    obtain ⟨before, after, hs, hscope⟩ := filtered_scope E wf valid.2.1 hd depends
    apply transport before (after ++ E.entries .motive ++ minors E ++ E.targets ++ E.entries .side)
    · simp only [hshape, hs, List.append_assoc, List.cons_append]
    · exact hscope x hx
  · have hscope := motive_scope E wf valid hd hx
    have hd' : E.entries .motive = [d] := by
      rw [valid.2.2.2.1] at hd ⊢
      simp only [List.mem_singleton] at hd
      simp only [hd]
    apply transport (E.entries .parameter) (minors E ++ E.targets ++ E.entries .side)
    · simp [hshape, hd', List.append_assoc]
    · exact hscope
  · obtain ⟨i, _, hdi⟩ := List.mem_flatMap.mp hd
    obtain ⟨before, after, hs⟩ := List.mem_iff_append.mp (show d ∈ minors E from hd)
    have hp := (entries_mem_iff E).mp hdi
    have hscope := early_scope E wf valid hp (Or.inr ⟨i, rfl⟩) hx
    have hscope' : x ∈ (E.entries .parameter).names ∨ x ∈ (E.entries .motive).names := by
      rcases hscope with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by rw [valid.2.2.2.1]; simp [Telescope.names, hx])
    apply transport (E.entries .parameter ++ E.entries .motive ++ before)
      (after ++ E.targets ++ E.entries .side)
    · simp only [hshape, hs, List.append_assoc, List.cons_append]
    · simp only [Telescope.names, List.map_append, List.mem_append] at *
      exact Or.inl hscope'
  · obtain ⟨before, after, hs⟩ := List.mem_iff_append.mp hd
    have hmot : (⟨E.motiveName, E.targets.pi .prop, none, none⟩ : Entry) ∈ E.entries .motive := by
      rw [valid.2.2.2.1]; simp
    have hscope : ∀ y, (E.targets.pi .prop).occurs y → y ∈ (E.entries .parameter).names := by
      intro y hy
      exact motive_scope E wf valid hmot hy
    have hnodef : ∀ e ∈ E.targets, e.value = none :=
      fun e he => valid.2.2.1 e (target_original_mem E shape he)
    have hscope' := pi_annotation_scope E.targets hnodef hscope hs hx
    apply transport (E.entries .parameter ++ E.entries .motive ++ minors E ++ before)
      (after ++ E.entries .side)
    · simp only [hshape, hs, List.append_assoc, List.cons_append]
    · simp only [Telescope.names, List.map_append, List.mem_append] at *
      rcases hscope' with hx | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inr hx
  · obtain ⟨before, after, hs⟩ := List.mem_iff_append.mp hd
    have hscope := side_scope E wf valid hd hx
    apply transport (E.entries .parameter ++ E.entries .motive ++ minors E ++ E.targets ++ before) after
    · simp only [hshape, hs, List.append_assoc]
    · simp only [Telescope.names, List.map_append, List.mem_append] at *
      rcases hscope with hx | hx | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inr hx)

theorem role_names_disjoint (E : Eliminator) (distinct : E.binders.names.Nodup)
    (hd : d ∈ E.entries r) (hne : r ≠ s) : d.name ∉ (E.entries s).names := by
  intro hm
  obtain ⟨e, he, hename⟩ := List.mem_map.mp hm
  have hp := pair_unique (displayedPairs_nodup E distinct) (entry_displayed E hd)
    (entry_displayed E he) hename.symm
  exact hne (congrArg Prod.snd hp)

theorem apps_absent (as : List Term) (hf : ¬ f.occurs x)
    (has : ∀ a ∈ as, ¬ a.occurs x) : ¬ (Term.apps f as).occurs x := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (fun h => h.elim hf (has a (by simp))) (fun a ha => has a (by simp [ha]))

theorem arguments_map (Δ : Telescope) (nodef : ∀ d ∈ Δ, d.value = none) :
    Δ.arguments = Δ.map (fun d => Term.free d.name) := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih =>
    have hd := nodef d (by simp)
    simp only [Telescope.arguments, List.filterMap_cons, hd, Option.isNone_none, ↓reduceIte,
      List.map_cons]
    congr 1
    exact ih (fun d hd => nodef d (by simp [hd]))

theorem codomain_arrow_absent (E : Eliminator) (valid : E.Valid)
    (hd : d ∈ E.entries r) (harrow : r = .side ∨ ∃ i, r = .minor i) : ¬ E.codomain.occurs d.name := by
  have shape := shape_of_valid E valid
  have hmotive : d.name ≠ E.motiveName := by
    have hm := role_names_disjoint E valid.2.1 hd (s := .motive) (by rcases harrow with rfl | ⟨i, rfl⟩ <;> simp)
    simpa [valid.2.2.2.1, Telescope.names] using hm
  have htarget : d.name ∉ E.targets.names := by
    intro hx
    obtain ⟨e, he, hen⟩ := List.mem_map.mp hx
    rw [shape.2.2.2.1] at he
    obtain ⟨i, _, hei⟩ := List.mem_flatMap.mp he
    exact role_names_disjoint E valid.2.1 hd (s := .target i)
      (by rcases harrow with rfl | ⟨i, rfl⟩ <;> simp) (List.mem_map.mpr ⟨e, hei, hen⟩)
  rw [valid.2.2.2.2.2.1]
  apply apps_absent
  · simpa only [Term.occurs, ne_eq, eq_comm] using hmotive
  · rw [arguments_map E.targets (fun e he => valid.2.2.1 e (target_original_mem E shape he))]
    intro a ha hocc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact htarget (List.mem_map.mpr ⟨e, he, hocc⟩)

theorem pi_absent (Δ : Telescope) (nodef : ∀ d ∈ Δ, d.value = none)
    (hbody : ¬ G.occurs x) (hdom : ∀ d ∈ Δ, ¬ d.type.occurs x) :
    ¬ (Telescope.pi Δ G).occurs x := by
  induction Δ with
  | nil => exact hbody
  | cons d Δ ih =>
    have hd := nodef d (by simp)
    have hA := hdom d (by simp)
    have ht := ih (fun d hd => nodef d (by simp [hd])) (fun d hd => hdom d (by simp [hd]))
    simp only [Telescope.pi, hd, Term.all, Term.occurs, occurs_close_iff]
    intro h
    exact h.elim hA (fun h => ht h.1)

theorem rolePi_eq_pi_tail (ps : List (Entry × BinderRole))
    (nodef : ∀ p ∈ ps, p.1.value = none)
    (hbody : ∀ p ∈ ps, closes p.2 = false → ¬ G.occurs p.1.name)
    (htail : ∀ pre p post, ps = pre ++ p :: post → closes p.2 = false →
      ∀ q ∈ post, ¬ q.1.type.occurs p.1.name) :
    rolePi ps G = Telescope.pi (ps.map Prod.fst) G := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hi := ih (fun q hq => nodef q (by simp [hq]))
      (fun q hq => hbody q (by simp [hq]))
      (fun pre q post hs hc => htail (p :: pre) q post (by simp [hs]) hc)
    have hnone := nodef p (by simp)
    have hp (hc : closes p.2 = false) : ¬ (Telescope.pi (ps.map Prod.fst) G).occurs p.1.name := by
      apply pi_absent _ (fun d hd => ?_) (hbody p (by simp) hc)
      · intro d hd
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
        exact htail [] p ps rfl hc q hq
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
        exact nodef q (by simp [hq])
    have rolePi_cons (q : Entry × BinderRole) (qs : List (Entry × BinderRole)) :
        rolePi (q :: qs) G = (match q.2 with
          | .minor _ | .side => Term.arrow q.1.type (rolePi qs G)
          | _ => Term.all q.1.name q.1.type (rolePi qs G)) := rfl
    cases hr : p.2 <;> simp only [rolePi_cons, hr, hi, List.map_cons, Telescope.pi, hnone]
    all_goals first
      | rfl
      | exact congrArg (Term.pi p.1.type) (Term.close_of_absent _ (hp (by simp [hr, closes]))).symm

theorem side_singleton (E : Eliminator) (shape : DeclarationShape E)
    (hd : d ∈ E.entries .side) : E.entries .side = [d] := by
  have hlen := shape.2.2.2.2.2.2.2.1
  cases hs : E.entries .side with
  | nil => simp [hs] at hd
  | cons a as =>
    have hempty : as = [] := by apply List.eq_nil_of_length_eq_zero; simp only [hs, List.length_cons] at hlen; omega
    have hd' : d = a := by simpa [hs, hempty] using hd
    simp [hempty, hd']

theorem displayedPairs_fst (E : Eliminator) :
    (displayedPairs E).map Prod.fst = E.displayedBinders := by
  simp only [displayedPairs, Eliminator.displayedBinders, List.map_map, Function.comp_def]

theorem side_tail_nil (E : Eliminator) (valid : E.Valid)
    (split : displayedPairs E = pre ++ p :: post) (hr : p.2 = .side) : post = [] := by
  have hp : p ∈ displayedPairs E := by simp [split]
  have hpOrig := (displayedPairs_pair_perm E).mem_iff.mp hp
  have hd : p.1 ∈ E.entries .side := (entries_mem_iff E).mpr (by rw [← hr]; exact hpOrig)
  have hs := side_singleton E (shape_of_valid E valid) hd
  let before := E.entries .parameter ++ E.entries .motive ++ minors E ++ E.targets
  have hlast : E.displayedBinders = before ++ p.1 :: [] := by
    simpa only [before, hs] using displayedBinders_shape E (shape_of_valid E valid)
  have hactual : E.displayedBinders = pre.map Prod.fst ++ p.1 :: post.map Prod.fst := by
    have h := congrArg (List.map Prod.fst) split
    simpa only [displayedPairs_fst, List.map_append, List.map_cons] using h
  have hnd : E.displayedBinders.names.Nodup := by
    have h := ((displayedPairs_perm E).map Entry.name).symm.nodup valid.2.1
    simpa only [displayedPairs_fst, Telescope.names] using h
  have hpre := telescope_split_unique hnd hactual hlast
  have htail : p.1 :: post.map Prod.fst = [p.1] :=
    (List.append_right_inj before).mp (by simpa only [hpre] using hactual.symm.trans hlast)
  exact List.map_eq_nil_iff.mp (List.cons.inj htail).2

theorem displayed_pi_type {H : Host} {Sg : Signature} (E : Eliminator)
    (wf : H.WF Sg U E.binders) (valid : E.Valid) :
    displayedType E = E.displayedBinders.pi E.codomain := by
  rw [← rolePi_displayed, ← displayedPairs_fst]
  apply rolePi_eq_pi_tail
  · intro p hp
    have hp' := (displayedPairs_pair_perm E).mem_iff.mp hp
    exact valid.2.2.1 p.1 (List.of_mem_zip hp').1
  · intro p hp hc
    have hp' := (displayedPairs_pair_perm E).mem_iff.mp hp
    have hd : p.1 ∈ E.entries p.2 := (entries_mem_iff E).mpr hp'
    apply codomain_arrow_absent E valid hd
    cases hr : p.2 <;> simp_all [closes]
  · intro pre p post hs hc q hq
    have hp : p ∈ displayedPairs E := by simp [hs]
    have hp' := (displayedPairs_pair_perm E).mem_iff.mp hp
    have hd : p.1 ∈ E.entries p.2 := (entries_mem_iff E).mpr hp'
    have hqAll : q ∈ displayedPairs E := by simp [hs, hq]
    have hq' := (displayedPairs_pair_perm E).mem_iff.mp hqAll
    cases hr : p.2 with
    | minor i =>
      have hdi : p.1 ∈ E.entries (.minor i) := by simpa only [hr] using hd
      exact minor_absent_all E wf valid hdi (List.of_mem_zip hq').1
    | side => have hempty := side_tail_nil E valid hs hr; simp [hempty] at hq
    | parameter | motive | target => simp [hr, closes] at hc

theorem D1 {H : Host} {Sg : Signature} (E : Eliminator) (swf : H.SWF Sg)
    (declared : Declared Sg U E.name E.levels (E.binders.pi E.codomain))
    (named : Named E.binders) (valid : E.Valid) :
    H.WF Sg U E.displayedBinders ∧
    (∀ i, ∀ d ∈ E.entries (.minor i), ∀ d' ∈ E.displayedBinders,
      ¬ d'.type.occurs d.name) ∧
    H.typing Sg U [] (canonical E) (displayedType E) := by
  have body := codomain_closed E valid
  have hconst : H.typing Sg U [] (.const E.name E.levels) (E.binders.pi E.codomain) :=
    H.P0_const swf .nil declared
  have ho := Op_type (H := H) (Γ := []) (Δ := E.binders) .nil named body valid.2.2.1 valid.2.1
    (by intro x hx; simp [Telescope.names] at hx) (H.X1 hconst).2
  have wf : H.WF Sg U E.binders := by simpa using ho.1
  have hperm : E.displayedBinders.Perm E.binders := by
    simpa only [Eliminator.displayedBinders, displayedPairs, List.map_map, Function.comp_def] using displayedPairs_perm E
  have hp := Pm wf valid.2.2.1 hperm.symm
    (fun pre d post hs x hx => displayed_ordered E wf valid pre d post hs hx)
  refine ⟨hp.1, ?_, ?_⟩
  · intro i d hd e he
    exact minor_absent_all E wf valid hd (hperm.mem_iff.mp he)
  · have hc : H.typing Sg U E.binders (.const E.name E.levels) (E.binders.pi E.codomain) :=
      H.P0_const swf wf declared
    have happ := TelescopeLemmas.T wf (List.Sublist.refl E.binders) hc body
    have happ' := hp.2.1 _ _ happ
    have habs := TelescopeLemmas.Ab (Γ := []) (Δ := E.displayedBinders) (by simpa using happ')
    simpa only [canonical, List.nil_append, ← displayed_pi_type E wf valid] using habs

/-- Arguments permuted from displayed order back to declaration order. -/
def declaredArguments (E : Eliminator) (ss : List Term) : List Term :=
  (List.range E.binders.length).map fun i =>
    ss[(E.displayed.idxOf i)]!

private theorem da_range_map [Inhabited α] (xs : List α) :
    (List.range xs.length).map (fun i => xs[i]!) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [hi']

private theorem da_displayed_perm (E : Eliminator) : E.displayedBinders.Perm E.binders := by
  have hp := E.permutation.map (fun i => E.binders[i]!)
  simpa only [Eliminator.displayedBinders, da_range_map] using hp

private theorem da_lookup_indices (is : List Nat) (ss : List Term) (f : Nat → Name)
    (count : ss.length = is.length) (member : i ∈ is)
    (injective : ∀ j ∈ is, f i = f j → i = j) :
    ((is.map f).zip ss).lookup (f i) = some ss[is.idxOf i]! := by
  induction is generalizing ss with
  | nil => simp at member
  | cons j is ih =>
    cases ss with
    | nil => simp at count
    | cons a ss =>
      by_cases hij : i = j
      · subst i; simp
      · have hne : f i ≠ f j := fun h => hij (injective j (by simp) h)
        have hmem : i ∈ is := (List.mem_cons.mp member).resolve_left hij
        have hcount : ss.length = is.length := by simpa using count
        have ht := ih ss hcount hmem (fun j hj => injective j (by simp [hj]))
        simpa [List.lookup, List.idxOf_cons, beq_eq_false_iff_ne.mpr hij, beq_eq_false_iff_ne.mpr (Ne.symm hij),
          beq_eq_false_iff_ne.mpr hne] using ht

private theorem da_subst_apps (σ : List (Name × Term)) (f : Term) (as : List Term) :
    Term.substMany σ (Term.apps f as) =
      Term.apps (Term.substMany σ f) (as.map (Term.substMany σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simpa [Term.apps, Term.substMany] using ih (.app f a)

private theorem da_arguments (Δ : Telescope) (h : ∀ d ∈ Δ, d.value = none) :
    Δ.arguments = Δ.map (fun d => Term.free d.name) := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simpa only [Telescope.arguments, List.filterMap_cons, hd, Option.isNone_none,
      ↓reduceIte, List.map_cons] using congrArg (List.cons (.free d.name)) ht

private theorem da_subst_declared (E : Eliminator) (valid : E.Valid)
    (count : ss.length = E.binders.length) :
    Term.substMany (E.displayedBinders.names.zip ss)
      (Term.apps (.const E.name E.levels) E.binders.arguments) =
      Term.apps (.const E.name E.levels) (declaredArguments E ss) := by
  rw [da_subst_apps, da_arguments E.binders valid.2.2.1]
  simp only [Term.substMany]
  congr 1
  rw [← da_range_map E.binders]
  simp only [List.map_map, declaredArguments]
  apply List.map_congr_left
  intro i hi
  have hib : i < E.binders.length := List.mem_range.mp hi
  have him : i ∈ E.displayed := E.permutation.mem_iff.mpr hi
  have hcount : ss.length = E.displayed.length := count.trans (by simpa using E.permutation.length_eq.symm)
  have hinj : ∀ j ∈ E.displayed, E.binders[i]!.name = E.binders[j]!.name → i = j := by
    intro j hj he
    have hjb : j < E.binders.length := List.mem_range.mp (E.permutation.mem_iff.mp hj)
    have hn := List.getElem!_inj (xs := E.binders.names) (by simpa [Telescope.names] using hib)
      (by simpa [Telescope.names] using hjb) valid.2.1
    apply hn.mp
    simpa [Telescope.names, getElem!_pos, hib, hjb] using he
  have hl := da_lookup_indices E.displayed ss (fun i => E.binders[i]!.name) hcount him hinj
  simpa [Eliminator.displayedBinders, Telescope.names, List.map_map, Function.comp_def,
    Term.substMany, hl, declaredArguments] using congrArg (fun o => o.getD (.free E.binders[i]!.name)) hl

theorem D3 {H : Host} {Sg : Signature} {Γ : Telescope}
    (E : Eliminator) (valid : E.Valid)
    (count : ss.length = E.binders.length)
    (prefixes : ∀ i, i ≤ ss.length → ∃ A,
      H.typing Sg U Γ (Term.apps (canonical E) (ss.take i)) A) :
    H.equal Sg U Γ (Term.apps (canonical E) ss)
      (Term.apps (.const E.name E.levels) (declaredArguments E ss)) ∧
    ∀ A, H.typing Sg U Γ (Term.apps (canonical E) ss) A →
      H.typing Sg U Γ (Term.apps (.const E.name E.levels) (declaredArguments E ss)) A := by
  have hp := da_displayed_perm E
  have hnd : E.displayedBinders.names.Nodup :=
    (hp.map Entry.name).nodup_iff.mpr valid.2.1
  have hdefs : ∀ d ∈ E.displayedBinders, d.value = none :=
    fun d hd => valid.2.2.1 d (hp.mem_iff.mp hd)
  have hcount : ss.length = E.displayedBinders.length := count.trans hp.length_eq.symm
  have hbody : (Term.apps (.const E.name E.levels) E.binders.arguments).locallyClosedAt 0 := by
    have hargs : ∀ t ∈ E.binders.arguments, t.locallyClosedAt 0 := by
      rw [da_arguments E.binders valid.2.2.1]
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      trivial
    exact da_apps_lc _ _ trivial hargs
  have hb := B hbody hnd hdefs hcount prefixes
  rw [da_subst_declared E valid count] at hb
  exact hb

private theorem da_values_take {H : Host} {Sg : Signature} {Γ Δ : Telescope}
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

private theorem da_pi_append (Δ Θ : Telescope) (G : Term) :
    (Δ ++ Θ).pi G = Δ.pi (Θ.pi G) := by
  induction Δ with
  | nil => rfl
  | cons d Δ ih => cases d.value <;> simp [Telescope.pi, ih]

private theorem da_actuals_noDefinitions (Δ : Telescope) (ss : List Term)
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

theorem da_rolePi_eq_pi (ps : List (Entry × BinderRole)) (G : Term) (ambient : List Name)
    (distinct : (ps.map fun p => p.1.name).Nodup)
    (noDefinitions : ∀ p ∈ ps, p.1.value = none)
    (scope : ∀ x, (rolePi ps G).occurs x → x ∈ ambient)
    (apart : ∀ p ∈ ps, p.1.name ∉ ambient) :
    rolePi ps G = Telescope.pi (ps.map Prod.fst) G := by
  induction ps generalizing ambient with
  | nil => rfl
  | cons p ps ih =>
    have hd := noDefinitions p (by simp)
    have hnames : p.1.name ∉ ps.map (fun p => p.1.name) := (List.nodup_cons.mp distinct).1
    have hnd : (ps.map fun p => p.1.name).Nodup := (List.nodup_cons.mp distinct).2
    have hscope : ∀ x, (rolePi ps G).occurs x → x ∈ p.1.name :: ambient := by
      intro x hx
      by_cases hxp : x = p.1.name
      · simp [hxp]
      · apply List.mem_cons_of_mem
        apply scope x
        cases hr : p.2 <;> simp only [rolePi, List.foldr_cons, hr, Term.arrow, Term.all,
          Term.occurs] <;> exact Or.inr (by first | exact hx | exact (occurs_close_iff _).mpr ⟨hx, hxp⟩)
    have hapart : ∀ q ∈ ps, q.1.name ∉ p.1.name :: ambient := by
      intro q hq
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => hnames (List.mem_map.mpr ⟨q, hq, he⟩), apart q (by simp [hq])⟩
    have ht := ih (p.1.name :: ambient) hnd
      (fun q hq => noDefinitions q (by simp [hq])) hscope hapart
    have hnot (hr : closes p.2 = false) : ¬ (rolePi ps G).occurs p.1.name := by
      intro hx
      apply apart p (by simp)
      apply scope p.1.name
      cases hr' : p.2 <;> simp [closes, hr'] at hr <;>
        simp only [rolePi, List.foldr_cons, hr', Term.arrow, Term.occurs] <;> exact Or.inr hx
    change (match p.2 with
      | .minor _ | .side => Term.arrow p.1.type (rolePi ps G)
      | _ => Term.all p.1.name p.1.type (rolePi ps G)) =
      Telescope.pi (p.1 :: ps.map Prod.fst) G
    simp only [Telescope.pi, hd]
    rw [← ht]
    cases hr : p.2 <;> simp only [Term.arrow, Term.all] <;>
      rw [Term.close_of_absent _ (hnot (by simp [closes, hr]))]

private theorem da_typed_prefixes {H : Host} {Sg : Signature} {Γ Δ : Telescope}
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
    pi_lc _ body (fun d hd => named d (List.mem_of_mem_drop hd))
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
    rw [← da_pi_append, List.take_append_drop]
    exact typed
  have hv := da_values_take values hid
  have hr := T_plus hbody hnd hapart hfresh ht hv
  rw [da_actuals_noDefinitions _ _ (fun d hd => noDefinitions d (List.mem_of_mem_take hd)) hv.1] at hr
  exact ⟨_, hr⟩

private theorem da_shape (E : Eliminator) (valid : E.Valid) : DeclarationShape E := by
  rcases valid.2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem da_parameters_prefix (E : Eliminator) (shape : DeclarationShape E) :
    E.displayedBinders = E.entries .parameter ++
      E.displayedBinders.drop (E.entries .parameter).length := by
  have hs := congrArg (List.map Prod.fst) (displayedPairs_shape E shape)
  have hb : E.displayedBinders = E.entries .parameter ++
      (group E .motive ++ minorGroups E ++ targetGroups E ++ group E .side).map Prod.fst := by
    simpa [displayedPairs, Eliminator.displayedBinders, List.map_map, group,
      List.map_append, Function.comp_def, List.append_assoc] using hs
  rw [hb]
  simp

private theorem da_displayedType_pi {H : Host} {Sg : Signature} (E : Eliminator)
    (valid : E.Valid) (typed : H.typing Sg U [] (canonical E) (displayedType E)) :
    displayedType E = E.displayedBinders.pi E.codomain := by
  have hp := displayedPairs_perm E
  obtain ⟨u, htype⟩ := (H.X1 typed).2
  have he := da_rolePi_eq_pi (displayedPairs E) E.codomain []
    (displayedPairs_nodup E valid.2.1)
    (fun p hp' => valid.2.2.1 p.1 (hp.mem_iff.mp (List.mem_map.mpr ⟨p, hp', rfl⟩)))
    (fun x hx => H.H1_free htype (by simpa only [rolePi_displayed] using hx))
    (by simp)
  change displayedType E = Telescope.pi ((displayedPairs E).map Prod.fst) E.codomain at he
  simpa [displayedPairs, Eliminator.displayedBinders, List.map_map, Function.comp_def] using he

theorem D2 {H : Host} {Sg : Signature} {Γ : Telescope}
    (E : Eliminator) (wf : H.WF Sg U Γ)
    (named : Named E.binders) (valid : E.Valid)
    (apart : DisjointNames Γ E.binders)
    (typed : H.typing Sg U [] (canonical E) (displayedType E))
    (values : Instantiates H Sg U Γ (E.entries .parameter) ss) :
    (∀ i, i ≤ ss.length → ∃ A, H.typing Sg U Γ
      (Term.apps (canonical E) (ss.take i)) A) ∧
    H.typing Sg U Γ (Term.apps (canonical E) ss)
      (Term.substMany ((E.entries .parameter).names.zip ss)
        (Telescope.pi (E.displayedBinders.drop (E.entries .parameter).length) E.codomain)) := by
  have body := codomain_closed E valid
  have hp := da_displayed_perm E
  have hparam : ∀ d ∈ E.entries .parameter, d ∈ E.binders := by
    intro d hd
    obtain ⟨p, hp', heq⟩ := List.mem_filterMap.mp hd
    exact List.of_mem_zip hp' |>.1 |> fun h => by
      split at heq <;> simp_all
  have hn : Named (E.entries .parameter) := fun d hd => named d (hparam d hd)
  have hnd : (E.entries .parameter).names.Nodup := by
    have hall : E.displayedBinders.names.Nodup := (hp.map Entry.name).nodup_iff.mpr valid.2.1
    rw [da_parameters_prefix E (da_shape E valid)] at hall
    have hall' : ((E.entries .parameter).names ++
        (Telescope.names (E.displayedBinders.drop (E.entries .parameter).length))).Nodup := by
      simpa [Telescope.names] using hall
    exact (List.nodup_append.mp hall').1
  have hapart : DisjointNames Γ (E.entries .parameter) := by
    intro x hx hx'
    obtain ⟨d, hd, he⟩ := List.mem_map.mp hx'
    exact apart x hx (List.mem_map.mpr ⟨d, hparam d hd, he⟩)
  have hfresh : ∀ a ∈ ss, ∀ x ∈ (E.entries .parameter).names, ¬ a.occurs x := by
    intro a ha x hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
    have hid : i < (E.entries .parameter).length := by simpa [values.1] using hi
    have hty := (values.2 i hid).1
    have hea : ss[i]! = a := by simpa only [getElem!_pos ss i hi] using he
    rw [hea] at hty
    exact fun hocc => hapart x (H.H1_free hty hocc) hx
  have hdefs : ∀ d ∈ E.entries .parameter, d.value = none :=
    fun d hd => valid.2.2.1 d (hparam d hd)
  have hbody : (Telescope.pi (E.displayedBinders.drop (E.entries .parameter).length) E.codomain).locallyClosedAt 0 :=
    pi_lc _ body (fun d hd => named d (hp.mem_iff.mp (List.mem_of_mem_drop hd)))
  have ht : H.typing Sg U Γ (canonical E)
      (Telescope.pi (E.entries .parameter)
        (Telescope.pi (E.displayedBinders.drop (E.entries .parameter).length) E.codomain)) := by
    have ht0 := typed
    rw [da_displayedType_pi E valid typed, da_parameters_prefix E (da_shape E valid), da_pi_append] at ht0
    exact H.H2_type ht0 wf (by simp)
  constructor
  · exact da_typed_prefixes hn hbody hnd hapart hdefs hfresh ht values
  · have hr := T_plus hbody hnd hapart hfresh ht values
    rw [da_actuals_noDefinitions _ _ hdefs values.1] at hr
    exact hr

end Arta.TelescopeLemmas
