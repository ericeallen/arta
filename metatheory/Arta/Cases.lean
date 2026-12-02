import Arta.Rules
namespace Arta
open Term Telescope
namespace Term
theorem locallyClosedAt_mono (t : Term) (h : t.locallyClosedAt n) (hnd : n ≤ d) : t.locallyClosedAt d := by
  induction t generalizing n d with
  | bound i => exact Nat.lt_of_lt_of_le h hnd
  | free | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf h.1 hnd, iha h.2 hnd⟩
  | pi A B ihA ihB => exact ⟨ihA h.1 hnd, ihB h.2 (Nat.add_le_add_right hnd 1)⟩
  | lam A B ihA ihB => exact ⟨ihA h.1 hnd, ihB h.2 (Nat.add_le_add_right hnd 1)⟩
  | letE A a b ihA iha ihb => exact ⟨ihA h.1 hnd, iha h.2.1 hnd, ihb h.2.2 (Nat.add_le_add_right hnd 1)⟩

theorem open_of_closed (t : Term) (h : t.locallyClosedAt 0) : openAt a n t = t :=
  open_of_locallyClosedAt t (locallyClosedAt_mono t h (Nat.zero_le n))
/-- Opening then closing a name absent from the raw body restores that body. -/
theorem close_open (t : Term) (h : ¬ t.occurs x) :
    close x n (openAt (.free x) n t) = t := by
  induction t generalizing n with
  | bound i => by_cases hi : i = n <;> simp [openAt, close, hi]
  | free y => simp_all [occurs, openAt, close]
  | const | sort => rfl
  | app f a ihf iha => simp_all [occurs, openAt, close]
  | pi A B ihA ihB => simp_all [occurs, openAt, close]
  | lam A b ihA ihb => simp_all [occurs, openAt, close]
  | letE A a b ihA iha ihb => simp_all [occurs, openAt, close]

theorem subst_open (t : Term) (h : ¬ t.occurs x) :
    subst x a (openAt (.free x) n t) = openAt a n t := by
  induction t generalizing n with
  | bound i => by_cases hi : i = n <;> simp [openAt, subst, hi]
  | free y => simp_all [occurs, openAt, subst]
  | const | sort => rfl
  | app f b ihf ihb => simp_all [occurs, openAt, subst]
  | pi A B ihA ihB => simp_all [occurs, openAt, subst]
  | lam A b ihA ihb => simp_all [occurs, openAt, subst]
  | letE A v b ihA ihv ihb => simp_all [occurs, openAt, subst]
end Term

namespace Telescope
def freshName (Γ : Telescope) : Name := Γ.names.foldr Nat.max 0 + 1
private theorem member_le_max (xs : List Nat) (h : x ∈ xs) : x ≤ xs.foldr Nat.max 0 := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
theorem freshName_fresh (Γ : Telescope) : Γ.fresh Γ.freshName := by
  intro h
  have hb := member_le_max Γ.names h
  simp only [freshName] at hb
  omega
end Telescope

namespace Host
theorem absent_of_fresh (H : Host) (ha : H.typing Sg U Γ a A) (hx : Γ.fresh x) : ¬ a.occurs x :=
  fun ho => hx (H.H1_free ha ho)

theorem weaken_bind (H : Host) (ha : H.typing Sg U Γ a A) (wf : H.WF Sg U (Γ.bind x B)) :
    H.typing Sg U (Γ.bind x B) a A :=
  H.H2_type ha wf (List.sublist_append_left _ _)

theorem arrow_app (H : Host) (hf : H.typing Sg U Γ f (Term.arrow A B))
    (ha : H.typing Sg U Γ a A) (hB : B.locallyClosedAt 0) : H.typing Sg U Γ (.app f a) B := by
  have h := H.P0_app hf ha
  simpa only [Term.open_of_closed B hB] using h

theorem arrow_prop (H : Host) (wf : H.WF Sg U Γ) (hF : H.IsProp Sg U Γ F) (hG : H.IsProp Sg U Γ G)
    (hx : Γ.fresh x) : H.IsProp Sg U Γ (Term.arrow F G) := by
  have wf' : H.WF Sg U (Γ.bind x F) := .bind wf hx hF
  have hg := H.weaken_bind hG wf'
  have p := H.P0_piProp hx hF hg
  simpa only [Term.arrow, Term.all, Term.close_of_absent G (H.absent_of_fresh hG hx)] using p

theorem lambda_arrow (H : Host) (hx : Γ.fresh x) (hG : H.IsProp Sg U Γ G)
    (he : H.typing Sg U (Γ.bind x F) e G) :
    H.typing Sg U Γ (Term.lambda x F e) (Term.arrow F G) := by
  have h := H.P0_lam hx he
  simpa only [Term.arrow, Term.all, Term.close_of_absent G (H.absent_of_fresh hG hx)] using h
end Host

namespace SoundCases
variable {H : Host} {L : Language H} {Sg : Signature}

theorem J_Term (r : Reading H L Sg U Γ false t (some ψ) e) : H.typing Sg U Γ e ψ := r.typed

theorem J_App {c : Head} (h : H.typing Sg U Γ (Term.apps c.term es) ψ) : H.typing Sg U Γ (Term.apps c.term es) ψ := h

theorem A_Term (r : Reading H L Sg U Γ false t (some A) e) : H.typing Sg U Γ e A := r.typed

theorem A_Hole (h : H.typing Sg U Γ e A) : H.typing Sg U Γ e A := h

/-- The specialized rule constant, derived from Const and App, not a host field. -/
theorem note_head (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hF : H.IsProp Sg U Γ F) (hG : H.IsProp Sg U Γ G) :
    H.typing Sg U Γ (Term.apps Builtin.note.term [F, G])
      (Term.arrow F (Term.arrow (Term.arrow F G) G)) := by
  have hn := H.P0_const s.wellFormed wf (s.ruleConstants .note 0 trivial)
  have h₁ := H.P0_app hn hF
  have h₂ := H.P0_app h₁ hG
  have lcF := (H.H1_bound hF).1
  simpa [Builtin.type, Builtin.term, Builtin.name, Term.all, Term.arrow,
    Term.close, Term.openAt, Term.apps, Term.prop, Term.open_of_closed F lcF] using h₂

theorem suffices_head (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hF : H.IsProp Sg U Γ F) (hG : H.IsProp Sg U Γ G) :
    H.typing Sg U Γ (Term.apps Builtin.suffices.term [F, G])
      (Term.arrow (Term.arrow F G) (Term.arrow F G)) := by
  have hn := H.P0_const s.wellFormed wf (s.ruleConstants .suffices 0 trivial)
  have h₁ := H.P0_app hn hF
  have h₂ := H.P0_app h₁ hG
  have lcF := (H.H1_bound hF).1
  simpa [Builtin.type, Builtin.term, Builtin.name, Term.all, Term.arrow,
    Term.close, Term.openAt, Term.apps, Term.prop, Term.open_of_closed F lcF] using h₂

theorem note_apply (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hF : H.IsProp Sg U Γ F) (hG : H.IsProp Sg U Γ G)
    (he₁ : H.typing Sg U Γ e₁ F) (he₂ : H.typing Sg U Γ e₂ (Term.arrow F G)) :
    H.typing Sg U Γ (Term.apps Builtin.note.term [F, G, e₁, e₂]) G := by
  have lcG := (H.H1_bound hG).1
  have lcFG : (Term.arrow F G).locallyClosedAt 0 :=
    ⟨(H.H1_bound hF).1, Term.locallyClosedAt_mono G lcG (by omega)⟩
  have hn := H.arrow_app (note_head s wf hF hG) he₁
    (show (Term.arrow (Term.arrow F G) G).locallyClosedAt 0 from
      ⟨lcFG, Term.locallyClosedAt_mono G lcG (by omega)⟩)
  simpa [Term.apps] using H.arrow_app hn he₂ lcG

/-- The induction hypotheses are restricted to the child judgments. -/
theorem Have (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (r : Reading H L Sg U Γ true φ (some .prop) F) (hx : Γ.fresh h)
    (ihO : H.WF Sg U Γ → H.IsProp Sg U Γ F → H.typing Sg U Γ e₁ F)
    (ihP : H.WF Sg U (Γ.bind h F) → H.IsProp Sg U (Γ.bind h F) G →
      H.typing Sg U (Γ.bind h F) e₂ G) :
    H.typing Sg U Γ (Term.apps Builtin.note.term [F, G, e₁, Term.lambda h F e₂]) G := by
  have hF := r.typed
  have wf' : H.WF Sg U (Γ.bind h F) := .bind wf hx hF
  have hg' := H.weaken_bind hG wf'
  have he₁ := ihO wf hF
  have he₂ := H.lambda_arrow hx hG (ihP wf' hg')
  exact note_apply s wf hF hG he₁ he₂

theorem Show (_hG : H.IsProp Sg U Γ G) (wf : H.WF Sg U Γ)
    (r : Reading H L Sg U Γ true φ (some .prop) F) (eq : H.equal Sg U Γ F G)
    (ih : H.WF Sg U Γ → H.IsProp Sg U Γ F → H.typing Sg U Γ e F) : H.typing Sg U Γ e G :=
  H.H4a (ih wf r.typed) eq

theorem Suffices (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (r : Reading H L Sg U Γ true φ (some .prop) F) (hx : Γ.fresh x)
    (ihO : H.WF Sg U Γ → H.IsProp Sg U Γ (Term.arrow F G) → H.typing Sg U Γ e₁ (Term.arrow F G))
    (ihP : H.WF Sg U Γ → H.IsProp Sg U Γ F → H.typing Sg U Γ e₂ F) :
    H.typing Sg U Γ (Term.apps Builtin.suffices.term [F, G, e₁, e₂]) G := by
  have hF := r.typed
  have hFG := H.arrow_prop wf hF hG hx
  have he₁ := ihO wf hFG
  have he₂ := ihP wf hF
  have lcFG := (H.H1_bound hFG).1
  have h := H.arrow_app (suffices_head s wf hF hG) he₁ lcFG
  simpa [Term.apps] using H.arrow_app h he₂ (H.H1_bound hG).1

/-- Validity of the child of Let/Suppose, before using its induction hypothesis. -/
theorem binder_valid (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hA : H.typing Sg U Γ A (.sort u)) (hx : Γ.fresh x)
    (exposed : H.whnf Sg U G = .pi A' B) (hAA : H.equal Sg U Γ A A') :
    H.WF Sg U (Γ.bind x A) ∧ H.IsProp Sg U (Γ.bind x A) (Term.openAt (.free x) 0 B) := by
  have hnorm := H.H5 hG
  rw [exposed] at hnorm
  have hpi := H.H4b hG hnorm
  have wfX : H.WF Sg U (Γ.bind x A) := .bind wf hx hA
  let y := (Γ.bind x A).freshName
  have hy : (Γ.bind x A).fresh y := Telescope.freshName_fresh _
  have hyΓ : Γ.fresh y := by
    intro hm; apply hy; simp only [Telescope.names, Telescope.bind, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil] at *
    exact Or.inl hm
  have absentY := H.absent_of_fresh hpi hyΓ
  have hyA : ¬ A'.occurs y := fun ho => absentY (Or.inl ho)
  have hyB : ¬ B.occurs y := fun ho => absentY (Or.inr ho)
  have gen := H.X2_pi hpi hyΓ hyA hyB
  have hA' := H.H4b hA hAA
  have hA'X := H.weaken_bind hA' wfX
  have wfXY : H.WF Sg U ((Γ.bind x A).bind y A') := .bind wfX hy hA'X
  have sub : (Γ.bind y A').Sublist ((Γ.bind x A).bind y A') := by
    apply List.Sublist.append
    · exact List.sublist_append_left _ _
    · exact List.Sublist.refl _
  have body := H.H2_type (gen.2.2 rfl) wfXY sub
  have vx : H.typing Sg U (Γ.bind x A) (.free x) A :=
    H.P0_var (e := ⟨x, A, none, none⟩) wfX (by simp [Telescope.bind]) rfl
  have vx' := H.H4a vx (H.H2_equal hAA wfX (List.sublist_append_left _ _))
  have body' := H.H3_type (Δ := []) (by simpa using body) vx'
  simp only [List.map_nil, List.append_nil, Telescope.subst, Term.subst_open B hyB] at body'
  exact ⟨wfX, body'⟩

/-- The shared Let/Suppose argument. The temporary name comes from a strictly
larger telescope, so it cannot collide with either the old entries or x. -/
theorem binder_case (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hA : H.typing Sg U Γ A (.sort u)) (hx : Γ.fresh x)
    (exposed : H.whnf Sg U G = .pi A' B) (hAA : H.equal Sg U Γ A A')
    (ih : H.WF Sg U (Γ.bind x A) → H.IsProp Sg U (Γ.bind x A) (Term.openAt (.free x) 0 B) →
      H.typing Sg U (Γ.bind x A) e (Term.openAt (.free x) 0 B)) :
    H.typing Sg U Γ (Term.lambda x A e) G := by
  have hv := binder_valid wf hG hA hx exposed hAA
  have hnorm := H.H5 hG
  rw [exposed] at hnorm
  have hpi := H.H4b hG hnorm
  have wfX := hv.1
  have body' := hv.2
  have he := ih wfX body'
  have hl := H.P0_lam hx he
  have hxB : ¬ B.occurs x := fun ho => H.absent_of_fresh hpi hx (Or.inr ho)
  simp only [Term.all, Term.close_open B hxB] at hl
  have domainEq : H.equal Sg U Γ (.pi A' B) (.pi A B) := by
    exact H.H4_congr (C := .piDomain .hole B) hpi (by simpa [TermContext.binders] using H.H4_symm hAA)
  exact H.H4a hl (H.H4_trans (H.H4_symm domainEq) (H.H4_symm hnorm))

theorem Let (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hA : H.IsType Sg U Γ A) (hx : Γ.fresh x)
    (exposed : H.whnf Sg U G = .pi A' B) (hAA : H.equal Sg U Γ A A')
    (ih : H.WF Sg U (Γ.bind x A) → H.IsProp Sg U (Γ.bind x A) (Term.openAt (.free x) 0 B) →
      H.typing Sg U (Γ.bind x A) e (Term.openAt (.free x) 0 B)) :
    H.typing Sg U Γ (Term.lambda x A e) G := by
  obtain ⟨u, hu⟩ := hA
  exact binder_case wf hG hu hx exposed hAA ih

theorem Suppose (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (r : Reading H L Sg U Γ true φ (some .prop) F) (hx : Γ.fresh h)
    (exposed : H.whnf Sg U G = .pi F' B) (hFF : H.equal Sg U Γ F F')
    (ih : H.WF Sg U (Γ.bind h F) → H.IsProp Sg U (Γ.bind h F) (Term.openAt (.free h) 0 B) →
      H.typing Sg U (Γ.bind h F) e (Term.openAt (.free h) 0 B)) :
    H.typing Sg U Γ (Term.lambda h F e) G :=
  binder_case wf hG r.typed hx exposed hFF ih

theorem eq_head (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hA : H.typing Sg U Γ A (.sort u)) :
    H.typing Sg U Γ (.app (Builtin.eq.term [u]) A) (Term.arrow A (Term.arrow A .prop)) := by
  have hc := H.P0_const s.wellFormed wf (s.ruleConstants .eq u (H.H1_level hA).2)
  have ha := H.P0_app hc hA
  simpa [Builtin.type, Builtin.term, Builtin.name, Term.all, Term.arrow, Term.close,
    Term.openAt, Builtin.eqTerm, Term.apps, Term.prop] using ha

theorem eq_prop (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hA : H.typing Sg U Γ A (.sort u))
    (ha : H.typing Sg U Γ a A) (hb : H.typing Sg U Γ b A) :
    H.IsProp Sg U Γ (Builtin.eqTerm u A a b) := by
  have lca := (H.H1_bound hA).1
  have heq := eq_head s wf hA
  have h₁ := H.arrow_app heq ha (show (Term.arrow A .prop).locallyClosedAt 0 from ⟨lca, trivial⟩)
  simpa [Builtin.eqTerm, Term.apps] using H.arrow_app h₁ hb (show Term.prop.locallyClosedAt 0 from trivial)

theorem refl_typed (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hA : H.typing Sg U Γ A (.sort u))
    (ha : H.typing Sg U Γ a A) :
    H.typing Sg U Γ (Term.apps (Builtin.refl.term [u]) [A, a]) (Builtin.eqTerm u A a a) := by
  have hc := H.P0_const s.wellFormed wf (s.ruleConstants .refl u (H.H1_level hA).2)
  have h₁ := H.P0_app hc hA
  have h₂ := H.P0_app h₁ ha
  have lcA := (H.H1_bound hA).1
  simpa [Builtin.type, Builtin.term, Builtin.name, Term.all, Term.arrow, Term.close,
    Term.openAt, Builtin.eqTerm, Term.apps, Term.prop, Term.open_of_closed A lcA] using h₂

theorem letDef_valid (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hd : H.typing Sg U Γ d A) (hA : H.typing Sg U Γ A (.sort u)) (hx : Γ.fresh x)
    (hh : (Γ.define x A d).fresh h) :
    H.WF Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d)) ∧
    H.IsProp Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d)) G := by
  have wf₁ : H.WF Sg U (Γ.define x A d) := .define wf hx hd
  have sub : Γ.Sublist (Γ.define x A d) := List.sublist_append_left _ _
  have vx : H.typing Sg U (Γ.define x A d) (.free x) A :=
    H.P0_var (e := ⟨x, A, some d, none⟩) wf₁ (by simp [Telescope.define]) rfl
  have hp := eq_prop s wf₁ (H.H2_type hA wf₁ sub) vx (H.H2_type hd wf₁ sub)
  have wf₂ : H.WF Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d)) := .bind wf₁ hh hp
  exact ⟨wf₂, H.H2_type hG wf₂ (List.Sublist.trans sub (List.sublist_append_left _ _))⟩

/-- LetDef uses local delta only under its let. The marked equation fact is
converted to an ordinary host binder by the host's mark-erasure contract. -/
theorem LetDef (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hd : H.typing Sg U Γ d A) (hA : H.typing Sg U Γ A (.sort u)) (hx : Γ.fresh x)
    (hh : (Γ.define x A d).fresh h)
    (ih : H.WF Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d)) →
      H.IsProp Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d)) G →
      H.typing Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d)) e G) :
    H.typing Sg U Γ (Term.lets x A d (Term.apps Builtin.note.term
      [Builtin.eqTerm u A (.free x) d, G, Term.apps (Builtin.refl.term [u]) [A, .free x],
        Term.lambda h (Builtin.eqTerm u A (.free x) d) e])) G := by
  let Γ₁ := Γ.define x A d
  let F := Builtin.eqTerm u A (.free x) d
  have wf₁ : H.WF Sg U Γ₁ := .define wf hx hd
  have sub : Γ.Sublist Γ₁ := List.sublist_append_left _ _
  have hA₁ := H.H2_type hA wf₁ sub
  have hd₁ := H.H2_type hd wf₁ sub
  have hG₁ := H.H2_type hG wf₁ sub
  have vx : H.typing Sg U Γ₁ (.free x) A :=
    H.P0_var (e := ⟨x, A, some d, none⟩) wf₁ (by simp [Γ₁, Telescope.define]) rfl
  have hF : H.IsProp Sg U Γ₁ F := eq_prop s wf₁ hA₁ vx hd₁
  have wf₂ : H.WF Sg U (Γ₁.mark h x F) := .bind wf₁ hh hF
  have hG₂ := H.H2_type hG₁ wf₂ (List.sublist_append_left _ _)
  have he := ih wf₂ hG₂
  have he' : H.typing Sg U (Γ₁.bind h F) e G := (H.marks_type (by
    simp [Telescope.mark, Telescope.bind, Γ₁, F])).mp he
  have hl := H.lambda_arrow hh hG₁ he'
  have hr := refl_typed s wf₁ hA₁ vx
  have eqxx := eq_prop s wf₁ hA₁ vx vx
  have delta : H.equal Sg U Γ₁ (.free x) d :=
    H.H4_local (e := ⟨x, A, some d, none⟩) wf₁ (by simp [Γ₁, Telescope.define]) rfl rfl
  have congr : H.equal Sg U Γ₁ (Builtin.eqTerm u A (.free x) (.free x)) F :=
    H.H4_congr (C := .appRight (Term.apps (Builtin.eq.term [u]) [A, .free x]) .hole)
      eqxx (by simpa [TermContext.binders] using delta)
  have hr' := H.H4a hr congr
  have hn := note_apply s wf₁ hF hG₁ hr' hl
  have ht := H.P0_let hx hn
  obtain ⟨v, hv⟩ := (H.X1 ht).2
  have zeta := H.H4_let hv
  have absent := H.absent_of_fresh hG hx
  have lcG := (H.H1_bound hG).1
  have zeta' : H.equal Sg U Γ (Term.lets x A d G) G := by
    simpa only [Term.lets, Term.close_of_absent G absent, Term.open_of_closed G lcG] using zeta
  exact H.H4a ht zeta'

end SoundCases
end Arta
