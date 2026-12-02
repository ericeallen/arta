import Arta.Binding

/-! The Choose, Take, Split cases of T1⁺. Child typing is supplied
only after its well-formed context and proposition-valued goal are established.
This module uses only the induction hypotheses for the actual children. -/
namespace Arta
open Term Telescope

namespace Term
theorem subst_self (t : Term) : subst x (.free x) t = t := by
  induction t with
  | bound | const | sort => rfl
  | free y => by_cases h : y = x <;> simp [subst, h]
  | app | pi | lam | letE => simp_all [subst]

theorem open_close (t : Term) (ht : t.locallyClosedAt n) :
    openAt a n (close x n t) = subst x a t := by
  induction t generalizing n with
  | bound i => simp only [locallyClosedAt] at ht; simp [close, openAt, subst, Nat.ne_of_lt ht]
  | free y => by_cases h : y = x <;> simp [close, openAt, subst, h]
  | const | sort => rfl
  | app f b ihf ihb => simp only [close, openAt, subst]; rw [ihf ht.1, ihb ht.2]
  | pi A B ihA ihB => simp only [close, openAt, subst]; rw [ihA ht.1, ihB ht.2]
  | lam A b ihA ihb => simp only [close, openAt, subst]; rw [ihA ht.1, ihb ht.2]
  | letE A v b ihA ihv ihb =>
    simp only [close, openAt, subst]; rw [ihA ht.1, ihv ht.2.1, ihb ht.2.2]
end Term

namespace ProofRuleSoundness
open JustificationSoundness.Binding JustificationSoundness.Spine
variable {H : Host} {L : Language H} {Sg : Signature}

theorem exists_head (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hA : H.typing Sg U Γ A (.sort u)) :
    H.typing Sg U Γ (.app (Builtin.exists.term [u]) A)
      (Term.arrow (Term.arrow A .prop) .prop) := by
  have hc := H.P0_const s.wellFormed wf (s.ruleConstants .exists u (H.H1_level hA).2)
  simpa [Builtin.type, Builtin.term, Builtin.name, Term.all, Term.arrow,
    Term.close, Term.openAt, Term.prop] using H.P0_app hc hA

theorem exists_prop (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hA : H.typing Sg U Γ A (.sort u)) (hP : H.typing Sg U Γ P (Term.arrow A .prop)) :
    H.IsProp Sg U Γ (Builtin.existsTerm u A P) := by
  simpa [Builtin.existsTerm, Term.apps] using
    H.arrow_app (exists_head s wf hA) hP (show Term.prop.locallyClosedAt 0 from trivial)

/-- X2(c) is used at the exact universe instance exposed by the goal. -/
theorem exists_generation (s : Setup H L Sg U)
    (ht : H.IsProp Sg U Γ (Builtin.existsTerm u A P)) :
    H.typing Sg U Γ A (.sort u) ∧ H.typing Sg U Γ P (Term.arrow A .prop) := by
  have instanceScope : (Builtin.exists.term [u]).levelsWF U := (H.H1_level ht).1.1.1
  have hd : GenerationHeadType Sg U Γ (Builtin.exists.term [u]) (Builtin.exists.type u) :=
    Or.inl ⟨Builtin.exists.name, [u], rfl, s.ruleConstants .exists u (instanceScope u (.head _))⟩
  have shape : HasBinders 2 (Builtin.exists.type u) := .succ (.succ .zero)
  have ha := H.X2_spine (as := [A, P]) hd shape ht 0 (by simp : 0 < [A, P].length)
    (.sort u) _ rfl
  have hp := H.X2_spine (as := [A, P]) hd shape ht 1 (by simp : 1 < [A, P].length)
    (Term.arrow A .prop) .prop (by
      simp [productPrefix, Builtin.type, Term.all, Term.arrow, Term.close, Term.openAt, Term.prop])
  exact ⟨ha, hp⟩

theorem take_valid (s : Setup H L Sg U) (hG : H.IsProp Sg U Γ G)
    (exposed : H.whnf Sg U G = Builtin.existsTerm u A (.lam A₁ F))
    (hd : H.typing Sg U Γ d A) :
    H.WF Sg U Γ ∧ H.IsProp Sg U Γ (Term.openAt d 0 F) := by
  have norm := H.H5 hG
  rw [exposed] at norm
  have gen := exists_generation s (H.H4b hG norm)
  have app := H.arrow_app gen.2 hd (show Term.prop.locallyClosedAt 0 from trivial)
  exact ⟨(H.X1 hd).1, H.H4b app (H.H4_beta app)⟩

theorem take_head (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hA : H.typing Sg U Γ A (.sort u)) (hP : H.typing Sg U Γ P (Term.arrow A .prop))
    (hd : H.typing Sg U Γ d A) :
    H.typing Sg U Γ (Term.apps (Builtin.take.term [u]) [A, P, d])
      (Term.arrow (.app P d) (Builtin.existsTerm u A P)) := by
  have hc := H.P0_const s.wellFormed wf (s.ruleConstants .take u (H.H1_level hA).2)
  have h₁ := H.P0_app hc hA
  have h₂ := H.P0_app h₁ hP
  have lcA := (H.H1_bound hA).1
  have lcP := (H.H1_bound hP).1
  have h₂' : H.typing Sg U Γ (Term.apps (Builtin.take.term [u]) [A, P])
      (.pi A (Term.arrow (.app P (.bound 0)) (Builtin.existsTerm u A P))) := by
    simpa [Builtin.type, Builtin.term, Builtin.name, Builtin.existsTerm, Term.all,
      Term.arrow, Term.close, Term.openAt, Term.apps, Term.prop,
      Term.open_of_closed A lcA] using h₂
  have h₃ := H.P0_app h₂' hd
  simpa [Builtin.type, Builtin.term, Builtin.name, Builtin.existsTerm, Term.all,
    Term.arrow, Term.close, Term.openAt, Term.apps, Term.prop,
    Term.open_of_closed A lcA, Term.open_of_closed P lcP] using h₃

theorem Take (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (exposed : H.whnf Sg U G = Builtin.existsTerm u A (.lam A₁ F))
    (hd : H.typing Sg U Γ d A)
    (ih : H.WF Sg U Γ → H.IsProp Sg U Γ (Term.openAt d 0 F) →
      H.typing Sg U Γ e (Term.openAt d 0 F)) :
    H.typing Sg U Γ (Term.apps (Builtin.take.term [u]) [A, .lam A₁ F, d, e]) G := by
  have norm := H.H5 hG
  rw [exposed] at norm
  have hE := H.H4b hG norm
  have gen := exists_generation s hE
  have app := H.arrow_app gen.2 hd (show Term.prop.locallyClosedAt 0 from trivial)
  have beta := H.H4_beta app
  have he := ih wf (H.H4b app beta)
  have ht := H.arrow_app (take_head s wf gen.1 gen.2 hd) (H.H4a he (H.H4_symm beta))
    (H.H1_bound hE).1
  exact H.H4a (by simpa [Term.apps] using ht) (H.H4_symm norm)

theorem predicate_typed (hx : Γ.fresh x) (hF : H.IsProp Sg U (Γ.bind x A) F) :
    H.typing Sg U Γ (Term.lambda x A F) (Term.arrow A .prop) := by
  simpa [Term.all, Term.arrow, Term.close, Term.prop] using H.P0_lam hx hF

theorem choose_valid (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hA : H.typing Sg U Γ A (.sort u)) (hx : Γ.fresh x)
    (hF : H.IsProp Sg U (Γ.bind x A) F) (hh : (Γ.bind x A).fresh h) :
    (H.WF Sg U Γ ∧ H.IsProp Sg U Γ (Builtin.existsTerm u A (Term.lambda x A F))) ∧
    (H.WF Sg U ((Γ.bind x A).bind h F) ∧ H.IsProp Sg U ((Γ.bind x A).bind h F) G) := by
  have wfX : H.WF Sg U (Γ.bind x A) := .bind wf hx hA
  have wfH : H.WF Sg U ((Γ.bind x A).bind h F) := .bind wfX hh hF
  exact ⟨⟨wf, exists_prop s wf hA (predicate_typed hx hF)⟩,
    wfH, H.H2_type hG wfH
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))⟩

theorem choose_head (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hA : H.typing Sg U Γ A (.sort u)) (hP : H.typing Sg U Γ P (Term.arrow A .prop))
    (hG : H.IsProp Sg U Γ G) :
    H.typing Sg U Γ (Term.apps (Builtin.choose.term [u]) [A, P, G])
      (Term.arrow (Builtin.existsTerm u A P)
        (Term.arrow (.pi A (Term.arrow (.app P (.bound 0)) G)) G)) := by
  have hc := H.P0_const s.wellFormed wf (s.ruleConstants .choose u (H.H1_level hA).2)
  have h₁ := H.P0_app hc hA
  have h₂ := H.P0_app h₁ hP
  have h₃ := H.P0_app h₂ hG
  have lcA := (H.H1_bound hA).1
  have lcP := (H.H1_bound hP).1
  simpa [Builtin.type, Builtin.term, Builtin.name, Builtin.existsTerm,
    Term.all, Term.arrow, Term.close, Term.openAt, Term.apps, Term.prop,
    Term.open_of_closed A lcA, Term.open_of_closed P lcP] using h₃

theorem Choose (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hA : H.typing Sg U Γ A (.sort u)) (hx : Γ.fresh x)
    (hF : H.IsProp Sg U (Γ.bind x A) F) (hh : (Γ.bind x A).fresh h)
    (ihO : H.WF Sg U Γ → H.IsProp Sg U Γ (Builtin.existsTerm u A (Term.lambda x A F)) →
      H.typing Sg U Γ e₁ (Builtin.existsTerm u A (Term.lambda x A F)))
    (ihP : H.WF Sg U ((Γ.bind x A).bind h F) → H.IsProp Sg U ((Γ.bind x A).bind h F) G →
      H.typing Sg U ((Γ.bind x A).bind h F) e₂ G) :
    H.typing Sg U Γ (Term.apps (Builtin.choose.term [u])
      [A, Term.lambda x A F, G, e₁, Term.lambda x A (Term.lambda h F e₂)]) G := by
  have hv := choose_valid s wf hG hA hx hF hh
  have he₁ := ihO hv.1.1 hv.1.2
  have he₂ := ihP hv.2.1 hv.2.2
  have wfX : H.WF Sg U (Γ.bind x A) := .bind wf hx hA
  have hGX := H.weaken_bind hG wfX
  have hP := predicate_typed hx hF
  have hPX := H.weaken_bind hP wfX
  have vx : H.typing Sg U (Γ.bind x A) (.free x) A :=
    H.P0_var (e := ⟨x, A, none, none⟩) wfX (by simp [Telescope.bind]) rfl
  have hpApp := H.arrow_app hPX vx (show Term.prop.locallyClosedAt 0 from trivial)
  have beta : H.equal Sg U (Γ.bind x A) (.app (Term.lambda x A F) (.free x)) F := by
    simpa only [Term.lambda, Term.open_close F (H.H1_bound hF).1, Term.subst_self] using
      H.H4_beta hpApp
  have domain : H.IsProp Sg U Γ
      (Term.all x A (Term.arrow (.app (Term.lambda x A F) (.free x)) G)) :=
    H.P0_piProp hx hA (H.arrow_prop wfX hpApp hGX hh)
  have congr : H.equal Sg U Γ
      (Term.all x A (Term.arrow (.app (Term.lambda x A F) (.free x)) G))
      (Term.all x A (Term.arrow F G)) :=
    H.H4_congr (b := F) (C := .piBody x A (.piDomain .hole G)) domain
      (by simpa [TermContext.binders, Telescope.bind] using beta)
  have hl := H.P0_lam hx (H.lambda_arrow hh hGX he₂)
  have hl' := H.H4a hl (H.H4_symm congr)
  have hxP := H.absent_of_fresh hP hx
  have hxG := H.absent_of_fresh hG hx
  have rawEq (P : Term) (absentP : ¬ P.occurs x) :
      (Term.all x A (Term.arrow (.app P (.free x)) G)) =
      (.pi A (Term.arrow (.app P (.bound 0)) G)) := by
    simp only [Term.all, Term.arrow, Term.close, ite_true,
      Term.close_of_absent P absentP, Term.close_of_absent G hxG]
  have hlRaw := hl'
  rw [rawEq _ hxP] at hlRaw
  have domainRaw := domain
  rw [rawEq _ hxP] at domainRaw
  have hc := choose_head s wf hA hP hG
  have tail := H.arrow_app hc he₁ (show
      (Term.arrow (.pi A (Term.arrow (.app (Term.lambda x A F) (.bound 0)) G)) G).locallyClosedAt 0
      from ⟨(H.H1_bound domainRaw).1, Term.locallyClosedAt_mono G (H.H1_bound hG).1 (by omega)⟩)
  simpa [Term.apps] using H.arrow_app tail hlRaw (H.H1_bound hG).1

theorem pi_append (Ω Ξ : Telescope) (B : Term) : (Ω ++ Ξ).pi B = Ω.pi (Ξ.pi B) := by
  induction Ω with
  | nil => rfl
  | cons d Ω ih => cases hv : d.value <;> simp [Telescope.pi, hv, ih]

/-- Abstract a proposition over its original context before weakening it to
the use site. This permits declaration names to coincide with ambient names. -/
theorem close_prop (wf : H.WF Sg U Δ) (noDefinitions : ∀ d ∈ Δ, d.value = none)
    (hF : H.IsProp Sg U Δ F) : H.IsProp Sg U [] (Δ.pi F) := by
  induction wf generalizing F with
  | nil => exact hF
  | @bind Δ x A u mark wf fresh hA ih =>
    have all := H.P0_piProp fresh hA (by
      exact (H.marks_type (by simp [Telescope.bind])).mp hF)
    have hp := ih (fun d hd => noDefinitions d (List.mem_append_left _ hd)) all
    simpa only [pi_append, Telescope.pi, Term.all] using hp
  | @define Δ x a A wf fresh ha ih =>
    have impossible := noDefinitions ⟨x, A, some a, none⟩ (by simp [Telescope.define])
    cases impossible

/-- A typed product proposition can be specialized at an argument without
requiring its declaration's original binder name to be fresh at the use site. -/
theorem specialize_prop (hpi : H.IsProp Sg U Γ (.pi A B))
    (ha : H.typing Sg U Γ a A) : H.IsProp Sg U Γ (Term.openAt a 0 B) := by
  let x := Γ.freshName
  have hx : Γ.fresh x := Telescope.freshName_fresh _
  have absent := H.absent_of_fresh hpi hx
  have hxA : ¬ A.occurs x := fun ho => absent (.inl ho)
  have hxB : ¬ B.occurs x := fun ho => absent (.inr ho)
  have body := (H.X2_pi hpi hx hxA hxB).2.2 rfl
  have body' := H.H3_type (x := x) (Δ := []) (by simpa using body) ha
  change H.typing Sg U Γ (Term.openAt a 0 B) Term.prop
  simpa only [Telescope.subst, List.map_nil, List.append_nil, Term.subst_open B hxB,
    Term.prop, Term.subst] using body'

/-- Generate the arguments once from a typed declared-head spine and use
their matching domains to specialize a proposition-valued product. -/
theorem specialize_parameters (h : SameDomains as.length T T')
    (head : GenerationHeadType Sg U Γ c T) (typed : H.typing Sg U Γ (Term.apps c as) V)
    (prop : H.IsProp Sg U Γ T') :
    ∃ R, productPrefix T' as = some R ∧ H.IsProp Sg U Γ R := by
  have prefixes : ∀ i, i ≤ as.length → ∃ R,
      productPrefix T' (as.take i) = some R ∧ H.IsProp Sg U Γ R := by
    intro i
    induction i with
    | zero => intro _; exact ⟨T', rfl, prop⟩
    | succ i ih =>
      intro hi
      obtain ⟨R, hp, hR⟩ := ih (by omega)
      obtain ⟨A, B, C, hs, ht⟩ := h.expose (as := as.take i) (by simp; omega)
      have heq : R = .pi A C := Option.some.inj (hp.symm.trans ht)
      subst R
      have hi' : i < as.length := by omega
      have ha := H.X2_spine head h.hasBinders typed i hi' A B hs
      have ha' : H.typing Sg U Γ as[i]! A := by simpa only [getElem!_pos as i hi'] using ha
      have htake : as.take (i + 1) = as.take i ++ [as[i]!] := by
        rw [List.take_add_one]
        simp [List.getElem?_eq_getElem hi', getElem!_pos as i hi']
      refine ⟨Term.openAt as[i]! 0 C, ?_, specialize_prop hR ha'⟩
      rw [htake, prefix_append, ht]; rfl
  simpa using prefixes as.length (by omega)

/-- Assemble Split's notes from the last continuation toward the first field.
The certificate at each index is in exactly that field's prefix context. -/
theorem notes_typed (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (plain : ∀ d ∈ Δ, d.value = none ∧ d.equationFor = none)
    (count : es.length = Δ.length)
    (fields : ∀ i, i < Δ.length →
      (Γ ++ Δ.take i).fresh Δ[i]!.name ∧
      H.IsProp Sg U (Γ ++ Δ.take i) Δ[i]!.type ∧
      H.typing Sg U (Γ ++ Δ.take i) es[i]! Δ[i]!.type)
    (s : Setup H L Sg U) (final : H.typing Sg U (Γ ++ Δ) t G) :
    H.typing Sg U Γ ((Δ.zip es).foldr (fun pair acc =>
      Term.apps Builtin.note.term [pair.1.type, G, pair.2,
        Term.lambda pair.1.name pair.1.type acc]) t) G := by
  induction Δ generalizing Γ es with
  | nil =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero count
    subst es
    simpa using final
  | cons d Δ ih =>
    cases es with
    | nil => simp at count
    | cons e es =>
      have hd := plain d (by simp)
      have head := fields 0 (by simp)
      simp only [List.take_zero, List.append_nil, List.getElem!_cons_zero] at head
      have dEq : d = ⟨d.name, d.type, none, none⟩ := by
        cases d; simp_all
      have ctx : Γ ++ [d] = Γ.bind d.name d.type := by rw [dEq]; rfl
      have wf' : H.WF Sg U (Γ.bind d.name d.type) := .bind wf head.1 head.2.1
      have tail : H.typing Sg U (Γ.bind d.name d.type)
          ((Δ.zip es).foldr (fun pair acc =>
            Term.apps Builtin.note.term [pair.1.type, G, pair.2,
              Term.lambda pair.1.name pair.1.type acc]) t) G := by
        apply ih wf' (H.weaken_bind hG wf') (fun f hf => plain f (by simp [hf]))
          (by simpa using count) (fun i hi => ?_)
          (by simpa only [← ctx, List.append_assoc, List.singleton_append] using final)
        have h := fields (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simpa only [List.take_succ_cons, List.getElem!_cons_succ, ← ctx,
          List.append_assoc, List.singleton_append] using h
      exact SoundCases.note_apply s wf head.2.1 hG head.2.2
        (H.lambda_arrow head.1 hG tail)

namespace SplitData
variable (d : SplitInstance H L Sg U Γ G parts)

def formalPrefix (i : Nat) : Telescope := d.unit.parameters ++ d.unit.fields.take i
def actualPrefix (i : Nat) : List Term :=
  d.parameters ++ (parts.take i).map (fun part => Term.free part.label)
def context (i : Nat) : Telescope := Γ ++ d.instantiated.take i

theorem count : d.instantiated.length = d.unit.fields.length := by
  rw [d.instantiatedExact, List.length_mapIdx]

theorem actual_count (hi : i ≤ d.unit.fields.length) :
    (actualPrefix d i).length = (formalPrefix d i).length := by
  have hp := d.labels
  simp only [actualPrefix, formalPrefix, List.length_append, List.length_map, List.length_take]
  rw [d.arity, Nat.min_eq_left (by omega), Nat.min_eq_left hi]

theorem plain : ∀ f ∈ d.instantiated, f.value = none ∧ f.equationFor = none := by
  intro f hf
  rw [d.instantiatedExact] at hf
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  simp only [List.getElem_mapIdx]
  trivial

theorem entry (hi : i < d.unit.fields.length) : d.instantiated[i]! =
    ⟨parts[i]!.label, Term.substMany ((d.unit.parameters.names.zip d.parameters) ++
      (d.unit.fields.names.zip ((parts.take i).map fun part => Term.free part.label)))
      d.unit.fields[i]!.type, none, none⟩ := by
  rw [d.instantiatedExact]
  simp [getElem!_def, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]

theorem names_take (_hi : i ≤ d.unit.fields.length) :
    Telescope.names (d.instantiated.take i) = (parts.take i).map SplitPart.label := by
  apply List.ext_getElem
  · simp only [Telescope.names, List.length_map, List.length_take, count, d.labels]
  · intro j hj hj'
    have hjI : j < d.instantiated.length := by simp only [Telescope.names,
      List.length_map, List.length_take] at hj; omega
    have hjF : j < d.unit.fields.length := by rw [← count]; exact hjI
    have hjP : j < parts.length := by rw [d.labels]; exact hjF
    simp only [Telescope.names, List.getElem_map, List.getElem_take] at *
    have h := congrArg Entry.name (entry d hjF)
    simpa only [getElem!_pos d.instantiated j hjI, getElem!_pos parts j hjP] using h

theorem fresh (hi : i < d.unit.fields.length) :
    (context d i).fresh d.instantiated[i]!.name := by
  rw [entry d hi]
  change parts[i]!.label ∉ (Γ ++ d.instantiated.take i).names
  rw [Telescope.names, List.map_append]
  change parts[i]!.label ∉ Γ.names ++ Telescope.names (d.instantiated.take i)
  rw [names_take d (by omega)]
  have hn := d.freshLabels
  have hiP : i < parts.length := by rw [d.labels]; exact hi
  have hm : parts[i]!.label ∈ parts.map SplitPart.label := by
    rw [getElem!_pos parts i hiP]; exact List.mem_map.mpr ⟨parts[i], List.getElem_mem hiP, rfl⟩
  have hnotΓ : parts[i]!.label ∉ Γ.names := by
    intro h
    exact (List.nodup_append.mp hn).2.2 _ h _ hm rfl
  have hnotTake : parts[i]!.label ∉ (parts.take i).map SplitPart.label := by
    have hnp := (List.nodup_append.mp hn).2.1
    intro h
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem h
    simp only [List.length_map, List.length_take] at hj
    have hji : j < i := by omega
    have hjP : j < parts.length := by omega
    have hjM : j < (parts.map SplitPart.label).length := by simpa using hjP
    have hiM : i < (parts.map SplitPart.label).length := by simpa using hiP
    have eql : (parts.map SplitPart.label)[j] = (parts.map SplitPart.label)[i] := by
      simpa [getElem!_pos parts i hiP] using hjEq
    have hjiEq := (List.getElem_inj hnp).mp eql
    omega
  exact fun hm => (List.mem_append.mp hm).elim hnotΓ hnotTake

theorem prefix_plain : ∀ f ∈ formalPrefix d i, f.value = none := by
  intro f hf
  apply d.unit.noDefinitions
  rcases List.mem_append.mp hf with hp | hf
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_of_mem_take hf)

theorem prefix_distinct : (formalPrefix d i).names.Nodup := by
  exact d.unit.distinct.sublist (List.Sublist.map _ (List.Sublist.append (List.Sublist.refl _)
    (List.take_sublist _ _)))

theorem fields_closed : ∀ f ∈ d.unit.fields, f.type.locallyClosedAt 0 := by
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hp := d.fieldProps i hi
  rw [getElem!_pos d.unit.fields i hi] at hp
  exact (H.H1_bound hp).1

theorem result_closed : d.unit.result.locallyClosedAt 0 := by
  apply apps_closed_of (.const d.unit.typeName d.unit.levels) d.unit.parameters.arguments trivial
  intro a ha
  simp only [Telescope.arguments, List.mem_filterMap] at ha
  obtain ⟨e, he, ha⟩ := ha
  split at ha
  · cases ha; trivial
  · cases ha

theorem constructor_prefix (_hi : i ≤ d.unit.fields.length) :
    d.unit.constructorType = (formalPrefix d i).pi (Telescope.pi (d.unit.fields.drop i) d.unit.result) := by
  simp only [SingleConstructor.constructorType, formalPrefix, pi_append]
  rw [← pi_append (d.unit.fields.take i) (d.unit.fields.drop i) d.unit.result, List.take_append_drop]

theorem env (hi : i ≤ d.unit.fields.length) :
    (formalPrefix d i).names.zip (actualPrefix d i) =
      d.unit.parameters.names.zip d.parameters ++
        d.unit.fields.names.zip ((parts.take i).map fun part => Term.free part.label) := by
  simp only [formalPrefix, actualPrefix, Telescope.names, List.map_append]
  rw [List.zip_append (by simpa [Telescope.names] using d.arity.symm)]
  congr 1
  have hcount : ((parts.take i).map (fun part => Term.free part.label)).length = i := by
    have hp := d.labels
    simp [List.length_take, Nat.min_eq_left (show i ≤ parts.length by omega)]
  rw [List.map_take]
  have zip_take (xs : List Name) (ys : List Term) (n : Nat) (hy : ys.length ≤ n) :
      (xs.take n).zip ys = xs.zip ys := by
    induction xs generalizing ys n with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        cases n with
        | zero => simp at hy
        | succ n => simpa using ih ys n (by simpa using hy)
  exact zip_take _ _ i (by omega)

theorem domains (hi : i ≤ d.unit.fields.length) :
    SameDomains (actualPrefix d i).length d.unit.constructorType
      ((formalPrefix d i).pi B) := by
  rw [actual_count d hi, constructor_prefix d hi]
  exact same_domains_pi _ (prefix_plain d)

theorem constructor_head : GenerationHeadType Sg U Ξ (.const d.unit.constructor d.unit.levels)
    d.unit.constructorType :=
  .inl ⟨_, _, rfl, d.constructorDeclared⟩

theorem field_prop (hi : i < d.unit.fields.length) (wf : H.WF Sg U (context d i))
    (hc : H.typing Sg U (context d i)
      (Term.apps (.const d.unit.constructor d.unit.levels) (actualPrefix d i)) R) :
    H.IsProp Sg U (context d i) d.instantiated[i]!.type := by
  have hF := d.fieldProps i hi
  have form := close_prop (H.X1 hF).1 (prefix_plain d) hF
  have form' := H.H2_type form wf (List.nil_sublist _)
  have hd := domains d (i := i) (B := d.unit.fields[i]!.type) (by omega)
  obtain ⟨T, hT, prop⟩ := specialize_parameters hd (constructor_head d) hc form'
  have closed := (apps_closed _ _ (H.H1_bound hc).1).2
  have reduce := prefix_pi (formalPrefix d i) (actualPrefix d i)
    (prefix_plain d) (prefix_distinct d) (H.H1_bound hF).1 (actual_count d (by omega)) closed
  have eqT : T = Term.substMany ((formalPrefix d i).names.zip (actualPrefix d i))
      d.unit.fields[i]!.type := Option.some.inj (hT.symm.trans reduce)
  rw [eqT, env d (by omega)] at prop
  rw [entry d hi]
  exact prop

theorem exposed_field (hi : i < d.unit.fields.length)
    (hc : H.typing Sg U (context d i)
      (Term.apps (.const d.unit.constructor d.unit.levels) (actualPrefix d i)) R) :
    ∃ B, productPrefix d.unit.constructorType (actualPrefix d i) =
      some (.pi d.instantiated[i]!.type B) := by
  have closed := (apps_closed _ _ (H.H1_bound hc).1).2
  have htail : (Telescope.pi (d.unit.fields.drop i) d.unit.result).locallyClosedAt 0 :=
    pi_closed _ (fun f hf => fields_closed d f (List.mem_of_mem_drop hf))
      (fun f hf => d.unit.noDefinitions f (List.mem_append_right _ (List.mem_of_mem_drop hf)))
      (result_closed d)
  have reduce := prefix_pi (formalPrefix d i) (actualPrefix d i)
    (prefix_plain d) (prefix_distinct d) htail (actual_count d (by omega)) closed
  rw [← constructor_prefix d (by omega), env d (by omega)] at reduce
  rw [List.drop_eq_getElem_cons hi] at reduce
  simp only [Telescope.pi, d.unit.noDefinitions _
    (List.mem_append_right _ (List.getElem_mem hi)), Term.all, Term.substMany] at reduce
  rw [entry d hi]
  exact ⟨_, by simpa only [getElem!_pos d.unit.fields i hi] using reduce⟩

theorem context_step (hi : i < d.unit.fields.length) : context d (i + 1) =
    (context d i).bind d.instantiated[i]!.name d.instantiated[i]!.type := by
  have hiI : i < d.instantiated.length := by rw [count]; exact hi
  simp only [context, Telescope.bind, List.take_add_one,
    List.getElem?_eq_getElem hiI, Option.toList_some, ← List.append_assoc]
  have hd : d.instantiated[i] =
      ⟨d.instantiated[i]!.name, d.instantiated[i]!.type, none, none⟩ := by
    simp only [getElem!_pos d.instantiated i hiI]
    have hp := plain d _ (List.getElem_mem hiI)
    cases h : d.instantiated[i]; simp_all
  rw [hd]

theorem actual_step (hi : i < d.unit.fields.length) : actualPrefix d (i + 1) =
    actualPrefix d i ++ [.free d.instantiated[i]!.name] := by
  have hiP : i < parts.length := by rw [d.labels]; exact hi
  rw [entry d hi]
  simp only [actualPrefix, List.take_add_one, List.getElem?_eq_getElem hiP,
    Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    getElem!_pos parts i hiP]

/-- Upward construction uses no child proof. Every prefix is well formed,
and its corresponding constructor prefix is already typed. -/
theorem prefix_valid (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (hi : i ≤ d.unit.fields.length) :
    H.WF Sg U (context d i) ∧ ∃ R,
      productPrefix d.unit.constructorType (actualPrefix d i) = some R ∧
      H.typing Sg U (context d i)
        (Term.apps (.const d.unit.constructor d.unit.levels) (actualPrefix d i)) R := by
  induction i with
  | zero =>
    have norm := H.H5 hG
    rw [d.exposed] at norm
    have hc := H.P0_const s.wellFormed wf d.constructorDeclared
    have head : GenerationHeadType Sg U Γ (.const d.unit.typeName d.unit.levels) d.unit.typeType :=
      .inl ⟨_, _, rfl, d.typeDeclared⟩
    have hd : SameDomains d.parameters.length d.unit.typeType d.unit.constructorType := by
      rw [d.arity]
      exact same_domains_pi d.unit.parameters
        (fun e he => d.unit.noDefinitions e (List.mem_append_left _ he))
    obtain ⟨R, hR, hc⟩ := apply_parameters hd head (H.H4b hG norm) hc
    exact ⟨by simpa [context] using wf, R, by simpa [actualPrefix] using hR,
      by simpa [context, actualPrefix] using hc⟩
  | succ i ih =>
    obtain ⟨wfI, R, hR, hc⟩ := ih (by omega)
    have hi' : i < d.unit.fields.length := by omega
    have hF := field_prop d hi' wfI hc
    have hx := fresh d hi'
    have wf' : H.WF Sg U ((context d i).bind d.instantiated[i]!.name d.instantiated[i]!.type) :=
      .bind wfI hx hF
    obtain ⟨B, hB⟩ := exposed_field d hi' hc
    have eqR : R = .pi d.instantiated[i]!.type B := Option.some.inj (hR.symm.trans hB)
    subst R
    have var : H.typing Sg U ((context d i).bind d.instantiated[i]!.name d.instantiated[i]!.type)
        (.free d.instantiated[i]!.name) d.instantiated[i]!.type :=
      H.P0_var (e := ⟨d.instantiated[i]!.name, d.instantiated[i]!.type, none, none⟩)
        wf' (by simp [Telescope.bind]) rfl
    have next := H.P0_app (H.weaken_bind hc wf') var
    refine ⟨by simpa only [context_step d hi'] using wf',
      Term.openAt (.free d.instantiated[i]!.name) 0 B, ?_, ?_⟩
    · rw [actual_step d hi', prefix_append, hB]; rfl
    · rw [context_step d hi', actual_step d hi']
      simpa only [Term.apps, List.foldl_append, List.foldl_cons, List.foldl_nil] using next

theorem final (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G) :
    H.typing Sg U (Γ ++ d.instantiated)
      (Term.apps (.const d.unit.constructor d.unit.levels)
        (d.parameters ++ parts.map (fun part => Term.free part.label))) (H.whnf Sg U G) := by
  let n := d.unit.fields.length
  obtain ⟨wfN, R, hR, hc⟩ := prefix_valid d s wf hG (i := n) (by omega)
  have closed := (apps_closed _ _ (H.H1_bound hc).1).2
  have reduce := prefix_pi (formalPrefix d n) (actualPrefix d n)
    (prefix_plain d) (prefix_distinct d) (result_closed d) (actual_count d (by omega)) closed
  have hcType : d.unit.constructorType = (formalPrefix d n).pi d.unit.result := by
    simpa [n, Telescope.pi] using constructor_prefix d (i := n) (by omega)
  rw [← hcType, env d (by omega), substMany_result d.unit d.parameters d.arity] at reduce
  have eqR : R = Term.apps (.const d.unit.typeName d.unit.levels) d.parameters :=
    Option.some.inj (hR.symm.trans reduce)
  rw [eqR] at hc
  have hparts : parts.take n = parts := List.take_of_length_le (by rw [d.labels]; omega)
  have hinst : d.instantiated.take n = d.instantiated :=
    List.take_of_length_le (by rw [count]; omega)
  simpa only [context, actualPrefix, hparts, hinst, d.exposed] using hc

end SplitData

/-- Every immediate Split child is valid before its induction hypothesis is
used. This includes dependent fields and the empty constructor telescope. -/
theorem split_valid (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (d : SplitInstance H L Sg U Γ G parts) : ∀ i, i < parts.length →
    H.WF Sg U (Γ ++ d.instantiated.take i) ∧
      H.IsProp Sg U (Γ ++ d.instantiated.take i) d.instantiated[i]!.type := by
  intro i hi
  have hiF : i < d.unit.fields.length := by rw [← d.labels]; exact hi
  obtain ⟨wfI, R, _, hc⟩ := SplitData.prefix_valid d s wf hG (i := i) (by omega)
  exact ⟨wfI, SplitData.field_prop d hiF wfI hc⟩

theorem Split (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (hG : H.IsProp Sg U Γ G)
    (d : SplitInstance H L Sg U Γ G parts) (count : es.length = parts.length)
    (ih : ∀ i, i < parts.length →
      H.WF Sg U (Γ ++ d.instantiated.take i) →
      H.IsProp Sg U (Γ ++ d.instantiated.take i) d.instantiated[i]!.type →
      H.typing Sg U (Γ ++ d.instantiated.take i) es[i]! d.instantiated[i]!.type) :
    H.typing Sg U Γ (d.assembled es) G := by
  have norm := H.H5 hG
  have hnorm := H.H4b hG norm
  have fields : ∀ i, i < d.instantiated.length →
      (Γ ++ d.instantiated.take i).fresh d.instantiated[i]!.name ∧
      H.IsProp Sg U (Γ ++ d.instantiated.take i) d.instantiated[i]!.type ∧
      H.typing Sg U (Γ ++ d.instantiated.take i) es[i]! d.instantiated[i]!.type := by
    intro i hi
    have hiF : i < d.unit.fields.length := by rw [← SplitData.count d]; exact hi
    have hiP : i < parts.length := by rw [d.labels]; exact hiF
    have valid := split_valid s wf hG d i hiP
    exact ⟨SplitData.fresh d hiF, valid.2, ih i hiP valid.1 valid.2⟩
  have assembled := notes_typed wf hnorm (SplitData.plain d)
    (by rw [count, d.labels, SplitData.count d]) fields s (SplitData.final d s wf hG)
  exact H.H4a assembled (H.H4_symm norm)

end ProofRuleSoundness
end Arta
