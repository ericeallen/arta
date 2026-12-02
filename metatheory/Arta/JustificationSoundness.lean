import Arta.Binding

/-! The J-Tuple and J-Closer branches of T1⁺, with binding and closure explicit.
These branch lemmas use only the induction hypotheses for their children. -/

namespace Arta
open Term Telescope

namespace Closure

/-- Replace each seed by its dependency closure, keeping the ambient signature. -/
theorem bind (h : Closure S seeds c)
    (hs : ∀ k, seeds k → Closure S seeds' k) : Closure S seeds' c := by
  induction h with
  | seed h => exact hs _ h
  | type _ hd hn hk ih => exact .type ih hd hn hk
  | value _ hd hn hv hk ih => exact .value ih hd hn hv hk
  | unit _ hd hn hd' hu ih => exact .unit ih hd hn hd' hu

end Closure

namespace JustificationSoundness

variable {H : Host} {L : Language H} {Sg : Signature}

/-- Component rules supply validity of their expected type before the
simultaneous induction hypothesis is applied, including for data components. -/
theorem component_type (d : Derivation H L Sg U ⟨Γ, .component b, A, e⟩) :
    H.IsType Sg U Γ A := by
  cases d with
  | A_ComponentTerm r => exact (H.X1 r.typed).2
  | A_Just hp _ => exact ⟨0, hp⟩


theorem fieldsAt_get (d : TupleInstance H L Sg U Γ ψ) (hi : i < d.unit.fields.length) :
    (d.fieldsAt es)[i]! = Term.substMany
      ((d.unit.parameters.names.zip d.parameters) ++ (d.unit.fields.names.zip (es.take i)))
      d.unit.fields[i]!.type := by
  simp [TupleInstance.fieldsAt, List.getElem?_eq_getElem hi, getElem!_pos d.unit.fields i hi]

/-- Typed field terms force the named field templates to be locally closed.
This follows from the actual component premises, without strengthening the
SingleConstructor metadata or assuming new scope fields. -/
theorem tuple_of_fields (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hψ : H.typing Sg U Γ ψ (.sort u)) (d : TupleInstance H L Sg U Γ ψ)
    (count : es.length = d.unit.fields.length)
    (typed : ∀ i (_hi : i < es.length), H.typing Sg U Γ es[i]! (d.fieldsAt es)[i]!) :
    H.typing Sg U Γ (d.assembled es) ψ := by
  have eq := H.H5 hψ
  rw [d.exposed] at eq
  have exposed := H.H4b hψ eq
  have hparams := (Binding.apps_closed _ _ (H.H1_bound exposed).1).2
  have hnP : ∀ e ∈ d.unit.parameters, e.value = none :=
    fun e he => d.unit.noDefinitions e (List.mem_append_left _ he)
  have hnF : ∀ e ∈ d.unit.fields, e.value = none :=
    fun e he => d.unit.noDefinitions e (List.mem_append_right _ he)
  have distinct : d.unit.parameters.names.Nodup ∧ d.unit.fields.names.Nodup ∧
      ∀ x ∈ d.unit.parameters.names, ∀ y ∈ d.unit.fields.names, x ≠ y := by
    apply List.nodup_append.mp
    simpa only [Telescope.names, List.map_append] using d.unit.distinct
  have hfields : ∀ e ∈ d.unit.fields, e.type.locallyClosedAt 0 := by
    intro e he
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
    have hi' : i < es.length := by omega
    have h := (H.H1_bound (typed i hi')).2
    rw [fieldsAt_get d hi] at h
    have hraw := Binding.substMany_closed_reflect _ h
    simpa only [getElem!_pos d.unit.fields i hi, heq] using hraw
  have hresult : d.unit.result.locallyClosedAt 0 := by
    apply Binding.apps_closed_of
    · trivial
    · intro a ha
      obtain ⟨e, he, hv⟩ := List.mem_filterMap.mp ha
      have he' : Term.free e.name = a := by simpa [hnP e he] using hv
      rw [← he']
      trivial
  have htail := Binding.pi_closed d.unit.fields hfields hnF hresult
  have hf := H.P0_const s.wellFormed wf d.constructorDeclared
  have hshape : Spine.SameDomains d.parameters.length d.unit.typeType d.unit.constructorType := by
    rw [d.arity]
    exact Spine.same_domains_pi _ hnP
  obtain ⟨R, hp, hf⟩ := Spine.apply_parameters hshape
    (Or.inl ⟨_, _, rfl, d.typeDeclared⟩) exposed hf
  have target := Spine.prefix_pi d.unit.parameters d.parameters hnP distinct.1 htail d.arity hparams
  have heq : R = Term.substMany (d.unit.parameters.names.zip d.parameters)
      (d.unit.fields.pi d.unit.result) := Option.some.inj (hp.symm.trans target)
  subst R
  have hσ : ∀ p ∈ d.unit.parameters.names.zip d.parameters, p.2.locallyClosedAt 0 := by
    intro p hp
    exact hparams p.2 (List.of_mem_zip hp).2
  have disjoint : ∀ x ∈ d.unit.fields.names,
      x ∉ (d.unit.parameters.names.zip d.parameters).map Prod.fst := by
    intro x hx hm
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
    exact distinct.2.2 p.1 (List.of_mem_zip hp).1 x hx hpx
  have applied := Spine.apply_fields d.unit.fields es hnF distinct.2.1 hfields hresult
    hσ disjoint count (fun i hi => by
      have hi' : i < d.unit.fields.length := by omega
      rw [← fieldsAt_get (es := es) d hi']
      exact typed i hi) hf
  rw [Spine.substMany_result d.unit d.parameters d.arity] at applied
  have final : H.typing Sg U Γ (d.assembled es)
      (Term.apps (.const d.unit.typeName d.unit.levels) d.parameters) := by
    simpa only [TupleInstance.assembled, Term.apps, List.foldl_append] using applied
  exact H.H4a final (H.H4_symm eq)

/-- The constant part of Sc needed by J-Closer. For definitions, X1 supplies
the typing of the annotation before H1 can bound its constants. -/
theorem entry_constants (wf : H.WF Sg U Γ) (he : e ∈ Γ)
    (hc : Telescope.mentionsConst e c) : SigContains Sg c := by
  induction wf with
  | nil => simp at he
  | @bind Γ x A u mark wf fresh typed ih =>
    rcases List.mem_append.mp he with he | he
    · exact ih he
    · have heq : e = ⟨x, A, none, mark⟩ := by simpa using he
      subst e
      rcases hc with hc | ⟨a, ha, _⟩
      · exact H.H1_const typed hc
      · cases ha
  | @define Γ x a A wf fresh typed ih =>
    rcases List.mem_append.mp he with he | he
    · exact ih he
    · have heq : e = ⟨x, A, some a, none⟩ := by simpa using he
      subst e
      rcases hc with hc | ⟨b, hb, hc⟩
      · obtain ⟨u, hA⟩ := (H.X1 typed).2
        exact H.H1_const hA hc
      · cases hb
        exact H.H1_const typed hc

/-- A closure selected from the ambient declarations is closed relative to
that same ambient signature, including entire declaration units. -/
theorem closer_closed (d : CloserInstance H L Sg U Γ κ ts ψ) :
    ClosedIn Sg d.signature := by
  intro c
  constructor
  · intro h
    apply (d.closes c).mpr
    exact h.bind (fun k hk => (d.closes k).mp hk)
  · exact fun h => .seed h

/-- The seed bounds used in the paper's step 3. The rule also records the
sublist directly; this lemma checks the independent closure argument. -/
theorem closer_constants (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hψ : H.typing Sg U Γ ψ (.sort u)) (d : CloserInstance H L Sg U Γ κ ts ψ)
    (hc : SigContains d.signature c) : SigContains Sg c := by
  apply (s.closed c).mp
  apply ((d.closes c).mp hc).bind
  intro k hk
  apply Closure.seed
  rcases hk with hb | ht | hr | hm
  · apply (s.closed k).mp
    exact hb.bind fun j hj => .seed (by
      rcases hj with hj | ⟨decl, hd, hn, _⟩
      · exact s.coreSubset j hj
      · exact ⟨decl, hd, hn⟩)
  · exact s.theories κ d.theory d.declared k ht
  · obtain ⟨hresult, _, _⟩ := (d.resultsExact k).mp hr
    obtain ⟨decl, hd, hn, _⟩ := hresult
    exact ⟨decl, hd, hn⟩
  · rcases (d.mentionedExact k).mp hm with hψk | ⟨e, he, hek⟩
    · exact H.H1_const hψ hψk
    · exact entry_constants wf (d.restricts.1.1.subset he) hek

end JustificationSoundness

namespace SoundCases

/-- J-Tuple assembles its components after each component rule establishes the
type validity required by its induction hypothesis. -/
theorem J_Tuple (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (hψ : H.typing Sg U Γ ψ (.sort u)) (d : TupleInstance H L Sg U Γ ψ)
    {es : List Term} {bs : List Component}
    (count : es.length = bs.length) (fields : bs.length = d.unit.fields.length)
    (ds : ∀ i (_hi : i < bs.length),
      Derivation H L Sg U ⟨Γ, .component bs[i]!, (d.fieldsAt es)[i]!, es[i]!⟩)
    (ih : ∀ i (_hi : i < bs.length), H.WF Sg U Γ → H.IsType Sg U Γ (d.fieldsAt es)[i]! →
      H.typing Sg U Γ es[i]! (d.fieldsAt es)[i]!) :
    H.typing Sg U Γ (d.assembled es) ψ := by
  apply JustificationSoundness.tuple_of_fields s wf hψ d (count.trans fields)
  intro i hi
  have hi' : i < bs.length := by omega
  exact ih i hi' wf (JustificationSoundness.component_type (ds i hi'))

/-- J-Closer uses X4 for the restricted signature, then weakens the signature and telescope. -/
theorem J_Closer (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (d : CloserInstance H L Sg U Γ κ ts ψ) (typed : H.typing d.signature U d.restricted e ψ) :
    H.typing Sg U Γ e ψ := by
  have swf := H.X4 s.wellFormed d.inOrder (JustificationSoundness.closer_closed d)
  have ambient := H.H2_sigType swf s.wellFormed d.inOrder typed
  exact H.H2_type ambient wf d.restricts.1.1

end SoundCases
end Arta
