import Arta.JustificationSoundness
import Arta.ProofRuleSoundness
import Arta.CasesSoundness
/-! T1⁺ proves typing and child validity by simultaneous induction.
The statements for each judgment follow the induction. -/
namespace Arta
open Term Telescope

/-- Validity says that the telescope is well formed and the goal is a proposition. -/
def Valid (H : Host) (Sg : Signature) (U : Nat) (j : Judgment) : Prop :=
  H.WF Sg U j.context ∧ H.IsProp Sg U j.context j.goal

/-- The context and goal of this proof or obligation satisfy the validity invariant. -/
def ValidDerivation {j : Judgment} (_ : Derivation H L Sg U j) : Prop := Valid H Sg U j

/-- (I) refers to immediate proof/obligation premises of the given derivation, including the proof inside a block. -/
def ImmediateValidity {j : Judgment} (d : Derivation H L Sg U j) : Prop :=
  match d with
  | .O_Block p _ => ValidDerivation p
  | .Have _ _ o p _ => ValidDerivation o ∧ ValidDerivation p
  | .Show _ _ o => ValidDerivation o
  | .Suffices _ o p => ValidDerivation o ∧ ValidDerivation p
  | .Let _ _ _ _ _ _ p => ValidDerivation p
  | .Suppose _ _ _ _ p => ValidDerivation p
  | .Choose _ _ _ _ _ o p _ => ValidDerivation o ∧ ValidDerivation p
  | .Take _ _ p => ValidDerivation p
  | .LetDef _ _ _ _ p _ => ValidDerivation p
  | .Split _ _ ps => ∀ i hi, ValidDerivation (ps i hi)
  | .Cases _ _ side _ arms =>
      (∀ J e Q hJ he hQ, ValidDerivation (side J e Q hJ he hQ)) ∧
      (∀ i hi, ValidDerivation (arms i hi))
  | _ => True

/-- A proof or obligation requires a proposition, and the other judgments allow any well-sorted
type. -/
def Requirements (H : Host) (Sg : Signature) (U : Nat) (j : Judgment) : Prop :=
  H.WF Sg U j.context ∧ match j.subject with
  | .proof _ | .obligation _ _ => H.IsProp Sg U j.context j.goal
  | .just _ | .argument _ | .component _ => H.IsType Sg U j.context j.goal

/-- Simultaneous soundness. Each branch establishes child validity before using its induction hypotheses. -/
theorem simultaneous (s : Setup H L Sg U) {j : Judgment} (d : Derivation H L Sg U j) :
    Requirements H Sg U j → H.typing Sg U j.context j.term j.goal ∧ ImmediateValidity d := by
  induction d with
  | O_Just dj met ih =>
    intro h
    exact ⟨(ih ⟨h.1, 0, h.2⟩).1, trivial⟩
  | O_Block dp met ih =>
    intro h
    exact ⟨(ih h).1, h⟩
  | J_Term r =>
    intro _
    exact ⟨r.typed, trivial⟩
  | J_App inst args typed ih =>
    intro _
    exact ⟨typed, trivial⟩
  | J_Tuple inst count fields ds ih =>
    intro h
    obtain ⟨u, hψ⟩ := h.2
    exact ⟨SoundCases.J_Tuple s h.1 hψ inst count fields ds
      (fun i hi wf ht => (ih i hi ⟨wf, ht⟩).1), trivial⟩
  | J_Closer inst typed facts results =>
    intro h
    exact ⟨SoundCases.J_Closer s h.1 inst typed, trivial⟩
  | A_Term r =>
    intro _
    exact ⟨r.typed, trivial⟩
  | A_Hole data typed =>
    intro _
    exact ⟨typed, trivial⟩
  | A_Closer prop dj ih =>
    intro h
    exact ⟨(ih h).1, trivial⟩
  | A_ComponentTerm r =>
    intro _
    exact ⟨r.typed, trivial⟩
  | A_Just prop dj ih =>
    intro h
    exact ⟨(ih h).1, trivial⟩
  | Have r fresh o p used iho ihp =>
    intro h
    have hF := r.typed
    have wf' := WellFormed.bind (equationMark := none) h.1 fresh hF
    have hg' := H.weaken_bind h.2 wf'
    exact ⟨SoundCases.Have s h.1 h.2 r fresh
      (fun wf hp => (iho ⟨wf, hp⟩).1) (fun wf hp => (ihp ⟨wf, hp⟩).1),
      ⟨h.1, hF⟩, wf', hg'⟩
  | Show r eq o ih =>
    intro h
    exact ⟨SoundCases.Show h.2 h.1 r eq (fun wf hp => (ih ⟨wf, hp⟩).1), h.1, r.typed⟩
  | Suffices r o p iho ihp =>
    intro h
    have hFG := H.arrow_prop h.1 r.typed h.2 (Telescope.freshName_fresh _)
    exact ⟨SoundCases.Suffices s h.1 h.2 r (Telescope.freshName_fresh _)
      (fun wf hp => (iho ⟨wf, hp⟩).1) (fun wf hp => (ihp ⟨wf, hp⟩).1),
      ⟨h.1, hFG⟩, h.1, r.typed⟩
  | Let r type fresh exposed eq data p ih =>
    intro h
    obtain ⟨u, hA⟩ := type
    have hv := SoundCases.binder_valid h.1 h.2 hA fresh exposed eq
    exact ⟨SoundCases.binder_case h.1 h.2 hA fresh exposed eq
      (fun wf hp => (ih ⟨wf, hp⟩).1), hv⟩
  | Suppose r fresh exposed eq p ih =>
    intro h
    have hv := SoundCases.binder_valid h.1 h.2 r.typed fresh exposed eq
    exact ⟨SoundCases.Suppose h.1 h.2 r fresh exposed eq
      (fun wf hp => (ih ⟨wf, hp⟩).1), hv⟩
  | Choose domain type fx formula fh o p used iho ihp =>
    intro h
    have hv := ProofRuleSoundness.choose_valid s h.1 h.2 type fx formula.typed fh
    exact ⟨ProofRuleSoundness.Choose s h.1 h.2 type fx formula.typed fh
      (fun wf hp => (iho ⟨wf, hp⟩).1) (fun wf hp => (ihp ⟨wf, hp⟩).1), hv⟩
  | Take exposed r p ih =>
    intro h
    have hv := ProofRuleSoundness.take_valid s h.2 exposed r.typed
    exact ⟨ProofRuleSoundness.Take s h.1 h.2 exposed r.typed
      (fun wf hp => (ih ⟨wf, hp⟩).1), hv⟩
  | LetDef r typed fx fh p type ih =>
    intro h
    have hv := SoundCases.letDef_valid s h.1 h.2 typed type fx fh
    exact ⟨SoundCases.LetDef s h.1 h.2 typed type fx fh (fun wf hp => (ih ⟨wf, hp⟩).1), hv⟩
  | Split inst count ps ih =>
    intro h
    exact ⟨ProofRuleSoundness.Split s h.1 h.2 inst count
      (fun i hi wf hp => (ih i hi ⟨wf, hp⟩).1),
      fun i hi => ProofRuleSoundness.split_valid s h.1 h.2 inst i hi⟩
  | @Cases Γ G xs vs E bs armSyntax sideJ sideTerm R es inst presence side count arms ihside iharms =>
    intro h
    refine ⟨CasesSoundness.Cases s inst h.1 h.2 presence.2 ?_ ?_, ?_⟩
    · intro Q e hQ he wf hp
      cases hJ : sideJ with
      | none =>
        have hpresent := presence.1
        rw [hJ, hQ] at hpresent
        cases hpresent
      | some J => exact (ihside J e Q hJ he hQ ⟨wf, hp⟩).1
    · intro i hi wf hp
      exact (iharms i hi ⟨wf, hp⟩).1
    · constructor
      · intro J e Q hJ he hQ
        exact ⟨h.1, CasesSoundness.DisplayedTyping.sideGoal_prop inst hQ⟩
      · intro i hi
        exact CasesSoundness.arm_valid inst h.2 hi
/-- T1⁺(P). A proof of G assembles a host term of type G. -/
theorem T1_P (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H.IsProp Sg U Γ G)
    (d : Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)) : H ⟦Sg; U; Γ ⊢ e : G⟧ :=
  (simultaneous s d ⟨wf, goal⟩).1

/-- T1⁺(O). An obligation for ψ assembles a host term of type ψ. -/
theorem T1_O (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H.IsProp Sg U Γ ψ)
    (d : Derivation H L Sg U (Γ ⊢ₒ R ; J ⇐ ψ ⇝ e)) : H ⟦Sg; U; Γ ⊢ e : ψ⟧ :=
  (simultaneous s d ⟨wf, goal⟩).1

/-- T1⁺(J). A justification assembles a term of its expected type, at any sort. -/
theorem T1_J (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H ⟦Sg; U; Γ ⊢ ψ : .sort u⟧)
    (d : Derivation H L Sg U (Γ ⊢ⱼ j ⇒ e : ψ)) : H ⟦Sg; U; Γ ⊢ e : ψ⟧ :=
  (simultaneous s d ⟨wf, u, goal⟩).1

/-- T1⁺(A). An argument assembles a value of its expected type, including data types. -/
theorem T1_A (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H ⟦Sg; U; Γ ⊢ A : .sort u⟧)
    (d : Derivation H L Sg U (Γ ⊢ₐ a ⇒ e ⇐ A)) : H ⟦Sg; U; Γ ⊢ e : A⟧ :=
  (simultaneous s d ⟨wf, u, goal⟩).1

/-- T1⁺(A) for a tuple component. Its assembled value has the expected field type. -/
theorem T1_component (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H ⟦Sg; U; Γ ⊢ A : .sort u⟧)
    (d : Derivation H L Sg U (Γ ⊢ᵦ b ⇒ e ⇐ A)) : H ⟦Sg; U; Γ ⊢ e : A⟧ :=
  (simultaneous s d ⟨wf, u, goal⟩).1

/-- T1⁺(I). Every immediate proof or obligation of a proof node has a well-formed telescope
and a propositional goal. For an obligation containing a block, node_immediate gives the block case. -/
theorem T1_I (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H.IsProp Sg U Γ G)
    (d : Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)) : ImmediateValidity d :=
  (simultaneous s d ⟨wf, goal⟩).2
end Arta
