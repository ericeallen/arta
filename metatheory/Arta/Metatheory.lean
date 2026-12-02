import Arta.Outline

/-! The outline theorem over a host and a signature. First instantiate soundness with T1⁺,
then read the three conclusions separately or together as T2. Arta.Outline describes the
nodes, derivation paths, term locations and closer ownership used in these statements. -/
namespace Arta
open Term Telescope

/-- The proved T1⁺ clauses needed by T2, with no separate soundness premise. -/
theorem soundnessStatement (s : Setup H L Sg U) : Outline.SoundnessStatement H L Sg U :=
  ⟨T1_P s, T1_O s, fun d wf goal => T1_I s wf goal d⟩

/-- T2(a). At every proof or obligation position the selected subterm has its stated type. -/
theorem T2_a (s : Setup H L Sg U) {root n : Outline.Node H L Sg U}
    (π : Outline.Position root n) (kind : Outline.ProofOrObligation root.judgment)
    (valid : Valid H Sg U root.judgment) : Outline.PositionSound π :=
  Outline.T2_a (soundnessStatement s) π kind valid

/-- T2(b). Each obligation meets its reason, and each required continuation uses its witness or fact. -/
theorem T2_b {root n : Outline.Node H L Sg U} (π : Outline.Position root n) :
    Outline.ReasonMet n ∧ Outline.ContinuationUsed n.derivation :=
  Outline.T2_b π

/-- T2(c). A closer uses the facts and results permitted at the obligation that owns the call. -/
theorem T2_c {root n : Outline.Node H L Sg U} (π : Outline.Position root n)
    (owns : OutlineCloser.ObligationOwnsCloser H L Sg U n.derivation call) :
    Outline.CloserBounds n call :=
  Outline.T2_c π owns

/-- The complete outline theorem. All three conclusions hold at every position of the proof. -/
theorem T2 (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (proposition : H.IsProp Sg U Γ G) (d : Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)) :
    Outline.OutlineTheorem ⟨_, d⟩ :=
  Outline.T2 (soundnessStatement s) wf proposition d

end Arta
