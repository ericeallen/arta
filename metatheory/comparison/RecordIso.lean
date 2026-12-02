import Arta.Rules
import Arta.OutlineCloserAudit

/-! The two syntax records have the same components, in the same order, as the
products they replace. The round trips hold for any type of recursive child. -/
namespace Arta.RecordIso

private def packPart (p : Name × P) : SplitPart P := ⟨p.1, p.2⟩
private def unpackPart (p : SplitPart P) : Name × P := (p.label, p.proof)
private def packArm (a : Name × List Name × P) : CaseArm P := ⟨a.1, a.2.1, a.2.2⟩
private def unpackArm (a : CaseArm P) : Name × List Name × P := (a.caseName, a.binders, a.proof)

private theorem pack_unpack_part (p : SplitPart P) : packPart (unpackPart p) = p := rfl
private theorem unpack_pack_part (p : Name × P) : unpackPart (packPart p) = p := rfl
private theorem pack_unpack_arm (a : CaseArm P) : packArm (unpackArm a) = a := rfl
private theorem unpack_pack_arm (a : Name × List Name × P) : unpackArm (packArm a) = a := rfl

-- Reconstruct the discarded proof. Every later constructor field is independent of it.
private theorem absentOfAlignment (j : Option JustificationForm) (e q : Option Term)
    (presence : j.isSome = q.isSome ∧ e.isSome = q.isSome) (absent : q = none) :
    j = none ∧ e = none := by
  subst q
  cases j <;> cases e <;> simp_all

private def restoreAbsent (j : Option JustificationForm) (e q : Option Term)
    (h : j.isSome = q.isSome ∧ e.isSome = q.isSome) (w : W) :
    { _w : W // q = none → j = none ∧ e = none } := ⟨w, absentOfAlignment j e q h⟩

private theorem forget_restore_absent {j : Option JustificationForm} {e q : Option Term}
    (h : j.isSome = q.isSome ∧ e.isSome = q.isSome) (w : W) :
    (restoreAbsent j e q h w).val = w := rfl
private theorem restore_forget_absent {j : Option JustificationForm} {e q : Option Term}
    (h : j.isSome = q.isSome ∧ e.isSome = q.isSome)
    (w : { _w : W // q = none → j = none ∧ e = none }) :
    restoreAbsent j e q h w.val = w := rfl
end Arta.RecordIso

-- The archived anonymous examples became named regressions. These two types
-- acquire U, so pin their full propositions independently of the reviewed type changes.
namespace Arta.OutlineCloser

private theorem rawReadingRegression :
  ∀ {U : Nat} {H : Host} {L : Language H} {Sg : Signature} {call : CloserCall H L Sg U}
    {Γ : Telescope} {input : Input} {goal term : Term}
    (raw : Reading H L Sg U Γ false input (some goal) term),
    ¬ OwnsCloser H L Sg U (.J_Term raw) call := @Audit.raw_reading_owns_no_closer

private theorem blockRegression :
  ∀ {U : Nat} {H : Host} {L : Language H} {Sg : Signature} {call : CloserCall H L Sg U}
    {Γ : Telescope} {proof : Proof} {goal term : Term} {reason : Reason}
    (child : Derivation H L Sg U ⟨Γ, .proof proof, goal, term⟩) (met : L.met Sg U Γ reason term),
    ¬ ObligationOwnsCloser H L Sg U (.O_Block child met) call := @Audit.block_inherits_no_closer

end Arta.OutlineCloser
