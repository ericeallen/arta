import Arta.OutlinePositions
import Arta.OutlineEmbedding

namespace Arta.Outline
open Arta Term Telescope OutlineEmbedding

/-- Binding annotations are compared after erasing equation marks, which are
metadata and do not change the binders in the recorded host term. -/
def ChildPlacement {j : Judgment} (d : Derivation H L Sg U j) (i : ChildIndex d) :=
  {C : TermContext // C.fill (child d i).judgment.term = j.term ∧
    eraseMarks (child d i).judgment.context = eraseMarks j.context ++ C.binders}

def childPlacement {j : Judgment} (d : Derivation H L Sg U j) (i : ChildIndex d) :
    ChildPlacement d i := by
  cases d with
  | O_Block p met => exact ⟨.hole, rfl, by simp [child, TermContext.binders]⟩
  | @Have Γ φ F h R J e₁ p G e₂ m r fresh o dp used =>
    cases i with
    | false => exact ⟨.appLeft (.appRight (Term.apps Builtin.note.term [F, G]) .hole)
        (Term.lambda h F e₂), rfl, by simp [child, eraseMarks, TermContext.binders]⟩
    | true => exact ⟨.appRight (Term.apps Builtin.note.term [F, G, e₁]) (.lamBody h F .hole),
        rfl, by simp [child, eraseMarks, Telescope.bind, TermContext.binders]⟩
  | Show r eq o => exact ⟨.hole, rfl, by simp [child, TermContext.binders]⟩
  | @Suffices Γ φ F R J G e₁ p e₂ r o dp =>
    cases i with
    | false => exact ⟨.appLeft (.appRight (Term.apps Builtin.suffices.term [F, G]) .hole) e₂,
        rfl, by simp [child, TermContext.binders]⟩
    | true => exact ⟨.appRight (Term.apps Builtin.suffices.term [F, G, e₁]) .hole,
        rfl, by simp [child, TermContext.binders]⟩
  | @Let Γ domain A x G A' B p e r typed fresh exposed eq data dp =>
    exact ⟨.lamBody x A .hole, rfl,
      by simp [child, eraseMarks, Telescope.bind, TermContext.binders]⟩
  | @Suppose Γ φ F h G F' B p e r fresh exposed eq dp =>
    exact ⟨.lamBody h F .hole, rfl,
      by simp [child, eraseMarks, Telescope.bind, TermContext.binders]⟩
  | @Choose Γ domain A u x φ F h R J e₁ p G e₂ r typed fx formula fh o dp used =>
    cases i with
    | false => exact ⟨.appLeft (.appRight
        (Term.apps (Builtin.choose.term [u]) [A, Term.lambda x A F, G]) .hole)
        (Term.lambda x A (Term.lambda h F e₂)), rfl,
        by simp [child, TermContext.binders]⟩
    | true => exact ⟨.appRight
        (Term.apps (Builtin.choose.term [u]) [A, Term.lambda x A F, G, e₁])
        (.lamBody x A (.lamBody h F .hole)), rfl,
        by simp [child, eraseMarks, Telescope.bind, TermContext.binders, List.append_assoc]⟩
  | @Take G u A A₁ F Γ a d p e exposed r dp =>
    exact ⟨.appRight (Term.apps (Builtin.take.term [u]) [A, .lam A₁ F, d]) .hole,
      rfl, by simp [child, TermContext.binders]⟩
  | @LetDef Γ a d A x h u p G e r typed fx fh dp type =>
    exact ⟨.letBody x A d (.appRight
      (Term.apps Builtin.note.term [Builtin.eqTerm u A (.free x) d, G,
        Term.apps (Builtin.refl.term [u]) [A, .free x]])
      (.lamBody h (Builtin.eqTerm u A (.free x) d) .hole)), rfl,
      by simp [child, eraseMarks, Telescope.define, Telescope.mark, TermContext.binders,
        List.append_assoc]⟩
  | Split c length ps =>
    refine ⟨splitContext c _ i.val, splitContext_fill c _ length i.val i.isLt, ?_⟩
    simp [child, eraseMarks, splitContext_binders c _ length i.val i.isLt]
  | @Cases Γ G xs vs E bs armNames sideJ sideTerm R es c presence side length arms =>
    cases i with
    | inl t =>
      refine ⟨casesSideContext c sideTerm es, ?_, ?_⟩
      · simpa only [child, t.property.2.1] using
          casesSideContext_fill c es t.val.2.1 t.val.2.2 t.property.2.2
      · simp [child]
    | inr i =>
      refine ⟨casesArmContext c sideTerm es i.val,
        casesArmContext_fill c sideTerm es presence.2 i.val i.isLt, ?_⟩
      simp [child, eraseMarks, List.append_assoc]
  | O_Just _ _ => exact Empty.elim i
  | J_Term _ => exact Empty.elim i
  | J_App _ _ _ => exact Empty.elim i
  | J_Tuple _ _ _ _ => exact Empty.elim i
  | J_Closer _ _ _ _ => exact Empty.elim i
  | A_Term _ => exact Empty.elim i
  | A_Hole _ _ => exact Empty.elim i
  | A_Closer _ _ => exact Empty.elim i
  | A_ComponentTerm _ => exact Empty.elim i
  | A_Just _ _ => exact Empty.elim i

/-- The exact term context selected by this premise edge. This is data, not a
choice of an arbitrary occurrence with the same term. -/
def localContext {j : Judgment} (d : Derivation H L Sg U j) (i : ChildIndex d) : TermContext :=
  (childPlacement d i).val

def Position.context {root n : Node H L Sg U} : Position root n → TermContext
  | .root => .hole
  | .down p i => compose p.context (localContext _ i)

theorem position_fill {root n : Node H L Sg U} (p : Position root n) :
    p.context.fill n.judgment.term = root.judgment.term := by
  induction p with
  | root => rfl
  | down p i ih =>
    simp only [Position.context, compose_fill, localContext, (childPlacement _ i).property.1, ih]

theorem position_binders {root n : Node H L Sg U} (p : Position root n) :
    eraseMarks n.judgment.context = eraseMarks root.judgment.context ++ p.context.binders := by
  induction p with
  | root => simp [Position.context, TermContext.binders]
  | down p i ih =>
    exact (childPlacement _ i).property.2 |>.trans
      ((congrArg (fun Δ => Δ ++ (localContext _ i).binders) ih).trans
        (by simp only [Position.context, compose_binders, List.append_assoc]))

end Arta.Outline
