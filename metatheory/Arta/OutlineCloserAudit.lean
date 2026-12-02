import Arta.OutlineCloser

/-! Axiom audit and boundary examples for T2(c). -/

#print axioms Arta.OutlineCloser.closure_union
#print axioms Arta.OutlineCloser.CloserCall.free_restricted
#print axioms Arta.OutlineCloser.CloserCall.constant_bound
#print axioms Arta.OutlineCloser.OwnsCloser.context_eq
#print axioms Arta.OutlineCloser.ObligationOwnsCloser.not_block
#print axioms Arta.OutlineCloser.ObligationOwnsCloser.bounds

namespace Arta.OutlineCloser.Audit

variable {H : Host} {L : Language H} {Sg : Signature}
variable {call : CloserCall H L Sg U}

/-- Even if a raw term has exactly the same host syntax as a closer's result,
the raw-reading rule does not transfer ownership of that closer call. -/
theorem raw_reading_owns_no_closer (raw : Reading H L Sg U Γ false input (some goal) term) :
    ¬ OwnsCloser H L Sg U (.J_Term raw) call := by
  intro owns
  cases owns

/-- A block's inner slots must own their own calls; the enclosing slot cannot
inherit them, even if the block and the slot have identical contexts and terms. -/
theorem block_inherits_no_closer (child : Derivation H L Sg U ⟨Γ, .proof proof, goal, term⟩)
    (met : L.met Sg U Γ reason term) :
    ¬ ObligationOwnsCloser H L Sg U (.O_Block child met) call :=
  ObligationOwnsCloser.not_block child met

private def dependency : Declaration := ⟨10, 0, .const 11 [], none, 10⟩
private def signature : Signature := [dependency]

/-- A type dependency enters the left closure although it is in neither seed
set. Replacing T2's closure bound by a bound on seed membership is false. -/
theorem closure_contains_unlisted_dependency :
    (Closure signature (fun c => c = 10) 11 ∨
      Closure signature (fun c => c = 20) 11) ∧
    ¬ ((11 : Name) = 10 ∨ (11 : Name) = 20) := by
  constructor
  · apply closure_union.mp
    exact Closure.type (d := dependency) (Closure.seed (.inl rfl))
      (by simp [signature]) rfl rfl
  · decide

end Arta.OutlineCloser.Audit
