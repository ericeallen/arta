import Lean
namespace ArtaCore.Rule
universe u

theorem note {P G : Prop} (p : P) (k : P → G) : G := k p
theorem «suffices» {P G : Prop} (k : P → G) (p : P) : G := k p
theorem choose {A : Sort u} {P : A → Prop} {G : Prop}
    (p : ∃ x, P x) (k : ∀ x, P x → G) : G := p.elim k
theorem take {A : Sort u} {P : A → Prop} (a : A) (p : P a) : ∃ x, P x := ⟨a, p⟩
end ArtaCore.Rule
