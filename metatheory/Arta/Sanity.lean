import Arta.Soundness
namespace Arta
open Term
namespace Builtin

def polymorphic (b : Builtin) : Bool :=
  b == .exists || b == .choose || b == .take || b == .eq || b == .refl

def declaration (b : Builtin) : Declaration :=
  ⟨b.name, if b.polymorphic then 1 else 0, b.type (.param 0), none, b.name⟩

def all : List Builtin := [.note, .suffices, .choose, .take, .exists, .not, .false, .eq, .refl]
def signature : Signature := all.map declaration

/-- A finite signature supplies every in-scope universe instance required by the
statement. This guards against accidentally modeling schemes as fixed instances.
It is not a proof that this signature is well formed in any particular host. -/
theorem declared_instances (b : Builtin) (u : Level) (inScope : u.wf U) :
    Declared signature U b.name
      (if b = .exists ∨ b = .choose ∨ b = .take ∨ b = .eq ∨ b = .refl then [u] else []) (b.type u) := by
  refine ⟨b.declaration, ?_, rfl, ?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨b, by cases b <;> simp [all], rfl⟩
  · cases b <;> rfl
  · split <;> simp_all
  · cases b <;> simp [declaration, Builtin.type, Builtin.eqTerm, Builtin.existsTerm,
      Builtin.term, Builtin.name, Term.all, Term.arrow,
      Term.close, Term.instantiateLevels, Term.prop, Term.apps, Level.instantiate] <;> rfl
end Builtin

/-- The free replacement remains free under the inner binder. -/
theorem subst_preserves_free_replacement : Term.subst 40 (.free 41) (Term.lambda 41 .prop (.free 40)) =
    .lam .prop (.free 41) := rfl

/-- Closing a binder changes its own uses and keeps other names free. -/
theorem lambda_closes_only_binder : Term.lambda 40 .prop (.app (.free 40) (.free 41)) =
    .lam .prop (.app (.bound 0) (.free 41)) := rfl

/-- A hypothesis stating an equation receives no equation mark automatically. -/
theorem no_automatic_equation_mark : ¬ Telescope.equation [⟨40, .prop, some (.sort 1), none⟩,
    ⟨41, Builtin.eqTerm 1 .prop (.free 40) (.sort 1), none, none⟩] 40 41 := by
  simp [Telescope.equation]
end Arta
