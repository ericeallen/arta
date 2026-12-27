import Arta

/-! Regression for the old Marks clause. In an empty telescope, define a fresh
name for a required constant. If typing survives marking the definition, X1
makes the resulting telescope well formed, although no constructor forms it. -/
namespace Arta.HostTest
open Term Telescope

/--
error: Tactic `rfl` failed: The left-hand side
  List.map Entry.unmark (define [] 0 prop Builtin.false.term)
is not definitionally equal to the right-hand side
  List.map Entry.unmark [{ name := 0, type := prop, value := some Builtin.false.term, equationFor := some 0 }]

H : Host
L : Language H
Sg : Signature
U : Nat
setup : Setup H L Sg U
typed :
  H ⟦Sg; U; [] ⊢
    const Builtin.false.name
      (if
          Builtin.false = Builtin.exists ∨
            Builtin.false = Builtin.choose ∨
              Builtin.false = Builtin.take ∨ Builtin.false = Builtin.eq ∨ Builtin.false = Builtin.refl then
        [0]
      else []) :
    Builtin.false.type⟧
named : H ⟦Sg; U; define [] 0 prop Builtin.false.term ⊢ free 0 : prop⟧
⊢ List.map Entry.unmark (define [] 0 prop Builtin.false.term) =
    List.map Entry.unmark [{ name := 0, type := prop, value := some Builtin.false.term, equationFor := some 0 }]
-/
#guard_msgs in
example {H : Host} {L : Language H} {Sg : Signature} {U : Nat} : ¬ Setup H L Sg U := by
  intro setup
  have typed := H.P0_const (Γ := []) setup.wellFormed .nil (setup.ruleConstants .false 0 trivial)
  have named : H.typing Sg U (Telescope.define [] 0 .prop Builtin.false.term) (.free 0) .prop :=
    H.P0_var (e := ⟨0, .prop, some Builtin.false.term, none⟩)
      (.define .nil (by simp [Telescope.fresh, Telescope.names]) typed) (by simp [Telescope.define]) rfl
  have marked : H.typing Sg U [⟨0, .prop, some Builtin.false.term, some 0⟩] (.free 0) .prop :=
    (H.marks_type (by rfl)).mp named
  have unmarked := (TelescopeLemmas.wf_named H (H.X1 marked).1 _ (List.mem_singleton_self _)).2.2
  exact Option.some_ne_none 0 (unmarked (by simp))

end Arta.HostTest
