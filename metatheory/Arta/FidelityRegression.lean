import Arta.Rules

/-! Regressions for the rules of the core calculus. -/
namespace Arta.FidelityRegression
open Term Telescope

/-- A local definition is never a fact, even when its type is a proposition. -/
theorem definition_not_fact (H : Host) (Sg : Signature) (x : Name) (P d : Term) :
    ¬ Language.isFact H Sg U [⟨x, P, some d, none⟩] x := by
  simp [Language.isFact]

theorem prop_definition (prop : H.IsProp Sg U [⟨x, P, some d, none⟩] P) :
    Language.isDefinition [⟨x, P, some d, none⟩] x ∧
    H.IsProp Sg U [⟨x, P, some d, none⟩] P ∧
    ¬ Language.isFact H Sg U [⟨x, P, some d, none⟩] x :=
  ⟨by simp [Language.isDefinition], prop, definition_not_fact H Sg x P d⟩

/-- Citing a definition as a fact is refused; the definition citation remains legal. -/
theorem definition_citation (L : Language H) :
    ¬ L.met Sg U [⟨x, P, some d, none⟩] ⟨.plain, [x], []⟩ (.free x) ∧
    L.met Sg U [⟨x, P, some d, none⟩] ⟨.plain, [], [.definition x]⟩ (.free x) := by
  constructor
  · intro met
    exact definition_not_fact H Sg x P d (met.1 x (by simp)).1
  · simp [Language.met, Language.isDefinition, Term.occurs]

/-- Bracket readings cannot put a definition in K, while restriction keeps it
unconditionally. T2(c)'s fact bound therefore does not classify it as a fact. -/
theorem closer_definition
    (call : CloserInstance H L Sg U [⟨x, P, some d, none⟩] κ ts ψ) :
    x ∉ call.facts ∧ ⟨x, P, some d, none⟩ ∈ call.restricted := by
  constructor
  · intro member
    exact definition_not_fact H Sg x P d ((call.factsExact x).mp member).1
  · exact call.restricts.1.2.1 _ (by simp) (Or.inl rfl)

private def visibilityLanguage (L : Language H) : Language H :=
  { L with binderVisibility := fun _ c => if c = .result 80 [] then [true] else [false] }

private def resultApplication (L : Language H) (r : Name) (slot : Option Argument) (a : Term)
    (declared : Declared Sg U r [] (Term.arrow P P))
    (result : Language.isResult H Sg r)
    (notEliminator : ∀ E ∈ L.eliminators, E.name ≠ r)
    (visibility : L.binderVisibility Sg (.result r []) = [slot.isSome]) :
    ApplicationInstance H L Sg U Γ (.result r []) ([slot].filterMap id) where
  headType := Term.arrow P P
  headDeclared := .inl ⟨r, [], rfl, declared⟩
  allowed := ⟨result, notEliminator⟩
  values := [a]
  slots := [slot]
  count := rfl
  written := rfl
  visibility := visibility.symm
  positions := by
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨_, _, rfl⟩

/-- Constants with identical erased types can both be applied, with one explicit
argument for the first and a recorded implicit argument for the second. -/
theorem colliding_types_distinct_visibility (L : Language H)
    (first : Declared Sg U 80 [] (Term.arrow P P))
    (second : Declared Sg U 81 [] (Term.arrow P P))
    (firstResult : Language.isResult H Sg 80) (secondResult : Language.isResult H Sg 81)
    (firstAllowed : ∀ E ∈ L.eliminators, E.name ≠ 80)
    (secondAllowed : ∀ E ∈ L.eliminators, E.name ≠ 81)
    (argument : H.typing Sg U Γ a P)
    (firstTyped : H.typing Sg U Γ (Term.apps (.const 80 []) [a]) Q)
    (secondTyped : H.typing Sg U Γ (Term.apps (.const 81 []) [a]) Q) :
    let L' := visibilityLanguage L
    ∃ (explicit : ApplicationInstance H L' Sg U Γ (.result 80 []) [.term (.supplied a)])
      (implicit : ApplicationInstance H L' Sg U Γ (.result 81 []) []),
      explicit.headType = implicit.headType ∧
      explicit.slots.map Option.isSome ≠ implicit.slots.map Option.isSome ∧
      Nonempty (Derivation H L' Sg U
        ⟨Γ, .just (.app (.result 80 []) [.term (.supplied a)]), Q,
          Term.apps (.const 80 []) [a]⟩) ∧
      Nonempty (Derivation H L' Sg U
        ⟨Γ, .just (.app (.result 81 []) []), Q, Term.apps (.const 81 []) [a]⟩) := by
  let L' := visibilityLanguage L
  let explicit := resultApplication (Γ := Γ) L' 80
    (some (.term (.supplied a))) a first firstResult firstAllowed rfl
  let implicit := resultApplication (Γ := Γ) L' 81
    none a second secondResult secondAllowed rfl
  refine ⟨explicit, implicit, rfl, by simp [explicit, implicit, resultApplication], ?_, ?_⟩
  · refine ⟨.J_App explicit ?_ firstTyped⟩
    · intro i hi arg A B slot exposed
      have : i = 0 := by simpa [explicit, resultApplication] using hi
      subst i
      have argEq : arg = .term (.supplied a) := by
        simpa [explicit, resultApplication] using slot.symm
      subst arg
      have domain : A = P := by
        have eq : Term.pi P P = .pi A B := by
          simpa [explicit, resultApplication, productPrefix, Term.arrow] using exposed
        exact (Term.pi.inj eq).1.symm
      subst A
      exact .A_Term (.suppliedAt argument)
  · refine ⟨.J_App implicit ?_ secondTyped⟩
    · intro i hi arg A B slot
      have : i = 0 := by simpa [implicit, resultApplication] using hi
      subst i
      simp [implicit, resultApplication] at slot

/-- The paper's generation contract suffices to fill the Host field: no
generation on local definitions or short declared telescopes is requested. -/
def hostWithExactGeneration (H : Host)
    (generation : ∀ {Sg U Γ head T as T'},
      GenerationHeadType Sg U Γ head T → HasBinders as.length T →
      H.typing Sg U Γ (Term.apps head as) T' →
      ∀ i (hi : i < as.length) A B,
        productPrefix T (as.take i) = some (.pi A B) → H.typing Sg U Γ as[i] A) : Host :=
  { H with X2_spine := generation }

theorem definition_not_generation_head (x : Name) (P d T : Term) :
    ¬ GenerationHeadType [] U [⟨x, P, some d, none⟩] (.free x) T := by
  simp [GenerationHeadType, Declared]

/-- One leading binder does not license generation for a two-argument spine,
even if substituting its first argument could expose another product. -/
theorem short_spine_excluded : ¬ HasBinders 2 (.pi .prop (.bound 0)) := by
  intro shape
  cases shape with
  | succ rest => cases rest

namespace UniverseScope

/-- An escaped parameter inside a composite level excludes the instance from
lookup, typing, and transparent unfolding in every signature. -/
theorem escaped_instance (H : Host) (U : Nat) :
    let u := Level.imax (.succ .zero) (.max .zero (.param U))
    ¬ Declared Sg U c [u] A ∧ ¬ H.typing Sg U Γ (.const c [u]) A ∧
      ¬ H.equal Sg U Γ (.const c [u]) a := by
  intro u
  have escaped (scope : ∀ l ∈ [u], l.wf U) : False :=
    Nat.lt_irrefl U (scope u (.head _)).2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, scope, _⟩
    exact escaped scope
  · intro typed
    exact escaped (H.H1_level typed).1
  · intro equal
    obtain ⟨_, typed, _⟩ := H.equal_typed equal
    exact escaped (H.H1_level typed).1

private def polySort (arity : Nat) : Declaration :=
  ⟨0, arity, .sort (.succ (.param 0)), some (.sort (.param 0)), 0⟩

private theorem formed (H : Host)
    (sortRule : H.typing [] 1 [] (.sort (.param 0)) (.sort (.succ (.param 0)))) :
    H.SWF [polySort 1] :=
  SigWellFormed.transparent .nil (by simp [SigContains]) sortRule

/-- A monomorphic item can instantiate and unfold a declaration whose type
and body were checked with one parameter. -/
theorem polymorphic_in_monomorphic (H : Host)
    (sortRule : H.typing [] 1 [] (.sort (.param 0)) (.sort (.succ (.param 0)))) :
    H.typing [polySort 1] 0 [] (.const 0 [.zero]) (.sort 1) ∧
    H.equal [polySort 1] 0 [] (.const 0 [.zero]) .prop := by
  have scope : ∀ l ∈ [Level.zero], l.wf 0 := by simp [Level.wf]
  have wf := formed H sortRule
  exact ⟨H.P0_const wf .nil ⟨polySort 1, .head _, rfl, rfl, scope, rfl⟩,
    H.H4_const (d := polySort 1) wf .nil (.head _) rfl rfl scope⟩

private theorem declaration_type_scoped (H : Host) (wf : H.SWF Sg) :
    ∀ d ∈ Sg, d.type.levelsWF d.universeParams := by
  induction wf with
  | nil => simp
  | «opaque» _ _ typed ih | transparent _ _ typed ih =>
    intro d member
    rcases List.mem_append.mp member with old | last
    · exact ih d old
    · obtain rfl := List.mem_singleton.mp last
      first | exact (H.H1_level typed).1 | exact (H.H1_level typed).2

/-- Giving the same declaration zero parameters makes its signature ill formed. -/
theorem escaped_declaration (H : Host) : ¬ H.SWF [polySort 0] := fun wf =>
  Nat.lt_irrefl 0 (declaration_type_scoped H wf _ (.head _))

private def image (U : Nat) (c : Name) (us : List Level) : Term :=
  if us = [.param U] then .bound 0 else .const c us

/-- A realization may return a dangling index at an illegal instance. At every
legal instance this realization keeps the original transparent constant. -/
theorem realization_boundary (H : FullHost)
    (sortRule : H.typing [] 1 [] (.sort (.param 0)) (.sort (.succ (.param 0)))) :
    Realization H.typing H.equal [polySort 1] [polySort 1] U [] [0] (image U) ∧
    ¬ H.typing [polySort 1] U [] (image U 0 [.param U]) A := by
  have wf := formed H.toHost sortRule
  have keeps (c : Name) (us : List Level) (scope : ∀ l ∈ us, l.wf U) :
      image U c us = .const c us := by
    apply if_neg
    rintro rfl
    exact Nat.lt_irrefl U (scope _ (.head _))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d _ us _ scope
    rw [keeps _ _ scope]
    exact ⟨trivial, fun _ h => h⟩
  · intro d member us arity scope
    obtain rfl := List.mem_singleton.mp member
    rw [keeps _ _ scope]
    exact H.P0_const wf .nil ⟨polySort 1, .head _, rfl, arity.symm, scope, rfl⟩
  · intro d member a us arity scope value
    obtain rfl := List.mem_singleton.mp member
    obtain rfl := Option.some.inj value
    rw [keeps _ _ scope]
    exact H.H4_const (d := polySort 1) wf .nil (.head _) rfl arity scope
  · intro d _ us _ scope _
    exact keeps _ _ scope
  · intro d _ us vs _ _ scopeUs scopeVs sourceEqual
    simpa only [keeps _ us scopeUs, keeps _ vs scopeVs] using sourceEqual
  · intro typed
    have closed := (H.H1_bound typed).1
    rw [show image U 0 [.param U] = .bound 0 from if_pos rfl] at closed
    exact Nat.lt_irrefl 0 closed

/-- A realization cannot distinguish 0 from max 0 0 when the source equates
the corresponding constant instances and the target distinguishes the two images. -/
theorem incongruent_images_excluded {typing equal : Signature → Nat → Telescope → Term → Term → Prop}
    (d : Declaration) (member : d ∈ S) (arity : d.universeParams = 1)
    (source : equal S 0 [] (.const d.name [.zero]) (.const d.name [.max .zero .zero]))
    (distinct : ¬ equal E 0 [] (.sort 1) (.pi (.sort 1) (.sort 1))) :
    ¬ Realization typing equal S E 0 units fixed
      (fun _ us => if us = [.zero] then .sort 1 else .pi (.sort 1) (.sort 1)) := by
  intro r
  have images := r.congruent d member [.zero] [.max .zero .zero] arity.symm arity.symm
    (by simp [Level.wf]) (by simp [Level.wf]) source
  exact distinct images

end UniverseScope
end Arta.FidelityRegression
