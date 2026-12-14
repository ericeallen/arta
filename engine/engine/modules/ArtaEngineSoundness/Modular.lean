import Lean.Elab.Command
import Lean.Util.CollectAxioms
import ArtaModules.Inert
import ConLeche.Verify.Cached.StreamIndex
import ConLeche.Verify.Driver.Reach

/-! # Bridging inert worker evidence to ConLeche's `LocalOk`

Bridge the executable `PLift` `Evidence` built by `ArtaModules.Inert` to ConLeche's modular
`LocalOk` predicate for one chapter (`localOk`) and for every position of a `CheckedDevelopment`
(`development_localOk`). This proof module is never linked into the `Worker` executable and pins
its axioms to `propext`, `Classical.choice`, and `Quot.sound`. -/
namespace ArtaEngineSoundness

/-! ## Structural axiom assertions

`#assert_axioms d [a₁, …, aₙ]` fails unless the axioms that `d` transitively depends on are exactly
`a₁, …, aₙ`, in any order, naming each extra and each missing axiom. It reads `Lean.collectAxioms`,
the data `#print axioms` renders, so a guard depends on the axiom set alone and not on how Lean prints
it: `#print axioms` renders each name with `MessageData.ofConstName`, which shortens it under an open
namespace, in an order and wording a toolchain may change. Mathlib's `assert_no_sorry`
(Mathlib/Util/AssertNoSorry.lean) checks `collectAxioms` the same way. The command is defined here,
in the soundness module that Models.lean imports, rather than in a file of its own, because the
release's file inventory is reviewed and a new engine file waits for that review. -/
section AxiomAssertions
open Lean Elab Command

/-- `#assert_axioms d [a₁, …, aₙ]`: the axioms of `d` are exactly `a₁, …, aₙ`. -/
syntax (name := assertAxioms) "#assert_axioms " ident " [" ident,* "]" : command

@[command_elab assertAxioms]
def elabAssertAxioms : CommandElab
  | `(#assert_axioms $decl:ident [$admitted:ident,*]) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
    let expected ← admitted.getElems.mapM fun a => liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    let actual ← collectAxioms name
    let sorted (names : Array Name) := (names.qsort Name.lt).toList
    let extra := sorted (actual.filter (!expected.contains ·))
    let missing := sorted (expected.filter (!actual.contains ·))
    let problems :=
      (if extra.isEmpty then [] else [m!"{name} depends on axioms not admitted: {extra}"]) ++
      (if missing.isEmpty then [] else [m!"{name} does not depend on admitted axioms: {missing}"])
    unless problems.isEmpty do throwError MessageData.joinSep problems "; "
  | _ => throwUnsupportedSyntax

end AxiomAssertions

open ConLeche ConLeche.Modular ConLeche.Cached ArtaModules

/-- Unfold `Stored e n` to existential membership in `e.consts`. -/
private theorem stored_iff (e : Env) (n : Name) :
    Stored e n ↔ ∃ c ∈ e.consts, c.toConstantVal.name = n := by
  simp only [Stored, Env.find?, ConstantInfo.name, List.find?_isSome, beq_iff_eq]

/-- Lift a verified `HomeRoute` plus presence in both `(dev i).context` and `(dev b).own` to
membership in ConLeche's `readsAlike dev i b` shared environment. -/
private theorem stored_agree {dev : Nat → Modular.Module} {i b : Nat} {n : Name}
    (here : Stored (dev i).context n) (home : Stored (dev b).own n)
    (route : HomeRoute dev i b n) : Stored (readsAlike dev i b) n := by
  classical
  have agree : Agree dev i b n := by
    cases route with
    | direct same => exact .same same
    | inherited stored lt same => exact .via stored lt (.same rfl) (.same same)
  obtain ⟨c, hc, hn⟩ := (stored_iff _ _).mp home
  apply (stored_iff _ _).mpr
  refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hn⟩
  simpa only [hn, decide_eq_true_eq, Stored] using And.intro here agree

/-- Prove that `presentation d` satisfies ConLeche's `Presents` relation against `d`, given that no
exported name collides with `reduceOpNames`. -/
private theorem presentsOwn (d : Declaration) (allowed : ∀ n ∈ declNames d, n ∉ reduceOpNames) :
    Presents (presentation d) d := by
  cases d with
  | thmDecl cv value => exact Or.inr ⟨rfl, allowed⟩
  | axiomDecl | defnDecl | opaqueDecl | indDecl | quotDecl =>
    exact Or.inl ⟨List.Perm.refl _, rfl⟩

/-- An inert worker's completion establishes every premise of the pinned LocalOk,
including the fold from the exact context and closure over projection tables and pin reads. -/
theorem localOk {dev : Nat → Modular.Module} {i : Nat} {c : BoundChapter}
    (same : dev i = c.asModule) (e : Evidence dev i c) :
    LocalOk .verified natOpPinSets maxNatSizeDefault dev i := by
  refine ⟨⟨?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    rw [same] at hd ⊢
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    exact ⟨c.own[k], by
      simp only [BoundChapter.asModule, Fin.getElem_fin, Array.mem_toList_iff, Array.getElem_mem], presentsOwn _ (e.offered k hk)⟩
  · rw [same]; exact e.below
  · rw [same]
    intro n hn
    obtain ⟨v, hv, hn'⟩ := (stored_iff _ _).mp hn
    exact e.source n (List.mem_map.mpr ⟨v, hv, hn'⟩)
  · rw [same]; exact e.distinct
  · intro d hd n hn
    rw [same] at hd ⊢
    exact (e.imported d hd n hn).1
  · rw [same]
    intro d hd n hn n' hn'
    exact (e.imported d hd n hn).2.1 n' hn'
  · intro d hd n hn
    rw [same] at hd
    rw [same]
    apply Driver.recordReads_scoped
    intro y hy
    obtain ⟨here, home, route⟩ := (e.imported d hd n hn).2.2 y hy
    exact stored_agree here home route
  · rw [same]
    intro k hk
    apply Driver.recordReads_scoped
    exact e.ordered ⟨k, by simpa only [BoundChapter.asModule, Fin.getElem_fin, Array.length_toList] using hk⟩
  · rw [same]
    exact ⟨_, checkDecls_of_jobs_from e.distinct e.jobs⟩

/-- The premise of the pinned modular model theorem holds through every checked position. -/
theorem development_localOk (g : CheckedDevelopment) (j : Nat) (hj : j < g.chapters.size) :
    LocalOk .verified natOpPinSets maxNatSizeDefault (development g.chapters) j :=
  localOk (by simp only [development, hj, getElem?_pos, Option.map_some, Option.getD_some, Fin.getElem_fin])
    (g.evidence ⟨j,hj⟩)

#assert_axioms localOk [propext, Classical.choice, Quot.sound]

#assert_axioms development_localOk [propext, Classical.choice, Quot.sound]

end ArtaEngineSoundness
