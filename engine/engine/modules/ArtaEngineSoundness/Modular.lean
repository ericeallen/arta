import ArtaModules.Inert
import ConLeche.Verify.Cached.StreamIndex
import ConLeche.Verify.Driver.Reach

/-! Correspondence at the modular worker boundary. The proofs and the verification
libraries they use are outside the executable. -/
namespace ArtaEngineSoundness
open ConLeche ConLeche.Modular ConLeche.Cached ArtaModules

private theorem stored_iff (e : Env) (n : Name) :
    Stored e n ↔ ∃ c ∈ e.consts, c.toConstantVal.name = n := by
  simp [Stored, Env.find?, List.find?_isSome, ConstantInfo.name]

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
    exact ⟨c.own[k], by simp [BoundChapter.asModule], presentsOwn _ (e.offered k hk)⟩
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
    exact e.ordered ⟨k, by simpa [BoundChapter.asModule] using hk⟩
  · rw [same]
    exact ⟨_, checkDecls_of_jobs_from e.distinct e.jobs⟩

/-- The premise of the pinned modular model theorem holds through every checked position. -/
theorem development_localOk (g : CheckedDevelopment) (j : Nat) (hj : j < g.chapters.size) :
    LocalOk .verified natOpPinSets maxNatSizeDefault (development g.chapters) j :=
  localOk (by simp [development, hj]) (g.evidence ⟨j,hj⟩)

/-- info: 'ArtaEngineSoundness.localOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms localOk

/-- info: 'ArtaEngineSoundness.development_localOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms development_localOk

end ArtaEngineSoundness
