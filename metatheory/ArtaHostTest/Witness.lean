import ArtaHostTest.Model

/-! A proof of False → False in the scope model. Suppose h : False, have
k : False by h, and use the one-arm identity eliminator with proof k.
The same context also supplies instances of the eliminator lemmas. -/
namespace Arta.ScopeModel
open Term Telescope TelescopeLemmas

def goal : Term := .pi F F
def underH := Telescope.bind [] 50 F
def underK := underH.bind 51 F
def plain : Reason := ⟨.plain, [], []⟩

theorem plainMet : language.met signature 0 Γ plain t :=
  ⟨by simp [plain], by simp [plain], by simp [plain]⟩

theorem reads : host.read signature 0 () () [] "False" (some .prop) = some F := by
  change readFalse signature 0 () () [] "False" (some .prop) = some F
  simp [readFalse]

theorem readValid : host.WF signature 0 [] ∧
    (∀ A, some Term.prop = some A → host.IsType signature 0 [] A) :=
  host.H6_wf reads

theorem F_prop : host.IsProp signature 0 [] F := host.H6_expected reads
theorem wfH : host.WF signature 0 underH :=
  .bind .nil (by simp [Telescope.fresh, names]) F_prop
theorem propH : host.IsProp signature 0 underH F :=
  host.H2_type F_prop wfH (List.nil_sublist _)
theorem wfK : host.WF signature 0 underK :=
  .bind wfH (by simp [underH, Telescope.fresh, names, Telescope.bind]) propH
theorem propK : host.IsProp signature 0 underK F :=
  host.H2_type F_prop wfK (List.nil_sublist _)

theorem goalProp : host.IsProp signature 0 [] goal :=
  host.P0_piProp (x := 50) (by simp [Telescope.fresh, names]) F_prop propH

theorem elimDeclared : Declared signature 0 elim.name elim.levels (elim.binders.pi elim.codomain) :=
  ⟨elimDecl, List.mem_cons_self .., rfl, rfl, (by intro l hl; cases hl), rfl⟩

theorem elimValid : elim.Valid := CasesRepresentation.named_valid

theorem elimNamed : Named elim.binders := by
  intro d hd
  have variableBinder := elimValid.2.2.1 d hd
  exact ⟨elimValid.1 d hd, by simp [variableBinder], by simp [variableBinder]⟩

theorem elimTyped : host.typing signature 0 [] (canonical elim) (displayedType elim) :=
  (D1 elim (setup 0).wellFormed elimDeclared elimNamed elimValid).2.2

theorem elimConditions : DeclarationConditions elim :=
  D4 (H := host) elim (shape_of_valid elim elimValid) elimTyped

theorem apart : DisjointNames underK elim.binders := by
  change ∀ x ∈ ([50, 51] : List Name), x ∉ [20, 21]
  decide

theorem elimInContext : host.typing signature 0 underK (canonical elim) (displayedType elim) :=
  (D2 elim wfK elimNamed elimValid apart elimTyped (ss := [])
    ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩).2

def arm : CaseArm Proof :=
  ⟨30, [], .show plain (.supplied F) (.just (.term (.supplied (.free 51))))⟩

/-- No target or side condition. The minor is the motive itself, so its arm
has no extra binders and proves exactly the original goal. -/
def splitCase : CasesInstance host language signature 0 underK F [] [] elim.name [] [arm] where
  declaration := elim
  registered := ⟨elim, List.mem_cons_self .., rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  declarationValid := elimValid
  declarationFresh := fun x binder localName => apart x localName binder
  nameMatches := rfl
  declared := elimDeclared
  parameters := []
  parameterRoles := rfl
  values := []
  parameterCount := ⟨rfl, rfl⟩
  parameterRead := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  targets := []
  targetsExact := rfl
  minorEntries := [⟨21, .free 20, none, none⟩]
  minorEntriesExact := rfl
  motiveType := .prop
  minors := [.free 20]
  minorsExact := rfl
  side := none
  sideExact := rfl
  canonical := TelescopeLemmas.canonical elim
  canonicalExact := rfl
  canonicalTyped := elimInContext
  motiveTypeExact := rfl
  sideProp := by simp
  motiveNotInSide := by simp
  targetCount := rfl
  distinctTargets := .nil
  targetVariables := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  forVariables := by simp
  dependents := []
  dependentExact := by simp [Dependents]
  delta := []
  deltaExact := rfl
  noTargets := fun _ => ⟨rfl, rfl⟩
  freshTargets := []
  freshDelta := []
  freshCounts := ⟨rfl, rfl⟩
  freshAll := by decide
  renamedDelta := []
  renamedGoal := F
  renameDelta := rfl
  renameGoal := rfl
  motive := F
  motiveExact := rfl
  motiveTyped := propK
  armCount := ⟨rfl, rfl⟩
  armBinders := [[]]
  armTargets := [[]]
  armDelta := [[]]
  armGoal := [F]
  armDataCount := ⟨rfl, rfl, rfl, rfl⟩
  armFresh := by
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    decide
  armShapes := by
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact ⟨rfl, rfl, rfl, rfl, by simp, .done rfl, rfl, rfl⟩
  declaredPositions := elim.roles
  originalOrder := rfl

def casesProof : Proof := .cases [] [] elim.name [] plain none [arm]
def casesTerm := splitCase.assembled none [.free 51]
def casesDerivation : Derivation host language signature 0 (underK ⊢ casesProof ⇐ F ⇝ casesTerm) :=
  .Cases (sideTerm := none) (es := [.free 51]) splitCase ⟨rfl, rfl⟩
    (by intro _ _ _ impossible; cases impossible) rfl (by
      intro i hi
      have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      have k : host.typing signature 0 underK (.free 51) F :=
        host.P0_var (e := ⟨51, F, none, none⟩) wfK (by simp [underK, Telescope.bind]) rfl
      exact .Show (F := F) (.suppliedAt propK) (host.H4_refl propK)
        (.O_Just (.J_Term (.suppliedAt k)) plainMet))

def text : Proof :=
  .suppose 50 (.written "False")
    (.have .arg plain 51 (.supplied F) (.just (.term (.supplied (.free 50)))) casesProof)

def assembled := Term.lambda 50 F
  (Term.apps Builtin.note.term [F, F, .free 50, Term.lambda 51 F casesTerm])

theorem hTyped : host.typing signature 0 underH (.free 50) F :=
  host.P0_var (e := ⟨50, F, none, none⟩) wfH (by simp [underH, Telescope.bind]) rfl

def derivation : Derivation host language signature 0 ([] ⊢ text ⇐ goal ⇝ assembled) :=
  .Suppose (F := F) (F' := F) (B := F) (.written trivial reads)
    (by simp [Telescope.fresh, names]) rfl (host.H4_refl F_prop)
    (.Have (F := F) (.suppliedAt propH) (by simp [Telescope.fresh, names, Telescope.bind])
      (.O_Just (.J_Term (.suppliedAt hTyped)) plainMet) casesDerivation
      (Or.inr (show (Term.app (.app (.const elim.name []) F) (.free 51)).occurs 51 from Or.inr rfl)))

theorem proofTyped : host.typing signature 0 [] assembled goal :=
  T1_P (setup 0) .nil goalProp derivation

theorem premisesValid : ImmediateValidity derivation :=
  T1_I (setup 0) .nil goalProp derivation

theorem outline : Outline.OutlineTheorem ⟨_, derivation⟩ :=
  T2 (setup 0) .nil goalProp derivation

def proofNode : Outline.Node host language signature 0 := ⟨_, derivation⟩

theorem rootTyped : Outline.PositionSound (Outline.Position.root (root := proofNode)) :=
  T2_a (setup 0) .root trivial ⟨.nil, goalProp⟩

/-- A legal mark goes on the equation of x, not on x. Define x := h and
return x in a context extended by its marked equation. -/
theorem letDefTyped : ∃ e, host.typing signature 0 underH e F := by
  refine ⟨_, SoundCases.LetDef (x := 52) (h := 53) (e := .free 52)
    (setup 0) wfH propH hTyped propH ?_ ?_ ?_⟩
  · simp [underH, Telescope.fresh, names, Telescope.bind]
  · simp [underH, Telescope.fresh, names, Telescope.bind, Telescope.define]
  · intro wf _
    exact host.P0_var (e := ⟨52, F, some (.free 50), none⟩) wf
      (by simp [Telescope.mark, Telescope.define]) rfl

/-! The four other judgments at the Have step's type and context. -/
theorem obligationTyped : host.typing signature 0 underH (.free 50) F :=
  T1_O (setup 0) wfH propH (.O_Just (R := plain) (.J_Term (.suppliedAt hTyped)) plainMet)

theorem justificationTyped : host.typing signature 0 underH (.free 50) F :=
  T1_J (setup 0) wfH propH (.J_Term (.suppliedAt hTyped))

theorem argumentTyped : host.typing signature 0 underH (.free 50) F :=
  T1_A (setup 0) wfH propH (.A_Term (.suppliedAt hTyped))

theorem componentTyped : host.typing signature 0 underH (.free 50) F :=
  T1_component (setup 0) wfH propH (.A_ComponentTerm (.suppliedAt hTyped))

/-! T2(c) has an ownership premise. Witness an actual closer, separately from
the proof above. It has no bracketed inputs and checks F at F in Σ₀.
This deliberately absurd typing illustrates the limit of the model. -/
open OutlineCloser

theorem baseDeclared {c : Name} (base : language.base signature c) : SigContains signature c := by
  apply ((setup 0).closed c).mp
  refine closure_mono ?_ base
  rintro k (core | ⟨d, member, name, _⟩)
  · exact (setup 0).coreSubset k core
  · exact ⟨d, member, name⟩

def details : CloserInstance host language signature 0 [] 60 [] F where
  theory := []
  declared := rfl
  readings := []
  readingCount := rfl
  readTerms := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  facts := []
  factsExact := by simp
  results := []
  resultsExact := by simp
  restricted := []
  restricts := by simp [Restriction, RestrictionCandidate]
  mentioned := fun c => F.constant c
  mentionedExact := by simp
  signature := signature
  inOrder := List.Sublist.refl _
  closes := by
    intro c
    constructor
    · exact fun member => .seed (.inl (.seed (.inl (contains_iff.mp member))))
    · intro closed
      apply ((setup 0).closed c).mp
      refine closure_mono ?_ closed
      intro k seed
      have : language.base signature k ∨ F.constant k := by simpa using seed
      exact this.elim baseDeclared (host.H1_const F_prop)

def call : CloserCall host language signature 0 :=
  ⟨[], 60, [], F, F, details, ⟨F_in, F_in⟩, by simp [details], by simp [details]⟩

def obligation : Outline.Node host language signature 0 :=
  ⟨_, .O_Just call.derivation plainMet⟩

theorem reasonMet : Outline.ReasonMet obligation ∧ Outline.ContinuationUsed obligation.derivation :=
  T2_b (n := obligation) .root

theorem closerBounds : Outline.CloserBounds obligation call :=
  T2_c (n := obligation) .root (.just call.derivation plainMet (.here call))

end Arta.ScopeModel

#print axioms Arta.ScopeModel.setup
#print axioms Arta.ScopeModel.proofTyped
#print axioms Arta.ScopeModel.outline
#print axioms Arta.ScopeModel.readValid
#print axioms Arta.ScopeModel.elimConditions
#print axioms Arta.ScopeModel.closerBounds
