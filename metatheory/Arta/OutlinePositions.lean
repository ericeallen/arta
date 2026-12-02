import Arta.Soundness

/-! Positions and the P/O/I interface used by the outline proof.
Arta.Metatheory supplies the proved T1⁺ clauses. -/
namespace Arta.Outline
open Arta Term Telescope

/-- The three clauses used by T2, with the T1⁺ hypotheses unchanged. -/
structure SoundnessStatement (H : Host) (L : Language H) (Sg : Signature) (U : Nat) : Prop where
  proof : ∀ {Γ p G e}, H.WF Sg U Γ → H.IsProp Sg U Γ G →
    Derivation H L Sg U ⟨Γ, .proof p, G, e⟩ → H.typing Sg U Γ e G
  obligation : ∀ {Γ R J G e}, H.WF Sg U Γ → H.IsProp Sg U Γ G →
    Derivation H L Sg U ⟨Γ, .obligation R J, G, e⟩ → H.typing Sg U Γ e G
  immediate : ∀ {Γ p G e} (d : Derivation H L Sg U ⟨Γ, .proof p, G, e⟩),
    H.WF Sg U Γ → H.IsProp Sg U Γ G → ImmediateValidity d

/-- A point of the derivation tree carries both a judgment and its derivation. -/
structure Node (H : Host) (L : Language H) (Sg : Signature) (U : Nat) where
  judgment : Judgment
  derivation : Derivation H L Sg U judgment

/-- Only proof and obligation premises are positions. A finite index selects
an actual premise, including its proof of the rule's bound. -/
def ChildIndex {j : Judgment} (d : Derivation H L Sg U j) : Type :=
  match d with
  | .O_Block .. => Unit
  | .Have .. | .Suffices .. | .Choose .. => Bool
  | .Show .. | .Let .. | .Suppose .. | .Take .. | .LetDef .. => Unit
  | .Split (parts := parts) .. => Fin parts.length
  | .Cases (arms := arms) (sideJ := sideJ) (sideTerm := sideTerm) c .. =>
      Sum {t : JustificationForm × Term × Term //
        sideJ = some t.1 ∧ sideTerm = some t.2.1 ∧ c.side = some t.2.2} (Fin arms.length)
  | _ => Empty

def child {j : Judgment} (d : Derivation H L Sg U j) : ChildIndex d → Node H L Sg U :=
  match d with
  | .O_Block p _ => fun _ => ⟨_, p⟩
  | .Have _ _ o p _ | .Suffices _ o p | .Choose _ _ _ _ _ o p _ =>
      fun b => match (b : Bool) with | true => ⟨_, p⟩ | false => ⟨_, o⟩
  | .Show _ _ o => fun _ => ⟨_, o⟩
  | .Let _ _ _ _ _ _ p | .Suppose _ _ _ _ p | .Take _ _ p |
      .LetDef _ _ _ _ p _ => fun _ => ⟨_, p⟩
  | .Split _ _ ps => fun i => ⟨_, ps i.val i.isLt⟩
  | .Cases _ _ side _ arms => fun i => match i with
      | .inl t => ⟨_, side t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2.1 t.property.2.2⟩
      | .inr i => ⟨_, arms i.val i.isLt⟩
  | .O_Just .. | .J_Term .. | .J_App .. | .J_Tuple .. | .J_Closer .. |
      .A_Term .. | .A_Hole .. | .A_Closer .. | .A_ComponentTerm .. | .A_Just .. => Empty.elim

inductive Step where
  | slot | next | arm : Nat → Step | block
  deriving DecidableEq, Repr

def childStep {j : Judgment} (d : Derivation H L Sg U j) : ChildIndex d → Step :=
  match d with
  | .O_Block .. => fun _ => .block
  | .Have .. | .Suffices .. | .Choose .. => fun b => match (b : Bool) with | true => .next | false => .slot
  | .Show .. => fun _ => .slot
  | .Let .. | .Suppose .. | .Take .. | .LetDef .. => fun _ => .next
  | .Split .. => fun i => .arm i.val
  | .Cases .. => fun i => match i with | .inl _ => .slot | .inr i => .arm i.val
  | .O_Just .. | .J_Term .. | .J_App .. | .J_Tuple .. | .J_Closer .. |
      .A_Term .. | .A_Hole .. | .A_Closer .. | .A_ComponentTerm .. | .A_Just .. => Empty.elim

/-- Positions retain the premise derivation; no typing or embedding certificate
is supplied by the caller. Show/slot and block are separate positions. -/
inductive Position (root : Node H L Sg U) : Node H L Sg U → Type where
  | root : Position root root
  | down : Position root n → (i : ChildIndex n.derivation) →
      Position root (child n.derivation i)

def Position.path {root n : Node H L Sg U} : Position root n → List Step
  | .root => []
  | .down p i => p.path ++ [childStep _ i]

/-- The telescope at the endpoint of an outline position. -/
def ctx {root n : Node H L Sg U} (_ : Position root n) : Telescope := n.judgment.context
/-- The claim at the endpoint of an outline position. -/
def goal {root n : Node H L Sg U} (_ : Position root n) : Term := n.judgment.goal

/-- The two kinds of judgment that can own outline positions. -/
def ProofOrObligation (j : Judgment) : Prop :=
  match j.subject with | .proof _ | .obligation _ _ => True | _ => False

theorem child_kind {j : Judgment} (d : Derivation H L Sg U j) (i : ChildIndex d) :
    ProofOrObligation (child d i).judgment := by
  cases d <;> dsimp [ChildIndex] at i <;> dsimp [child, ProofOrObligation]
  all_goals first | exact Empty.elim i | trivial | cases i <;> trivial

/-- Separate I-Block from the proof-node instance of clause I. -/
theorem node_immediate (s : SoundnessStatement H L Sg U) {j : Judgment}
    (d : Derivation H L Sg U j) (kind : ProofOrObligation j) (valid : Valid H Sg U j) :
    ImmediateValidity d := by
  obtain ⟨Γ, subject, G, e⟩ := j
  cases subject <;> simp only [ProofOrObligation] at kind
  all_goals try contradiction
  case proof p => exact s.immediate d valid.1 valid.2
  case obligation R J =>
    cases d with
    | O_Just _ _ => trivial
    | O_Block _ _ => exact valid

/-- Iterate clause I only along actual premise edges. -/
theorem child_valid (s : SoundnessStatement H L Sg U) {j : Judgment}
    (d : Derivation H L Sg U j) (kind : ProofOrObligation j) (valid : Valid H Sg U j)
    (i : ChildIndex d) : Valid H Sg U (child d i).judgment := by
  have immediate := node_immediate s d kind valid
  cases d <;> dsimp [ChildIndex] at i <;>
    dsimp [ImmediateValidity, ValidDerivation] at immediate <;> dsimp [child]
  all_goals first
    | exact Empty.elim i
    | exact immediate
    | exact immediate i.val i.isLt
    | exact Bool.casesOn i immediate.1 immediate.2
    | cases i with
      | inl t => exact immediate.1 _ _ _ t.property.1 t.property.2.1 t.property.2.2
      | inr i => exact immediate.2 i.val i.isLt

theorem position_kind {root n : Node H L Sg U} (p : Position root n)
    (rootKind : ProofOrObligation root.judgment) : ProofOrObligation n.judgment := by
  cases p with
  | root => exact rootKind
  | down p i => exact child_kind _ i

theorem position_valid (s : SoundnessStatement H L Sg U) {root n : Node H L Sg U}
    (p : Position root n) (rootKind : ProofOrObligation root.judgment)
    (rootValid : Valid H Sg U root.judgment) : Valid H Sg U n.judgment := by
  induction p with
  | root => exact rootValid
  | down p i ih => exact child_valid s _ (position_kind p rootKind) ih i

theorem position_typed (s : SoundnessStatement H L Sg U) {root n : Node H L Sg U}
    (p : Position root n) (rootKind : ProofOrObligation root.judgment)
    (rootValid : Valid H Sg U root.judgment) :
    H.typing Sg U (ctx p) n.judgment.term (goal p) := by
  have valid := position_valid s p rootKind rootValid
  have kind := position_kind p rootKind
  obtain ⟨⟨Γ, subject, G, e⟩, d⟩ := n
  cases subject <;> simp only [ProofOrObligation] at kind
  all_goals try contradiction
  case proof p => exact s.proof valid.1 valid.2 d
  case obligation R J => exact s.obligation valid.1 valid.2 d

/-- T2(b), including citations of definitions through their recorded marks
and the `hence` condition, needs no host soundness hypotheses. -/
theorem slot_reason {root : Node H L Sg U}
    (d : Derivation H L Sg U ⟨Γ, .obligation R J, G, e⟩)
    (_p : Position root ⟨_, d⟩) : L.met Sg U Γ R e := by
  cases d <;> assumption

/-- The occurrence requirement is imposed on the continuation term, before
closing its names under the rule's binders. -/
def ContinuationUsed {j : Judgment} (d : Derivation H L Sg U j) : Prop :=
  match d with
  | .Have (m := m) (h := h) (e₂ := e) .. => m = .arg → e.occurs h
  | .Choose (x := x) (h := h) (e₂ := e) .. => e.occurs x ∨ e.occurs h
  | _ => True

theorem continuation_used {j : Judgment} (d : Derivation H L Sg U j) :
    ContinuationUsed d := by
  cases d <;> simp only [ContinuationUsed]
  all_goals first
    | trivial
    | assumption
    | rename_i used; intro h; cases used with
      | inl r => cases h.symm.trans r
      | inr r => exact r

end Arta.Outline
