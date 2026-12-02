import Arta.OutlineLocation
import Arta.OutlineSubterm
import Arta.OutlineCloser

/-! T2(a), (b), and (c) for the judgments of the core calculus. T2(a) takes the
statement of T1⁺ as a hypothesis, instantiated in Arta.Metatheory.
A Node pairs a judgment with its derivation. A Position follows zero or more actual proof or
obligation premises (OutlinePositions). Its context of intervening binders locates the literal
subterm (OutlineLocation and OutlineSubterm). ContinuationUsed requires an argument-mode Have
to use its fact and a Choose to use its witness or its fact. A CloserCall records a J-Closer
derivation. An obligation owns a call reached
through its justification, including argument and tuple checks (OutlineCloser). -/
namespace Arta.Outline
open Arta Term Telescope OutlineEmbedding OutlineSubterm OutlineCloser

/-- The path to a position in the assembled term passes through the binders of each enclosing step. -/
def «at» {root n : Node H L Sg U} (π : Position root n) : List TermStep := path π.context

/-- The root of the outline selects the whole term. -/
@[simp] theorem at_root (root : Node H L Sg U) : «at» (Position.root (root := root)) = [] := rfl

/-- Descending to a child appends the path through its local term context. -/
@[simp] theorem at_down {root n : Node H L Sg U} (π : Position root n)
    (i : ChildIndex n.derivation) :
    «at» (.down π i) = «at» π ++ path (localContext n.derivation i) := by
  exact path_compose _ _

/-- The five assertions of T2(a), retaining the actual telescope with its marks.
The separate binder equation accounts for marks being absent from host syntax. -/
structure PositionSound {root n : Node H L Sg U} (π : Position root n) : Prop where
  wellFormed : H.WF Sg U (ctx π)
  proposition : H.IsProp Sg U (ctx π) (goal π)
  binders : eraseMarks (ctx π) = eraseMarks root.judgment.context ++ π.context.binders
  subterm : (rawAt root.judgment.term («at» π)).map (openNames π.context.binders.names) =
    some n.judgment.term
  typed : H.typing Sg U (ctx π) n.judgment.term (goal π)

/-- T2(a): validity propagates down derivation positions; the corresponding
literal host subterm becomes precisely the premise term after naming binders. -/
theorem T2_a (s : SoundnessStatement H L Sg U) {root n : Node H L Sg U}
    (π : Position root n) (kind : ProofOrObligation root.judgment)
    (valid : Valid H Sg U root.judgment) : PositionSound π := by
  have typed := position_typed s π kind valid
  have v := position_valid s π kind valid
  refine ⟨v.1, v.2, position_binders π, ?_, typed⟩
  change (rawAt root.judgment.term (path π.context)).map _ = _
  rw [← position_fill π]
  exact named_subterm _ _ (H.H1_bound typed).1

/-- At an obligation the assembled term meets the stated reason. -/
def ReasonMet (n : Node H L Sg U) : Prop :=
  match n.judgment.subject with
  | .obligation R _ => L.met Sg U n.judgment.context R n.judgment.term
  | _ => True

/-- T2(b): all reasons are met, and `have` (in its arg mode) and `choose`
satisfy their continuation occurrence requirements. No T1⁺ hypothesis is
needed. -/
theorem T2_b {root n : Node H L Sg U} (_π : Position root n) :
    ReasonMet n ∧ ContinuationUsed n.derivation := by
  refine ⟨?_, continuation_used _⟩
  obtain ⟨⟨Γ, subject, G, e⟩, d⟩ := n
  cases subject <;> simp only [ReasonMet]
  all_goals try trivial
  case obligation R J => cases d <;> assumption

/-- The two upper and two lower bounds of T2(c) in the owning obligation’s context. -/
def CloserBounds (n : Node H L Sg U) (call : CloserCall H L Sg U) : Prop :=
  (∀ h, Language.isFact H Sg U n.judgment.context h → call.term.occurs h →
    h ∈ call.details.facts ∨ call.carried h) ∧
  (∀ r, Language.isResult H Sg r → call.term.constant r →
    Closure Sg (fun c => c ∈ call.details.results) r ∨
    Closure Sg (fun c => L.base Sg c ∨ call.details.mentioned c) r ∨
    Closure Sg (fun c => c ∈ call.details.theory) r) ∧
  (∀ h ∈ call.details.facts, call.term.occurs h) ∧
  (∀ r ∈ call.details.results, call.term.constant r)

/-- T2(c): ownership never crosses O-Block, so the context here is the one
supplying the closer's restriction, even inside a nested block. -/
theorem T2_c {root n : Node H L Sg U} (_π : Position root n)
    (owns : ObligationOwnsCloser H L Sg U n.derivation call) : CloserBounds n call :=
  owns.bounds

/-- All three clauses, quantified over every position of the core derivation. -/
def OutlineTheorem (root : Node H L Sg U) : Prop :=
  (∀ {n}, (π : Position root n) → PositionSound π) ∧
  (∀ {n}, (π : Position root n) → ReasonMet n ∧ ContinuationUsed n.derivation) ∧
  (∀ {n}, (π : Position root n) → ∀ {call},
    ObligationOwnsCloser H L Sg U n.derivation call → CloserBounds n call)

/-- T2, conditional on exactly the P/O/I statement used in its paper proof.
Setup is discharged when those clauses are instantiated, not assumed here as
an additional proof of T1⁺. -/
theorem T2 (s : SoundnessStatement H L Sg U) (wf : H.WF Sg U Γ)
    (proposition : H.IsProp Sg U Γ G) (d : Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)) :
    OutlineTheorem ⟨_, d⟩ :=
  ⟨fun {_n} π => T2_a s π trivial ⟨wf, proposition⟩,
    fun {_n} π => T2_b π, fun {_n} π {_call} owns => T2_c π owns⟩

end Arta.Outline
