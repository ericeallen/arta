import Arta.Rules

/-! T2(c): an obligation owns exactly the closer calls reached through justification
and argument rules. This file uses H1 and the recorded J-Closer premises only;
it does not assume the proof or even the statement of T1⁺. -/

namespace Arta.OutlineCloser

variable {H : Host} {L : Language H} {Sg : Signature}

theorem closure_mono {A B : Name → Prop} (inclusion : ∀ c, A c → B c)
    (member : Closure Sg A c) : Closure Sg B c := by
  induction member with
  | seed h => exact .seed (inclusion _ h)
  | type _ hd hn hk ih => exact .type ih hd hn hk
  | value _ hd hn hv hk ih => exact .value ih hd hn hv hk
  | unit _ hd hn hd' hu ih => exact .unit ih hd hn hd' hu

/-- Dependency closure distributes over union. -/
theorem closure_union {A B : Name → Prop} :
    Closure Sg (fun c => A c ∨ B c) c ↔ Closure Sg A c ∨ Closure Sg B c := by
  constructor
  · intro member
    induction member with
    | seed h => exact h.elim (fun h => .inl (.seed h)) (fun h => .inr (.seed h))
    | type _ hd hn hk ih =>
      exact ih.elim (fun h => .inl (.type h hd hn hk))
        (fun h => .inr (.type h hd hn hk))
    | value _ hd hn hv hk ih =>
      exact ih.elim (fun h => .inl (.value h hd hn hv hk))
        (fun h => .inr (.value h hd hn hv hk))
    | unit _ hd hn hd' hu ih =>
      exact ih.elim (fun h => .inl (.unit h hd hn hd' hu))
        (fun h => .inr (.unit h hd hn hd' hu))
  · intro member
    exact member.elim (closure_mono fun _ h => .inl h)
      (closure_mono fun _ h => .inr h)

/-- An actual J-Closer node, retaining all of its recorded premises. -/
structure CloserCall (H : Host) (L : Language H) (Sg : Signature) (U : Nat) where
  context : Telescope
  closer : Name
  inputs : List Input
  goal : Term
  term : Term
  details : CloserInstance H L Sg U context closer inputs goal
  typed : H.typing details.signature U details.restricted term goal
  factsUsed : ∀ h ∈ details.facts, term.occurs h
  resultsUsed : ∀ r ∈ details.results, term.constant r

namespace CloserCall

def derivation (call : CloserCall H L Sg U) :
    Derivation H L Sg U ⟨call.context, .just (.closer call.closer call.inputs),
      call.goal, call.term⟩ :=
  .J_Closer call.details call.typed call.factsUsed call.resultsUsed

/-- A carried name is retained in the call's restriction outside its explicit
fact list. Applied to an ambient fact, this is precisely the carried-fact bound. -/
def carried (call : CloserCall H L Sg U) (h : Name) : Prop :=
  h ∈ call.details.restricted.names ∧ h ∉ call.details.facts

theorem free_restricted (call : CloserCall H L Sg U) (free : call.term.occurs h) :
    h ∈ call.details.restricted.names := H.H1_free call.typed free

theorem fact_bound (call : CloserCall H L Sg U)
    (_fact : Language.isFact H Sg U call.context h) (free : call.term.occurs h) :
    h ∈ call.details.facts ∨ call.carried h := by
  classical
  by_cases explicit : h ∈ call.details.facts
  · exact .inl explicit
  · exact .inr ⟨call.free_restricted free, explicit⟩

/-- A stronger statement than the result-only bound: every occurring constant
lies in one of the three closures of T2(c), including constants of annotations. -/
theorem constant_bound (call : CloserCall H L Sg U) (occurs : call.term.constant r) :
    Closure Sg (fun c => c ∈ call.details.results) r ∨
    Closure Sg (fun c => L.base Sg c ∨ call.details.mentioned c) r ∨
    Closure Sg (fun c => c ∈ call.details.theory) r := by
  have allowed := (call.details.closes r).mp (H.H1_const call.typed occurs)
  rcases closure_union.mp allowed with base | rest
  · exact .inr (.inl (closure_mono (fun _ h => .inl h) base))
  · rcases closure_union.mp rest with theory | rest
    · exact .inr (.inr theory)
    · rcases closure_union.mp rest with result | mentioned
      · exact .inl result
      · exact .inr (.inl (closure_mono (fun _ h => .inr h) mentioned))

theorem result_bound (call : CloserCall H L Sg U)
    (_result : Language.isResult H Sg r) (occurs : call.term.constant r) :
    Closure Sg (fun c => c ∈ call.details.results) r ∨
    Closure Sg (fun c => L.base Sg c ∨ call.details.mentioned c) r ∨
    Closure Sg (fun c => c ∈ call.details.theory) r := call.constant_bound occurs

theorem citations_used (call : CloserCall H L Sg U) :
    (∀ h ∈ call.details.facts, call.term.occurs h) ∧
    (∀ r ∈ call.details.results, call.term.constant r) :=
  ⟨call.factsUsed, call.resultsUsed⟩

end CloserCall

variable {call : CloserCall H L Sg U}

/-- Reachability is indexed by the actual derivation, so no closer is inferred
from raw syntax. The only recursive edges are the four named by T2(c). -/
inductive OwnsCloser (H : Host) (L : Language H) (Sg : Signature) (U : Nat) :
    {node : Judgment} → Derivation H L Sg U node → CloserCall H L Sg U → Prop where
  | here (call : CloserCall H L Sg U) : OwnsCloser H L Sg U call.derivation call
  | app {call : CloserCall H L Sg U} (d : ApplicationInstance H L Sg U Γ c args)
      (children : ∀ i (_hi : i < d.values.length) a A B, d.slots[i]! = some a →
        productPrefix d.headType (d.values.take i) = some (.pi A B) →
        Derivation H L Sg U ⟨Γ, .argument a, A, d.values[i]!⟩)
      (typed : H.typing Sg U Γ (Term.apps c.term d.values) ψ)
      (i : Nat) (hi : i < d.values.length) (a : Argument) (A B : Term)
      (slot : d.slots[i]! = some a)
      (headPrefix : productPrefix d.headType (d.values.take i) = some (.pi A B))
      (owns : OwnsCloser H L Sg U (children i hi a A B slot headPrefix) call) :
      OwnsCloser H L Sg U (.J_App d children typed) call
  | tuple {call : CloserCall H L Sg U} {es : List Term} {bs : List Component}
      (d : TupleInstance H L Sg U Γ ψ) (length : es.length = bs.length)
      (fields : bs.length = d.unit.fields.length)
      (children : ∀ i (_hi : i < bs.length), Derivation H L Sg U
        ⟨Γ, .component bs[i]!, (d.fieldsAt es)[i]!, es[i]!⟩)
      (i : Nat) (hi : i < bs.length)
      (owns : OwnsCloser H L Sg U (children i hi) call) :
      OwnsCloser H L Sg U (.J_Tuple d length fields children) call
  | argument {call : CloserCall H L Sg U} (proposition : H.IsProp Sg U Γ A)
      (child : Derivation H L Sg U ⟨Γ, .just (.closer κ ts), A, e⟩)
      (owns : OwnsCloser H L Sg U child call) :
      OwnsCloser H L Sg U (.A_Closer proposition child) call
  | component {call : CloserCall H L Sg U} (proposition : H.IsProp Sg U Γ A)
      (child : Derivation H L Sg U ⟨Γ, .just j, A, e⟩)
      (owns : OwnsCloser H L Sg U child call) :
      OwnsCloser H L Sg U (.A_Just proposition child) call

namespace OwnsCloser

theorem context_eq {node : Judgment} {derivation : Derivation H L Sg U node}
    (owns : OwnsCloser H L Sg U derivation call) : call.context = node.context := by
  induction owns <;> first | rfl | assumption

end OwnsCloser

/-- An obligation owns calls reached through O-Just. A nested block has its own obligations. -/
inductive ObligationOwnsCloser (H : Host) (L : Language H) (Sg : Signature) (U : Nat) :
    {node : Judgment} → Derivation H L Sg U node → CloserCall H L Sg U → Prop where
  | just {call : CloserCall H L Sg U} (child : Derivation H L Sg U ⟨Γ, .just j, ψ, e⟩)
      (met : L.met Sg U Γ R e) (owns : OwnsCloser H L Sg U child call) :
      ObligationOwnsCloser H L Sg U (.O_Just child met) call

namespace ObligationOwnsCloser

theorem context_eq {node : Judgment} {derivation : Derivation H L Sg U node}
    (owns : ObligationOwnsCloser H L Sg U derivation call) : call.context = node.context := by
  cases owns with
  | just _ _ owned => exact owned.context_eq

theorem not_block (child : Derivation H L Sg U ⟨Γ, .proof p, ψ, e⟩)
    (met : L.met Sg U Γ R e) :
    ¬ ObligationOwnsCloser H L Sg U (.O_Block child met) call := by
  intro owned
  cases owned

/-- The two upper and two lower bounds of T2(c) in the owning obligation’s context. -/
theorem bounds {node : Judgment} {derivation : Derivation H L Sg U node}
    (owns : ObligationOwnsCloser H L Sg U derivation call) :
    (∀ h, Language.isFact H Sg U node.context h → call.term.occurs h →
      h ∈ call.details.facts ∨ call.carried h) ∧
    (∀ r, Language.isResult H Sg r → call.term.constant r →
      Closure Sg (fun c => c ∈ call.details.results) r ∨
      Closure Sg (fun c => L.base Sg c ∨ call.details.mentioned c) r ∨
      Closure Sg (fun c => c ∈ call.details.theory) r) ∧
    (∀ h ∈ call.details.facts, call.term.occurs h) ∧
    (∀ r ∈ call.details.results, call.term.constant r) := by
  refine ⟨?_, ?_, call.factsUsed, call.resultsUsed⟩
  · intro h fact free
    exact call.fact_bound (owns.context_eq.symm ▸ fact) free
  · intro r result occurs
    exact call.result_bound result occurs

end ObligationOwnsCloser
end Arta.OutlineCloser
