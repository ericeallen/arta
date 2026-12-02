import ArtaReader.Operations

/-!
# The initial operation library

Only Lean-core congruences.
A book declares functions such as square roots with the same `@[operation]` attribute on
its monotonicity lemma; no analytic function or order theorem is built into ArtaReader.
-/
namespace Arta.Library.Operations

universe u v w

@[operation "applying" (to := both_sides) (operand := function)]
abbrev applying {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : a = b) :
    f a = f b := congrArg f h

@[operation "adding" (to := both_sides)]
abbrev adding {α : Type u} {β : Type v} {γ : Type w} [HAdd α β γ]
    (t : β) {a b : α} (h : a = b) :
    a + t = b + t := congrArg (fun x : α => x + t) h

@[operation "adding" (to := equations)]
abbrev addingEquations {α : Type u} {β : Type v} [HAdd α α β]
    {a b c d : α} (h : a = b) (k : c = d) :
    a + c = b + d :=
  @congr α β (fun y : α => a + y) (fun y : α => b + y) c d
    (congrArg (fun (x y : α) => x + y) h) k

@[operation "subtracting" (to := from_both_sides)]
abbrev subtracting {α : Type u} {β : Type v} {γ : Type w} [HSub α β γ]
    (t : β) {a b : α} (h : a = b) :
    a - t = b - t := congrArg (fun x : α => x - t) h

@[operation "subtracting" (to := equations)]
abbrev subtractingEquations {α : Type u} {β : Type v} [HSub α α β]
    {a b c d : α} (h : a = b) (k : c = d) :
    a - c = b - d :=
  @congr α β (fun y : α => a - y) (fun y : α => b - y) c d
    (congrArg (fun (x y : α) => x - y) h) k

@[operation "subtracting" (to := from_equations)]
abbrev subtractingFrom {α : Type u} {β : Type v} [HSub α α β]
    {a b c d : α} (h : a = b) (k : c = d) :
    c - a = d - b :=
  @congr α β (fun y : α => c - y) (fun y : α => d - y) a b
    (congrArg (fun (x y : α) => x - y) k) h

@[operation "multiplying" (to := left)]
abbrev multiplying {α : Type u} {β : Type v} {γ : Type w} [HMul α β γ]
    (t : α) {a b : β} (h : a = b) : t * a = t * b :=
  congrArg (fun x : β => t * x) h

-- The fallback is a second declaration of the same phrase and slots.
@[operation "multiplying" (to := left)]
abbrev scaling {α : Type u} {β : Type v} {γ : Type w} [HSMul α β γ]
    (t : α) {a b : β} (h : a = b) : t • a = t • b :=
  congrArg (fun x : β => t • x) h

@[operation "multiplying" (to := right)]
abbrev multiplyingRight {α : Type u} {β : Type v} {γ : Type w} [HMul β α γ]
    (t : α) {a b : β} (h : a = b) : a * t = b * t :=
  congrArg (fun x : β => x * t) h

@[operation "dividing" (to := both_sides_by)]
abbrev dividing {α : Type u} {β : Type v} {γ : Type w} [HDiv α β γ]
    (t : β) {a b : α} (h : a = b) :
    a / t = b / t := congrArg (fun x : α => x / t) h

end Arta.Library.Operations
