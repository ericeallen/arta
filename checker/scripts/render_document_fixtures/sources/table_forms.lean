import Corpus.Axler.Ch5A

/-! Functions that do not name their argument, and lists of a fixed length, for the keys of a notation table. Beside
each form that a key says stand the forms that it must not take for it. Then functions that a definition gives by their
values: the name and its arguments stand after `Define`, and again in the equation. -/

namespace TableForms

namespace Words

def valueAt (f : ℕ → ℕ) (x : ℕ) : ℕ := f x
def realAt (f : ℕ → ℝ) (x : ℕ) : ℝ := f x
def atReal (f : ℝ → ℝ) (x : ℝ) : ℝ := f x
def afterEach (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ := fun i ↦ f i ∘ g

scoped notation:max "value(" f ", " x ")" => valueAt f x
scoped notation:max "real(" f ", " x ")" => realAt f x
scoped notation:max "atReal(" f ", " x ")" => atReal f x
scoped notation:max "after(" f ", " g ")" => afterEach f g
scoped notation:max "sum(" a ", " b ")" => a + b
scoped notation:50 "both " p ", " q => p ∧ q

end Words

arta_book

open scoped Words

Theorem constant
  Let n, x ∈ ℕ
  Then value(fun _ ↦ n + 1, x) = n + 1
Proof
  Then value(fun _ ↦ n + 1, x) = n + 1, as desired
    := rfl

Theorem constantOldArrow
  Let n, x ∈ ℕ
  Then value(fun _ => n + 1, x) = n + 1
Proof
  Then value(fun _ => n + 1, x) = n + 1, as desired
    := rfl

Theorem constantTyped
  Let n, x ∈ ℕ
  Then real(fun _ ↦ (n : ℝ), x) = n
Proof
  Then real(fun _ ↦ (n : ℝ), x) = n, as desired
    := rfl

Theorem constantAfter
  Let f, g : ℕ → ℕ
  Then after(fun _ ↦ f, g) 0 = f ∘ g
Proof
  Then after(fun _ ↦ f, g) 0 = f ∘ g, as desired
    := rfl

Theorem constantAfterLoose
  Let f, g : ℕ → ℕ
  Then after(fun _ ↦ f + g, g ∘ f) 0 = (f + g) ∘ g ∘ f
Proof
  Then after(fun _ ↦ f + g, g ∘ f) 0 = (f + g) ∘ g ∘ f, as desired
    := rfl

Theorem constantApplied
  Let n, x ∈ ℕ
  Then (fun _ ↦ n + 1) x = n + 1
Proof
  Then (fun _ ↦ n + 1) x = n + 1, as desired
    := rfl

Theorem constantOfWord
  Let n, x ∈ ℕ
  Then value(fun _ ↦ sum(n, x), x) = sum(n, x)
Proof
  Then value(fun _ ↦ sum(n, x), x) = sum(n, x), as desired
    := rfl

Theorem constantOfFunction
  Let n ∈ ℕ
  Then after(fun _ ↦ fun t ↦ t + n, fun _ ↦ n) 0 0 = n + n
Proof
  Then after(fun _ ↦ fun t ↦ t + n, fun _ ↦ n) 0 0 = n + n, as desired
    := rfl

Theorem named
  Let n, x ∈ ℕ
  Then value(fun t ↦ t + n, x) = x + n
Proof
  Then value(fun t ↦ t + n, x) = x + n, as desired
    := rfl

Theorem namedUnused
  Let n, x ∈ ℕ
  Then value(fun t ↦ n + 1, x) = n + 1
Proof
  Then value(fun t ↦ n + 1, x) = n + 1, as desired
    := rfl

Theorem namedByUnderscore
  Let n, x ∈ ℕ
  Then value(fun _t ↦ _t + n, x) = x + n
Proof
  Then value(fun _t ↦ _t + n, x) = x + n, as desired
    := rfl

Theorem namedByQuotedUnderscore
  Let n, x ∈ ℕ
  Then value(fun «_» ↦ «_» + n, x) = x + n
Proof
  Then value(fun «_» ↦ «_» + n, x) = x + n, as desired
    := rfl

Theorem typedBinder
  Let n, x ∈ ℕ
  Then value(fun _ : ℕ ↦ n + 1, x) = n + 1
Proof
  Then value(fun _ : ℕ ↦ n + 1, x) = n + 1, as desired
    := rfl

Theorem typedBinderTypedBody
  Let n ∈ ℕ and x ∈ ℝ
  Then atReal(fun _ : ℝ ↦ (n : ℝ), x) = n
Proof
  Then atReal(fun _ : ℝ ↦ (n : ℝ), x) = n, as desired
    := rfl

Theorem typedBinderNamed
  Let n, x ∈ ℕ
  Then value(fun t : ℕ ↦ t + n, x) = x + n
Proof
  Then value(fun t : ℕ ↦ t + n, x) = x + n, as desired
    := rfl

Theorem typedBinderInParentheses
  Let n ∈ ℕ and x ∈ ℝ
  Then atReal(fun (_ : ℝ) ↦ (n : ℝ), x) = n
Proof
  Then atReal(fun (_ : ℝ) ↦ (n : ℝ), x) = n, as desired
    := rfl

Theorem twoBinders
  Let f : ℕ → ℕ and n ∈ ℕ
  Then after(fun _ _ ↦ n, f) 0 0 = n
Proof
  Then after(fun _ _ ↦ n, f) 0 0 = n, as desired
    := rfl

Theorem secondBinderNamed
  Let f : ℕ → ℕ and n ∈ ℕ
  Then after(fun _ t ↦ t + n, f) 0 0 = f 0 + n
Proof
  Then after(fun _ t ↦ t + n, f) 0 0 = f 0 + n, as desired
    := rfl

Theorem byCases
  Let n, x ∈ ℕ
  Then value(fun | _ => n + 1, x) = n + 1
Proof
  Then value(fun | _ => n + 1, x) = n + 1, as desired
    := rfl

Theorem pair
  Let a, b, c ∈ ℕ
  Then ![a + b, c] = ![a + b, c]
Proof
  Then ![a + b, c] = ![a + b, c], as desired
    := rfl

Theorem pairApplied
  Let a, b, c ∈ ℕ
  Then ![a + b, c] 0 = a + b
Proof
  Then ![a + b, c] 0 = a + b, as desired
    := rfl

Theorem pairAppliedToASum
  Let a, b, c ∈ ℕ and i : Fin 2
  Then ![a + b, c] (i + 1) = ![a + b, c] (i + 1)
Proof
  Then ![a + b, c] (i + 1) = ![a + b, c] (i + 1), as desired
    := rfl

Theorem pairAppliedTwice
  Let f, g : ℕ → ℕ
  Then ![f, g] 0 1 = f 1
Proof
  Then ![f, g] 0 1 = f 1, as desired
    := rfl

Theorem pairOfWords
  Let a, b, c ∈ ℕ
  Then ![sum(a, b), c ⋅ sum(a, b)] 0 = a + b
Proof
  Then ![sum(a, b), c ⋅ sum(a, b)] 0 = a + b, as desired
    := rfl

Theorem pairOfPairs
  Let a, b, c, d ∈ ℕ
  Then ![![a, b], ![c, d]] 0 1 = b
Proof
  Then ![![a, b], ![c, d]] 0 1 = b, as desired
    := rfl

Theorem pairWithCommaInside
  Let a, b ∈ ℕ
  Then ![∀ x : ℕ, x = x, both a = a, b = b] 1 = (both a = a, b = b)
Proof
  Then ![∀ x : ℕ, x = x, both a = a, b = b] 1 = (both a = a, b = b), as desired
    := rfl

Theorem triple
  Let a, b, c ∈ ℕ
  Then ![a, b + c, c] = ![a, b + c, c]
Proof
  Then ![a, b + c, c] = ![a, b + c, c], as desired
    := rfl

Theorem tripleApplied
  Let a, b, c ∈ ℕ
  Then ![a, b + c, c] 1 = b + c
Proof
  Then ![a, b + c, c] 1 = b + c, as desired
    := rfl

Theorem single
  Let a ∈ ℕ
  Then ![a] 0 = a
Proof
  Then ![a] 0 = a, as desired
    := rfl

Theorem singleOfPair
  Let a, b ∈ ℕ
  Then ![(a, b)] 0 = (a, b)
Proof
  Then ![(a, b)] 0 = (a, b), as desired
    := rfl

Theorem singleOfWord
  Let a, b ∈ ℕ
  Then ![sum(a, b)] 0 = a + b
Proof
  Then ![sum(a, b)] 0 = a + b, as desired
    := rfl

Theorem singleWithCommaInside
  Let a, b ∈ ℕ
  Then ![both a = a, b = b] 0 = (both a = a, b = b)
Proof
  Then ![both a = a, b = b] 0 = (both a = a, b = b), as desired
    := rfl

Theorem singleForEvery
  Let S ⊆ ℕ
  Then ![for every x ∈ S, x = x] 0 = (for every x ∈ S, x = x)
Proof
  Then ![(for every x ∈ S, x = x)] 0 = (for every x ∈ S, x = x), as desired
    := rfl

Theorem quadruple
  Let a, b, c, d ∈ ℕ
  Then ![a, b, c, d] 3 = d
Proof
  Then ![a, b, c, d] 3 = d, as desired
    := rfl

Theorem none
  Let i : Fin 0 → ℕ
  Then i = ![]
Proof
  Then i = ![], as desired
    := Subsingleton.elim _ _

Theorem matrix
  Let a, b ∈ ℕ
  Then !![a, b] 0 0 = a
Proof
  Then !![a, b] 0 0 = a, as desired
    := rfl

Theorem listOfTwo
  Let a, b ∈ ℕ
  Then [a, b] = [a, b]
Proof
  Then [a, b] = [a, b], as desired
    := rfl

Theorem arrayOfTwo
  Let a, b ∈ ℕ
  Then #[a, b] = #[a, b]
Proof
  Then #[a, b] = #[a, b], as desired
    := rfl

Theorem ordinaryPair
  Let a, b ∈ ℕ
  Then (a, b) = (a, b)
Proof
  Then (a, b) = (a, b), as desired
    := rfl

Definition shift (Shift)
  Let k ∈ ℕ
  Define shift k : ℕ → ℕ by shift k n = n + k

Definition slant (Slant)
  Let a, b ∈ ℕ
  Define slant a b : ℕ → ℕ by slant a b n = a ⋅ n + b

Definition double (Double)
  Define double : ℕ → ℕ by double n = n + n

Definition steep (Steep)
  Let a, b ∈ ℕ
  Define /- a line -/ steep a /- the slope -/ b : ℕ → ℕ by steep a b n = a ⋅ n + b

Definition raise (Raise)
  Let k ∈ ℕ
  Define raise /- by -/ k : ℕ → ℕ by raise k n = n + k

end TableForms
