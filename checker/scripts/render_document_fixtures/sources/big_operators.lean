import ArtaReader.Almanac.Calculus
import ArtaReader.Almanac.ExtendedReals

-- Ranges of its own beside those of Mathlib, as a book gets them from its chunks.
syntax (name := sumUpTo) "∑ " ident " ≤ " term:51 ", " term:67 : term
syntax (name := sumBetween) "∑ " num " ≤ " ident " ≤ " term:51 ", " term:67 : term
syntax (name := limitAtInfinity) "lim " ident " → " "∞" ", " term:67 : term
syntax (name := seriesConverges) "the " "series " "∑ " ident " ≥ " num ", " term:67 " converges" : term
-- No big operators: one has no comma, and the other has two.
syntax (name := sumOverSet) "∑ " term:max " over " term:max : term
syntax (name := doubleSum) "∑ " ident ", " ident ", " term:67 : term
-- Second readings of sums. They have no meaning, so Lean keeps them beside the first reading until it needs one.
syntax (name := sumUpToPower) "∑ " ident " ≤ " ident " ^ " num ", " term:67 : term
syntax (name := sumOfNamed) "∑ " ident " < " ident ", " ident ident : term

macro_rules (kind := sumUpTo)
  | `(∑ $n:ident ≤ $t, $e) => `(Finset.sum (Finset.Iic ⌊($t : ℝ)⌋₊) fun $n:ident ↦ $e)
macro_rules (kind := sumBetween)
  | `(∑ $k:num ≤ $n:ident ≤ $t, $e) => `(Finset.sum (Finset.Icc $k ⌊($t : ℝ)⌋₊) fun $n:ident ↦ $e)
macro_rules (kind := limitAtInfinity)
  | `(lim $n:ident → ∞, $e) => `(Filter.limUnder Filter.atTop fun $n:ident : ℕ ↦ $e)
macro_rules (kind := seriesConverges)
  | `(the series ∑ $n:ident ≥ $k:num, $e converges) => `(Summable fun $n:ident : ℕ ↦ if $k ≤ $n then $e else 0)
macro_rules (kind := sumOverSet)
  | `(∑ $f over $s) => `(Finset.sum $s $f)
macro_rules (kind := doubleSum)
  | `(∑ $i:ident, $j:ident, $e) => `(Finset.sum {0, 1} fun $i:ident ↦ Finset.sum {0, 1} fun $j:ident ↦ $e)

namespace BigOperators

arta_book

Throughout, let S : Finset ℕ
Throughout, let m, n, x ∈ ℕ
Throughout, let f : ℕ → ℕ
Throughout, let A : ℕ → Set ℕ
Throughout, let B : Set ℕ
Throughout, let a, b, c, t ∈ ℝ
Throughout, let h : ℕ → ℝ
Throughout, let g : ℝ → ℝ
Throughout, let u : ℕ → ENNReal

/-! ## Each sign, with its range -/

Theorem sumOver
  ∑ i ∈ S, f i = ∑ i ∈ S, f i
Proof
  Then the desired result follows
    := rfl

Theorem sumTyped
  ∑ i : Fin 3, f i = ∑ i : Fin 3, f i
Proof
  Then the desired result follows
    := rfl

Theorem prodOver
  ∏ i ∈ S, f i = ∏ i ∈ S, f i
Proof
  Then the desired result follows
    := rfl

Theorem unionOf
  ⋃ i, A i = ⋃ i, A i
Proof
  Then the desired result follows
    := rfl

Theorem interOver
  ⋂ i ∈ S, A i = ⋂ i ∈ S, A i
Proof
  Then the desired result follows
    := rfl

Theorem supOf
  ⨆ i, A i = ⨆ i, A i
Proof
  Then the desired result follows
    := rfl

Theorem infOf
  ⨅ i, A i = ⨅ i, A i
Proof
  Then the desired result follows
    := rfl

Theorem infiniteSum
  ∑' i, u i = ∑' i, u i
Proof
  Then the desired result follows
    := rfl

Theorem infiniteProduct
  ∏' i, u i = ∏' i, u i
Proof
  Then the desired result follows
    := rfl

Theorem limitOf
  lim n → ∞, h n = lim n → ∞, h n
Proof
  Then the desired result follows
    := rfl

Theorem ownRange
  ∑ n ≤ t, h n = ∑ n ≤ t, h n
Proof
  Then the desired result follows
    := rfl

Theorem twoBounds
  ∑ 1 ≤ n ≤ t, h n = ∑ 1 ≤ n ≤ t, h n
Proof
  Then the desired result follows
    := rfl

/-! ## Conditions, and ranges with a comma of their own -/

Theorem condition
  ∑ i ∈ S with i ≤ m, f i = ∑ i ∈ S with i ≤ m, f i
Proof
  Then the desired result follows
    := rfl

Theorem commaInCondition
  ∑ i ∈ S with ∀ j ∈ S, j ≤ i, f i = ∑ i ∈ S with ∀ j ∈ S, j ≤ i, f i
Proof
  Then the desired result follows
    := rfl

Theorem commaInRange
  ∑ i ∈ ({m, n} : Finset ℕ), f i = ∑ i ∈ ({m, n} : Finset ℕ), f i
Proof
  Then the desired result follows
    := rfl

/-! ## Sums inside sums, exponents and words -/

Theorem nested
  ∑ i ∈ S, ∑ j ∈ S, f (i ⋅ j) = ∑ i ∈ S, ∑ j ∈ S, f (i ⋅ j)
Proof
  Then the desired result follows
    := rfl

Theorem exponent
  x ^ (∑ i ∈ S, f i) = x ^ (∑ i ∈ S, f i)
Proof
  Then the desired result follows
    := rfl

Theorem longRange
  ∑ i ∈ Finset.filter (fun j ↦ j ≤ m) (Finset.range (m + n)), f i = ∑ i ∈ Finset.filter (fun j ↦ j ≤ m) (Finset.range (m + n)), f i
Proof
  Then the desired result follows
    := rfl

Theorem words
  Suppose the series ∑ n ≥ 1, h n converges
  Then the series ∑ n ≥ 1, h n converges
Proof
  Then the series ∑ n ≥ 1, h n converges, as desired
    := ‹the series ∑ n ≥ 1, h n converges›

/-! ## Integrals -/

Theorem between
  ∫ s in a..b, g s = ∫ s in a..b, g s
Proof
  Then the desired result follows
    := rfl

Theorem boundsInParentheses
  ∫ s in (a + 1)..(b + 1), g s = ∫ s in (a + 1)..(b + 1), g s
Proof
  Then the desired result follows
    := rfl

Theorem overSet
  ∫ s in Set.Icc a b, g s = ∫ s in Set.Icc a b, g s
Proof
  Then the desired result follows
    := rfl

Theorem overType
  ∫ s : ℝ, g s = ∫ s : ℝ, g s
Proof
  Then the desired result follows
    := rfl

Theorem overAll
  ∫ s, g s = ∫ s, g s
Proof
  Then the desired result follows
    := rfl

Theorem integralOfSum
  ∫ s in a..b, g s + c = ∫ s in a..b, g s + c
Proof
  Then the desired result follows
    := rfl

/-! ## Where the body ends -/

Theorem bodyAtLevel
  ∏ i ∈ S, m ⋅ f i = ∏ i ∈ S, m ⋅ f i
Proof
  Then the desired result follows
    := rfl

Theorem unionInBody
  ⋃ i, A i ∪ B = ⋃ i, A i ∪ B
Proof
  Then the desired result follows
    := rfl

Theorem followed
  ∑ i ∈ S, f i + m = ∑ i ∈ S, f i + m
Proof
  Then the desired result follows
    := rfl

Theorem followedInside
  m + ∑ i ∈ S, f i + n = m + ∑ i ∈ S, f i + n
Proof
  Then the desired result follows
    := rfl

Theorem bodyTighter
  ∑ i ∈ S, m ⋅ f i = ∑ i ∈ S, m ⋅ f i
Proof
  Then the desired result follows
    := rfl

Theorem last
  m + ∑ i ∈ S, f i = m + ∑ i ∈ S, f i
Proof
  Then the desired result follows
    := rfl

Theorem followedLooser
  ∏ i ∈ S, f i + m = ∏ i ∈ S, f i + m
Proof
  Then the desired result follows
    := rfl

Theorem typedParentheses
  (∑ i ∈ S, f i) ⋅ m = (∑ i ∈ S, f i) ⋅ m
Proof
  Then the desired result follows
    := rfl

Theorem quotient
  ∏ i ∈ S, h i / a = ∏ i ∈ S, h i / a
Proof
  Then the desired result follows
    := rfl

/-! ## A sign with nothing at it, where a side of a fraction or a script begins -/

Theorem barOverSet
  (∑ f over S) / m = (∑ f over S) / m
Proof
  Then the desired result follows
    := rfl

Theorem barMeasure
  a / (∫ s, g s ∂MeasureTheory.volume) = a / (∫ s, g s ∂MeasureTheory.volume)
Proof
  Then the desired result follows
    := rfl

Theorem barOverAll
  (∫ s, g s) / a = (∫ s, g s) / a
Proof
  Then the desired result follows
    := rfl

Theorem scriptOverSet
  x ^ (∑ f over S) = x ^ (∑ f over S)
Proof
  Then the desired result follows
    := rfl

/-! ## No big operators: every sign shows as itself -/

Theorem noComma
  ∑ f over S = ∑ f over S
Proof
  Then the desired result follows
    := rfl

Theorem twoCommas
  ∑ i, j, g (h (i + j)) = ∑ i, j, g (h (i + j))
Proof
  Then the desired result follows
    := rfl

Theorem measure
  ∫ s, g s ∂MeasureTheory.volume = ∫ s, g s ∂MeasureTheory.volume
Proof
  Then the desired result follows
    := rfl

Theorem twoNames
  ∫ (r) (s), g (r + s) = ∫ (r) (s), g (r + s)
Proof
  Then the desired result follows
    := rfl

/-! ## Lean reads these in two ways, which would look different: they stay as source -/

Theorem powerInRange
  ∑ n ≤ t ^ 2, h n = ∑ n ≤ t ^ 2, h n
Proof
  Then the desired result follows
    := rfl

Theorem applicationInBody
  ∑ n < m, f n = ∑ n < m, f n
Proof
  Then the desired result follows
    := rfl

end BigOperators
