import ArtaReader.Almanac.ExtendedReals
import ArtaReader.Almanac.Sets
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

-- the analysis behind countable box covers.

namespace Arta.Almanac.Volume

arta_chunk

open scoped Classical BigOperators ENNReal NNReal Topology
open Set Arta.Almanac.Sets
open Arta.Almanac.Functions

Definition rectangle
  Let n ∈ ℕ and u, r : Fin n → ℝ.
  Define rectangle u r = Set.pi Set.univ (fun k ↦ Set.Ioo (u k) (u k + r k)).

Theorem rectangle_measure
  Let n ∈ ℕ and u, r : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ r k.
  Then MeasureTheory.volume (rectangle u r) = ENNReal.ofReal (∏ k, r k).
Proof
  We have MeasureTheory.volume (rectangle u r) = ∏ k, ENNReal.ofReal (r k)
    := by simp only [rectangle, Real.volume_pi_Ioo, add_sub_cancel_left]
  Thus MeasureTheory.volume (rectangle u r) = ENNReal.ofReal (∏ k, r k), as desired
    := by rw [this, ENNReal.ofReal_prod_of_nonneg]; exact fun k _ ↦ (‹∀ k, 0 ≤ r k›) k

/-- In the sup metric on `Fin n → ℝ`, an open ball is an open cube. -/
Theorem ball_rectangle
  Let n ∈ ℕ and u : Fin n → ℝ and r ∈ ℝ.
  Suppose 0 < r.
  Then Metric.ball u r = rectangle (fun k ↦ u k - r) (fun _ ↦ 2 ⋅ r).
Proof
  Because 0 < r, Metric.ball u r = Set.pi Set.univ (fun k ↦ Set.Ioo (u k - r) (u k + r))
    := by simp only [ball_pi u (‹0 < r›), Real.ball_eq_Ioo]
  We claim that (∀ k, u k - r + 2 ⋅ r = u k + r)
    Let k ∈ Fin n
    Then u k - r + 2 ⋅ r = u k + r, as desired
      := by ring
  Thus Metric.ball u r = rectangle (fun k ↦ u k - r) (fun _ ↦ 2 ⋅ r), as desired
    := by rw [‹Metric.ball u r = Set.pi Set.univ (fun k ↦ Set.Ioo (u k - r) (u k + r))›];
          simp only [rectangle, this]

/-- A countable cover by closed balls with controlled total volume; in the sup metric on
`Fin n → ℝ`, these balls are closed cubes. -/
Theorem countable_closed_cubes
  Let n ∈ ℕ and S ⊆ (Fin n → ℝ) and ε ∈ ℝ≥0∞.
  Suppose ε ≠ 0.
  Then ∃ t : Set (Fin n → ℝ), ∃ r : (Fin n → ℝ) → ℝ,
    t.Countable ∧ (∀ x ∈ t, 0 < r x) ∧
    S ⊆ ⋃ x ∈ t, Metric.closedBall x (r x) ∧
    (∑' x : t, MeasureTheory.volume (Metric.closedBall x.val (r x.val))) ≤
      MeasureTheory.volume S + ε.
Proof
  Define radii = fun _ : Fin n → ℝ ↦ Set.Ioi (0 : ℝ)
  We claim that (∀ x ∈ S, ∀ δ > 0, (radii x ∩ Set.Ioo 0 δ) is nonempty)
    Let x ∈ S
    Let δ ∈ ℝ
    Suppose 0 < δ
    We have 0 < δ / 2
      := by linarith
    We have δ / 2 < δ
      := by linarith
    Thus (radii x ∩ Set.Ioo 0 δ) is nonempty, as desired
      := ⟨δ / 2, ‹0 < δ / 2›, ‹0 < δ / 2›, this⟩
  Choose t, r such that (t : Set (Fin n → ℝ)).Countable ∧ t ⊆ S ∧ (∀ x ∈ t, r x ∈ radii x) ∧
      S ⊆ ⋃ x ∈ t, Metric.closedBall x (r x) ∧
      (∑' x : t, MeasureTheory.volume (Metric.closedBall x.val (r x.val))) ≤
        MeasureTheory.volume S + ε, and call this cover
    := Besicovitch.exists_closedBall_covering_tsum_measure_le
      MeasureTheory.volume (‹ε ≠ 0›) radii S this
  Take t
  Take r
  Thus t.Countable ∧ (∀ x ∈ t, 0 < r x) ∧
      S ⊆ ⋃ x ∈ t, Metric.closedBall x (r x) ∧
      (∑' x : t, MeasureTheory.volume (Metric.closedBall x.val (r x.val))) ≤
        MeasureTheory.volume S + ε, as desired using cover
    := ⟨cover.1, cover.2.2.1, cover.2.2.2⟩

Theorem enumerate_rectangles
  Let n ∈ ℕ and S ⊆ (Fin n → ℝ).
  Let t ⊆ (Fin n → ℝ) and u, r : t → Fin n → ℝ.
  Suppose t.Countable.
  Suppose ∀ x, ∀ k, 0 < r x k.
  Suppose S ⊆ ⋃ x, rectangle (u x) (r x).
  Then ∃ I : Set ℕ, ∃ U R : ℕ → Fin n → ℝ,
    (∀ i ∈ I, ∀ k, 0 < R i k) ∧
    S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) ∧
    (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) =
      ∑' x, ENNReal.ofReal (∏ k, r x k).
Proof
  Because t.Countable, choose q ∈ t → ℕ such that q is injective, and call this injective
    := @Countable.exists_injective_nat t (‹t.Countable›).to_subtype
  Define U = Function.extend q u (fun _ _ ↦ 0)
  Define R = Function.extend q r (fun _ _ ↦ 0)
  Define I = Set.range q
  Define cost = fun x : t ↦ ENNReal.ofReal (∏ k, r x k)
  We have ∀ x, U (q x) = u x, and call this centers using injective
    := injective.extend_apply u (fun _ _ ↦ 0)
  We have ∀ x, R (q x) = r x, and call this sides using injective
    := injective.extend_apply r (fun _ _ ↦ 0)
  We claim that (∀ i ∈ I, ∀ k, 0 < R i k)
    Let i ∈ I
    Choose x such that q x = i
      := ‹i ∈ I›
    Let k ∈ Fin n
    Because ∀ x, ∀ k, 0 < r x k, 0 < R i k, as desired using sides, since q x = i
      := by rw [← ‹q x = i›, sides]; exact (‹∀ x, ∀ k, 0 < r x k›) x k
  We claim that (S ⊆ ⋃ i ∈ I, rectangle (U i) (R i))
    Let y ∈ S
    Because S ⊆ ⋃ x, rectangle (u x) (r x), y ∈ ⋃ x, rectangle (u x) (r x), since y ∈ S
      := (‹S ⊆ ⋃ x, rectangle (u x) (r x)›) ‹y ∈ S›
    Choose x such that y ∈ rectangle (u x) (r x), and call this member
      := Set.mem_iUnion.mp this
    We have q x ∈ I
      := ⟨x, rfl⟩
    We have y ∈ rectangle (U (q x)) (R (q x)) using member, centers and sides
      := by rw [centers, sides]; exact member
    We have ∃ i, y ∈ ⋃ (_ : i ∈ I), rectangle (U i) (R i)
      := ⟨q x, Set.mem_iUnion.mpr ⟨‹q x ∈ I›, this⟩⟩
    Thus y ∈ ⋃ i ∈ I, rectangle (U i) (R i), as desired
      := Set.mem_iUnion.mpr this
  We claim that (∀ i, (if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) =
      Function.extend q cost 0 i)
    Let i ∈ ℕ
    We consider the cases of i ∈ I
    Case i ∈ I
      Choose x such that q x = i
        := ‹i ∈ I›
      Because q x = i, ENNReal.ofReal (∏ k, R i k) = Function.extend q cost 0 i, as desired
          using sides and injective
        := by rw [← ‹q x = i›, sides, injective.extend_apply]
    Case i ∉ I
      We have ¬ ∃ x, q x = i
        := ‹i ∉ I›
      Thus 0 = Function.extend q cost 0 i, as desired
        := by rw [Function.extend_apply' (f := q) cost 0 i this]; exact rfl
  We have (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) =
      ∑' i, Function.extend q cost 0 i, and call this reindexed
    := tsum_congr this
  We have (∑' i, Function.extend q cost 0 i) = ∑' x, cost x using injective
    := tsum_extend_zero injective cost
  Take I
  Take U
  Take R
  Thus (∀ i ∈ I, ∀ k, 0 < R i k) ∧
      S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) ∧
      (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) =
        ∑' x, ENNReal.ofReal (∏ k, r x k), as desired using reindexed
    := ⟨‹∀ i ∈ I, ∀ k, 0 < R i k›,
      ‹S ⊆ ⋃ i ∈ I, rectangle (U i) (R i)›,
      reindexed.trans this⟩

Theorem rectangle_covers_bound
  Let n ∈ ℕ and S ⊆ (Fin n → ℝ) and ε ∈ ℝ≥0∞ and c ∈ ℝ.
  Suppose ε ≠ 0.
  Suppose 1 < c.
  Then ∃ I : Set ℕ, ∃ U R : ℕ → Fin n → ℝ,
    (∀ i ∈ I, ∀ k, 0 < R i k) ∧
    S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) ∧
    (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ≤
      ENNReal.ofReal (c ^ n) ⋅ (MeasureTheory.volume S + ε).
Proof
  Choose t, r such that (t : Set (Fin n → ℝ)).Countable ∧ (∀ x ∈ t, 0 < r x) ∧
      S ⊆ ⋃ x ∈ t, Metric.closedBall x (r x) ∧
      (∑' x : t, MeasureTheory.volume (Metric.closedBall x.val (r x.val))) ≤
        MeasureTheory.volume S + ε, and call this cubes using countable_closed_cubes
    := countable_closed_cubes S (‹ε ≠ 0›)
  Define U = fun x : t ↦ fun k ↦ x.val k - c ⋅ r x.val
  Define R = fun x : t ↦ fun _ : Fin n ↦ 2 ⋅ (c ⋅ r x.val)
  Because 1 < c, 0 < c
    := by linarith
  We claim that (∀ x : t, 0 < r x.val ∧ r x.val < c ⋅ r x.val)
    Let x : t
    We have 0 < r x.val using cubes
      := cubes.2.1 x.val x.property
    Because 1 < c, r x.val < c ⋅ r x.val, since 0 < r x.val
      := by nlinarith
    Thus 0 < r x.val ∧ r x.val < c ⋅ r x.val, as desired
      := ⟨‹0 < r x.val›, this⟩
  We have ∀ x : t, 0 < r x.val ∧ r x.val < c ⋅ r x.val, and call this radii
    := this
  We claim that (∀ x : t, ∀ k, 0 < R x k)
    Let x : t
    Let k ∈ Fin n
    We have 0 < r x.val using radii
      := (radii x).1
    We have 0 < c ⋅ r x.val
      := mul_pos ‹0 < c› this
    Then 0 < R x k, as desired
      := mul_pos (by norm_num) this
  We claim that (S ⊆ ⋃ x : t, rectangle (U x) (R x))
    Let y ∈ S
    We have y ∈ ⋃ x ∈ t, Metric.closedBall x (r x) using cubes
      := cubes.2.2.1 ‹y ∈ S›
    We have ∃ x, ∃ _ : x ∈ t, y ∈ Metric.closedBall x (r x)
      := Set.mem_iUnion₂.mp this
    Choose x ∈ t such that y ∈ Metric.closedBall x (r x), and call this member
      := by simp only [exists_prop] at this; exact this
    Choose z such that (z : t).val = x, and call this point using member
      := ⟨⟨x, member.1⟩, rfl⟩
    We have r x < c ⋅ r x using radii and point
      := by rw [← point]; exact (radii z).2
    We have y ∈ Metric.ball x (c ⋅ r x) using member
      := Metric.closedBall_subset_ball this member.2
    We have 0 < r x using cubes and member
      := cubes.2.1 x member.1
    We have 0 < c ⋅ r x
      := mul_pos ‹0 < c› this
    By ball_rectangle, y ∈ rectangle (U z) (R z) using point
      := by simp only [U, R, point]; rw [← ball_rectangle x this];
            exact ‹y ∈ Metric.ball x (c ⋅ r x)›
    Thus y ∈ ⋃ x : t, rectangle (U x) (R x), as desired
      := Set.mem_iUnion.mpr ⟨z, this⟩
  Choose I, A, B such that (∀ i ∈ I, ∀ k, 0 < B i k) ∧
      S ⊆ ⋃ i ∈ I, rectangle (A i) (B i) ∧
      (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, B i k) else 0) =
        ∑' x, ENNReal.ofReal (∏ k, R x k), and call this enumerated
      using enumerate_rectangles and cubes
    := enumerate_rectangles cubes.1 ‹∀ x : t, ∀ k, 0 < R x k› this
  We claim that (∀ x : t, ENNReal.ofReal (∏ k, R x k) =
      ENNReal.ofReal (c ^ n) ⋅ MeasureTheory.volume (Metric.closedBall x.val (r x.val)))
    Let x : t
    We have 2 ⋅ (c ⋅ r x.val) = c ⋅ (2 ⋅ r x.val)
      := by ring
    We have (∏ k, R x k) = c ^ n ⋅ (2 ⋅ r x.val) ^ n
      := by simp only [R, Finset.prod_const, Finset.card_univ, Fintype.card_fin, this, mul_pow]
    We have 0 ≤ r x.val using radii
      := (radii x).1.le
    We have 0 ≤ c ^ n
      := pow_nonneg ‹0 < c›.le n
    Thus ENNReal.ofReal (∏ k, R x k) =
        ENNReal.ofReal (c ^ n) ⋅ MeasureTheory.volume (Metric.closedBall x.val (r x.val)),
        as desired
      := by rw [‹(∏ k, R x k) = c ^ n ⋅ (2 ⋅ r x.val) ^ n›,
          Real.volume_pi_closedBall x.val ‹0 ≤ r x.val›, Fintype.card_fin,
          ENNReal.ofReal_mul this]
  We have (∑' x, ENNReal.ofReal (∏ k, R x k)) =
      ∑' x : t, ENNReal.ofReal (c ^ n) ⋅
        MeasureTheory.volume (Metric.closedBall x.val (r x.val))
    := tsum_congr this
  We have (∑' x : t, ENNReal.ofReal (c ^ n) ⋅
      MeasureTheory.volume (Metric.closedBall x.val (r x.val))) =
      ENNReal.ofReal (c ^ n) ⋅ ∑' x : t,
        MeasureTheory.volume (Metric.closedBall x.val (r x.val))
    := ENNReal.tsum_mul_left
  We have (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, B i k) else 0) =
      ENNReal.ofReal (c ^ n) ⋅ ∑' x : t,
        MeasureTheory.volume (Metric.closedBall x.val (r x.val)), and call this total
      using enumerated
    := by
      rw [enumerated.2.2, ‹(∑' x, ENNReal.ofReal (∏ k, R x k)) =
        ∑' x : t, ENNReal.ofReal (c ^ n) ⋅
          MeasureTheory.volume (Metric.closedBall x.val (r x.val))›, this]
  We have ENNReal.ofReal (c ^ n) ⋅ (∑' x : t,
      MeasureTheory.volume (Metric.closedBall x.val (r x.val))) ≤
      ENNReal.ofReal (c ^ n) ⋅ (MeasureTheory.volume S + ε) using cubes
    := mul_le_mul_right cubes.2.2.2 _
  Take I
  Take A
  Take B
  Thus (∀ i ∈ I, ∀ k, 0 < B i k) ∧
      S ⊆ ⋃ i ∈ I, rectangle (A i) (B i) ∧
      (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, B i k) else 0) ≤
        ENNReal.ofReal (c ^ n) ⋅ (MeasureTheory.volume S + ε), as desired using enumerated and total
    := ⟨enumerated.1, enumerated.2.1, total.le.trans this⟩

Theorem limit_dilations
  Let n ∈ ℕ and a, b ∈ ℝ≥0∞.
  Suppose ∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal (c ^ n) ⋅ b.
  Then a ≤ b.
Proof
  Define power = fun c : ℝ ↦ ENNReal.ofReal (c ^ n)
  Define scaled = fun c : ℝ ↦ power c ⋅ b
  We have Continuous (fun c : ℝ ↦ c ^ n)
    := continuous_id.pow n
  We have Continuous power
    := ENNReal.continuous_ofReal.comp this
  We have power 1 ≠ 0
    := by simp only [power, one_pow, ENNReal.ofReal_one, ne_eq, one_ne_zero, not_false_eq_true]
  We have ContinuousAt (fun x : ℝ≥0∞ ↦ x ⋅ b) (power 1)
    := ENNReal.continuousAt_mul_const (Or.inr this)
  We have ContinuousAt scaled 1
    := this.comp ‹Continuous power›.continuousAt
  We have Filter.Tendsto scaled (nhdsWithin 1 (Set.Ioi 1)) (nhds (scaled 1))
    := this.tendsto.mono_left nhdsWithin_le_nhds
  We have Filter.Tendsto scaled (nhdsWithin 1 (Set.Ioi 1)) (nhds b)
    := by simp only [scaled, power, one_pow, ENNReal.ofReal_one, one_mul] at this; exact this
  Because ∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal (c ^ n) ⋅ b, ∀ᶠ c in nhdsWithin 1 (Set.Ioi 1), a ≤ scaled c
    := Filter.Eventually.mono self_mem_nhdsWithin (‹∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal (c ^ n) ⋅ b›)
  Thus a ≤ b, as desired
    := ge_of_tendsto ‹Filter.Tendsto scaled (nhdsWithin 1 (Set.Ioi 1)) (nhds b)› this

Theorem infimum_from_rectangles
  Let n ∈ ℕ and S ⊆ (Fin n → ℝ) and A ⊆ ℝ≥0∞.
  Suppose ∀ a ∈ A, MeasureTheory.volume S ≤ a.
  Suppose ∀ I : Set ℕ, ∀ U R : ℕ → Fin n → ℝ,
    (∀ i ∈ I, ∀ k, 0 < R i k) →
    S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) →
    (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ∈ A.
  Then sInf A = MeasureTheory.volume S.
Proof
  Because ∀ a ∈ A, MeasureTheory.volume S ≤ a, MeasureTheory.volume S ≤ sInf A
    := le_sInf (‹∀ a ∈ A, MeasureTheory.volume S ≤ a›)
  We claim that (sInf A ≤ MeasureTheory.volume S)
    It suffices to show that ∀ ε : ℝ≥0, 0 < ε → MeasureTheory.volume S < ∞ →
        sInf A ≤ MeasureTheory.volume S + ε
      := ENNReal.le_of_forall_pos_le_add
    Let ε ∈ ℝ≥0
    Suppose 0 < ε
    Suppose MeasureTheory.volume S < ∞
    By limit_dilations, it suffices to show that ∀ c : ℝ, 1 < c →
        sInf A ≤ ENNReal.ofReal (c ^ n) ⋅ (MeasureTheory.volume S + ε)
      := limit_dilations
    Let c ∈ ℝ
    Suppose 1 < c
    We have (ε : ℝ≥0∞) ≠ 0
      := (ENNReal.coe_pos.mpr ‹0 < ε›).ne'
    Choose I, U, R such that (∀ i ∈ (I : Set ℕ), ∀ k, 0 < R i k) ∧
        S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) ∧
        (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ≤
          ENNReal.ofReal (c ^ n) ⋅ (MeasureTheory.volume S + ε),
        and call this approximation using rectangle_covers_bound
      := rectangle_covers_bound S this ‹1 < c›
    Because ∀ I : Set ℕ, ∀ U R : ℕ → Fin n → ℝ, (∀ i ∈ I, ∀ k, 0 < R i k) → S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) → (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ∈ A, (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ∈ A
        using approximation
      := (‹∀ I : Set ℕ, ∀ U R : ℕ → Fin n → ℝ, (∀ i ∈ I, ∀ k, 0 < R i k) → S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) → (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ∈ A›) I U R approximation.1 approximation.2.1
    We have sInf A ≤ ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0
      := sInf_le this
    Thus sInf A ≤ ENNReal.ofReal (c ^ n) ⋅ (MeasureTheory.volume S + ε), as desired
        using approximation
      := this.trans approximation.2.2
  Thus sInf A = MeasureTheory.volume S, as desired
    := le_antisymm this ‹MeasureTheory.volume S ≤ sInf A›

Theorem measure_countable_cover
  Let n ∈ ℕ and S ⊆ (Fin n → ℝ) and I ⊆ ℕ.
  Let B : ℕ → Set (Fin n → ℝ) and a : ℕ → ℝ≥0∞.
  Suppose S ⊆ ⋃ i ∈ I, B i.
  Suppose ∀ i ∈ I, MeasureTheory.volume (B i) = a i.
  Then MeasureTheory.volume S ≤ ∑' i, if i ∈ I then a i else 0.
Proof
  Because S ⊆ ⋃ i ∈ I, B i, MeasureTheory.volume S ≤ MeasureTheory.volume (⋃ i ∈ I, B i)
    := MeasureTheory.measure_mono (‹S ⊆ ⋃ i ∈ I, B i›)
  We have MeasureTheory.volume (⋃ i ∈ I, B i) ≤ ∑' i : I, MeasureTheory.volume (B i.val)
    := MeasureTheory.measure_biUnion_le MeasureTheory.volume I.to_countable B
  We have MeasureTheory.volume S ≤ ∑' i : I, MeasureTheory.volume (B i.val)
    := ‹MeasureTheory.volume S ≤ MeasureTheory.volume (⋃ i ∈ I, B i)›.trans this
  Because ∀ i ∈ I, MeasureTheory.volume (B i) = a i, (∑' i : I, MeasureTheory.volume (B i.val)) = ∑' i : I, a i.val
    := tsum_congr (fun i ↦ (‹∀ i ∈ I, MeasureTheory.volume (B i) = a i›) i.val i.property)
  We have (∑' i : I, a i.val) = ∑' i, if i ∈ I then a i else 0
    := tsum_subtype I a
  Thus MeasureTheory.volume S ≤ ∑' i, if i ∈ I then a i else 0, as desired
    := by rw [← this, ← ‹(∑' i : I, MeasureTheory.volume (B i.val)) = ∑' i : I, a i.val›];
          exact ‹MeasureTheory.volume S ≤ ∑' i : I, MeasureTheory.volume (B i.val)›

Theorem orthogonal_image
  Let n ∈ ℕ and q : Fin n → Fin n → ℝ and S ⊆ (Fin n → ℝ).
  Suppose ∀ i j, (∑ k, q i k ⋅ q j k) = if i = j then 1 else 0.
  Then MeasureTheory.volume ((fun x ↦ fun k ↦ ∑ i, x i ⋅ q i k) '' S) = MeasureTheory.volume S.
Proof
  Define M = Matrix.of (fun k i ↦ q i k)
  We claim that ((Matrix.transpose M) ⋅ M = 1)
    It suffices to show that ∀ i j, ((Matrix.transpose M) ⋅ M) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      := Matrix.ext
    Let i ∈ Fin n
    Let j ∈ Fin n
    Because ∀ i j, (∑ k, q i k ⋅ q j k) = if i = j then 1 else 0, ((Matrix.transpose M) ⋅ M) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j, as desired
      := by simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, (‹∀ i j, (∑ k, q i k ⋅ q j k) = if i = j then 1 else 0›), Matrix.one_apply]
  We have Matrix.det ((Matrix.transpose M) ⋅ M) = Matrix.det (1 : Matrix (Fin n) (Fin n) ℝ)
    := congrArg Matrix.det this
  We have (Matrix.det M) ⋅ (Matrix.det M) = 1
    := by rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; exact this
  We have 0 ≤ |Matrix.det M|
    := abs_nonneg _
  We have |Matrix.det M| ^ 2 = (Matrix.det M) ^ 2
    := sq_abs _
  We have |Matrix.det M| = 1
    := by nlinarith only [‹(Matrix.det M) ⋅ (Matrix.det M) = 1›,
        ‹0 ≤ |Matrix.det M|›, this]
  We have |LinearMap.det (Matrix.toLin' M)| = 1
    := by rw [LinearMap.det_toLin', this]
  We have MeasureTheory.volume ((Matrix.toLin' M) '' S) = MeasureTheory.volume S
    := by rw [MeasureTheory.Measure.addHaar_image_linearMap, this, ENNReal.ofReal_one, one_mul]
  We claim that ((fun x ↦ fun k ↦ ∑ i, x i ⋅ q i k) = (Matrix.toLin' M))
    It suffices to show that ∀ x, (fun k ↦ ∑ i, x i ⋅ q i k) = Matrix.toLin' M x
      := funext
    Let x ∈ Fin n → ℝ
    It suffices to show that ∀ k, (∑ i, x i ⋅ q i k) = Matrix.toLin' M x k
      := funext
    Let k ∈ Fin n
    Then (∑ i, x i ⋅ q i k) = Matrix.toLin' M x k, as desired
      := by simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, mul_comm]
  Thus MeasureTheory.volume ((fun x ↦ fun k ↦ ∑ i, x i ⋅ q i k) '' S) = MeasureTheory.volume S,
      as desired
    := by rw [this]; exact ‹MeasureTheory.volume ((Matrix.toLin' M) '' S) = MeasureTheory.volume S›

Theorem translated_measure
  Let n ∈ ℕ and u : Fin n → ℝ and S ⊆ (Fin n → ℝ).
  Then MeasureTheory.volume ((fun x ↦ u + x) '' S) = MeasureTheory.volume S.
Proof
  Then MeasureTheory.volume ((fun x ↦ u + x) '' S) = MeasureTheory.volume S, as desired
    := by rw [Set.image_add_left, MeasureTheory.measure_preimage_add]

Theorem diagonal_image
  Let n ∈ ℕ and s : Fin n → ℝ and S ⊆ (Fin n → ℝ).
  Suppose ∀ k, 0 ≤ s k.
  Then MeasureTheory.volume ((fun x ↦ fun k ↦ s k ⋅ x k) '' S) =
    ENNReal.ofReal (∏ k, s k) ⋅ MeasureTheory.volume S.
Proof
  Define M = Matrix.diagonal s
  Because ∀ k, 0 ≤ s k, 0 ≤ ∏ k, s k
    := Finset.prod_nonneg (fun k _ ↦ (‹∀ k, 0 ≤ s k›) k)
  We have |LinearMap.det (Matrix.toLin' M)| = ∏ k, s k
    := by rw [LinearMap.det_toLin', Matrix.det_diagonal, abs_of_nonneg this]
  We have MeasureTheory.volume ((Matrix.toLin' M) '' S) =
      ENNReal.ofReal (∏ k, s k) ⋅ MeasureTheory.volume S
    := by rw [MeasureTheory.Measure.addHaar_image_linearMap, this]
  We claim that ((fun x ↦ fun k ↦ s k ⋅ x k) = (Matrix.toLin' M))
    It suffices to show that ∀ x, (fun k ↦ s k ⋅ x k) = Matrix.toLin' M x
      := funext
    Let x ∈ Fin n → ℝ
    It suffices to show that ∀ k, s k ⋅ x k = Matrix.toLin' M x k
      := funext
    Let k ∈ Fin n
    Then s k ⋅ x k = Matrix.toLin' M x k, as desired
      := by simp only [Matrix.toLin'_apply, M, Matrix.mulVec_diagonal]
  Thus MeasureTheory.volume ((fun x ↦ fun k ↦ s k ⋅ x k) '' S) =
      ENNReal.ofReal (∏ k, s k) ⋅ MeasureTheory.volume S, as desired
    := by rw [this]; exact ‹MeasureTheory.volume ((Matrix.toLin' M) '' S) =
      ENNReal.ofReal (∏ k, s k) ⋅ MeasureTheory.volume S›

Definition coverInfimum
  Let X be a set.
  Let B be a set.
  Let n ∈ ℕ and good : B → Prop and box : B → X → (Fin n → ℝ) → Set X and S ⊆ X.
  Define coverInfimum good box S = sInf {a : ℝ≥0∞ |
    ∃ e : B, ∃ I : Set ℕ, ∃ u : ℕ → X, ∃ r : ℕ → Fin n → ℝ,
      good e ∧ (∀ i ∈ I, ∀ k, 0 < r i k) ∧
      S ⊆ ⋃ i ∈ I, box e (u i) (r i) ∧
      a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0}.

Theorem coverInfimum_coordinates
  Let X be a set.
  Let B be a set.
  Let n ∈ ℕ and good : B → Prop and box : B → X → (Fin n → ℝ) → Set X and S ⊆ X.
  Let c : X ≃ (Fin n → ℝ) and e₀ ∈ B.
  Suppose good e₀.
  Suppose ∀ e, good e → ∀ u r, (∀ k, 0 < r k) →
    MeasureTheory.volume (c '' box e u r) = ENNReal.ofReal (∏ k, r k).
  Suppose ∀ u r, (∀ k, 0 < r k) → c '' box e₀ u r = rectangle (c u) r.
  Then coverInfimum good box S = MeasureTheory.volume (c '' S).
Proof
  Define costs = {a : ℝ≥0∞ |
    ∃ e : B, ∃ I : Set ℕ, ∃ u : ℕ → X, ∃ r : ℕ → Fin n → ℝ,
      good e ∧ (∀ i ∈ I, ∀ k, 0 < r i k) ∧
      S ⊆ ⋃ i ∈ I, box e (u i) (r i) ∧
      a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0}
  We claim that (∀ a ∈ costs, MeasureTheory.volume (c '' S) ≤ a)
    Let a ∈ costs
    Choose e, I, u, r such that good e ∧ (∀ i ∈ (I : Set ℕ), ∀ k, 0 < (r : ℕ → Fin n → ℝ) i k) ∧
        S ⊆ ⋃ i ∈ I, box e ((u : ℕ → X) i) (r i) ∧
        a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0,
        and call this cover
      := ‹a ∈ costs›
    We have c '' S ⊆ c '' (⋃ i ∈ I, box e (u i) (r i)) using cover
      := Set.image_mono cover.2.2.1
    We have c '' S ⊆ ⋃ i ∈ I, c '' box e (u i) (r i)
      := by simp only [Set.image_iUnion] at this; exact this
    We claim that (∀ i ∈ I, MeasureTheory.volume (c '' box e (u i) (r i)) =
        ENNReal.ofReal (∏ k, r i k))
      Let i ∈ I
      We have ∀ k, 0 < r i k using cover
        := cover.2.1 i ‹i ∈ I›
      Because ∀ e, good e → ∀ u r, (∀ k, 0 < r k) → MeasureTheory.volume (c '' box e u r) = ENNReal.ofReal (∏ k, r k), MeasureTheory.volume (c '' box e (u i) (r i)) = ENNReal.ofReal (∏ k, r i k),
          as desired using cover, since ∀ k, 0 < r i k
        := (‹∀ e, good e → ∀ u r, (∀ k, 0 < r k) → MeasureTheory.volume (c '' box e u r) = ENNReal.ofReal (∏ k, r k)›) e cover.1 (u i) (r i) this
    By measure_countable_cover, MeasureTheory.volume (c '' S) ≤
        ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0
      := measure_countable_cover
        ‹c '' S ⊆ ⋃ i ∈ I, c '' box e (u i) (r i)› this
    Thus MeasureTheory.volume (c '' S) ≤ a, as desired using cover
      := by rw [cover.2.2.2]; exact this
  We claim that (∀ I : Set ℕ, ∀ U R : ℕ → Fin n → ℝ,
      (∀ i ∈ I, ∀ k, 0 < R i k) →
      c '' S ⊆ ⋃ i ∈ I, rectangle (U i) (R i) →
      (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ∈ costs)
    Let I : Set ℕ
    Let U : ℕ → Fin n → ℝ
    Let R : ℕ → Fin n → ℝ
    Suppose ∀ i ∈ I, ∀ k, 0 < R i k
    Suppose c '' S ⊆ ⋃ i ∈ I, rectangle (U i) (R i), and call this covered
    Define u = fun i ↦ c.symm (U i)
    We claim that (S ⊆ ⋃ i ∈ I, box e₀ (u i) (R i))
      Let x ∈ S
      We have c x ∈ c '' S
        := ⟨x, ‹x ∈ S›, rfl⟩
      We have c x ∈ ⋃ i ∈ I, rectangle (U i) (R i) using covered
        := covered this
      We have ∃ i, ∃ _ : i ∈ I, c x ∈ rectangle (U i) (R i)
        := Set.mem_iUnion₂.mp this
      Choose i ∈ I such that c x ∈ rectangle (U i) (R i), and call this member
        := by simp only [exists_prop] at this; exact this
      We have ∀ k, 0 < R i k using member
        := ‹∀ i ∈ I, ∀ k, 0 < R i k› i member.1
      Because ∀ u r, (∀ k, 0 < r k) → c '' box e₀ u r = rectangle (c u) r, c '' box e₀ (u i) (R i) = rectangle (U i) (R i), since ∀ k, 0 < R i k
        := by rw [(‹∀ u r, (∀ k, 0 < r k) → c '' box e₀ u r = rectangle (c u) r›) (u i) (R i) this];
              simp only [u, c.apply_symm_apply]
      We have c x ∈ c '' box e₀ (u i) (R i) using member
        := by rw [this]; exact member.2
      We have c.symm (c x) ∈ box e₀ (u i) (R i)
        := (Set.mem_image_iff_of_inverse c.left_inv c.right_inv).mp this
      We have x ∈ box e₀ (u i) (R i)
        := by rw [c.symm_apply_apply] at this; exact this
      We have ∃ i, x ∈ ⋃ (_ : i ∈ I), box e₀ (u i) (R i) using member
        := ⟨i, Set.mem_iUnion.mpr ⟨member.1, this⟩⟩
      Thus x ∈ ⋃ i ∈ I, box e₀ (u i) (R i), as desired
        := Set.mem_iUnion.mpr this
    Because (∀ i ∈ I, ∀ k, 0 < R i k) ∧ S ⊆ ⋃ i ∈ I, box e₀ (u i) (R i),
        (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) ∈ costs, since good e₀
      := ⟨e₀, I, u, R, (‹good e₀›), (‹(∀ i ∈ I, ∀ k, 0 < R i k) ∧ S ⊆ ⋃ i ∈ I, box e₀ (u i) (R i)›).1,
        (‹(∀ i ∈ I, ∀ k, 0 < R i k) ∧ S ⊆ ⋃ i ∈ I, box e₀ (u i) (R i)›).2, rfl⟩
  By infimum_from_rectangles, coverInfimum good box S = MeasureTheory.volume (c '' S), as desired
    := infimum_from_rectangles ‹∀ a ∈ costs, MeasureTheory.volume (c '' S) ≤ a› this

Definition frameBox
  Let n ∈ ℕ and u, r : Fin n → ℝ and q : Fin n → Fin n → ℝ.
  Define frameBox u r q =
    (fun a ↦ fun k ↦ u k + ∑ i, (r i ⋅ a i) ⋅ q i k) '' rectangle 0 (fun _ ↦ 1).

Theorem unit_rectangle_membership
  Let n ∈ ℕ and a : Fin n → ℝ.
  Then a ∈ rectangle 0 (fun _ ↦ 1) ↔ ∀ k, 0 < a k ∧ a k < 1.
Proof
  Then a ∈ rectangle 0 (fun _ ↦ 1) ↔ ∀ k, 0 < a k ∧ a k < 1, as desired
    := by simp only [rectangle, Set.mem_pi, Set.mem_univ, forall_true_left, Pi.zero_apply,
        zero_add, Set.mem_Ioo]

/-- The unit cube, stretched along the axes by positive factors, is a rectangle. -/
theorem dilated_cube {n : ℕ} (r : Fin n → ℝ) (positive : ∀ k, 0 < r k) :
    (fun a : Fin n → ℝ ↦ fun k ↦ r k * a k) '' rectangle 0 (fun _ ↦ 1) = rectangle 0 r :=
  Set.ext fun y ↦ by
    simp only [rectangle, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
      Pi.zero_apply, zero_add, Set.mem_Ioo]
    exact ⟨fun ⟨a, ha, h⟩ k ↦ h ▸ ⟨mul_pos (positive k) (ha k).1,
        by nlinarith [(ha k).1, (ha k).2, positive k]⟩,
      fun hy ↦ ⟨fun k ↦ y k / r k, fun k ↦ ⟨div_pos (hy k).1 (positive k),
        (div_lt_one (positive k)).mpr (hy k).2⟩,
        funext fun k ↦ mul_div_cancel₀ (y k) (positive k).ne'⟩⟩

Theorem frameBox_measure
  Let n ∈ ℕ and u, r : Fin n → ℝ and q : Fin n → Fin n → ℝ.
  Suppose ∀ k, 0 < r k.
  Suppose ∀ i j, (∑ k, q i k ⋅ q j k) = if i = j then 1 else 0.
  Then MeasureTheory.volume (frameBox u r q) = ENNReal.ofReal (∏ k, r k).
Proof
  Define cube = rectangle (0 : Fin n → ℝ) (fun _ ↦ 1)
  Define dilation = fun a : Fin n → ℝ ↦ fun k ↦ r k ⋅ a k
  Define rotate = fun a : Fin n → ℝ ↦ fun k ↦ ∑ i, a i ⋅ q i k
  Define shift = fun a : Fin n → ℝ ↦ u + a
  We have frameBox u r q = shift '' (rotate '' (dilation '' cube))
    := by rw [Set.image_image, Set.image_image]; exact rfl
  By translated_measure, MeasureTheory.volume (frameBox u r q) =
      MeasureTheory.volume (rotate '' (dilation '' cube))
    := by rw [this, translated_measure]
  By orthogonal_image, MeasureTheory.volume (rotate '' (dilation '' cube)) =
      MeasureTheory.volume (dilation '' cube)
    := orthogonal_image (dilation '' cube) (‹∀ i j, (∑ k, q i k ⋅ q j k) = if i = j then 1 else 0›)
  -- The dilated cube is a rectangle, measured as one: not by the change of variables for linear
  -- maps (`diagonal_image`), the library's version of Axler's 7.111, which the box volume is
  -- used to prove (`Corpus/Axler/Counterparts.lean`).
  By dilated_cube, dilation '' cube = rectangle 0 r
    := dilated_cube r (‹∀ k, 0 < r k›)
  By rectangle_measure, MeasureTheory.volume (dilation '' cube) = ENNReal.ofReal (∏ k, r k)
    := by rw [this]; exact rectangle_measure 0 fun k ↦ ((‹∀ k, 0 < r k›) k).le
  Thus MeasureTheory.volume (frameBox u r q) = ENNReal.ofReal (∏ k, r k), as desired
    := by rw [‹MeasureTheory.volume (frameBox u r q) =
          MeasureTheory.volume (rotate '' (dilation '' cube))›,
        ‹MeasureTheory.volume (rotate '' (dilation '' cube)) = MeasureTheory.volume (dilation '' cube)›,
        this]

Theorem diagonal_frameBox
  Let n ∈ ℕ and u, r : Fin n → ℝ.
  Suppose ∀ k, 0 < r k.
  Then frameBox u r (fun i k ↦ if i = k then 1 else 0) = rectangle u r.
Proof
  Define affine = fun k ↦ fun x : ℝ ↦ r k ⋅ x + u k
  We claim that (∀ k, affine k '' Set.Ioo 0 1 = Set.Ioo (u k) (u k + r k)), and call this intervals
    Let k ∈ Fin n
    Because ∀ k, 0 < r k, 0 < r k
      := (‹∀ k, 0 < r k›) k
    We have affine k '' Set.Ioo 0 1 = Set.Ioo (r k ⋅ 0 + u k) (r k ⋅ 1 + u k)
      := Set.image_affine_Ioo this (u k) 0 1
    Thus affine k '' Set.Ioo 0 1 = Set.Ioo (u k) (u k + r k), as desired
      := by rw [this, mul_zero, zero_add, mul_one, add_comm]
  We have Pi.map affine '' Set.pi Set.univ (fun _ ↦ Set.Ioo 0 1) =
      Set.pi Set.univ (fun k ↦ affine k '' Set.Ioo 0 1), and call this product_image
    := Set.piMap_image_univ_pi affine (fun _ ↦ Set.Ioo 0 1)
  We have Pi.map affine '' rectangle 0 (fun _ ↦ 1) = rectangle u r using product_image and intervals
    := by simp only [rectangle, Pi.zero_apply, zero_add, product_image, intervals]

  We claim that ((fun a ↦ fun k ↦ u k + ∑ i, (r i ⋅ a i) ⋅ (if i = k then 1 else 0)) =
      Pi.map affine)
    It suffices to show that ∀ a : Fin n → ℝ,
        (fun k ↦ u k + ∑ i, (r i ⋅ a i) ⋅ (if i = k then 1 else 0)) = Pi.map affine a
      := funext
    Let a ∈ Fin n → ℝ
    It suffices to show that ∀ k,
        u k + ∑ i, (r i ⋅ a i) ⋅ (if i = k then 1 else 0) = Pi.map affine a k
      := funext
    Let k ∈ Fin n
    Then u k + ∑ i, (r i ⋅ a i) ⋅ (if i = k then 1 else 0) = Pi.map affine a k, as desired
      := by simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, Pi.map_apply, affine, add_comm]
  Thus frameBox u r (fun i k ↦ if i = k then 1 else 0) = rectangle u r, as desired
    := by rw [frameBox, this]; exact ‹Pi.map affine '' rectangle 0 (fun _ ↦ 1) = rectangle u r›

Definition boxInfimum
  Let X be a set.
  Let n ∈ ℕ and box : X → (Fin n → ℝ) → Set X and S ⊆ X.
  Define boxInfimum box S = sInf {a : ℝ≥0∞ |
    ∃ I : Set ℕ, ∃ u : ℕ → X, ∃ r : ℕ → Fin n → ℝ,
      (∀ i ∈ I, ∀ k, 0 < r i k) ∧ S ⊆ ⋃ i ∈ I, box (u i) (r i) ∧
      a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0}.

Theorem boxInfimum_coordinates
  Let X be a set.
  Let n ∈ ℕ and box : X → (Fin n → ℝ) → Set X and S ⊆ X and c : X ≃ (Fin n → ℝ).
  Suppose ∀ u r, (∀ k, 0 < r k) → c '' box u r = rectangle (c u) r.
  Then boxInfimum box S = MeasureTheory.volume (c '' S).
Proof
  Define good = fun _ : Unit ↦ True
  Define boxes = fun _ : Unit ↦ box
  We have good ()
    := True.intro
  We claim that (∀ e, good e → ∀ u r, (∀ k, 0 < r k) →
      MeasureTheory.volume (c '' boxes e u r) = ENNReal.ofReal (∏ k, r k))
    Let e ∈ Unit
    Suppose good e
    Let u ∈ X
    Let r ∈ Fin n → ℝ
    Suppose ∀ k, 0 < r k
    We have ∀ k, 0 ≤ r k
      := fun k ↦ (‹∀ k, 0 < r k› k).le
    By rectangle_measure, MeasureTheory.volume (rectangle (c u) r) = ENNReal.ofReal (∏ k, r k)
      := rectangle_measure (c u) this
    Because (∀ k, 0 < r k) ∧ MeasureTheory.volume (rectangle (c u) r) = ENNReal.ofReal (∏ k, r k),
        MeasureTheory.volume (c '' boxes e u r) = ENNReal.ofReal (∏ k, r k), since ∀ u r, (∀ k, 0 < r k) → c '' box u r = rectangle (c u) r
      := by
        rw [(‹∀ u r, (∀ k, 0 < r k) → c '' box u r = rectangle (c u) r›) u r
          (‹(∀ k, 0 < r k) ∧ MeasureTheory.volume (rectangle (c u) r) = ENNReal.ofReal (∏ k, r k)›).1]
        exact (‹(∀ k, 0 < r k) ∧ MeasureTheory.volume (rectangle (c u) r) = ENNReal.ofReal (∏ k, r k)›).2
  By coverInfimum_coordinates, coverInfimum good boxes S = MeasureTheory.volume (c '' S)
    := coverInfimum_coordinates (e₀ := ()) S ‹good ()› this (‹∀ u r, (∀ k, 0 < r k) → c '' box u r = rectangle (c u) r›)
  We have boxInfimum box S = coverInfimum good boxes S
    := by simp only [boxInfimum, coverInfimum, good, boxes, true_and, exists_const]
  Thus boxInfimum box S = MeasureTheory.volume (c '' S), as desired
    := this.trans ‹coverInfimum good boxes S = MeasureTheory.volume (c '' S)›

Theorem scale_infima
  Let A, B ⊆ ℝ≥0∞ and C ∈ ℝ≥0∞.
  Suppose C ≠ 0.
  Suppose C ≠ ∞.
  Suppose ∀ a ∈ A, C ⋅ a ∈ B.
  Suppose ∀ b ∈ B, ∃ a ∈ A, b = C ⋅ a.
  Then sInf B = C ⋅ sInf A.
Proof
  Define scaled = fun a : A ↦ C ⋅ a.val
  We claim that (sInf B ≤ C ⋅ sInf A)
    Because C ≠ 0, C ⋅ sInf A = sInf (Set.range scaled), since C ≠ ∞
      := by rw [sInf_range, sInf_eq_iInf', ENNReal.mul_iInf_of_ne (‹C ≠ 0›) (‹C ≠ ∞›)]
    It suffices to show that sInf B ≤ sInf (Set.range scaled)
      := by rw [this]; exact id
    It suffices to show that ∀ a : A, sInf B ≤ C ⋅ a.val
      := by rw [sInf_range]; exact le_iInf
    Let a : A
    Because ∀ a ∈ A, C ⋅ a ∈ B, C ⋅ a.val ∈ B
      := (‹∀ a ∈ A, C ⋅ a ∈ B›) a.val a.property
    Thus sInf B ≤ C ⋅ a.val, as desired
      := sInf_le this
  We claim that (C ⋅ sInf A ≤ sInf B)
    It suffices to show that ∀ b ∈ B, C ⋅ sInf A ≤ b
      := le_sInf
    Let b ∈ B
    Because ∀ y ∈ B, ∃ x ∈ A, y = C ⋅ x, ∃ a ∈ A, b = C ⋅ a, since b ∈ B
      := (‹∀ b ∈ B, ∃ a ∈ A, b = C ⋅ a›) b ‹b ∈ B›
    Choose a ∈ A such that b = C ⋅ a, and call this preimage
      := this
    We have sInf A ≤ a using preimage
      := sInf_le preimage.1
    We have C ⋅ sInf A ≤ C ⋅ a
      := mul_le_mul_right this C
    Thus C ⋅ sInf A ≤ b, as desired using preimage
      := by rw [preimage.2]; exact this
  Thus sInf B = C ⋅ sInf A, as desired
    := le_antisymm ‹sInf B ≤ C ⋅ sInf A› this

Theorem scaled_box_costs
  Let n ∈ ℕ and s : Fin n → ℝ and I ⊆ ℕ and r : ℕ → Fin n → ℝ.
  Suppose ∀ k, 0 < s k.
  Then (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k ⋅ s k) else 0) =
    ENNReal.ofReal (∏ k, s k) ⋅ ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0.
Proof
  Define C = ENNReal.ofReal (∏ k, s k)
  Define cost = fun i ↦ if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0
  Because ∀ k, 0 < s k, 0 ≤ ∏ k, s k
    := (Finset.prod_pos (fun k _ ↦ (‹∀ k, 0 < s k›) k)).le
  We claim that (∀ i, (if i ∈ I then ENNReal.ofReal (∏ k, r i k ⋅ s k) else 0) = C ⋅ cost i)
    Let i ∈ ℕ
    We consider the cases of i ∈ I
    Case i ∈ I
      Then ENNReal.ofReal (∏ k, r i k ⋅ s k) = C ⋅ cost i, as desired
        := by rw [Finset.prod_mul_distrib, mul_comm, ENNReal.ofReal_mul ‹0 ≤ ∏ k, s k›];
              simp only [cost, ite_eq_left ‹i ∈ I›, C]
    Case i ∉ I
      Then 0 = C ⋅ cost i, as desired
        := by simp only [cost, ite_eq_right ‹i ∉ I›, mul_zero]
  We have (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k ⋅ s k) else 0) = ∑' i, C ⋅ cost i
    := tsum_congr this
  Thus (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k ⋅ s k) else 0) =
      ENNReal.ofReal (∏ k, s k) ⋅ ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0,
      as desired
    := this.trans ENNReal.tsum_mul_left

Theorem positive_side_quotients
  Let n ∈ ℕ and s, R : Fin n → ℝ.
  Suppose ∀ k, 0 < s k.
  Then ∃ r : Fin n → ℝ, ∀ k, r k ⋅ s k = R k ∧ (0 < R k → 0 < r k).
Proof
  We claim that (∀ k, ∃ a : ℝ, a ⋅ s k = R k ∧ (0 < R k → 0 < a))
    Let k ∈ Fin n
    Because ∀ k, 0 < s k, 0 < s k
      := (‹∀ k, 0 < s k›) k
    We have s k ≠ 0
      := ne_of_gt this
    We have (R k / s k) ⋅ s k = R k
      := div_mul_cancel₀ (R k) this
    We claim that (0 < R k → 0 < R k / s k)
      Suppose 0 < R k
      Then 0 < R k / s k, as desired
        := div_pos ‹0 < R k› ‹0 < s k›
    Take R k / s k
    Thus (R k / s k) ⋅ s k = R k ∧ (0 < R k → 0 < R k / s k), as desired
      := ⟨‹(R k / s k) ⋅ s k = R k›, this⟩
  Then ∃ r : Fin n → ℝ, ∀ k, r k ⋅ s k = R k ∧ (0 < R k → 0 < r k), as desired
    := Classical.skolem.mp this

Theorem boxInfimum_image
  Let X be a set.
  Let n ∈ ℕ and box, target : X → (Fin n → ℝ) → Set X and S ⊆ X.
  Let T : X → X and s : Fin n → ℝ.
  Suppose T is a bijection.
  Suppose ∀ k, 0 < s k.
  Suppose ∀ u r, (∀ k, 0 < r k) → T '' box u r = target (T u) (fun k ↦ r k ⋅ s k).
  Then boxInfimum target (T '' S) = ENNReal.ofReal (∏ k, s k) ⋅ boxInfimum box S.
Proof
  Define A = {a : ℝ≥0∞ | ∃ I : Set ℕ, ∃ u : ℕ → X, ∃ r : ℕ → Fin n → ℝ,
    (∀ i ∈ I, ∀ k, 0 < r i k) ∧ S ⊆ ⋃ i ∈ I, box (u i) (r i) ∧
      a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0}
  Define B = {a : ℝ≥0∞ | ∃ I : Set ℕ, ∃ u : ℕ → X, ∃ r : ℕ → Fin n → ℝ,
    (∀ i ∈ I, ∀ k, 0 < r i k) ∧ T '' S ⊆ ⋃ i ∈ I, target (u i) (r i) ∧
      a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0}
  Define C = ENNReal.ofReal (∏ k, s k)
  Because ∀ k, 0 < s k, 0 < ∏ k, s k
    := Finset.prod_pos (fun k _ ↦ (‹∀ k, 0 < s k›) k)
  We have C ≠ 0
    := (ENNReal.ofReal_pos.mpr this).ne'
  We have C ≠ ∞
    := ENNReal.ofReal_ne_top
  We claim that (∀ a ∈ A, C ⋅ a ∈ B)
    Let a ∈ A
    Choose I, u, r such that (∀ i ∈ (I : Set ℕ), ∀ k, 0 < (r : ℕ → Fin n → ℝ) i k) ∧
        S ⊆ ⋃ i ∈ I, box ((u : ℕ → X) i) (r i) ∧
        a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0, and call this cover
      := ‹a ∈ A›
    Define v = fun i ↦ T (u i)
    Define R = fun i k ↦ r i k ⋅ s k
    We claim that (∀ i ∈ I, ∀ k, 0 < R i k)
      Let i ∈ I
      Let k ∈ Fin n
      We have 0 < r i k using cover
        := cover.1 i ‹i ∈ I› k
      Because ∀ j, 0 < s j, 0 < s k
        := (‹∀ k, 0 < s k›) k
      Then 0 < R i k, as desired
        := mul_pos ‹0 < r i k› this
    We claim that (∀ i ∈ I, T '' box (u i) (r i) = target (v i) (R i))
      Let i ∈ I
      We have ∀ k, 0 < r i k using cover
        := cover.1 i ‹i ∈ I›
      Because ∀ u r, (∀ k, 0 < r k) → T '' box u r = target (T u) (fun k ↦ r k ⋅ s k), T '' box (u i) (r i) = target (v i) (R i), since ∀ k, 0 < r i k
        := (‹∀ u r, (∀ k, 0 < r k) → T '' box u r = target (T u) (fun k ↦ r k ⋅ s k)›) (u i) (r i) this
    We claim that (T '' S ⊆ ⋃ i ∈ I, target (v i) (R i))
      Let y ∈ T '' S
      Choose x ∈ S such that T x = y, and call this preimage
        := ‹y ∈ T '' S›
      We have x ∈ ⋃ i ∈ I, box (u i) (r i) using cover and preimage
        := cover.2.1 preimage.1
      We have ∃ i, ∃ _ : i ∈ I, x ∈ box (u i) (r i)
        := Set.mem_iUnion₂.mp this
      Choose i ∈ I such that x ∈ box (u i) (r i), and call this member
        := by simp only [exists_prop] at this; exact this
      We have y ∈ T '' box (u i) (r i) using preimage and member
        := ⟨x, member.2, preimage.2⟩
      We have y ∈ target (v i) (R i) using member
        := by rw [← ‹∀ i ∈ I, T '' box (u i) (r i) = target (v i) (R i)› i member.1]; exact this
      We have ∃ i, y ∈ ⋃ (_ : i ∈ I), target (v i) (R i) using member
        := ⟨i, Set.mem_iUnion.mpr ⟨member.1, this⟩⟩
      Thus y ∈ ⋃ i ∈ I, target (v i) (R i), as desired
        := Set.mem_iUnion.mpr this
    By scaled_box_costs, (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0) = C ⋅ a
        using cover
      := by rw [scaled_box_costs I r (‹∀ k, 0 < s k›), ← cover.2.2]
    Then C ⋅ a ∈ B, as desired
      := ⟨I, v, R, ‹∀ i ∈ I, ∀ k, 0 < R i k›,
        ‹T '' S ⊆ ⋃ i ∈ I, target (v i) (R i)›, this.symm⟩
  We claim that (∀ b ∈ B, ∃ a ∈ A, b = C ⋅ a)
    Let b ∈ B
    Choose I, v, R such that (∀ i ∈ (I : Set ℕ), ∀ k, 0 < (R : ℕ → Fin n → ℝ) i k) ∧
        T '' S ⊆ ⋃ i ∈ I, target ((v : ℕ → X) i) (R i) ∧
        b = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, R i k) else 0, and call this cover
      := ‹b ∈ B›
    Because T is a bijection, choose E ∈ X ≃ X such that ∀ x, E x = T x, and call this equivalence
      := ⟨Equiv.ofBijective T (‹Function.Bijective T›), fun x ↦ rfl⟩
    Define u = fun i ↦ E.symm (v i)
    We claim that (∀ i, T (u i) = v i), and call this centers
      Let i ∈ ℕ
      We have E (u i) = v i
        := E.apply_symm_apply (v i)
      Thus T (u i) = v i, as desired using equivalence
        := by rw [← equivalence]; exact this
    We claim that (∀ i, ∃ r : Fin n → ℝ, ∀ k, r k ⋅ s k = R i k ∧ (0 < R i k → 0 < r k))
      Let i ∈ ℕ
      By positive_side_quotients, ∃ r : Fin n → ℝ,
          ∀ k, r k ⋅ s k = R i k ∧ (0 < R i k → 0 < r k), as desired
        := positive_side_quotients (R i) (‹∀ k, 0 < s k›)
    Choose r such that ∀ i : ℕ, ∀ k : Fin n,
        r i k ⋅ s k = R i k ∧ (0 < R i k → 0 < r i k), and call this divided
      := Classical.skolem.mp this
    We claim that (∀ i ∈ I, ∀ k, 0 < r i k)
      Let i ∈ I
      Let k ∈ Fin n
      We have 0 < R i k using cover
        := cover.1 i ‹i ∈ I› k
      Then 0 < r i k, as desired using divided
        := (divided i k).2 this
    We claim that (∀ i k, r i k ⋅ s k = R i k), and call this sides
      Let i ∈ ℕ
      Let k ∈ Fin n
      Then r i k ⋅ s k = R i k, as desired using divided
        := (divided i k).1
    We claim that (∀ i ∈ I, T '' box (u i) (r i) = target (v i) (R i)), and call this images
      Let i ∈ I
      We have ∀ k, 0 < r i k
        := ‹∀ i ∈ I, ∀ k, 0 < r i k› i ‹i ∈ I›
      Because ∀ u r, (∀ k, 0 < r k) → T '' box u r = target (T u) (fun k ↦ r k ⋅ s k), T '' box (u i) (r i) = target (T (u i)) (fun k ↦ r i k ⋅ s k), since ∀ k, 0 < r i k
        := (‹∀ u r, (∀ k, 0 < r k) → T '' box u r = target (T u) (fun k ↦ r k ⋅ s k)›) (u i) (r i) this
      Then T '' box (u i) (r i) = target (v i) (R i), as desired using centers and sides
        := by rw [this, centers]; simp only [sides]
    We claim that (S ⊆ ⋃ i ∈ I, box (u i) (r i))
      Let x ∈ S
      We have T x ∈ T '' S
        := ⟨x, ‹x ∈ S›, rfl⟩
      We have T x ∈ ⋃ i ∈ I, target (v i) (R i) using cover
        := cover.2.1 this
      We have ∃ i, ∃ _ : i ∈ I, T x ∈ target (v i) (R i)
        := Set.mem_iUnion₂.mp this
      Choose i ∈ I such that T x ∈ target (v i) (R i), and call this member
        := by simp only [exists_prop] at this; exact this
      We have T x ∈ T '' box (u i) (r i) using images and member
        := by rw [images i member.1]; exact member.2
      Choose z ∈ box (u i) (r i) such that T z = T x, and call this preimage
        := this
      Because T is a bijection, z = x using preimage
        := (‹Function.Bijective T›).1 preimage.2
      We have x ∈ box (u i) (r i) using preimage
        := by rw [← this]; exact preimage.1
      We have ∃ i, x ∈ ⋃ (_ : i ∈ I), box (u i) (r i) using member
        := ⟨i, Set.mem_iUnion.mpr ⟨member.1, this⟩⟩
      Thus x ∈ ⋃ i ∈ I, box (u i) (r i), as desired
        := Set.mem_iUnion.mpr this
    Define a = ∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k) else 0
    We have a ∈ A
      := ⟨I, u, r, ‹∀ i ∈ I, ∀ k, 0 < r i k›, this, rfl⟩
    By scaled_box_costs, (∑' i, if i ∈ I then ENNReal.ofReal (∏ k, r i k ⋅ s k) else 0) = C ⋅ a
      := scaled_box_costs I r (‹∀ k, 0 < s k›)
    We have b = C ⋅ a using cover and sides
      := by simp only [sides] at this; rw [cover.2.2]; exact this
    Take a
      := ‹a ∈ A›
    Thus b = C ⋅ a, as desired
      := this
  By scale_infima, boxInfimum target (T '' S) =
      ENNReal.ofReal (∏ k, s k) ⋅ boxInfimum box S, as desired
    := scale_infima ‹C ≠ 0› ‹C ≠ ∞› ‹∀ a ∈ A, C ⋅ a ∈ B› this


-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "data that holds proofs"
  MeasureTheory.Measure.instFunLike, MeasureTheory.MeasureSpace.pi,
  MeasureTheory.MeasureSpace.toMeasurableSpace, MeasureTheory.MeasureSpace.volume, Real.measureSpace
-- END scope plumbing

end Arta.Almanac.Volume
