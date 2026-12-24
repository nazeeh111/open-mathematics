import Cubic.LowerBasic
import Mathlib.Algebra.BigOperators.Field

/-! Finite averages from conditioning on an edge joining disjoint triangles. -/

noncomputable section
namespace Cubic.Pair
open Finset

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Joint law of the two removed spins. -/
noncomputable def weight (W : Matrix S S ℝ) (μ : S → ℝ) (z : S × S) : ℝ :=
  μ z.1 * (μ z.2 * W z.1 z.2)

/-- Contribution before taking the cost power on a surviving outside edge. -/
noncomputable def outer (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) : ℝ :=
  bic W (tilt W μ x) μ 3 2

/-- Contribution on an edge between the two surviving pairs. -/
noncomputable def crossing (W : Matrix S S ℝ) (μ : S → ℝ) (x y : S) : ℝ :=
  bic W (tilt W μ x) (tilt W μ y) 2 2

lemma weight_nonneg (h : Normal W μ) (z : S × S) : 0 ≤ weight W μ z :=
  mul_nonneg (h.mass _) (mul_nonneg (h.mass _) (h.nonneg _ _))

lemma outer_nonneg (h : Normal W μ) (x : S) : 0 ≤ outer W μ x :=
  bic_nonneg h.nonneg (tilt_nonneg h.nonneg h.mass x) h.mass 3 2

lemma crossing_nonneg (h : Normal W μ) (x y : S) : 0 ≤ crossing W μ x y :=
  bic_nonneg h.nonneg (tilt_nonneg h.nonneg h.mass x) (tilt_nonneg h.nonneg h.mass y) 2 2

lemma wheel_nonneg (h : Normal W μ) (x : S) : 0 ≤ wheel W μ x :=
  crossing_nonneg h x x

lemma weight_mass (h : Normal W μ) : ∑ z, weight W μ z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight, ← mul_sum, h.row, mul_one, h.prob]

lemma pair_sum (W : Matrix S S ℝ) (μ : S → ℝ) (f : S → S → ℝ) :
    (∑ z, weight W μ z * f z.1 z.2) = ∑ x, μ x * ∑ y, μ y * W x y * f x y := by
  rw [Fintype.sum_prod_type]
  simp only [weight, mul_sum, mul_assoc]

lemma outer_mean (h : Normal W μ) : ∑ x, μ x * outer W μ x = K W μ :=
  (bic_succ_right h.symm μ μ 3 2).symm

lemma crossing_mean (h : Normal W μ) :
    ∑ z, weight W μ z * crossing W μ z.1 z.2 = K W μ := by
  rw [pair_sum, ← outer_mean h]
  refine sum_congr rfl fun x _ => ?_
  rw [outer, bic_succ_left W (tilt W μ x) μ 2 2]
  rfl

/-- Negative correlation of equal observables, directly from the centered quadratic form. -/
lemma pair_square_le (h : Normal W μ) (f : S → ℝ) :
    (∑ z, weight W μ z * (f z.1 * f z.2)) ≤ (∑ x, μ x * f x) ^ 2 := by
  rw [pair_sum W μ (fun x y => f x * f y), ← sub_nonneg]
  apply (h.psd (fun i => μ i * f i)).trans_eq
  rw [pow_two, sum_mul_sum]
  simp only [centered, Matrix.of_apply, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Average a pointwise affine bound on a normalized quantity. The remaining
weight, if any, is placed on the constant one. -/
lemma affine_bound {m f g t : S → ℝ} {a b F G T : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : 0 < F) (hG : 0 < G) (hT : 0 < T)
    (hf : ∑ i, m i * f i ≤ F) (hg : ∑ i, m i * g i ≤ G)
    (ht : ∀ i, t i / T ≤ a * (f i / F) + b * (g i / G) + (1 - (a + b))) :
    (∑ i, m i * t i) ≤ T := by
  apply (div_le_one hT).mp
  rw [sum_div]
  calc
    _ ≤ ∑ i, m i * (a * (f i / F) + b * (g i / G) + (1 - (a + b))) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ht i) (hm i)
    _ = a * ((∑ i, m i * f i) / F) + b * ((∑ i, m i * g i) / G) +
        (1 - (a + b)) * ∑ i, m i := by
      rw [sum_div, sum_div]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ a * 1 + b * 1 + (1 - (a + b)) * 1 := by
      rw [hm1]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((div_le_one hF).mpr hf) ha)
        (mul_le_mul_of_nonneg_left ((div_le_one hG).mpr hg) hb)) le_rfl
    _ = 1 := by ring

/-- Exponents for a deletion with k edges joining the two surviving pairs. -/
lemma exponents {k : ℕ} (hk : k ≤ 2) :
    (1 / 4 : ℝ) * k < 1 ∧
    1 / 4 + (1 / 6 : ℝ) * ↑(2 - k) ≤ 1 - (1 / 4 : ℝ) * k ∧
    (1 / 4 : ℝ) * k + 2 * ((8 / 9 : ℝ) * (1 / 4) + (1 / 6 : ℝ) * ↑(2 - k)) ≤
      (1 / 9 : ℝ) * ↑(11 - k) := by
  have hk' : k ≤ 11 := hk.trans (by decide)
  have hk'' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  rw [Nat.cast_sub hk, Nat.cast_sub hk']
  norm_num
  constructor
  · linarith only [hk'']
  constructor <;> linarith only [hk'']

end Cubic.Pair
