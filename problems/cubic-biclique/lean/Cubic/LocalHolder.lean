import Mathlib.Analysis.MeanInequalities

/-! Weighted Hölder for a finite family of nonnegative factors. -/

noncomputable section
namespace Cubic
open Finset

/-- Use positive reciprocal exponents pᵢ whose sum is one.
The bound cᵢ may vanish, and the measure m need not be normalized. -/
theorem prod_holder {S I : Type*} [Fintype S] (t : Finset I)
    (m : S → ℝ) (f : I → S → ℝ) (p c : I → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hf : ∀ i ∈ t, ∀ x, 0 ≤ f i x)
    (hp : ∀ i ∈ t, 0 < p i) (hc : ∀ i ∈ t, 0 ≤ c i)
    (hs : ∑ i ∈ t, p i = 1)
    (hb : ∀ i ∈ t, ∑ x, m x * f i x ^ (p i)⁻¹ ≤ c i ^ (p i)⁻¹) :
    (∑ x, m x * ∏ i ∈ t, f i x) ≤ ∏ i ∈ t, c i := by
  by_cases hzero : ∃ i ∈ t, c i = 0
  · -- A zero norm forces the corresponding factor to vanish on the support of m.
    obtain ⟨i, hi, hci⟩ := hzero
    have hbound := hb i hi
    rw [hci, Real.zero_rpow (inv_ne_zero (hp i hi).ne')] at hbound
    refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_)) (prod_nonneg hc)
    rcases (hm x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
    rcases (hf i hi x).eq_or_lt with hx' | hx'
    · rw [prod_eq_zero hi hx'.symm, mul_zero]
    have hpos := mul_pos hx (Real.rpow_pos_of_pos hx' (p i)⁻¹)
    have hle : m x * f i x ^ (p i)⁻¹ ≤ ∑ y, m y * f i y ^ (p i)⁻¹ :=
      single_le_sum (fun y _ => mul_nonneg (hm y) (Real.rpow_nonneg (hf i hi y) _))
        (mem_univ x)
    exact (not_le_of_gt hpos (hle.trans hbound)).elim
  have hpos (i) (hi : i ∈ t) : 0 < c i :=
    lt_of_le_of_ne (hc i hi) fun h => hzero ⟨i, hi, h.symm⟩
  let z (i : I) (x : S) := (f i x / c i) ^ (p i)⁻¹
  have hz (i) (hi : i ∈ t) : ∑ x, m x * z i x ≤ 1 := by
    calc
      _ = (∑ x, m x * f i x ^ (p i)⁻¹) / c i ^ (p i)⁻¹ := by
        rw [sum_div]
        refine sum_congr rfl fun x _ => ?_
        dsimp only [z]
        rw [Real.div_rpow (hf i hi x) (hc i hi), mul_div_assoc]
      _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos (hpos i hi) _)).2 (hb i hi)
  have hgm (x) : (∏ i ∈ t, f i x) / (∏ i ∈ t, c i) ≤ ∑ i ∈ t, p i * z i x := by
    rw [← prod_div_distrib]
    calc
      _ = ∏ i ∈ t, z i x ^ p i := prod_congr rfl fun i hi =>
        (Real.rpow_inv_rpow (div_nonneg (hf i hi x) (hc i hi)) (hp i hi).ne').symm
      _ ≤ _ := Real.geom_mean_le_arith_mean_weighted t p (fun i => z i x)
        (fun i hi => (hp i hi).le) hs
        (fun i hi => Real.rpow_nonneg (div_nonneg (hf i hi x) (hc i hi)) _)
  apply (div_le_one (prod_pos hpos)).mp
  rw [sum_div]
  calc
    _ ≤ ∑ x, m x * ∑ i ∈ t, p i * z i x := by
      refine sum_le_sum fun x _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hgm x) (hm x)
    _ = ∑ i ∈ t, p i * ∑ x, m x * z i x := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ ≤ ∑ i ∈ t, p i := sum_le_sum fun i hi =>
      mul_le_of_le_one_right (hp i hi).le (hz i hi)
    _ = 1 := hs

end Cubic
