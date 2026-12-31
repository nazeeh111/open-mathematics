import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Pair constraints for distributions on six colours. -/
open Finset
namespace PlaneSix

abbrev Pigment := Fin 6

def Law (v : Pigment → ℝ) : Prop := (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

lemma one_large {v : Pigment → ℝ} (hv : Law v) (i : Pigment) :
    ∑ j, v j ^ 2 ≤ 1/2 + 2 * (v i - 1/2)^2 := by
  have ht : ∑ j ∈ univ.erase i, v j = 1 - v i := by
    rw [sum_erase_eq_sub (mem_univ i), hv.2]
  have h : ∑ j ∈ univ.erase i, v j ^ 2 ≤ (1 - v i)^2 := by
    rw [← ht, sq, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := v) (fun k _ => hv.1 k) hj) (hv.1 j)
  rw [← add_sum_erase _ (fun j => v j ^ 2) (mem_univ i)]
  linarith

lemma centered_energy {d : Pigment → ℝ} (hd : ∑ j, d j = 0) (i : Pigment) :
    6 * (d i)^2 ≤ 5 * ∑ j, (d j)^2 := by
  have h : 0 ≤ ∑ j ∈ univ.erase i, (25 * d j ^ 2 + 10 * d i * d j + d i ^ 2) := by
    exact sum_nonneg fun j _ => by nlinarith [sq_nonneg (5 * d j + d i)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), hd,
      sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith

/-- The coefficient 5/3 works for every pair of distributions. -/
theorem sharp {v w : Pigment → ℝ} (hv : Law v) (hw : Law w) :
    ∑ i, v i ^ 2 ≤ 1/2 + 5/3 * ∑ i, (v i + 2 * w i - 1/2)^2 := by
  by_cases h : ∀ i, v i ≤ 1/2
  · have hsmall : ∑ i, v i ^ 2 ≤ 1/2 * ∑ i, v i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (h i) (hv.1 i)
    rw [hv.2] at hsmall
    have hz : 0 ≤ ∑ i, (v i + 2 * w i - 1/2)^2 := sum_nonneg fun i _ => sq_nonneg _
    linarith
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have hsum : ∑ j, (v j + 2 * w j - 1/2) = 0 := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hv.2, hw.2, sum_const]
      norm_num
    have hsq : (v i - 1/2)^2 ≤ (v i + 2 * w i - 1/2)^2 := by
      gcongr <;> linarith [hw.1 i]
    linarith [one_large hv i, centered_energy hsum i]

theorem proposed {v w : Pigment → ℝ} (hv : Law v) (hw : Law w) :
    ∑ i, v i ^ 2 ≤ 1/2 + 2 * ∑ i, (v i + 2 * w i - 1/2)^2 := by
  have hz : 0 ≤ ∑ i, (v i + 2 * w i - 1/2)^2 := sum_nonneg fun i _ => sq_nonneg _
  linarith [sharp hv hw]

theorem pair_bound {v w : Pigment → ℝ} (hv : Law v) (hw : Law w) :
    3 ≤ ∑ i, v i ^ 2 + 10 * (∑ i, v i * w i) + 10 * ∑ i, w i ^ 2 := by
  have h := sharp hv hw
  have hexp (i : Pigment) :
      (v i + 2 * w i - 1/2)^2 =
        v i ^ 2 + 4 * (v i * w i) + 4 * w i ^ 2 - v i - 2 * w i + 1/4 := by ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hv.2, hw.2] at h
  norm_num at h
  linarith
end PlaneSix

namespace PlaneSix

/-- Equality at a pure central colour and a uniform complementary sample. -/
theorem optimal (t : ℝ)
    (H : ∀ v w : Pigment → ℝ, Law v → Law w →
      ∑ i, v i ^ 2 ≤ 1/2 + t * ∑ i, (v i + 2 * w i - 1/2)^2) :
    5/3 ≤ t := by
  let v : Pigment → ℝ := fun i => if i = 0 then 1 else 0
  let w : Pigment → ℝ := fun i => if i = 0 then 0 else 1/5
  have hv : Law v := by
    constructor
    · intro i; dsimp [v]; split <;> norm_num
    · simp [v]
  have hw : Law w := by
    constructor
    · intro i; dsimp [w]; split <;> norm_num
    · rw [← add_sum_erase _ w (mem_univ 0)]
      have ha : ∑ i ∈ univ.erase (0 : Pigment), w i = ∑ _i ∈ univ.erase (0 : Pigment), (1:ℝ)/5 :=
        sum_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)
      rw [ha, sum_const, card_erase_of_mem (mem_univ _)]
      norm_num [Pigment, w]
  have h := H v w hv hw
  have ha (i : Pigment) : (v i + 2 * w i - 1/2)^2 =
      (if i = 0 then (24:ℝ)/100 else 0) + 1/100 := by
    by_cases hi : i = 0 <;> norm_num [v, w, hi]
  have hb (i : Pigment) : v i ^ 2 = v i := by
    by_cases hi : i = 0 <;> norm_num [v, hi]
  simp only [hb, hv.2, ha, sum_add_distrib, sum_const] at h
  norm_num [Pigment] at h
  linarith
end PlaneSix
