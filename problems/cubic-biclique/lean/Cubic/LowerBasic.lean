import Cubic.BicBasic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity.Basic

/-!
# A lower bound for the normalized K₃,₃ partition function

Write A = 1 − W entrywise. Swapping sides of the biclique for A turns
the mean of the cubed Gram entries into a weighted sum of squares.
-/

noncomputable section
namespace Cubic
open Finset

variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

namespace Lower

private noncomputable def gram (V : Matrix S S ℝ) (m : S → ℝ) (i j : S) :=
  ∑ k, m k * V i k * V j k

private lemma bic_two (V : Matrix S S ℝ) (m : S → ℝ) (r : ℕ) :
    bic V m m 2 r = ∑ i, m i * ∑ j, m j * gram V m i j ^ r := by
  rw [bic_succ_left V m m 1 r]
  simp only [bic_one_left, gram, tilt]

private lemma gram_eq (h : Normal W μ) (i j : S) :
    gram W μ i j = 1 + gram (centered W) μ i j := by
  have he : gram (centered W) μ i j =
      (∑ k, μ k) - (∑ k, μ k * W i k) - (∑ k, μ k * W j k) + gram W μ i j := by
    simp only [gram, centered, Matrix.of_apply, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [he, h.prob, h.row, h.row]
  ring

private lemma centered_symm (h : Normal W μ) (i j : S) :
    centered W i j = centered W j i := by
  change 1 - W i j = 1 - W j i
  rw [h.symm i j]

private lemma bic_sq_nonneg (V : Matrix S S ℝ) (hm : ∀ i, 0 ≤ μ i) (a : ℕ) :
    0 ≤ bic V μ μ a 2 := by
  exact sum_nonneg fun xs _ => mul_nonneg (prod_nonneg fun i _ => hm _) (sq_nonneg _)

/-- Expand the mean cube of the Gram entries of W. The linear term vanishes. -/
private lemma bic23_expand (h : Normal W μ) :
    bic W μ μ 2 3 =
    1 + 3 * bic (centered W) μ μ 2 2 + bic (centered W) μ μ 3 2 := by
  calc
    _ = bic W μ μ 2 0 + 3 * bic (centered W) μ μ 2 1 +
        3 * bic (centered W) μ μ 2 2 + bic (centered W) μ μ 2 3 := by
      simp only [bic_two, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [gram_eq h]
        ring
    _ = _ := by
      rw [bic_two W μ 0, bic_swap (centered_symm h) μ μ 2 1, bic_one_left,
        bic_swap (centered_symm h) μ μ 2 3]
      simp [centered, mul_sub, sum_sub_distrib, h.prob, h.row]

/-- Cauchy–Schwarz for the first three moments of a nonnegative function. -/
private lemma moment (m f : S → ℝ) (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i)
    (h1 : ∑ i, m i * f i ^ 1 = 1) :
    (∑ i, m i * f i ^ 2) ^ 2 ≤ ∑ i, m i * f i ^ 3 := by
  calc
    _ ≤ (∑ i, m i * f i ^ 1) * (∑ i, m i * f i ^ 3) :=
      sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
        (fun i _ => mul_nonneg (hm i) (pow_nonneg (hf i) _))
        (fun i _ => mul_nonneg (hm i) (pow_nonneg (hf i) _)) (fun i _ => by ring)
    _ = _ := by rw [h1, one_mul]

private lemma bic_moment (h : Normal W μ) : bic W μ μ 3 2 ^ 2 ≤ K W μ := by
  unfold K bic
  apply moment
  · exact fun xs => prod_nonneg fun i _ => h.mass _
  · exact fun xs => sum_nonneg fun j _ =>
      mul_nonneg (h.mass j) (prod_nonneg fun i _ => h.nonneg _ _)
  · change bic W μ μ 3 1 = 1
    rw [bic_swap h.symm μ μ 3 1, bic_one_left]
    simp [h.row, h.prob]

private lemma lower (h : Normal W μ) :
    (1 + 3 * bic (centered W) μ μ 2 2) ^ 2 ≤ K W μ := by
  have hs := bic_sq_nonneg (centered W) h.mass 2
  apply le_trans _ (bic_moment h)
  rw [bic_swap h.symm μ μ 3 2, bic23_expand h]
  exact pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (bic_sq_nonneg (centered W) h.mass 3)) _

end Lower

open Lower

/-- The fourth centered moment supplies the correction to the unit lower bound. -/
theorem K_lower (h : Normal W μ) :
    (1 + 3 * (∑ i, μ i * ∑ j, μ j * (∑ k, μ k * centered W i k * centered W j k) ^ 2)) ^ 2
      ≤ K W μ := by
  have hl := lower h
  rw [bic_two] at hl
  exact hl

theorem one_le_K {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ) : 1 ≤ K W μ := by
  have hs := bic_sq_nonneg (centered W) h.mass 2
  exact le_trans (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (lower h)

end Cubic
