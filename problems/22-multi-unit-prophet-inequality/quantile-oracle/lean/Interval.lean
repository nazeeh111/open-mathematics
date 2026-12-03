import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuantileOracle

open Set BigOperators

/-- The tangent at a differentiability point of a convex function supports
the graph across the entire interval, including its endpoints. -/
theorem tangent_supports {f : ℝ → ℝ} {l h w d x : ℝ}
    (convex : ConvexOn ℝ (Icc l h) f) (hw : w ∈ Icc l h)
    (hx : x ∈ Icc l h) (hd : HasDerivAt f d w) :
    f w + d * (x - w) ≤ f x := by
  rcases lt_trichotomy w x with hlt | heq | hgt
  · have hs := convex.le_slope_of_hasDerivAt hw hx hlt hd
    rw [slope_def_field] at hs
    have hp := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    linarith
  · simp [heq]
  · have hs := convex.slope_le_of_hasDerivAt hx hw hgt hd
    rw [slope_def_field] at hs
    have hp := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    rw [← neg_sub w x, mul_neg]
    linarith

/-- A tangent nonnegative at both endpoints is nonnegative throughout the interval. -/
theorem endpoint_tangent_nonnegative {v d l h w x : ℝ}
    (hx : x ∈ Icc l h)
    (hl : 0 ≤ v + d * (l - w)) (hh : 0 ≤ v + d * (h - w)) :
    0 ≤ v + d * (x - w) := by
  by_cases hs : 0 ≤ d
  · exact hl.trans (add_le_add_left (
      mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 w) hs) v)
  · exact hh.trans (add_le_add_left (
      mul_le_mul_of_nonpos_left (sub_le_sub_right hx.2 w) (le_of_not_ge hs)) v)

/-- Sufficient interval certificate used for the convex quantile-layer gap.
The product conditions assert that the base point minimizes its tangent. -/
theorem convex_gap_nonnegative {f : ℝ → ℝ} {l h w d : ℝ}
    (convex : ConvexOn ℝ (Icc l h) f) (hw : w ∈ Icc l h)
    (hd : HasDerivAt f d w) (hvalue : 0 ≤ f w)
    (hl : 0 ≤ d * (l - w)) (hh : 0 ≤ d * (h - w)) :
    ∀ x ∈ Icc l h, 0 ≤ f x := by
  intro x hx
  exact (endpoint_tangent_nonnegative hx (add_nonneg hvalue hl)
    (add_nonneg hvalue hh)).trans (tangent_supports convex hw hx hd)

theorem sum_step_indices (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The finite rounding bound given the conditional per-step disagreement
and loss bounds from the common-quantile coupling. Index zero is the first draw. -/
theorem rounded_layer_lower (n : ℕ) {h q : ℝ} {diverged old rounded : ℕ → ℝ}
    (hq : 0 ≤ q) (hstart : diverged 0 = 0)
    (hnext : ∀ i, diverged (i + 1) ≤ diverged i + h)
    (hloss : ∀ i < n, old i - rounded i ≤ diverged i * q) :
    (∑ i ∈ Finset.range n, old i) - (n : ℝ) * ((n : ℝ) - 1) / 2 * h * q ≤
      ∑ i ∈ Finset.range n, rounded i := by
  have hd (i : ℕ) : diverged i ≤ (i : ℝ) * h := by
    induction i with
    | zero => simp [hstart]
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (hnext i).trans (add_le_add_right ih h)
  have hs : (∑ i ∈ Finset.range n, (old i - rounded i)) ≤
      ∑ i ∈ Finset.range n, (i : ℝ) * h * q :=
    Finset.sum_le_sum (fun i hi =>
      (hloss i (Finset.mem_range.mp hi)).trans (mul_le_mul_of_nonneg_right (hd i) hq))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_step_indices] at hs
  linarith

#print axioms tangent_supports
#print axioms endpoint_tangent_nonnegative
#print axioms convex_gap_nonnegative
#print axioms rounded_layer_lower

end QuantileOracle
