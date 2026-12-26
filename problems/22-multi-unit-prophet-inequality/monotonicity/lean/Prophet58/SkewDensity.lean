import Prophet58.HeatRange
import Mathlib.Data.Nat.Choose.Sum

/-! Normalized derivatives and an elementary comparison that turns
polynomial certificates into estimates for the Gaussian density. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Finset Real

def h2 (t : ℝ) := t^2 - 1
def h3 (t : ℝ) := 3*t - t^3
def h4 (t : ℝ) := t^4 - 6*t^2 + 3
def h5 (t : ℝ) := -t^5 + 10*t^3 - 15*t

def series (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range (n+1), (t^2/2)^i / (Nat.factorial i:ℝ)

theorem compare {m q t : ℝ} (n : ℕ) (hq : 0 ≤ q)
    (h : 0 ≤ q*series n t-2/5*m) : m*height t ≤ q := by
  have u : series n t ≤ exp (t^2/2) :=
    Real.sum_le_exp_of_nonneg (by positivity) _
  have f := mul_le_mul_of_nonneg_left u hq
  rw [height,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [f,h]

theorem fourth (t : ℝ) : |h4 t| * height t ≤ 6/5 := by
  rcases le_total 0 (h4 t) with h|h
  · rw [abs_of_nonneg h]
    apply compare 3 (by norm_num)
    norm_num [series,Finset.sum_range_succ,Nat.factorial,h4]
    linarith only [mul_nonneg (sq_nonneg t) (sq_nonneg (t^2-5)),sq_nonneg t]
  rw [abs_of_nonpos h]
  apply compare 1 (by norm_num)
  norm_num [series,Finset.sum_range_succ,Nat.factorial,h4]
  linarith only [sq_nonneg (4*t^2-9)]

end
end Prophet58.Skew
