import CenteredLattice
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar inequalities for the entropy comparison. -/

open scoped BigOperators

namespace IntegerLatticeTiles

/-- Folding each coordinate into the centered cube can only increase the
unnormalized Gaussian density, compared with any integer translate. -/
theorem gaussian_kernel_le_centered {n : ℕ} (x : Fin n → ℝ) (z : Fin n → ℤ)
    {β : ℝ} (hβ : 0 < β) :
    Real.exp (-(squaredDistance x z) / (2 * β)) ≤
      Real.exp (-(∑ i, centered (x i) ^ 2) / (2 * β)) := by
  have nearest := (least_squaredDistance x).2
    (show squaredDistance x z ∈ Set.range (squaredDistance x) from ⟨z, rfl⟩)
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg nearest) (by linarith))

/-- A fixed negative logarithmic term in the entropy estimate forces a gap
above the putative squared ratio of (2). -/
theorem ratio_ge_two_sub_two_log {R q : ℝ} (hR : 2 ≤ R)
    (entropy : -Real.log q ≤ (1 / 2) * Real.log (R / 2) + 1 / 2 - 1 / R) :
    2 - 2 * Real.log q ≤ R := by
  have hRpos : 0 < R := by linarith
  have hlog : Real.log (R / 2) ≤ R / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hrecip : 1 / 2 - 1 / R ≤ (R - 2) / 4 := by
    have hprod : 0 ≤ (R - 2) ^ 2 := sq_nonneg _
    have hrewrite : 1 / 2 - 1 / R = ((R - 2) / 2) / R := by
      field_simp [ne_of_gt hRpos]
    rw [hrewrite, div_le_iff₀ hRpos]
    nlinarith only [hprod]
  linarith only [entropy, hlog, hrecip]

/-- The resulting surface-area factor lies strictly above the target. -/
theorem sqrt_two_lt_gap_factor {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Real.sqrt 2 < Real.sqrt (2 * (1 - 2 * Real.log q)) := by
  have hlog := Real.log_neg hq hq'
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Conversion of the entropy lower bound to the corresponding surface-area factor. -/
theorem gap_factor_le_sqrt_two_mul_sub_one {R q : ℝ} (hR : 2 ≤ R)
    (entropy : -Real.log q ≤ (1 / 2) * Real.log (R / 2) + 1 / 2 - 1 / R) :
    Real.sqrt (2 * (1 - 2 * Real.log q)) ≤ Real.sqrt (2 * (R - 1)) := by
  have hgap := ratio_ge_two_sub_two_log hR entropy
  exact Real.sqrt_le_sqrt (by linarith)

/-- Concavity propagates the bound at the reference time to all earlier times. -/
theorem linear_lower_of_concave {N : ℝ → ℝ} {v s q : ℝ}
    (hv : 0 < v) (hs : 0 ≤ s) (hsv : s ≤ v)
    (hconcave : ConcaveOn ℝ (Set.Icc 0 v) N) (hzero : N 0 = v)
    (hendpoint : v * (2 - 2 * Real.log q) ≤ N v) :
    v + (1 - 2 * Real.log q) * s ≤ N s := by
  have hb : 0 ≤ s / v := div_nonneg hs hv.le
  have ha : 0 ≤ 1 - s / v := sub_nonneg.mpr ((div_le_one hv).mpr hsv)
  have hdiv : s / v * v = s := div_mul_cancel₀ s hv.ne'
  have chord := hconcave.2 (x := 0) (y := v)
    (show (0 : ℝ) ∈ Set.Icc 0 v from ⟨le_rfl, hv.le⟩)
    (show v ∈ Set.Icc 0 v from ⟨hv.le, le_rfl⟩) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hdiv, hzero] at chord
  calc
    v + (1 - 2 * Real.log q) * s =
        (1 - s / v) * v + (s / v) * (v * (2 - 2 * Real.log q)) := by
      simp only [sub_mul, one_mul, ← mul_assoc, hdiv]
      ring
    _ ≤ (1 - s / v) * v + (s / v) * N v :=
      add_le_add_left (mul_le_mul_of_nonneg_left hendpoint hb) _
    _ ≤ N s := chord

end IntegerLatticeTiles
