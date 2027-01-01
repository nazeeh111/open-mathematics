import Comparison.Unbounded

/-! One upward bound for an integer root covers the whole real
direction test. In particular neither endpoint needs separate rounding
of the two large, almost equal, powers. -/
namespace Prophet58.Encounter.Wait
noncomputable section
open Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 5300

theorem scaled_tangent {a z y : ℝ} (n : ℕ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (h : a ≤ z^n) :
    a*(((n:ℝ)+1)*y-n*z) ≤ y^(n+1) := by
  rcases le_total (((n:ℝ)+1)*y-n*z) 0 with v|v
  · exact (mul_nonpos_of_nonneg_of_nonpos ha v).trans (pow_nonneg hy _)
  have w := tangent n hy hz
  rw [pow_succ z] at w
  exact (mul_le_mul_of_nonneg_right h v).trans (by linarith only [w])

theorem root_guard {s δ t u v a z : ℝ} (n : ℕ)
    (sa : 0 ≤ s) (ha : 0 ≤ a) (hz : 0 ≤ z) (h : a ≤ z^n)
    (low : s*a ≤ s*t-δ*u)
    (test : s*(1-((n:ℝ)+1)*a+n*a*z) ≤ u-v) :
    direction (n+1) t δ s u v := by
  intro x hx
  let l := (n:ℝ)+1
  let y := max 0 (1-x/l)
  have lp : 0 < l := by dsimp [l]; positivity
  have e := scaled_tangent n ha hz (le_max_left 0 (1-x/l)) h
  have r : l-x ≤ l*y := by
    have d := mul_le_mul_of_nonneg_left (le_max_right 0 (1-x/l)) lp.le
    rw [mul_sub,mul_one,mul_div_cancel₀ _ lp.ne'] at d
    exact d
  have p := mul_le_mul_of_nonneg_left r (mul_nonneg sa ha)
  have g : kernel (n+1) x = y^(n+1) := by
    unfold kernel y l
    rw [Nat.cast_succ]
  rw [g]
  change a*(l*y-n*z) ≤ y^(n+1) at e
  change s*(1-l*a+n*a*z) ≤ u-v at test
  linarith only [p,test,mul_le_mul_of_nonneg_right low hx,mul_le_mul_of_nonneg_left e sa]

#print axioms root_guard
end
end Prophet58.Encounter.Wait
