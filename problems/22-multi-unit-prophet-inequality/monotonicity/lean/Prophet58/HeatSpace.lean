import Prophet58.HeatRange
import Prophet58.HeatOrder

/-! Fourth-order spatial upper comparison and the accompanying
lower comparison of the density. -/
namespace Prophet58.Heat
noncomputable section
open Real Set Bulk.Normal

variable {r : ℝ}

private theorem scale {f j : ℝ → ℝ} (x d a : ℝ) (h : ∀ t, HasDerivAt f (j t) t) :
    Heat.deriv (fun t => f (x+t*d)*a) (fun t => j (x+t*d)*d*a) := by
  intro t _
  have w : HasDerivAt (fun z : ℝ => x+z*d) d t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d).const_add x
  exact ((h _).comp t w).mul_const a

theorem spatial (hr : 0 < r) (x d : ℝ) :
    call r (x+d) ≤ call r x+d*point (x/r)+d^2/2*phi r x+d^3/6*slope r x+
      (2/5/r^3)*(d^4/24) := by
  have a := scale x d 1 (call_x hr)
  have b := scale x d d (point_x r)
  have c := scale x d (d*d) (phi_x r)
  have e := scale x d (d*(d*d)) (slope_x hr)
  simp only [mul_one,← mul_assoc] at a b c e
  have mx (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      bend r (x+t*d)*d*d*d*d ≤ (2/5/r^3)*d^4 := by
    have q := (le_abs_self _).trans (bend_bound hr (x+t*d))
    linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ d^4 by positivity)]
  have u := upper4 a b c e mx
  simp only [zero_mul,add_zero,one_mul] at u
  linarith only [u]

theorem density_step (hr : 0 < r) (x d : ℝ) :
    phi r x+d*slope r x-(2/5/r^3)*(d^2/2) ≤ phi r (x+d) := by
  have a := scale x d 1 (phi_x r)
  have b := scale x d d (slope_x hr)
  simp only [mul_one] at a
  have mn (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      -(2/5/r^3*d^2) ≤ bend r (x+t*d)*d*d := by
    have u := (abs_le.mp (bend_bound hr (x+t*d))).1
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg d)]
  have u := lower2 a b mn
  simp only [zero_mul,add_zero,one_mul] at u
  linarith only [u]

end
end Prophet58.Heat
