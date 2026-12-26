import Prophet58.SkewRange
import Prophet58.HeatOrder

/-! Fourth-order spatial upper comparison and the accompanying
lower comparison of the density. -/
namespace Prophet58.Skew
noncomputable section
open Real Set Bulk.Normal Heat

variable {r b : ℝ}

private theorem scale {f j : ℝ → ℝ} (x d a : ℝ) (h : ∀ t, HasDerivAt f (j t) t) :
    Heat.deriv (fun t => f (x+t*d)*a) (fun t => j (x+t*d)*d*a) := by
  intro t _
  have w : HasDerivAt (fun z : ℝ => x+z*d) d t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d).const_add x
  exact ((h _).comp t w).mul_const a

theorem spatial (hr : 0 < r) (hb : |b| ≤ r^3/27) (x d : ℝ) :
    potential r b (x+d) ≤ potential r b x+d*first r b x+d^2/2*second r b x+d^3/6*third r b x+
      (22/100/r^3)*(d^4/24) := by
  have a := scale x d 1 (potential_x hr b)
  have b₁ := scale x d d (first_x hr b)
  have c := scale x d (d*d) (second_x hr b)
  have e := scale x d (d*(d*d)) (third_x hr b)
  simp only [mul_one,← mul_assoc] at a b₁ c e
  have mx (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      fourthD r b (x+t*d)*d*d*d*d ≤ (22/100/r^3)*d^4 := by
    have q := (fourth_bound hr hb (x+t*d)).2
    linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ d^4 by positivity)]
  have u := upper4 a b₁ c e mx
  simp only [zero_mul,add_zero,one_mul] at u
  linarith only [u]

theorem density_step (hr : 0 < r) (hb : |b| ≤ r^3/27) (x d : ℝ) :
    second r b x+d*third r b x-(43/100/r^3)*(d^2/2) ≤ second r b (x+d) := by
  have a := scale x d 1 (second_x hr b)
  have b₁ := scale x d d (third_x hr b)
  simp only [mul_one] at a
  have mn (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      -(43/100/r^3*d^2) ≤ fourthD r b (x+t*d)*d*d := by
    have u := (fourth_bound hr hb (x+t*d)).1
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg d)]
  have u := lower2 a b₁ mn
  simp only [zero_mul,add_zero,one_mul] at u
  linarith only [u]

end
end Prophet58.Skew
