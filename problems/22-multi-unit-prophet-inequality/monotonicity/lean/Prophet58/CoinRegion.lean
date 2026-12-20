import Prophet58.MomentFormula

/-! Comparison of the free cost with the stopped-moment lower estimate.
Here r is the ratio of rejections to selections and x the reciprocal
square root of the rejection budget. -/
namespace Prophet58.Coin
noncomputable section
open Real

def surplus (r x : ℝ) := 8877/1000000-103/1000*x^2+r*(11/100*x-69/1000)

variable {r x d e D z : ℝ}

theorem shrink (hu : r ≤ 1/8) (hd : 0 ≤ d)
    (v : d^2*(1+r) = x^2) :
    94/100*x ≤ d := by
  have u := mul_le_mul_of_nonneg_left hu (sq_nonneg d)
  by_contra! f
  have h := pow_lt_pow_left₀ f hd (by norm_num : (2:ℕ) ≠ 0)
  linarith only [h,v,u,sq_nonneg x]

theorem loss_floor (hr : 0 ≤ r) (hu : r ≤ 1/8) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (v : d^2*(1+r) = x^2) (he : e = r*d) :
    15265/100000-103/1000*x^2+11/100*r*x ≤ Moment.target d e := by
  have t : 11/100*x ≤ 1175/10000*d := by
    linarith only [shrink hu hd v,hx]
  have u : 0 ≤ 3/1000-15/1000*r := by linarith only [hu]
  rw [he,Moment.target]
  linarith only [v,mul_le_mul_of_nonneg_left t hr,mul_nonneg u (mul_nonneg hr (sq_nonneg d))]

theorem cost_ceiling (hr : 0 ≤ r) (hp : 0 < D)
    (hz : z^2 ≤ (399/1000:ℝ)^2*(7/54*(D^2*(1+r)))) :
    z ≤ D*(143773/1000000+69/1000*r) := by
  have n : 0 ≤ 4*(69/1000:ℝ)*(143773/1000000-69/1000)-
      (399/1000)^2*(7/54) := by norm_num
  have a := mul_nonneg n (show 0 ≤ D^2*(1+r) by positivity)
  have b := sq_nonneg (D*(143773/1000000-2*(69/1000)-(69/1000)*r))
  by_contra! q
  have v := pow_lt_pow_left₀ q (by positivity) (by norm_num : (2:ℕ) ≠ 0)
  linarith only [hz,a,b,v]

theorem region (hu : r ≤ 1/8) (hx : 0 ≤ x) (ht : x^2 ≤ 1/13)
    (h : x^2 ≤ 1/57 ∨ r*(8+640*x^2) ≤ 1) :
    1/4000 ≤ surplus r x := by
  rcases h with h | h
  · have l : x ≤ 2/15 := by
      by_contra! e
      have v := pow_lt_pow_left₀ e (by norm_num) (by norm_num : (2:ℕ) ≠ 0)
      linarith only [v,h]
    have t : 0 ≤ 69/1000-11/100*x := by linarith only [l]
    have v := mul_nonneg hx (sub_nonneg.mpr l)
    unfold surplus
    linarith only [mul_le_mul_of_nonneg_right hu t,v,hx]
  · have l : x ≤ 5/18 := by
      by_contra! e
      have v := pow_lt_pow_left₀ e (by norm_num) (by norm_num : (2:ℕ) ≠ 0)
      linarith only [v,ht]
    have b : 0 ≤ 69/1000-11/100*x := by linarith only [l]
    have t := mul_nonneg hx (sub_nonneg.mpr l)
    have v := mul_le_mul_of_nonneg_left ht (sq_nonneg x)
    apply le_of_mul_le_mul_left _ (show 0 < 8+640*x^2 by positivity)
    unfold surplus
    linarith only [t,v,hx,mul_le_mul_of_nonneg_right h b]

end
end Prophet58.Coin
