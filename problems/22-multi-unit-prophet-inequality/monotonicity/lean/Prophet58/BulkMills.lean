import Prophet58.Reference
import Mathlib.Tactic.Linarith

/-! A quadratic majorant for the discounted stopped tails.
A difference of consecutive terms absorbs each mass exactly in
the finite reference sum. -/
namespace Prophet58.Bulk
noncomputable section
open Real

def mills (y : ℝ) := (139/5000)*(y^2-3*y+11)

variable {y h d e : ℝ}

theorem mills_nn (y : ℝ) : 0 ≤ mills y := by
  unfold mills
  linarith only [sq_nonneg (2*y-3)]

theorem mills_upper (hd : 0 ≤ d) (hu : d ≤ 1) : mills d ≤ 306/1000 := by
  unfold mills
  linarith only [hd,mul_le_of_le_one_right hd hu]

theorem unit_cube (hy : 0 ≤ y) : y ≤ 1+y^3 := by
  rcases le_total y 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (pow_nonneg hy _))
  have e : y^1 ≤ y^3 := pow_le_pow_right₀ h (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at e
  linarith only [e]

theorem mills_aux (hd : 0 ≤ d) (he : 0 ≤ e) (hy : 0 ≤ y) (hs : d+e ≤ 1/10000) :
    1 ≤ 139/5000 * (36-d+(1-3*e)*y^3+(11*e+2*d)*y^2+
      (d*(d+e)-3*d-36*e)*y) := by
  have a := mul_le_mul_of_nonneg_right hs (pow_nonneg hy 3)
  have b := mul_le_mul_of_nonneg_right hs hy
  have c := mul_nonneg (by positivity : 0 ≤ 11*e+2*d) (sq_nonneg y)
  have q := mul_nonneg (by positivity : 0 ≤ d*(d+e)) hy
  linarith only [hd,he,hs,unit_cube hy,a,b,c,q,hy,pow_nonneg hy 3,mul_nonneg hd hy,
    mul_nonneg hd (pow_nonneg hy 3)]

theorem mills_step (hd : 0 ≤ d) (he : 0 ≤ e) (hy : 0 ≤ y)
    (eq : d+e=h) (hs : h ≤ 1/10000) :
    d ≤ (1+3*d)*(1-e*y)*mills y-(1-h*y)*mills (y+d) := by
  subst h
  have r := mul_le_mul_of_nonneg_left (mills_aux hd he hy hs) hd
  rw [mul_one] at r
  exact r.trans_eq (by unfold mills;ring)

theorem rates {a : ℝ} (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hu : h ≤ 1/10000) :
    exp (-(a*(3*h)))*(1+3*(a*h)) ≤ 1 ∧
    exp (-forcePrice a (3001/1000*h))*(1+3*((1-a)*h)) ≤ 1 := by
  have v := sub_pos.mpr hb
  constructor
  · rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    linarith only [add_one_le_exp (a*(3*h))]
  let u := 3001/1000*h
  have h₀ : 0 < u := by unfold u; positivity
  have h₁ : exp (-u) ≤ 1-3*h := by
    have b := add_one_le_exp u
    have c : 0 ≤ 1-3*h := by linarith only [hu]
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have t := mul_le_mul_of_nonneg_right hu hh.le
    have w := mul_le_mul_of_nonneg_left b c
    unfold u at w ⊢
    linarith only [t,w,hh]
  have h₂ := mul_le_mul_of_nonneg_left h₁ v.le
  rw [forcePrice,neg_neg,exp_log (by positivity)]
  have a₁ : a+(1-a)*exp (-u) ≤ 1-3*((1-a)*h) := by linarith only [h₂]
  have r := mul_le_mul_of_nonneg_right a₁ (show 0 ≤ 1+3*((1-a)*h) by positivity)
  exact r.trans (by linarith only [sq_nonneg ((1-a)*h)])

end
end Prophet58.Bulk
