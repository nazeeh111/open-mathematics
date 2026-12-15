import Prophet58.StripTime

/-! Charge the same quadratic function on every interior label.
Its affine use at forced visits is based on the same inequality. -/
namespace Prophet58.Strip
noncomputable section
open Pair

def premium (z : ℝ) := 9/250 * max 0 (z-18/5)^2
def payment (N p : ℝ) := premium (N*p)/N
def price (z : ℝ) := 18/5*z+125/18*z^2

variable {N q x y p z : ℝ}

theorem unit_price (hz : 0 ≤ z) (x : ℝ) :
    x*z ≤ price z + premium x := by
  have h := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (x-18/5)) hz
  have v := sq_nonneg (125*z-9*max 0 (x-18/5))
  unfold price premium
  linarith only [h,v]

theorem payment_nn (hn : 0 < N) (p : ℝ) : 0 ≤ payment N p := by
  unfold payment premium
  positivity

theorem terminal (hn : 216 ≤ N) (p : ℝ) :
    1/3 ≤ payment N p + 43/125*(1-p) := by
  have h := unit_price (show (0:ℝ) ≤ 43/125 by norm_num) (N*p)
  unfold price at h
  unfold payment
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith only [hn])]
  linarith only [h,hn]

theorem discounted (hn : 216 ≤ N) (hp : 0 ≤ p) (hu : p ≤ 1) (hy : 0 ≤ y)
    (he : x ≤ max 0 q)
    (hz : 0 ≤ z) (hq : q+y ≤ z) (hw : price z ≤ 216*y) :
    p*x ≤ (1-p)*(216/N)*y+payment N p := by
  have n : 0 < N := by linarith only [hn]
  rcases le_or_gt q 0 with v|v
  · rw [max_eq_left v] at he
    exact (mul_nonpos_of_nonneg_of_nonpos hp he).trans (add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by positivity)) hy) (payment_nn n p))
  rw [max_eq_right v.le] at he
  have a := mul_le_mul_of_nonneg_left (show x+y ≤ z by linarith only [he,hq])
    (show 0 ≤ N*p by positivity)
  have b := mul_le_mul_of_nonneg_right hn (show 0 ≤ p*y by positivity)
  have c := unit_price hz (N*p)
  unfold payment
  rw [← sub_le_iff_le_add',le_div_iff₀ n]
  have e : (1-p)*(216/N)*y*N = (1-p)*216*y := by field_simp
  linarith only [e,a,b,c,hw]

end
end Prophet58.Strip
