import Prophet58.RebateTime

/-! Charge the same quadratic function on every interior label.
Its affine use at forced visits is based on the same inequality. -/
namespace Prophet58.Rebate
noncomputable section
open Pair

def premium (z : ℝ) := 1/32 * max 0 (z-17/4)^2
def payment (N p : ℝ) := premium (N*p)/N
def price (z : ℝ) := 17/4*z+8*z^2

variable {N q x y p z : ℝ}

theorem unit_price (hz : 0 ≤ z) (x : ℝ) :
    x*z ≤ price z + premium x := by
  have h := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (x-17/4)) hz
  have v := sq_nonneg (16*z-max 0 (x-17/4))
  unfold price premium
  linarith only [h,v]

theorem payment_nn (hn : 0 < N) (p : ℝ) : 0 ≤ payment N p := by
  unfold payment premium
  positivity

theorem terminal (hn : 120 ≤ N) (p : ℝ) :
    5/16 ≤ payment N p + 1/3*(1-p) := by
  have h := unit_price (show (0:ℝ) ≤ 1/3 by norm_num) (N*p)
  unfold price at h
  unfold payment
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith only [hn])]
  linarith only [h,hn]

theorem discounted (hn : 120 ≤ N) (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hq : q+y ≤ z) (hw : price z ≤ 120*y) :
    p*q ≤ (1-p)*(120/N)*y+payment N p := by
  have n : 0 < N := by linarith only [hn]
  have a := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ N*p by positivity)
  have b := mul_le_mul_of_nonneg_right hn (show 0 ≤ p*y by positivity)
  have c := unit_price hz (N*p)
  unfold payment
  rw [← sub_le_iff_le_add',le_div_iff₀ n]
  have e : (1-p)*(120/N)*y*N = (1-p)*120*y := by field_simp
  linarith only [e,a,b,c,hw]

end
end Prophet58.Rebate
