import Prophet58.BulkClock
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A reserve for the two Taylor remainders. Its decrease is
bounded below by the density of the charge at the starting variance. -/
namespace Prophet58.Heat
noncomputable section
open Real

def mult (a h : ℝ) := 1+3*((1-a)*h)
def level (m : ℕ) (a h y : ℝ) := 1/324+mult a h*(Bulk.clock m y-1/2500)
def coeff (c : ℝ) := 1/60+13/80*c
def reserve (h c v : ℝ) := 41/1000*h*log (324*v)+2*coeff c*h^2*(18-1/√v)
def density (h c v : ℝ) := 41/1000*h/v+coeff c*h^2/(√v)^3

variable {v w c a h : ℝ} {m : ℕ}

theorem mult_bounds (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/50) :
    1 ≤ mult a h ∧ mult a h ≤ 53/50 ∧ a*mult a h ≤ 1 := by
  have n := sub_nonneg.mpr hb.le
  have d : 3*a*h ≤ 1 := by linarith only [mul_le_of_le_one_left hh.le hb.le,hu]
  unfold mult
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [mul_pos ha hh,hu],
    by linarith only [mul_le_mul_of_nonneg_right d n]⟩

theorem level_low (hp : 0 ≤ mult a h) {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    1/324 ≤ level m a h y := by
  rw [level]
  exact le_add_of_nonneg_right (mul_nonneg hp (sub_nonneg.mpr (Bulk.clock_min hy hu)))

theorem level_step (hp : 0 ≤ mult a h) (he : 1/(m+2:ℝ) = a*h^2)
    {x y w : ℝ} (hxy : x ≤ y) (hy : y ≤ w+1)
    (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    (a*mult a h)*(h*(1+feedback m w-w))^2*(y-x) ≤ level m a h y-level m a h x := by
  have u := Bulk.clock_step hxy hy hw hu
  rw [← mul_one_div (y-x),he] at u
  rw [level,level]
  linarith only [mul_le_mul_of_nonneg_left u hp]

theorem level_start (hp : 0 ≤ mult a h) (he : 1/(m+2:ℝ) = a*h^2) :
    level m a h (m+2:ℝ) ≤ 1/324+mult a h*(7/54+2*a*h^2) := by
  have t : (1:ℝ) ≤ m+2 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  have g : max 0 ((m:ℝ)+2-1) ≤ (m:ℝ)+2 := max_le (by positivity) (by linarith)
  have r := Bulk.integral_mono (le_max_left _ _) g le_rfl
  rw [Bulk.integral_full] at r
  unfold level Bulk.clock
  rw [min_eq_left t]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [r,he,Bulk.area_le m]) hp

theorem radius_low (hw : 1/324 ≤ w) : 1/18 ≤ √w := by
  rw [le_sqrt (by norm_num) (by linarith only [hw])]
  linarith only [hw]

theorem reserve_nn (hh : 0 < h) (hc : 0 ≤ c) (hw : 1/324 ≤ w) :
    0 ≤ reserve h c w := by
  have l := log_nonneg (show 1 ≤ 324*w by linarith only [hw])
  have r := radius_low hw
  have f : 0 ≤ 18-1/√w := by
    rw [sub_nonneg,div_le_iff₀ (by linarith only [r])]
    linarith only [r]
  unfold reserve coeff
  positivity

theorem density_nn (hh : 0 < h) (hc : 0 ≤ c) (hv : 0 < v) :
    0 ≤ density h c v := by unfold density coeff;positivity

private theorem reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1/x^3)*(x^2-y^2) ≤ 2*((18-1/x)-(18-1/y)) := by
  rw [one_div,inv_mul_eq_div,show (18-1/x)-(18-1/y) = (x-y)/(x*y) by field_simp;ring,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (x-y)) (by positivity : 0 ≤ x*(2*x+y))]

theorem reserve_change (hh : 0 < h) (hc : 0 ≤ c)
    (hw : 0 < w) (hv : w ≤ v) :
    density h c v*(v-w) ≤ reserve h c v-reserve h c w := by
  have pv := hw.trans_le hv
  have g : (1/v)*(v-w) ≤ log (324*v)-log (324*w) := by
    rw [log_mul (by norm_num) pv.ne',log_mul (by norm_num) hw.ne']
    have l := log_le_sub_one_of_pos (div_pos hw pv)
    rw [log_div hw.ne' pv.ne'] at l
    linarith only [l,show 1/v*(v-w)=1-w/v by field_simp]
  have r : (1/(√v)^3)*(v-w) ≤ 2*((18-1/√v)-(18-1/√w)) := by
    rw [show v-w=(√v)^2-(√w)^2 by rw [sq_sqrt pv.le,sq_sqrt hw.le]]
    exact reciprocal (sqrt_pos.mpr pv) (sqrt_pos.mpr hw)
  unfold density reserve
  rw [← mul_one_div (41/1000*h) v,← mul_one_div (coeff c*h^2) ((√v)^3)]
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 41/1000*h),
    mul_le_mul_of_nonneg_left r (by unfold coeff;positivity : 0 ≤ coeff c*h^2)]

end
end Prophet58.Heat
