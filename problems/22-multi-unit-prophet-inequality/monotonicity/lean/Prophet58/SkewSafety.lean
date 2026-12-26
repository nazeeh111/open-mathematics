import Prophet58.SkewFlow

/-! Bounds on the two smoothing parameters before and after a step. -/
namespace Prophet58.Skew
noncomputable section
open Real

def floorV : ℝ := (7/100)^2
def safe (v a : ℝ) := floorV + |a| ≤ v

variable {h a v r l : ℝ}

theorem safe.low (hv : safe v a) : floorV ≤ v :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans hv

theorem safe.pos (hv : safe v a) : 0 < v :=
  (by norm_num [floorV] : 0 < floorV).trans_le hv.low

theorem safe.scale (hv : safe v a) : 7/100 ≤ √v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt hv.pos.le]
  exact hv.low

theorem safe.ratio (hv : safe v a) (hu : h ≤ 1/25) : h/√v ≤ 4/7 := by
  rw [div_le_iff₀ (sqrt_pos.mpr hv.pos)]
  linarith only [hu,hv.scale]

theorem safe.limit (hv : safe v a) : |a/v| ≤ 1 := by
  rw [abs_div,abs_of_pos hv.pos,div_le_iff₀ hv.pos,one_mul]
  exact (le_add_of_nonneg_left (by norm_num [floorV] : 0 ≤ floorV)).trans hv

theorem safe.size (hv : safe v a) (hh : 0 < h) (hu : h ≤ 1/25) :
    |h*a/6| ≤ (√v)^3/27 := by
  have w : |a| ≤ v-(7/100)^2 := le_sub_iff_add_le'.mpr hv
  have q := mul_le_mul_of_nonneg_right hu (abs_nonneg a)
  have b := mul_nonneg (show 0 ≤ √v+6/100 by positivity) (sq_nonneg (√v-12/100))
  have e := sq_sqrt hv.pos.le
  rw [abs_div,abs_mul,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<6)]
  linarith only [q,w,b,e]

theorem safe.weaken (hv : safe v a) {w : ℝ} (hw : v ≤ w) : safe w a :=
  le_trans hv hw

theorem segment (hu : l ≤ (1/25)^2) (h : floorV ≤ v-l) :
    0 < v-l ∧ 65*l ≤ 16*v := by
  unfold floorV at h
  constructor <;> linarith only [hu,h]

end
end Prophet58.Skew
