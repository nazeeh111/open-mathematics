import Prophet58.SkewDensity

/-! The heat equation for the perturbation of the call function. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Heat Real

def d3 (r x : ℝ) := h3 (x/r)*height (x/r)/r^4
def d4 (r x : ℝ) := h4 (x/r)*height (x/r)/r^5
def d5 (r x : ℝ) := h5 (x/r)*height (x/r)/r^6

theorem h3_d (t : ℝ) : HasDerivAt h3 (3-3*t^2) t := by
  convert ((hasDerivAt_id' t).const_mul 3).sub (hasDerivAt_pow 3 t) using 1
  norm_num

theorem h4_d (t : ℝ) : HasDerivAt h4 (4*t^3-12*t) t := by
  convert ((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 2 t).const_mul 6)).add_const 3 using 1
  norm_num
  ring

variable {r : ℝ}

theorem bend_x (hr : 0 < r) (x : ℝ) : HasDerivAt (bend r) (d3 r x) x := by
  have u := (hasDerivAt_id' x).div_const r
  have d := (height_deriv (x/r)).comp x u
  convert ((((u.pow 2).sub_const 1).mul d).div_const (r^3)) using 1
  simp only [d3,h3,Function.comp_apply]
  norm_num
  field_simp
  ring

theorem d3_x (hr : 0 < r) (x : ℝ) : HasDerivAt (d3 r) (d4 r x) x := by
  have u := (hasDerivAt_id' x).div_const r
  have d := (height_deriv (x/r)).comp x u
  convert (((h3_d (x/r)).comp x u).mul d).div_const (r^4) using 1
  simp only [d4,h4,h3,Function.comp_apply]
  field_simp
  ring

theorem d4_x (hr : 0 < r) (x : ℝ) : HasDerivAt (d4 r) (d5 r x) x := by
  have u := (hasDerivAt_id' x).div_const r
  have d := (height_deriv (x/r)).comp x u
  convert (((h4_d (x/r)).comp x u).mul d).div_const (r^5) using 1
  simp only [d5,h5,h4,Function.comp_apply]
  field_simp
  ring

theorem slope_r (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun a => slope a x) (r*d3 r x) r := by
  have u := arg_r hr x
  have d := (height_deriv (x/r)).comp r u
  convert (u.neg.mul d).div (hasDerivAt_pow 2 r) (by positivity) using 1
  simp only [d3,h3,Function.comp_apply]
  norm_num
  field_simp
  ring

theorem d3_r (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun a => d3 a x) (r*d5 r x) r := by
  have u := arg_r hr x
  have d := (height_deriv (x/r)).comp r u
  convert (((h3_d (x/r)).comp r u).mul d).div (hasDerivAt_pow 4 r) (by positivity) using 1
  simp only [d5,h5,h3,Function.comp_apply]
  norm_num
  field_simp
  ring

theorem slope_v {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun a => slope (√a) x) (d3 (√v) x/2) v := by
  convert (slope_r (sqrt_pos.mpr hv) x).comp v (Real.hasDerivAt_sqrt hv.ne') using 1
  field_simp
  ring

theorem d3_v {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun a => d3 (√a) x) (d5 (√v) x/2) v := by
  convert (d3_r (sqrt_pos.mpr hv) x).comp v (Real.hasDerivAt_sqrt hv.ne') using 1
  field_simp
  ring

end
end Prophet58.Skew
