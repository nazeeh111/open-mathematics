import Prophet58.BulkGaussian
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Gaussian call potential with a slightly enlarged density.
Use the standard deviation as parameter for the spatial derivatives. -/
namespace Prophet58.Heat
noncomputable section
open Real Set Bulk.Normal

def call (r x : ℝ) := x*point (x/r) + r*height (x/r)
def phi (r x : ℝ) := height (x/r)/r
def slope (r x : ℝ) := -(x/r)*height (x/r)/r^2
def bend (r x : ℝ) := ((x/r)^2-1)*height (x/r)/r^3

variable {r : ℝ}

theorem call_x (hr : 0 < r) (x : ℝ) :
    HasDerivAt (call r) (point (x/r)) x := by
  have u := (hasDerivAt_id' x).div_const r
  have p := (point_deriv (x/r)).comp x u
  have d := (height_deriv (x/r)).comp x u
  convert ((hasDerivAt_id' x).mul p).add (d.const_mul r) using 1
  simp only [Function.comp_apply]
  field_simp
  ring

theorem point_x (r x : ℝ) : HasDerivAt (fun y => point (y/r)) (phi r x) x := by
  convert (point_deriv (x/r)).comp x ((hasDerivAt_id' x).div_const r) using 1
  rw [phi]
  ring

theorem phi_x (r : ℝ) (x : ℝ) : HasDerivAt (phi r) (slope r x) x := by
  have d := (height_deriv (x/r)).comp x ((hasDerivAt_id' x).div_const r)
  convert d.div_const r using 1
  rw [slope]
  ring

theorem slope_x (hr : 0 < r) (x : ℝ) : HasDerivAt (slope r) (bend r x) x := by
  have u := (hasDerivAt_id' x).div_const r
  have d := (height_deriv (x/r)).comp x u
  convert (u.neg.mul d).div_const (r^2) using 1
  simp only [Function.comp_apply,bend]
  field_simp
  ring

theorem arg_r (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun a : ℝ => x/a) (-x/r^2) r := by
  convert (hasDerivAt_const r x).div (hasDerivAt_id' r) hr.ne' using 1
  ring

theorem call_r (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun a => call a x) (height (x/r)) r := by
  have p := (point_deriv (x/r)).comp r (arg_r hr x)
  have d := (height_deriv (x/r)).comp r (arg_r hr x)
  convert (p.const_mul x).add ((hasDerivAt_id' r).mul d) using 1
  simp only [Function.comp_apply]
  field_simp
  ring

theorem phi_r (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun a => phi a x) (r*bend r x) r := by
  have d := (height_deriv (x/r)).comp r (arg_r hr x)
  convert d.div (hasDerivAt_id' r) hr.ne' using 1
  simp only [Function.comp_apply,bend]
  field_simp
  ring

theorem call_v {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun a => call (√a) x) (phi (√v) x/2) v := by
  convert (call_r (sqrt_pos.mpr hv) x).comp v (Real.hasDerivAt_sqrt hv.ne') using 1
  rw [phi]
  ring

theorem phi_v {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun a => phi (√a) x) (bend (√v) x/2) v := by
  convert (phi_r (sqrt_pos.mpr hv) x).comp v (Real.hasDerivAt_sqrt hv.ne') using 1
  field_simp
  ring

end
end Prophet58.Heat
