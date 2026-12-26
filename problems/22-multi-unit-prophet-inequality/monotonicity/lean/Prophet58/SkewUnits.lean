import Prophet58.SkewStep
import Prophet58.SkewResidual

/-! The standardized mean. The coefficient of the uncancelled term
vanishes exactly when p = c. -/
namespace Prophet58.Skew
noncomputable section
open Real Set Heat Bulk.Normal

theorem cancellation (p c g : ℝ) :
    p*g*sCoef p c g-c*signed c g = (p-c)*tCoef p c g := by
  unfold sCoef signed tCoef
  ring

set_option maxHeartbeats 2200000 in
theorem conversion {r : ℝ} (hr : 0 < r) (p c g a h t : ℝ) :
    r*mean p c g (h*g) r (h*a/6) (h*signed c g/6)
      (height t/r) (-t*height t/r^2) (h2 t*height t/r^3)
      (h3 t*height t/r^4) (h4 t*height t/r^5) =
    (p-c)*leading (tCoef p c g) (h/r) (a/r^2) t +
      (h/r)^2*residue p c g (h/r) (a/r^2) t := by
  unfold mean mixed leading residue
  field_simp
  unfold sCoef tCoef signed
  ring

theorem report_eq {r : ℝ} (hr : 0 < r) (x p c g a h : ℝ) :
    r*report r x (h*a/6) (h*signed c g/6) p c g (h*g) =
    (p-c)*leading (tCoef p c g) (h/r) (a/r^2) (x/r) +
      (h/r)^2*residue p c g (h/r) (a/r^2) (x/r) :=
  conversion hr p c g a h (x/r)

variable {v a p c g h : ℝ}

theorem standardized (hv : safe v a) (hp : 0 < p) (hq : p ≤ 1)
    (hc : 0 < c) (hu : c ≤ 1) (hg : g ∈ Icc (0:ℝ) 1)
    (hh : 0 < h) (hw : h ≤ 1/25) (x : ℝ) :
    report (√v) x (h*a/6) (h*signed c g/6) p c g (h*g) ≤
      c*(gain c*h^2/(√v)^3)+21/5*max 0 (p-c) := by
  have pr := sqrt_pos.mpr hv.pos
  apply le_of_mul_le_mul_left _ pr
  rw [report_eq pr]
  have su : |a/(√v)^2| ≤ 1 := by rw [sq_sqrt hv.pos.le]; exact hv.limit
  have b := bill_normal hp hq hc hu hg su (div_nonneg hh.le pr.le)
    (hv.ratio hw) (x/√v)
  refine b.trans ?_
  have f : c*(h/√v)^2*gain c = √v*(c*(gain c*h^2/(√v)^3)) := by
    field_simp
    ring
  rw [f,mul_add (√v)]
  exact add_le_add le_rfl (by
    linarith only [mul_le_mul_of_nonneg_right hv.scale (le_max_left 0 (p-c))])

end
end Prophet58.Skew
