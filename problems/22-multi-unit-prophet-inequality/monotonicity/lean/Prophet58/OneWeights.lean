import Prophet58.Threshold
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Arithmetic and geometric means for the deletion of one time index.
The state keeps the logarithmic inequality instead of taking roots.
-/
namespace Prophet58.One
noncomputable section
open Real

variable {a b j n u v t r x : ℝ}

theorem tangent (ha : 0 < a) (hb : 0 < b) :
    b*(log a-log b) ≤ a-b := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have e := mul_le_mul_of_nonneg_left h hb.le
  rwa [mul_sub b _ 1,mul_div_cancel₀ _ hb.ne',mul_one] at e

theorem tangent_eq (ha : 0 < a) (hb : 0 < b)
    (h : b*(log a-log b) = a-b) : a=b := by
  by_contra ne
  have g := log_lt_sub_one_of_pos (div_pos ha hb)
    (fun u => ne ((div_eq_one_iff_eq hb.ne').mp u))
  rw [log_div ha.ne' hb.ne'] at g
  have e := mul_lt_mul_of_pos_left g hb
  rw [mul_sub b _ 1,mul_div_cancel₀ _ hb.ne',mul_one] at e
  exact (not_lt.mpr h.ge) e

theorem amgm (h : 0 ≤ j) (k : j ≤ n) (hu : 0 < u) (hv : 0 < v)
    (e : n*log v ≤ j*log u) : n*v ≤ n-j+j*u := by
  have a := mul_le_mul_of_nonneg_left (tangent hu hv) h
  have b := mul_le_mul_of_nonneg_left (tangent zero_lt_one hv) (sub_nonneg.mpr k)
  rw [log_one] at b
  linarith only [a,b,mul_le_mul_of_nonneg_left e hv.le]

theorem amgm_eq (h : 0 < j) (k : j < n) (hu : 0 < u) (hv : 0 < v)
    (e : n*log v ≤ j*log u) (eq : n*v = n-j+j*u) : v=1 ∧ u=1 := by
  have a := mul_le_mul_of_nonneg_left (tangent hu hv) h.le
  have b := mul_le_mul_of_nonneg_left (tangent zero_lt_one hv) (sub_nonneg.mpr k.le)
  have g := mul_le_mul_of_nonneg_left e hv.le
  rw [log_one] at b
  have w : 1=v := by
    apply tangent_eq zero_lt_one hv
    rw [log_one]
    apply mul_left_cancel₀ (sub_pos.mpr k).ne'
    linarith only [a,b,g,eq]
  exact ⟨w.symm,by apply mul_left_cancel₀ h.ne'; rw [← w] at eq; linarith only [eq]⟩

theorem propagate (hj : 0 ≤ j) (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (hx : 0 < x) (he : n*log r = (n-1)*log x)
    (e : n*log v ≤ j*log u) :
    ∃ t s, 0 < t ∧ 0 < s ∧ x*s=v*r ∧ x*(j+1)*t=1+j*u*x ∧
      n*log s ≤ (j+1)*log t := by
  let t := (x⁻¹+j*u)/(j+1)
  have ht : 0 < t := by unfold t; positivity
  have q : (j+1)*t=x⁻¹+j*u := mul_div_cancel₀ _ (by positivity)
  refine ⟨t,v*r/x,ht,by positivity,mul_div_cancel₀ _ hx.ne',?_,?_⟩
  · rw [mul_assoc,q,mul_add,mul_inv_cancel₀ hx.ne']; ring
  rw [log_div (mul_pos hv hr).ne' hx.ne',log_mul hv.ne' hr.ne']
  have h := tangent (inv_pos.mpr hx) ht
  rw [log_inv] at h
  have g := mul_le_mul_of_nonneg_left (tangent hu ht) hj
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left e ht.le,congrArg (t * ·) he,q,h,g]

end
end Prophet58.One
