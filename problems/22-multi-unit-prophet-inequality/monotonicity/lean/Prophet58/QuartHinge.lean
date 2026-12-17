import Prophet58.QuartMass
import Prophet58.PairHinge

/-! The truncated second moment for the four-choice label law. -/
namespace Prophet58.Quart
noncomputable section
open Set MeasureTheory
open Pair (squared squared_cont hinge)

theorem right_integral (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f)
    (hl : ∀ x ≤ p, f x = 0) (hr : ∀ x ≥ p, f x = g x) :
    Threshold.supply 3 m f = area m p 1 g := by
  rw [measure,← area_split m 0 p 1 hf]
  have a : area m 0 p f = 0 := by
    rw [area]
    trans (∫ _x in (0:ℝ)..p, (0:ℝ))
    swap
    · exact intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro x h
    rw [uIcc_of_le hp] at h
    simp only [hl _ h.2,mul_zero]
  rw [a,zero_add,area,area]
  apply intervalIntegral.integral_congr
  intro x h
  rw [uIcc_of_le hu] at h
  simp only [hr _ h.1]

theorem second_hinge (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Threshold.supply 3 m (squared p) =
      (1-p)^(m+3)*(((m+5:ℝ)*(m+4:ℝ)/3)*p^3+
        3*(m+5:ℝ)*p^2*(1-p)+12*p*(1-p)^2+20*(1-p)^3/(m+6:ℝ)) := by
  rw [right_integral m hp hu (g := fun x => x^2 + ((-2*p)*id x + p^2*1)) (squared_cont p)
    (by intro x hx;rw [squared,hinge,max_eq_left (sub_nonpos.mpr hx)];norm_num)
    (by intro x hx;simp only [squared,hinge,max_eq_right (sub_nonneg.mpr hx),id];ring)]
  rw [area_add _ _ _ (by fun_prop) (by fun_prop),area_add _ _ _ (by fun_prop) (by fun_prop),
    area_smul,area_smul,area_mass,area_moment,area_square]
  simp only [mass,moment,squareMass,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,
    zero_div,sub_zero,pow_succ _ (m+2),pow_succ _ (m+1)]
  field_simp
  ring

end
end Prophet58.Quart
