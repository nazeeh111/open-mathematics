import Prophet58.PairMass
import Prophet58.PairFee

/-! Exact integration of a hinge and a squared hinge for the two
payments. No distributional convergence or numerical quadrature. -/
namespace Prophet58.Pair
noncomputable section
open Set

def hinge (p x : ℝ) := max 0 (x-p)
def squared (p x : ℝ) := hinge p x ^ 2

theorem hinge_cont (p : ℝ) : Continuous (hinge p) := by unfold hinge; fun_prop
theorem squared_cont (p : ℝ) : Continuous (squared p) := (hinge_cont p).pow 2

theorem right_integral (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f)
    (hl : ∀ x ≤ p, f x = 0) (hr : ∀ x ≥ p, f x = g x) :
    Threshold.supply 1 m f = area m p 1 g := by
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

theorem first_hinge (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Threshold.supply 1 m (hinge p) = (1-p)^(m+2)*(2+(m+1:ℝ)*p) := by
  rw [right_integral m hp hu (g := fun x => id x + (-p)*1) (hinge_cont p)
    (by intro x hx;exact max_eq_left (sub_nonpos.mpr hx))
    (by intro x hx;simp [hinge,max_eq_right (sub_nonneg.mpr hx),sub_eq_add_neg]; exact hx)]
  rw [area_add _ _ _ continuous_id (by fun_prop),area_smul,area_mass,area_moment]
  simp only [mass,moment,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,
    pow_succ _ (m+1)]
  ring

theorem second_hinge (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Threshold.supply 1 m (squared p) =
      (1-p)^(m+3)*(6*(1-p)/(m+4:ℝ)+2*p) := by
  rw [right_integral m hp hu (g := fun x => x^2 + ((-2*p)*id x + p^2*1)) (squared_cont p)
    (by intro x hx;rw [squared,hinge,max_eq_left (sub_nonpos.mpr hx)];norm_num)
    (by intro x hx;simp only [squared,hinge,max_eq_right (sub_nonneg.mpr hx),id];ring)]
  rw [area_add _ _ _ (by fun_prop) (by fun_prop),area_add _ _ _ (by fun_prop) (by fun_prop),
    area_smul,area_smul,area_mass,area_moment,area_square]
  simp only [mass,moment,squareMass,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,
    zero_div,sub_zero,pow_succ _ (m+2),pow_succ _ (m+1)]
  field_simp
  ring

theorem fee_eq {N : ℝ} (hn : 0 < N) :
    fee N = fun x => N/10 * squared (23/10/N) x := by
  funext x
  have h : max 0 (N*x-23/10) = N*max 0 (x-23/10/N) := by
    rw [mul_max_of_nonneg _ _ hn.le,mul_zero,mul_sub,mul_div_cancel₀ _ hn.ne']
  unfold fee penalty squared hinge
  rw [h]
  field_simp
  ring

theorem fee_cont {N : ℝ} (hn : 0 < N) : Continuous (fee N) := by
  rw [fee_eq hn]
  exact continuous_const.mul (squared_cont _)

end
end Prophet58.Pair
