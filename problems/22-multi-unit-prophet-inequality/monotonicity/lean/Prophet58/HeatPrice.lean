import Prophet58.BulkPool

/-! The quartic majorant charges only the positive tail beyond
three times the scale of a pooled label. -/
namespace Prophet58.Heat
noncomputable section
open Set

def rateFee (a h : ℝ) := 83/20*(1-a)*h^2
def fee (a h s x : ℝ) := rateFee a h*max 0 (x-(a+3*s))
def price (a h s x : ℝ) := rateFee a h/(256*s^3)*(x-a)^4

theorem hinge {s : ℝ} (x : ℝ) :
    256*s^3*max 0 (x-3*s) ≤ x^4 := by
  rcases le_total (x-3*s) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    positivity
  rw [max_eq_right h]
  have u := mul_nonneg (sq_nonneg (x-4*s)) (add_nonneg (sq_nonneg (x+4*s))
    (show (0:ℝ) ≤ 32*s^2 by positivity))
  linarith only [u]

theorem convex_four (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    (a*x+b*y)^4 ≤ a*x^4+b*y^4 := by
  have q (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    rw [show b=1-a by linarith only [e]]
    linarith only [mul_nonneg (mul_nonneg ha (show 0 ≤ 1-a by linarith only [hb,e]))
      (sq_nonneg (u-v))]
  have g := (pow_le_pow_left₀ (sq_nonneg _) (q x y) 2).trans (q (x^2) (y^2))
  simpa only [← pow_mul] using g

variable {a h s : ℝ}
theorem fee_nn (hb : a < 1) (h s x : ℝ) : 0 ≤ fee a h s x :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb.le))
    (sq_nonneg h)) (le_max_left _ _)

theorem tariff (hb : a < 1) (h p : ℝ) (hs : 0 < s) :
    Tariff p (fee a h s) (price a h s) 0 0 where
  allowance := le_rfl
  continuous := by unfold price;fun_prop
  convex := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ u v hu hv e
    simp only [smul_eq_mul,price]
    have t : u*x+v*y-a=u*(x-a)+v*(y-a) := by
      linarith only [congrArg (fun z : ℝ => z*a) e]
    rw [t]
    have b := sub_pos.mpr hb
    have nn : 0 ≤ rateFee a h/(256*s^3) := by unfold rateFee;positivity
    linarith only [mul_le_mul_of_nonneg_left (convex_four (x-a) (y-a) _ _ hu hv e) nn]
  interior := by
    intro x _ _
    rw [price,fee,zero_mul,add_zero,show x-(a+3*s)=x-a-3*s by ring,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have b := sub_pos.mpr hb
    have nn : 0 ≤ rateFee a h := by unfold rateFee;positivity
    linarith only [mul_le_mul_of_nonneg_left (hinge (s := s) (x-a)) nn]
  forced := by
    intro x _ _
    have b := sub_pos.mpr hb
    rw [price,rateFee,zero_mul]
    positivity

end
end Prophet58.Heat
