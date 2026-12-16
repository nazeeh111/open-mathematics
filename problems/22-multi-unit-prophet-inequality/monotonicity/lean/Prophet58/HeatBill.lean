import Prophet58.HeatTaylor
import Prophet58.HeatPremium
import Prophet58.HeatRadius

/-! Payment for both transitions at one interior node. -/
namespace Prophet58.Heat
noncomputable section
open Real
variable {v p c a g h s y z : ℝ}

theorem bill_upper (hv : 1/324 ≤ v) (hp : 0 < p) (hq : p < 1)
    (hg : 0 ≤ g) (hi : g ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/50) (x : ℝ) :
    report p g c h (√v) (phi (√v) x) (slope (√v) x) ≤
      c*density h c v+83/20*max 0 (p-c) := by
  have pv : 0 < v := by linarith only [hv]
  have pr := sqrt_pos.mpr pv
  have t := skew hp hq.le hc hc' hg hi
  have f := mul_le_mul t (slope_bound (√v) x) (abs_nonneg _) (le_max_of_le_left hp.le)
  rw [← abs_mul] at f
  have l := mul_le_mul_of_nonneg_left ((le_abs_self _).trans f) hh.le
  have e : (h*g)^2 ≤ h^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hg hi)
  have n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 2/5/(√v)^3))
    (show 0 ≤ p*(1/24+c/4)+5*c^2/32 by positivity)
  have b : p*(h*g)*(2*p-1-3*c*(1-g))*slope (√v) x/6 ≤
      max p c*(41/1000*h/(√v)^2) := by
    convert (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 1/6)) using 1 <;> ring
  have q := excess (p := p) (radius_low hv) hh hu hc hc' (phi_nn pr x) (phi_bound pr x)
  unfold report
  refine (add_le_add (add_le_add le_rfl b) n).trans ?_
  rw [sq_sqrt pv.le] at q ⊢
  exact q

theorem local_comparison (hv : 1/324 ≤ v) (hp : 0 < p) (hq : p < 1)
    (hg : 0 ≤ g) (hi : g ≤ 1) (ha : 0 < a) (hb : a < 1)
    (hh : 0 < h) (hu : h ≤ 1/50) (hs : s=a*(1-a)*h) (hc : c=a*mult a h)
    (hy : 1/324 ≤ y) (ey : y ≤ v-ls p g c (h*g)) (hz : 1/324 ≤ z) (ez : z ≤ v-lr p g c (h*g))
    (x : ℝ) :
    mix p (call (√y) (x+ds p (h*g))+reserve h c y)
      (call (√z) (x+dr p (h*g))+reserve h c z) ≤
      call (√v) x+reserve h c v+fee a h s p := by
  obtain ⟨w,_,b⟩ := mult_bounds ha hb hh hu
  have ms : 0 < mult a h := by linarith only [w]
  have c₀ : 0 ≤ c := (mul_pos ha ms).le.trans hc.ge
  have c₁ := hc.trans_le b
  have h₀ : 0 < v := by linarith only [hv]
  have p₁ : 0 < y := by linarith only [hy]
  have p₂ : 0 < z := by linarith only [hz]
  have small : c*(h*g)^2 ≤ 1/2500 := by
    refine (mul_le_of_le_one_left (sq_nonneg _) c₁).trans ?_
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (show g^2 ≤ 1 from pow_le_one₀ hg hi)).trans
      (by nlinarith only [hh,hu])
  have a₁ := two_steps hv hp hq hg hi c₀ small p₁ ey p₂ ez x
  have a₂ := bill_upper hv hp hq hg hi c₀ c₁ hh hu x
  have g₁ := a₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a₂
    (mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))))
  obtain ⟨l,r⟩ := levels hp.le hq.le hg hi c₀ (h*g)
  have left := reserve_change hh c₀ p₁ (ey.trans (sub_le_self _ l.1))
  have right := reserve_change hh c₀ p₂ (ez.trans (sub_le_self _ r.1))
  have d := density_nn hh c₀ h₀
  have g₂ := mix_mono hp.le hq.le
    ((mul_le_mul_of_nonneg_left (le_sub_comm.mpr ey) d).trans left)
    ((mul_le_mul_of_nonneg_left (le_sub_comm.mpr ez) d).trans right)
  have e := congrArg (fun t : ℝ => density h c v*t) (average p g c (h*g))
  have pos : 0 ≤ s := by rw [hs];exact mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb.le)) hh.le
  have f := pay p hb pos hg hi h
  rw [show a+3*s=c by rw [hc,hs,mult];ring] at f
  unfold mix at e g₁ g₂ ⊢
  linear_combination g₁+g₂+f-e

end
end Prophet58.Heat
