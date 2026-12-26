import Prophet58.SkewSafety
import Prophet58.SkewCharge
import Prophet58.HeatMeans

/-! The primitive of the fourth-order error and its exact two-child
budget. -/
namespace Prophet58.Skew
noncomputable section
open Real Heat
variable {h c v w a p g u : ℝ}

def multiplier (a h : ℝ) := 1+12/5*((1-a)*h)
def density (h c v : ℝ) := gain c*h^2/(√v)^3
def reserve (h c v : ℝ) := 2*gain c*h^2*(100/7-1/√v)

theorem rates (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/25) :
    1 ≤ multiplier a h ∧ multiplier a h ≤ 1+12/125*(1-a) ∧
    a ≤ a*multiplier a h ∧ a*multiplier a h ≤ 1 := by
  have q := sub_pos.mpr hb
  have t := mul_le_mul_of_nonneg_left hu q.le
  unfold multiplier
  have u : 0 ≤ (1-a)*h := by positivity
  exact ⟨by linarith only [u],by linarith only [t],
    by linarith only [mul_nonneg ha.le u],
    by linarith only [q,t,mul_le_of_le_one_left u hb.le]⟩

theorem reserve_nn (hc : 0 ≤ c) (hv : safe v a) (h : ℝ) :
    0 ≤ reserve h c v := by
  have t : 0 ≤ 100/7-1/√v := by
    rw [sub_nonneg,div_le_iff₀ (sqrt_pos.mpr hv.pos)]
    linarith only [hv.scale]
  unfold reserve gain
  positivity

private theorem reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1/x^3)*(x^2-y^2) ≤ 2*((100/7-1/x)-(100/7-1/y)) := by
  rw [one_div,inv_mul_eq_div,
    show (100/7-1/x)-(100/7-1/y)=(x-y)/(x*y) by field_simp;ring,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (x-y)) (by positivity : 0 ≤ x*(2*x+y))]

theorem reserve_change (hc : 0 ≤ c) (hw : 0 < w) (hv : 0 < v) (h : ℝ) :
    density h c v*(v-w) ≤ reserve h c v-reserve h c w := by
  have r : (1/(√v)^3)*(v-w) ≤ 2*((100/7-1/√v)-(100/7-1/√w)) := by
    rw [show v-w=(√v)^2-(√w)^2 by rw [sq_sqrt hv.le,sq_sqrt hw.le]]
    exact reciprocal (sqrt_pos.mpr hv) (sqrt_pos.mpr hw)
  unfold density reserve
  rw [← mul_one_div (gain c*h^2) ((√v)^3)]
  linarith only [mul_le_mul_of_nonneg_left r (by unfold gain;positivity : 0 ≤ gain c*h^2)]

theorem reserve_mix (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hv : 0 < v) (hl : 0 < v-ls p g c u) (hr : 0 < v-lr p g c u) (h : ℝ) :
    mix p (reserve h c (v-ls p g c u)) (reserve h c (v-lr p g c u)) +
      (1-p)*u^2*c*density h c v ≤ reserve h c v := by
  have z := mix_mono hp hq (reserve_change hc hl hv h) (reserve_change hc hr hv h)
  have b := average p g c u
  unfold mix at z b ⊢
  linarith only [z,congrArg (fun t : ℝ => density h c v*t) b]

end
end Prophet58.Skew
