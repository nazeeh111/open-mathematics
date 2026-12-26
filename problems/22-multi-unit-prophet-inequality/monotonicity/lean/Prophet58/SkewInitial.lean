import Prophet58.SkewReserve
import Prophet58.SkewClocks

/-! Scalar comparison at the initial state. The width is estimated
by a tangent inequality at radius 3/8. -/
namespace Prophet58.Skew
noncomputable section
open Real
variable {a h v : ℝ}

def top (a : ℝ) := 1+12/125*(1-a)

def bill (a : ℝ) :=
  103/1000+(8/15)*(11/5)*a*top a+2*gain (a*top a)*(100/7-5/2)

def room (a h : ℝ) :=
  15265/100000+1175/10000*((1-a)*h)-103/1000*h^2-(59/10000-144/1000*h)

theorem scalar (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/25) :
    8/15*(floorV+multiplier a h*(7/54)+top a*(11/5*a*h^2)+9/64)+
    2*gain (a*top a)*h^2*(100/7-5/2)+357/10000*((1-a)*h) ≤ room a h := by
  have t : 0 ≤ top a := by
    have x := sub_pos.mpr hb
    unfold top
    positivity
  have b : 0 ≤ bill a := by
    rw [bill]
    have m : 0 < 100/7-(5:ℝ)/2 := by norm_num
    unfold gain
    positivity
  have q : ((357/10000-1175/10000)+8/15*(12/5)*(7/54))*(1-a)+bill a/25 ≤
      144/1000 := by
    unfold bill gain top
    linarith only [sq_nonneg (3*a-2),ha,hb,mul_pos ha (sub_pos.mpr hb)]
  have j := mul_le_mul_of_nonneg_right q hh.le
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hh.le) b
  unfold bill at k j
  unfold multiplier floorV room
  linarith only [j,k]

theorem root_cost (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hu : h ≤ 1/25) (hp : 0 < v)
    (hv : v ≤ floorV+multiplier a h*(7/54+11/5*(a*h^2))) :
    2/5*√v+reserve h (a*multiplier a h) v + 357/10000*((1-a)*h) ≤ room a h := by
  obtain ⟨lo,b,_,_⟩ := rates ha hb hh hu
  change multiplier a h ≤ top a at b
  have e : 7/54+11/5*(a*h^2) ≤ 7/54+11/5*(1/25:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ hh.le hu 2,mul_le_of_le_one_left (sq_nonneg h) hb.le]
  have p : v ≤ (2/5:ℝ)^2 := by
    have q := mul_le_mul (b.trans (show top a ≤ 137/125 by unfold top;linarith only [ha]))
      e (by positivity) (by norm_num)
    unfold floorV at hv
    linarith only [hv,q]
  have f : 100/7-1/√v ≤ 100/7-5/2 := by
    rw [sub_le_sub_iff_left,le_div_iff₀ (sqrt_pos.mpr hp)]
    linarith only [sqrt_le_iff.mpr (And.intro (by norm_num : (0:ℝ) ≤ 2/5) p)]
  have c₀ : 0 ≤ a*multiplier a h := mul_nonneg ha.le (zero_le_one.trans lo)
  have u : gain (a*multiplier a h) ≤ gain (a*top a) := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left b ha.le]
  have l : reserve h (a*multiplier a h) v ≤ 2*gain (a*top a)*h^2*(100/7-5/2) := by
    unfold reserve
    have h₁ := mul_le_mul_of_nonneg_left f
      (by unfold gain; positivity : 0 ≤ 2*gain (a*multiplier a h)*h^2)
    linarith only [h₁,mul_le_mul_of_nonneg_right u (sq_nonneg h)]
  have w := mul_le_mul_of_nonneg_right b (show 0 ≤ a*h^2 by positivity)
  have r : 2/5*√v ≤ 8/15*(floorV+multiplier a h*(7/54)+top a*(11/5*a*h^2)+9/64) := by
    linarith only [sq_nonneg (√v-3/8),sq_sqrt hp.le,hv,w]
  exact (add_le_add (add_le_add r l) le_rfl).trans (scalar ha hb hh hu)

end
end Prophet58.Skew
