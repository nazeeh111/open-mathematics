import Prophet58.HeatSkew
import Prophet58.HeatPrice

/-! The signed Taylor terms charge a linear excess in the current
selection probability. The base part is paid from the variance step. -/
namespace Prophet58.Heat
noncomputable section
open Real
variable {A B h u p g c r a s : ℝ}

theorem cap_gradient (hr : 1/18 ≤ r) (hh : 0 < h) (hu : h ≤ 1/50)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    2/5/r/2 + 41/1000*h/r^2+(2/5/r^3)*h^2*(1/24+c/4) ≤ 83/20 := by
  have t : 0 < r := by linarith only [hr]
  have le : 2/5/r ≤ 2/5*18 := by
    rw [div_le_iff₀ t]
    linarith only [hr]
  have le' : 41/1000*h/r^2 ≤ 41/1000*(1/50)*18^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,pow_le_pow_left₀ (by norm_num) hr 2]
  have l : 2/5/r^3 ≤ 2/5*18^3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hr 3]
  have q := mul_le_mul l (pow_le_pow_left₀ hh.le hu 2) (sq_nonneg _) (by norm_num)
  linarith only [le,le',mul_le_mul q
    (show 1/24+c/4 ≤ 1/24+1/4 by linarith only [hc']) (by positivity) (by norm_num)]

theorem excess (hr : 1/18 ≤ r) (hh : 0 < h) (hu : h ≤ 1/50)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hA' : A ≤ 2/5/r) :
    (p-c)*A/2+max p c*(41/1000*h/r^2)+(2/5/r^3)*h^2*(p*(1/24+c/4)+5*c^2/32)
    ≤ c*(41/1000*h/r^2+(1/60+13/80*c)*h^2/r^3)+83/20*max 0 (p-c) := by
  have t : 0 < r := by linarith only [hr]
  have n : 0 ≤ (2/5/r^3)*h^2*(1/24+c/4) := by positivity
  have rep : (1/60+13/80*c)*h^2/r^3 =
      2/5/r^3*h^2*(1/24+c/4+5*c/32) := by ring
  rw [rep]
  rcases le_total p c with pc|pc
  · rw [max_eq_right pc,max_eq_left (sub_nonpos.mpr pc)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr pc) hA,
      mul_le_mul_of_nonneg_right pc n]
  rw [max_eq_left pc,max_eq_right (sub_nonneg.mpr pc)]
  have u := cap_gradient hr hh hu hc hc'
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr pc),
    mul_le_mul_of_nonneg_left hA' (sub_nonneg.mpr pc)]

theorem pay (p : ℝ) (hb : a < 1) (hs : 0 ≤ s)
    (hg : 0 ≤ g) (hi : g ≤ 1) (h : ℝ) :
    (1-p)*(h*g)^2*(83/20*max 0 (p-(a+3*s))) ≤ fee a h s p := by
  unfold fee rateFee
  rcases le_total p (a+3*s) with v|v
  · rw [max_eq_left (sub_nonpos.mpr v)]
    simp
  have u : 1-p ≤ 1-a := by linarith only [v,hs]
  have b := sub_pos.mpr hb
  have w : (h*g)^2 ≤ h^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hg hi)
  have j := mul_le_mul u w (sq_nonneg _) b.le
  have q := mul_le_mul_of_nonneg_right j
    (show 0 ≤ 83/20*max 0 (p-(a+3*s)) by positivity)
  linarith only [q]

end
end Prophet58.Heat
