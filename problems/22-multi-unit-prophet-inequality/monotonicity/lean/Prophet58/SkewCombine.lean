import Prophet58.SkewLow
import Prophet58.SkewHigh

/-! From the two orderings to a single hinge charge. -/
namespace Prophet58.Skew
noncomputable section
open Set
variable {p c g r z : ℝ}

theorem combined (hp : 0 < p) (hu : p ≤ 1) (hc : 0 < c) (hv : c ≤ 1)
    (hg : g ∈ Icc (0:ℝ) 1) :
    charge p c g (max p c)+(max p c-p)*penalty p ≤ max p c*gain c := by
  rcases le_total p c with e|e
  · rw [max_eq_right e]
    have w := low_charge ⟨hc.le,hv⟩ ⟨div_nonneg hp.le hc.le,(div_le_one hc).mpr e⟩ hg
    rwa [mul_div_cancel₀ _ hc.ne'] at w
  rw [max_eq_left e]
  have w := high_charge ⟨hp.le,hu⟩ ⟨div_nonneg hc.le hp.le,(div_le_one hp).mpr e⟩ hg
  rwa [mul_div_cancel₀ _ hp.ne'] at w

theorem excess (hp : 0 < p) (hu : p ≤ 1) (hc : 0 < c) (hv : c ≤ 1)
    (hg : g ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hw : r ≤ 4/7)
    (h₁ : -(r^2)*penalty p ≤ z) (h₂ : z ≤ 26/100) :
    (p-c)*z + r^2*charge p c g (max p c) ≤
      c*r^2*gain c + 294/1000*max 0 (p-c) := by
  have a := mul_le_mul_of_nonneg_left (combined hp hu hc hv hg) (sq_nonneg r)
  rcases le_total p c with h|h
  · rw [max_eq_right h] at a ⊢
    rw [max_eq_left (sub_nonpos.mpr h)]
    linarith only [a,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)]
  have e : r^2*gain c+26/100 ≤ 294/1000 := by
    have u : gain c ≤ 97/1000 := by unfold gain; linarith only [hv]
    linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg r),pow_le_pow_left₀ hr hw 2]
  rw [max_eq_left h] at a ⊢
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith only [a,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h)]

end
end Prophet58.Skew
