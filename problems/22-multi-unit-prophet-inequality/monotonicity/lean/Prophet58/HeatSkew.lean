import Prophet58.BulkNormal

/-! The cubic term is bounded jointly in the conditional success
probability and the normalized jump, before applying absolute values. -/
namespace Prophet58.Heat
noncomputable section
variable {p a g u : ℝ}

theorem cube_sign (hu : 0 ≤ u) (hu' : u ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hw : 0 ≤ a) (hw' : a ≤ 1) :
    u*g*(1-2*(a*u)+3*a*(1-g)) ≤ 1 := by
  have z := mul_nonneg hu hg
  have w := mul_le_one₀ hu' hg hg'
  have b : 5*(u*g) ≤ 3*g+2*u := by
    linarith only [mul_le_of_le_one_left hg hu',mul_le_of_le_one_right hu hg']
  have d : 4*(u*g)-5*(u*g)^2 ≤ 1 := by linarith only [sq_nonneg (5*(u*g)-2)]
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg hw z),
    mul_le_mul_of_nonneg_left d hw,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hw')]

theorem skew (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) :
    |p*g*(2*p-1-3*a*(1-g))| ≤ max p a := by
  let w := max p a
  have pw : p ≤ w := le_max_left _ _
  have aw : a ≤ w := le_max_right _ _
  have hw := hp.trans_le pw
  have wh : w ≤ 1 := max_le hp' ha'
  rw [abs_le]
  constructor
  · have d := cube_sign (div_nonneg hp.le hw.le) ((div_le_one hw).mpr pw) hg hg' hw.le wh
    rw [mul_div_cancel₀ _ hw.ne'] at d
    have t := mul_le_mul_of_nonneg_left d hw.le
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hw.ne',mul_one] at t
    change -w ≤ _
    linarith only [t,mul_le_mul_of_nonneg_left aw
      (mul_nonneg (mul_nonneg hp.le hg) (sub_nonneg.mpr hg'))]
  · refine le_trans ?_ ((mul_le_of_le_one_right hp.le hg').trans pw)
    refine mul_le_of_le_one_right (mul_nonneg hp.le hg) ?_
    linarith only [hp',mul_nonneg ha (sub_nonneg.mpr hg')]

end
end Prophet58.Heat
