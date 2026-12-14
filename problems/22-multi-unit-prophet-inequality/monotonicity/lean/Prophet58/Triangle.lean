import Prophet58.Spline
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Algebraic triangular averaging. For a squared positive part the second
divided difference is the distribution function of the triangular kernel.
This avoids differentiating at any of the knots of a piecewise quadratic. -/

namespace Prophet58
noncomputable section

def tri (u v x : ℝ) :=
  if x < 0 then 0 else if u ≤ x then 1 else if x < v then
    x^2/(u*v) else 1 - (u-x)^2/(u*(u-v))

variable {u v r s x : ℝ}

theorem tri_one (hv : 0 ≤ v) (hu : v ≤ u) (x : ℝ) : tri u v x ≤ 1 := by
  unfold tri
  split
  · exact zero_le_one
  split
  · exact le_rfl
  next h =>
    have hx := lt_of_not_ge h
    have h0 : 0 ≤ x := by linarith
    split
    next h1 =>
      have h2 := h0.trans_lt h1
      rw [div_le_one (mul_pos (h2.trans_le hu) h2)]
      rw [pow_two]
      exact mul_le_mul hx.le h1.le h0 (hv.trans hu)
    · exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg (hv.trans hu) (sub_nonneg.mpr hu)))

theorem ratio_up {c : ℝ} (hc : c ≤ x) (hx : x < u) (hr : u ≤ r) :
    (u-x)/(u-c) ≤ (r-x)/(r-c) := by
  have pos := hc.trans_lt hx
  rw [div_le_div_iff₀ (sub_pos.mpr pos) (sub_pos.mpr (pos.trans_le hr))]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hc)]

theorem tri_first (hv : 0 ≤ v) (hu : v ≤ u) (hr : u ≤ r) (x : ℝ) :
    tri r v x ≤ tri u v x := by
  by_cases hx : x < 0
  · simp [tri,hx]
  have h0 := le_of_not_gt hx
  by_cases h : u ≤ x
  · rw [show tri u v x = 1 by simp [tri,hx,h]]
    exact tri_one hv (hu.trans hr) x
  have hxu := lt_of_not_ge h
  have hxr := hxu.trans_le hr
  simp only [tri, if_neg hx, if_neg h, if_neg (not_le.mpr hxr)]
  by_cases xlt : x < v
  · rw [if_pos xlt,if_pos xlt]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (h0.trans_lt hxu) (h0.trans_lt xlt))
      (mul_le_mul_of_nonneg_right hr hv)
  rw [if_neg xlt,if_neg xlt]
  apply sub_le_sub_left
  have h1 := ratio_up h0 hxu hr
  simp only [sub_zero] at h1
  have hvx := le_of_not_gt xlt
  have h2 := ratio_up hvx hxu hr
  rw [pow_two,pow_two,← div_mul_div_comm,← div_mul_div_comm]
  exact mul_le_mul h1 h2 (div_nonneg (sub_nonneg.mpr hxu.le) (sub_nonneg.mpr hu))
    (div_nonneg (sub_nonneg.mpr hxr.le) (h0.trans hxr.le))

theorem tri_second (hs : v ≤ s) (x : ℝ) :
    tri u s x ≤ tri u v x := by
  by_cases hx : x < 0
  · simp [tri,hx]
  have h0 := le_of_not_gt hx
  by_cases h : u ≤ x
  · simp [tri,hx,h]
  have hxu := lt_of_not_ge h
  have hu0 := h0.trans_lt hxu
  simp only [tri,if_neg hx,if_neg h]
  by_cases xlt : x < v
  · rw [if_pos xlt,if_pos (xlt.trans_le hs)]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
       (mul_pos hu0 (h0.trans_lt xlt)) (mul_le_mul_of_nonneg_left hs hu0.le)
  have hvx := le_of_not_gt xlt
  rw [if_neg xlt]
  by_cases hxs : x < s
  · rw [if_pos hxs]
    have hx1 : x^2/(u*s) ≤ x/u := by
      rw [div_le_div_iff₀ (mul_pos hu0 (h0.trans_lt hxs)) hu0]
      linarith only [mul_le_mul_of_nonneg_left hxs.le (mul_nonneg h0 hu0.le)]
    refine hx1.trans ?_
    have sub : (u-x)^2/(u*(u-v)) ≤ (u-x)/u := by
      rw [div_le_div_iff₀ (mul_pos hu0 (sub_pos.mpr (hvx.trans_lt hxu))) hu0]
      linarith only [mul_le_mul_of_nonneg_left hvx
        (mul_nonneg hu0.le (sub_nonneg.mpr hxu.le))]
    have t : (u-x)/u = 1 - x/u := by rw [sub_div,div_self hu0.ne']
    linarith only [t,sub]
  rw [if_neg hxs]
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos hu0 (sub_pos.mpr ((le_of_not_gt hxs).trans_lt hxu)))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hs u) hu0.le)

theorem tri_mono (hv : 0 ≤ v) (hu : v ≤ u) (hr : u ≤ r)
    (hs : v ≤ s) (_hsr : s ≤ r) (x : ℝ) :
    tri r s x ≤ tri u v x :=
  (tri_second hs x).trans (tri_first hv hu hr x)

def hinge (k x : ℝ) := (max (x-k) 0)^2

theorem hinge_tri (k x : ℝ) (hv : 0 < v) (hu : v < u) :
    dd (hinge k) x u v = tri u v (x-k) := by
  have hpos := hv.trans hu
  have hdist := sub_pos.mpr hu
  unfold dd hinge tri
  rw [show x-u-k = x-k-u by ring, show x-v-k = x-k-v by ring]
  generalize x-k = y
  by_cases h : y < 0
  · rw [if_pos h, max_eq_right h.le, max_eq_right (show y-u ≤ 0 by linarith),
      max_eq_right (show y-v ≤ 0 by linarith)]
    simp
  rw [if_neg h,max_eq_left (le_of_not_gt h)]
  by_cases hy : u ≤ y
  · rw [if_pos hy,max_eq_left (sub_nonneg.mpr hy),max_eq_left (sub_nonneg.mpr (hu.le.trans hy))]
    field_simp
    ring
  rw [if_neg hy,max_eq_right (sub_nonpos.mpr (lt_of_not_ge hy).le)]
  by_cases yv : y < v
  · rw [if_pos yv,max_eq_right (sub_nonpos.mpr yv.le)]
    simp only [zero_pow (by decide : 2≠0), mul_zero, sub_zero, add_zero]
    field_simp
    ring
  rw [if_neg yv,max_eq_left (sub_nonneg.mpr (le_of_not_gt yv))]
  field_simp
  ring

/-- A finite signed decomposition with independent rounding of the large
and small offsets. A zero smaller pair uses the right-continuous step. -/
theorem jordan {ι : Type*} (I : Finset ι) (δ knot : ι → ℝ)
    {u₀ v₀ u₁ v₁ : ℝ} (hv : 0 < v) (hu : v < u)
    (h0 : 0 ≤ v₀) (h0' : v₀ ≤ u₀) (h1 : v₁ ≤ u₁)
    (hv0 : v₀ ≤ v) (hv1 : v ≤ v₁) (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) (x : ℝ) :
    ∑ i ∈ I, δ i * dd (hinge (knot i)) x u v ≤
      ∑ i ∈ I, if 0 ≤ δ i then δ i * tri u₀ v₀ (x-knot i)
          else δ i * tri u₁ v₁ (x-knot i) := by
  apply Finset.sum_le_sum
  intro i _
  rw [hinge_tri _ _ hv hu]
  split
  next h => exact mul_le_mul_of_nonneg_left (tri_mono h0 h0' hu0 hv0 hu.le _) h
  next h =>
    exact mul_le_mul_of_nonpos_left (tri_mono hv.le hu.le hu1 hv1 h1 _) (lt_of_not_ge h).le

theorem dd_hinges {ι : Type*} (I : Finset ι) (δ knot : ι → ℝ) (a b x u v : ℝ) :
    dd (fun y => a+b*y + ∑ i ∈ I, δ i * hinge (knot i) y) x u v =
    ∑ i ∈ I, δ i * dd (hinge (knot i)) x u v := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [dd,Finset.sum_empty]
    rw [show (u-v)*(a+b*x+0)+v*(a+b*(x-u)+0)-u*(a+b*(x-v)+0) = 0 by ring]
    exact zero_div _
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    unfold dd
    ring

/-- Upper bound directly on the change of a quadratic spline written as
a sum of squared positive parts with affine remainder. -/
theorem curvature_bound {ι : Type*} (I : Finset ι) (δ knot : ι → ℝ) (a b x : ℝ)
    {g G h p u₀ v₀ u₁ v₁ : ℝ}
    (cv : ConvexOn ℝ Set.univ (fun y => a+b*y + ∑ i ∈ I, δ i * hinge (knot i) y))
    (hg : 0 ≤ g) (hgG : g ≤ G) (hp : 0 < p) (hp' : p < 1) (hh : 0 < h)
    (h0 : 0 ≤ v₀) (h0' : v₀ ≤ u₀) (h1 : v₁ ≤ u₁)
    (hv0 : v₀ ≤ p*(h*G)) (hv1 : p*(h*G) ≤ v₁)
    (hu0 : u₀ ≤ h*G) (hu1 : h*G ≤ u₁) :
    Q (fun y => a+b*y + ∑ i ∈ I, δ i * hinge (knot i) y) x h p g ≤
      G^2 * ∑ i ∈ I, if 0 ≤ δ i then δ i * tri u₀ v₀ (x-knot i)
          else δ i * tri u₁ v₁ (x-knot i) := by
  apply (Q_grow cv x hp.le hp' hh.le hg hgG).trans
  rcases (hg.trans hgG).eq_or_lt with eq | pos
  · rw [← eq]
    simp only [Q, mul_zero,sub_zero, mix]
    ring_nf
    exact le_rfl
  rw [triangular _ _ hp hp' hh pos,dd_hinges]
  have hpos := mul_pos hh pos
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg G)
  exact jordan I δ knot (mul_pos hp hpos) (mul_lt_of_lt_one_left hpos hp')
    h0 h0' h1 hv0 hv1 hu0 hu1 x


end
end Prophet58
