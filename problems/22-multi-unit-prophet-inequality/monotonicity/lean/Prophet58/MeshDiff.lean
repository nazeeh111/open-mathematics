import Prophet58.MeshOrbit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Derivatives and comparison in the scalar one-choice recursion. -/
namespace Prophet58.Mesh
noncomputable section
open Real Set Filter Topology

def power (s y : ℝ) := y^(1/(1-s))
def multiplier (s y : ℝ) := y^(s/(1-s))
def speed (a z : ℝ) := z*(log z-1)-a

variable {a b s t x y z h : ℝ}

theorem mul_eq (hs : s < 1) (hy : 0 < y) :
    multiplier s y = power s y / y := by
  have q := sub_pos.mpr hs
  rw [multiplier,power,show s/(1-s)=1/(1-s)-1 by field_simp,rpow_sub_one hy.ne']

theorem power_le (hs : s < 1) (h : 0 < x) (u : x ≤ 1) : power s x ≤ 1 :=
  rpow_le_one h.le u (one_div_pos.mpr (sub_pos.mpr hs)).le

theorem mult_le (hp : 0 ≤ s) (hs : s < 1) (h : 0 < x) (u : x ≤ 1) :
    multiplier s x ≤ 1 :=
  rpow_le_one h.le u (div_nonneg hp (sub_nonneg.mpr hs.le))

theorem derivative (a : ℝ) {u v : ℝ → ℝ} {l r : ℝ}
    (hu : HasDerivAt u l t) (hv : HasDerivAt v r t) (hs : u t < 1) (hp : 0 < v t) :
    HasDerivAt (fun x => update a (u x) (v x))
      (multiplier (u t) (v t) * r + l * speed a (power (u t) (v t))) t := by
  have w := hasDerivAt_step (a := a) hu hv hs hp
  rw [mul_eq hs hp,div_mul_eq_mul_div]
  apply w.congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  exact update_at hx.le a _

theorem exchange (hs : s < 1) (hy : 0 < y) (a z : ℝ) :
    multiplier s y*speed a z-speed a (power s y) =
      multiplier s y*balanceSlope a s y z := by
  have h := (sub_pos.mpr hs).ne'
  have p : 0 < multiplier s y := rpow_pos_of_pos hy _
  have e : multiplier s y*y = power s y := by
    rw [mul_eq hs hy,div_mul_cancel₀ _ hy.ne']
  have g : multiplier s y*y^(-s/(1-s)) = 1 := by
    rw [neg_div,rpow_neg hy.le]
    exact mul_inv_cancel₀ p.ne'
  have d : log (power s y) = log y/(1-s) := by
    rw [power,log_rpow hy]
    field_simp
  unfold speed balanceSlope
  rw [d,← e]
  linear_combination -a*g

theorem speed_gain (ha : 0 ≤ a) (hh : 0 ≤ h) (hl : h ≤ s) (hs : s < 1)
    (hz : 0 < z) (hu : z ≤ 1) (hy : 0 < y) (ht : y ≤ 1) (he : y=(1-h)*z-h*a) :
    multiplier s y * (2*a*h^2/(1-s)) ≤
      multiplier s y * speed a z - speed a (power s y) := by
  rw [exchange hs hy]
  apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos hy _).le
  have p := balanceSlope_lower ha hh hl hs hz hu (he ▸ hy)
  rw [← he] at p
  have u := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (log_nonpos hy.le ht)
  rw [div_le_iff₀ (sub_pos.mpr hs)]
  linarith only [p,mul_le_mul_of_nonneg_left
    (show 2*h^2 ≤ (h-s)*log y+h*s+h^2 by nlinarith only [u,mul_le_mul_of_nonneg_left hl hh]) ha]

theorem contraction (a : ℝ) (hh : 0 ≤ h) (hs : h < 1)
    (hy : 0 < y) (he : y ≤ x) (hu : x ≤ 1) :
    update a h x-update a h y ≤ x-y := by
  rcases he.eq_or_lt with e|e
  · rw [e,sub_self,sub_self]
  let f (t : ℝ) := update a h t
  have d (t : ℝ) (ht : t ∈ Icc y x) : HasDerivAt f (multiplier h t) t := by
    simpa only [f,mul_one,zero_mul,add_zero] using
      derivative a (hasDerivAt_const t h) (hasDerivAt_id' t) hs (hy.trans_le ht.1)
  have c : ContinuousOn f (Icc y x) := fun t ht => (d t ht).continuousAt.continuousWithinAt
  obtain ⟨r,hr,w⟩ := exists_hasDerivAt_eq_slope f (multiplier h) e c
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  have l := mult_le hh hs (hy.trans hr.1) (hr.2.le.trans hu)
  rw [w,div_le_iff₀ (sub_pos.mpr e),one_mul] at l
  exact l

end
end Prophet58.Mesh
