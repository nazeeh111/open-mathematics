import Prophet58.SkewDensity

/-! A quantitative lower bound on the gap between the Gaussian call
and its terminal obstacle. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal Real Set

theorem reflected (t : ℝ) : point (-t) = 1-point t := by
  let f := fun u => point (-u)+point u
  have d (u : ℝ) : HasDerivAt f 0 u := by
    have h : height (-u) = height u := by rw [height,height,neg_sq]
    convert ((point_deriv (-u)).comp u (hasDerivAt_id' u).neg).add (point_deriv u) using 1
    rw [h]
    ring
  have c : f 0 = 1 := by norm_num [f,point]
  have a {x y : ℝ} (e : x ≤ y) : f x = f y :=
    (Bulk.Normal.order d e (fun _ _ => le_rfl)).antisymm
      (neg_le_neg_iff.mp (Bulk.Normal.order (f:=fun u => -f u) (g:=fun _ => -0) (fun u => (d u).neg) e
        (fun _ _ => by norm_num)))
  have v := (le_total 0 t).elim (fun u => (a u).symm) (fun u => a u)
  rw [c] at v
  change point (-t)+point t=1 at v
  exact eq_sub_of_add_eq v

def cushion (t : ℝ) := point t+height t/t-height t/27

theorem at_three : 1 ≤ cushion 3 := by
  have h : exp ((3:ℝ)^2/2) ≤ 901/10 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [sq,← exp_add,show 3^2/2+(3:ℝ)^2/2=(9:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 9).trans (by norm_num)
  have a : 2/5*(1/(901/10)) ≤ height 3 := by
    rw [height,exp_neg,← one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (exp_pos _) h) (by norm_num)
  have l := remainder_mono 12 (show (0:ℝ) ≤ 3 by norm_num)
  rw [show remainder 12 0=1/2 by norm_num [remainder,point,poly],remainder] at l
  have b : (11246:ℝ)/100 ≤ poly 12 3 := by norm_num [poly,den]
  unfold cushion
  linarith only [a,l,mul_le_mul_of_nonneg_left b (height_pos 3).le]

theorem cushion_d {t : ℝ} (ht : 0 < t) :
    HasDerivAt cushion ((t^3-27)*height t/(27*t^2)) t := by
  have h := height_deriv t
  convert ((point_deriv t).add (h.div (hasDerivAt_id' t) ht.ne')).sub
    (h.div_const 27) using 1
  field_simp
  ring

theorem cushion_bound {t : ℝ} (ht : 0 < t) : 1 ≤ cushion t := by
  refine at_three.trans ?_
  rcases le_total 3 t with h|h
  · have m : MonotoneOn cushion (Icc 3 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun s hs => (cushion_d (by linarith [hs.1] : 0 < s)).continuousAt.continuousWithinAt
      · exact fun s hs => (cushion_d (by linarith [(interior_subset hs).1] : 0 < s)).differentiableAt.differentiableWithinAt
      intro s hs
      have z := (interior_subset hs).1
      rw [(cushion_d (by linarith only [z] : 0 < s)).deriv]
      have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) z 3
      exact div_nonneg (mul_nonneg (by linarith only [p]) (height_pos s).le) (by positivity)
    exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have m : AntitoneOn cushion (Icc t 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (cushion_d (ht.trans_le hs.1)).continuousAt.continuousWithinAt
    · exact fun s hs => (cushion_d (ht.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt
    intro s hs
    have z := interior_subset hs
    rw [(cushion_d (ht.trans_le z.1)).deriv]
    have p := pow_le_pow_left₀ (ht.le.trans z.1) z.2 3
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [p]) (height_pos s).le) (by positivity)
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem obstacle_pos {t : ℝ} (ht : 0 < t) :
    t+t*height t/27 ≤ t*point t+height t := by
  have h := mul_le_mul_of_nonneg_left (cushion_bound ht) ht.le
  rw [cushion,mul_sub,mul_add,mul_div_cancel₀ _ ht.ne'] at h
  linarith only [h]

theorem obstacle (t : ℝ) :
    max 0 t + |t| * height t/27 ≤ t*point t+height t := by
  rcases lt_trichotomy 0 t with a|a|a
  · rw [max_eq_right a.le,abs_of_pos a]
    exact obstacle_pos a
  · rw [← a]
    simpa using (height_pos 0).le
  have n := obstacle_pos (neg_pos.mpr a)
  rw [reflected,show height (-t)=height t by rw [height,height,neg_sq]] at n
  rw [max_eq_left a.le,abs_of_neg a]
  linarith only [n]

end
end Prophet58.Skew
