import Prophet58.BulkWalk
import Prophet58.BulkPool
import Prophet58.BulkMoment

/-! Joining the two sides of the bound at the same calibrated tree. -/
namespace Prophet58.Bulk
noncomputable section
open Real

variable {k m : ℕ} {h : ℝ} {I : ℝ → ℝ}

theorem cost_bound (hc : Profile I) (C : Calibration k m) (hh : 0 < h) (hu : h ≤ 1/10000)
    (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ)) :
    h*cost (m+2) C.t ≤ 361/2500+73/5*h := by
  let a := Prophet58.rate k m
  have hk : 0 < (k+1:ℝ) := by positivity
  have hm : 0 < (m+2:ℝ) := by positivity
  have e : (k+1:ℝ)+(m+2:ℝ)=k+m+3 := by ring
  have ka : a=(k+1:ℝ)/((k+1:ℝ)+(m+2:ℝ)) := by rw [e]; rfl
  have pa : 0 < a := (rate_bounds k m).1
  have ua : a < 1 := (rate_bounds k m).2
  obtain ⟨_,u,v,_⟩ := unit_eq hk hm ka hs
  have q : 1/(m+2:ℝ)=a*h^2 := by
    rw [div_eq_iff hm.ne']
    linarith only [v]
  have z : ((k:ℝ)+m+3)*a=k+1 := by
    rw [← e,ka]
    field_simp
  have t : ((k:ℝ)+m+3)*h^2*(a*(1-a))=1 := by
    rw [e,eq_div_iff (by positivity)] at u
    linear_combination u
  have c := root_bound hc C pa.le hh q (size hk hm hh hu hs).1
  linarith only [pooled C pa ua hh z t,c]

theorem effective_margin (hc : Profile I) (C : Calibration k m) (large : 10000 ≤ Prophet58.scale k m) :
    71/10000*Prophet58.scale k m-73/5 < deficit C.t - cost (m+2) C.t := by
  let s := Prophet58.scale k m
  have hp : 0 < s := (by norm_num : (0:ℝ) < 10000).trans_le large
  have p : 0 < 1/s := by positivity
  have u : 1/s ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num) large
  have b : s^2=((k:ℝ)+1)*(m+2:ℝ)/((k:ℝ)+m+3) := sq_sqrt (by positivity)
  have e : (k+1:ℝ)*(m+2:ℝ)*(1/s)^2=(k+1:ℝ)+(m+2:ℝ) := by
    rw [div_pow,b]
    field_simp
    ring
  have v := deficit_bound C p u e
  have w := cost_bound hc C p u e
  apply lt_of_mul_lt_mul_left _ p.le
  change 1/s*(71/10000*s-73/5) < _
  have q : 1/s*s=1 := one_div_mul_cancel hp.ne'
  linarith only [v,w,q]

theorem margin (hc : Profile I) (C : Calibration k m) (large : 10000 ≤ Prophet58.scale k m) :
    Prophet58.scale k m / 200 < deficit C.t - cost (m+2) C.t := by
  linarith only [effective_margin hc C large,large]

theorem explicit (hc : Profile I) (large : 10000 ≤ Prophet58.scale k m) :
    (71/10000*Prophet58.scale k m-73/5)/((m+2:ℝ)*(k+m+2:ℝ)) <
      val (k+1) (k+m+2) - val (k+1) (k+m+3) := by
  obtain ⟨C⟩ := calibration k m
  have v := effective_margin hc C large
  have u : 0 ≤ 71/10000*Prophet58.scale k m-73/5 := by
    linarith only [large]
  have e : (m+2:ℝ) ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    exact le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) m])
  have t := (div_le_div_of_nonneg_left u (by positivity) e).trans_lt
    (div_lt_div_of_pos_right v (by positivity))
  have r := lt_min (div_lt_div_of_pos_right v (by positivity : 0 < (m+2:ℝ)*(k+m+2:ℝ))) t
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right r _).trans_le
    (by rw [add_comm]; exact C.comparison))

theorem compare (hc : Profile I) (large : 10000 ≤ Prophet58.scale k m) :
    5*requested (k+1) (k+m+2) < val (k+1) (k+m+2) - val (k+1) (k+m+3) := by
  refine lt_of_le_of_lt ?_ (explicit hc large)
  rw [normalize,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [large]) (by positivity)

end
end Prophet58.Bulk
