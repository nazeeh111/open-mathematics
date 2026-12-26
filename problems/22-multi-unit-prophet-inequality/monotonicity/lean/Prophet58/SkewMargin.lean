import Prophet58.SkewWalk
import Prophet58.SkewInitial
import Prophet58.SkewPool
import Prophet58.SkewLoss
import Prophet58.SkewTerms

/-! The Gaussian comparison and the stopped moment concern the
same tree, calibrated at the exact infimum at the longer horizon. -/
namespace Prophet58.Skew
noncomputable section
open Real
variable {k m : ℕ} {h : ℝ}

theorem cost_bound (C : Calibration k m) (hh : 0 < h) (hu : h ≤ 1/25)
    (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ)) :
    let a := rate k m
    h*cost (m+2) C.t ≤ room a h := by
  let a := rate k m
  let s := a*(1-a)*h
  have hk : 0 < (k+1:ℝ) := by positivity
  have hm : 0 < (m+2:ℝ) := by positivity
  have e : (k+1:ℝ)+(m+2:ℝ)=k+m+3 := by ring
  have ka : a=(k+1:ℝ)/((k+1:ℝ)+(m+2:ℝ)) := by rw [e]; rfl
  have pa : 0 < a := (rate_bounds k m).1
  have ua : a < 1 := (rate_bounds k m).2
  obtain ⟨_,u,v,_⟩ := Bulk.unit_eq hk hm ka hs
  have q : 1/(m+2:ℝ)=a*h^2 := by
    rw [div_eq_iff hm.ne']
    linarith only [v]
  have z : ((k:ℝ)+m+3)*a=k+1 := by
    rw [← e,ka]
    field_simp
  have t : ((k:ℝ)+m+3)*h^2*(a*(1-a))=1 := by
    rw [e,eq_div_iff (by positivity)] at u
    linear_combination u
  obtain ⟨lo,_,la,ub⟩ := rates pa ua hh hu
  have mon := zero_le_one.trans lo
  obtain ⟨v,A,h₁,h₂⟩ := start m (a*multiplier a h) mon
  have base := covered.safe_at (pa.trans_le la) ub mon hm.le le_rfl h₁
  rw [q] at h₂
  have bound := root_cost pa (rate_bounds k m).2 hh hu base.pos h₂
  have turn := walk pa (rate_bounds k m).2 hh hu q (rfl : s=_) C.valid h₁
  rw [estimate,value,potential,Nat.cast_add,Nat.cast_ofNat,sub_self,mul_zero,
    Heat.call_zero,show Heat.slope (√v) 0=0 by simp [Heat.slope],mul_zero,add_zero] at turn
  exact turn.trans ((add_le_add le_rfl (pool C pa (rate_bounds k m).2 hh hu z t rfl)).trans bound)

theorem margin (grid : Moment.Jet.cover 8 0 0 2 = true)
    (C : Calibration k m) (hl : 25 ≤ Prophet58.scale k m) :
    59/10000*Prophet58.scale k m-144/1000 < deficit C.t - cost (m+2) C.t := by
  let D := Prophet58.scale k m
  have hd : 0 < D := (by norm_num : (0:ℝ)<25).trans_le hl
  have hh : 0 < 1/D := by positivity
  have hu : 1/D ≤ 1/25 := one_div_le_one_div_of_le (by norm_num) hl
  have b : D^2=(k+1:ℝ)*(m+2:ℝ)/(k+m+3:ℝ) := sq_sqrt (by positivity)
  have e : (k+1:ℝ)*(m+2:ℝ)*(1/D)^2=(k+1:ℝ)+(m+2:ℝ) := by
    rw [div_pow,b]
    field_simp
    ring
  have v := loss_bound grid C hh hu e
  have w := cost_bound C hh hu e
  change 1/D*cost (m+2) C.t ≤ room (rate k m) (1/D) at w
  unfold room at w
  apply lt_of_mul_lt_mul_left _ hh.le
  change 1/D*(59/10000*D-144/1000) < _
  have q : 1/D*D=1 := one_div_mul_cancel hd.ne'
  linarith only [v,w,q]

theorem explicit (grid : Moment.Jet.cover 8 0 0 2 = true)
    (hl : 25 ≤ Prophet58.scale k m) :
    (59/10000*Prophet58.scale k m-144/1000)/((m+2:ℝ)*(k+m+2:ℝ)) <
      val (k+1) (k+m+2) - val (k+1) (k+m+3) := by
  obtain ⟨C⟩ := calibration k m
  have v := margin grid C hl
  have u : 0 ≤ 59/10000*Prophet58.scale k m-144/1000 := by linarith only [hl]
  have e : (m+2:ℝ) ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    exact le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) m])
  have t := (div_le_div_of_nonneg_left u (by positivity) e).trans_lt
    (div_lt_div_of_pos_right v (by positivity))
  have r := lt_min (div_lt_div_of_pos_right v (by positivity : 0 < (m+2:ℝ)*(k+m+2:ℝ))) t
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right r _).trans_le
    (by rw [add_comm]; exact C.comparison))

theorem result (grid : Moment.Jet.cover 8 0 0 2 = true)
    {T : ℕ} (hk : 0 < k) (hn : k ≤ T) (h : large k T) :
    decrease k T < val k T-val k (T+1) := by
  obtain ⟨i,j,rfl,rfl,u⟩ := budgets hk hn h
  unfold decrease size
  push_cast
  rw [show (i:ℝ)+j+2+1-(i+1)=j+2 by ring,
    show (i:ℝ)+j+2+1=i+j+3 by ring]
  exact explicit grid u

end
end Prophet58.Skew
