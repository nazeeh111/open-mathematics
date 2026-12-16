import Prophet58.MomentPoly

/-! Sum a full discounted boundary, keeping the exact ratio of
neighboring terms. The polynomial may have either sign between
the mesh points. -/
namespace Prophet58.Moment
noncomputable section
open Real Bulk Finset

variable {a b d e h s r v : ℝ} {k m : ℕ}

def flow (T : Chain d h r v (v-e*r)) (a b s : ℝ) (k m i : ℕ) :=
  v * edgeTerm a b s k m i*((i:ℝ)/m)*T.poly (((m:ℝ)-i)*d+d)

theorem next_exact (hm : 0 < (m:ℝ)) (mb : b=(m:ℝ)/(k+1+m:ℝ))
    (hde : d*e=1/(k+1+m:ℝ)) (hs : exp (-s)*(v+d*r)=v) (i : ℕ) :
    edgeTerm a b s k m i*((v+d*r)*(1-e*(((m:ℝ)-i)*d))) =
      v*edgeTerm a b s k m (i+1)*(((i:ℝ)+1)/m) := by
  have f : ((k:ℝ)+1+i)*b=(m:ℝ)*(1-e*(((m:ℝ)-i)*d)) := by
    rw [show e*(((m:ℝ)-i)*d)=((m:ℝ)-i)*(d*e) by ring,hde,mb]
    field_simp
    ring
  have g := advance a b s k m i
  rw [mul_assoc _ ((k:ℝ)+1+i) b,f] at g
  rw [← mul_div_assoc,eq_div_iff hm.ne']
  linear_combination -(v+d*r)*g + edgeTerm a b s k m (i+1)*((i:ℝ)+1)*hs

namespace Chain
variable (T : Chain d h r v (v-e*r))

theorem flow_step (ha : 0 < a) (hb : 0 < b) (hm : 0 < (m:ℝ))
    (mb : b=(m:ℝ)/(k+1+m:ℝ)) (hd : 0 ≤ d) (hh : 0 < h) (h₀ : d+e=h)
    (hde : d*e=1/(k+1+m:ℝ)) (hdh : (m:ℝ)*d*h=1)
    (hv : 1 ≤ v) (hr : 2 ≤ r) (hs : exp (-s)*(v+d*r)=v)
    {i : ℕ} (hi : i < m) :
    d*edgeTerm a b s k m i ≤ flow T a b s k m (i+1)-flow T a b s k m i := by
  let y := ((m:ℝ)-i)*d
  have y0 : 0 ≤ y := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le)) hd
  have j : 1-h*y=(i:ℝ)/m := by
    rw [eq_div_iff hm.ne']
    unfold y
    linear_combination ((i:ℝ)-m)*hdh
  have w : h*y ≤ 1 := sub_nonneg.mp (j.symm ▸ (by positivity : 0 ≤ (i:ℝ)/m))
  have n : 0 ≤ basis d y := by
    have u := basis_nn hd (m-i) (by omega)
    rw [Nat.cast_sub hi.le] at u
    exact u
  have g := T.step hd hh h₀ hv hr y0 w n
  rw [j] at g
  have t := mul_le_mul_of_nonneg_right g (show 0 ≤ edgeTerm a b s k m i by
    unfold edgeTerm;positivity)
  have u := next_exact (a := a) hm mb hde hs i
  rw [flow,flow,Nat.cast_succ,show ((m:ℝ)-(↑i+1))*d+d=y by unfold y;ring]
  have e1 := congrArg (fun x => x*T.poly y) u
  dsimp only at e1
  unfold y at *
  linarith only [t,e1]

theorem sum_bound (ha : 0 < a) (hb : 0 < b) (hm : 0 < (m:ℝ))
    (ka : a=(k+1:ℝ)/(k+1+m:ℝ)) (mb : b=(m:ℝ)/(k+1+m:ℝ))
    (hd : d=a*h) (hh : 0 < h) (h₀ : d+e=h)
    (hde : d*e=1/(k+1+m:ℝ)) (hdh : (m:ℝ)*d*h=1)
    (hv : 1 ≤ v) (hr : 2 ≤ r) (hs : exp (-s)*(v+d*r)=v) :
    h*edge a b s (k+1) m ≤ (v/T.t0)*peak (k+1) m a b := by
  have d0 : 0 ≤ d := hd.symm ▸ (mul_nonneg ha.le hh.le)
  have q := sum_le_sum (s := range m) (fun i hi =>
    T.flow_step ha hb hm mb d0 hh h₀ hde hdh hv hr hs (mem_range.mp hi))
  rw [sum_range_sub,← mul_sum,flow,flow,edge_last k m b s ka,div_self hm.ne',
    sub_self,zero_mul,zero_add,T.at_start,Nat.cast_zero,zero_div,mul_zero,zero_mul,sub_zero] at q
  rw [edge]
  conv_lhs at q => rw [hd]
  apply le_of_mul_le_mul_left _ ha
  rw [show v/T.t0=v*(1/T.t0) by ring]
  linarith only [q]

end Chain

theorem edge_decreases {s₁ s₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s₁ ≤ s₂) (k m : ℕ) :
    edge a b s₂ (k+1) m ≤ edge a b s₁ (k+1) m := by
  rw [edge,edge]
  refine sum_le_sum fun i hi => ?_
  have u : 0 ≤ (m:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hi).le)
  unfold edgeTerm
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hs) u)) (by positivity)

theorem simple (T : Chain d h r v (v-e*r))
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < (m:ℝ))
    (ka : a=(k+1:ℝ)/(k+1+m:ℝ)) (mb : b=(m:ℝ)/(k+1+m:ℝ))
    (hd : d=a*h) (hh : 0 < h) (h₀ : d+e=h)
    (hde : d*e=1/(k+1+m:ℝ)) (hdh : (m:ℝ)*d*h=1)
    (hv : 1 ≤ v) (hr : 2 ≤ r) (hs : exp (-s)*(v+d*r) ≤ v) :
    h*edge a b s (k+1) m ≤ (v/T.t0)*peak (k+1) m a b := by
  have d0 : 0 < d := by rw [hd];positivity
  have v0 : 0 < v := by linarith only [hv]
  have r0 : 0 < r := by linarith only [hr]
  let t := -log (v/(v+d*r))
  have g : exp (-t)*(v+d*r)=v := by
    rw [show -t=log (v/(v+d*r)) from neg_neg _,exp_log (by positivity)]
    field_simp
  have u : t ≤ s := by
    apply neg_le_neg_iff.mp
    apply exp_le_exp.mp
    exact le_of_mul_le_mul_right (hs.trans_eq g.symm) (by positivity)
  exact (mul_le_mul_of_nonneg_left (edge_decreases ha hb u k m) hh.le).trans
    (T.sum_bound ha hb hm ka mb hd hh h₀ hde hdh hv hr g)

end
end Prophet58.Moment
