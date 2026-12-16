import Prophet58.MatchPoints

/-! Normalize both losses before making the comparison. In the
divisible case the cost of rejecting the next intermediate offer has
the same order as the leading term, so the decision at that node
is retained. -/
namespace Prophet58.Match.Point
noncomputable section
open Real

variable {k r d u : ℕ} (P : Point k r d u)

def short : Offer where
  q := P.S^2
  s := P.S
  h := P.z*P.S^2
  zero_pos := pow_pos P.spos 2
  inside := by rw [sq]; exact mul_lt_of_lt_one_right P.spos P.slt
  below := P.slt
  premium := mul_pos P.zpos (pow_pos P.spos _)

def other : Offer where
  q := P.Y
  s := P.X
  h := P.z*P.S^2
  zero_pos := P.ypos
  inside := P.yx
  below := P.cap
  premium := mul_pos P.zpos (pow_pos P.spos _)

def size := P.S^(r+1)*P.S

theorem size_pos : 0 < P.size := mul_pos (pow_pos P.spos _) P.spos

theorem short_bound : P.size*poly k r P.S ≤ P.short.loss k r := by
  have t : (k:ℝ)*(1+P.z*P.S) < P.z := P.price
  have a : (k:ℝ)*(P.short.q+P.short.h*P.short.s) ≤ P.short.h := by
    change (k:ℝ)*(P.S^2+P.z*P.S^2*P.S) ≤ P.z*P.S^2
    linarith only [mul_le_mul_of_nonneg_right t.le (sq_nonneg P.S)]
  rw [P.short.high_only a rfl k r le_rfl,factor]
  have e := mul_nonneg P.short.premium.le (mul_nonneg (pow_nonneg P.spos.le (r+1))
    (poly_range P.spos.le P.slt.le k r).1)
  change P.size*poly k r P.S ≤ (P.short.h+P.S)*(P.S^(r+1)*poly k r P.S)
  unfold size
  linarith only [e]

theorem scale : P.size = P.p^d*P.p^(u+1)*P.S := by
  rw [size,← P.relation,← pow_add,Nat.add_assoc]

theorem front (hi : d+u+1 ≤ (r+1)*(u+1)) :
    P.p^(u+1)=P.S*P.t^((r+1)*(u+1)-(d+u+1)) := by
  rw [p,S,← pow_mul,← pow_add,Nat.add_sub_of_le hi]

theorem back (lo : (r+1)*u < d+u+1) :
    P.S=P.p^u*P.t^(d+u+1-(r+1)*u) := by
  rw [p,S,← pow_mul,← pow_add,Nat.add_sub_of_le lo.le]

theorem main_power (hi : d+u+1 ≤ (r+1)*(u+1)) :
    P.X^d*P.Y^(u+1)=
      P.size*(P.w^(d+u+1)*P.t^((r+1)*(u+1)-(d+u+1))) := by
  have a : (P.p^2)^(u+1)=P.p^(u+1)*(P.S*P.t^((r+1)*(u+1)-(d+u+1))) := by
    rw [← P.front hi,← sq,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [X,Y,mul_pow,mul_pow,a,P.scale,
    show P.w^(d+u+1)=P.w^d*P.w^(u+1) by rw [Nat.add_assoc,pow_add]]
  ring

theorem extra_power (lo : (r+1)*u < d+u+1) :
    P.S^2*P.X^(d+1)=
      P.size*(P.w^(d+1)*P.t^(d+u+1-(r+1)*u)) := by
  have a : P.S^2=P.S*(P.p^u*P.t^(d+u+1-(r+1)*u)) := by rw [← P.back lo,sq]
  rw [a,X,mul_pow,P.scale,pow_succ P.p d,pow_succ P.p u]
  ring

theorem price_bound (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1)) :
    P.other.boundPlan k d u =
      P.size*leadingCost k u d P.w P.z
        (P.t^((r+1)*(u+1)-(d+u+1))) (P.t^(d+u+1-(r+1)*u)) := by
  rw [Offer.boundPlan]
  change coef k (d+u)*P.X^d*P.Y^(u+1)+P.z*P.S^2*coef k d*P.X^(d+1) = _
  rw [leadingCost]
  have e := congrArg (fun x => coef k (d+u)*x) (P.main_power hi)
  have f := congrArg (fun x => P.z*coef k d*x) (P.extra_power lo)
  dsimp only at e f
  linarith only [e,f]

theorem coincide (e : d+u+1=(r+1)*(u+1)) : P.p^(u+1)=P.S := by
  rw [p,S,← pow_mul,← e]

theorem fringe (e : d+u+1=(r+1)*(u+1)) (j : ℕ) :
    P.other.saving j u =
      P.S^2*(coef (j+1) u*P.w^(u+1)-P.z*(1+j*P.w*P.p)-
        coef j (u+1)*P.w^(u+2)*P.p^2) := by
  have a : (P.p^2)^(u+1)=P.S^2 := by
    rw [← pow_mul,Nat.mul_comm 2 _,pow_mul,P.coincide e]
  have b : (P.p^2)^(u+2)=P.S^2*P.p^2 := by rw [pow_succ _ (u+1),a]
  rw [Offer.saving]
  change coef (j+1) u*(P.w*P.p^2)^(u+1) - P.z*P.S^2*(1+j*(P.w*P.p))-
    coef j (u+1)*(P.w*P.p^2)^(u+2) = _
  rw [mul_pow,mul_pow,a,b]
  ring

theorem gain (e : d+u+1=(r+1)*(u+1)) (hk : 0 < k) (hd : 0 < d) :
    P.other.s^(d-1)*(P.other.s-P.other.q)*P.other.saving (k-1) u =
      P.size*correction k u d P.w P.z P.p := by
  have a : P.other.s^(d-1)*(P.other.s-P.other.q)=P.w^d*P.p^d*(1-P.p) := by
    change (P.w*P.p)^(d-1)*(P.w*P.p-P.w*P.p^2) = _
    rw [show P.w*P.p-P.w*P.p^2=P.w*P.p*(1-P.p) by ring,
      ← mul_assoc,← pow_succ,Nat.sub_add_cancel hd,mul_pow]
  rw [a,P.fringe e,Nat.sub_add_cancel hk,correction,P.scale,P.coincide e]
  ring

theorem comparison (hk : 0 < k) (hd : 0 < d)
    (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1)) :
    P.other.loss k (d+u) ≤ P.size*trial k r d u P.z P.w P.t := by
  rw [trial,mul_sub,← P.price_bound lo hi]
  by_cases e : d+u+1=(r+1)*(u+1)
  · rw [if_pos e,show P.t^(r+1)=P.p by rfl,← P.gain e hk hd]
    have a := P.other.improved (k-1) (d-1) u
    rw [Nat.sub_add_cancel hk,Nat.sub_add_cancel hd] at a
    exact a.trans (sub_le_sub (P.other.plan_le _ _ _) le_rfl)
  rw [if_neg e,mul_zero,sub_zero]
  exact (P.other.baseline _ _ _).trans (P.other.plan_le _ _ _)

theorem strict (hk : 0 < k) (hd : 0 < d)
    (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1)) :
    P.short.value (k+r) k < P.other.value (k+(d+u)) k := by
  have a := (P.comparison hk hd lo hi).trans_lt
    ((mul_lt_mul_of_pos_left P.cut P.size_pos).trans_le P.short_bound)
  unfold Offer.loss at a
  rw [show P.short.h = P.other.h by rfl] at a
  linarith only [a]

end
end Prophet58.Match.Point
