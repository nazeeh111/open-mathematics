import Prophet58.MatchControl

/-! An explicit policy for the longer horizon. It normally switches
to taking positives at a fixed remaining rejection budget. One
additional decision is retained on an initial run of low offers. -/
namespace Prophet58.Match.Offer
noncomputable section
open Real
variable (F : Offer)

/-- At a state with d+m rejections, reserve m of them for zeros. -/
def plan (j d m : ℕ) :=
  coef j (d+m)*F.s^d*F.q^(m+1)+F.h*miss j d F.s

theorem plan_zero (j m : ℕ) :
    F.plan j 0 m = coef j m*F.q^(m+1)+F.h*j*F.s := by
  rw [plan,zero_add,pow_zero,mul_one,full]
  ring

theorem plan_step (j d m : ℕ) :
    (1-F.s)*F.plan j (d+1) m+F.s*F.plan (j+1) d m ≤ F.plan (j+1) (d+1) m := by
  have a : 0 ≤ coef j (d+1+m) := by unfold coef;positivity
  have u := mul_nonneg (mul_nonneg (mul_nonneg F.pos.le a)
    (pow_nonneg F.pos.le (d+1))) (pow_nonneg F.zero_pos.le (m+1))
  rw [plan,plan,plan,show d+1+m=d+m+1 by omega,coef_step,more]
  rw [show d+1+m=d+m+1 by omega] at u
  rw [pow_succ F.s d] at u ⊢
  linarith only [u]

theorem baseline (j d m : ℕ) : F.loss j (d+m) ≤ F.plan j d m := by
  induction j generalizing d with
  | zero => simp [loss_zero,plan,coef_zero,nil]
  | succ j hj =>
    induction d with
    | zero =>
      rw [zero_add,plan_zero]
      exact F.positives_bound _ _
    | succ d hd =>
      have a := mul_le_mul_of_nonneg_left (hj (d+1)) F.high_pos.le
      have e := mul_le_mul_of_nonneg_left hd F.pos.le
      refine le_trans ?_ (F.plan_step j d m)
      refine le_trans ?_ (add_le_add a e)
      rw [show d+1+m=d+m+1 by omega]
      exact F.reject j (d+m)

/-- The savings term need not be positive for the estimate to hold. -/
def saving (j m : ℕ) :=
  coef (j+1) m*F.q^(m+1) - F.h*(1+j*F.s)-coef j (m+1)*F.q^(m+2)

theorem branch (j m : ℕ) :
    F.loss (j+1) (1+m) ≤ F.plan (j+1) 1 m-(F.s-F.q)*F.saving j m := by
  have u : F.loss j (1+m) ≤ F.plan j 1 m := F.baseline _ _ _
  have a := mul_le_mul_of_nonneg_left u F.high_pos.le
  have b := mul_le_mul_of_nonneg_left (F.positives_bound (j+1) m) F.zero_pos.le
  have c := mul_le_mul_of_nonneg_left (F.positives_bound j (m+1)) F.mid_pos.le
  have v := F.accept j m
  have p := F.plan_step j 0 m
  rw [plan_zero] at p
  rw [show 1+m=m+1 by omega] at a ⊢
  have z := mul_nonneg F.mid_pos.le
    (mul_nonneg (mul_nonneg F.premium.le (Nat.cast_nonneg (j+1))) F.pos.le)
  unfold saving
  linarith only [a,b,c,v,p,z]

theorem improved (j d m : ℕ) :
    F.loss (j+1) (d+1+m) ≤
      F.plan (j+1) (d+1) m - F.s^d*(F.s-F.q)*F.saving j m := by
  induction d with
  | zero =>
    rw [pow_zero,one_mul]
    exact F.branch j m
  | succ d hd =>
    have g := mul_le_mul_of_nonneg_left (F.baseline j (d+1+1) m) F.high_pos.le
    have w := mul_le_mul_of_nonneg_left hd F.pos.le
    have t := F.plan_step j (d+1) m
    have r := F.reject j (d+1+m)
    rw [show d+1+1+m=d+1+m+1 by omega] at g ⊢
    rw [pow_succ F.s d]
    linarith only [g,w,t,r]

def boundPlan (j d m : ℕ) :=
  coef j (d+m)*F.s^d*F.q^(m+1)+F.h*coef j d*F.s^(d+1)

theorem plan_le (j d m : ℕ) : F.plan j d m ≤ F.boundPlan j d m := by
  rw [plan,boundPlan,mul_assoc F.h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (upper F.pos.le F.below.le j d) F.premium.le)

end
end Prophet58.Match.Offer
