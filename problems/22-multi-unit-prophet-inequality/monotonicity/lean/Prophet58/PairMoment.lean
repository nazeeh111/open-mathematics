import Prophet58.PairLog
import Prophet58.Calibrated

/-!
An explicit deficit at the longer two-choice horizon.
The index of the longer rejection budget is M, and x=1/M.
-/

namespace Prophet58.Pair
noncomputable section
open Real

variable {M : ℕ} {x a b z : ℝ}

theorem pair_success (hx : 0 < x) (he : (M:ℝ)*x = 1)
    (hab : a=2*x*b) (hz : z*R x=b)
    (s : ℝ) (hg : exp (-s)=z) :
    edge a b s 2 M = b^(M+2)*(64/81*( ((R x)^M)⁻¹ - 1+9/4)) := by
  have hr : 0 < R x := by unfold R; positivity
  have zpos := exp_pos (-s)
  rw [hg] at zpos
  have d : z-b=-(9*x/4)*z := by unfold R at hz;linarith only [hz]
  have f : (M:ℝ)*(b-z)=9/4*z := by rw [← neg_sub,d]; linear_combination 9/4*z * he
  have w : z^M=b^M*((R x)^M)⁻¹ := by
    rw [← div_eq_mul_inv,← div_pow,← (eq_div_iff hr.ne').mpr hz]
  have g := Second.geom_two a b s M
  rw [hg,pow_add z M 2,pow_succ b M] at g
  have r : z^M*z^2-((M:ℝ)+1)*z^2*b^M+M*z*(b^M*b) =
      z^2*b^M*(((R x)^M)⁻¹-1+9/4) := by
    rw [w]
    linear_combination z*b^M * f
  rw [r,d,hab] at g
  apply mul_left_cancel₀ (show (-(9*x/4)*z)^2 ≠ 0 from pow_ne_zero _
    (mul_ne_zero (neg_ne_zero.mpr (by positivity)) zpos.ne'))
  rw [pow_add b M 2,hab,g]
  ring

theorem pair_moment (hx : 0 < x) (he : (M:ℝ)*x = 1)
    (ha : 0 < a) (ha' : a < 1) (hab : a=2*x*(1-a)) :
    stoppedMoment a (price x) (forcePrice a (log 5)) 2 M =
      (1-a)^(M+2)*poly x ((R x)^M)⁻¹ := by
  let b := 1-a
  have hb : 0 < b := sub_pos.mpr ha'
  have h : b*B x=1 := by unfold b B; linarith only [hab]
  have p : 0 < B x := by unfold B; positivity
  have q : 0 < R x := by unfold R; positivity
  have t : a*(B x/(2*x))=1 := by
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    change a = 2*x*b at hab
    rw [hab,mul_assoc,h]
    ring
  have s : exp (-(a*price x))=b/R x := by
    rw [price,← mul_assoc,t,one_mul,← log_mul p.ne' q.ne',
      Second.quarter (mul_pos p q),div_eq_div_iff (mul_pos p q).ne' q.ne']
    rw [← mul_assoc b,h]
  have u : exp (-forcePrice a (log 5))=b*(2*x+1/5) := by
    rw [Second.discount ha ha',Second.quarter (by norm_num)]
    unfold b
    linarith only [hab]
  have v : (M:ℝ)*a=2*b := by
    change a = 2*x*b at hab
    rw [hab]
    linear_combination 2*b*he
  rw [stoppedMoment,pair_success hx he hab (div_mul_cancel₀ b q.ne') _ s,
    Second.twos,u,v,poly,pow_add (1-a) M 2]
  unfold b
  ring

theorem moment_test (hx : 0 < x) (hu : x ≤ 1/254) (he : (M:ℝ)*x = 1)
    (ha : 0 < a) (ha' : a < 1) (hab : a=2*x*(1-a)) :
    stoppedMoment a (price x) (forcePrice a (log 5)) 2 M <
      exp (-(46/100)-(price x+log 5-46/100/2)*(319/1000)) := by
  have hb : 0 < 1-a := by linarith
  have h : (1-a)*B x=1 := by unfold B; linarith only [hab]
  have t : log (1-a)+log (B x)=0 := by
    rw [← log_mul hb.ne' (by unfold B; positivity),h,log_one]
  have r : (1-a)^(M+2) = exp ((M+2:ℝ)*log (1-a)) := by
    rw [show (M:ℝ)+2=↑(M+2:ℕ) by push_cast; rfl,exp_nat_mul,exp_log hb]
  rw [pair_moment hx he ha ha' hab,r]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (poly_le hx hu he) (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  linarith only [main_log hx hu he,congrArg (fun u => (M+2:ℝ)*u) t,
    (price_bounds hx hu).2,Third.ln5,hu]

theorem loss (m : ℕ) (hm : 252 ≤ m) :
    319/1000 < (2:ℝ)*(1-val 2 (1+m+3)) := by
  let x := 1/((m:ℝ)+2)
  have h : 254 ≤ (m:ℝ)+2 := by
    linarith only [show (252:ℝ) ≤ m by exact_mod_cast hm]
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1/254 := one_div_le_one_div_of_le (by norm_num) h
  have he : (↑(m+2:ℕ):ℝ)*x=1 := by unfold x; push_cast; field_simp
  obtain ⟨ha,ha'⟩ := rate_bounds 1 m
  have hab : rate 1 m=2*x*(1-rate 1 m) := by
    unfold x rate
    push_cast
    field_simp
    ring
  obtain ⟨C⟩ := calibration 1 m
  have hH : info 1 m ≤ 46/100 := by
    have u := Beta.fourth 1 m
    norm_num at u
    exact u.trans (ceiling h)
  have l : 1 < log 5 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
  have s : 0 < price x+log 5-46/100/(↑(1:ℕ)+1:ℝ) := by
    norm_num
    linarith only [l,(price_bounds hx hu).1]
  have u := moment_test hx hu he ha ha' hab
  have v := deficit_test C.allocated C.valid C.fit C.pool hH (z := 319/1000)
    (by norm_num) s (by norm_num at u ⊢;exact u)
  norm_num at v ⊢
  exact v

end
end Prophet58.Pair
