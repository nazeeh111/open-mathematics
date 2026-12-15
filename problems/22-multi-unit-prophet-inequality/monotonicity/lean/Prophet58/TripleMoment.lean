import Prophet58.TripleLog
import Prophet58.ThirdMoment
import Prophet58.Calibrated

/-! The stopped exponential moment for three choices. -/
namespace Prophet58.Triple
noncomputable section
open Real

variable {M : ℕ} {x a b z : ℝ}

theorem success (hx : 0 < x) (he : (M:ℝ)*x = 1)
    (hab : a=3*x*b) (hz : z*R x=b)
    (s : ℝ) (hg : exp (-s)=z) :
    edge a b s 3 M = b^(M+3)*(27/8*(1+2*x-((R x)^M)⁻¹)) := by
  have hr : 0 < R x := by unfold R; positivity
  have zpos := hg ▸ exp_pos (-s)
  have d : z-b=-(2*x)*z := by unfold R at hz;linarith only [hz]
  have w : z^M=b^M*((R x)^M)⁻¹ := by
    rw [← div_eq_mul_inv,← div_pow,← (eq_div_iff hr.ne').mpr hz]
  have g := Third.geom_three a b s M
  rw [hg,pow_add z M 3,d,hab,w] at g
  have r : z^M*z^3-z^3*b^M-M*z^2*(-(2*x)*z)*b^M-
      M*(M+1:ℝ)/2*z*(-(2*x)*z)^2*b^M =
      z^3*b^M*(((R x)^M)⁻¹-1-2*x) := by
    rw [w]
    linear_combination -2*z^3*b^M*((M:ℝ)*x+x)*he
  rw [w] at r
  rw [r] at g
  apply mul_left_cancel₀ (show (-(2*x)*z)^3 ≠ 0 from pow_ne_zero _
    (mul_ne_zero (neg_ne_zero.mpr (by positivity)) zpos.ne'))
  rw [pow_add b M 3,hab,g]
  ring

theorem moment (hx : 0 < x) (he : (M:ℝ)*x = 1)
    (ha : 0 < a) (ha' : a < 1) (hab : a=3*x*(1-a)) :
    stoppedMoment a (price x) (forcePrice a (log 4)) 3 M =
      (1-a)^(M+3)*poly x ((R x)^M)⁻¹ := by
  let b := 1-a
  have h : b*B x=1 := by unfold b B; linarith only [hab]
  have p : 0 < B x := by unfold B; positivity
  have q : 0 < R x := by unfold R; positivity
  have t : a*(B x/(3*x))=1 := by
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    change a = 3*x*b at hab
    rw [hab,mul_assoc,h]
    ring
  have s : exp (-(a*price x))=b/R x := by
    rw [price,← mul_assoc,t,one_mul,← log_mul p.ne' q.ne',
      Second.quarter (mul_pos p q),div_eq_div_iff (mul_pos p q).ne' q.ne']
    rw [← mul_assoc b,h]
  have u : exp (-forcePrice a (log 4))=b*(3*x+1/4) := by
    rw [Second.discount ha ha',Second.quarter (by norm_num)]
    unfold b
    linarith only [hab]
  have v : (M:ℝ)*a=3*b := by
    change a = 3*x*b at hab
    rw [hab]
    linear_combination 3*b*he
  have v' : (M:ℝ)*(M+1)*a^2=9*b^2*(1+x) := by
    change a = 3*x*b at hab
    rw [show (M:ℝ)*(M+1)*a^2=(M*a)^2+M*a*a by ring,v,hab]
    ring
  rw [stoppedMoment,success hx he hab (div_mul_cancel₀ b q.ne') _ s,
    Third.threes,u,v,poly,pow_add (1-a) M 3]
  unfold b at v' ⊢
  linear_combination (1-a)^M*((1-a)*(3*x+1/4))/2*v'

theorem moment_test (hx : 0 < x) (hu : x ≤ 1/189) (he : (M:ℝ)*x = 1)
    (ha : 0 < a) (ha' : a < 1) (hab : a=3*x*(1-a)) :
    stoppedMoment a (price x) (forcePrice a (log 4)) 3 M <
      exp (-(473/1000)-(price x+log 4-473/1000/3)*(367/1000)) := by
  have hb : 0 < 1-a := by linarith
  have h : (1-a)*B x=1 := by unfold B; linarith only [hab]
  have t : log (1-a)+log (B x)=0 := by
    rw [← log_mul hb.ne' (by unfold B; positivity),h,log_one]
  have r : (1-a)^(M+3) = exp ((M+3:ℝ)*log (1-a)) := by
    rw [show (M:ℝ)+3=↑(M+3:ℕ) by push_cast; rfl,exp_nat_mul,exp_log hb]
  rw [moment hx he ha ha' hab,r]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (poly_le hx hu he) (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  linarith only [main_log hx hu he,congrArg (fun u => (M+3:ℝ)*u) t,
    (price_bounds hx hu).2,ln4,hu]

theorem loss (m : ℕ) (hm : 187 ≤ m) :
    367/1000 < (3:ℝ)*(1-val 3 (2+m+3)) := by
  let x := 1/((m:ℝ)+2)
  have h : 189 ≤ (m:ℝ)+2 := by
    linarith only [show (187:ℝ) ≤ m by exact_mod_cast hm]
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1/189 := one_div_le_one_div_of_le (by norm_num) h
  have he : (↑(m+2:ℕ):ℝ)*x=1 := by unfold x; push_cast; field_simp
  obtain ⟨ha,ha'⟩ := rate_bounds 2 m
  have hab : rate 2 m=3*x*(1-rate 2 m) := by
    unfold x rate
    push_cast
    field_simp
    ring
  obtain ⟨C⟩ := calibration 2 m
  have hH : info 2 m ≤ 473/1000 := by
    have u := Beta.fourth 2 m
    norm_num at u
    exact u.trans (ceiling h)
  have l : 1 < log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
  have s : 0 < price x+log 4-473/1000/(↑(2:ℕ)+1:ℝ) := by
    norm_num
    linarith only [l,(price_bounds hx hu).1]
  have u := moment_test hx hu he ha ha' hab
  have v := deficit_test C.allocated C.valid C.fit C.pool hH (z := 367/1000)
    (by norm_num) s (by norm_num at u ⊢;exact u)
  norm_num at v ⊢
  exact v

end
end Prophet58.Triple
