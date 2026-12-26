import Prophet58.DilationMove
import Prophet58.ChannelScale
import Mathlib.Data.Complex.ExponentialBounds

/-! On a slower time scale the admissible jump can be reduced by
a uniform factor. The two coordinates are coupled by the same shift. -/
namespace Prophet58.Dilation
noncomputable section
open Real Set Channel
set_option maxHeartbeats 1500000

variable {x u v b M z s : ℝ} {c n : ℕ}

theorem log_budget {w : ℕ} (p : 0 < u)
    (e : 1 ≤ (27/10:ℝ)^w*u) : -(w:ℝ) ≤ log u := by
  have h : 27/10 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have a := e.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) h w) p.le)
  rw [← exp_nat_mul, mul_one] at a
  rw [le_log_iff_exp_le p,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rwa [mul_comm]

theorem valid_scale {w : ℕ} (p : 0 < u) (e : 1 ≤ (27/10:ℝ)^w*u)
    (g : v + (1+w)*u ≤ 1) : v ≤ psi u := by
  unfold psi
  linarith only [g,mul_le_mul_of_nonneg_left (log_budget p e) p.le]

theorem moved_clock (hu : u ∈ Icc (0:ℝ) 1) (hv : v ≤ psi u)
    (hx : x ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) (g : z ≤ psi x)
    (r : (1-u)*b-allowance c ≤ advance u x) :
    Slow c ((1-u)*b) (v*z) := by
  refine ⟨advance u x,advance_mem hu hx,r,?_⟩
  have l : 0 ≤ psi u := by
    rcases hu.1.eq_or_lt with e|e
    · simp [← e,psi]
    exact psi_nonneg e
  exact (mul_le_mul hv g hz l).trans (scaled hu hx)

theorem scaled_step (hu : u ∈ Icc (0:ℝ) 1) (hv : v ≤ psi u)
    {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ (n:ℝ)+2)
    (hs : b-s ≤ feedback n y)
    (h : (s+1:ℝ)/((n:ℝ)+2) ≤ u+allowance c) (hs0 : 0 ≤ s) :
    Slow c ((1-u)*((b+1)/((n:ℝ)+2))) (v*(1+feedback n y-y)) := by
  have hp : 0 < (n:ℝ)+2 := by positivity
  have t := Pair.jump hy hb
  obtain ⟨a,ha,e,f⟩ := Pair.chart n hy hb
  rw [f] at hs
  rw [f,e] at t ⊢
  apply moved_clock hu hv (x:=a^(n+2))
    ⟨pow_nonneg ha.1 _,pow_le_one₀ ha.1 ha.2⟩ t (exp_step ha.1)
  have l : (b+1)/((n:ℝ)+2) ≤ a^(n+2) + (s+1)/((n:ℝ)+2) := by
    rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hp]
    linarith only [hs,pow_nonneg ha.1 (n+2)]
  have q := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hu.2)
  unfold advance
  linarith only [q,h,mul_nonneg hu.1
    (div_nonneg (add_nonneg hs0 zero_le_one) hp.le)]

end
end Prophet58.Dilation
