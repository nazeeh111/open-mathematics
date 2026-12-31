import Prophet58.ChannelDensity
import Prophet58.Tail

/-! Charge only the interior part of a power of the selection odds.
The forced labels are the entire upper tail of the calibrated measure.
The test function is continuous at the cutoff, so no extension of
the pooling identity to discontinuous functions is required. -/

namespace Prophet58.Channel
open Set MeasureTheory Threshold
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def limited (j : ℕ) (c x : ℝ) := (1-x)*odds (min x c)^(j+1)

variable {x c : ℝ} {k m j : ℕ}

theorem limited_cont (j : ℕ) (hc : c < 1) : Continuous (limited j c) := by
  have f (x : ℝ) : 1 - min x c ≠ 0 := (sub_pos.mpr ((min_le_right x c).trans_lt hc)).ne'
  unfold limited odds
  fun_prop (disch := exact f)

theorem limited_body (j : ℕ) (hc : c < 1) (h : x ≤ c) :
    limited j c x = body j c x := by
  rw [limited,min_eq_left h,body_eq j h hc,pay]

theorem limited_tariff (j : ℕ) (hc : c < 1) :
    Tariff c (pay j) (limited j c) 0 (odds c^(j+1)) where
  allowance := le_rfl
  continuous := limited_cont j hc
  convex := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb e
    have z := (convex_Icc (𝕜:=ℝ) (0:ℝ) c) hx hy ha hb e
    rw [limited_body j hc hx.2,limited_body j hc hy.2,limited_body j hc z.2]
    exact (body_convex j hc).2 hx hy ha hb e
  interior := by
    intro x _ h
    rw [limited,min_eq_left h,pay,zero_mul,add_zero]
  forced := by
    intro x h _
    rw [limited,min_eq_right h,mul_comm]

theorem limited_left (hc : c < 1) (h : x ≤ c) (j : ℕ) :
    (1-x)^j*limited j c x = x^(j+1) := by
  rw [limited,min_eq_left h,← mul_assoc,← pow_succ,← mul_pow,odds,
    mul_div_cancel₀ _ (sub_pos.mpr (h.trans_lt hc)).ne']

theorem limited_density (k : ℕ) (hj : j ≤ m+1) (hc : c < 1) (h : x ≤ c) :
    Beta.dens k (m+1) x * limited j c x = Beta.dens (k+j+1) (m+1-j) x := by
  unfold Beta.dens
  have a := limited_left hc h j
  have f : (1-x)^(m+1) = (1-x)^(m+1-j)*(1-x)^j := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  rw [show k+j+1=k+(j+1) by omega,pow_add x,f]
  linarith only [congrArg (fun t : ℝ => x^k*(1-x)^(m+1-j)*t) a]

theorem lower_mass (k m : ℕ) (c : ℝ) :
    Beta.norm k m * (∫ x in (0:ℝ)..c, Beta.dens k m x) =
      1 - Calibration.betaTail k m c := by
  have a := (dens_cont k m).intervalIntegrable (μ:=volume) 0 c
  have b := (dens_cont k m).intervalIntegrable (μ:=volume) c 1
  rw [Calibration.betaTail,eq_sub_iff_add_eq,← mul_add,
    intervalIntegral.integral_add_adjacent_intervals a b]
  exact Beta.normalized k m

theorem limited_aggregate (hj : j ≤ m+1) (l : 0 < c) (u : c < 1) :
    aggregate k m (limited j c) =
      moment k m j * (1-Calibration.betaTail (k+j+1) (m+1-j) c) +
      odds c^(j+1) * ((m:ℝ)+2) * Calibration.betaTail k (m+2) c := by
  let f := fun x => Beta.dens k (m+1) x * limited j c x
  have v : Continuous f := (dens_cont _ _).mul (limited_cont j u)
  have a : (∫ x in (0:ℝ)..c, f x) =
      ∫ x in (0:ℝ)..c, Beta.dens (k+j+1) (m+1-j) x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le l.le]
    exact fun _ hx => limited_density k hj u hx.2
  have b : (∫ x in c..(1:ℝ), f x) =
      odds c^(j+1) * (∫ x in c..(1:ℝ), Beta.dens k (m+2) x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le u.le]
    intro x h
    dsimp only [f,Beta.dens,limited]
    rw [min_eq_right h.1,pow_succ _ (m+1)]
    ring
  have h := Beta.coefficient k (m+1)
  push_cast at h
  rw [show (m:ℝ)+1+1=m+2 by ring,show (k:ℝ)+(m+1)+2=k+m+3 by ring] at h
  rw [aggregate,← intervalIntegral.integral_add_adjacent_intervals
    (v.intervalIntegrable 0 c) (v.intervalIntegrable c 1),a,b,
    ← lower_mass _ _ _,Calibration.betaTail,moment]
  have e := norm_pos (k+j+1) (m+1-j)
  field_simp
  linear_combination
    -(Beta.norm (k+j+1) (m+1-j)*odds c^(j+1)*(∫ x in c..(1:ℝ), Beta.dens k (m+2) x)) * h

theorem pay_truncated (C : Calibration k m) (hj : j ≤ m+1) :
    sumFee (pay j) C.t ≤ val (k+1) (k+m+3)*moment k m j *
        (1-Calibration.betaTail (k+j+1) (m+1-j) C.p) := by
  have h := charge (limited_tariff j C.support.2) C.pool C.prices
  rw [limited_aggregate hj C.support.1 C.support.2,C.exact_deficit,
    C.tail_identity] at h
  linarith only [h]

#print axioms pay_truncated
end
end Prophet58.Channel
