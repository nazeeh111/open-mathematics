import Prophet58.Score
import Prophet58.ScoreBeta
import Prophet58.Sharp

/-! The score bound at the exact infimum of the longer experiment.
The short optimizer is used only for its inequality for test functions.
Both optimized values refer to ordinary laws. -/

namespace Prophet58.Score
noncomputable section
open Set Threshold
set_option maxHeartbeats 3000000

variable {k m : ℕ} {s N L r : ℝ} {f : ℝ → ℝ}

theorem good (A : Maximizer k m) : Good A.f :=
  ⟨A.cont,A.nn.trans_lt A.strict,fun _ h => A.mono h.2⟩

theorem identity (A : Maximizer k m) :
    val (k+1) (k+m+2) * supply k m A.f = 1 := by
  rw [A.sharp,inv_mul_cancel₀ A.fee_pos.ne']

theorem value_interval (k m : ℕ) : val (k+1) (k+m+2) ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨A⟩ := maximizer k m
  rw [A.sharp]
  exact ⟨inv_pos.mpr A.fee_pos,inv_lt_one_of_one_lt₀ A.gap⟩

theorem test (k m : ℕ) (hf : Continuous f) :
    val (k+1) (k+m+2)*supply k m f ≤ dp f (k+m+2) (k+1) := by
  obtain ⟨A⟩ := maximizer k m
  have t := A.certificate f (matrix f) hf (supports hf _ _)
  rw [matrix,show k+1+(m+1)=k+m+2 by omega] at t
  have e := mul_le_mul_of_nonneg_left t (value_interval k m).1.le
  rwa [← mul_assoc,identity A,one_mul] at e

theorem supply_trial (k m : ℕ) (hf : Continuous f) (s N L : ℝ) :
    supply k m (trial f s N L) =
      supply k m (fun x => f (s*x)) + N*(1-s)*supply k m f -
      (1-s)*f 1*supply k m (charge L) := by
  have e : trial f s N L =
      ((fun x => f (s*x)) + (N*(1-s)) • f) + (-((1-s)*f 1)) • charge L := by
    funext x
    simp only [trial,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have c : Continuous (fun x => f (s*x)) := hf.comp (continuous_const.mul continuous_id')
  have a : Continuous ((N*(1-s)) • f) := continuous_const.mul hf
  have b : Continuous ((-((1-s)*f 1)) • charge L) := continuous_const.mul (charge_cont _)
  have ca : Continuous ((fun x => f (s*x)) + (N*(1-s)) • f) := c.add a
  rw [e,supply_add k m ca b,supply_add k m c a,supply_mul,supply_mul]
  ring

theorem paid (k m : ℕ) (L : ℝ) :
    4*L*((m:ℝ)+1)*supply k (m+1) (charge L) ≤ ((k:ℝ)+m+3)*((k:ℝ)+1) := by
  have b : Continuous (fun x : ℝ => (1-x)*charge L x) :=
    (continuous_const.sub continuous_id').mul (charge_cont _)
  have u := supply_mono k m (f := (4*L) • (fun x : ℝ => (1-x)*charge L x))
    (show Continuous _ from continuous_const.mul b) (g:=fun x => x) continuous_id'
    (by
      intro p hp
      change 4*L*((1-p)*charge L p) ≤ p
      rw [charge,← mul_assoc,← mul_div_assoc,
        div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)),mul_comm p]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.1)
  rw [supply_mul,linear] at u
  rw [mul_assoc (4*L),reweight]
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (k:ℝ)+m+3 by positivity)]

theorem trial_bound (A : Maximizer k (m+1)) (hs : s ∈ unit) (hL : 0 < L)
    (hn : N=(k:ℝ)+m+3) (hr : r=val (k+1) (k+m+3)) :
    r * supply k (m+1) (fun x => A.f (s*x)) ≤
      s + (1-s)*(N*(1-dp A.f (k+m+2) (k+1))+A.f 1*L/4+
        A.f 1*r*supply k (m+1) (charge L)) := by
  have h : r*supply k (m+1) A.f=1 := by
    rw [hr,show k+m+3=k+(m+1)+2 by omega]
    exact identity A
  have er : dp A.f (k+m+2+1) (k+1)=1 := by
    have u := A.root
    rwa [matrix,show k+1+(m+1+1)=k+m+2+1 by omega] at u
  have t := test k (m+1) (continuous_trial (good A) s N L)
  rw [supply_trial k (m+1) A.cont,show k+(m+1)+2=k+m+2+1 by omega,← hr] at t
  have u := root (good A) hs hL (k+m+2) k (N:=N) (by rw [hn];push_cast;ring)
  rw [gain,er,scale] at u
  have b := congrArg (fun z : ℝ => N*(1-s)*z) h
  dsimp only at b
  linarith only [u,t,b]

theorem full (A : Maximizer k (m+1)) (hL : 0 < L)
    (hn : N=(k:ℝ)+m+3) (hr : r=val (k+1) (k+m+3)) :
    N * supply k m A.f * (val (k+1) (k+m+2)-r) ≤
     A.f 1*L/4 + A.f 1*r*supply k (m+1) (charge L) := by
  have nn (x) (hx : x ∈ unit) : 0 ≤ A.f x := A.nn.trans (A.mono hx.1)
  have rp : 0 < r := by
    rw [hr,show k+m+3=k+(m+1)+2 by omega]
    exact (value_interval k (m+1)).1
  have h : r*supply k (m+1) A.f=1 := by
    rw [hr,show k+m+3=k+(m+1)+2 by omega]
    exact identity A
  let B := N*(1-dp A.f (k+m+2) (k+1)) + A.f 1*L/4 + A.f 1*r*supply k (m+1) (charge L)
  have e : (↑(k+m+2:ℕ):ℝ)+1-B ≤ r*N*supply k m A.f := by
    apply endpoint
    intro s hs
    have c := mul_le_mul_of_nonneg_left (dilation k m A.cont nn (Ioo_subset_Icc_self hs)) rp.le
    have u := mul_le_mul_of_nonneg_left (trial_bound A (Ioo_subset_Icc_self hs) hL hn hr)
      (pow_nonneg hs.1.le (k+m+2))
    rw [← hn] at c
    rw [pow_succ s (k+m+2)]
    unfold B
    linarith only [c,u,h]
  have np : 0 < N := by rw [hn];positivity
  have eq : (↑(k+m+2:ℕ):ℝ)+1=N := by push_cast;rw [hn];ring
  rw [eq] at e
  unfold B at e
  linarith only [e,mul_le_mul_of_nonneg_left (test k m A.cont) np.le]

theorem half (A : Maximizer k (m+1)) (hL : 0 < L)
    (hn : N=(k:ℝ)+m+3) (hr : r=val (k+1) (k+m+3))
    (sq : L^2*((m:ℝ)+1) = r*N*((k:ℝ)+1)) :
    N*supply k m A.f*(val (k+1) (k+m+2)-r) ≤ A.f 1*L/2 := by
  have rp : 0 < r := by
    rw [hr,show k+m+3=k+(m+1)+2 by omega]
    exact (value_interval k (m+1)).1
  have b := paid k m L
  rw [← hn] at b
  have t : r*supply k (m+1) (charge L) ≤ L/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*L*((m:ℝ)+1) by positivity)
    linarith only [sq,mul_le_mul_of_nonneg_left b rp.le]
  exact (full A hL hn hr).trans (by
    linarith only [mul_le_mul_of_nonneg_left t (good A).pos.le])

end
end Prophet58.Score
