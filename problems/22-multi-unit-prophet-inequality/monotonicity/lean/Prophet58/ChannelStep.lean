import Prophet58.ChannelPair
import Prophet58.ChannelEdge
import Prophet58.HeatMargin
import Prophet58.AffineFinish

/-! The sharp infima at the two horizons are compared after the
longer infimum has been fixed. -/
namespace Prophet58.Channel
noncomputable section
open Real
set_option maxHeartbeats 1000000

variable {k m t : ℕ}

theorem transfer (C : Calibration k m)
    (v : Prophet58.scale k m/500 < deficit C.t - cost (m+2) C.t) :
    2*requested (k+1) (k+m+2) < val (k+1) (k+m+2) - val (k+1) (k+m+3) := by
  rw [normalize,← mul_div_assoc,show 2*(Prophet58.scale k m/1000)=
    Prophet58.scale k m/500 by ring]
  have u : 0 ≤ Prophet58.scale k m/500 := by unfold Prophet58.scale;positivity
  have e : (m:ℝ)+2 ≤ (m+2:ℝ)*(k+m+2:ℝ) := by
    exact le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) m])
  have t := (div_le_div_of_nonneg_left u (by positivity) e).trans_lt
    (div_lt_div_of_pos_right v (by positivity))
  have r := lt_min (div_lt_div_of_pos_right v (by positivity : 0 < (m+2:ℝ)*(k+m+2:ℝ))) t
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right r _).trans_le
    (by rw [add_comm]; exact C.comparison))

theorem large_budget (a : 4450 ≤ k+1) (b : 4450 ≤ m+2) (c : 130000 ≤ k+m+3) :
    131/2 ≤ Prophet58.scale k m := by
  have x : 4450 ≤ (k:ℝ)+1 := by exact_mod_cast a
  have y : 4450 ≤ (m:ℝ)+2 := by exact_mod_cast b
  have z : 130000 ≤ (k:ℝ)+m+3 := by exact_mod_cast c
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  linarith only [z,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]

theorem middle (grid : Moment.Jet.cover 8 0 0 2 = true)
    (a : 4450 ≤ k+1) (b : 4450 ≤ m+2) (c : 130000 ≤ k+m+3) (C : Calibration k m) :
    Prophet58.scale k m/500 < deficit C.t - cost (m+2) C.t := by
  have p := large_budget a b c
  have e := Heat.margin grid C (by linarith only [p])
  linarith only [e,p]

theorem short_end (hk : 1 ≤ k) (hn : k ≤ t)
    (h : Affine.Drop k (t+1-k)) :
    2*requested k t < val k t - val k (t+1) := by
  have g := Affine.original hk hn h
  rw [IID.original hn,IID.original (by omega : k ≤ t+1)] at g
  linarith only [g,requested_pos hk hn]

theorem small (hk : 1 ≤ k) (hu : k ≤ 4) (ht : k ≤ t) :
    2*requested k t ≤ 1/(100*t*((t:ℝ)+1-k)) := by
  have h : (k:ℝ) ≤ t := by exact_mod_cast ht
  have k4 : (k:ℝ) ≤ 4 := by exact_mod_cast hu
  have y : 0 < (t:ℝ)+1-k := by linarith only [h]
  have p : 0 < (t:ℝ) := Nat.cast_pos.mpr (hk.trans ht)
  have s : √(k*((t:ℝ)+1-k)/((t:ℝ)+1)) ≤ 2 := by
    rw [sqrt_le_iff,div_le_iff₀ (by positivity)]
    have g := mul_nonneg (sub_nonneg.mpr k4) (by positivity : 0 ≤ (t:ℝ)+1)
    exact ⟨by norm_num,by linarith only [sq_nonneg (k:ℝ),g]⟩
  rw [requested,units y (by positivity) p,← mul_div_assoc]
  refine le_trans (div_le_div_of_nonneg_right
    (show 2*(√(k*((t:ℝ)+1-k)/((t:ℝ)+1))/1000) ≤ 1/100 by linarith only [s])
    (by positivity)) ?_
  apply le_of_eq
  field_simp
  ring

end
end Prophet58.Channel
