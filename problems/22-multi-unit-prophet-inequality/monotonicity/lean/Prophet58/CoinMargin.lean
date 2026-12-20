import Prophet58.CoinRegion
import Prophet58.CoinCost
import Prophet58.MomentLoss

/-! Passing from the variance bound to the signed difference of the
two infima. The transfer only uses the larger horizon's calibration. -/
namespace Prophet58.Coin
noncomputable section
open Real

theorem scalar {K M D z : ℝ} (kp : 0 < K) (mp : 0 < M) (u : 8*M ≤ K)
    (hD : D = √(K*M/(K+M)))
    (hz : z^2 = (399/1000:ℝ)^2*(7/54*M)) :
    D*surplus (M/K) (1/√M) ≤ Moment.estimate K M - z := by
  have v : D^2 = K*M/(K+M) := by rw [hD,sq_sqrt (by positivity)]
  have dp : 0 < D := by rw [hD]; positivity
  have dm : D^2*(1+M/K)=M := by rw [v];field_simp
  have x : (D/M)^2*(1+M/K)=(1/√M)^2 := by
    rw [div_pow,div_pow,sq_sqrt mp.le,div_mul_eq_mul_div,dm]
    field_simp
    ring
  have r : M/K ≤ 1/8 := by
    rw [div_le_div_iff₀ kp (by norm_num)]
    linarith only [u]
  have L := loss_floor (by positivity) r (by positivity : 0 ≤ D/M)
    (by positivity) x (show D/K=M/K*(D/M) by field_simp;ring)
  have h : z^2 ≤ (399/1000:ℝ)^2*(7/54*(D^2*(1+M/K))) := by rw [dm,hz]
  have s := cost_ceiling (by positivity : 0 ≤ M/K) dp h
  unfold Moment.estimate
  dsimp only
  rw [← hD,surplus]
  linarith only [mul_le_mul_of_nonneg_left L dp.le,s]

theorem large_surplus {K M : ℝ} (mp : 13 ≤ M) (u : 8*M ≤ K)
    (h : 57 ≤ M ∨ 8*M+640 ≤ K) : 1/4000 ≤ surplus (M/K) (1/√M) := by
  have hp : 0 < M := by linarith only [mp]
  have kp : 0 < K := by linarith only [hp,u]
  have e : (1/√M)^2 = 1/M := by rw [div_pow,one_pow,sq_sqrt hp.le]
  refine region ?_ (by positivity) ?_ ?_
  · rw [div_le_div_iff₀ kp (by norm_num)]
    linarith only [u]
  · rw [e]
    exact one_div_le_one_div_of_le (by norm_num) mp
  · rw [e]
    rcases h with h | h
    · exact Or.inl (one_div_le_one_div_of_le (by norm_num) h)
    · right
      rw [div_mul_eq_mul_div,div_le_one kp]
      have d : M*(8+640*(1/M))=8*M+640 := by field_simp
      exact d.trans_le h

variable {k m : ℕ}

theorem margin (grid : Moment.Jet.cover 8 0 0 2 = true)
    (C : Calibration k m) (hm : 13 ≤ m+2) (hu : 8*(m+2) ≤ k+1)
    (h : 57 ≤ m+2 ∨ 8*(m+2)+640 ≤ k+1)
    (ub : cost (m+2) C.t ≤ radius m) :
    Prophet58.scale k m/4000 < deficit C.t - cost (m+2) C.t := by
  have mp : 13 ≤ (m:ℝ)+2 := by exact_mod_cast hm
  have u : 8*((m:ℝ)+2) ≤ k+1 := by exact_mod_cast hu
  have x : 57 ≤ (m:ℝ)+2 ∨ 8*((m:ℝ)+2)+640 ≤ k+1 := by exact_mod_cast h
  have L := Moment.estimate_bound grid (by omega) (by omega) C
  have dp : 0 < Prophet58.scale k m := by unfold Prophet58.scale;positivity
  have D : Prophet58.scale k m = √(((k:ℝ)+1)*(m+2)/(k+1+(m+2:ℝ))) := by
    rw [show (k:ℝ)+1+(m+2)=k+m+3 by ring];rfl
  have v := scalar (by positivity : 0 < (k:ℝ)+1) (by positivity : 0 < (m:ℝ)+2)
    u D (show radius m^2=(399/1000:ℝ)^2*(7/54*(m+2:ℝ)) from radius_eq m)
  have a := mul_le_mul_of_nonneg_left (large_surplus mp u x) dp.le
  linarith only [ub,a,L,v]

end
end Prophet58.Coin
