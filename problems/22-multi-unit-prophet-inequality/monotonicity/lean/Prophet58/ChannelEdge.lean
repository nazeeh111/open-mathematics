import Prophet58.CoinMargin

/-! The free deletion polynomial suffices on the opposite side of
the long-horizon comparison. -/
namespace Prophet58.Channel
noncomputable section
open Real
set_option maxHeartbeats 1200000

theorem edge {K M : ℝ} (hk : 125000 ≤ K)
    (lo : 15 ≤ M) (hi : M ≤ 4449) :
    1/500 ≤ Coin.surplus (M/K) (1/√M) := by
  have p : 0 < M := by linarith only [lo]
  have q : 0 < K := by linarith only [hk]
  have e : (1/√M)^2 = 1/M := by rw [div_pow,one_pow,sq_sqrt p.le]
  have b : M/K ≤ M/125000 :=
    div_le_div_of_nonneg_left p.le (by norm_num) hk
  have t : 1/500 ≤ 8877/1000000 - 103/1000*(1/M) - M/125000*(69/1000) := by
    apply le_of_mul_le_mul_right _ p
    rw [sub_mul,sub_mul,mul_assoc _ (1/M),div_mul_cancel₀ (1:ℝ) p.ne']
    linarith only [lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  unfold Coin.surplus
  rw [e]
  linarith only [t,b,show 0 ≤ M/K*(1/√M) by positivity]

theorem edge_margin (grid : Moment.Jet.cover 8 0 0 2 = true)
    (fta : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, Polynomial.IsRoot f z)
    {k m : ℕ} (hk : 125000 ≤ k+1) (hl : 15 ≤ m+2) (hu : m+2 ≤ 4449)
    (C : Calibration k m) :
    Prophet58.scale k m/500 < deficit C.t - cost (m+2) C.t := by
  have hK : 125000 ≤ (k:ℝ)+1 := by exact_mod_cast hk
  have lo : 15 ≤ (m:ℝ)+2 := by exact_mod_cast hl
  have hi : (m:ℝ)+2 ≤ 4449 := by exact_mod_cast hu
  have bound := Coin.cost_bound fta (by omega : 13 ≤ m+2) C.valid
  have D : Prophet58.scale k m = √(((k:ℝ)+1)*(m+2)/(k+1+(m+2:ℝ))) := by
    rw [show (k:ℝ)+1+(m+2)=k+m+3 by ring];rfl
  have l := Moment.estimate_bound grid (by omega) (by omega) C
  have e := Coin.scalar (by positivity : 0 < (k:ℝ)+1)
    (by positivity : 0 < (m:ℝ)+2) (by linarith only [hK,hi]) D
    (show Coin.radius m^2=(399/1000:ℝ)^2*(7/54*(m+2:ℝ)) from Coin.radius_eq m)
  have r := mul_le_mul_of_nonneg_left (edge hK lo hi)
    (show 0 ≤ Prophet58.scale k m by unfold Prophet58.scale;positivity)
  linarith only [r,e,l,bound]

end
end Prophet58.Channel
