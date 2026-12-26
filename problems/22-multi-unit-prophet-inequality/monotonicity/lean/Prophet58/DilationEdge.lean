import Prophet58.CoinMargin
import Prophet58.HeatMargin

/-! The free deletion polynomial suffices on the opposite side of
the long-horizon comparison. -/
namespace Prophet58.Dilation
noncomputable section
open Real
set_option maxHeartbeats 1200000

theorem edge {K M : ℝ} (hk : 56000 ≤ K)
    (lo : 20 ≤ M) (hi : M ≤ 2616) :
    1/10000 ≤ Coin.surplus (M/K) (1/√M) := by
  have p : 0 < M := by linarith only [lo]
  have q : 0 < K := by linarith only [hk]
  have e : (1/√M)^2 = 1/M := by rw [div_pow,one_pow,sq_sqrt p.le]
  have b : M/K ≤ M/56000 :=
    div_le_div_of_nonneg_left p.le (by norm_num) hk
  have t : 1/10000 ≤ 8877/1000000 - 103/1000*(1/M) - M/56000*(69/1000) := by
    have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20) lo
    linarith only [hi,v]
  unfold Coin.surplus
  rw [e]
  linarith only [t,b,show 0 ≤ M/K*(1/√M) by positivity]

theorem edge_margin (grid : Moment.Jet.cover 8 0 0 2 = true)
    (fta : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, Polynomial.IsRoot f z)
    {k m : ℕ} (hk : 56000 ≤ k+1) (hl : 20 ≤ m+2) (hu : m+2 ≤ 2616)
    (C : Calibration k m) :
    Prophet58.scale k m/10000 < deficit C.t - cost (m+2) C.t := by
  have hK : 56000 ≤ (k:ℝ)+1 := by exact_mod_cast hk
  have lo : 20 ≤ (m:ℝ)+2 := by exact_mod_cast hl
  have hi : (m:ℝ)+2 ≤ 2616 := by exact_mod_cast hu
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

theorem middle (grid : Moment.Jet.cover 8 0 0 2 = true)
    {k m : ℕ} (hk : 2617 ≤ k+1) (hm : 2617 ≤ m+2)
    (hn : 58616 ≤ k+m+3) (C : Calibration k m) :
    Prophet58.scale k m/10000 < deficit C.t - cost (m+2) C.t := by
  have x : 2617 ≤ (k:ℝ)+1 := by exact_mod_cast hk
  have y : 2617 ≤ (m:ℝ)+2 := by exact_mod_cast hm
  have z : 58616 ≤ (k:ℝ)+m+3 := by exact_mod_cast hn
  have d : 50 ≤ Prophet58.scale k m := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith only [z,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
  linarith only [d,Heat.margin grid C d]

end
end Prophet58.Dilation
