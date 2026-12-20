import Prophet58.AffineDrop
import Prophet58.HeatMargin
import Prophet58.CoinMargin

/-! Normalized cost bounds on two unbounded regions. -/
namespace Prophet58.Reach
noncomputable section
open Real Affine
set_option maxHeartbeats 1000000

theorem ray_scalar {K M : ℝ} (hm : 20 ≤ M) (hk : 44*M ≤ K) :
    1/400 ≤ Coin.surplus (M/K) (1/√M) := by
  have p : 0 < M := by linarith only [hm]
  have q : 0 < K := by linarith only [p,hk]
  let x := 1/√M
  have hx : 0 ≤ x := by unfold x;positivity
  have v : x^2 ≤ 1/20 := by
    unfold x
    rw [div_pow,one_pow,sq_sqrt p.le]
    exact one_div_le_one_div_of_le (by norm_num) hm
  have l : x ≤ 9/40 := by
    by_contra! f
    have u := pow_lt_pow_left₀ f (by norm_num) (by norm_num : (2:ℕ) ≠ 0)
    linarith only [u,v]
  have u : M/K ≤ 1/44 := by
    rw [div_le_div_iff₀ q (by norm_num)]
    linarith only [hk]
  have a : 0 ≤ 69/1000 - 11/100*x := by linarith only [l]
  change 1/400 ≤ Coin.surplus (M/K) x
  unfold Coin.surplus
  linarith only [v,mul_le_mul_of_nonneg_right u a,mul_nonneg hx (sub_nonneg.mpr l)]

variable {k m : ℕ}

theorem ray (jet : Moment.Jet.cover 8 0 0 2 = true)
    (fta : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, Polynomial.IsRoot f z)
    (hm : 20 ≤ m+2) (hk : 44*(m+2) ≤ k+1) : Drop (k+1) (m+2) := by
  have p : 20 ≤ (m:ℝ)+2 := by exact_mod_cast hm
  have q : 44*((m:ℝ)+2) ≤ k+1 := by exact_mod_cast hk
  obtain ⟨C⟩ := calibration k m
  have c := Coin.cost_bound fta (by omega : 13 ≤ m+2) C.valid
  have a := Moment.estimate_bound jet (by omega) (by omega) C
  let D := size (k+1) (m+2)
  have b := Coin.scalar (D := D) (by positivity : 0 < (k:ℝ)+1)
    (by positivity : 0 < (m:ℝ)+2) (by linarith only [p,q]) rfl
    (show Coin.radius m^2=(399/1000:ℝ)^2*(7/54*(m+2:ℝ)) from Coin.radius_eq m)
  have d := mul_le_mul_of_nonneg_left (ray_scalar p q)
    (show 0 ≤ D by unfold D size;positivity)
  apply Affine.transfer C
  change D/400 < deficit C.t - cost (m+2) C.t
  linarith only [a,b,c,d]

theorem central (jet : Moment.Jet.cover 8 0 0 2 = true)
    (h : 5329*(k+m+3) ≤ (k+1)*(m+2)) : Drop (k+1) (m+2) := by
  have x : 5329*((k:ℝ)+m+3) ≤ ((k:ℝ)+1)*(m+2) := by exact_mod_cast h
  have b : 73 ≤ scale k m := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith only [x]
  obtain ⟨C⟩ := calibration k m
  have g := Heat.margin jet C (by linarith only [b])
  apply Affine.transfer C
  have v : size (k+1) (m+2) = scale k m := by
    unfold size scale
    rw [show (k:ℝ)+1+(m+2)=k+m+3 by ring]
  rw [saving,v]
  linarith only [g,b]

end
end Prophet58.Reach
