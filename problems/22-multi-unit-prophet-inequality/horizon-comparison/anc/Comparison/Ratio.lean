import Comparison.Evidence
import Prophet58.CoinComplete

/-! A single quadratic estimate in the reciprocal square root of
the pass budget. It reuses the unrestricted counting law. -/
namespace Prophet58.Support
open Real
noncomputable section
set_option maxHeartbeats 2800000

theorem reciprocal {r x : ℝ} (hx : 0 ≤ x) (a : x^2 ≤ 1/18)
    (b : r*(8+108*x^2) ≤ 1) : 1/20000 ≤ Coin.surplus r x := by
  have h : x ≤ 59/250 := by
    by_contra! e
    have z := pow_lt_pow_left₀ e (by norm_num) (by norm_num : (2:ℕ) ≠ 0)
    linarith only [z,a]
  have s := mul_nonneg hx (sub_nonneg.mpr h)
  have t := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr a)
  have q : 0 ≤ 69/1000 - 11/100*x := by linarith only [h]
  have u := mul_le_mul_of_nonneg_right b q
  apply le_of_mul_le_mul_right _ (show 0 < 8+108*x^2 by positivity)
  unfold Coin.surplus
  linarith only [s,t,u,a]

theorem ratio_margin {k m : ℕ} (C : Calibration k m)
    (a : 18 ≤ m+2) (b : 8*(m+2)+108 ≤ k+1) :
    Prophet58.scale k m/20000 < deficit C.t - cost (m+2) C.t := by
  have h : (18:ℝ) ≤ m+2 := by exact_mod_cast a
  have t : 8*((m:ℝ)+2)+108 ≤ k+1 := by exact_mod_cast b
  have hl : 8*((m:ℝ)+2) ≤ k+1 := by linarith only [t]
  have e : (1/√((m:ℝ)+2))^2=1/(m+2:ℝ) := by
    rw [div_pow,one_pow,sq_sqrt (by positivity)]
  have u : 1/20000 ≤ Coin.surplus (((m:ℝ)+2)/(k+1)) (1/√((m:ℝ)+2)) := by
    apply reciprocal (by positivity)
    · rw [e]
      exact one_div_le_one_div_of_le (by norm_num) h
    rw [e,div_mul_eq_mul_div,div_le_one (by positivity)]
    have y : ((m:ℝ)+2)*(8+108*(1/(m+2:ℝ))) = 8*(m+2:ℝ)+108 := by
      field_simp
    exact y.trans_le t
  have p : 0 < Prophet58.scale k m := by unfold Prophet58.scale; positivity
  have D : Prophet58.scale k m = √(((k:ℝ)+1)*(m+2)/(k+1+(m+2:ℝ))) := by
    rw [show (k:ℝ)+1+(m+2)=k+m+3 by ring];rfl
  have v := Coin.scalar (by positivity : 0 < (k:ℝ)+1) (by positivity : 0 < (m:ℝ)+2)
    hl D (show Coin.radius m^2=(399/1000:ℝ)^2*(7/54*(m+2:ℝ)) from Coin.radius_eq m)
  have q := Coin.cost_bound (fun _ => Complex.exists_root) (by omega) C.valid
  linarith only [mul_le_mul_of_nonneg_left u p.le,v,q,
    Moment.verified_bound (by omega : 4 ≤ k+1) (by omega : 4 ≤ m+2) C]

theorem many {k n : ℕ} (hn : k ≤ n) (a : 18 ≤ n+1-k) (b : 8*(n+1-k)+108 ≤ k) :
    IID.ratioInf k (n+1) < IID.ratioInf k n := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n=j+m+2 := ⟨n-j-2,by omega⟩
  obtain ⟨C⟩ := calibration j m
  have r := from_margin C (by norm_num : (0:ℝ) ≤ 20000)
    (ratio_margin C (by omega) (by omega))
  apply sub_pos.mp
  exact lt_of_le_of_lt (by unfold requested; positivity) r

#print axioms many
end
end Prophet58.Support
