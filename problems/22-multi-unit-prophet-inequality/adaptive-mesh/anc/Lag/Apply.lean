import Lag.Cost
import Lag.Scale
import Prophet58.SkewApply

/-! Transfer at the true longer infimum, then removal of the
restrictions on the rejection budget. -/
namespace Prophet58.Lag
noncomputable section
open Real
set_option maxRecDepth 6000
set_option maxHeartbeats 1750000
variable {k m n : ℕ}

theorem zone (a : 1500 ≤ k+1) (b : k+1 ≤ 8*(m+2))
    (c : (k+1)*(m+2) ≤ 625*(k+m+3)) :
    Zone (k+1) (m+2) (scale k m) := by
  have s : scale k m ^ 2 =
      ((k:ℝ)+1)*(m+2)/(k+m+3:ℝ) := sq_sqrt (by positivity)
  refine ⟨by exact_mod_cast a,by exact_mod_cast b,?_,by unfold scale; positivity,?_⟩
  · rw [s,show (k:ℝ)+1+(m+2)=k+m+3 by ring]
  · have t : ((k:ℝ)+1)*(m+2) ≤ 625*(k+m+3) := by exact_mod_cast c
    have u : scale k m ^ 2 ≤ 625 := by
      rw [s,div_le_iff₀ (by positivity)]
      exact t
    by_contra! v
    linarith only [u,pow_lt_pow_left₀ v (by norm_num) (by decide : (2:ℕ) ≠ 0)]

theorem internal (a : 1500 ≤ k+1) (b : k+1 ≤ 8*(m+2))
    (c : (k+1)*(m+2) ≤ 625*(k+m+3)) (C : Calibration k m) :
    scale k m / 10000 < deficit C.t-cost (m+2) C.t := by
  have h := zone a b c
  have t : scale k m = √(((k:ℝ)+1)*(m+2)/(k+1+(m+2:ℝ))) := by
    rw [show (k:ℝ)+1+(m+2)=k+m+3 by ring]; rfl
  have d := Moment.estimate_bound Moment.Jet.checked (by omega) (by omega) C
  unfold Moment.estimate at d
  dsimp only at d
  rw [← t] at d
  let G : Mesh m := ⟨_,h.step_range.1,h.step_range.2⟩
  have p := G.deletion (fun _ => Complex.exists_root) (by omega)
    h.allow_pos h.allow_min h.allow_total (cap C h d).le C.valid
  linarith only [h.slack,p,d]

theorem gain (a : 1500 ≤ k) (b : k ≤ n) : Dilation.Gain k n := by
  have hk : 1 ≤ k := by omega
  by_cases o : Reach.outer k n
  · apply Dilation.gain_iff.mpr
    linarith only [requested_pos hk b,Reach.scaled hk b o]
  unfold Reach.outer at o
  by_cases large : 625*(n+1) ≤ k*(n+1-k)
  · exact Skew.broad_gain hk b ((Skew.natural_iff b).mpr large)
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
  rw [show i+j+2+1-(i+1)=j+2 by omega] at o large
  obtain ⟨C⟩ := calibration i j
  apply Dilation.from_loss C
  by_cases r : i+1 ≤ 8*(j+2)
  · exact internal a r (lt_of_not_ge large).le C
  have hp : 0 < scale i j := by unfold scale; positivity
  have hm : 13 ≤ j+2 := by omega
  have z := Coin.margin Moment.Jet.checked C hm (by omega) (by omega)
    (Coin.cost_bound (fun _ => Complex.exists_root) hm C.valid)
  linarith only [z,hp]

end
end Prophet58.Lag
