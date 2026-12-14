import Prophet58.BandBound
import Prophet58.Statement

/-! Quantitative comparison of adjacent certified infima. -/
namespace Prophet58.Band
noncomputable section
open Threshold

theorem comparison {m : ℕ} (ha : 2 ≤ m) (hu : m < 252)
    (h : certified m) (h' : certified (m+1)) :
    1/(200*((m:ℝ)+4)^2) ≤ val 2 (m+3) - val 2 (m+4) := by
  obtain ⟨A⟩ := maximizer 1 m
  obtain ⟨B⟩ := maximizer 1 (m+1)
  obtain ⟨l,h1,_⟩ := estimates A h
  obtain ⟨r,h2,h3⟩ := estimates B h'
  rw [Nat.cast_succ,show (m:ℝ)+1+3=m+4 by ring] at h2 h3
  have h4 := step_real ha hu
  rw [show (m:ℝ)+4=m+3+1 by ring] at h2 h3 h4 ⊢
  have hm : (2:ℝ) ≤ m := by exact_mod_cast ha
  rw [show m+3=1+m+2 by omega,show m+4=1+(m+1)+2 by omega,A.sharp,B.sharp]
  exact scale_step (by linarith only [hm]) A.gap B.gap h1 h2 l r h3 h4

theorem improvement {T : ℕ} (ht : 5 ≤ T) :
    1/(500*T*(T-1:ℝ)) < 1/(200*(T+1:ℝ)^2) := by
  have t : (5:ℝ) ≤ T := by exact_mod_cast ht
  have a : 0 < (T:ℝ)-1 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [t]

theorem compare {T : ℕ} (ht : 5 ≤ T) (hu : T ≤ 254)
    (htest : certified (T-3)) (htest' : certified (T-3+1)) :
    1/(500*T*(T-1:ℝ)) < val 2 T-val 2 (T+1) := by
  refine (improvement ht).trans_le ?_
  have h := comparison (m := T-3) (by omega) (by omega) htest htest'
  have ht' : (↑(T-3:ℕ):ℝ)+4=T+1 := by rw [Nat.cast_sub (by omega)];push_cast;ring
  rwa [ht',show T-3+3=T by omega,show T-3+4=T+1 by omega] at h

end
end Prophet58.Band
