import Lag.Apply
import Lag.Count
import Prophet58.SkewFinal

/-! The result for the two separate infima in the original product
model, and the exact subset left by the analytic estimates. -/
namespace Prophet58.Lag
noncomputable section
open Real MeasureTheory IID
attribute [local irreducible] Dilation.window Dilation.budget Skew.residual window
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
variable {k n : ℕ}

theorem all_horizons (hk : 1500 ≤ k) (hn : k ≤ n) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) :=
  gain hk hn

theorem strict (hk : 1500 ≤ k) (hn : k ≤ n) :
    ratioInf k (n+1) < ratioInf k n := by
  have e : 0 ≤ 1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) := by positivity
  exact sub_pos.mp (e.trans_lt (all_horizons hk hn))

theorem seeded {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hk : 1500 ≤ k) (hn : k ≤ n) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν' k (n+1) := by
  rw [seeded_original,seeded_original]
  exact all_horizons hk hn

theorem outside (hk : 1 ≤ k) (hn : k ≤ n)
    (a : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ window) :
    ratioInf k (n+1) < ratioInf k n := by
  rcases lt_or_ge k 1500 with h|h
  · exact skew_outside hk hn (fun t => a (mem_window.mpr ⟨Skew.mem_residual.mp t,h⟩))
  exact strict h hn

theorem reduction :
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ k m : ℕ, (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ window →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1)) := by
  constructor
  · intro a i m h
    obtain ⟨⟨l,_,g,_⟩,_⟩ := mem_window.mp h
    have b := a i (i+m-1) (by omega) (by omega)
    rwa [show i+m-1+1=i+m by omega] at b
  intro a i t hi ht
  by_cases h : (⟨i,t+1-i⟩ : Σ _k : ℕ, ℕ) ∈ window
  · have u := a i (t+1-i) h
    rwa [show i+(t+1-i)=t+1 by omega,Nat.add_sub_cancel] at u
  exact (outside hi ht h).le

end
end Prophet58.Lag
