import Prophet58.DilationWindow
import Prophet58.DilationBook

/-! Endpoints and comparisons in the original probability spaces. -/
namespace Prophet58
noncomputable section
open Real MeasureTheory

namespace Dilation

def Dates (k n : ℕ) : Prop :=
  58616 ≤ n+1 ∨ 56000 ≤ n+1-k ∨ k ≤ 4 ∨
    5 ≤ k ∧ k ≤ 2616 ∧ budget k ≤ n+1-k

theorem Dates.advance {k n m : ℕ} (a : Dates k n) (h : n ≤ m) : Dates k m := by
  unfold Dates at *
  omega

theorem step {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) (a : Dates k n) : Gain k n := by
  rcases a with p|q|r|⟨l,u,b⟩
  · exact long certified hk ht (.inl p)
  · exact long certified hk ht (.inr q)
  · exact gain_iff.mpr (by
      linarith only [Reach.scaled hk ht (Or.inl r),requested_pos hk ht])
  exact along certified l u b

attribute [local irreducible] window

theorem remaining : window.card = 145319847 := count certified

theorem limits {k m : ℕ} (v : (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window) :
    k ≤ 22495 ∧ m ≤ 55999 ∧ k+m ≤ 58615 :=
  dimensions certified v

end Dilation
namespace IID
open Dilation
attribute [local irreducible] window
variable {k n : ℕ}

theorem rescaled (hk : 1 ≤ k) (ht : k ≤ n) (a : Dates k n) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) :=
  Dilation.step hk ht a

theorem rescaled_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ n) (a : Dates k n) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν k (n+1) := by
  rw [seeded_original,seeded_original]
  exact rescaled hk ht a

theorem outside_window (hk : 1 ≤ k) (ht : k ≤ n)
    (e : (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∉ window) :
    ratioInf k (n+1) < ratioInf k n :=
  Dilation.outside certified hk ht e

theorem rescaled_reduction :
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ m k : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1)) :=
  Dilation.reduce certified

end IID
end
end Prophet58
