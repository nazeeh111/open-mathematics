import Prophet58.BoundaryApply
import Prophet58.BoundaryBands
import Prophet58.BoundaryDebit
import Prophet58.BoundaryReject
import Prophet58.BoundaryPair
import Prophet58.MarginOfferSound

/-! On the initial range the four strict obstructions give all
failures of the free test. The original adjacent infima are separated
throughout the range, including the obstructed points. -/
namespace Prophet58
noncomputable section
open Real

namespace Affine.Grid

theorem works {k M : ℕ} (hk : 4 ≤ k) (hm : 4 ≤ M) (endM : M ≤ 17)
    (h : ¬ Obstruction k M) : Sufficient k M := by
  obtain ⟨m,rfl⟩ : ∃ m, M=m+2 := ⟨M-2,by omega⟩
  by_cases small : m+2 ≤ 12
  · exact span_suffices hm (cover_all (m+2) hm small) hk
  by_cases large : 44*(m+2) ≤ k
  · exact span_suffices hm (wide_span (m+2) (by omega) (by omega)) large
  unfold Obstruction at h
  have ml : 11 ≤ m := by omega
  have mh : m ≤ 15 := by omega
  interval_cases m
  · exact block_suffices hm band13 hk (by omega)
  · exact block_suffices hm band14 hk (by omega)
  · exact block_suffices hm band15 (by omega) (by omega)
  · exact block_suffices hm band16 (by omega) (by omega)
  · exact block_suffices hm band17 (by omega) (by omega)

theorem classify {k M : ℕ} (hk : 4 ≤ k) (hm : 4 ≤ M) (endM : M ≤ 17) :
    Sufficient k M ↔ ¬ ((k=4 ∧ 15 ≤ M) ∨ (k=5 ∧ M=17)) :=
  ⟨fun ok h => Boundary.four_obstructions endM h ok,works hk hm endM⟩

end Affine.Grid

namespace IID
variable {k n : ℕ}

theorem through_seventeen (hk : 1 ≤ k) (hn : k ≤ n) (hu : n+1-k ≤ 17) :
    1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) := by
  by_cases h : k ≤ 4 ∨ n+1-k ≤ 12
  · rcases h with a|a
    · exact outer_gap hk hn (Or.inl a)
    exact outer_gap hk hn (Or.inr (Or.inl a))
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, n=i+m+2 := ⟨n-i-2,by omega⟩
  have eq : i+m+2+1-(i+1) = m+2 := by omega
  rw [eq] at hu
  have kl : 4 ≤ i+1 := by omega
  have ml : 4 ≤ m+2 := by omega
  apply Affine.scale_gap
  apply Affine.original hk hn
  rw [eq]
  by_cases g : Affine.Grid.Obstruction (i+1) (m+2)
  · unfold Affine.Grid.Obstruction at g
    have a : i=4 := by omega
    have b : m=15 := by omega
    subst i
    subst m
    exact Margin.Offer.paid_interval Margin.Offer.debit17 le_rfl le_rfl
  exact Affine.Grid.comparison kl ml (Affine.Grid.works kl ml hu g)

theorem through_seventeen_seeded {Ω : Type} [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ν]
    (hk : 1 ≤ k) (hn : k ≤ n) (hu : n+1-k ≤ 17) :
    1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν k (n+1) := by
  rw [seeded_original,seeded_original]
  exact through_seventeen hk hn hu

end IID
end
end Prophet58
