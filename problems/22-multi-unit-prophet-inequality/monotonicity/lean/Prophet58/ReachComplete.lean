import Prophet58.ReachFew
import Prophet58.ReachRay
import Prophet58.ReachWide
import Prophet58.ReachMono
import Prophet58.AffineComplete
import Prophet58.PairComplete
import Prophet58.TrioComplete
import Prophet58.QuartComplete
import Prophet58.CoinComplete

/-! The improved estimate in the ranges verified by kernel proof. -/
namespace Prophet58
noncomputable section
open Real
set_option maxHeartbeats 1000000

namespace Reach
variable {k t : ℕ}

def outer (k t : ℕ) : Prop :=
  k ≤ 4 ∨ t+1-k ≤ 12 ∨ 44*(t+1-k) ≤ k ∨ 5329*(t+1) ≤ k*(t+1-k)

theorem scaled (hk : 1 ≤ k) (ht : k ≤ t) (region : outer k t) :
    5/2*requested k t < IID.ratioInf k t-IID.ratioInf k (t+1) := by
  by_cases hm : t+1-k ≤ 12
  · exact IID.affine_scaled hk ht (by omega)
  by_cases a : k ≤ 4
  · rcases (show k=1 ∨ k=2 ∨ 3 ≤ k by omega) with e|e|e
    · subst k
      exact Affine.original hk ht (Affine.one_selection _ (by omega))
    · subst k
      apply Affine.original hk ht
      rw [show t+1-2=(t-3)+2 by omega]
      exact pair Band.checked (by omega)
    exact three_four (fun _ => IID.three_choice) (fun _ => IID.four_choice) e a ht
  unfold outer at region
  have cases' := ((region.resolve_left a).resolve_left hm)
  apply Affine.original hk ht
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, t=i+j+2 := ⟨t-i-2,by omega⟩
  rw [show i+j+2+1-(i+1)=j+2 by omega] at cases' ⊢
  rcases cases' with h|h
  · by_cases u : j+2 ≤ 19
    · exact Affine.Grid.wide_drop Moment.Jet.checked h (by omega) u
    exact ray Moment.Jet.checked (fun _ => Complex.exists_root) (by omega) h
  exact central Moment.Jet.checked h

end Reach

namespace IID
variable {k t : ℕ}

theorem outer_gap (hk : 1 ≤ k) (ht : k ≤ t) (h : Reach.outer k t) :
    1/(400*(t:ℝ))*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) <
      ratioInf k t-ratioInf k (t+1) :=
  Affine.scale_gap (Reach.scaled hk ht h)

theorem outer_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν]
    (hk : 1 ≤ k) (ht : k ≤ t) (h : Reach.outer k t) :
    1/(400*(t:ℝ))*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) <
      seededValue ν k t-seededValue ν k (t+1) := by
  rw [seeded_original,seeded_original]
  exact outer_gap hk ht h

theorem two_scaled (ht : 2 ≤ t) :
    1/(400*(t:ℝ))*√(2/(((t:ℝ)+1)*((t:ℝ)+1-2))) <
      ratioInf 2 t-ratioInf 2 (t+1) := by
  have h := outer_gap (by decide : 1 ≤ 2) ht (Or.inl (by decide))
  rwa [Nat.cast_ofNat] at h

end IID
end
end Prophet58
