import Prophet58.AffineFinish
import Prophet58.AffineData
import Prophet58.BandData00
import Prophet58.TrioData00
import Prophet58.MomentData

/-! Strict comparison for the first twelve horizon increments, at
every capacity. All numerical tests are proved by kernel reduction. -/
namespace Prophet58
noncomputable section
open Real

theorem Affine.initial {K M : ℕ} (hk : 1 ≤ K) (hm : 1 ≤ M) (hu : M ≤ 12) :
    Affine.Drop K M :=
  Affine.Grid.assemble Moment.Jet.checked Band.checked00 Trio.checked00
    Affine.Grid.grid000 Affine.Grid.grid001 Affine.Grid.cover_all hk hm hu

namespace IID
variable {k T N : ℕ}

theorem affine_scaled (hk : 1 ≤ k) (ht : k ≤ T) (hu : T < k+12) :
    5/2*requested k T < ratioInf k T-ratioInf k (T+1) :=
  Affine.original hk ht (Affine.initial hk (by omega) (by omega))

theorem affine_gap (hk : 1 ≤ k) (ht : k ≤ T) (hu : T < k+12) :
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) <
      ratioInf k T-ratioInf k (T+1) :=
  Affine.scale_gap (affine_scaled hk ht hu)

theorem affine_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ T) (hu : T < k+12) :
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) <
      seededValue ν k T-seededValue ν k (T+1) := by
  rw [seeded_original,seeded_original]
  exact affine_gap hk ht hu

theorem affine_finite (hk : 1 ≤ k) (ht : k ≤ T) (hn : T < N) (hu : N ≤ k+12) :
    (Bulk.bonus k T-Bulk.bonus k N)/2 < ratioInf k T-ratioInf k N :=
  Affine.segment hk ht hn (fun _ l u => affine_scaled hk (ht.trans l) (u.trans_le hu))

end IID
end
end Prophet58
