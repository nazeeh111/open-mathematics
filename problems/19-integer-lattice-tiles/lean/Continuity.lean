import RenyiMass
import ScoreIdentity

/-!
Continuity in the observation variable. We work on a compact neighbourhood
of each observation and use a uniform bound on the product with the tile.
In particular all subsequent products of the score and the tilted density
are measurable before we establish their integrability.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace IntegerLatticeTiles

noncomputable section

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

theorem tile_continuous (h : IsIntegerTile K)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F z.1 z.2)) :
    Continuous (fun y => ∫ x in coordinates K, F y x) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hc := coordinates_compact h
  obtain ⟨M,hM⟩ := ((isCompact_closedBall y 1).prod hc).exists_bound_of_continuousOn
    hf.continuousOn
  apply continuousAt_of_dominated (F := F) (bound := fun _ => M)
  · exact Eventually.of_forall fun u =>
      (show Continuous (F u) from hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with u hu
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact hM (u,x) ⟨Metric.ball_subset_closedBall hu,hx⟩
  · exact continuous_const.continuousOn.integrableOn_compact hc
  · exact Eventually.of_forall fun x =>
      (show Continuous (fun u => F u x) from
        hf.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem continuous_weight_pair (t : ℝ) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => weight t z.1 z.2) := by
  simp only [weight_eq,distanceSq]
  fun_prop

theorem continuous_normalizer (h : IsIntegerTile K) (t : ℝ) :
    Continuous (normalizer K t) :=
  tile_continuous h (F := weight t) (continuous_weight_pair t)

theorem continuous_heat (h : IsIntegerTile K) (t : ℝ) :
    Continuous (heatDensity K t) :=
  continuous_const.mul (continuous_normalizer h t)

theorem continuous_tilt (h : IsIntegerTile K) (l t : ℝ) :
    Continuous (tilt K l t) :=
  (continuous_heat h t).rpow_const (fun y => Or.inl (heatDensity_pos h t y).ne')

theorem continuous_info (h : IsIntegerTile K) (t : ℝ) :
    Continuous (information K t) :=
  ((continuous_heat h t).log (fun y => (heatDensity_pos h t y).ne')).neg

theorem continuous_posterior (h : IsIntegerTile K) (t : ℝ) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => posteriorDensity K t z.1 z.2) :=
  (continuous_weight_pair t).div ((continuous_normalizer h t).comp continuous_fst)
    (fun z => (normalizer_pos h t z.1).ne')

theorem continuous_mean (h : IsIntegerTile K) (t : ℝ) (i : Fin n) :
    Continuous (fun y => posteriorMean K t y i) := by
  apply tile_continuous h (F := fun y x => posteriorDensity K t y x * x i)
  exact (continuous_posterior h t).mul ((continuous_apply i).comp continuous_snd)

theorem continuous_variance (h : IsIntegerTile K) (t : ℝ) (i : Fin n) :
    Continuous (fun y => coordinateVariance K t y i) := by
  apply tile_continuous h (F := fun y x =>
    posteriorDensity K t y x * (x i - posteriorMean K t y i)^2)
  exact (continuous_posterior h t).mul ((((continuous_apply i).comp continuous_snd).sub
    ((continuous_mean h t i).comp continuous_fst)).pow 2)

theorem continuous_moment (h : IsIntegerTile K) (t : ℝ) :
    Continuous (fun y => moment K t y y) := by
  apply tile_continuous h (F := fun y x => posteriorDensity K t y x * distanceSq y x)
  refine (continuous_posterior h t).mul ?_
  unfold distanceSq
  fun_prop

#print axioms continuous_moment
#print axioms continuous_variance

end

end IntegerLatticeTiles
