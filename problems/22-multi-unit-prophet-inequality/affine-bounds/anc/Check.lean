import Prophet58.AffineComplete

/-! The original reward suprema and the claimed inequalities.
The same seed law appears at both horizons. -/
namespace Prophet58.IID
noncomputable section
open Real MeasureTheory Set

def eventRatio (k T : ℕ) := sInf (range fun F : Law =>
  sSup (decisionRewards F T k) / (∫ w, sSup (topKSums w k) ∂draws F T))

theorem eventRatio_eq (k T : ℕ) : eventRatio k T = ratioInf k T := by
  simp only [eventRatio,ratioInf,rewards_eq]

variable {k T N : ℕ}

theorem direct_gap (hk : 1 ≤ k) (hn : k ≤ T) (hu : T < k+12) :
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) <
      eventRatio k T - eventRatio k (T+1) := by
  rw [eventRatio_eq,eventRatio_eq]
  exact affine_gap hk hn hu

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (hn : k ≤ T) (hu : T < k+12) :
    let v := fun n : ℕ => sInf (range fun F : Law =>
      sSup (seededRewards ν F n k) / (∫ w, sSup (topKSums w k) ∂draws F n))
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) < v T - v (T+1) :=
  affine_seeded ν hk hn hu

def offset (k T : ℕ) :=
  √(k:ℝ)/(200*(T:ℝ)*(1+√(1-k/((T:ℝ)+1))))

theorem offset_eq (k T : ℕ) : offset k T = Bulk.bonus k T/2 := by
  unfold offset Bulk.bonus Bulk.endRate
  rw [show 1-(k:ℝ)/((T:ℝ)+1)=((T:ℝ)+1-k)/((T:ℝ)+1) by field_simp]
  ring

theorem direct_finite (hk : 1 ≤ k) (hn : k ≤ T) (ht : T < N) (hu : N ≤ k+12) :
    offset k T-offset k N < eventRatio k T-eventRatio k N := by
  rw [offset_eq,offset_eq,eventRatio_eq,eventRatio_eq,← sub_div]
  exact affine_finite hk hn ht hu

theorem direct_seeded_finite {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (hn : k ≤ T) (ht : T < N) (hu : N ≤ k+12) :
    let v := fun n : ℕ => sInf (range fun F : Law =>
      sSup (seededRewards ν F n k) / (∫ w, sSup (topKSums w k) ∂draws F n))
    offset k T-offset k N < v T - v N := by
  change offset k T-offset k N < seededValue ν k T-seededValue ν k N
  rw [seeded_original,seeded_original,offset_eq,offset_eq,← sub_div]
  exact affine_finite hk hn ht hu

end
end Prophet58.IID

#check Prophet58.IID.direct_gap
#check Prophet58.IID.direct_seeded
#check Prophet58.IID.direct_finite
#check Prophet58.IID.direct_seeded_finite
#check Prophet58.IID.affine_gap
#check Prophet58.Affine.Program.bound
#check Prophet58.Affine.Grid.Data.total

#print axioms Prophet58.IID.direct_gap
#print axioms Prophet58.IID.direct_seeded
#print axioms Prophet58.IID.direct_finite
#print axioms Prophet58.IID.direct_seeded_finite
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Calibration.tail_identity
#print axioms Prophet58.Calibration.comparison
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.Moment.estimate_bound
#print axioms Prophet58.Second.loss
#print axioms Prophet58.Third.loss_two
#print axioms Prophet58.Third.loss
#print axioms Prophet58.Band.checked00
#print axioms Prophet58.Trio.checked00
#print axioms Prophet58.Trio.comparison
#print axioms Prophet58.Mesh.drop
#print axioms Prophet58.First.drop
#print axioms Prophet58.Affine.convex
#print axioms Prophet58.Affine.lift_pair
#print axioms Prophet58.Affine.shift
#print axioms Prophet58.Affine.crossing
#print axioms Prophet58.Affine.propagate
#print axioms Prophet58.Affine.parametrization
#print axioms Prophet58.Affine.origin
#print axioms Prophet58.Affine.Program.envelope
#print axioms Prophet58.Affine.Program.bound
#print axioms Prophet58.Affine.stencil.tested
#print axioms Prophet58.Affine.interpolate_test
#print axioms Prophet58.Affine.one_knot
#print axioms Prophet58.Affine.free_bound
#print axioms Prophet58.Affine.Grid.Data.pass
#print axioms Prophet58.Affine.Grid.Data.usable
#print axioms Prophet58.Affine.Grid.Data.total
#print axioms Prophet58.Affine.next_rejection
#print axioms Prophet58.Affine.next_selection
#print axioms Prophet58.Affine.tail_anti
#print axioms Prophet58.Affine.tail_mono
#print axioms Prophet58.Affine.Grid.exact_mass
#print axioms Prophet58.Affine.Grid.integral_price
#print axioms Prophet58.Affine.Grid.cutoff
#print axioms Prophet58.Affine.Grid.cost_bound
#print axioms Prophet58.Affine.allowed_mono
#print axioms Prophet58.Affine.Grid.margin_bound
#print axioms Prophet58.Affine.Grid.margin_all
#print axioms Prophet58.Affine.Grid.second
#print axioms Prophet58.Affine.Grid.third
#print axioms Prophet58.Affine.transfer
#print axioms Prophet58.Affine.pairwise_gap
#print axioms Prophet58.Affine.two
#print axioms Prophet58.Affine.three
#print axioms Prophet58.Affine.Grid.apply_span
#print axioms Prophet58.Affine.Grid.join
#print axioms Prophet58.Affine.Grid.assemble
#print axioms Prophet58.Affine.Grid.cover_all
#print axioms Prophet58.Affine.original
#print axioms Prophet58.Affine.segment
#print axioms Prophet58.Affine.initial
#print axioms Prophet58.IID.affine_scaled
#print axioms Prophet58.IID.affine_gap
#print axioms Prophet58.IID.affine_seeded
#print axioms Prophet58.IID.affine_finite
