import Prophet58.ReachComplete

/-! The adjacent comparison under both formulations of private randomness.
The infima and the parameter ranges are written out here. -/
namespace Prophet58.IID
noncomputable section
open Set Real MeasureTheory

theorem direct_outer {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T)
    (hn : k ≤ 4 ∨ T+1-k ≤ 12 ∨ 44*(T+1-k) ≤ k ∨ 5329*(T+1) ≤ k*(T+1-k)) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (rewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) < v T-v (T+1) :=
  outer_gap hk ht hn

theorem direct_outer_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k T : ℕ} (hk : 1 ≤ k) (ht : k ≤ T)
    (hn : k ≤ 4 ∨ T+1-k ≤ 12 ∨ 44*(T+1-k) ≤ k ∨ 5329*(T+1) ≤ k*(T+1-k)) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))
    1/(400*(T:ℝ))*√(k/(((T:ℝ)+1)*((T:ℝ)+1-k))) < v T-v (T+1) :=
  outer_seeded ν hk ht hn

theorem direct_two_scaled {T : ℕ} (ht : 2 ≤ T) :
    let v := fun n => sInf (range fun L : Law =>
      sSup (rewards L n 2) / (∫ w, sSup (topKSums w 2) ∂draws L n))
    1/(400*(T:ℝ))*√(2/(((T:ℝ)+1)*((T:ℝ)+1-2))) < v T-v (T+1) :=
  two_scaled ht

end
end Prophet58.IID

#check Prophet58.IID.direct_outer
#check Prophet58.IID.direct_outer_private
#check Prophet58.IID.direct_two_scaled
#check Prophet58.Reach.allowed_rectangle
#check Prophet58.IID.outer_gap
#check Prophet58.IID.outer_seeded

#print axioms Prophet58.IID.direct_outer
#print axioms Prophet58.IID.direct_outer_private
#print axioms Prophet58.IID.direct_two_scaled
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.IID.one_choice
#print axioms Prophet58.IID.two_choice
#print axioms Prophet58.IID.three_choice
#print axioms Prophet58.IID.four_choice
#print axioms Prophet58.IID.affine_gap
#print axioms Prophet58.Heat.margin
#print axioms Prophet58.IID.coin_bound
#print axioms Prophet58.Affine.Grid.tail15_ok
#print axioms Prophet58.Affine.Grid.tail15_root
#print axioms Prophet58.Affine.Grid.tail16_ok
#print axioms Prophet58.Affine.Grid.tail16_root
#print axioms Prophet58.Affine.Grid.tail17_ok
#print axioms Prophet58.Affine.Grid.tail17_root
#print axioms Prophet58.Affine.Grid.tail18_ok
#print axioms Prophet58.Affine.Grid.tail18_root
#print axioms Prophet58.Affine.Grid.tail19_ok
#print axioms Prophet58.Affine.Grid.tail19_root
#print axioms Prophet58.Reach.scaled
#print axioms Prophet58.IID.outer_gap
#print axioms Prophet58.IID.outer_seeded
#print axioms Prophet58.IID.two_scaled
#print axioms Prophet58.Reach.mid_pair
#print axioms Prophet58.Reach.pair
#print axioms Prophet58.Reach.few
#print axioms Prophet58.Reach.three_four
#print axioms Prophet58.Reach.budget_value
#print axioms Prophet58.Reach.budget_mono
#print axioms Prophet58.Reach.allowed_right
#print axioms Prophet58.Reach.allowed_rectangle
#print axioms Prophet58.Reach.tangent
#print axioms Prophet58.Reach.label_charge
#print axioms Prophet58.Reach.charged
#print axioms Prophet58.Reach.pool_bound
#print axioms Prophet58.Reach.pair_surplus
#print axioms Prophet58.Reach.pair_scaled
#print axioms Prophet58.Reach.ray_scalar
#print axioms Prophet58.Reach.ray
#print axioms Prophet58.Reach.central
#print axioms Prophet58.Affine.Grid.wide_span
#print axioms Prophet58.Affine.Grid.wide_drop
