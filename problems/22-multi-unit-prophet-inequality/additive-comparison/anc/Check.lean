import Prophet58.RegretComplete

/-! The virtual plan and the original infimum use separate sets of laws.
The zero law is included explicitly in the unit-interval comparison. -/
namespace Prophet58.IID
noncomputable section
open Set MeasureTheory

theorem direct_additive {k n : ℕ} {s : ℝ} (hk : 1 ≤ k) (hn : k < n) (hs : s ∈ Icc 0 1) :
    let P := fun L : Law => ∫ w, sSup (topKSums w k) ∂draws L n
    let V := fun L : Law => sSup (rewards L n k)
    let A := sSup (insert (0:ℝ)
      ((fun L => s*P L-V L) '' {L : Law | ∀ᵐ x ∂L.μ, x ≤ 1}))
    IsLeast (Regret.costs (k-1) (n-k-1) s) A ∧
      (A = 0 ↔ s ≤ sInf (range fun L : Law => V L / P L)) :=
  difference_minimum hk hn hs

theorem direct_additive_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k n : ℕ} {s : ℝ}
    (hk : 1 ≤ k) (hn : k < n) (hs : s ∈ Icc 0 1) :
    let P := fun L : Law => ∫ w, sSup (topKSums w k) ∂draws L n
    let V := fun L : Law => sSup (seededRewards ν L n k)
    let A := sSup (insert (0:ℝ)
      ((fun L => s*P L-V L) '' {L : Law | ∀ᵐ x ∂L.μ, x ≤ 1}))
    IsLeast (Regret.costs (k-1) (n-k-1) s) A ∧
      (A = 0 ↔ s ≤ sInf (range fun L : Law => V L / P L)) :=
  difference_seeded ν hk hn hs

end
end Prophet58.IID

#check Prophet58.IID.direct_additive
#check Prophet58.IID.direct_additive_private
#check Prophet58.IID.additive_exact
#check Prophet58.Regret.criterion

#print axioms Prophet58.IID.direct_additive
#print axioms Prophet58.IID.direct_additive_private
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original
#print axioms Prophet58.Regret.mean_le
#print axioms Prophet58.Regret.bounded_gaps
#print axioms Prophet58.Regret.zero_le
#print axioms Prophet58.Regret.test
#print axioms Prophet58.Regret.level_one
#print axioms Prophet58.Regret.level_zero
#print axioms Prophet58.Regret.integral_one
#print axioms Prophet58.Regret.Profile.step_upper
#print axioms Prophet58.Regret.Profile.step_nn
#print axioms Prophet58.Regret.Profile.step_mono
#print axioms Prophet58.Regret.Profile.total_step
#print axioms Prophet58.Regret.Profile.last_node
#print axioms Prophet58.Regret.Profile.sample_total
#print axioms Prophet58.Regret.Profile.mean
#print axioms Prophet58.Regret.Profile.online_upper
#print axioms Prophet58.Regret.Profile.step_bound
#print axioms Prophet58.Regret.Profile.sample_bounded
#print axioms Prophet58.Regret.Profile.minor_cont
#print axioms Prophet58.Regret.Profile.minor_range
#print axioms Prophet58.Regret.Profile.minor_bound
#print axioms Prophet58.Regret.Profile.minor_point
#print axioms Prophet58.Regret.Profile.bound
#print axioms Prophet58.Regret.pool_layers
#print axioms Prophet58.Regret.after_le
#print axioms Prophet58.Regret.weak_law
#print axioms Prophet58.Regret.weak
#print axioms Prophet58.Regret.roof_mono
#print axioms Prophet58.Regret.capped_profile
#print axioms Prophet58.Regret.negative
#print axioms Prophet58.Regret.dual
#print axioms Prophet58.Regret.scale_pool
#print axioms Prophet58.Regret.cap_dual
#print axioms Prophet58.Regret.payable_cap
#print axioms Prophet58.Regret.cofinal
#print axioms Prophet58.Regret.balance
#print axioms Prophet58.Regret.ordered
#print axioms Prophet58.Regret.moments
#print axioms Prophet58.Regret.avg_unit
#print axioms Prophet58.Regret.avg_total
#print axioms Prophet58.Regret.linear
#print axioms Prophet58.Regret.on_cells
#print axioms Prophet58.Regret.support
#print axioms Prophet58.Regret.entry
#print axioms Prophet58.Regret.realization
#print axioms Prophet58.Regret.Allocation.rates_in
#print axioms Prophet58.Regret.Allocation.local_mean
#print axioms Prophet58.Regret.Allocation.compute
#print axioms Prophet58.Regret.attain
#print axioms Prophet58.Regret.minimum
#print axioms Prophet58.Regret.records
#print axioms Prophet58.Regret.excess
#print axioms Prophet58.Regret.no_gap
#print axioms Prophet58.Regret.ratio
#print axioms Prophet58.Regret.criterion
#print axioms Prophet58.IID.difference_eq
#print axioms Prophet58.IID.difference_minimum
#print axioms Prophet58.IID.difference_seeded
#print axioms Prophet58.IID.additive_exact
