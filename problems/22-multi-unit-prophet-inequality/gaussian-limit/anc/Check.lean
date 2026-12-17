import Prophet58.VirtualComplete

/-! Read the finite bounds directly on suprema of admissible rewards
and integrals of top-k sums. The two horizons minimize independently. -/
namespace Prophet58.IID
noncomputable section
open Real Set MeasureTheory Virtual

def testedValue (k n : ℕ) := sInf (range fun L : Law =>
    sSup (rewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))

variable {k n N : ℕ}

theorem direct_record (i j : ℕ) :
    (i+1:ℝ)*(1-testedValue (i+1) (i+j+3)) ∈ records i j := by
  change (i+1:ℝ)*(1-ratioInf (i+1) (i+j+3)) ∈ records i j
  rw [original (by omega : i+1 ≤ i+j+3)]
  exact cost_record i j

theorem direct_loss (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    let d := √((k:ℝ)*(N-k:ℝ)/N)
    let e := sInf (records (k-1) (N-k-2))
    let c := (k:ℝ)*(1-testedValue k N)
    0 ≤ e ∧ e ≤ c ∧ c ≤ min (d/2) (e+√d) := by
  exact virtual_loss hk hn

theorem direct_seed {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (hn : k+2 ≤ N) :
    let d := √((k:ℝ)*(N-k:ℝ)/N)
    let e := sInf (records (k-1) (N-k-2))
    let v := sInf (range fun L : Law =>
      sSup (seededRewards ν L N k) / (∫ w, sSup (topKSums w k) ∂draws L N))
    0 ≤ e ∧ e ≤ (k:ℝ)*(1-v) ∧ (k:ℝ)*(1-v) ≤ min (d/2) (e+√d) := by
  exact virtual_seeded ν hk hn

theorem direct_change (hk : 1 ≤ k) (hn : k+2 ≤ n) (hN : k+2 ≤ N) :
    let v := (k:ℝ)*(testedValue k n-testedValue k N)
    let c := excess k N-excess k n
    c-√(size k n) ≤ v ∧ v ≤ c+√(size k N) := by
  exact virtual_change hk hn hN

end
end Prophet58.IID

#check Prophet58.IID.direct_record
#check Prophet58.IID.direct_loss
#check Prophet58.IID.direct_seed
#check Prophet58.IID.direct_change
#check Prophet58.Virtual.records
#check Prophet58.Virtual.Plan
#check Prophet58.Virtual.Below
#check Prophet58.IID.virtual_loss
#check Prophet58.IID.virtual_change

#print axioms Prophet58.IID.direct_record
#print axioms Prophet58.IID.direct_loss
#print axioms Prophet58.IID.direct_seed
#print axioms Prophet58.IID.direct_change
#print axioms Prophet58.IID.optimal
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.calibration
#print axioms Prophet58.exact_masses
#print axioms Prophet58.Virtual.zero_mass
#print axioms Prophet58.Virtual.point_mass
#print axioms Prophet58.Virtual.blend_mass
#print axioms Prophet58.Virtual.node_mass
#print axioms Prophet58.Virtual.total_mass
#print axioms Prophet58.Virtual.Plan.mass
#print axioms Prophet58.Virtual.Plan.length
#print axioms Prophet58.Virtual.Mass.sub
#print axioms Prophet58.Virtual.Mass.const
#print axioms Prophet58.Virtual.Mass.mono
#print axioms Prophet58.Virtual.Plan.uniform
#print axioms Prophet58.Virtual.Plan.online_bound
#print axioms Prophet58.Virtual.Plan.layers
#print axioms Prophet58.Virtual.Plan.guarantee
#print axioms Prophet58.Virtual.Units.sq_le
#print axioms Prophet58.Virtual.Units.variance
#print axioms Prophet58.Virtual.Units.slope
#print axioms Prophet58.Virtual.Units.radius
#print axioms Prophet58.Virtual.Units.range
#print axioms Prophet58.Virtual.Mass.young
#print axioms Prophet58.Virtual.truncate_sq
#print axioms Prophet58.Virtual.included
#print axioms Prophet58.Virtual.time_estimate
#print axioms Prophet58.Virtual.center
#print axioms Prophet58.Virtual.live_level
#print axioms Prophet58.Virtual.Test.label
#print axioms Prophet58.Virtual.affine_avg
#print axioms Prophet58.Virtual.Test.pool
#print axioms Prophet58.Virtual.id_test
#print axioms Prophet58.Virtual.sq_test
#print axioms Prophet58.Virtual.cut_test
#print axioms Prophet58.Virtual.Below.mean
#print axioms Prophet58.Virtual.Below.layers
#print axioms Prophet58.Virtual.variance_beta
#print axioms Prophet58.Virtual.extend_plan
#print axioms Prophet58.Virtual.Plan.past_nonneg
#print axioms Prophet58.Virtual.cost_record
#print axioms Prophet58.Virtual.lower
#print axioms Prophet58.Virtual.fixed_plan
#print axioms Prophet58.Virtual.cap_le_slots
#print axioms Prophet58.Virtual.fixed_guarantee
#print axioms Prophet58.Virtual.plain_inequality
#print axioms Prophet58.Virtual.spread_control
#print axioms Prophet58.Virtual.static
#print axioms Prophet58.Virtual.compatible
#print axioms Prophet58.Virtual.bound_plan
#print axioms Prophet58.Virtual.bound_record
#print axioms Prophet58.Virtual.upper
#print axioms Prophet58.Virtual.nonnegative
#print axioms Prophet58.Virtual.comparison
#print axioms Prophet58.Virtual.parameters
#print axioms Prophet58.Virtual.exact_size
#print axioms Prophet58.Virtual.exact_excess
#print axioms Prophet58.Virtual.finite
#print axioms Prophet58.IID.virtual_loss
#print axioms Prophet58.IID.virtual_seeded
#print axioms Prophet58.IID.virtual_change
