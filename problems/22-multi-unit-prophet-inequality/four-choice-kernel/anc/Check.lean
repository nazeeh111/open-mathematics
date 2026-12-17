import Prophet58.QuartComplete

/-! Direct statements at the two separate law infima. -/
namespace Prophet58.IID
noncomputable section
open Filter Topology MeasureTheory Set

def decisionValue (n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n 4) / (∫ w, sSup (topKSums w 4) ∂draws L n))

theorem decisionValue_eq : decisionValue = ratioInf 4 := by
  funext n
  simp only [decisionValue,ratioInf,rewards_eq]

variable {T : ℕ}

theorem direct_drop (h : 4 ≤ T) :
    1/(50*T*(T-3:ℝ)) < decisionValue T-decisionValue (T+1) := by
  rw [decisionValue_eq]
  exact four_choice h

theorem direct_finite (h : 4 ≤ T) (u : T ≤ 118) :
    1/(16*T*(T-3:ℝ)) < decisionValue T-decisionValue (T+1) := by
  rw [decisionValue_eq]
  exact four_finite h u

theorem direct_first :
    1/16 < 4*(decisionValue 4-decisionValue 5) ∧
      4*(decisionValue 4-decisionValue 5) < 1/8 := by
  rw [decisionValue_eq]
  exact four_first

theorem direct_limit :
    let b := ⨅ i : ℕ, decisionValue (4+i)
    StrictAnti (fun i : ℕ => decisionValue (4+i)) ∧
    Tendsto decisionValue atTop (𝓝 b) ∧
    ∀ T : ℕ, 4 ≤ T → b + (1/(150*((T:ℝ)-3)) + 1/(150*((T:ℝ)-2)) +
      1/(150*((T:ℝ)-1))) < decisionValue T := by
  rw [decisionValue_eq]
  exact four_limit

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (h : 4 ≤ T) :
    let v := fun n : ℕ => sInf (range fun L : Law =>
      sSup (seededRewards ν L n 4) / (∫ w, sSup (topKSums w 4) ∂draws L n))
    1/(50*T*(T-3:ℝ)) < v T-v (T+1) := four_seeded ν h

end
end Prophet58.IID

#check Prophet58.IID.direct_drop
#check Prophet58.IID.direct_finite
#check Prophet58.IID.direct_first
#check Prophet58.IID.direct_limit
#check Prophet58.IID.direct_seeded
#check Prophet58.IID.four_choice
#check Prophet58.IID.four_finite
#check Prophet58.IID.four_first
#check Prophet58.IID.four_decreasing
#check Prophet58.IID.four_requested
#check Prophet58.IID.four_seeded
#check Prophet58.IID.four_limit

#print axioms Prophet58.IID.direct_drop
#print axioms Prophet58.IID.direct_finite
#print axioms Prophet58.IID.direct_first
#print axioms Prophet58.IID.direct_limit
#print axioms Prophet58.IID.direct_seeded
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Calibration.comparison
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.Moment.estimate_bound
#print axioms Prophet58.Quart.mass_deriv
#print axioms Prophet58.Quart.moment_deriv
#print axioms Prophet58.Quart.square_deriv
#print axioms Prophet58.Quart.second_hinge
#print axioms Prophet58.Quart.mass_formula
#print axioms Prophet58.Quart.take_formula
#print axioms Prophet58.Quart.valid
#print axioms Prophet58.Quart.difference
#print axioms Prophet58.Quart.pieces
#print axioms Prophet58.Quart.sum_eq
#print axioms Prophet58.Quart.Flow.induct
#print axioms Prophet58.Quart.charges
#print axioms Prophet58.Quart.tile_credit
#print axioms Prophet58.Quart.materialize
#print axioms Prophet58.Quart.shifted
#print axioms Prophet58.Quart.payment_lower
#print axioms Prophet58.Quart.payment_upper
#print axioms Prophet58.Quart.budget
#print axioms Prophet58.Quart.cut_budget
#print axioms Prophet58.Quart.lower
#print axioms Prophet58.Quart.upper
#print axioms Prophet58.Quart.estimates
#print axioms Prophet58.Quart.enclose
#print axioms Prophet58.Quart.separation
#print axioms Prophet58.Quart.checked
#print axioms Prophet58.Quart.initial
#print axioms Prophet58.Quart.compare
#print axioms Prophet58.Rebate.short_jump
#print axioms Prophet58.Rebate.spatial
#print axioms Prophet58.Strip.temporal
#print axioms Prophet58.Rebate.unit_price
#print axioms Prophet58.Rebate.terminal
#print axioms Prophet58.Rebate.discounted
#print axioms Prophet58.Rebate.excess_bound
#print axioms Prophet58.Rebate.cost_test
#print axioms Prophet58.Rebate.vertex
#print axioms Prophet58.Rebate.verified.tests
#print axioms Prophet58.Rebate.verified.conv
#print axioms Prophet58.Rebate.cap_form
#print axioms Prophet58.Rebate.Model.boundary
#print axioms Prophet58.Rebate.Model.root
#print axioms Prophet58.Rebate.clock_lower
#print axioms Prophet58.Rebate.gate
#print axioms Prophet58.Rebate.local_prices
#print axioms Prophet58.Rebate.Model.interior
#print axioms Prophet58.Rebate.admissible
#print axioms Prophet58.Rebate.Model.walk
#print axioms Prophet58.Rebate.complete
#print axioms Prophet58.Rebate.net_bound
#print axioms Prophet58.Rebate.allocation
#print axioms Prophet58.Rebate.floor_estimate
#print axioms Prophet58.Rebate.loss
#print axioms Prophet58.Rebate.bracket_fee
#print axioms Prophet58.Rebate.beta_bound
#print axioms Prophet58.Rebate.pooled
#print axioms Prophet58.Rebate.slack
#print axioms Prophet58.Rebate.beyond
#print axioms Prophet58.Rebate.drop
#print axioms Prophet58.Rebate.difference
#print axioms Prophet58.Rebate.long_run
#print axioms Prophet58.IID.four_choice
#print axioms Prophet58.IID.four_finite
#print axioms Prophet58.IID.four_first
#print axioms Prophet58.IID.four_decreasing
#print axioms Prophet58.IID.four_requested
#print axioms Prophet58.IID.four_seeded
#print axioms Prophet58.IID.four_limit
