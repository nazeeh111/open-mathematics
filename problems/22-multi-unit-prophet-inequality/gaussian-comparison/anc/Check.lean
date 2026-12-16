import Prophet58.HeatComplete

/-! Application to the original infimum over laws on real observations. -/
namespace Prophet58.IID
noncomputable section
open Real MeasureTheory Set Filter Topology

def directValue (k n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))

theorem direct_value (k n : ℕ) : directValue k n = ratioInf k n := by
  simp only [directValue,ratioInf,rewards_eq]

variable {k n : ℕ}

theorem direct_heat (hk : 0 < k) (hn : k ≤ n)
    (h : 2500*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    69/10000*√(k*((n:ℝ)+1-k)/((n:ℝ)+1))-32/100 <
      ((n:ℝ)+1-k)*n*(directValue k n-directValue k (n+1)) := by
  have t := (Nat.cast_le (α := ℝ)).mpr hn
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
  have q : 0 < (n:ℝ)+1-k := by linarith only [t]
  rw [direct_value,direct_value,← div_lt_iff₀' (mul_pos q p)]
  exact heat_bound hk hn h

theorem direct_uniform (hk : 0 < k) (hn : k ≤ n)
    (h : 2500*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    let D := √(k*((n:ℝ)+1-k)/((n:ℝ)+1))
    D/2000 ≤ 69/10000*D-32/100 ∧
    D/2000 < ((n:ℝ)+1-k)*n*(directValue k n-directValue k (n+1)) := by
  have t : 50 ≤ √(k*((n:ℝ)+1-k)/((n:ℝ)+1)) :=
    Heat.broad (k := k) (T := n) h
  dsimp only
  constructor
  · linarith only [t]
  · exact lt_of_le_of_lt (by linarith only [t]) (direct_heat hk hn h)

theorem direct_seed {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 0 < k) (hn : k ≤ n)
    (h : 2500*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    let v := fun t : ℕ => sInf (range fun L : Law =>
      sSup (seededRewards ν L t k) / (∫ w, sSup (topKSums w k) ∂draws L t))
    69/10000*√(k*((n:ℝ)+1-k)/((n:ℝ)+1))-32/100 <
      ((n:ℝ)+1-k)*n*(v n-v (n+1)) := by
  change _ < _ * (seededValue ν k n-seededValue ν k (n+1))
  rw [seeded_original,seeded_original,← direct_value,← direct_value]
  exact direct_heat hk hn h

theorem direct_bonus (hk : 0 < k) (hn : k ≤ n)
    (h : 2500*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    let L := ⨅ i : ℕ, directValue k (n+i)
    StrictAnti (fun i : ℕ => directValue k (n+i)) ∧
    Tendsto (directValue k) atTop (𝓝 L) ∧
    L+(138/10000*√(k:ℝ)/(n*(1+√(1-k/((n:ℝ)+1))))-
      32/100/((k:ℝ)-1)*(∑ i ∈ Finset.range (k-1), 1/((n:ℝ)-1-i))) <
        directValue k n := by
  have v : directValue k = ratioInf k := funext (direct_value k)
  rw [v]
  have d := heat_limit hk hn h
  unfold Heat.correction Bulk.bonus Bulk.endRate Heat.window at d
  rw [show 1-(k:ℝ)/((n:ℝ)+1)=((n:ℝ)+1-k)/((n:ℝ)+1) by field_simp]
  dsimp only at d ⊢
  refine ⟨d.1,d.2.1,?_⟩
  convert d.2.2 using 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

end
end Prophet58.IID

#check Prophet58.IID.direct_heat
#check Prophet58.IID.direct_uniform
#check Prophet58.IID.direct_seed
#check Prophet58.IID.direct_bonus
#check Prophet58.IID.heat_bound
#check Prophet58.IID.heat_limit

#print axioms Prophet58.IID.direct_heat
#print axioms Prophet58.IID.direct_uniform
#print axioms Prophet58.IID.direct_seed
#print axioms Prophet58.IID.direct_bonus
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Calibration.tilt
#print axioms Prophet58.Calibration.comparison
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.Moment.loss
#print axioms Prophet58.Bulk.clock_step
#print axioms Prophet58.Bulk.area_le
#print axioms Prophet58.Bulk.increment_bound
#print axioms Prophet58.Heat.order
#print axioms Prophet58.Heat.upper2
#print axioms Prophet58.Heat.upper4
#print axioms Prophet58.Heat.call_v
#print axioms Prophet58.Heat.phi_v
#print axioms Prophet58.Heat.slope_bound
#print axioms Prophet58.Heat.bend_bound
#print axioms Prophet58.Heat.terminal
#print axioms Prophet58.Heat.density_step
#print axioms Prophet58.Heat.spatial
#print axioms Prophet58.Heat.recent
#print axioms Prophet58.Heat.temporal
#print axioms Prophet58.Heat.cubic
#print axioms Prophet58.Heat.fourth
#print axioms Prophet58.Heat.skew
#print axioms Prophet58.Heat.one_step
#print axioms Prophet58.Heat.two_steps
#print axioms Prophet58.Heat.cap_gradient
#print axioms Prophet58.Heat.excess
#print axioms Prophet58.Heat.mult_bounds
#print axioms Prophet58.Heat.level_step
#print axioms Prophet58.Heat.reserve_change
#print axioms Prophet58.Heat.init_width
#print axioms Prophet58.Heat.root_cost
#print axioms Prophet58.Heat.slack
#print axioms Prophet58.Heat.central_step
#print axioms Prophet58.Heat.fourth_central
#print axioms Prophet58.Heat.hinge
#print axioms Prophet58.Heat.tariff
#print axioms Prophet58.Heat.price_bound
#print axioms Prophet58.Heat.pool
#print axioms Prophet58.Heat.local_comparison
#print axioms Prophet58.Heat.step
#print axioms Prophet58.Heat.obstacle
#print axioms Prophet58.Heat.walk
#print axioms Prophet58.Heat.loss_bound
#print axioms Prophet58.Heat.cost_bound
#print axioms Prophet58.Heat.margin
#print axioms Prophet58.Heat.explicit
#print axioms Prophet58.Heat.result
#print axioms Prophet58.Heat.persist
#print axioms Prophet58.Heat.budgets
#print axioms Prophet58.Heat.move
#print axioms Prophet58.Heat.correct_step
#print axioms Prophet58.Heat.window_zero
#print axioms Prophet58.Heat.conclusion
#print axioms Prophet58.IID.heat_bound
#print axioms Prophet58.IID.heat_seeded
#print axioms Prophet58.IID.heat_decreasing
#print axioms Prophet58.IID.heat_limit
