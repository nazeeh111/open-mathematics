import Prophet58.SkewFinal

/-! Direct checks of quantitative statements, the comparison for all
capacities at long horizons, and the exact finite reduction. -/
namespace Prophet58.Skew
noncomputable section
open IID Real Filter Topology MeasureTheory

attribute [local irreducible] Skew.residual Dilation.budget
variable {k n : ℕ}

theorem direct_gain (hk : 1 ≤ k) (ht : k ≤ n) (h : 625*(n+1) ≤ k*(n+1-k)) :
    (59/10000*√(k*((n:ℝ)+1-k)/((n:ℝ)+1))-144/1000) / (((n:ℝ)+1-k)*n) <
      ratioInf k n - ratioInf k (n+1) :=
  skew_bound hk ht ((natural_iff ht).mpr h)

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ n) (h : 625*(n+1) ≤ k*(n+1-k)) :
    (59/10000*√(k*((n:ℝ)+1-k)/((n:ℝ)+1))-144/1000) / (((n:ℝ)+1-k)*n) <
      seededValue ν k n - seededValue ν k (n+1) :=
  skew_seeded ν hk ht ((natural_iff ht).mpr h)

theorem direct_scaled (hk : 1 ≤ k) (ht : k ≤ n) (h : 625*(n+1) ≤ k*(n+1-k)) :
    let D := √(k*((n:ℝ)+1-k)/((n:ℝ)+1))
    14/100000*D ≤ 59/10000*D-144/1000 ∧
    59/10000*D-144/1000 < ((n:ℝ)+1-k)*n*(ratioInf k n-ratioInf k (n+1)) := by
  have p : 0 < (n:ℝ)+1-k := by linarith only [(Nat.cast_le (α:=ℝ)).mpr ht]
  have t : 0 < (n:ℝ) := Nat.cast_pos.mpr (show 0 < n by omega)
  have b := broad ((natural_iff ht).mpr h)
  unfold size at b
  dsimp only
  refine ⟨by linarith only [b],?_⟩
  rw [mul_comm (((n:ℝ)+1-k)*n)]
  exact (div_lt_iff₀ (mul_pos p t)).mp (direct_gain hk ht h)

theorem direct_strong (hk : 1 ≤ k) (ht : k ≤ n) (h : 1849*(n+1) ≤ k*(n+1-k)) :
    1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n - ratioInf k (n+1) := by
  apply strong hk ht
  have d : k ≤ n+1 := by omega
  rw [← Nat.cast_le (α:=ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub d,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  exact h

theorem direct_limit (hk : 1 ≤ k) (ht : k ≤ n) (h : 625*(n+1) ≤ k*(n+1-k)) :
    let L := ⨅ i : ℕ, ratioInf k (n+i)
    StrictAnti (fun i : ℕ => ratioInf k (n+i)) ∧
    Tendsto (ratioInf k) atTop (𝓝 L) ∧
    L + (59/50*Bulk.bonus k n-144/1000*Heat.window k n) < ratioInf k n :=
  skew_limit hk ht ((natural_iff ht).mpr h)

theorem direct_long (hk : 1 ≤ k) (ht : k ≤ n) (h : 24245 ≤ n+1 ∨ 23603 ≤ n+1-k) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) :=
  skew_long hk ht h

theorem direct_outside (hk : 1 ≤ k) (ht : k ≤ n)
    (a : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ Skew.residual) :
    ratioInf k (n+1) < ratioInf k n :=
  skew_outside hk ht a

theorem direct_reduction :
    Skew.residual.card = 12743538 ∧
    (∀ k m : ℕ, (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual ↔
      18 ≤ m ∧ m < 125000 ∧ 5 ≤ k ∧ k < 44*m ∧
      (k < 8*m ∨ (m < 57 ∧ k < 8*m+640)) ∧
      k*m < 625*(k+m) ∧ (2616 < k ∨ m < Dilation.budget k)) ∧
    ((∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ k m : ℕ, (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1))) :=
  ⟨card_residual,fun _ _ => mem_residual,skew_reduction⟩

theorem direct_ends :
    (∀ k m : ℕ, (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual →
      k ≤ 5623 ∧ m ≤ 23602 ∧ k+m ≤ 24244) ∧
    (⟨5623,703⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual ∧
    (⟨642,23602⟩ : Σ _k : ℕ, ℕ) ∈ Skew.residual :=
  ⟨fun _ _ v => limits (mem_residual.mp v),
    mem_residual.mpr ends.1,mem_residual.mpr ends.2⟩

end
end Prophet58.Skew

#check Prophet58.Skew.direct_gain
#check Prophet58.Skew.direct_seeded
#check Prophet58.Skew.direct_scaled
#check Prophet58.Skew.direct_strong
#check Prophet58.Skew.direct_limit
#check Prophet58.Skew.direct_long
#check Prophet58.Skew.direct_outside
#check Prophet58.Skew.direct_reduction
#check Prophet58.Skew.direct_ends

#print axioms Prophet58.Skew.direct_gain
#print axioms Prophet58.Skew.direct_seeded
#print axioms Prophet58.Skew.direct_scaled
#print axioms Prophet58.Skew.direct_strong
#print axioms Prophet58.Skew.direct_limit
#print axioms Prophet58.Skew.direct_long
#print axioms Prophet58.Skew.direct_outside
#print axioms Prophet58.Skew.direct_reduction
#print axioms Prophet58.Skew.direct_ends
#print axioms Prophet58.Skew.persist
#print axioms Prophet58.Skew.budgets
#print axioms Prophet58.Skew.broad
#print axioms Prophet58.Skew.min_k
#print axioms Prophet58.Skew.positive
#print axioms Prophet58.Skew.correct_step
#print axioms Prophet58.Skew.conclusion
#print axioms Prophet58.Skew.signed_bound
#print axioms Prophet58.Skew.mass_pos
#print axioms Prophet58.Skew.riseA
#print axioms Prophet58.Skew.riseB
#print axioms Prophet58.Skew.variation
#print axioms Prophet58.Skew.span
#print axioms Prophet58.Skew.field_cont
#print axioms Prophet58.Skew.total
#print axioms Prophet58.Skew.integral_nn
#print axioms Prophet58.Skew.integral_min
#print axioms Prophet58.Skew.slack_nn
#print axioms Prophet58.Skew.local_slack
#print axioms Prophet58.Skew.compare
#print axioms Prophet58.Skew.fourth
#print axioms Prophet58.Skew.h3_d
#print axioms Prophet58.Skew.h4_d
#print axioms Prophet58.Skew.bend_x
#print axioms Prophet58.Skew.d3_x
#print axioms Prophet58.Skew.d4_x
#print axioms Prophet58.Skew.slope_r
#print axioms Prophet58.Skew.d3_r
#print axioms Prophet58.Skew.slope_v
#print axioms Prophet58.Skew.d3_v
#print axioms Prophet58.Skew.potential_x
#print axioms Prophet58.Skew.first_x
#print axioms Prophet58.Skew.second_x
#print axioms Prophet58.Skew.third_x
#print axioms Prophet58.Skew.potential_v
#print axioms Prophet58.Skew.second_v
#print axioms Prophet58.Skew.safe.low
#print axioms Prophet58.Skew.safe.pos
#print axioms Prophet58.Skew.safe.scale
#print axioms Prophet58.Skew.safe.ratio
#print axioms Prophet58.Skew.safe.limit
#print axioms Prophet58.Skew.safe.size
#print axioms Prophet58.Skew.safe.weaken
#print axioms Prophet58.Skew.segment
#print axioms Prophet58.Skew.covered.safe_at
#print axioms Prophet58.Skew.clock_segment
#print axioms Prophet58.Skew.covered.advance
#print axioms Prophet58.Skew.area_small
#print axioms Prophet58.Skew.start
#print axioms Prophet58.Skew.taper
#print axioms Prophet58.Skew.inward
#print axioms Prophet58.Skew.upper_line
#print axioms Prophet58.Skew.third_p
#print axioms Prophet58.Skew.upper_p
#print axioms Prophet58.Skew.lower_p
#print axioms Prophet58.Skew.third_m
#print axioms Prophet58.Skew.upper_m
#print axioms Prophet58.Skew.lower_m
#print axioms Prophet58.Skew.reflect
#print axioms Prophet58.Skew.abs_height
#print axioms Prophet58.Skew.abs_h3
#print axioms Prophet58.Skew.third_bound
#print axioms Prophet58.Skew.both
#print axioms Prophet58.Skew.fourth_bound
#print axioms Prophet58.Skew.change_radius
#print axioms Prophet58.Skew.temporal
#print axioms Prophet58.Skew.spatial
#print axioms Prophet58.Skew.density_step
#print axioms Prophet58.Skew.Cube.weight_nonneg
#print axioms Prophet58.Skew.Cube.expand
#print axioms Prophet58.Skew.Cube.monomial
#print axioms Prophet58.Skew.Cube.expansion
#print axioms Prophet58.Skew.Cube.sound
#print axioms Prophet58.Skew.rem_mean
#print axioms Prophet58.Skew.mixed_mean
#print axioms Prophet58.Skew.account_mean
#print axioms Prophet58.Skew.one_step
#print axioms Prophet58.Skew.both_steps
#print axioms Prophet58.Skew.two_side
#print axioms Prophet58.Skew.bound_s
#print axioms Prophet58.Skew.bound_t
#print axioms Prophet58.Skew.bound_j
#print axioms Prophet58.Skew.bound_mix
#print axioms Prophet58.Skew.leading_p
#print axioms Prophet58.Skew.low1_p
#print axioms Prophet58.Skew.low3_p
#print axioms Prophet58.Skew.leading_m
#print axioms Prophet58.Skew.low1_m
#print axioms Prophet58.Skew.low3_m
#print axioms Prophet58.Skew.endpoints
#print axioms Prophet58.Skew.amplitude_bound
#print axioms Prophet58.Skew.envelope
#print axioms Prophet58.Skew.leading_bounds
#print axioms Prophet58.Skew.low_test
#print axioms Prophet58.Skew.low_charge
#print axioms Prophet58.Skew.high_test
#print axioms Prophet58.Skew.high_charge
#print axioms Prophet58.Skew.combined
#print axioms Prophet58.Skew.excess
#print axioms Prophet58.Skew.abs_mult
#print axioms Prophet58.Skew.h2_bound
#print axioms Prophet58.Skew.h3_bound
#print axioms Prophet58.Skew.h4_bound
#print axioms Prophet58.Skew.residue_le
#print axioms Prophet58.Skew.bill_normal
#print axioms Prophet58.Skew.cancellation
#print axioms Prophet58.Skew.conversion
#print axioms Prophet58.Skew.report_eq
#print axioms Prophet58.Skew.standardized
#print axioms Prophet58.Skew.rates
#print axioms Prophet58.Skew.reserve_nn
#print axioms Prophet58.Skew.reserve_change
#print axioms Prophet58.Skew.reserve_mix
#print axioms Prophet58.Skew.reflected
#print axioms Prophet58.Skew.at_three
#print axioms Prophet58.Skew.cushion_d
#print axioms Prophet58.Skew.cushion_bound
#print axioms Prophet58.Skew.obstacle_pos
#print axioms Prophet58.Skew.obstacle
#print axioms Prophet58.Skew.support
#print axioms Prophet58.Skew.recurrence
#print axioms Prophet58.Skew.sixth
#print axioms Prophet58.Skew.raw
#print axioms Prophet58.Skew.mono_moment
#print axioms Prophet58.Skew.price_eq
#print axioms Prophet58.Skew.price_bound
#print axioms Prophet58.Skew.fee_nn
#print axioms Prophet58.Skew.tariff
#print axioms Prophet58.Skew.major
#print axioms Prophet58.Skew.pool_price
#print axioms Prophet58.Skew.pool
#print axioms Prophet58.Skew.majorize
#print axioms Prophet58.Skew.fee_step
#print axioms Prophet58.Skew.adjusted_size
#print axioms Prophet58.Skew.local_comparison
#print axioms Prophet58.Skew.end_bound
#print axioms Prophet58.Skew.branch
#print axioms Prophet58.Skew.walk
#print axioms Prophet58.Skew.scalar
#print axioms Prophet58.Skew.root_cost
#print axioms Prophet58.Skew.enough
#print axioms Prophet58.Skew.loss_bound
#print axioms Prophet58.Skew.cost_bound
#print axioms Prophet58.Skew.margin
#print axioms Prophet58.Skew.explicit
#print axioms Prophet58.Skew.result
#print axioms Prophet58.IID.skew_bound
#print axioms Prophet58.IID.skew_seeded
#print axioms Prophet58.IID.skew_decreasing
#print axioms Prophet58.IID.skew_limit
#print axioms Prophet58.Skew.edge
#print axioms Prophet58.Skew.edge_margin
#print axioms Prophet58.Skew.ceiling_iff
#print axioms Prophet58.Skew.mem_slice
#print axioms Prophet58.Skew.cap_small
#print axioms Prophet58.Skew.limits
#print axioms Prophet58.Skew.ends
#print axioms Prophet58.Skew.natural_iff
#print axioms Prophet58.Skew.broad_gain
#print axioms Prophet58.Skew.strong
#print axioms Prophet58.Skew.all_slots
#print axioms Prophet58.Skew.subtotal_eq
#print axioms Prophet58.Skew.mem_residual
#print axioms Prophet58.Skew.card_slice
#print axioms Prophet58.Skew.card_eq
#print axioms Prophet58.Skew.total_count
#print axioms Prophet58.Skew.card_residual
#print axioms Prophet58.IID.skew_long
#print axioms Prophet58.IID.skew_long_seeded
#print axioms Prophet58.IID.skew_outside
#print axioms Prophet58.IID.skew_reduction
