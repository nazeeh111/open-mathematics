import Prophet58.MarginComplete

/-! Explicit tests of the finite reduction against the infimum of
the online to prophet ratio on product spaces. The final alternatives
retain the cost estimates required by the mathematical proof. -/
namespace Prophet58.Margin
noncomputable section
open IID MeasureTheory
attribute [local irreducible] pairs boxes5 boxes16

theorem direct_window :
    pairs.card = 373891935 ∧
    (∀ k m : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ↔
      13 ≤ m ∧ m < 125000 ∧ 5 ≤ k ∧ k < 44*m ∧
      (k < 8*m ∨ (m < 57 ∧ k < 8*m+640)) ∧ k*m < 2500*(k+m)) ∧
    (∀ k m : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs → k ≤ 22495 ∧ k+m ≤ 127550) ∧
    ((∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ m k : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1))) := by
  refine ⟨number_of_pairs,?_,fun k m h => short_domain
    ((mem_pairs (m:=m) (k:=k)).mp h),restrict_weak⟩
  intro k m
  rw [mem_pairs]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,(last_iff a).mp d⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,c,(last_iff a).mpr d⟩

theorem direct_local {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    (1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) ∨
      Excess boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n) ∧
    (ratioInf k (n+1) < ratioInf k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
      Failure boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n) :=
  ⟨polynomial_reduction hk ht,strict_or_rejected hk ht⟩

theorem direct_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) :
    (1/(400*(n:ℝ))*Real.sqrt (k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν k (n+1) ∨
      Excess boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n) ∧
    (seededValue ν k (n+1) < seededValue ν k n ∨
      (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∈ pairs ∧
      Failure boxes5 boxes16 k n ∧ Rejected boxes5 boxes16 k n) := by
  simp only [seeded_original]
  exact direct_local hk ht

/-- Costs and witness tests for a single fixed rectangle. -/
theorem direct_box {i j : ℕ} (hk : 4 ≤ i+1) (hm : 4 ≤ j+2)
    (x : Box) (h : InBox (i+1) (j+2) x) (o : x.test = true) :
    Compared i j x.amount ∧
    (¬ Strict (i+1) (i+j+2) → ¬ x.grid ∧
      ∀ C : Calibration i j, x.amount < cost (j+2) C.t) ∧
    (ratioInf (i+1) (i+j+2) ≤ ratioInf (i+1) (i+j+3) →
      ∀ C : Calibration i j, x.amount + Affine.size (i+1) (j+2)/400 +
        (i+1:ℝ)*(j+2:ℝ)*(ratioInf (i+1) (i+j+3)/ratioInf (i+1) (i+j+2)-1)
          < cost (j+2) C.t) := by
  have u := (Box.bounds h o).1
  push_cast at u
  exact ⟨compared hk hm u,
    fun bad => ⟨fun e => bad (Box.grid_gap h o e),excess hk hm u bad⟩,
    fun bad C => necessary C hk hm u bad⟩

/-- The same statements for the very region used to compute the price. -/
theorem direct_area {i j : ℕ} (hk : 4 ≤ i+1) (hm : 4 ≤ j+2)
    (r : Area) (h : Ledger.Applicable (i+1) (j+2) r.left) (o : r.test = true) :
    let b := r.amount (i+1) (j+2)
    Compared i j b ∧
    (¬ Strict (i+1) (i+j+2) → ¬ profileTest i j b ∧
      ∀ C : Calibration i j, b < cost (j+2) C.t) ∧
    (ratioInf (i+1) (i+j+2) ≤ ratioInf (i+1) (i+j+3) →
      ∀ C : Calibration i j, b + Affine.size (i+1) (j+2)/400 +
        (i+1:ℝ)*(j+2:ℝ)*(ratioInf (i+1) (i+j+3)/ratioInf (i+1) (i+j+2)-1)
          < cost (j+2) C.t) := by
  have u := Area.bounds hk (by omega) h o
  push_cast at u
  exact ⟨compared hk hm u,
    fun bad => ⟨fun e => bad (Interior.gap hk hm u (profile_sound e)),excess hk hm u bad⟩,
    fun bad C => necessary C hk hm u bad⟩

end
end Prophet58.Margin

#check Prophet58.Margin.direct_window
#check Prophet58.Margin.direct_local
#check Prophet58.Margin.direct_private
#check Prophet58.Margin.direct_box
#check Prophet58.Margin.direct_area
#check Prophet58.Margin.necessary
#check Prophet58.IID.outer_strict
#check Prophet58.IID.outer_private

#print axioms Prophet58.Margin.direct_window
#print axioms Prophet58.Margin.direct_local
#print axioms Prophet58.Margin.direct_private
#print axioms Prophet58.Margin.direct_box
#print axioms Prophet58.Margin.direct_area
#print axioms Prophet58.Margin.tests
#print axioms Prophet58.Margin.areas_ok
#print axioms Prophet58.Margin.wide
#print axioms Prophet58.Margin.capacity
#print axioms Prophet58.Margin.select_area
#print axioms Prophet58.Margin.T_pos
#print axioms Prophet58.Margin.H_pos
#print axioms Prophet58.Margin.Area.scalar
#print axioms Prophet58.Margin.quotient_left
#print axioms Prophet58.Margin.quotient_right
#print axioms Prophet58.Margin.quotient_mono
#print axioms Prophet58.Margin.small_coordinates
#print axioms Prophet58.Margin.half_rate
#print axioms Prophet58.Margin.large_coordinates
#print axioms Prophet58.Margin.coordinates
#print axioms Prophet58.Margin.Area.bounds
#print axioms Prophet58.Margin.row_sound
#print axioms Prophet58.Margin.cover_sound
#print axioms Prophet58.Margin.Box.bounds
#print axioms Prophet58.Margin.Box.corner
#print axioms Prophet58.Margin.strict_balance
#print axioms Prophet58.Margin.compared
#print axioms Prophet58.Margin.excess
#print axioms Prophet58.Margin.certified
#print axioms Prophet58.Margin.alternative
#print axioms Prophet58.Margin.first_k
#print axioms Prophet58.Margin.ratio_positive
#print axioms Prophet58.Margin.correction
#print axioms Prophet58.Margin.necessary
#print axioms Prophet58.Margin.localize
#print axioms Prophet58.Margin.last_iff
#print axioms Prophet58.Margin.short_domain
#print axioms Prophet58.Margin.wide_rejections
#print axioms Prophet58.Margin.restrict_domain
#print axioms Prophet58.Margin.mem_pairs
#print axioms Prophet58.Margin.subtotal_eq
#print axioms Prophet58.Margin.card_eq
#print axioms Prophet58.Margin.total_checked
#print axioms Prophet58.Margin.number_of_pairs
#print axioms Prophet58.Margin.endpoints
#print axioms Prophet58.IID.outside_pairs
#print axioms Prophet58.IID.outer_strict
#print axioms Prophet58.IID.outer_private
#print axioms Prophet58.IID.restrict_weak
#print axioms Prophet58.Margin.extend_start
#print axioms Prophet58.Margin.join
#print axioms Prophet58.Margin.boxes5_ok
#print axioms Prophet58.Margin.boxes16p0_ok
#print axioms Prophet58.Margin.boxes16p1_ok
#print axioms Prophet58.Margin.boxes16p2_ok
#print axioms Prophet58.Margin.boxes16p3_ok
#print axioms Prophet58.Margin.boxes16p4_ok
#print axioms Prophet58.Margin.boxes16p5_ok
#print axioms Prophet58.Margin.boxes16p6_ok
#print axioms Prophet58.Margin.boxes16p7_ok
#print axioms Prophet58.Margin.boxes16_ok
#print axioms Prophet58.Margin.density_cont
#print axioms Prophet58.Margin.density_nn
#print axioms Prophet58.Margin.average_nn
#print axioms Prophet58.Margin.crossing
#print axioms Prophet58.Margin.add_selection
#print axioms Prophet58.Margin.add_rejection
#print axioms Prophet58.Margin.order
#print axioms Prophet58.Margin.clamped_cont
#print axioms Prophet58.Margin.clamped_nn
#print axioms Prophet58.Margin.clamped_mono
#print axioms Prophet58.Margin.clamped_bound
#print axioms Prophet58.Margin.change_weight
#print axioms Prophet58.Margin.aggregate_clamped
#print axioms Prophet58.Margin.polynomial_eq
#print axioms Prophet58.Margin.hinge_cont
#print axioms Prophet58.Margin.segment
#print axioms Prophet58.Margin.left_density
#print axioms Prophet58.Margin.hinge_bill
#print axioms Prophet58.Margin.Curve.H_nn
#print axioms Prophet58.Margin.Curve.H_cont
#print axioms Prophet58.Margin.Curve.H_mono
#print axioms Prophet58.Margin.Curve.H_convex
#print axioms Prophet58.Margin.Curve.H_total
#print axioms Prophet58.Margin.Menu.order
#print axioms Prophet58.Margin.Menu.B_zero
#print axioms Prophet58.Margin.Menu.B_nn
#print axioms Prophet58.Margin.Menu.pays
#print axioms Prophet58.Margin.Menu.locate
#print axioms Prophet58.Margin.Menu.interpolate
#print axioms Prophet58.Margin.Menu.weights
#print axioms Prophet58.Margin.Menu.certified
#print axioms Prophet58.Margin.Menu.permit
#print axioms Prophet58.Margin.Column.sound
#print axioms Prophet58.Margin.Column.base
#print axioms Prophet58.Margin.Column.chord_sound
#print axioms Prophet58.Margin.jump_sound
#print axioms Prophet58.Margin.charge_below
#print axioms Prophet58.Margin.charge_above
#print axioms Prophet58.Margin.reduced
#print axioms Prophet58.Margin.pooled
#print axioms Prophet58.Margin.tail_lower_rejections
#print axioms Prophet58.Margin.positive_rate
#print axioms Prophet58.Margin.cutoff_bound
#print axioms Prophet58.Margin.bill_bound
#print axioms Prophet58.Margin.priced_program
#print axioms Prophet58.Margin.Box.positive
#print axioms Prophet58.Margin.size_corner
#print axioms Prophet58.Margin.Box.loss
#print axioms Prophet58.Margin.cap_rate
#print axioms Prophet58.Margin.Box.rate
#print axioms Prophet58.Margin.Box.sound
#print axioms Prophet58.Margin.Box.gap
#print axioms Prophet58.Margin.Menu.point_ok
#print axioms Prophet58.Margin.Menu.node_ok
#print axioms Prophet58.Margin.Menu.program
#print axioms Prophet58.Margin.Box.grid_sound
#print axioms Prophet58.Margin.Box.grid_gap
#print axioms Prophet58.Margin.interior_rate
#print axioms Prophet58.Margin.Interior.sound
#print axioms Prophet58.Margin.Interior.gap
#print axioms Prophet58.Margin.profile_envelope
#print axioms Prophet58.Margin.Curve.full
#print axioms Prophet58.Margin.profile_sound
#print axioms Prophet58.Margin.witness_failure
#print axioms Prophet58.Margin.explicit_reduction
#print axioms Prophet58.Margin.rejected
#print axioms Prophet58.IID.receipt_reduction
#print axioms Prophet58.IID.receipt_seeded
#print axioms Prophet58.IID.local_error
#print axioms Prophet58.IID.local_tests
#print axioms Prophet58.IID.strict_or_missing
#print axioms Prophet58.IID.seeded_or_missing
#print axioms Prophet58.IID.polynomial_reduction
#print axioms Prophet58.IID.strict_or_rejected
#print axioms Prophet58.IID.seeded_or_rejected
#print axioms Prophet58.IID.strict_or_cost_error
#print axioms Prophet58.IID.seeded_or_cost_error
