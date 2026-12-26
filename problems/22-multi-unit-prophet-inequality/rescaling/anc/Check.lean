import Prophet58.DilationLimit

/-! Direct statements of the bound, reduction, application to seeded
policies and the distance above the limiting ratio. -/
namespace Prophet58.Dilation
noncomputable section
open IID Real MeasureTheory Filter Topology
attribute [local irreducible] window budget

theorem direct_gain {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n)
    (h : 58616 ≤ n+1 ∨ 56000 ≤ n+1-k ∨ k ≤ 4 ∨
      5 ≤ k ∧ k ≤ 2616 ∧ budget k ≤ n+1-k) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      ratioInf k n-ratioInf k (n+1) :=
  rescaled hk ht h

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n)
    (h : 58616 ≤ n+1 ∨ 56000 ≤ n+1-k ∨ k ≤ 4 ∨
      5 ≤ k ∧ k ≤ 2616 ∧ budget k ≤ n+1-k) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n-seededValue ν k (n+1) :=
  rescaled_seeded ν hk ht h

theorem direct_reduction :
    window.card = 145319847 ∧
    (∀ k m : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window ↔
      (13 ≤ m ∧ m < 125000 ∧ 5 ≤ k ∧ k < 44*m ∧
       (k < 8*m ∨ (m < 57 ∧ k < 8*m+640)) ∧ k*m < 2500*(k+m)) ∧
        (2616 < k ∨ m < budget k)) ∧
    (∀ k m : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window →
      k ≤ 22495 ∧ m ≤ 55999 ∧ k+m ≤ 58615) ∧
    ((∀ k n : ℕ, 1 ≤ k → k ≤ n → ratioInf k (n+1) ≤ ratioInf k n) ↔
      (∀ m k : ℕ, (⟨m,k⟩ : Σ _m : ℕ, ℕ) ∈ window →
        ratioInf k (k+m) ≤ ratioInf k (k+m-1))) := by
  refine ⟨remaining,?_,fun _ _ v => limits v,rescaled_reduction⟩
  intro k m
  rw [mem_window]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,(Margin.last_iff a).mp d⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,c,(Margin.last_iff a).mpr d⟩

theorem direct_outside {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n)
    (a : (⟨n+1-k,k⟩ : Σ _m : ℕ, ℕ) ∉ window) :
    ratioInf k (n+1) < ratioInf k n :=
  outside_window hk ht a

theorem direct_limit {k n : ℕ} (hk : 1 ≤ k) (ht : k ≤ n) (a : Dates k n) :
    let m := max n 129999
    let L := ⨅ i : ℕ, ratioInf k (m+i)
    StrictAnti (fun i : ℕ => ratioInf k (n+i)) ∧
    Tendsto (ratioInf k) atTop (𝓝 L) ∧
    L + (Bulk.bonus k n + 19*Bulk.bonus k m)/50 < ratioInf k n :=
  rescaled_limit hk ht a

theorem direct_contraction {u x : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    psi u * psi x ≤ psi (u+(1-u)*x) ∧
    (∀ a : ℝ, (∀ y ∈ Set.Icc (0:ℝ) 1, a*psi y ≤ psi (u+(1-u)*y)) → a ≤ psi u) := by
  refine ⟨scaled hu hx,?_⟩
  intro a r
  simpa [psi] using r 0 ⟨le_rfl,zero_le_one⟩

theorem direct_intervals :
    Covered 5 2616 budget ∧ cut.card = 228572088 ∧
    (⟨2812,22495⟩ : Σ _m : ℕ, ℕ) ∈ window ∧
    (⟨55999,2616⟩ : Σ _m : ℕ, ℕ) ∈ window :=
  ⟨certified,card_cut,ends⟩

theorem direct_reuse (b : Channel.Table) (z : Slower)
    (o : Spline b) (r : z.ok b.meta = true) {k n : ℕ}
    (lo : z.l ≤ k+1) (hi : k+1 ≤ z.u) (hm : z.B ≤ n+2) :
    Gain (k+1) (k+n+2) := by
  obtain ⟨C⟩ := calibration k n
  exact from_loss C (table_gap Moment.Jet.checked o r lo hi hm C)

theorem direct_cleared :
    (∀ b : Channel.Table, (clearPrices b).valid = false) ∧
    Spline (clearPrices Channel.Data22.table) ∧
    z66.ok (clearPrices Channel.Data22.table).meta = true ∧
    (∀ k n : ℕ, 1083 ≤ k+1 → k+1 ≤ 1179 → 35000 ≤ n+2 →
      Gain (k+1) (k+n+2)) :=
  ⟨old_test_fails,source22,scalar66,
   fun _ _ lo hi hm => direct_reuse _ z66 source22 scalar66 lo hi hm⟩

end
end Prophet58.Dilation

#check Prophet58.Dilation.direct_gain
#check Prophet58.Dilation.direct_seeded
#check Prophet58.Dilation.direct_reduction
#check Prophet58.Dilation.direct_outside
#check Prophet58.Dilation.direct_limit
#check Prophet58.Dilation.direct_contraction
#check Prophet58.Dilation.direct_intervals
#check Prophet58.Dilation.direct_reuse
#check Prophet58.Dilation.direct_cleared

#print axioms Prophet58.Dilation.direct_gain
#print axioms Prophet58.Dilation.direct_seeded
#print axioms Prophet58.Dilation.direct_reduction
#print axioms Prophet58.Dilation.direct_outside
#print axioms Prophet58.Dilation.direct_limit
#print axioms Prophet58.Dilation.direct_contraction
#print axioms Prophet58.Dilation.direct_intervals
#print axioms Prophet58.Dilation.direct_reuse
#print axioms Prophet58.Dilation.direct_cleared
#print axioms Prophet58.Dilation.base_pos
#print axioms Prophet58.Dilation.quotient_succ
#print axioms Prophet58.Dilation.odds_factor
#print axioms Prophet58.Dilation.quotient_step
#print axioms Prophet58.Dilation.weighted_moment
#print axioms Prophet58.Dilation.bill
#print axioms Prophet58.Dilation.checks
#print axioms Prophet58.Dilation.old_test_fails
#print axioms Prophet58.Dilation.geometry_good
#print axioms Prophet58.Dilation.spline
#print axioms Prophet58.Dilation.Spline.walk
#print axioms Prophet58.Dilation.leaf
#print axioms Prophet58.Dilation.join
#print axioms Prophet58.Dilation.subtotal_eq
#print axioms Prophet58.Dilation.card_eq
#print axioms Prophet58.Dilation.total
#print axioms Prophet58.Dilation.card_cut
#print axioms Prophet58.Dilation.upper_iff
#print axioms Prophet58.Dilation.mem_cut
#print axioms Prophet58.Dilation.cut_subset
#print axioms Prophet58.Dilation.mem_window
#print axioms Prophet58.Dilation.count
#print axioms Prophet58.Dilation.single_turn
#print axioms Prophet58.Dilation.psi_continuous
#print axioms Prophet58.Dilation.psi_deriv
#print axioms Prophet58.Dilation.psi_nonneg
#print axioms Prophet58.Dilation.advance_pos
#print axioms Prophet58.Dilation.advance_mem
#print axioms Prophet58.Dilation.advance_deriv
#print axioms Prophet58.Dilation.scaled
#print axioms Prophet58.Dilation.log_budget
#print axioms Prophet58.Dilation.valid_scale
#print axioms Prophet58.Dilation.moved_clock
#print axioms Prophet58.Dilation.scaled_step
#print axioms Prophet58.Dilation.Shift.length
#print axioms Prophet58.Dilation.Shift.ratio
#print axioms Prophet58.Dilation.locations
#print axioms Prophet58.Dilation.Shift.step
#print axioms Prophet58.Dilation.Shift.jump_bounds
#print axioms Prophet58.Dilation.derivative_nn
#print axioms Prophet58.Dilation.increment
#print axioms Prophet58.Dilation.monotone
#print axioms Prophet58.Dilation.start_le
#print axioms Prophet58.Dilation.on_path
#print axioms Prophet58.Dilation.terminal
#print axioms Prophet58.Dilation.one_step
#print axioms Prophet58.Dilation.envelope
#print axioms Prophet58.Dilation.raw_cost
#print axioms Prophet58.Dilation.adjusted
#print axioms Prophet58.Dilation.Checks.prices
#print axioms Prophet58.Dilation.Checks.exp
#print axioms Prophet58.Dilation.Checks.room
#print axioms Prophet58.Dilation.Checks.slow
#print axioms Prophet58.Dilation.Checks.price_bound
#print axioms Prophet58.Dilation.Checks.fee
#print axioms Prophet58.Dilation.Checks.final
#print axioms Prophet58.Dilation.LossRates.bounds
#print axioms Prophet58.Dilation.LossRates.loss_bound
#print axioms Prophet58.Dilation.LossRates.rate_bound
#print axioms Prophet58.Dilation.table_gap
#print axioms Prophet58.Dilation.transfer
#print axioms Prophet58.Dilation.edge
#print axioms Prophet58.Dilation.edge_margin
#print axioms Prophet58.Dilation.middle
#print axioms Prophet58.Dilation.gain_iff
#print axioms Prophet58.Dilation.Gain.strict
#print axioms Prophet58.Dilation.from_loss
#print axioms Prophet58.Dilation.along
#print axioms Prophet58.Dilation.long
#print axioms Prophet58.Dilation.outside
#print axioms Prophet58.Dilation.dimensions
#print axioms Prophet58.Dilation.ends
#print axioms Prophet58.Dilation.reduce
#print axioms Prophet58.Dilation.source00
#print axioms Prophet58.Dilation.source01
#print axioms Prophet58.Dilation.source02
#print axioms Prophet58.Dilation.source03
#print axioms Prophet58.Dilation.source04
#print axioms Prophet58.Dilation.source05
#print axioms Prophet58.Dilation.source06
#print axioms Prophet58.Dilation.source07
#print axioms Prophet58.Dilation.source08
#print axioms Prophet58.Dilation.source09
#print axioms Prophet58.Dilation.source10
#print axioms Prophet58.Dilation.source11
#print axioms Prophet58.Dilation.source12
#print axioms Prophet58.Dilation.source13
#print axioms Prophet58.Dilation.source14
#print axioms Prophet58.Dilation.source15
#print axioms Prophet58.Dilation.source16
#print axioms Prophet58.Dilation.source17
#print axioms Prophet58.Dilation.source18
#print axioms Prophet58.Dilation.source19
#print axioms Prophet58.Dilation.source20
#print axioms Prophet58.Dilation.source21
#print axioms Prophet58.Dilation.source22
#print axioms Prophet58.Dilation.source23
#print axioms Prophet58.Dilation.source24
#print axioms Prophet58.Dilation.source25
#print axioms Prophet58.Dilation.scalar00
#print axioms Prophet58.Dilation.scalar01
#print axioms Prophet58.Dilation.scalar02
#print axioms Prophet58.Dilation.scalar03
#print axioms Prophet58.Dilation.scalar04
#print axioms Prophet58.Dilation.scalar05
#print axioms Prophet58.Dilation.scalar06
#print axioms Prophet58.Dilation.scalar07
#print axioms Prophet58.Dilation.scalar08
#print axioms Prophet58.Dilation.scalar09
#print axioms Prophet58.Dilation.scalar10
#print axioms Prophet58.Dilation.scalar11
#print axioms Prophet58.Dilation.scalar12
#print axioms Prophet58.Dilation.scalar13
#print axioms Prophet58.Dilation.scalar14
#print axioms Prophet58.Dilation.scalar15
#print axioms Prophet58.Dilation.scalar16
#print axioms Prophet58.Dilation.scalar17
#print axioms Prophet58.Dilation.scalar18
#print axioms Prophet58.Dilation.scalar19
#print axioms Prophet58.Dilation.scalar20
#print axioms Prophet58.Dilation.scalar21
#print axioms Prophet58.Dilation.scalar22
#print axioms Prophet58.Dilation.scalar23
#print axioms Prophet58.Dilation.scalar24
#print axioms Prophet58.Dilation.scalar25
#print axioms Prophet58.Dilation.scalar26
#print axioms Prophet58.Dilation.scalar27
#print axioms Prophet58.Dilation.scalar28
#print axioms Prophet58.Dilation.scalar29
#print axioms Prophet58.Dilation.scalar30
#print axioms Prophet58.Dilation.scalar31
#print axioms Prophet58.Dilation.scalar32
#print axioms Prophet58.Dilation.scalar33
#print axioms Prophet58.Dilation.scalar34
#print axioms Prophet58.Dilation.scalar35
#print axioms Prophet58.Dilation.scalar36
#print axioms Prophet58.Dilation.scalar37
#print axioms Prophet58.Dilation.scalar38
#print axioms Prophet58.Dilation.scalar39
#print axioms Prophet58.Dilation.scalar40
#print axioms Prophet58.Dilation.scalar41
#print axioms Prophet58.Dilation.scalar42
#print axioms Prophet58.Dilation.scalar43
#print axioms Prophet58.Dilation.scalar44
#print axioms Prophet58.Dilation.scalar45
#print axioms Prophet58.Dilation.scalar46
#print axioms Prophet58.Dilation.scalar47
#print axioms Prophet58.Dilation.scalar48
#print axioms Prophet58.Dilation.scalar49
#print axioms Prophet58.Dilation.scalar50
#print axioms Prophet58.Dilation.scalar51
#print axioms Prophet58.Dilation.scalar52
#print axioms Prophet58.Dilation.scalar53
#print axioms Prophet58.Dilation.scalar54
#print axioms Prophet58.Dilation.scalar55
#print axioms Prophet58.Dilation.scalar56
#print axioms Prophet58.Dilation.scalar57
#print axioms Prophet58.Dilation.scalar58
#print axioms Prophet58.Dilation.scalar59
#print axioms Prophet58.Dilation.scalar60
#print axioms Prophet58.Dilation.scalar61
#print axioms Prophet58.Dilation.scalar62
#print axioms Prophet58.Dilation.scalar63
#print axioms Prophet58.Dilation.scalar64
#print axioms Prophet58.Dilation.scalar65
#print axioms Prophet58.Dilation.scalar66
#print axioms Prophet58.Dilation.scalar67
#print axioms Prophet58.Dilation.scalar68
#print axioms Prophet58.Dilation.scalar69
#print axioms Prophet58.Dilation.scalar70
#print axioms Prophet58.Dilation.scalar71
#print axioms Prophet58.Dilation.scalar72
#print axioms Prophet58.Dilation.scalar73
#print axioms Prophet58.Dilation.scalar74
#print axioms Prophet58.Dilation.scalar75
#print axioms Prophet58.Dilation.scalar76
#print axioms Prophet58.Dilation.scalar77
#print axioms Prophet58.Dilation.scalar78
#print axioms Prophet58.Dilation.certified
#print axioms Prophet58.Dilation.Dates.advance
#print axioms Prophet58.Dilation.step
#print axioms Prophet58.Dilation.remaining
#print axioms Prophet58.Dilation.limits
#print axioms Prophet58.IID.rescaled
#print axioms Prophet58.IID.rescaled_seeded
#print axioms Prophet58.IID.outside_window
#print axioms Prophet58.IID.rescaled_reduction
#print axioms Prophet58.IID.before_limit
#print axioms Prophet58.IID.rescaled_limit
