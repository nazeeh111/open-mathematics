import Prophet58.BoundaryComplete
import Prophet58.BoundaryUnique

/-! Tests of both infima, of the sufficient criterion, and of the
geometric estimates at every cutoff on the stated domain. -/
namespace Prophet58.Pivotal
noncomputable section
open Real Gate MeasureTheory

theorem direct_margin :
    Nonempty (Calibration 1 30) ∧ 84511/100000 < IID.ratioInf 2 34 ∧
    (∀ C : Calibration 1 30, 17597/100000 < C.p ∧
      2*(1-IID.ratioInf 2 34) - √(64/34)/400 < sSup (attainable 2 30 C.p)) ∧
    1/(400*33)*√(2/(34*32)) < IID.ratioInf 2 33-IID.ratioInf 2 34 :=
  Boundary.first_margin

theorem direct_loss :
    Nonempty (Calibration 1 35) ∧ 84409/100000 < IID.ratioInf 2 39 ∧
    (∀ C : Calibration 1 35, 15845/100000 < C.p ∧
      2*(1-IID.ratioInf 2 39) + 3/10000 < sSup (attainable 2 35 C.p)) ∧
    1/(400*38)*√(2/(39*37)) < IID.ratioInf 2 38-IID.ratioInf 2 39 :=
  Boundary.first_loss

theorem direct_classification {k M : ℕ} (hk : 4 ≤ k) (hm : 4 ≤ M) (ht : M ≤ 17) :
    (∀ p, Affine.Grid.Eligible k M p →
      ∀ j, sSup (attainable j (M-2) p) ≤ Affine.allowed k M) ↔
    ¬ ((k=4 ∧ 15 ≤ M) ∨ (k=5 ∧ M=17)) :=
  Affine.Grid.classify hk hm ht

theorem direct_range {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hu : n+1-k ≤ 17) :
    1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      IID.ratioInf k n-IID.ratioInf k (n+1) :=
  IID.through_seventeen hk hn hu

theorem direct_private {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hu : n+1-k ≤ 17) :
    1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      IID.seededValue ν k n-IID.seededValue ν k (n+1) :=
  IID.through_seventeen_seeded ν hk hn hu

theorem direct_finite (j m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    Geom.root m q-Geom.radius m q-((m:ℝ)+2)*Geom.short q (j+m+1) (m+2) ≤ sSup (attainable j m q) ∧
    sSup (attainable j m q) ≤ Geom.root m q+Geom.radius m q :=
  Geom.finite j m hq hu

theorem direct_unlimited (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    |Geom.unlimited m q-Geom.root m q| ≤ Geom.radius m q :=
  Geom.uniform hq hu m

theorem direct_calibrated (k m : ℕ) :
    let r := IID.ratioInf (k+1) (k+m+3)
    (∃! p, Geom.separator k m r p) ∧
    ∀ p, Geom.separator k m r p →
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * Geom.gain k m p r ≤ (m+2:ℝ)*sSup (IID.rewards L (k+m+2) (k+1))) ∧
      (let z := Geom.gain k m p r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.ratioInf (k+1) (k+m+2)) :=
  Geom.comparison k m

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    let r := IID.seededValue ν (k+1) (k+m+3)
    (∃! p, Geom.separator k m r p) ∧
    ∀ p, Geom.separator k m r p →
      (∀ L : Law, (m+2:ℝ)*r*(∫ w, sSup (IID.topKSums w (k+1)) ∂IID.draws L (k+m+2))
        + mean L * Geom.gain k m p r ≤ (m+2:ℝ)*sSup (IID.seededRewards ν L (k+m+2) (k+1))) ∧
      (let z := Geom.gain k m p r
       r + min (z/((m+2:ℝ)*(k+m+2:ℝ))) (z/(m+2:ℝ)) ≤ IID.seededValue ν (k+1) (k+m+2)) :=
  Geom.comparison_seeded ν k m

end
end Prophet58.Pivotal

#check Prophet58.Pivotal.direct_margin
#check Prophet58.Pivotal.direct_loss
#check Prophet58.Pivotal.direct_classification
#check Prophet58.Pivotal.direct_range
#check Prophet58.Pivotal.direct_private
#check Prophet58.Pivotal.direct_finite
#check Prophet58.Pivotal.direct_unlimited
#check Prophet58.Pivotal.direct_calibrated
#check Prophet58.Pivotal.direct_seeded

#print axioms Prophet58.Pivotal.direct_margin
#print axioms Prophet58.Pivotal.direct_loss
#print axioms Prophet58.Pivotal.direct_classification
#print axioms Prophet58.Pivotal.direct_range
#print axioms Prophet58.Pivotal.direct_private
#print axioms Prophet58.Pivotal.direct_finite
#print axioms Prophet58.Pivotal.direct_unlimited
#print axioms Prophet58.Pivotal.direct_calibrated
#print axioms Prophet58.Pivotal.direct_seeded
#print axioms Prophet58.Margin.Offer.debit_bars
#print axioms Prophet58.Margin.Offer.paid
#print axioms Prophet58.Margin.Offer.read_table
#print axioms Prophet58.Margin.Offer.permit
#print axioms Prophet58.Margin.Offer.equiv
#print axioms Prophet58.Margin.Offer.pricing
#print axioms Prophet58.Margin.Offer.last_sample
#print axioms Prophet58.Margin.Offer.cost_ok
#print axioms Prophet58.Margin.Offer.majorant_pays
#print axioms Prophet58.Margin.Offer.price_formula
#print axioms Prophet58.Margin.Offer.charge_sound
#print axioms Prophet58.Margin.Offer.paid_interval
#print axioms Prophet58.Margin.Offer.scaled
#print axioms Prophet58.Affine.Program.pay
#print axioms Prophet58.Affine.Grid.Data.pay
#print axioms Prophet58.Affine.Grid.interval
#print axioms Prophet58.Affine.Grid.append_block
#print axioms Prophet58.Affine.Grid.weight_cap
#print axioms Prophet58.Affine.Grid.floor_scale
#print axioms Prophet58.Affine.Grid.estimate_cost
#print axioms Prophet58.Affine.Grid.free_upper
#print axioms Prophet58.Affine.Grid.block_suffices
#print axioms Prophet58.Affine.Grid.span_suffices
#print axioms Prophet58.Affine.Grid.eligible_actual
#print axioms Prophet58.Affine.Grid.comparison
#print axioms Prophet58.Affine.Grid.table00_block
#print axioms Prophet58.Affine.Grid.table01_block
#print axioms Prophet58.Affine.Grid.table02_block
#print axioms Prophet58.Affine.Grid.table03_block
#print axioms Prophet58.Affine.Grid.table04_block
#print axioms Prophet58.Affine.Grid.table05_block
#print axioms Prophet58.Affine.Grid.table06_block
#print axioms Prophet58.Affine.Grid.table07_block
#print axioms Prophet58.Affine.Grid.table08_block
#print axioms Prophet58.Affine.Grid.table09_block
#print axioms Prophet58.Affine.Grid.table10_block
#print axioms Prophet58.Affine.Grid.table11_block
#print axioms Prophet58.Affine.Grid.table12_block
#print axioms Prophet58.Affine.Grid.table13_block
#print axioms Prophet58.Affine.Grid.table14_block
#print axioms Prophet58.Affine.Grid.table15_block
#print axioms Prophet58.Affine.Grid.table16_block
#print axioms Prophet58.Affine.Grid.table17_block
#print axioms Prophet58.Affine.Grid.table18_block
#print axioms Prophet58.Affine.Grid.table19_block
#print axioms Prophet58.Affine.Grid.table20_block
#print axioms Prophet58.Affine.Grid.table21_block
#print axioms Prophet58.Affine.Grid.table22_block
#print axioms Prophet58.Affine.Grid.table23_block
#print axioms Prophet58.Affine.Grid.table24_block
#print axioms Prophet58.Affine.Grid.table25_block
#print axioms Prophet58.Affine.Grid.table26_block
#print axioms Prophet58.Affine.Grid.table27_block
#print axioms Prophet58.Affine.Grid.table28_block
#print axioms Prophet58.Affine.Grid.table29_block
#print axioms Prophet58.Affine.Grid.table30_block
#print axioms Prophet58.Affine.Grid.table31_block
#print axioms Prophet58.Affine.Grid.table32_block
#print axioms Prophet58.Affine.Grid.table33_block
#print axioms Prophet58.Affine.Grid.table34_block
#print axioms Prophet58.Affine.Grid.table35_block
#print axioms Prophet58.Affine.Grid.table36_block
#print axioms Prophet58.Affine.Grid.table37_block
#print axioms Prophet58.Affine.Grid.table38_block
#print axioms Prophet58.Affine.Grid.table39_block
#print axioms Prophet58.Affine.Grid.table40_block
#print axioms Prophet58.Affine.Grid.table41_block
#print axioms Prophet58.Affine.Grid.table42_block
#print axioms Prophet58.Affine.Grid.table43_block
#print axioms Prophet58.Affine.Grid.table44_block
#print axioms Prophet58.Affine.Grid.table45_block
#print axioms Prophet58.Affine.Grid.table46_block
#print axioms Prophet58.Affine.Grid.table47_block
#print axioms Prophet58.Affine.Grid.table48_block
#print axioms Prophet58.Affine.Grid.table49_block
#print axioms Prophet58.Affine.Grid.table50_block
#print axioms Prophet58.Affine.Grid.table51_block
#print axioms Prophet58.Affine.Grid.table52_block
#print axioms Prophet58.Affine.Grid.table53_block
#print axioms Prophet58.Affine.Grid.table54_block
#print axioms Prophet58.Affine.Grid.table55_block
#print axioms Prophet58.Affine.Grid.table56_block
#print axioms Prophet58.Affine.Grid.table57_block
#print axioms Prophet58.Affine.Grid.table58_block
#print axioms Prophet58.Affine.Grid.table59_block
#print axioms Prophet58.Affine.Grid.table60_block
#print axioms Prophet58.Affine.Grid.table61_block
#print axioms Prophet58.Affine.Grid.table62_block
#print axioms Prophet58.Affine.Grid.table63_block
#print axioms Prophet58.Affine.Grid.table64_block
#print axioms Prophet58.Affine.Grid.table65_block
#print axioms Prophet58.Affine.Grid.table66_block
#print axioms Prophet58.Affine.Grid.table67_block
#print axioms Prophet58.Affine.Grid.table68_block
#print axioms Prophet58.Affine.Grid.table69_block
#print axioms Prophet58.Affine.Grid.table70_block
#print axioms Prophet58.Affine.Grid.table71_block
#print axioms Prophet58.Affine.Grid.table72_block
#print axioms Prophet58.Affine.Grid.table73_block
#print axioms Prophet58.Affine.Grid.table74_block
#print axioms Prophet58.Affine.Grid.table75_block
#print axioms Prophet58.Affine.Grid.table76_block
#print axioms Prophet58.Affine.Grid.table77_block
#print axioms Prophet58.Affine.Grid.table78_block
#print axioms Prophet58.Affine.Grid.band13
#print axioms Prophet58.Affine.Grid.band14
#print axioms Prophet58.Affine.Grid.band15
#print axioms Prophet58.Affine.Grid.band16
#print axioms Prophet58.Affine.Grid.band17
#print axioms Prophet58.Margin.Offer.debit17
#print axioms Prophet58.Boundary.Spos
#print axioms Prophet58.Boundary.Tpos
#print axioms Prophet58.Boundary.Dpos
#print axioms Prophet58.Boundary.ppos
#print axioms Prophet58.Boundary.pmax
#print axioms Prophet58.Boundary.pmono
#print axioms Prophet58.Boundary.tests
#print axioms Prophet58.Boundary.expand
#print axioms Prophet58.Boundary.sound
#print axioms Prophet58.Boundary.pay
#print axioms Prophet58.Boundary.tree4_15
#print axioms Prophet58.Boundary.tree4_16
#print axioms Prophet58.Boundary.tree4_17
#print axioms Prophet58.Boundary.tree5_17
#print axioms Prophet58.Boundary.rejects4_15
#print axioms Prophet58.Boundary.rejects4_16
#print axioms Prophet58.Boundary.rejects4_17
#print axioms Prophet58.Boundary.rejects5_17
#print axioms Prophet58.Boundary.four_obstructions
#print axioms Prophet58.Boundary.rate34
#print axioms Prophet58.Boundary.mass34
#print axioms Prophet58.Boundary.cap34
#print axioms Prophet58.Boundary.rate39
#print axioms Prophet58.Boundary.mass39
#print axioms Prophet58.Boundary.cap39
#print axioms Prophet58.Boundary.tree2_32
#print axioms Prophet58.Boundary.tree2_37
#print axioms Prophet58.Boundary.first_margin
#print axioms Prophet58.Boundary.first_loss
#print axioms Prophet58.Affine.Grid.works
#print axioms Prophet58.Affine.Grid.classify
#print axioms Prophet58.IID.through_seventeen
#print axioms Prophet58.IID.through_seventeen_seeded
#print axioms Prophet58.Geom.chord_next
#print axioms Prophet58.Geom.right_chord
#print axioms Prophet58.Geom.chord_bound
#print axioms Prophet58.Geom.bounded
#print axioms Prophet58.Geom.below
#print axioms Prophet58.Geom.at_zero
#print axioms Prophet58.Geom.put_nonneg
#print axioms Prophet58.Geom.put_bound
#print axioms Prophet58.Geom.put_right
#print axioms Prophet58.Geom.mul_put
#print axioms Prophet58.Geom.recursion
#print axioms Prophet58.Geom.mass_nn
#print axioms Prophet58.Geom.mass_one
#print axioms Prophet58.Geom.mean_zero
#print axioms Prophet58.Geom.geometric_put
#print axioms Prophet58.Geom.one_step
#print axioms Prophet58.Geom.idle
#print axioms Prophet58.Geom.priced
#print axioms Prophet58.Geom.first
#print axioms Prophet58.Geom.call_inc
#print axioms Prophet58.Geom.sum_average
#print axioms Prophet58.Geom.average_inc
#print axioms Prophet58.Geom.blocks
#print axioms Prophet58.Geom.conditional
#print axioms Prophet58.Geom.stop
#print axioms Prophet58.Geom.restart
#print axioms Prophet58.Geom.constant
#print axioms Prophet58.Geom.ceiling
#print axioms Prophet58.Geom.innovation_range
#print axioms Prophet58.Geom.model_nn
#print axioms Prophet58.Geom.model_le
#print axioms Prophet58.Geom.model_eq
#print axioms Prophet58.Geom.secant
#print axioms Prophet58.Geom.local_error
#print axioms Prophet58.Geom.area_deriv
#print axioms Prophet58.Geom.change
#print axioms Prophet58.Geom.area_zero
#print axioms Prophet58.Geom.area_one
#print axioms Prophet58.Geom.slope_angle
#print axioms Prophet58.Geom.squares_nn
#print axioms Prophet58.Geom.squares_succ
#print axioms Prophet58.Geom.subtotal
#print axioms Prophet58.Geom.squares_bound
#print axioms Prophet58.Geom.afford
#print axioms Prophet58.Geom.cover
#print axioms Prophet58.Geom.controlled
#print axioms Prophet58.Geom.fund_root
#print axioms Prophet58.Geom.upper_t
#print axioms Prophet58.Geom.overrun_nn
#print axioms Prophet58.Geom.overrun_le
#print axioms Prophet58.Geom.overrun_limit
#print axioms Prophet58.Geom.bid
#print axioms Prophet58.Geom.lower_t
#print axioms Prophet58.Geom.risk_le
#print axioms Prophet58.Geom.bound
#print axioms Prophet58.Geom.uniform
#print axioms Prophet58.Geom.overrun_formula
#print axioms Prophet58.Geom.finite
#print axioms Prophet58.Geom.gain_le
#print axioms Prophet58.Geom.original
#print axioms Prophet58.Geom.seeded
#print axioms Prophet58.Geom.beta_binomial
#print axioms Prophet58.Geom.tail_strict
#print axioms Prophet58.Geom.separator_iff
#print axioms Prophet58.Geom.unique
#print axioms Prophet58.Geom.comparison
#print axioms Prophet58.Geom.comparison_seeded
