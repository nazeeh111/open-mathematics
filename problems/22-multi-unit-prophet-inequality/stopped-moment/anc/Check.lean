import Prophet58.MomentComplete

/-! The numeric lower bound on the loss, in terms of suprema over
measurable decision events under the product experiment. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Real

def directRatio (k N : ℕ) := sInf (range fun F : Law =>
  sSup (decisionRewards F N k) / (∫ w, sSup (topKSums w k) ∂draws F N))

theorem directRatio_eq (k N : ℕ) : directRatio k N = ratioInf k N := by
  simp only [directRatio, ratioInf, rewards_eq]

def lowerLoss (k N : ℕ) :=
  let D := √((k:ℝ)*((N:ℝ)-k)/N)
  let d := D/((N:ℝ)-k)
  let e := D/k
  D*(15265/100000+1175/10000*e-15/1000*e^2-1/10*d*e-103/1000*d^2)

theorem lowerLoss_eq (k N : ℕ) :
    lowerLoss k N = Moment.estimate k ((N:ℝ)-k) := by
  unfold lowerLoss Moment.estimate Moment.target
  dsimp only
  rw [show (k:ℝ)+(N-k:ℝ)=N by ring]
  ring

theorem direct_loss (k N : ℕ) (hk : 4 ≤ k) (hn : k+4 ≤ N) :
    lowerLoss k N < k*(1-directRatio k N) := by
  rw [lowerLoss_eq,directRatio_eq]
  exact moment_loss hk hn

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k N : ℕ) (hk : 4 ≤ k) (hn : k+4 ≤ N) :
    lowerLoss k N < k*(1-sInf (range fun F : Law =>
      sSup (seededRewards ν F N k) / (∫ w, sSup (topKSums w k) ∂draws F N))) := by
  rw [lowerLoss_eq]
  exact moment_seeded ν hk hn

end
end Prophet58.IID

#check Prophet58.IID.direct_loss
#check Prophet58.IID.direct_seeded
#check Prophet58.IID.dual_every_law
#check Prophet58.Moment.deletion
#check Prophet58.IID.moment_loss

#print axioms Prophet58.IID.direct_loss
#print axioms Prophet58.IID.direct_seeded
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Calibration.tilt
#print axioms Prophet58.Dual.table_supports
#print axioms Prophet58.Dual.odds_line
#print axioms Prophet58.Dual.shared
#print axioms Prophet58.Dual.root
#print axioms Prophet58.Dual.slice_concave
#print axioms Prophet58.Dual.due_lower
#print axioms Prophet58.Dual.integrable_height
#print axioms Prophet58.Dual.total_slice
#print axioms Prophet58.Dual.due_integral
#print axioms Prophet58.Dual.tree_integral
#print axioms Prophet58.Dual.lower
#print axioms Prophet58.Dual.upper
#print axioms Prophet58.Dual.comparison
#print axioms Prophet58.Dual.all_laws
#print axioms Prophet58.IID.dual_every_law
#print axioms Prophet58.deficit_test
#print axioms Prophet58.Beta.fourth
#print axioms Prophet58.Moment.Jet.round
#print axioms Prophet58.Moment.Jet.Fits.mul
#print axioms Prophet58.Moment.Jet.Fits.inverse
#print axioms Prophet58.Moment.Jet.valid_chain
#print axioms Prophet58.Moment.Jet.sound
#print axioms Prophet58.Moment.Jet.shape_ok
#print axioms Prophet58.Moment.Jet.checked
#print axioms Prophet58.Moment.Jet.domain
#print axioms Prophet58.Moment.under
#print axioms Prophet58.Moment.upper_series
#print axioms Prophet58.Moment.adjusted
#print axioms Prophet58.Moment.central
#print axioms Prophet58.Moment.expand
#print axioms Prophet58.Moment.last
#print axioms Prophet58.Moment.Chain.identity
#print axioms Prophet58.Moment.Chain.step
#print axioms Prophet58.Moment.Chain.flow_step
#print axioms Prophet58.Moment.Chain.sum_bound
#print axioms Prophet58.Moment.simple
#print axioms Prophet58.Moment.moment
#print axioms Prophet58.Moment.loss
#print axioms Prophet58.Moment.estimate_bound
#print axioms Prophet58.Moment.original_loss
#print axioms Prophet58.Moment.verified_bound
#print axioms Prophet58.Moment.deletion
#print axioms Prophet58.IID.moment_loss
#print axioms Prophet58.IID.moment_seeded
