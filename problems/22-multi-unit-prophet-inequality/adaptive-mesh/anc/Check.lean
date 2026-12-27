import Lag.Original
import Lag.Explicit

/-! Standalone applications to the original infimum at consecutive
horizons. The two seed laws may be specified independently. -/
namespace Prophet58.Lag.Audit
noncomputable section
open Real MeasureTheory Set IID

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
attribute [local irreducible] Lag.window Skew.residual Dilation.budget

theorem tree {m : ℕ} (q : ℝ) (T : Tree)
    (hm : 13 ≤ m+2) (hp : 0 < q) (hu : q < 1)
    (h : Valid (m+2) (1-q) (feedback m) (m+2) (m+2) T) :
    cost (m+2) T ≤
      399/1000*√(7*((m:ℝ)+2)/54*(1-q+q^2/4)+q) :=
  explicit_price hm hp hu h

theorem counts :
    Lag.window.card = 11321285 ∧
      Lag.window ⊆ Skew.residual ∧
      (Skew.residual \ Lag.window).card = 1422253 :=
  ⟨card_window,Lag.subset,removed⟩

variable {k n : ℕ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem original (hk : 1500 ≤ k) (hn : k ≤ n) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      sInf (range fun F : Law =>
        sSup (rewards F n k) / (∫ w, sSup (topKSums w k) ∂draws F n)) -
      sInf (range fun F : Law =>
        sSup (rewards F (n+1) k) / (∫ w, sSup (topKSums w k) ∂draws F (n+1))) :=
  all_horizons hk hn

theorem randomized (hk : 1500 ≤ k) (hn : k ≤ n) :
    1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      sInf (range fun F : Law =>
        sSup (seededRewards ν F n k) / (∫ w, sSup (topKSums w k) ∂draws F n)) -
      sInf (range fun F : Law =>
        sSup (seededRewards ν' F (n+1) k) / (∫ w, sSup (topKSums w k) ∂draws F (n+1))) :=
  Lag.seeded ν ν' hk hn

theorem beyond (hk : 1 ≤ k) (hn : k ≤ n)
    (h : (⟨k,n+1-k⟩ : Σ _k : ℕ, ℕ) ∉ Lag.window) :
    sInf (range fun F : Law =>
      sSup (seededRewards ν' F (n+1) k) / (∫ w, sSup (topKSums w k) ∂draws F (n+1))) <
    sInf (range fun F : Law =>
      sSup (seededRewards ν F n k) / (∫ w, sSup (topKSums w k) ∂draws F n)) := by
  change seededValue ν' k (n+1) < seededValue ν k n
  rw [seeded_original,seeded_original]
  exact Lag.outside hk hn h

theorem criterion :
    (∀ k n : ℕ, 1 ≤ k → k ≤ n →
      sInf (range fun F : Law =>
        sSup (rewards F (n+1) k) / (∫ w, sSup (topKSums w k) ∂draws F (n+1))) ≤
      sInf (range fun F : Law =>
        sSup (rewards F n k) / (∫ w, sSup (topKSums w k) ∂draws F n))) ↔
    (∀ k m : ℕ, (⟨k,m⟩ : Σ _k : ℕ, ℕ) ∈ Lag.window →
      ratioInf k (k+m) ≤ ratioInf k (k+m-1)) := Lag.reduction

end
end Prophet58.Lag.Audit

#print axioms Prophet58.Lag.jump_anti
#print axioms Prophet58.Lag.jump_le
#print axioms Prophet58.Lag.jump_sq
#print axioms Prophet58.Lag.positive
#print axioms Prophet58.Lag.Mesh.start
#print axioms Prophet58.Lag.Mesh.move
#print axioms Prophet58.Lag.Mesh.gap
#print axioms Prophet58.Lag.Mesh.range
#print axioms Prophet58.Lag.Mesh.pos
#print axioms Prophet58.Lag.Mesh.g_le
#print axioms Prophet58.Lag.Mesh.strict
#print axioms Prophet58.Lag.Mesh.slope_bound
#print axioms Prophet58.Lag.Mesh.back
#print axioms Prophet58.Lag.Mesh.ordered
#print axioms Prophet58.Lag.Mesh.past
#print axioms Prophet58.Lag.Mesh.cell
#print axioms Prophet58.Lag.Mesh.len
#print axioms Prophet58.Lag.Mesh.position
#print axioms Prophet58.Lag.Mesh.mean
#print axioms Prophet58.Lag.Mesh.stable
#print axioms Prophet58.Lag.Mesh.at_stage
#print axioms Prophet58.Lag.Mesh.initial
#print axioms Prophet58.Lag.Mesh.equation
#print axioms Prophet58.Lag.Mesh.end_point
#print axioms Prophet58.Lag.Mesh.on_prefix
#print axioms Prophet58.Lag.Mesh.moments
#print axioms Prophet58.Lag.Mesh.variance_step
#print axioms Prophet58.Lag.Mesh.at_cell
#print axioms Prophet58.Lag.Mesh.nested
#print axioms Prophet58.Lag.Mesh.upto
#print axioms Prophet58.Lag.Mesh.real_roots
#print axioms Prophet58.Lag.shift_zero
#print axioms Prophet58.Lag.shift_bound
#print axioms Prophet58.Lag.shift_step
#print axioms Prophet58.Lag.Mesh.zero_reserve
#print axioms Prophet58.Lag.Mesh.transition_bound
#print axioms Prophet58.Lag.Mesh.ceiling
#print axioms Prophet58.Lag.Mesh.zero_var
#print axioms Prophet58.Lag.Mesh.payment
#print axioms Prophet58.Lag.Mesh.piece
#print axioms Prophet58.Lag.Mesh.last
#print axioms Prophet58.Lag.Mesh.inside
#print axioms Prophet58.Lag.Mesh.charged
#print axioms Prophet58.Lag.Mesh.cost_variance
#print axioms Prophet58.Lag.Mesh.price_zero
#print axioms Prophet58.Lag.Mesh.boundary
#print axioms Prophet58.Lag.Mesh.derived
#print axioms Prophet58.Lag.Mesh.segment
#print axioms Prophet58.Lag.Mesh.ends
#print axioms Prophet58.Lag.Mesh.joins
#print axioms Prophet58.Lag.Mesh.support
#print axioms Prophet58.Lag.Mesh.tangent
#print axioms Prophet58.Lag.Mesh.origin
#print axioms Prophet58.Lag.Mesh.link
#print axioms Prophet58.Lag.Mesh.link_weight
#print axioms Prophet58.Lag.Mesh.first_rise
#print axioms Prophet58.Lag.Mesh.across
#print axioms Prophet58.Lag.Mesh.following
#print axioms Prophet58.Lag.Mesh.from_zero
#print axioms Prophet58.Lag.Mesh.ordered_price
#print axioms Prophet58.Lag.Mesh.nonnegative
#print axioms Prophet58.Lag.chord
#print axioms Prophet58.Lag.Mesh.end_zero
#print axioms Prophet58.Lag.Mesh.start_zero
#print axioms Prophet58.Lag.Mesh.from_left
#print axioms Prophet58.Lag.Mesh.from_right
#print axioms Prophet58.Lag.proportion
#print axioms Prophet58.Lag.lower_mix
#print axioms Prophet58.Lag.Mesh.action
#print axioms Prophet58.Lag.Mesh.walk
#print axioms Prophet58.Lag.Mesh.leave
#print axioms Prophet58.Lag.Mesh.root_variance
#print axioms Prophet58.Lag.Mesh.price_bound
#print axioms Prophet58.Lag.Mesh.deletion
#print axioms Prophet58.Lag.factorization
#print axioms Prophet58.Lag.explicit_price
#print axioms Prophet58.Lag.race_le
#print axioms Prophet58.Lag.log_minus
#print axioms Prophet58.Lag.exponent
#print axioms Prophet58.Lag.at_cutoff
#print axioms Prophet58.Lag.Zone.kp
#print axioms Prophet58.Lag.Zone.size
#print axioms Prophet58.Lag.Zone.mp
#print axioms Prophet58.Lag.Zone.frac
#print axioms Prophet58.Lag.Zone.ratio
#print axioms Prophet58.Lag.Zone.left
#print axioms Prophet58.Lag.Zone.right
#print axioms Prophet58.Lag.Zone.loss
#print axioms Prophet58.Lag.Zone.large_tail
#print axioms Prophet58.Lag.Zone.gap
#print axioms Prophet58.Lag.Zone.step_range
#print axioms Prophet58.Lag.Zone.shifted
#print axioms Prophet58.Lag.Zone.second
#print axioms Prophet58.Lag.Zone.third
#print axioms Prophet58.Lag.cap
#print axioms Prophet58.Lag.Zone.ratio_eq
#print axioms Prophet58.Lag.Zone.step_small
#print axioms Prophet58.Lag.Zone.factor_bound
#print axioms Prophet58.Lag.Zone.variance_budget
#print axioms Prophet58.Lag.Zone.allow_pos
#print axioms Prophet58.Lag.Zone.scale_lower
#print axioms Prophet58.Lag.Zone.allow_min
#print axioms Prophet58.Lag.Zone.allow_total
#print axioms Prophet58.Lag.Zone.slack
#print axioms Prophet58.Lag.zone
#print axioms Prophet58.Lag.internal
#print axioms Prophet58.Lag.gain
#print axioms Prophet58.Lag.subtotal_eq
#print axioms Prophet58.Lag.mem_window
#print axioms Prophet58.Lag.card_eq
#print axioms Prophet58.Lag.total_count
#print axioms Prophet58.Lag.card_window
#print axioms Prophet58.Lag.subset
#print axioms Prophet58.Lag.removed
#print axioms Prophet58.Lag.all_horizons
#print axioms Prophet58.Lag.strict
#print axioms Prophet58.Lag.seeded
#print axioms Prophet58.Lag.outside
#print axioms Prophet58.Lag.reduction
#print axioms Prophet58.Lag.Audit.tree
#print axioms Prophet58.Lag.Audit.counts
#print axioms Prophet58.Lag.Audit.original
#print axioms Prophet58.Lag.Audit.randomized
#print axioms Prophet58.Lag.Audit.beyond
#print axioms Prophet58.Lag.Audit.criterion
