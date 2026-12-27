import Prophet58.HeightExplicit

/-! Direct applications with the original product-space online and
hindsight objectives and a cap measured relative to the input mean. -/
namespace Prophet58.Height
noncomputable section
open IID Threshold Real MeasureTheory

variable {k t : ℕ} {B : ℝ}

theorem direct_loss (hk : 1 ≤ k) (ht : k < t) (hb : 1 ≤ B) :
    0 ≤ cappedInf k t B - ratioInf k t ∧
    cappedInf k t B - ratioInf k t ≤ (t.choose (k+1):ℝ) / (t * B^k) := by
  obtain ⟨l,u,v⟩ := comparison hk ht hb
  exact ⟨l,u.trans v⟩

theorem direct_share (hk : 1 ≤ k) (ht : k < t) (hb : 1 ≤ B) :
    B * Beta.capped (1/B) t k / t * cappedInf k t B ≤ ratioInf k t :=
  retained_inf hk ht hb

theorem direct_approx (hk : 1 ≤ k) (ht : k < t) (hb : 1 ≤ B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧
      sSup (rewards D.law t k) / (∫ w, sSup (topKSums w k) ∂draws D.law t) <
        ratioInf k t + (t.choose (k+1):ℝ) / (t * B^k) + ε :=
  approximate hk ht hb he

theorem direct_two {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (ht : 2 ≤ t) :
    ∃ D : Sample, (∀ᵐ x ∂D.law.μ, x ≤ 7*((t:ℝ)+1)^2 * mean D.law) ∧
      sSup (seededRewards ν D.law (t+1) 2) /
        (∫ w, sSup (topKSums w 2) ∂draws D.law (t+1)) < seededValue ν 2 t :=
  two_randomized ν ht

theorem direct_small (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (range : k ≤ 4 ∨ t+1-k ≤ 17)
    (size : 400*((t:ℝ)+1)^(k+2) ≤ √(k:ℝ) * (k+1).factorial * B^k) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧
      score k (t+1) D.law < ratioInf k t :=
  small hk ht hb range size

theorem direct_long (hk : 1 ≤ k) (ht : k ≤ t) (hb : 1 ≤ B)
    (range : 24245 ≤ t+1 ∨ 23603 ≤ t+1-k)
    (size : 10000*((t:ℝ)+1)^(k+2) ≤ √(k:ℝ) * (k+1).factorial * B^k) :
    cappedInf k (t+1) B < ratioInf k t ∧ cappedInf k (t+1) B < cappedInf k t B :=
  strict_under_cap hk ht hb (large hk ht hb range size)

end
end Prophet58.Height

#print axioms Prophet58.Height.direct_loss
#print axioms Prophet58.Height.direct_share
#print axioms Prophet58.Height.direct_approx
#print axioms Prophet58.Height.direct_two
#print axioms Prophet58.Height.direct_small
#print axioms Prophet58.Height.direct_long
#print axioms Prophet58.Height.overflow
#print axioms Prophet58.Height.positive
#print axioms Prophet58.Height.at_most_one
#print axioms Prophet58.Height.share_error
#print axioms Prophet58.Height.ramp_cont
#print axioms Prophet58.Height.ramp_supply
#print axioms Prophet58.Height.Cut.cont
#print axioms Prophet58.Height.Cut.mu_pos
#print axioms Prophet58.Height.Cut.zero
#print axioms Prophet58.Height.Cut.one
#print axioms Prophet58.Height.Cut.mono
#print axioms Prophet58.Height.Cut.concave
#print axioms Prophet58.Height.Cut.step_nn
#print axioms Prophet58.Height.Cut.step_mono
#print axioms Prophet58.Height.Cut.total_step
#print axioms Prophet58.Height.Cut.last_node
#print axioms Prophet58.Height.Cut.sample_total
#print axioms Prophet58.Height.Cut.mean_eq
#print axioms Prophet58.Height.Cut.capped
#print axioms Prophet58.Height.Cut.online_upper
#print axioms Prophet58.Height.Cut.online_root
#print axioms Prophet58.Height.Cut.minor_cont
#print axioms Prophet58.Height.Cut.minor_range
#print axioms Prophet58.Height.Cut.minor_bound
#print axioms Prophet58.Height.Cut.minor_point
#print axioms Prophet58.Height.Cut.witness
#print axioms Prophet58.Height.Cut.product_lower
#print axioms Prophet58.Height.Cut.pointwise
#print axioms Prophet58.Height.Cut.retained
#print axioms Prophet58.Height.finite
#print axioms Prophet58.Height.error_witness
#print axioms Prophet58.Height.sample_within
#print axioms Prophet58.Height.sample_exists
#print axioms Prophet58.Height.score_eq
#print axioms Prophet58.Height.score_seeded
#print axioms Prophet58.Height.score_bounds
#print axioms Prophet58.Height.cap_upper
#print axioms Prophet58.Height.cap_bounds
#print axioms Prophet58.Height.inf_le_one
#print axioms Prophet58.Height.original_pos
#print axioms Prophet58.Height.multiplicative_sample
#print axioms Prophet58.Height.finite_sample
#print axioms Prophet58.Height.retained_inf
#print axioms Prophet58.Height.comparison
#print axioms Prophet58.Height.approximate
#print axioms Prophet58.Height.witness
#print axioms Prophet58.Height.seeded
#print axioms Prophet58.Height.strict_under_cap
#print axioms Prophet58.Height.two
#print axioms Prophet58.Height.long
#print axioms Prophet58.Height.binomial_bound
#print axioms Prophet58.Height.root_lower
#print axioms Prophet58.Height.scale_lower
#print axioms Prophet58.Height.quadratic
#print axioms Prophet58.Height.guarantee
#print axioms Prophet58.Height.small
#print axioms Prophet58.Height.large
#print axioms Prophet58.Height.two_explicit
#print axioms Prophet58.Height.two_randomized
