import Prophet58.BulkComplete

/-! Applications phrased without the Bellman recursion, the calibrated
tree, or any certificate hypotheses. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set Filter Topology Real

def directRatio (k n : ℕ) := sInf (range fun L : Law =>
  sSup (decisionRewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))

theorem directRatio_eq (k n : ℕ) : directRatio k n = ratioInf k n := by
  simp only [directRatio, ratioInf, rewards_eq]

theorem large_drop (k n : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (hd : 10^8*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    (71/10000*√(k*((n:ℝ)+1-k)/((n:ℝ)+1))-73/5) / (((n:ℝ)+1-k)*n) <
      directRatio k n - directRatio k (n+1) := by
  rw [directRatio_eq,directRatio_eq]
  exact bulk_explicit hk hn hd

theorem large_seed {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (k n : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (hd : 10^8*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    (1/(200*n:ℝ))*√((k:ℝ)/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      seededValue ν k n - seededValue ν k (n+1) := by
  have q := bulk_seeded ν hk hn hd
  unfold requested at q
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
  have e : 1/(200*n:ℝ)=5*(1/(1000*n:ℝ)) := by field_simp;ring
  rw [e,mul_assoc]
  exact q

theorem large_limit (k n : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (hd : 10^8*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    let L := ⨅ i : ℕ, directRatio k (n+i)
    StrictAnti (fun i : ℕ => directRatio k (n+i)) ∧
    Tendsto (directRatio k) atTop (𝓝 L) ∧
    L + 2*√(k:ℝ)/(200*(n:ℝ)*(1+√(((n:ℝ)+1-k)/((n:ℝ)+1)))) < directRatio k n := by
  have e : directRatio k = ratioInf k := funext (directRatio_eq k)
  rw [e]
  exact bulk_limit hk hn hd

end
end Prophet58.IID

#check Prophet58.IID.large_drop
#check Prophet58.IID.large_seed
#check Prophet58.IID.large_limit
#check Prophet58.IID.bulk_rational

#print axioms Prophet58.IID.large_drop
#print axioms Prophet58.IID.large_seed
#print axioms Prophet58.IID.large_limit
#print axioms Prophet58.IID.original
#print axioms Prophet58.IID.seeded_original
#print axioms Prophet58.IID.topK
#print axioms Prophet58.Threshold.maximizer
#print axioms Prophet58.calibration
#print axioms Prophet58.Calibration.comparison
#print axioms Prophet58.Calibration.tilt
#print axioms Prophet58.Beta.half
#print axioms Prophet58.Bulk.residual_lower
#print axioms Prophet58.Bulk.peak_bound
#print axioms Prophet58.Bulk.mills_step
#print axioms Prophet58.Bulk.edge_bound
#print axioms Prophet58.Bulk.moment
#print axioms Prophet58.Bulk.deficit_bound
#print axioms Prophet58.Bulk.Normal.endpoints
#print axioms Prophet58.Bulk.Normal.support
#print axioms Prophet58.Bulk.Normal.profile
#print axioms Prophet58.Bulk.passed
#print axioms Prophet58.Bulk.rational_profile
#print axioms Prophet58.Bulk.clock_max
#print axioms Prophet58.Bulk.clock_step
#print axioms Prophet58.Bulk.balance
#print axioms Prophet58.Bulk.combine
#print axioms Prophet58.Bulk.walk
#print axioms Prophet58.Bulk.root_bound
#print axioms Prophet58.Bulk.second
#print axioms Prophet58.Bulk.pooled
#print axioms Prophet58.Bulk.cost_bound
#print axioms Prophet58.Bulk.effective_margin
#print axioms Prophet58.Bulk.explicit
#print axioms Prophet58.Bulk.compare
#print axioms Prophet58.Bulk.increment_bound
#print axioms Prophet58.Bulk.improved
#print axioms Prophet58.IID.bulk_explicit
#print axioms Prophet58.IID.bulk_gap
#print axioms Prophet58.IID.bulk_decreasing
#print axioms Prophet58.IID.bulk_rational
#print axioms Prophet58.IID.bulk_seeded
#print axioms Prophet58.IID.bulk_limit
