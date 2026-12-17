import Prophet58.EnvelopeComplete

/-! Direct application. Each individual ratio uses decisions on the
corresponding product law and a fixed independent source of randomness. -/
namespace Prophet58.IID
noncomputable section
open CurveTransfer Set MeasureTheory

def score (L : Law) (n k : ℕ) :=
  ∫ w, sSup (topKSums w k) ∂draws L n

variable {k n N : ℕ} {δ : ℝ}

def qualifies (k n N : ℕ) (d : Mass) (G : Law) :=
  mean G = 1 ∧ score G N k = score d.law n k ∧
    ∀ x ∈ Icc (0:ℝ) 1, Threshold.integrated G x ≤
      x+d.c*(((n:ℝ)-k)/(N-k:ℝ)+(1-((n:ℝ)-k)/(N-k:ℝ))*x)

theorem direct_qualifies (h : k < n) (u : n < N) (d : Mass) (F : Law) :
    qualifies k n N d F ↔ Eligible k n N d F := by
  unfold qualifies score
  rw [original_prophet F (h.trans u).le,original_prophet d.law h.le]
  rfl

theorem direct_margin (hk : 1 ≤ k) (hn : k < n) (hu : n < N) (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧ mean d.law = 1 ∧
      (∃ G : Output, qualifies k n N d G.law) ∧
      0 < gainBound k n N d.c ∧
      ∀ L, qualifies k n N d L →
        online d.law n k + gainBound k n N d.c ≤ online L N k := by
  simp only [direct_qualifies hn hu]
  exact simultaneous hk hn hu hd

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem direct_reversal (hk : 1 ≤ k) (hn : k < n) (hu : n < N) (hd : 0 < δ) :
    ∃ d : Mass, d.c < δ ∧ mean d.law = 1 ∧
      (∃ G : Output, qualifies k n N d G.law) ∧
      ∀ F, qualifies k n N d F →
        sSup (seededRewards ν d.law n k) / score d.law n k <
          sSup (seededRewards ν F N k) / score F N k := by
  simp only [direct_qualifies hn hu]
  exact CurveTransfer.actual ν hk hn hu hd

theorem direct_impossible (hk : 1 ≤ k) (hn : k < n) (hu : n < N) :
    ¬ ∃ T : Law → Law, (∀ d : Mass, qualifies k n N d (T d.law)) ∧
      ∀ F, sSup (seededRewards ν (T F) N k) / score (T F) N k ≤
           sSup (seededRewards ν F n k) / score F n k := by
  simp only [direct_qualifies hn hu]
  exact no_map ν hk hn hu

end
end Prophet58.IID

#check Prophet58.IID.direct_qualifies
#check Prophet58.IID.direct_margin
#check Prophet58.IID.direct_reversal
#check Prophet58.IID.direct_impossible
#check Prophet58.CurveTransfer.simultaneous
#check Prophet58.CurveTransfer.actual
#check Prophet58.CurveTransfer.no_map

#print axioms Prophet58.IID.direct_qualifies
#print axioms Prophet58.IID.direct_margin
#print axioms Prophet58.IID.direct_reversal
#print axioms Prophet58.IID.direct_impossible
#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.Threshold.interchange
#print axioms Prophet58.Threshold.supply_limit
#print axioms Prophet58.Threshold.rows
#print axioms Prophet58.CurveTransfer.Mass.mean_one
#print axioms Prophet58.CurveTransfer.Mass.high
#print axioms Prophet58.CurveTransfer.Mass.layers
#print axioms Prophet58.CurveTransfer.Mass.exact_supply
#print axioms Prophet58.CurveTransfer.Mass.curve_eq
#print axioms Prophet58.CurveTransfer.linear
#print axioms Prophet58.CurveTransfer.Mass.lift_bound
#print axioms Prophet58.CurveTransfer.Mass.partition
#print axioms Prophet58.CurveTransfer.radii
#print axioms Prophet58.CurveTransfer.eventually_one
#print axioms Prophet58.CurveTransfer.approaches
#print axioms Prophet58.CurveTransfer.near
#print axioms Prophet58.CurveTransfer.idle
#print axioms Prophet58.CurveTransfer.step
#print axioms Prophet58.CurveTransfer.late
#print axioms Prophet58.CurveTransfer.early
#print axioms Prophet58.CurveTransfer.run
#print axioms Prophet58.CurveTransfer.positive
#print axioms Prophet58.CurveTransfer.fee_pos
#print axioms Prophet58.CurveTransfer.get_point
#print axioms Prophet58.CurveTransfer.actions
#print axioms Prophet58.CurveTransfer.cap_supply
#print axioms Prophet58.CurveTransfer.rate_pos
#print axioms Prophet58.CurveTransfer.rate_lt
#print axioms Prophet58.CurveTransfer.rate_eq
#print axioms Prophet58.CurveTransfer.room_pos
#print axioms Prophet58.CurveTransfer.room_lt
#print axioms Prophet58.CurveTransfer.bill_eq
#print axioms Prophet58.CurveTransfer.separation
#print axioms Prophet58.CurveTransfer.obstruction
#print axioms Prophet58.CurveTransfer.cap_strict
#print axioms Prophet58.CurveTransfer.cap_slots
#print axioms Prophet58.CurveTransfer.cap_time
#print axioms Prophet58.CurveTransfer.cap_longer
#print axioms Prophet58.CurveTransfer.cap_lower
#print axioms Prophet58.CurveTransfer.scaled_cap
#print axioms Prophet58.CurveTransfer.solve
#print axioms Prophet58.CurveTransfer.Output.mass
#print axioms Prophet58.CurveTransfer.Output.nn
#print axioms Prophet58.CurveTransfer.Output.mean_eq
#print axioms Prophet58.CurveTransfer.Output.freq_eq
#print axioms Prophet58.CurveTransfer.Output.areas
#print axioms Prophet58.CurveTransfer.Output.payoff
#print axioms Prophet58.CurveTransfer.Output.benchmark
#print axioms Prophet58.CurveTransfer.Output.curve
#print axioms Prophet58.CurveTransfer.middle_ge
#print axioms Prophet58.CurveTransfer.cut_balance
#print axioms Prophet58.CurveTransfer.cut_range
#print axioms Prophet58.CurveTransfer.high_end
#print axioms Prophet58.CurveTransfer.low_end
#print axioms Prophet58.CurveTransfer.encoded
#print axioms Prophet58.CurveTransfer.exists_output
#print axioms Prophet58.CurveTransfer.uniform
#print axioms Prophet58.CurveTransfer.gain_pos
#print axioms Prophet58.CurveTransfer.simultaneous
#print axioms Prophet58.CurveTransfer.individual_eq
#print axioms Prophet58.CurveTransfer.actual
#print axioms Prophet58.CurveTransfer.no_map
