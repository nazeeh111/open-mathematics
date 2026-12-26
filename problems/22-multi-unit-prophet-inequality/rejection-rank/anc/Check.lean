import Prophet58.RankComplete

/-! Checks against the product-law infimum and the conditional probability
of an actual rejection rank given the entire word. -/
namespace Prophet58.Rank
noncomputable section
open IID Real MeasureTheory

variable {M j k m : ℕ} {p : ℝ} {t : Tree}

theorem direct_word (hm : 2 ≤ M) (v : Legal M p M M t) (f : Fits j M t)
    (w : Bits) (u : Path t w) :
    Word j M w ∧ (∑ i ∈ Finset.range M, prob M t w i) = 1 ∧
      ∀ i, i < M → 0 ≤ prob M t w i ∧ Word j (M-1) (erase i M w) :=
  probabilities hm v f w u

theorem direct_length (hm : 2 ≤ M) (v : Legal M p M M t) (f : Fits j M t)
    (w : Bits) (u : Path t w) (i : ℕ) (h : i < M) :
    (erase i M w).length+1 = w.length := by
  obtain ⟨a,_,b⟩ := direct_word hm v f w u
  rw [(b i h).2.length,a.length]
  omega

theorem direct_distance (hm : 2 ≤ M) (hj : 0 < j)
    (v : Legal M p M M t) (f : Fits j M t) :
    cost M t / M ≤ variation M t ∧
    variation M t ≤ 2*√((min j M:ℕ):ℝ)/M := by
  rw [variation_eq]
  exact ⟨floor_bound hm v,uniform hm hj v f⟩

theorem direct_moment (hm : 3 ≤ M) (hj : 0 < j)
    (v : Legal M p M M t) (f : Fits j M t) :
    variation M t ≤ (√((min j M:ℕ):ℝ)+M*√(excess M (min j M)))/(2*M) := by
  rw [variation_eq]
  exact explicit hm hj v f

theorem direct_prices (k m : ℕ) :
    ∃ C : Calibration k m, ∀ q, 0 ≤ q → q ≤ 1 →
      ratioInf (k+1) (k+m+3) * Beta.capped q (k+m+3) (k+1) ≤ original q C.t ∧
        ∀ A, ratioInf (k+1) (k+m+3) * Beta.capped q (k+m+2) (k+1) +
          q*(deficit C.t - cost (m+2) C.t)/(m+2:ℝ) ≤
          avg C.t (fun w => ∑ i ∈ Finset.range (m+2),
            prob (m+2) C.t w i * score q A (k+1) (m+1) (erase i (m+2) w)) := by
  obtain ⟨C,h⟩ := coupling k m
  exact ⟨C,h.2.2⟩

theorem direct_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k m : ℕ) :
    ∃ C : Calibration k m, Comparison k m (seededValue ν (k+1) (k+m+3)) C.t :=
  seeded ν k m

theorem direct_gain (h : 25 ≤ scale k m) :
    ∃ C : Calibration k m, Comparison k m (ratioInf (k+1) (k+m+3)) C.t ∧
    ∀ q, 0 < q → q ≤ 1 → ∀ A,
      ratioInf (k+1) (k+m+3) * Beta.capped q (k+m+2) (k+1) <
        payoff (m+2) (k+1) C.t q A := by
  obtain ⟨C,b,p⟩ := improvement h
  have z : 0 < 59/10000*scale k m-144/1000 := by linarith only [h]
  refine ⟨C,b,fun q a d A => lt_trans ?_ (p q a d A)⟩
  exact lt_add_of_pos_right _ (by positivity)

end
end Prophet58.Rank

#print axioms Prophet58.Rank.direct_word
#print axioms Prophet58.Rank.direct_length
#print axioms Prophet58.Rank.direct_distance
#print axioms Prophet58.Rank.direct_moment
#print axioms Prophet58.Rank.direct_prices
#print axioms Prophet58.Rank.direct_seeded
#print axioms Prophet58.Rank.direct_gain
#print axioms Prophet58.Rank.Rule.up_nn
#print axioms Prophet58.Rank.Rule.down_nn
#print axioms Prophet58.Rank.Rule.balance
#print axioms Prophet58.Rank.average
#print axioms Prophet58.Rank.Rule.shifts
#print axioms Prophet58.Rank.normal
#print axioms Prophet58.Rank.step_rule
#print axioms Prophet58.Rank.mass_mult
#print axioms Prophet58.Rank.energy_mult
#print axioms Prophet58.Rank.spike
#print axioms Prophet58.Rank.mass_put
#print axioms Prophet58.Rank.energy_put
#print axioms Prophet58.Rank.segment
#print axioms Prophet58.Rank.mass_pad
#print axioms Prophet58.Rank.root
#print axioms Prophet58.Rank.State.left
#print axioms Prophet58.Rank.State.right
#print axioms Prophet58.Rank.State.finish
#print axioms Prophet58.Rank.State.complete
#print axioms Prophet58.Rank.Word.length
#print axioms Prophet58.Rank.Word.unchanged
#print axioms Prophet58.Rank.Word.deleted
#print axioms Prophet58.Rank.trues
#print axioms Prophet58.Rank.falses
#print axioms Prophet58.Rank.Path.word
#print axioms Prophet58.Rank.avg_const
#print axioms Prophet58.Rank.avg_shift
#print axioms Prophet58.Rank.avg_compare
#print axioms Prophet58.Rank.next_rule
#print axioms Prophet58.Rank.finish_state
#print axioms Prophet58.Rank.normalized
#print axioms Prophet58.Rank.old
#print axioms Prophet58.Rank.total
#print axioms Prophet58.Rank.avg_equal
#print axioms Prophet58.Rank.avg_sum
#print axioms Prophet58.Rank.prior_mean
#print axioms Prophet58.Rank.split_at
#print axioms Prophet58.Rank.State.prior_eq
#print axioms Prophet58.Rank.future_mean
#print axioms Prophet58.Rank.price_layer
#print axioms Prophet58.Rank.score_full
#print axioms Prophet58.Rank.score_forced
#print axioms Prophet58.Rank.erase_zeros
#print axioms Prophet58.Rank.fee_full
#print axioms Prophet58.Rank.fee_forced
#print axioms Prophet58.Rank.cell_take
#print axioms Prophet58.Rank.erase_out
#print axioms Prophet58.Rank.cell_pass
#print axioms Prophet58.Rank.prefix_sum
#print axioms Prophet58.Rank.suffix_sum
#print axioms Prophet58.Rank.fee_take
#print axioms Prophet58.Rank.fee_pass
#print axioms Prophet58.Rank.avg_inc
#print axioms Prophet58.Rank.take_score
#print axioms Prophet58.Rank.old_after
#print axioms Prophet58.Rank.pass_score
#print axioms Prophet58.Rank.price_both
#print axioms Prophet58.Rank.settle
#print axioms Prophet58.Rank.dominate
#print axioms Prophet58.Rank.linear_abs
#print axioms Prophet58.Rank.distance_split
#print axioms Prophet58.Rank.State.tail
#print axioms Prophet58.Rank.base
#print axioms Prophet58.Rank.settle_full
#print axioms Prophet58.Rank.settle_clip
#print axioms Prophet58.Rank.disc_pos
#print axioms Prophet58.Rank.disc_small
#print axioms Prophet58.Rank.Rule.shift_bound
#print axioms Prophet58.Rank.Rule.squares
#print axioms Prophet58.Rank.bank_mono
#print axioms Prophet58.Rank.bank_base
#print axioms Prophet58.Rank.Rule.allowance
#print axioms Prophet58.Rank.end_le
#print axioms Prophet58.Rank.Rule.spatial
#print axioms Prophet58.Rank.Rule.budget
#print axioms Prophet58.Rank.Rule.together
#print axioms Prophet58.Rank.advance
#print axioms Prophet58.Rank.positive_energy
#print axioms Prophet58.Rank.zero_state
#print axioms Prophet58.Rank.pass_estimate
#print axioms Prophet58.Rank.estimate
#print axioms Prophet58.Rank.room
#print axioms Prophet58.Rank.inflation
#print axioms Prophet58.Rank.risk_eq
#print axioms Prophet58.Rank.rough
#print axioms Prophet58.Rank.start
#print axioms Prophet58.Rank.explicit
#print axioms Prophet58.Rank.unit
#print axioms Prophet58.Rank.uniform
#print axioms Prophet58.Rank.last
#print axioms Prophet58.Rank.force
#print axioms Prophet58.Rank.floor_bound
#print axioms Prophet58.Rank.avg_div
#print axioms Prophet58.Rank.probabilities
#print axioms Prophet58.Rank.variation_eq
#print axioms Prophet58.Rank.payoff_eq
#print axioms Prophet58.Rank.price_bound
#print axioms Prophet58.Rank.long_label
#print axioms Prophet58.Rank.labelled
#print axioms Prophet58.Rank.long
#print axioms Prophet58.Rank.legal
#print axioms Prophet58.Rank.short
#print axioms Prophet58.Rank.distance_bounds
#print axioms Prophet58.Rank.coupled
#print axioms Prophet58.Rank.coupling
#print axioms Prophet58.Rank.seeded
#print axioms Prophet58.Rank.improvement
