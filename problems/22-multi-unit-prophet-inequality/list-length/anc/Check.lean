import Ticket.Length
import Ticket.Exact

/-! Applications spelled out directly in the product-space model. The
two seed spaces and the laws at the two horizons are independent choices.
The distribution on entries draws with replacement. -/
namespace Prophet58.Ticket.Audit
noncomputable section
open MeasureTheory Set Threshold IID Height
set_option maxHeartbeats 1600000

variable {k n t L : ℕ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem many (F : Law) (hk : 2 ≤ k) (hn : k < n) (m : ℕ) :
    ∃ D : Sample, D.size = m+1 ∧ mean D.law = mean F ∧
      sSup (seededRewards ν D.law n k) ≤ sSup (seededRewards ν' F n k) ∧
      (1-(n:ℝ)^2/2*(1/((m:ℝ)+1))^2) * (∫ x, sSup (topKSums x k) ∂draws F n) ≤
        (∫ x, sSup (topKSums x k) ∂draws D.law n) ∧
      score k n D.law ≤ score k n F + (n:ℝ)^2/2*(1/((m:ℝ)+1))^2 := by
  refine ⟨sample F m,rfl,mean_eq F m,?_,?_,multi_score F m hk hn⟩
  · rw [(seeded_optimal ν _ n k).csSup_eq,(seeded_optimal ν' F n k).csSup_eq]
    exact online_le F m n k
  rw [original_prophet F hn.le,original_prophet _ hn.le]
  exact multi_reward F m hk hn

theorem single (F : Law) (hn : 2 ≤ n) (m : ℕ) (hl : n ≤ m+1) :
    ∃ D : Sample, D.size = m+1 ∧ mean D.law = mean F ∧
      sSup (seededRewards ν D.law n 1) ≤ sSup (seededRewards ν' F n 1) ∧
      (1-(n:ℝ)*(1/((m:ℝ)+1))) * (∫ x, sSup (topKSums x 1) ∂draws F n) ≤
        (∫ x, sSup (topKSums x 1) ∂draws D.law n) ∧
      score 1 n D.law ≤ score 1 n F + (n:ℝ)*(1/((m:ℝ)+1)) := by
  refine ⟨sample F m,rfl,mean_eq F m,?_,?_,first_score F m hn hl⟩
  · rw [(seeded_optimal ν _ n 1).csSup_eq,(seeded_optimal ν' F n 1).csSup_eq]
    exact online_le F m n 1
  have hu : 1 ≤ n := by omega
  rw [original_prophet F hu,original_prophet _ hu]
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = j+2 by omega]
  exact one_reward F m j (by omega)

theorem middle (hk : 2 ≤ k) (ht : k ≤ t)
    (hl : 12*(t+1)^2 ≤ L)
    (zone : k ≤ 4 ∨ t+1-k ≤ 17 ∨ 44*(t+1-k) ≤ k ∨ 1849*(t+1) ≤ k*(t+1-k)) :
    beats k t L := by
  rcases zone with h|h|h|h
  · exact multi_small hk ht hl (Or.inl h)
  · exact multi_small hk ht hl (Or.inr h)
  · refine quadratic_size (C:=400) (A:=12) hk ht (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast hl) ?_
    exact outer_gap (by omega) ht (Or.inr (Or.inr (Or.inl h)))
  refine quadratic_size (C:=400) (A:=12) hk ht (by norm_num) (by norm_num)
    (by norm_num) (by exact_mod_cast hl) (Skew.strong (by omega) ht ?_)
  rw [← Nat.cast_le (α:=ℝ)] at h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show k ≤ t+1 by omega),
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  exact h

theorem broad (hk : 2 ≤ k) (ht : k ≤ t)
    (hl : 60*(t+1)^2 ≤ L)
    (zone : 24245 ≤ t+1 ∨ 23603 ≤ t+1-k ∨ 625*(t+1) ≤ k*(t+1-k)) :
    beats k t L := by
  rcases zone with h|h|h
  · exact multi_long hk ht hl (Or.inl h)
  · exact multi_long hk ht hl (Or.inr h)
  exact quadratic_size (C:=10000) (A:=60) hk ht (by norm_num) (by norm_num)
    (by norm_num) (by exact_mod_cast hl)
    (Skew.broad_gain (by omega) ht ((Skew.natural_iff ht).mpr h))

theorem direct_two (ht : 2 ≤ t) (hl : 12*(t+1)^2 ≤ L) :
    ∃ D : Sample, D.size = L ∧
      sSup (seededRewards ν D.law (t+1) 2) /
        (∫ x, sSup (topKSums x 2) ∂draws D.law (t+1)) <
      sInf (range fun F : Law =>
        sSup (seededRewards ν' F t 2) / (∫ x, sSup (topKSums x 2) ∂draws F t)) :=
  randomized ν ν' (Ticket.two ht hl)

theorem direct_one (ht : 1 ≤ t) (hl : 400*(t+1)^3 ≤ L) :
    ∃ D : Sample, D.size = L ∧
      sSup (seededRewards ν D.law (t+1) 1) /
        (∫ x, sSup (topKSums x 1) ∂draws D.law (t+1)) <
      sInf (range fun F : Law =>
        sSup (seededRewards ν' F t 1) / (∫ x, sSup (topKSums x 1) ∂draws F t)) :=
  randomized ν ν' (Ticket.one ht hl)

theorem direct_multi (hk : 2 ≤ k) (ht : k ≤ t)
    (condition :
      (12*(t+1)^2 ≤ L ∧
        (k ≤ 4 ∨ t+1-k ≤ 17 ∨ 44*(t+1-k) ≤ k ∨ 1849*(t+1) ≤ k*(t+1-k))) ∨
      (60*(t+1)^2 ≤ L ∧
        (24245 ≤ t+1 ∨ 23603 ≤ t+1-k ∨ 625*(t+1) ≤ k*(t+1-k)))) :
    ∃ D : Sample, D.size = L ∧
      sSup (seededRewards ν D.law (t+1) k) /
        (∫ x, sSup (topKSums x k) ∂draws D.law (t+1)) <
      sInf (range fun F : Law =>
        sSup (seededRewards ν' F t k) / (∫ x, sSup (topKSums x k) ∂draws F t)) := by
  apply randomized ν ν'
  rcases condition with h|h
  · exact middle hk ht h.1 h.2
  exact broad hk ht h.1 h.2

theorem direct_lengths :
    sInf (range fun D : {Z : Sample // Z.size=10} =>
      sSup (seededRewards ν D.val.law 3 2) /
        (∫ x, sSup (topKSums x 2) ∂draws D.val.law 3)) -
    sInf (range fun D : {Z : Sample // Z.size=9} =>
      sSup (seededRewards ν' D.val.law 3 2) /
        (∫ x, sSup (topKSums x 2) ∂draws D.val.law 3)) =
      847/3514078 := by
  rw [Ticket.Grid.seeded,Ticket.Grid.seeded]
  exact Ticket.Grid.rise.1

end
end Prophet58.Ticket.Audit

#print axioms Prophet58.Ticket.first
#print axioms Prophet58.Ticket.step
#print axioms Prophet58.Ticket.count
#print axioms Prophet58.Ticket.empty
#print axioms Prophet58.Ticket.bounds
#print axioms Prophet58.Ticket.less
#print axioms Prophet58.Ticket.more
#print axioms Prophet58.Ticket.marginal
#print axioms Prophet58.Ticket.times_tail
#print axioms Prophet58.Ticket.move
#print axioms Prophet58.Ticket.pairs_nn
#print axioms Prophet58.Ticket.pairs_eq
#print axioms Prophet58.Ticket.weight
#print axioms Prophet58.Ticket.expand
#print axioms Prophet58.Ticket.chord
#print axioms Prophet58.Ticket.monotone
#print axioms Prophet58.Ticket.compare
#print axioms Prophet58.Ticket.multi
#print axioms Prophet58.Ticket.x_mono
#print axioms Prophet58.Ticket.x_range
#print axioms Prophet58.Ticket.dx
#print axioms Prophet58.Ticket.index
#print axioms Prophet58.Ticket.frac_range
#print axioms Prophet58.Ticket.bary
#print axioms Prophet58.Ticket.outside
#print axioms Prophet58.Ticket.symmetric
#print axioms Prophet58.Ticket.interp_cont
#print axioms Prophet58.Ticket.cell_meas
#print axioms Prophet58.Ticket.frac_meas
#print axioms Prophet58.Ticket.compose
#print axioms Prophet58.Ticket.interp_le
#print axioms Prophet58.Ticket.lower_cont
#print axioms Prophet58.Ticket.lower_eq
#print axioms Prophet58.Ticket.curve_mass
#print axioms Prophet58.Ticket.lift_count
#print axioms Prophet58.Ticket.j_mono
#print axioms Prophet58.Ticket.j_zero
#print axioms Prophet58.Ticket.j_chord
#print axioms Prophet58.Ticket.atom_nn
#print axioms Prophet58.Ticket.atom_mono
#print axioms Prophet58.Ticket.sum_atom
#print axioms Prophet58.Ticket.x_last
#print axioms Prophet58.Ticket.block_total
#print axioms Prophet58.Ticket.mean_eq
#print axioms Prophet58.Ticket.at_node
#print axioms Prophet58.Ticket.online_le
#print axioms Prophet58.Ticket.lower_sample
#print axioms Prophet58.Ticket.reward
#print axioms Prophet58.Ticket.multi_mass
#print axioms Prophet58.Ticket.multi_reward
#print axioms Prophet58.Ticket.one_layer
#print axioms Prophet58.Ticket.one_chord
#print axioms Prophet58.Ticket.one_reward
#print axioms Prophet58.Ticket.prophet_pos
#print axioms Prophet58.Ticket.identity
#print axioms Prophet58.Ticket.score_le
#print axioms Prophet58.Ticket.multi_score
#print axioms Prophet58.Ticket.first_score
#print axioms Prophet58.Ticket.empirical
#print axioms Prophet58.Ticket.multi_test
#print axioms Prophet58.Ticket.first_test
#print axioms Prophet58.Ticket.randomized
#print axioms Prophet58.Ticket.quadratic_size
#print axioms Prophet58.Ticket.multi_small
#print axioms Prophet58.Ticket.two
#print axioms Prophet58.Ticket.multi_long
#print axioms Prophet58.Ticket.one
#print axioms Prophet58.Ticket.Grid.discrete
#print axioms Prophet58.Ticket.Grid.policy
#print axioms Prophet58.Ticket.Grid.three
#print axioms Prophet58.Ticket.Grid.lower
#print axioms Prophet58.Ticket.Grid.exact_value
#print axioms Prophet58.Ticket.Grid.prophet_test
#print axioms Prophet58.Ticket.Grid.step
#print axioms Prophet58.Ticket.Grid.online9
#print axioms Prophet58.Ticket.Grid.online10
#print axioms Prophet58.Ticket.Grid.bound9
#print axioms Prophet58.Ticket.Grid.bound10
#print axioms Prophet58.Ticket.Grid.exact9
#print axioms Prophet58.Ticket.Grid.exact10
#print axioms Prophet58.Ticket.Grid.rise
#print axioms Prophet58.Ticket.Grid.seeded
#print axioms Prophet58.Ticket.Audit.many
#print axioms Prophet58.Ticket.Audit.single
#print axioms Prophet58.Ticket.Audit.middle
#print axioms Prophet58.Ticket.Audit.broad
#print axioms Prophet58.Ticket.Audit.direct_two
#print axioms Prophet58.Ticket.Audit.direct_one
#print axioms Prophet58.Ticket.Audit.direct_multi
#print axioms Prophet58.Ticket.Audit.direct_lengths
