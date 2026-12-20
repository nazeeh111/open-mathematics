import Shell
import Sparse
import Selection
import Span
import BalanceSigns
import MarkedTest
import ScoreInterval
import Components
import Marked
import ScoreGram
import RankGap
import RunMoment
import ShortReturns
import ChainPacking
import Intervals
import Splice
import Backwards
open OMA.S_opg_adams_conjecture OMA.AdamBridge
open Adam.Dense

example {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (ht : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) :
    (∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard) ↔
    ∃ w : Fin n × Fin n → ℝ, (∀ e ∈ arcSet adj, 0 ≤ w e) ∧
      0 < ∑ e ∈ arcSet adj, w e *
        ((pathCount adj e.2 e.1 : ℝ) - pathCount adj e.1 e.2 + 1) :=
  weighted_iff hirr ht

example {n : ℕ} (S : Fin n → Fin n → ℝ)
    (skew : ∀ i j, S i j = -S j i) (a b : Fin n → ℝ) :
    (∑ i, ∑ j, a i * proj S i j * b j) =
    ∑ i, ∑ j, (a i - 1) * proj S i j * (b j - 1) :=
  centered skew a b

example {n : ℕ} (g : Fin n → Fin n → ℝ)
    (cuts : ∀ s : Finset (Fin n), 0 ≤ ∑ i, ∑ j, g i j * cutPair s i j)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    0 ≤ ∑ i, ∑ j, g i j * max (t i - t j) 0 :=
  directed_coarea g cuts t ht

example {n : ℕ} (F : Finset (Fin n × Fin n)) (d : ℕ)
    (hb : ∀ e ∈ F, e.2.val < e.1.val) :
    d * F.card ≤ n*d*d + ∑ k ∈ Finset.range n, ∑ e ∈ F, crossing k e :=
  distance_bound F d hb

example {k m : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (h : 8*k*k+1 < m+k+6*k) :
    ∃ j, 0 < j ∧ j < m ∧ ∀ i, p i + (4*k-3) ≤ j ∨ j + (4*k-3) ≤ p i :=
  chain_rank_cut hk p h

example {n : ℕ} (adj : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ adj i i) (ht : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hc : 0 < (cycles adj).ncard)
    (ho : ∃ p : Equiv.Perm (Fin n), ∀ i j k, i < j → j < k →
      adj (p k) (p j) → adj (p j) (p i) → adj (p k) (p i) → False) :
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard :=
  cyclic_backedge_descent hirr ht hc ho

#print axioms OMA.AdamBridge.gain_identity_int
#print axioms Adam.Dense.shortcut_descent
#print axioms Adam.Dense.backedge_descent
#print axioms Adam.Dense.cyclic_backedge_descent
#print axioms Adam.Dense.matching_descent
#print axioms Adam.Dense.weighted_bridge
#print axioms Adam.Dense.weighted_descent
#print axioms Adam.Dense.weighted_iff
#print axioms Adam.Dense.row_zero
#print axioms Adam.Dense.col_zero
#print axioms Adam.Dense.arc_weight
#print axioms Adam.Dense.centered
#print axioms Adam.Dense.directed_coarea
#print axioms Adam.Dense.skew_linearization
#print axioms Adam.Dense.single_pair_constant
#print axioms Adam.Dense.edge_span
#print axioms Adam.Dense.span_identity
#print axioms Adam.Dense.distance_bound
#print axioms Adam.Dense.separated_prefix
#print axioms Adam.Dense.chain_rank_cut
#print axioms Adam.Dense.direct_slack
#print axioms Adam.Dense.run_second_moment
#print axioms Adam.Dense.run_first_moment
#print axioms Adam.Dense.separate_short_returns
#print axioms Adam.Dense.union_capacity
#print axioms Adam.Dense.distant_word_bound
#print axioms Adam.Dense.sorted_spans
#print axioms Adam.Dense.subset_price
#print axioms Adam.Dense.crossing_square
#print axioms Adam.Dense.slot_sum
#print axioms Adam.Dense.transfer_sum
#print axioms Adam.Dense.local_span
#print axioms Adam.Dense.shorten_step
#print axioms Adam.Dense.interval_subsets
#print axioms Adam.Dense.shrink_load
#print axioms Adam.Dense.nested_load
#print axioms Adam.Dense.interval_exponent
#print axioms Adam.Dense.interval_descent
#print axioms Adam.Dense.segment_reinsertion
#print axioms Adam.Dense.good_reinsertion
#print axioms Adam.Dense.join_pieces
#print axioms Adam.Dense.bridges_good
#print axioms Adam.Dense.bridges_segment
#print axioms Adam.Dense.class_product
#print axioms Adam.Dense.component_step
#print axioms Adam.Dense.component_exponent
#print axioms Adam.Dense.component_descent
#print axioms Adam.Marked.marked_criterion
#print axioms Adam.Marked.interior_count
#print axioms Adam.Marked.marked_formula
#print axioms Adam.Score.on_hull
#print axioms Adam.Score.three_levels
#print axioms Adam.Marked.endpoint_zero
#print axioms Adam.Marked.weight_pos
#print axioms Adam.Marked.shortcut_formula
#print axioms Adam.Marked.return_count
#print axioms Adam.Marked.quick_test
#print axioms Adam.Score.interval_bound
#print axioms Adam.Score.rounded_margin
#print axioms Adam.ScaleCut.margin_bound
#print axioms Adam.ScaleCut.scaling_bound
#print axioms Adam.GapPair.pin
#print axioms Adam.GapPair.check₀
#print axioms Adam.GapPair.check₁
#print axioms Adam.GapPair.score_pos
#print axioms Adam.GapPair.score_neg
#print axioms Adam.Span.iterate
#print axioms Adam.Span.exponent
#print axioms Adam.Span.contradiction_bound
#print axioms Adam.Span.scale_slack
#print axioms Adam.Span.shifted_switch
#print axioms Adam.Span.span_descent
#print axioms Adam.Marked.out_sum
#print axioms Adam.Marked.choose_head
#print axioms Adam.Marked.heavier
#print axioms Adam.Sparse.exchanges
#print axioms Adam.Sparse.exchange_test
#print axioms Adam.Sparse.Cuts.all_eleven
#print axioms Adam.Sparse.Cuts.choose
#print axioms Adam.Sparse.iterate_ratio
#print axioms Adam.Sparse.descent
#print axioms Adam.Shell.divisor
#print axioms Adam.Shell.cover
#print axioms Adam.Shell.descent
