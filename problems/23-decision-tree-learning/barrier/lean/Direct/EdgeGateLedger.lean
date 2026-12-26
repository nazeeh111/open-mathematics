import Direct.EdgeGateReceipt
import Direct.EdgeGateMasks
import Direct.EdgeGateRow

/-! From the physical record at each negative leaf to the fourth moment. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {X Y I : Type} [DecidableEq X] [DecidableEq Y]
    {E : Finset (Finset X)} {V : Finset X} {N : Y → Finset Y}
    {touch : X → Finset Y} {base H : Finset Y} {k b : Y → ℕ}
    {n v : ℕ}

abbrev Labels (E : Finset (Finset X)) (V : Finset X) (touch : X → Finset Y)
    (base : Finset Y) := Profile E V touch base

/-- One row of the table. W records probed raw positions, R their
ones, S the physically determined strong blocks and L the weak
blocks in which a zero was seen. -/
structure Row (E : Finset (Finset X)) (V : Finset X) (touch : X → Finset Y)
    (base : Finset Y) (N : Y → Finset Y) (H : Finset Y) (k b : Y → ℕ)
    (n : ℕ) (C : Finset (Labels E V touch base))
    (a m : Labels E V touch base → ℕ) where
  W : Finset X
  R : Finset X
  S : Finset Y
  L : Finset Y
  neg : Face E V W R
  inside : S ⊆ H
  info : ∀ p ∈ C, m p ≠ 0 → p.ones ∩ W = R ∧ p.active ⊆ S ∪ L
  run : ∀ p ∈ C, m p ≠ 0 → ∃ Z O w,
    Receipt N p.active S Z O k b (a p) ∧ Track H b n w (m p) Z.card ∧
    (∀ i ∈ S, w i = 1) ∧ L ⊆ Z

variable {C : Finset (Labels E V touch base)}
    {a m : Labels E V touch base → ℕ}

theorem Row.multiplicity (t : Row E V touch base N H k b n C a m) :
    (C.filter (fun p => m p ≠ 0)).card ≤ 2^(t.S.card+t.L.card) := by
  refine le_trans (count_at_leaf _ t.neg (t.S ∪ t.L) ?_ ?_)
    (Nat.pow_le_pow_right (by decide) (card_union_le ..))
  · intro p hp
    exact (t.info p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
  intro p hp
  exact (t.info p (mem_filter.mp hp).1 (mem_filter.mp hp).2).2

theorem Row.fourth (t : Row E V touch base N H k b n C a m) :
    ∑ p ∈ C, m p ^ 4 * 2^(a p/128) ≤ n^4 := by
  refine row_bound C _ m t.multiplicity ?_
  intro p hp pos
  obtain ⟨Z,O,w,rc,flow,last,sub⟩ := t.run p hp pos
  exact rc.weight flow t.inside last (card_le_card sub)

theorem from_rows (L : Finset I) (mass : I → Labels E V touch base → ℕ)
    (pos : 0 < n) (count : L.card ≤ 4*v)
    (total : ∀ p ∈ C, ∑ i ∈ L, mass i p = n)
    (r : ∀ i ∈ L, Row E V touch base N H k b n C a (mass i)) :
    ∑ p ∈ C, 2^(a p/128) ≤ (4*v)^4 := by
  exact (fourth L C mass _ pos total (fun i h => (r i h).fourth)).trans
    (Nat.pow_le_pow_left count _)

end Direct.GraphGate
