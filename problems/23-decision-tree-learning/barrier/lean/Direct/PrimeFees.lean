import Direct.PrimeLedger
import Direct.PrimeExterior

/-! Cost of one literal index and one ordered pair. A pair is
eligible for a positive charge in at most one direction. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Ledger

set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype I] {D B T : Finset I} {o : Input I} {f : Fn I}
    {P : J → Finset I} {x : J → Input I} {A : Finset J} {q : ℝ}
    {i j : I} {b : Prices f B o}

theorem scale_fee {u v w t d : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (a : u ≤ w*(t/d)) (c : t*v ≤ 4/3) :
    u*v*d ≤ w*(4/3) := by
  calc
    _ ≤ w*(t/d)*v*d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a hv) hd.le
    _ = w*(t*v) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c hw

theorem scale_last {u v w d : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (a : u ≤ w) (c : d*v ≤ 4/3) :
    u*v*d ≤ w*(4/3) :=
  scale_fee hd hv hw (t := d) (by rwa [div_self hd.ne',mul_one]) c

variable (h : Ledger q D b A P x)

include h

theorem zero_limit (ib : i ∈ B) (small : rank f B o i < B.card) :
    total q (portion A (b.zeroMore P x i)) P ≤ (1/q)*((b.len i:ℝ)/B.card) := by
  let E := portion A (b.zeroMore P x i)
  have ok : Fits B.card q := Or.inl h.room
  have info := b.first i small
  have inc : Includes E P x {i} o := by
    intro t ht
    obtain ⟨⟨mem,same⟩,_⟩ := (in_portion.mp ht).2
    exact ⟨singleton_subset_iff.mpr mem,fun j u => by rw [mem_singleton.mp u]; exact same⟩
  have used := h.data.coefficient B o (b.miss i)
  obtain ⟨y,hit⟩ := info.live
  have nonzero : ∃ y, coeff f B o (b.miss i) y ≠ false :=
    ⟨y,by rw [hit]; decide⟩
  have all : ∀ t ∈ E, forces B (P t) (x t) (coeff f B o (b.miss i)) false :=
    fun t ht => (in_portion.mp ht).2.2.resolve_left (ne_of_lt small)
  have bound := exterior h.earlier h.data b.top.low ok (h.valid.sub (portion_sub _ _))
    (b.top.sub h.data) b.big h.room (singleton_subset_iff.mpr ib) (singleton_nonempty _)
    inc used info.low (info.small.trans_lt small) nonzero all
  simpa only [weightP,card_singleton,pow_one] using bound

theorem one_limit (ib : i ∈ B) (first : rank f B o i = 1) :
    total q (portion A (b.oneMore P x i)) P ≤ (1/q)*(1/(B.card:ℝ)) := by
  let E := portion A (b.oneMore P x i)
  have ok : Fits B.card q := Or.inl h.room
  have inc : Includes E P x {i} (turn i o) := by
    intro t ht
    obtain ⟨⟨mem,same⟩,_⟩ := (in_portion.mp ht).2
    refine ⟨singleton_subset_iff.mpr mem,?_⟩
    intro j u
    rw [mem_singleton.mp u,turn,if_pos rfl]
    exact (show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ same
  have nz : ∃ y, coeff f B o {i} y ≠ true := ⟨o,by rw [b.norm _ ib]; decide⟩
  have all : ∀ t ∈ E, forces B (P t) (x t) (coeff f B o {i}) true := by
    intro t ht
    rw [← (b.first_bit first).1]
    exact (in_portion.mp ht).2.2.2
  have deg := b.top.coeff_low (singleton_subset_iff.mpr ib) o
  rw [card_singleton] at deg
  have bound := exterior h.earlier h.data b.top.low ok (h.valid.sub (portion_sub _ _))
    (b.top.sub h.data) b.big h.room (singleton_subset_iff.mpr ib) (singleton_nonempty _)
    inc (h.data.coefficient B o {i}) deg (by have := b.big; omega) nz all
  simpa only [weightP,card_singleton,pow_one,Nat.cast_one] using bound

theorem supplements (ib : i ∈ B) :
    (total q (portion A (b.zeroMore P x i)) P +
    total q (portion A (b.oneMore P x i)) P)*b.w i*(B.card:ℝ) ≤ (1/q)*(4/3) := by
  have positive : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr b.top.ne
  have qp : 0 < q := by linarith only [positive,h.room]
  have qinv := (one_div_pos.mpr qp).le
  by_cases eq : rank f B o i = B.card
  · have ne : rank f B o i ≠ 1 := by have := b.big; omega
    rw [primary_one ne,add_zero]
    exact scale_last positive (b.pos i) qinv (h.primary_zero i)
      (by rw [b.fair.full _ eq]; exact Price.limit _)
  have lt := lt_of_le_of_ne (rank_le _ _ _ _) eq
  have info := b.first i lt
  have zero := h.zero_limit ib lt
  by_cases first : rank f B o i = 1
  · have one := h.one_limit ib first
    have lo : (b.len i:ℝ) ≤ 1 := by
      exact_mod_cast info.small.trans_eq first
    have cap := zero.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right lo positive.le) qinv)
    rw [(b.first_bit first).2]
    have a := mul_le_mul_of_nonneg_right (add_le_add cap one) positive.le
    have e : (1/q)*(1/(B.card:ℝ))*(B.card:ℝ) = 1/q := by field_simp; ring
    linarith only [a,e,qinv]
  rw [primary_one first,add_zero]
  exact scale_fee positive (b.pos _) qinv zero info.cost

theorem line_cap (ib : i ∈ B) :
    b.line P x q A i * (B.card:ℝ) ≤ (1/q)*((B.card:ℝ)+4/3) := by
  rw [Prices.line_sum]
  linarith only [h.supplements ib,
    mul_le_mul_of_nonneg_right (h.basic i) (Nat.cast_nonneg (α := ℝ) B.card)]

theorem ordered_cap (ib : i ∈ B) (jb : j ∈ B) :
    b.edgeCost P x q A i j * (B.card:ℝ) ≤ (1/q)^2*(4/3) := by
  have positive : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr b.top.ne
  have sq := sq_nonneg (1/q)
  have ok : Fits B.card q := Or.inl h.room
  by_cases good : b.w j < b.w i ∧ rank f B o j ≤ rank f B o i+1
  case neg =>
    have e : portion A (b.both P x i j) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨_,hit,order,_⟩ := in_portion.mp ha
      exact good ⟨hit,order⟩
    rw [Prices.edge_sum,e]
    simp only [total,sum_empty,zero_mul]
    linarith only [sq]
  let E := portion A (b.both P x i j)
  have ne : i ≠ j := fun e => by rw [e] at good; exact lt_irrefl _ good.1
  have inc : Includes E P x {i,j} (turn j o) := by
    intro a ha
    obtain ⟨_,_,_,ia,zi,ja,ej,_⟩ := in_portion.mp ha
    refine ⟨insert_subset ia (singleton_subset_iff.mpr ja),?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | m
    · simp [turn,ne,zi]
    rw [mem_singleton.mp m,turn,if_pos rfl]
    exact (show ∀ v w : Bool, v ≠ w → v = !w by decide) _ _ ej
  have pair : weightP q {i,j} = (1/q)^2 := by
    simp [weightP,ne]
  have dp := sub_nonneg.mpr good.1.le
  have delta := b.fair.edge i j good.2
  have cut : (loss f B o i j:ℝ)*(b.w i-b.w j) ≤ 4/3 :=
    (mul_le_mul_of_nonneg_left (delta.trans (Price.falling (Nat.le_succ _)))
      (Nat.cast_nonneg _)).trans (Price.limit _)
  rw [Prices.edge_sum]
  by_cases large : loss f B o i j = B.card
  · rw [large] at cut
    exact scale_last positive dp sq
      ((earlier_pins h.earlier h.data b.top.low ok (h.valid.sub (portion_sub _ _)) inc
        (insert_nonempty _ _)).trans_eq pair) cut
  have thin := lt_of_le_of_ne (loss_le _ _ _ _ _) large
  obtain ⟨_,_,_,_,⟨y,present⟩,deg⟩ := second_spec b.top ib jb thin
  have seen : ∃ y, second f B o i j y ≠ false :=
    ⟨y,by unfold second; rw [present]; decide⟩
  have forced : ∀ t ∈ E, forces B (P t) (x t) (second f B o i j) false := by
    intro t ht
    obtain ⟨_,_,_,_,_,_,_,e⟩ := in_portion.mp ht
    exact e.resolve_left large
  have g := exterior h.earlier h.data b.top.low ok (h.valid.sub (portion_sub _ _))
    (b.top.sub h.data) b.big h.room (insert_subset ib (singleton_subset_iff.mpr jb))
    (insert_nonempty _ _) inc (h.data.coefficient _ _ _) deg thin seen forced
  rw [pair] at g
  exact scale_fee positive dp sq g cut

theorem together (ib : i ∈ B) (jb : j ∈ B) :
    b.edgeCost P x q A i j * (B.card:ℝ) + b.edgeCost P x q A j i * (B.card:ℝ)
      ≤ (1/q)^2*(4/3) := by
  rcases le_total (b.w i) (b.w j) with a|a
  · rw [b.reverse_free P x q A a,zero_mul,zero_add]
    exact h.ordered_cap jb ib
  rw [b.reverse_free P x q A a,zero_mul,add_zero]
  exact h.ordered_cap ib jb

end Direct.Primes.Ledger
