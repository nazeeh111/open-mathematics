import Barrier.Cube

/-! One pool of bits implements all ordered symbol comparisons between
two slots. Its charged rows depend only on which bits are pinned.
All required comparisons point the same way, so arbitrary pivot
values are allowed even if they depend on the edit. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Bank

variable {I A : Type} [Fintype A] [DecidableEq A] [DecidableEq I]
    {d : ℕ} (S : A × A → Finset I)

def spoiled (d : ℕ) (P : Finset I) :=
  univ.filter fun j => d < (S j ∩ P).card

structure Design (d : ℕ) : Prop where
  size : ∀ j, (S j).card = 2*d+1
  sparse : ∀ P : Finset I, P.card < 2*Fintype.card A →
    2*(spoiled S d P).card ≤ P.card

def charge (d : ℕ) (P : Finset I) : Finset (A ⊕ A) :=
  if P.card < 2*Fintype.card A then
    (spoiled S d P).image (fun j => Sum.inl j.1) ∪
    (spoiled S d P).image (fun j => Sum.inr j.2)
  else univ

def vote (d : ℕ) (x : Input I) (j : A × A) :=
  decide (d < ((S j).filter fun i => x i = true).card)

def endpoint (b : Bool) (j : A × A) : A ⊕ A :=
  if b then .inr j.2 else .inl j.1

theorem cost (ok : Design S d) (P : Finset I) : (charge S d P).card ≤ P.card := by
  unfold charge
  split
  · rename_i small
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simpa only [two_mul] using ok.sparse P small
  rename_i heavy
  simpa [Fintype.card_sum,two_mul] using le_of_not_gt heavy

theorem unspoiled (P : Finset I) (b : Bool) (j : A × A)
    (free : endpoint b j ∉ charge S d P) : (S j ∩ P).card ≤ d := by
  unfold charge at free
  split at free
  · by_contra! bad
    have mem : j ∈ spoiled S d P := mem_filter.mpr ⟨mem_univ _,bad⟩
    apply free
    cases b
    · exact mem_union_left _ (mem_image_of_mem _ mem)
    exact mem_union_right _ (mem_image_of_mem _ mem)
  exact (free (mem_univ _)).elim

/-- On either side, all demands of a missed test can be forced at
once. No value on the pins is assumed or used. -/
theorem force (ok : Design S d) (P : Finset I) (side : Bool) (x : Input I)
    (set : ∀ i ∉ P, x i = side) :
    ∀ j, endpoint side j ∉ charge S d P → vote S d x j = side := by
  intro j free
  have few := unspoiled S P side j free
  have total := card_sdiff_add_card_inter (S j) P
  rw [ok.size] at total
  unfold vote
  cases side
  · apply decide_eq_false
    apply Nat.not_lt.mpr
    apply le_trans _ few
    apply card_le_card
    intro i hi
    obtain ⟨mem,hit⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem,Classical.byContradiction fun absent => Bool.noConfusion (hit.symm.trans (set i absent))⟩
  apply decide_eq_true
  apply lt_of_lt_of_le (by omega : d < (S j \ P).card)
  apply card_le_card
  intro i hi
  obtain ⟨mem,missing⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨mem,set i missing⟩

theorem missed (ok : Design S d) (P : Finset I) :
    ∃ U : Finset (A ⊕ A), U.card ≤ P.card ∧
      ∀ (side : Bool) (x : Input I), (∀ i ∉ P, x i = side) →
        ∀ j, endpoint side j ∉ U → vote S d x j = side := by
  exact ⟨_,cost S ok P,force S ok P⟩

end Direct.Bank
