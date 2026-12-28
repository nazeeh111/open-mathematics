import Direct.SixCounts

/-!
# The six-bit gate with an error penalty

The loss is the sum, over the given words, of all fresh queries plus
ten per error with optimal labels. Neither the learner's budget nor
an optimal first query is an input to these theorems.
-/

open Finset
namespace Direct.Six
set_option maxHeartbeats 900000
open Tree

theorem mixed_floor {t : Tree} {i j : Bit} (ne : i ≠ j)
    (ok : t.fresh {i} (univ.erase j) = true) :
    40 ≤ t.penalty {i} (univ.erase j) := by
  have sub : ({i} : Word) ⊆ univ.erase j :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have pop : size {i} (univ.erase j) = 16 := by
    rw [size_eq _ _ sub, card_erase_of_mem (mem_univ _)]
    simp
  have e := (double_counts i j ne).2.2
  cases t with
  | leaf =>
    rw [penalty,pop,e]
    decide
  | ask k l r =>
    obtain ⟨hi,notpin,lo,up⟩ := ready ok
    have ik : i ≠ k := fun h => notpin (mem_singleton.mpr h.symm)
    have jk : j ≠ k := Ne.symm (mem_erase.mp hi).1
    have u := counts {i} (univ.erase j) k
    have left := low_bound (subset_erase.mpr ⟨sub,notpin⟩) lo (d:=3)
      (by rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ _)]; simp) (by decide)
    have right := low_bound (insert_subset hi sub) up (d:=3)
      (by rw [card_erase_of_mem (mem_univ _),card_insert_of_not_mem notpin];simp)
      (by decide)
    rw [penalty,pop]
    rcases three_counts i j k ne ik jk with h|h
    · have z : yesCount (insert k {i}) (univ.erase j) = 6 := by omega
      rw [h] at left
      rw [z] at right
      exact le_trans (by decide : 40 ≤ 16 + low (2^3) 2 + low (2^3) 6)
        (Nat.add_le_add (Nat.add_le_add_left left _) right)
    have z : yesCount (insert k {i}) (univ.erase j) = 5 := by omega
    rw [h] at left
    rw [z] at right
    exact le_trans (by decide : 40 ≤ 16 + low (2^3) 3 + low (2^3) 5)
      (Nat.add_le_add (Nat.add_le_add_left left _) right)

theorem left_floor {t : Tree} (i : Bit) (ok : t.fresh ∅ (univ.erase i) = true) :
    102 ≤ t.penalty ∅ (univ.erase i) := by
  have pop : size ∅ (univ.erase i) = 32 := by
    rw [size_eq _ _ (empty_subset _),card_erase_of_mem (mem_univ _)]
    simp
  cases t with
  | leaf =>
    rw [penalty,pop,(single_counts i).1]
    decide
  | ask j l r =>
    obtain ⟨hi,_,lo,up⟩ := ready ok
    have ji := (mem_erase.mp hi).1
    have left := low_bound (empty_subset _) lo (d:=4)
      (by rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ _)];simp) (by decide)
    rw [(double_counts i j (Ne.symm ji)).1] at left
    have right := mixed_floor ji up
    rw [penalty,pop]
    exact le_trans (by decide : 102 ≤ 32+low (2^4) 3+40)
      (Nat.add_le_add (Nat.add_le_add_left left _) right)

theorem right_floor {t : Tree} (i : Bit) (ok : t.fresh {i} univ = true) :
    102 ≤ t.penalty {i} univ := by
  have pop : size {i} univ = 32 := by
    rw [size_eq _ _ (subset_univ _)]
    simp
  cases t with
  | leaf =>
    rw [penalty,pop,(single_counts i).2]
    decide
  | ask j l r =>
    obtain ⟨_,h,lo,up⟩ := ready ok
    have ji : j ≠ i := fun eq => h (mem_singleton.mpr eq)
    have left := mixed_floor (Ne.symm ji) lo
    have right := low_bound (subset_univ _) up (d:=4)
      (by rw [card_insert_of_not_mem h];simp) (by decide)
    rw [(double_counts j i ji).2.1] at right
    rw [penalty,pop]
    exact le_trans (by decide : 102 ≤ 32+40+low (2^4) 13)
      (Nat.add_le_add (Nat.add_le_add_left left _) right)

theorem ten_lower {t : Tree} (ok : t.fresh ∅ univ = true) :
    268 ≤ t.penalty ∅ univ := by
  have pop : size ∅ univ = 64 := by
    rw [size_eq _ _ (empty_subset _)]
    simp
  cases t with
  | leaf =>
    rw [penalty,pop,fair_count]
    decide
  | ask i l r =>
    obtain ⟨_,_,lo,up⟩ := ready ok
    rw [penalty,pop]
    exact Nat.add_le_add (Nat.add_le_add_left (left_floor i lo) 64) (right_floor i up)

theorem ten_attained :
    witness.fresh ∅ univ = true ∧ witness.penalty ∅ univ = 268 := by
  decide +kernel

end Direct.Six
