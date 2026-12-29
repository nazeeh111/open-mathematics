import Direct.ControlsRows
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting arrays that are zero on too few rows

Clear one row on S. For an array with at most w zero rows on S, the
result has at most w+1. The original array is recoverable from the new
array, a row zero there and a subset of S. Weights may depend on an
arbitrary collection of columns outside S.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Controls
set_option maxHeartbeats 600000

variable {I J : Type} {S T : Finset I} {Z : J → Finset I} {w : ℕ}

def clear (Z : J → Finset I) (j : J) (S : Finset I) : J → Finset I :=
  fun k => if k = j then Z k \ S else Z k

def restore (U : J → Finset I) (j : J) (B : Finset I) : J → Finset I :=
  fun k => if k = j then U k ∪ B else U k

theorem recovered (Z : J → Finset I) (j : J) (S : Finset I) :
    restore (clear Z j S) j (Z j ∩ S) = Z := by
  funext k
  by_cases h : k = j
  · subst k
    ext i
    by_cases u : i ∈ S <;> simp [restore,clear,u]
  simp [restore,clear,h]

theorem unchanged (Z : J → Finset I) (j k : J) (d : Disjoint S T) :
    Disjoint (clear Z j S k) T ↔ Disjoint (Z k) T := by
  constructor
  · intro u
    apply disjoint_left.mpr
    intro i h t
    apply disjoint_left.mp u _ t
    by_cases e : k = j
    · rw [clear, if_pos e]
      exact mem_sdiff.mpr ⟨e ▸ h,disjoint_left.mp d.symm t⟩
    rw [clear, if_neg e]
    exact h
  · intro u
    exact Disjoint.mono_left (by
      by_cases e : k = j
      · rw [clear, if_pos e,e]
        exact sdiff_subset
      rw [clear, if_neg e]) u

variable [Fintype J]

def blanks (Z : J → Finset I) (S : Finset I) : Finset J :=
  univ.filter (fun k => Disjoint (Z k) S)

/-- The set of possible row names for decoding a cleared array. -/
def names (Z : J → Finset I) (S : Finset I) (w : ℕ) : Finset J :=
  if (blanks Z S).card ≤ w+1 then blanks Z S else ∅

theorem names_bound (Z : J → Finset I) (S : Finset I) (w : ℕ) :
    (names Z S w).card ≤ w+1 := by
  unfold names
  split
  · assumption
  simp

theorem named (j : J) (h : ¬ Many Z w S) : j ∈ names (clear Z j S) S w := by
  have c : (blanks Z S).card ≤ w := Nat.le_of_not_gt h
  have b : blanks (clear Z j S) S ⊆ insert j (blanks Z S) := by
    intro k hk
    by_cases eq : k = j
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (Or.inr (by simpa [blanks,clear,eq] using hk))
  have le := (card_le_card b).trans (card_insert_le j (blanks Z S))
  rw [names, if_pos (le.trans (Nat.add_le_add_right c 1))]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [clear, if_pos rfl]
  exact disjoint_left.mpr (fun _ i t => (mem_sdiff.mp i).2 t)

abbrev Grid (J I : Type) := J → Finset I

def save (S : Finset I) (p : Grid J I × J) : Grid J I × J × Finset I :=
  (clear p.1 p.2 S,p.2,p.1 p.2 ∩ S)

omit [Fintype J] in
theorem save_injective (S : Finset I) : Function.Injective (save (J:=J) S) := by
  have left : Function.LeftInverse
      (fun p : Grid J I × J × Finset I => (restore p.1 p.2.1 p.2.2,p.2.1)) (save (J:=J) S) := by
    rintro ⟨Z,j⟩
    simp [save,recovered]
  exact left.injective

variable [Fintype I]

theorem clear_charge (S : Finset I) (w : ℕ) (a : Grid J I → ℕ)
    (outside : ∀ Z j, a (clear Z j S) = a Z) :
    (∑ Z : Grid J I, if Many Z w S then 0 else a Z) * Fintype.card J ≤
      (∑ Z, a Z) * ((w+1) * 2^S.card) := by
  let D := (univ.filter (fun Z : Grid J I => ¬ Many Z w S)) ×ˢ (univ : Finset J)
  let cost (p : Grid J I × J × Finset I) :=
    if p.2.1 ∈ names p.1 S w then a p.1 else 0
  have map : D.image (save S) ⊆
      (univ : Finset (Grid J I)) ×ˢ ((univ : Finset J) ×ˢ S.powerset) := by
    intro p hp
    obtain ⟨⟨Z,j⟩,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,mem_powerset.mpr inter_subset_right⟩⟩
  calc
    _ = ∑ p ∈ D.image (save S), cost p := by
      rw [sum_image (save_injective S).injOn]
      have same : (∑ p ∈ D, cost (save S p)) = ∑ p ∈ D, a p.1 := by
        apply sum_congr rfl
        rintro ⟨Z,j⟩ hp
        have u : ¬ Many Z w S := (mem_filter.mp (mem_product.mp hp).1).2
        simp only [save,cost,if_pos (named j u),outside]
      rw [same]
      simp [D,sum_product,sum_filter,sum_mul,ite_mul,Nat.mul_comm (Fintype.card J)]
    _ ≤ _ := sum_le_sum_of_subset map
    _ ≤ _ := by
      rw [sum_product,sum_mul]
      apply sum_le_sum
      intro Z _
      calc
        _ = (names Z S w).card * (2^S.card * a Z) := by
          rw [sum_product]
          simp [cost,sum_ite_irrel,← sum_filter]
        _ ≤ (w+1) * (2^S.card * a Z) :=
          Nat.mul_le_mul_right _ (names_bound Z S w)
        _ = _ := by ring

end Direct.Controls
