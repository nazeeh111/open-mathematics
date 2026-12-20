import Direct.ExplainFill

/-! Counting distinct tested coordinates in surviving families. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Short

variable {I E : Type} [DecidableEq I] {A : E → Finset I} {t : ℕ}

theorem union_overlap {i : E} {V : Finset E}
    (thin : ∀ j ∈ V, 256 * (A i ∩ A j).card ≤ t) :
    256 * (A i ∩ V.biUnion A).card ≤ V.card * t := by
  have sub : A i ∩ V.biUnion A ⊆ V.biUnion (fun j => A i ∩ A j) := by
    intro x h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨j,hj,c⟩ := mem_biUnion.mp b
    exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨a,c⟩⟩
  refine le_trans (Nat.mul_le_mul_left 256 ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [mul_sum]
  simpa using sum_le_sum thin

theorem covered (V : Finset E) (A : E → Finset I)
    (wide : ∀ i ∈ V, t ≤ 2*(A i).card)
    (thin : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 256 * (A i ∩ A j).card ≤ t) :
    256*V.card*t + V.card*t ≤ 512*(V.biUnion A).card + V.card^2*t := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    have le (j) (h : j ∈ V) : j ∈ insert i V := mem_insert_of_mem h
    have old := ih (fun j h => wide j (le j h))
      (fun j h k g => thin j (le j h) k (le k g))
    have cost := union_overlap (A := A) (V := V) (i := i) (t := t)
      (fun j h => thin i (mem_insert_self _ _) j (le j h)
        (fun eq => hi (eq.symm ▸ h)))
    have eq := card_union_add_card_inter (A i) (V.biUnion A)
    have split : (insert i V).biUnion A = A i ∪ V.biUnion A := by ext; simp
    rw [card_insert_of_not_mem hi,split]
    linarith only [cost,old,eq,wide i (mem_insert_self _ _)]

/-- Six surviving narrow terms expose at least this many distinct bits
in their union, even if their full assignments are incompatible. -/
theorem six (V : Finset E) (P : Finset I) (A : E → Finset I)
    (num : V.card = 6) (many : ∀ i ∈ V, t ≤ 2*(P ∩ A i).card)
    (thin : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 256 * (A i ∩ A j).card ≤ t) :
    3*t-t/16 ≤ (P ∩ V.biUnion A).card := by
  have c := covered (t := t) V (fun i => P ∩ A i) many (fun i a j b ne =>
    (Nat.mul_le_mul_left 256 (card_le_card (inter_subset_inter
      (show P ∩ A i ⊆ A i from inter_subset_right) inter_subset_right))).trans (thin i a j b ne))
  have eq : V.biUnion (fun i => P ∩ A i) = P ∩ V.biUnion A := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  rw [eq,num] at c
  norm_num at c
  omega

end Short

end Direct.Explain
