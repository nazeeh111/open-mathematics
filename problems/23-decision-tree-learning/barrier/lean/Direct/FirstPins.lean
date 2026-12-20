import Direct.FirstThin

/-! Forcing a set into the product sample. Averaging multiplicities. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Product

variable {V : Type} {p : ℚ} {S : Finset V}

/-- Conditioning on a set that was forced into a product sample. -/
theorem force_one [DecidableEq V] {i : V} (hi : i ∈ S) (p : ℚ) (E : Finset V → Prop) :
    chance p S (fun T => i ∈ T ∧ E T) = p * chance p S (fun T => E (insert i T)) := by
  suffices aux : ∀ W : Finset V, i ∉ W →
      chance p (insert i W) (fun T => i ∈ T ∧ E T) =
        p * chance p (insert i W) (fun T => E (insert i T)) by
    simpa [insert_erase hi] using aux (S.erase i) (not_mem_erase _ _)
  intro W h
  have z : avg p W (fun T => bit (i ∈ T ∧ E T)) = 0 := by
    apply sum_eq_zero
    intro T hT
    have miss : i ∉ T := fun e => h (mem_powerset.mp hT e)
    simp [bit,miss]
  unfold chance
  rw [split_bit p h,z,split_bit p h]
  simp only [mem_insert, true_or, true_and, insert_idem]
  ring

theorem force [DecidableEq V] (p : ℚ) {A : Finset V} (sub : A ⊆ S) (E : Finset V → Prop) :
    chance p S (fun T => A ⊆ T ∧ E T) =
      p^A.card * chance p S (fun T => E (A ∪ T)) := by
  induction A using Finset.induction_on generalizing E with
  | empty => simp
  | @insert i A h ih =>
    have ⟨hi,le⟩ := insert_subset_iff.mp sub
    have drop (T : Finset V) : A ⊆ insert i T ↔ A ⊆ T := by
      constructor
      · intro u j hj
        exact (mem_insert.mp (u hj)).resolve_left (by rintro rfl; contradiction)
      · intro u
        exact u.trans (subset_insert _ _)
    simp only [insert_subset_iff,and_assoc]
    rw [force_one hi]
    simp only [drop]
    rw [ih le,card_insert_of_not_mem h,pow_succ]
    simp only [insert_union,union_insert]
    ring

theorem chance_sum {I : Type} (p : ℚ) (S : Finset V) (J : Finset I)
    (E : I → Finset V → Prop) :
    ∑ i ∈ J, chance p S (E i) =
       avg p S (fun T => ((J.filter (fun i => E i T)).card : ℚ)) := by
  have eq (T : Finset V) :
      (∑ i ∈ J, bit (E i T)) = ((J.filter (fun i => E i T)).card : ℚ) := by
    simp only [bit,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [chance]
  rw [sum_avg]
  simp_rw [eq]

/-- Union bound over a finite list of events. -/
theorem union_bound {I : Type} (lo : 0 ≤ p) (hi : p ≤ 1)
    (S : Finset V) (J : Finset I) (E : I → Finset V → Prop) :
    chance p S (fun T => ∃ i ∈ J, E i T) ≤ ∑ i ∈ J, chance p S (E i) := by
  rw [chance_sum]
  apply mono lo hi
  intro T
  by_cases h : ∃ i ∈ J, E i T
  · obtain ⟨i,here,hit⟩ := h
    have a : 0 < (J.filter (fun i => E i T)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨here,hit⟩⟩
    rw [bit,if_pos (show ∃ k ∈ J, E k T from ⟨i,here,hit⟩)]
    exact_mod_cast (Nat.succ_le_of_lt a)
  · simp [bit,h]
end Product

end Direct.First
