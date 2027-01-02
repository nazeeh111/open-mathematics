import Direct.FitDiscBase
import Mathlib.Algebra.BigOperators.Field

/-!
# Frequency filtering with a rational threshold

Each index of a finite sample represents one trial. The same mask at two
indices contributes twice. Within a trial each name contributes at most once.
-/

open Finset
namespace Direct.Section.Price

variable {J X : Type} [Fintype J] [DecidableEq X]

def fraction (L : J → Finset X) (x : X) : ℚ :=
  (∑ j, if x ∈ L j then 1 else 0 : ℚ) / Fintype.card J

def popular (L : J → Finset X) (α : ℚ) : Finset X :=
  (univ.biUnion L).filter fun x => α ≤ fraction L x

theorem mem_popular {L : J → Finset X} {α : ℚ} {x : X} (pos : 0 < α) :
    x ∈ popular L α ↔ α ≤ fraction L x := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  by_contra missing
  have never (j : J) : x ∉ L j := fun hx => missing (mem_biUnion.mpr ⟨j, mem_univ _, hx⟩)
  simp only [fraction, if_neg (never _), sum_const_zero, zero_div] at h
  exact not_le_of_gt pos h

theorem popular_bound [Nonempty J] {L : J → Finset X} {C : ℚ}
    (cap : ∀ j, ((L j).card : ℚ) ≤ C) (α : ℚ) :
    ((popular L α).card : ℚ) * α ≤ C := by
  let U := popular L α
  have total : (∑ x ∈ U, fraction L x) ≤ C := by
    unfold fraction
    rw [← sum_div, sum_comm, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    have each (j : J) : (∑ x ∈ U, if x ∈ L j then 1 else 0 : ℚ) ≤ C := by
      rw [sum_ite_mem U (L j) (fun _ => 1), sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (cap j)
    simpa only [card_univ, nsmul_eq_mul, mul_comm C] using
      sum_le_card_nsmul univ (fun j => (∑ x ∈ U, if x ∈ L j then 1 else 0 : ℚ)) C (fun j _ => each j)
  calc
    _ = ∑ _x ∈ U, α := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ U, fraction L x := sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ _ := total

end Direct.Section.Price
