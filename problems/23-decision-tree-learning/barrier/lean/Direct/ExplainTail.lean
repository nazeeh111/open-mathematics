import Direct.ExplainFill

/-! An exact binomial tail for the short-description upper bound. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Short

/-- Weight each set of unfavorable responses by two to its size. -/
theorem moment {I : Type} (V : Finset I) :
    (∑ U ∈ V.powerset, (2:ℕ)^U.card) = 3^V.card := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    have e (U) (h : U ∈ V.powerset) : (2:ℕ)^(insert i U).card = 2^U.card * 2 := by
      rw [card_insert_of_not_mem (fun p => hi (mem_powerset.mp h p)),pow_succ]
    rw [sum_powerset_insert hi,card_insert_of_not_mem hi,pow_succ,
        sum_congr (rfl : V.powerset = V.powerset) e,← sum_mul,ih]
    ring

/-- Even including the boundary, the unfavorable response strings
have uniform mass at most 4^(-t). -/
theorem tail (t : ℕ) :
    (univ.filter fun U : Finset (Fin (16*t)) => 12*t ≤ U.card).card * 4^t ≤ 2^(16*t) := by
  let B := univ.filter fun U : Finset (Fin (16*t)) => 12*t ≤ U.card
  have h : B.card * 2^(12*t) ≤ (3:ℕ)^(16*t) := by
    have sub : B ⊆ (univ : Finset (Fin (16*t))).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    have small : B.card * 2^(12*t) ≤ ∑ U ∈ B, (2:ℕ)^U.card := by
      simpa using sum_le_sum (fun U (hu : U ∈ B) =>
        Nat.pow_le_pow_right (by decide : 0 < 2) (mem_filter.mp hu).2)
    have e := small.trans (sum_le_sum_of_subset sub)
    simpa only [moment,card_univ,Fintype.card_fin] using e
  have one : (3:ℕ)^16 * 4 ≤ 2^16 * 2^12 := by decide
  have e := Nat.pow_le_pow_left one t
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (12*t))
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ h).trans e

end Short

end Direct.Explain
