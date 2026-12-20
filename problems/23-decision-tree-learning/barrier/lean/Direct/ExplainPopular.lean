import Direct.ExplainPairs

/-! The greedy eliminations in the short-description algorithms. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Short

variable {I E : Type} [DecidableEq I]

/-- In the wide-term argument a choice is a pair (bit, answer).
For the positive-literal argument it is just a bit. -/
theorem popular {a b : ℕ} (P : Finset I) (V : Finset E) (A : E → Finset I)
    (ne : P.Nonempty) (dense : ∀ e ∈ V, a ≤ b * (P ∩ A e).card) :
    ∃ i ∈ P, V.card*a ≤ b*P.card*(V.filter (fun e => i ∈ A e)).card := by
  obtain ⟨i,hi,large⟩ := exists_max_image P (deg V A) ne
  refine ⟨i,hi,?_⟩
  have le : V.card*a ≤ b * ∑ j ∈ P, deg V A j := by
    unfold deg
    rw [sum_comm]
    simp_rw [mass]
    rw [mul_sum]
    simpa using sum_le_sum dense
  have eq : deg V A i = (V.filter (fun e => i ∈ A e)).card := by
    have e (j) : occ A j i = if i ∈ A j then 1 else 0 := by
      by_cases h : i ∈ A j <;> simp [occ,h]
    simp [deg,e,← sum_filter]
  have upper : (∑ j ∈ P, deg V A j) ≤ P.card * deg V A i := by
    simpa using sum_le_card_nsmul P _ _ large
  rw [← eq,mul_assoc]
  exact le.trans (Nat.mul_le_mul_left _ upper)

/-- Covers both the favored sign for a wide term and the forced
zero for positive literals, after multiplying out the incidences. -/
theorem reduce_count {u v a b p q t k : ℕ} (pos : 0 < t) (drop : v+q ≤ u)
    (freq : u*a ≤ b*p*q)
    (strength : 7*t ≤ a) (supply : b*p ≤ 8*k*t) :
    8*k*v + 7*u ≤ 8*k*u := by
  have x := Nat.mul_le_mul_left u strength
  have y := Nat.mul_le_mul_right q supply
  have z := Nat.mul_le_mul_left (8*k*t) drop
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [x,y,z,freq]

end Short

end Direct.Explain
