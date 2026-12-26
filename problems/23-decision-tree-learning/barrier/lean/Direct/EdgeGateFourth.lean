import Direct.TollOuter

/-! The profile moment with probabilities cleared to integers. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I J : Type}

theorem square_sum (S : Finset I) (a : I → ℕ) :
    (∑ i ∈ S, a i)^2 ≤ S.card * ∑ i ∈ S, a i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) a

theorem fourth_sum (S : Finset I) (a : I → ℕ) :
    (∑ i ∈ S, a i)^4 ≤ S.card^3 * ∑ i ∈ S, a i ^ 4 := by
  have b := square_sum S (fun i => a i^2)
  simp only [← pow_mul] at b
  calc
    _ = ((∑ i ∈ S, a i)^2)^2 := pow_mul _ 2 2
    _ ≤ (S.card * ∑ i ∈ S, a i ^ 2)^2 := Nat.pow_le_pow_left (square_sum S a) _
    _ = S.card^2 * (∑ i ∈ S, a i ^ 2)^2 := mul_pow _ _ _
    _ ≤ S.card^2 * (S.card * ∑ i ∈ S, a i ^ 4) := Nat.mul_le_mul_left _ b
    _ = _ := by rw [← mul_assoc, ← pow_succ]

/-- Each column sums to a common denominator. The fourth moment
at each leaf controls the total fourth moment of the column sums. -/
theorem fourth (L : Finset I) (C : Finset J) (w : I → J → ℕ) (a : J → ℕ)
    {n : ℕ} (p : 0 < n)
    (col : ∀ j ∈ C, ∑ i ∈ L, w i j = n)
    (row : ∀ i ∈ L, ∑ j ∈ C, w i j ^ 4 * a j ≤ n ^ 4) :
    ∑ j ∈ C, a j ≤ L.card ^ 4 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos p 4)
  calc
    _ = ∑ j ∈ C, (∑ i ∈ L, w i j)^4 * a j := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun j hj => by rw [col j hj])
    _ ≤ ∑ j ∈ C, (L.card^3 * ∑ i ∈ L, w i j ^ 4) * a j :=
      sum_le_sum fun j _ => Nat.mul_le_mul_right _ (fourth_sum L fun i => w i j)
    _ = L.card^3 * ∑ i ∈ L, ∑ j ∈ C, w i j ^ 4 * a j := by
      simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      rw [sum_comm]
    _ ≤ L.card^3 * (L.card*n^4) := Nat.mul_le_mul_left _ (by
      simpa using sum_le_card_nsmul L (fun i => ∑ j ∈ C, w i j ^ 4 * a j) (n^4) row)
    _ = _ := by rw [← mul_assoc, ← pow_succ, mul_comm]

end Direct.GraphGate
