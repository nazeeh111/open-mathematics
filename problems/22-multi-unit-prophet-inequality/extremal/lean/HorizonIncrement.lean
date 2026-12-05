import Binomial

open scoped BigOperators
open Finset

namespace Prophet58.Extremal

variable {R : Type*} [CommRing R]

private theorem mass_pascal (n j : ℕ) (q : R) :
    mass (n+1) (j+1) q = q * mass n j q + (1-q) * mass n (j+1) q := by
  unfold mass
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : j < n
  · have he : n-j = (n-(j+1))+1 := by omega
    rw [he, pow_succ (1-q), pow_succ q]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < j+1 by omega), Nat.cast_zero, pow_succ q]
    ring

/-- Recurrence for the binomial average of an arbitrary test function. -/
theorem bernoulli_step (n : ℕ) (q : R) (f : ℕ → R) :
    ∑ j ∈ range (n+2), f j * mass (n+1) j q =
      ∑ j ∈ range (n+1), ((1-q)*f j + q*f (j+1)) * mass n j q := by
  have shift :
      (∑ j ∈ range (n+1), f (j+1) * mass n (j+1) q) + f 0 * mass n 0 q =
        ∑ j ∈ range (n+1), f j * mass n j q := by
    calc
      _ = ∑ j ∈ range (n+2), f j * mass n j q := (sum_range_succ' _ _).symm
      _ = _ := by rw [sum_range_succ]; simp [mass]
  rw [sum_range_succ']
  simp_rw [mass_pascal]
  have hz : mass (n+1) 0 q = (1-q) * mass n 0 q := by simp [mass, pow_succ, mul_comm]
  rw [hz]
  have hterm (j : ℕ) : f (j+1) * (q * mass n j q + (1-q) * mass n (j+1) q) =
      q * (f (j+1) * mass n j q) + (1-q) * (f (j+1) * mass n (j+1) q) := by ring
  simp_rw [hterm]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  calc
    _ = q * (∑ j ∈ range (n+1), f (j+1) * mass n j q) +
      (1-q) * ((∑ j ∈ range (n+1), f (j+1) * mass n (j+1) q) + f 0 * mass n 0 q) := by ring
    _ = _ := by rw [shift, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring

/-- Exact finite-horizon increment of the top-k Bernoulli benchmark. -/
theorem capped_horizon_increment (n k : ℕ) (q : R) :
    capped (n+1) k q - capped n k q = q * less n k q := by
  simp only [capped, less, nsmul_eq_mul]
  rw [bernoulli_step n q (fun j => ((min j k : ℕ) : R)), ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j < k
  · simp [h, min_eq_left h.le, min_eq_left (show j+1 ≤ k by omega)]
    ring
  · simp [h, min_eq_right (show k ≤ j by omega), min_eq_right (show k ≤ j+1 by omega)]
    ring

#print axioms capped_horizon_increment

end Prophet58.Extremal
