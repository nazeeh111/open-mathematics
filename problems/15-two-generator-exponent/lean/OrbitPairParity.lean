import Mathlib.Data.Nat.Choose.Basic

namespace OrbitPairParity

/-- An orbit restriction has weight twice its number of odd pairs. The
parity of its number of two-element subsets recovers the latter count. -/
theorem pair_count (k : ℕ) : (2*k).choose 2 % 2 = k % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ]
    change ((2*k+1)+1).choose (1+1) % 2 = (k+1)%2
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_succ_succ,
        Nat.choose_one_right]
    change (2*k+1+(2*k+(2*k).choose 2)) % 2 = (k+1)%2
    omega

#print axioms pair_count
end OrbitPairParity
