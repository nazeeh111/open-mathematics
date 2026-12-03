import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Prophet58.Extremal

variable {R : Type*} [CommRing R]

/-- The binomial basis weight for j successes among n trials. -/
def mass (n j : ℕ) (q : R) : R :=
  (n.choose j : R) * q ^ j * (1 - q) ^ (n - j)

def capped (n k : ℕ) (q : R) : R :=
  ∑ j ∈ range (n + 1), (min j k : ℕ) • mass n j q

def less (n k : ℕ) (q : R) : R :=
  ∑ j ∈ range (n + 1), if j < k then mass n j q else 0

def greater (n k : ℕ) (q : R) : R :=
  ∑ j ∈ range (n + 1), if k < j then mass n j q else 0

private theorem weighted_mass_succ (t j : ℕ) (q : R) :
    (j + 1) • mass (t + 1) (j + 1) q = (t + 1 : ℕ) • (q * mass t j q) := by
  have hchoose := congrArg (fun u : ℕ => (u : R)) (Nat.succ_mul_choose_eq t j)
  push_cast at hchoose
  simp only [mass, nsmul_eq_mul, pow_succ, Nat.add_sub_add_right, Nat.cast_succ] at *
  have hchoose' : (j + 1 : R) * ((t + 1).choose (j + 1) : R) =
      (t + 1 : R) * (t.choose j : R) := by
    simpa [Nat.succ_eq_add_one, mul_comm] using hchoose.symm
  calc
    _ = ((j + 1 : R) * ((t + 1).choose (j + 1) : R)) *
        (q ^ j * q * (1 - q) ^ (t - j)) := by ring
    _ = _ := by rw [hchoose']; ring

/-- The capped-binomial tangent intercept decomposes into the upper tail.
The quantile factor times the first derivative is represented explicitly by
the first term on the right. The polynomial identity holds for every q. -/
theorem capped_eq_weighted_cdf_add_tail (t k : ℕ) (q : R) :
    capped (t + 1) k q =
      (t + 1 : ℕ) • (q * less t k q) + k • greater (t + 1) k q := by
  have hsplit :
      capped (t + 1) k q =
        (∑ j ∈ range (t + 2), if j ≤ k then j • mass (t + 1) j q else 0) +
        k • greater (t + 1) k q := by
    simp only [capped, greater, nsmul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ≤ k
    · simp [hj, Nat.min_eq_left hj, Nat.not_lt.mpr hj]
    · have hlt := Nat.lt_of_not_ge hj
      simp [hj, hlt, Nat.min_eq_right hlt.le]
  rw [hsplit]
  congr 1
  rw [sum_range_succ']
  simp only [zero_nsmul, ite_self, add_zero, less, nsmul_eq_mul, mul_sum, Nat.cast_zero, zero_mul]
  apply sum_congr rfl
  intro j _
  by_cases hj : j < k
  · have hle : j + 1 ≤ k := hj
    simp only [if_pos hj, if_pos hle]
    simpa [nsmul_eq_mul] using weighted_mass_succ t j q
  · have hle : ¬j + 1 ≤ k := hj
    simp only [if_neg hj, if_neg hle, mul_zero]

#print axioms capped_eq_weighted_cdf_add_tail

end Prophet58.Extremal
