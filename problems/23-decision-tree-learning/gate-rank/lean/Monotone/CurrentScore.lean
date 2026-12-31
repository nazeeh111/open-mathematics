import Monotone.GroupOrder

/-! Scoring after checking the proposed answer. Projection at one bit is
injective on an antichain. The remaining lemmas isolate the two mass
comparisons that support a single data test on both answers. -/
namespace CubeTree.CurrentScore

open Finset
variable {I : Type}

/-- Cumulative checking cannot merge two parent primes at a single step. -/
theorem one_bit [DecidableEq I] (F : Finset I → Prop) (i : I) (P Q : Finset I)
    (anti : ∀ a b, F a → F b → a ⊆ b → a = b)
    (p : F P) (q : F Q) (same : P.erase i = Q.erase i) : P = Q := by
  by_cases hp : i ∈ P
  · symm
    apply anti Q P q p
    intro j hj
    by_cases hi : j = i
    · exact hi.symm ▸ hp
    have hit := mem_erase.mpr ⟨hi,hj⟩
    rw [← same] at hit
    exact mem_of_mem_erase hit
  apply anti P Q p q
  intro j hj
  have ne : j ≠ i := fun h => hp (h ▸ hj)
  have hit := mem_erase.mpr ⟨ne,hj⟩
  rw [same] at hit
  exact mem_of_mem_erase hit

/-- The first summand accounts for collections containing both
directions. B is the common multiplier for just one direction. -/
theorem compare (a b A B : ℚ) (ab : b ≤ a) (na : 0 ≤ A) (nb : 0 ≤ B) :
    A+b*B ≤ A+a*B ∧ b*(A+a*B) ≤ a*(A+b*B) := by
  constructor
  · linarith [mul_le_mul_of_nonneg_right ab nb]
  linarith [mul_le_mul_of_nonneg_right ab na]

/-- If k has the largest negative count, its pair product dominates
that of j when all other counts are nonnegative. -/
theorem product (a b n : ℚ) (ab : a ≤ b) (rem : a+b ≤ n) :
    a*(n-a) ≤ b*(n-b) := by
  linarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr rem)]

/-- Transfer the lower bound on the mass outside a selected direction
from the corresponding count sum. -/
theorem other_mass (S : Finset I) (c p : I → ℚ) (k : I)
    (np : ∀ j, 0 ≤ p j) (pos : 0 < c k)
    (order : ∀ j ∈ S, c k ≤ c j → p k ≤ p j)
    (ratio : ∀ j ∈ S, c j ≤ c k → c j * p k ≤ c k * p j)
    (others : c k ≤ 2 * ∑ j ∈ S, c j) :
    p k ≤ 2 * ∑ j ∈ S, p j := by
  by_cases large : ∃ j ∈ S, c k ≤ c j
  · obtain ⟨j,hj,h⟩ := large
    have below : p j ≤ ∑ i ∈ S, p i :=
      single_le_sum (f := p) (fun i _ => np i) hj
    linarith [order j hj h, np j]
  have localRate (j : I) (hj : j ∈ S) : c j * p k ≤ c k * p j :=
    ratio j hj (le_of_not_ge (fun ge => large ⟨j,hj,ge⟩))
  have h := sum_le_sum localRate
  rw [← sum_mul, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_right others (np k)]

/-- The two margins only require the same switch k and a lower
bound on the typical share of deleted records on each side. -/
theorem both (m k rest z o : ℚ) (hm : 0 < m)
    (outside : 7/8 ≤ k+rest) (share : k ≤ 2*rest)
    (selected : 7/16 ≤ m*k)
    (zero : k ≤ 4*z) (one : 7*rest ≤ 24*m*o) :
    1/16 < m*z ∧ 1/16 < m*o := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left zero hm.le]
  linarith

end CubeTree.CurrentScore
