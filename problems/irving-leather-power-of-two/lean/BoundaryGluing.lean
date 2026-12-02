import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Boundary gluing for a dyadic counting recurrence

A boundary state of two halves is a pair of child states. The child weights
multiply except at the full state. Complement exchanges the empty and full
states. All sums are finite. We work over integers to state the correction
without truncated subtraction.
-/

namespace IrvingLeather.BoundaryGluing

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The parent boundary function is multiplicative away from its full state. -/
def parentWeight (f : α → ℤ) (full : α) (parentFull : ℤ) (x y : α) : ℤ :=
  if x = full ∧ y = full then parentFull else f x * f y

/-- The aligned boundary-gluing sum at one level. -/
def alignedSum (f : α → ℤ) (c : α → α) : ℤ :=
  ∑ x, f x ^ 2 * f (c x) ^ 2

/-- Correcting the two exceptional summands gives the exact next-level sum. -/
theorem gluing (f : α → ℤ) (c : α ≃ α) (empty full : α)
    (different : empty ≠ full) (swapEmpty : c empty = full) (swapFull : c full = empty)
    (unitEmpty : f empty = 1) (parentFull : ℤ) :
    (∑ x, ∑ y, parentWeight f full parentFull x y ^ 2 *
      parentWeight f full parentFull (c x) (c y) ^ 2) =
      alignedSum f c ^ 2 + 2 * (parentFull ^ 2 - f full ^ 4) := by
  let h := fun x => f x ^ 2 * f (c x) ^ 2
  let d := parentFull ^ 2 - f full ^ 4
  have compFull : ∀ x, c x = full ↔ x = empty := fun x => by
    rw [← swapEmpty, c.injective.eq_iff]
  have pointwise (x y : α) :
      parentWeight f full parentFull x y ^ 2 *
      parentWeight f full parentFull (c x) (c y) ^ 2 =
      h x * h y + (if x = full ∧ y = full then d else 0) +
        (if x = empty ∧ y = empty then d else 0) := by
    by_cases top : x = full ∧ y = full
    · rcases top with ⟨rfl, rfl⟩
      simp [parentWeight, h, d, different, Ne.symm different, swapFull, unitEmpty]
      ring
    by_cases bot : x = empty ∧ y = empty
    · rcases bot with ⟨rfl, rfl⟩
      simp [parentWeight, h, d, different, swapEmpty, unitEmpty]
      ring
    simp [parentWeight, h, compFull, top, bot]
    ring
  simp_rw [pointwise, Finset.sum_add_distrib]
  have factor : (∑ x, ∑ y, h x * h y) = alignedSum f c ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, pow_two]
    rfl
  rw [factor]
  simp [ite_and, Finset.sum_ite_irrel, d]
  ring

/-- When the previous aligned sum is the full-state count, the preceding identity
recovers the Irving–Leather recurrence. -/
theorem recurrence (f : α → ℤ) (c : α ≃ α) (empty full : α)
    (different : empty ≠ full) (swapEmpty : c empty = full) (swapFull : c full = empty)
    (unitEmpty : f empty = 1) (parentFull : ℤ) (aligned : alignedSum f c = parentFull) :
    (∑ x, ∑ y, parentWeight f full parentFull x y ^ 2 *
      parentWeight f full parentFull (c x) (c y) ^ 2) =
      3 * parentFull ^ 2 - 2 * f full ^ 4 := by
  rw [gluing f c empty full different swapEmpty swapFull unitEmpty parentFull, aligned]
  ring

/-- An expanded term chooses red and blue blocks. If the leaf wiring is the
union of two perfect matchings on blocks, duplicating the first matching
preserves every feasible demand and dominates the sum for arbitrary
nonnegative coefficients. Distinct terms may have the same demand. -/
theorem straightenPairs {ι β : Type*} [Fintype ι] (u v : α ≃ β)
    (red : ι → Set α) (blue : ι → Set β) (weight : ι → ℤ)
    (nonnegative : ∀ i, 0 ≤ weight i) :
    (∑ i, Set.indicator {j | Disjoint (u '' red j) (blue j) ∧
          Disjoint (v '' red j) (blue j)} weight i) ≤
      ∑ i, Set.indicator {j | Disjoint (u '' red j) (blue j)} weight i := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hu : Disjoint (u '' red i) (blue i) <;>
    by_cases hv : Disjoint (v '' red i) (blue i) <;>
    simp [Set.indicator, hu, hv, nonnegative]

#print axioms straightenPairs
#print axioms gluing
#print axioms recurrence

end IrvingLeather.BoundaryGluing
