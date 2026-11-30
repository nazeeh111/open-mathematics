import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

namespace TransvectionInterpolation

open Polynomial
open scoped BigOperators

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- A polynomial of degree at most ten with nonzero constant evaluation
cannot vanish on all twelve nonzero elements of the field. -/
theorem exists_nonzero_eval (f : Polynomial (ZMod 13)) (degree : f.natDegree ≤ 10)
    (at_zero : f.eval 0 ≠ 0) :
    ∃ a : ZMod 13, a ≠ 0 ∧ f.eval a ≠ 0 := by
  by_contra! vanishes
  let points := Finset.univ.erase (0 : ZMod 13)
  have card : points.card = 12 := by decide
  have zero : f = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f points
    · intro a ha
      exact vanishes a (Finset.ne_of_mem_erase ha)
    · rw [card]
      exact lt_of_le_of_lt degree (by decide)
  exact at_zero (by simp [zero])

private def nonzeroList : List (ZMod 13) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

private theorem sum_as_list (f : ZMod 13 → ZMod 13) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod 13), f t) = (nonzeroList.map f).sum := by
  have points : Finset.univ.erase (0 : ZMod 13) = nonzeroList.toFinset := by decide
  rw [points]
  exact List.sum_toFinset f (by decide)

private theorem inv_eq_pow (t : ZMod 13) (nonzero : t ≠ 0) : t⁻¹ = t ^ 11 := by
  have power : ∀ a : Fin 13, (a : ZMod 13) ≠ 0 →
      (a : ZMod 13) * (a : ZMod 13) ^ 11 = 1 := by decide
  exact (inv_eq_of_mul_eq_one_right (power t nonzero))

private theorem weighted_sum_as_list (d : ℕ) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod 13), t⁻¹ * t ^ d) =
      (nonzeroList.map fun t => t ^ 11 * t ^ d).sum := by
  rw [← sum_as_list]
  apply Finset.sum_congr rfl
  intro t ht
  rw [inv_eq_pow t (Finset.ne_of_mem_erase ht)]

/-- The weight `t⁻¹` kills every monomial of degree at most twelve
except the linear monomial, whose weighted sum is `-1`. -/
theorem weighted_monomials : ∀ d : Fin 13,
    (∑ t ∈ Finset.univ.erase (0 : ZMod 13), t⁻¹ * t ^ (d : ℕ)) =
      (if d = 1 then -1 else 0) := by
  simp only [weighted_sum_as_list]
  decide +kernel

/-- The thirteenth power agrees with the linear monomial as a field
function and has the same weighted sum. -/
theorem weighted_thirteenth_power :
    (∑ t ∈ Finset.univ.erase (0 : ZMod 13), t⁻¹ * t ^ 13) = -1 := by
  rw [weighted_sum_as_list]
  decide +kernel

/-- The coefficients of the summed geometric progression agree with
the coefficients of the eleventh power of the polynomial `X - 1`. -/
theorem geometric_sum_coefficients : ∀ j : Fin 12,
    (Nat.choose 11 (j : ℕ) : ZMod 13) * (-1) ^ (11 - (j : ℕ)) =
      ((12 - (j : ℕ) : ℕ) : ZMod 13) := by decide +kernel

#print axioms geometric_sum_coefficients
#print axioms exists_nonzero_eval
#print axioms weighted_monomials
#print axioms weighted_thirteenth_power

end TransvectionInterpolation
