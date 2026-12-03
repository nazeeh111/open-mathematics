import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace AME86.SixSector

/-- The six-bit exact-support inequality after substituting complementary purities. -/
theorem trit_purity_bound (p a₁ a₂ a₃ a₆ : ℝ)
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) (h₆ : 0 ≤ a₆)
    (weight : a₆ = 7 - 90*p - 36*a₁ - 45*a₂ - 20*a₃) :
    p ≤ 7/90 := by linarith

/-- All lower support energies must vanish when the ceiling is attained. -/
theorem equality_energies (a₁ a₂ a₃ a₆ : ℝ)
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) (h₆ : 0 ≤ a₆)
    (weight : a₆ = 7 - 90*(7/90 : ℝ) - 36*a₁ - 45*a₂ - 20*a₃) :
    a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end AME86.SixSector

#print axioms AME86.SixSector.trit_purity_bound
#print axioms AME86.SixSector.equality_energies
